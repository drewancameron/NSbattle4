module

public import ParticlePayoffScalar
import all StoppingConsistency

/-! # Localizing completed events when the observation rule varies with the row

At a finite positive limiting tolerance only the two signs of the
deterministic gap on either side of its zero are needed. Control the
empirical gap with a fixed upper bound on the tolerances. This keeps a
single moment estimate available on exceptional rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (g : PositivePayoff d) (S : RefreshSchedule M)

/-- The index is uncapped. The condition only restricts it on streams
with sufficiently small live and total errors up to time t+1. -/
def LocalIndex (t D : ℝ) (k : ∀ n, Noise M.toSamplerData n → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω,
    g.control S D (t+1) n ω < Real.sqrt (population n) * η →
      (k n ω : ℝ) / population n ≤ t+1 ∧ |(k n ω : ℝ) / population n - t| < ε

theorem local_completed {u : ℕ → ℝ} {t : ℝ} (hu : ∀ n, 0 ≤ u n)
    (hl : Tendsto u atTop (𝓝 t)) :
    LocalIndex g S t 1 (fun n _ => completed n (u n)) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => (completed n (u n) : ℝ) / population n) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => u n - 1 / population n) atTop (𝓝 t) by
        simpa using hl.sub (hN.const_div_atTop 1)) hl
    · intro n
      have hn : 0 < population n := by unfold population; positivity
      dsimp only
      rw [sub_div' hn.ne',div_le_div_iff_of_pos_right hn,mul_comm (u n)]
      exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
    · intro n
      have hn : 0 < population n := by unfold population; positivity
      exact (div_le_iff₀' hn).mpr (Nat.floor_le (mul_nonneg hn.le (hu n)))
  intro ε hε
  refine ⟨1,one_pos,?_⟩
  filter_upwards [ht.eventually_lt_const (lt_add_one t),Metric.tendsto_nhds.mp ht ε hε]
    with n hn hn'
  exact fun _ _ => ⟨hn.le,by rwa [Real.dist_eq] at hn'⟩

theorem local_stop {δ : ℕ → ℝ} {a t : ℝ} (hδ : ∀ n, 0 < δ n)
    (ha : 0 < a) (hd : Tendsto δ atTop (𝓝 a)) (ht : 0 < t)
    (heq : g.gapCentre M a t = 0) :
    LocalIndex g S t (a+1) (fun n => g.index S (hδ n) n) := by
  intro ε hε
  obtain ⟨l,hl,hlt⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨b,htb,hb⟩ := exists_between (lt_min (lt_add_one t) (lt_add_of_pos_right t hε))
  obtain ⟨c,htc,hcb⟩ := exists_between htb
  have hl' := (le_max_left _ _).trans_lt hl
  have hlε := (le_max_right _ _).trans_lt hl
  have hmono := g.gapCentre_strictAnti M ha
  have hleft : 0 < g.gapCentre M a l := heq ▸ hmono hl'.le ht.le hlt
  have hright : g.gapCentre M a c < 0 := heq ▸ hmono ht.le (ht.trans htc).le htc
  let η := min (g.gapCentre M a l) (-g.gapCentre M a c) / 2
  have lim (s) : Tendsto (fun n => g.gapCentre M (δ n) s) atTop (𝓝 (g.gapCentre M a s)) :=
    ((hd.const_add 1).mul_const _).sub (hd.mul_const _)
  have hη : 0 < η := half_pos (lt_min hleft (neg_pos.mpr hright))
  have hηl : η < g.gapCentre M a l := (half_lt_self (lt_min hleft (neg_pos.mpr hright))).trans_le
    (min_le_left ..)
  have hηc : g.gapCentre M a c < -η := by
    have h : η < -g.gapCentre M a c :=
      (half_lt_self (lt_min hleft (neg_pos.mpr hright))).trans_le (min_le_right ..)
    linarith only [h]
  refine ⟨η,hη,?_⟩
  filter_upwards [NestedSampling.eventually_completed_between (ht.trans htc) hcb,
    (lim l).eventually_const_lt hηl, (lim c).eventually_lt_const hηc,
    hd.eventually_lt_const (lt_add_one a)] with n hn hL hR hD
  intro ω hgood
  have hN : 0 < population n := by unfold population; positivity
  have hsmall : g.control S (δ n) (t+1) n ω < Real.sqrt (population n) * η := by
    refine lt_of_le_of_lt ?_ hgood
    unfold PositivePayoff.control
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hD])
      (Real.iSup_nonneg fun _ => abs_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.iSup_nonneg fun _ => abs_nonneg _))
  have good (k : ℕ) (hk : (k:ℝ) / population n ≤ t+1) :
      |g.live S n ω k - δ n*g.dead S n ω k - g.gapCentre M (δ n) (k / population n)| < η :=
    lt_of_mul_lt_mul_left ((g.gap_le_control S (hδ n) n ω k hk).trans_lt hsmall)
      (Real.sqrt_nonneg _)
  let j := completed n b
  let k := g.index S (hδ n) n ω
  have hj : 0 < (j:ℝ) / population n := (ht.trans htc).trans hn.1
  have hj1 : 1 ≤ j := by
    by_contra! he
    simp [show j = 0 by omega] at hj
  have hbH : b ≤ t+1 := hb.le.trans (min_le_left _ _)
  have mono := (g.gapCentre_strictAnti M (hδ n)).antitoneOn
  have he := (abs_lt.mp (good j (hn.2.trans hbH))).2
  have hG := mono (ht.trans htc).le hj.le hn.1.le
  have hjhit : g.live S n ω j < δ n * g.dead S n ω j := by linarith only [he,hG,hR]
  have hkj : k ≤ j := (g.index_le_iff S (hδ n) n ω j).mpr ⟨j,⟨hj1,le_rfl⟩,hjhit⟩
  have hkt : (k:ℝ) / population n ≤ b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hN.le).trans hn.2
  have hk0 : 0 ≤ (k:ℝ) / population n := by positivity
  have hka : l < (k:ℝ) / population n := by
    by_contra! hle
    have hg := mono hk0 hl'.le hle
    have hh := (abs_lt.mp (good k (hkt.trans hbH))).1
    have hhit : g.live S n ω k < δ n * g.dead S n ω k := (g.index_spec S (hδ n) n ω).2
    linarith only [hg,hh,hhit,hL]
  exact ⟨hkt.trans hbH,abs_lt.mpr ⟨by linarith only [hlε,hka],
    by linarith only [hkt,hb.trans_le (min_le_right _ _)]⟩⟩

end ParticleReview.Shrinking
