module

public import ParticlePayoff
public import ParticleTotalModulus
import all StoppingConsistency

/-! # T2. Uniform comparison of the signed payoff gap on completed events

Use the exact-width completed total and post-replacement live mean on the
original rows. A first-hit bracket uses strict decrease of the fluid gap.
No differentiability is required at its unique zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.PositivePayoff
variable {d : ℕ} {M : Model d} (g : PositivePayoff d) (S : RefreshSchedule M)
    {δ H t : ℝ}

def control (δ H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (1+δ) * supError H (fun ω s => markedLiveFluctuation S n ω s g.value) ω +
  (1+δ) * supError H (fun ω s => totalFluctuation S n ω s g.value) ω

theorem control_moments (hrev : S.Reversible) (hδ : 0 < δ) (hH : 0 ≤ H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (g.control S δ H n) p (runLaw M.toSamplerData n) ∧
      lpNorm (g.control S δ H n) p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨A,hA⟩ := live_sup_moment_order_borel S hrev hH p hp g.bound
  obtain ⟨D,hD⟩ := total_sup_moments S hrev hH g.measurable g.bounded p hp
  have hd : 0 ≤ 1+δ := by positivity
  refine ⟨(1+δ)*|A|+(1+δ)*|D|,by positivity,?_⟩
  intro n
  obtain ⟨hv,hv'⟩ := hA g.measurable g.bounded n
  obtain ⟨hz,hz'⟩ := hD n
  refine ⟨(hv.const_smul (1+δ)).add (hz.const_smul (1+δ)),?_⟩
  apply (lpNorm_add_le (f := (1+δ) • _) (g := (1+δ) • _)
    (hv.const_smul _) (by exact_mod_cast hp : (1:ENNReal) ≤ p)).trans
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hd]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv'.trans (le_abs_self _)) hd)
    (mul_le_mul_of_nonneg_left (hz'.trans (le_abs_self _)) hd)

private theorem control_aux (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ClockInterval H) :
    (1+δ) * |markedLiveFluctuation S n ω s g.value| +
      (1+δ) * |totalFluctuation S n ω s g.value| ≤ g.control S δ H n ω := by
  have hd : 0 ≤ 1+δ := by positivity
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hd) (mul_le_mul_of_nonneg_left ?_ hd)
  · apply le_ciSup (f := fun u : ClockInterval H => |markedLiveFluctuation S n ω u g.value|) _ s
    refine ⟨Real.sqrt (population n)*(g.bound+g.bound),forall_mem_range.mpr fun u => ?_⟩
    rw [markedLiveFluctuation,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_liveMean S g.bounded n ω _) (abs_fluidLiveMean M u.2.1 g.bounded))) (Real.sqrt_nonneg _)
  · apply le_ciSup (f := fun u : ClockInterval H => |totalFluctuation S n ω u g.value|) _ s
    exact ⟨_,forall_mem_range.mpr fun u => totalFluctuation_bound S g.bounded n ω u⟩

theorem total_le_control (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ClockInterval H) :
    |totalFluctuation S n ω s g.value| ≤ g.control S δ H n ω := by
  apply le_trans _ (g.control_aux S hδ n ω s)
  exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right hδ.le)).trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _)))

/-- At an exact event the gap is (1+δ) times the remaining live contribution
minus δ times the full completed total. -/
theorem gap_le_control (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (hk : (k:ℝ) / population n ≤ H) :
    Real.sqrt (population n) *
      |g.live S n ω k - δ*g.dead S n ω k - g.gapCentre M δ (k / population n)| ≤
      g.control S δ H n ω := by
  let s : ClockInterval H := ⟨k / population n,by unfold population; positivity,hk⟩
  have hs : completed n s = k := completed_grid n k
  have hr : r s = remainingWeight n k := by simp [s,r,remainingWeight,population,neg_div]
  have he : Real.sqrt (population n) *
      (g.live S n ω k - δ*g.dead S n ω k - g.gapCentre M δ s) =
      (1+δ)*(r s * markedLiveFluctuation S n ω s g.value) -
      δ * totalFluctuation S n ω s g.value := by
    unfold live dead gapCentre remainder mean markedLiveFluctuation totalFluctuation totalAt
    simp only [hs,hr]
    ring
  rw [← abs_of_nonneg (Real.sqrt_nonneg (population n)),← abs_mul,he]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show 0 < 1+δ by positivity),abs_of_pos hδ,
    abs_of_pos (show 0 < r s from Real.exp_pos _)]
  apply le_trans _ (g.control_aux S hδ n ω s)
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2.1))) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1+δ) (abs_nonneg _))

/-- A small error on the grid forces the first strict hit into the chosen
neighborhood, even if the gap is not monotone on the row. -/
theorem localize (hδ : 0 < δ) (ht : 0 < t) (hH : t < H)
    (heq : g.gapCentre M δ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ ω,
      g.control S δ H n ω < Real.sqrt (population n) * η →
      (g.index S hδ n ω : ℝ) / population n ≤ H ∧
      |(g.index S hδ n ω : ℝ) / population n - t| < ε := by
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨b,htb,hb⟩ := exists_between (lt_min hH (lt_add_of_pos_right t hε))
  obtain ⟨c,htc,hcb⟩ := exists_between htb
  have ha' := (le_max_left _ _).trans_lt ha
  have haε := (le_max_right _ _).trans_lt ha
  have hmono := g.gapCentre_strictAnti M hδ
  have hleft : 0 < g.gapCentre M δ a := heq ▸ hmono ha'.le ht.le hat
  have hright : g.gapCentre M δ c < 0 := heq ▸ hmono ht.le (ht.trans htc).le htc
  let η := min (g.gapCentre M δ a) (-g.gapCentre M δ c)
  refine ⟨η,lt_min hleft (neg_pos.mpr hright),?_⟩
  filter_upwards [NestedSampling.eventually_completed_between (ht.trans htc) hcb] with n hn
  intro ω hgood
  have hN : 0 < population n := by unfold population; positivity
  have good (k : ℕ) (hk : (k:ℝ) / population n ≤ H) :
      |g.live S n ω k - δ*g.dead S n ω k - g.gapCentre M δ (k / population n)| < η :=
    lt_of_mul_lt_mul_left ((g.gap_le_control S hδ n ω k hk).trans_lt hgood)
      (Real.sqrt_nonneg _)
  let j := completed n b
  let k := g.index S hδ n ω
  have hj : 0 < (j:ℝ) / population n := (ht.trans htc).trans hn.1
  have hj1 : 1 ≤ j := by
    by_contra! he
    have : j = 0 := by omega
    simp [this] at hj
  have hbH : b ≤ H := hb.le.trans (min_le_left _ _)
  have he := (abs_lt.mp (good j (hn.2.trans hbH))).2
  have hG := hmono.antitoneOn (ht.trans htc).le hj.le hn.1.le
  have hjhit : g.live S n ω j < δ * g.dead S n ω j := by
    have : η ≤ -g.gapCentre M δ c := min_le_right _ _
    linarith
  have hkj : k ≤ j := (g.index_le_iff S hδ n ω j).mpr ⟨j,⟨hj1,le_rfl⟩,hjhit⟩
  have hkt : (k:ℝ) / population n ≤ b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hN.le).trans hn.2
  have hk0 : 0 ≤ (k:ℝ) / population n := by positivity
  have hka : a < (k:ℝ) / population n := by
    by_contra! hle
    have hg := hmono.antitoneOn hk0 ha'.le hle
    have hl := (abs_lt.mp (good k (hkt.trans hbH))).1
    have hhit : g.live S n ω k < δ * g.dead S n ω k := (g.index_spec S hδ n ω).2
    have : η ≤ g.gapCentre M δ a := min_le_left _ _
    linarith
  exact ⟨hkt.trans hbH,abs_lt.mpr ⟨by linarith,by linarith [hb.trans_le (min_le_right _ _)]⟩⟩

/-- Consistency of the uncapped first strict index in units of population. -/
theorem index_lln (hrev : S.Reversible) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(g.index S hδ n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  let H := t+1
  obtain ⟨η,hη,hlocal⟩ := g.localize S hδ ht (lt_add_one t) heq hε
  obtain ⟨C,_,hC⟩ := g.control_moments S hrev hδ (by unfold H; positivity : 0 ≤ H) 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hC
  let X n := (Real.sqrt (population n))⁻¹ • g.control S δ H n
  have hx : RowL2 M X := by
    refine ⟨fun n => (hC n).1.const_smul _,squeeze_zero (g := fun n => C / Real.sqrt (population n)) (fun _ => lpNorm_nonneg) ?_ ?_⟩
    · intro n
      unfold X
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (hC n).2 (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
        (div_eq_inv_mul C _).symm
    · have hN : Tendsto population atTop atTop :=
        tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
      exact (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx.prob η hη)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlocal] with n hn
  apply measure_mono
  intro ω he
  have hb : Real.sqrt (population n) * η ≤ g.control S δ H n ω :=
    le_of_not_gt fun h => (not_lt_of_ge he) (hn ω h).2
  exact (le_inv_mul_iff₀ (by unfold population; positivity : 0 < Real.sqrt (population n))).mpr
    hb |>.trans (le_abs_self _)

end ParticleReview.PositivePayoff
