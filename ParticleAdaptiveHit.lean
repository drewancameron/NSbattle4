module

public import ParticleAdaptiveHitDefs

/-! # First strict clearance on adaptive rows

The cap counts failures before the terminal grid point. A success test at that
point is needed even when the returned event index equals the cap. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

theorem hit_le (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    hit S H b n ω ≤ completed n H :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem lt_hit_iff (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    j < hit S H b n ω ↔ j < completed n H ∧ r b ≤ S.currentMass n ω j := by
  constructor
  · intro h
    refine ⟨h.trans_le (hit_le S H b n ω), ?_⟩
    by_contra! hc
    have hin : ((Finset.range (completed n H)).filter
        fun k => r b ≤ S.currentMass n ω k) ⊆ Finset.range j := by
      intro k hk
      apply Finset.mem_range.mpr
      exact lt_of_not_ge fun hj => hc.not_ge ((Finset.mem_filter.mp hk).2.trans
        (S.antitone_currentMass n ω hj))
    exact h.not_ge ((Finset.card_le_card hin).trans_eq (Finset.card_range _))
  · rintro ⟨hj,hm⟩
    have hin : Finset.range (j+1) ⊆ ((Finset.range (completed n H)).filter
        fun k => r b ≤ S.currentMass n ω k) := by
      intro k hk
      have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkj.trans_lt hj),
        hm.trans (S.antitone_currentMass n ω hkj)⟩
    exact Nat.lt_of_succ_le ((Finset.card_range _).symm.trans_le (Finset.card_le_card hin))

theorem hit_success_iff (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    S.currentMass n ω (hit S H b n ω) < r b ↔ S.currentMass n ω (completed n H) < r b := by
  refine ⟨fun h => (S.antitone_currentMass n ω (hit_le S H b n ω)).trans_lt h, fun h => ?_⟩
  rcases (hit_le S H b n ω).eq_or_lt with he|hl
  · rwa [he]
  · exact lt_of_not_ge fun hq => (lt_irrefl _) ((lt_hit_iff S H b n ω _).2 ⟨hl,hq⟩)

theorem measurable_hit (H b : ℝ) (n : ℕ) : Measurable (hit S H b n) := by
  simp only [funext (show ∀ ω, hit S H b n ω = ∑ j ∈ Finset.range (completed n H),
    if r b ≤ S.currentMass n ω j then 1 else 0 by
      intro ω
      simp [hit])]
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const (S.measurable_currentMass n j)) measurable_const measurable_const

theorem measurable_hit_success (H b : ℝ) (n : ℕ) :
    MeasurableSet {ω | S.currentMass n ω (completed n H) < r b} :=
  measurableSet_lt (S.measurable_currentMass n _) measurable_const

theorem hit_zero (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : hit S H 0 n ω = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have hm := ((lt_hit_iff S H 0 n ω _).mp h).2
  rw [← S.mass_deleted_succ, r, neg_zero, Real.exp_zero] at hm
  exact (M.mass_lt_one _).not_ge hm

def hitTime (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (hit S H b n ω : ℝ) / population n

theorem hitTime_mem {H : ℝ} (hH : 0 ≤ H) (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    hitTime S H b n ω ∈ Icc 0 H := by
  have hN : 0 < population n := by unfold population; positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).mpr ?_⟩
  rw [mul_comm]
  exact (Nat.cast_le.mpr (hit_le S H b n ω)).trans (Nat.floor_le (mul_nonneg hN.le hH))

/-- At clearance, all live labels are strictly inside, all deletions are outside,
and the historical record has no fractional contribution. -/
theorem recordAt_hit (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (hs : S.currentMass n ω (completed n H) < r b) (f : Point d → ℝ) :
    S.recordAt n ω (hitTime S H b n ω) (cutTest M (r b) f) =
      S.liveMean n ω (hit S H b n ω) f := by
  have hN : 0 < population n := by unfold population; positivity
  have hz (j : ℕ) (hj : j ∈ Finset.range (hit S H b n ω)) :
      cutTest M (r b) f (S.deleted n ω (j+1)) = 0 := by
    have hm := ((lt_hit_iff S H b n ω j).mp (Finset.mem_range.mp hj)).2
    exact ite_eq_right (hm.trans_eq (S.mass_deleted_succ n ω j).symm).not_gt
  have he (i : Label n) : cutTest M (r b) f (S.live n ω (hit S H b n ω) i) =
      f (S.live n ω (hit S H b n ω) i) :=
    ite_eq_left ((S.mass_live_le_currentMass n ω _ i).trans_lt ((hit_success_iff S H b n ω).mpr hs))
  simp only [AdaptiveRule.recordAt, hitTime, completed_grid, mul_div_cancel₀ _ hN.ne',
    sub_self, ite_true, S.recordMean_eq_liveMean_add_deleted, Finset.sum_eq_zero hz,
    zero_div, add_zero, AdaptiveRule.liveMean, he]

theorem recordAt_hit_one (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (hs : S.currentMass n ω (completed n H) < r b) :
    S.recordAt n ω (hitTime S H b n ω) (cutTest M (r b) (fun _ => 1)) = 1 := by
  rw [recordAt_hit S H b n ω hs]
  simp [AdaptiveRule.liveMean, Label]
  positivity

private theorem r_slope {H t b : ℝ} (ht : t ≤ H) (hb : b ≤ t) :
    (t - b) * r H ≤ r b - r t := by
  have he : r b = Real.exp (t-b) * r t := by unfold r; rw [← Real.exp_add]; ring_nf
  rw [he, ← sub_one_mul]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (t-b)])
    (Real.exp_le_exp.mpr (neg_le_neg ht)) (Real.exp_pos _).le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hb)))

/-- The scaled inverse error is bounded uniformly over levels by a single cutoff
supremum. On failure the lower bound uses the final incomplete cell. -/
theorem hitTime_bound {H b : ℝ} (hb : b ∈ Icc 0 H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Real.sqrt (population n) * |hitTime S H b n ω - b| ≤
      S.scaledCurrentCutoffSup n H ω / r H + 1 / Real.sqrt (population n) := by
  let T := hitTime S H b n ω
  let Q := S.scaledCurrentCutoffSup n H ω
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hs := Real.sqrt_pos.mpr hN
  have hr : 0 < r H := Real.exp_pos _
  have hT : T ∈ Icc 0 H := hitTime_mem S (hb.1.trans hb.2) b n ω
  have hQ : 0 ≤ Q := (S.scaledCurrentCutoffGrid_nonneg n H ω).trans
    (S.scaledCurrentCutoffGrid_le_sup n (hb.1.trans hb.2) ω)
  have hm (t : ℝ) (ht : t ∈ Icc 0 H) :
      Real.sqrt N * |S.currentMass n ω (completed n t) - r t| ≤ Q :=
    S.le_scaledCurrentCutoffSup n ω ht
  have hsplit : Real.sqrt N * (1/N) = 1 / Real.sqrt N := by
    field_simp
    exact Real.sq_sqrt hN.le
  rcases le_total T b with h|h
  · change Real.sqrt N * |T-b| ≤ Q / r H + 1 / Real.sqrt N
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    by_cases hq : S.currentMass n ω (completed n H) < r b
    · have hc := (hit_success_iff S H b n ω).mpr hq
      have hh := hm T hT
      rw [show completed n T = hit S H b n ω from completed_grid _ _] at hh
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ hr, mul_assoc]
      apply le_trans _ hh
      apply mul_le_mul_of_nonneg_left _ hs.le
      exact (r_slope hb.2 h).trans (by linarith [neg_le_abs (S.currentMass n ω (hit S H b n ω) - r T)])
    · have he : hit S H b n ω = completed n H := by
        refine (hit_le S H b n ω).eq_or_lt.resolve_right ?_
        intro hh
        have hc := (hit_success_iff S H b n ω).not.mpr hq
        exact (lt_irrefl _) ((lt_hit_iff S H b n ω _).mpr ⟨hh,le_of_not_gt hc⟩)
      apply le_add_of_nonneg_of_le (by positivity)
      rw [← hsplit]
      apply mul_le_mul_of_nonneg_left _ hs.le
      dsimp only [T,hitTime,N]
      rw [he, sub_div' hN.ne', div_le_div_iff_of_pos_right hN]
      have hw := mul_le_mul_of_nonneg_left hb.2 hN.le
      dsimp only [N] at hw
      unfold completed
      linarith [Nat.lt_floor_add_one (population n * H)]
  · change Real.sqrt N * |T-b| ≤ Q / r H + 1 / Real.sqrt N
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    by_contra! hm'
    have hh : b + Q / r H / Real.sqrt N < T := by
      rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hs, mul_comm]
      exact hm'
    obtain ⟨s,hbs,hst⟩ := exists_between hh
    have hbs' : b ≤ s := (le_add_of_nonneg_right (by positivity : 0 ≤ Q / r H / Real.sqrt N)).trans hbs.le
    have hst' : s ∈ Icc 0 H := ⟨hb.1.trans hbs', hst.le.trans hT.2⟩
    have hj : completed n s < hit S H b n ω := by
      rw [← Nat.cast_lt (α := ℝ)]
      apply lt_of_le_of_lt (Nat.floor_le (mul_nonneg hN.le hst'.1))
      rw [mul_comm]
      exact (lt_div_iff₀ hN).mp hst
    have hq := ((lt_hit_iff S H b n ω _).mp hj).2
    have hh' : Real.sqrt N * (s-b) ≤ Q / r H := by
      rw [le_div_iff₀ hr, mul_assoc]
      apply le_trans _ (hm s hst')
      exact mul_le_mul_of_nonneg_left ((r_slope hst'.2 hbs').trans
        ((sub_le_sub hq (le_refl (r s))).trans (le_abs_self _))) hs.le
    rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hs, mul_comm] at hbs
    exact hbs.not_ge hh'

end ParticleReview.AdaptiveRule
