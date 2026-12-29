module

public import ParticleOccupancyAlgebra
public import ParticleOccupancyCuts
public import ParticleOccupancyStop
public import ParticleOccupancySurvival
public import ParticleOccupancyWindow
import ConditionalBirth

/-! # Sufficient volume criterion for a moving set at the physical stop

Choose two fixed scaled cuts using the lower and upper tails of the
stopped maximum. Eventually each row has enough volume inside the first
cut for persistent entrance, or so little volume missing from the second
cut that it is unlikely ever to have been visited. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {D : ℕ → Set (Point d)}

private theorem scale_cancel (n : ℕ) (p : ℝ) (δ : ℝ) :
    population n * occupancyScale n δ * p * (log (1 / δ) / occupancyScale n δ) =
      population n * p * log (1 / δ) := by
  have hr := occupancyScale_pos n δ
  field_simp

/-- The two alternatives may be witnessed at different fixed cuts and
may alternate from row to row. -/
theorem occupancy_choice (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hcondition : OccupancyCondition M δ D) {a b K η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (hη : 0 < η) :
    ∀ᶠ n in atTop,
      K ≤ population n * M.prior.real (occupancyInside M δ D a n) * log (1 / δ n) ∨
      population n * M.prior.real (occupancyOutside M δ D b n) * log (1 / δ n) ≤ η := by
  let X (n : ℕ) := log (1 / δ n) / occupancyScale n (δ n)
  let A (u : ℝ) (n : ℕ) :=
    population n * occupancyScale n (δ n) * M.prior.real (occupancyInside M δ D u n)
  let B (u : ℝ) (n : ℕ) :=
    population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D u n)
  have hB (u n) : 0 ≤ B u n := mul_nonneg (occupancyNorm_pos ..).le measureReal_nonneg
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    filter_upwards [(occupancy_log hδ hd).eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg hn (occupancyScale_pos ..).le
  have hsum (u : ℝ) (hu : 0 < u) : ∀ᶠ n in atTop, A u n + B u n = u :=
    (occupancy_volume M δ hD hu).mono (fun _ h => h.2.2)
  have hlim (u : ℝ) (hu : 0 < u) :
      Tendsto (fun n => B u n * exp (-(A u n * X n))) atTop (𝓝 0) := by
    simpa only [A,B,X,scale_cancel] using hcondition u hu
  simpa only [A,B,X,scale_cancel] using occupancy_alternative hB hX hsum hlim ha hb hK hη

private theorem outside_once {n : ℕ} {b η H : ℝ} (hH : 0 < H)
    (hD : ∀ n, MeasurableSet (D n))
    (havoid : exp (-(H * (η/H))) ≤ (runLaw M.toSamplerData n).real {ω |
      ∀ l ≤ completed n (2 * log (1 / δ n)), ∀ i,
        live M.toSamplerData n ω l i ∉ occupancyOutside M δ D b n}) :
    (runLaw M.toSamplerData n).real {ω | ¬ ∀ l ≤ completed n (2 * log (1 / δ n)), ∀ i,
      live M.toSamplerData n ω l i ∉ occupancyOutside M δ D b n} ≤ η := by
  have hm : MeasurableSet {ω | ∀ l ≤ completed n (2 * log (1 / δ n)), ∀ i,
      live M.toSamplerData n ω l i ∉ occupancyOutside M δ D b n} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter
      fun _ => (measurable_live M.toSamplerData n l).eval
        (measurable_occupancyOutside M δ hD b n).compl
  rw [← Set.compl_ofPred,probReal_compl_eq_one_sub hm]
  rw [mul_div_cancel₀ _ hH.ne'] at havoid
  linarith only [havoid,add_one_le_exp (-η)]

theorem occupancy_sufficient (hD : ∀ n, MeasurableSet (D n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hupper : ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | a / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ η)
    (hcondition : OccupancyCondition M δ D) : ModePresent M δ D := by
  obtain ⟨c,hc,h⟩ := gaussian_mode_bound M
  obtain ⟨C,_,hentry⟩ := h 1 one_pos
  obtain ⟨H,hH,havoid⟩ := occupancy_avoid M hδ hd
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  rw [ModePresent,Metric.tendsto_nhds]
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η + (η + η) < ε := by unfold η; linarith only [hε]
  obtain ⟨a,ha,hl⟩ := occupancy_lower M hδ hd hη
  obtain ⟨b,hb,hu⟩ := hupper η hη
  have ht : Tendsto (fun K => exp (-(c*K))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  obtain ⟨K,hK,hcost⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hη)).exists
  have hchoice := occupancy_choice M hD hδ hd hcondition ha hb hK (div_pos hη hH)
  filter_upwards [hchoice,hl,hu,hd.eventually_lt_const (show 0 < r 12 from exp_pos _),
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C).eventually_le_const hη,
    occupancy_volume M δ hD hb,
    (occupancy_late M hδ hd).eventually_le_const hη,havoid (η/H) (div_pos hη hH).le]
      with n hcase hl' hu' hd' hroot hb' hlate havoid'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  apply lt_of_le_of_lt _ hsmall
  rcases hcase with hi|ho
  · have he := hentry n (a := a / (population n * occupancyScale n (δ n)))
      (measurable_occupancyInside M δ hD a n) (fun _ hx => hx.2) (hδ n) hd'
    rw [pow_one] at he
    have hx := (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hi hc.le))).trans hcost
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      (add_le_add hl' (he.trans (add_le_add hroot hx))))
    intro ω hw
    rcases lt_or_ge (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)))
        (a / (population n * occupancyScale n (δ n))) with hq|hq
    · exact Or.inl hq
    exact Or.inr ⟨hq,fun i hi => hw i hi.1⟩
  · have he := havoid' (measurable_occupancyOutside M δ hD b n)
      (fun _ hx => lt_trans hx.1 hb'.1) ho
    have hx := outside_once M hH hD he
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      (add_le_add hu' ((measureReal_union_le ..).trans (add_le_add hlate hx))))
    intro ω hw
    refine or_iff_not_imp_left.mpr fun hq => or_iff_not_imp_left.mpr fun hk hnone => ?_
    let i : Label n := ⟨0,by omega⟩
    exact hnone _ (not_lt.mp hk) i
      ⟨(mass_live_le_currentMass M n ω _ i).trans_lt (lt_of_not_ge hq),hw i⟩

end ParticleReview.Shrinking
