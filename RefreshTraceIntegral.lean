module

public import RefreshCutResidual
public import ResidualTimeIntegral

/-! # Integrated scalar shell residual for scheduled rows (G4.57) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The mass strip runs from the completed grid reference to the current cutoff.
The linear term uses the trace at the observation time. -/
def gridTraceIntegrand (n : ℕ) (f : Point d → ℝ) (s : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  if s = 0 then 0 else
    gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f

theorem scaledCurrentCutoffGrid_le_sqrt (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    S.scaledCurrentCutoffGrid n H ω ≤ sqrt (population n) := by
  apply ciSup_le
  intro j
  have hq := S.currentMass_bounds n ω j
  have hr : r ((j.val:ℝ) / population n) ∈ Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by unfold population; exact neg_nonpos.mpr (by positivity))⟩
  exact mul_le_of_le_one_right (sqrt_nonneg _)
    (abs_sub_le_iff.mpr ⟨(sub_le_self _ hr.1).trans hq.2,(sub_le_self _ hq.1).trans hr.2⟩)

private theorem measurable_gridTraceResidual_joint (n : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun p : (Noise M.toSamplerData n × ℝ) × ℕ =>
      gridTraceResidual M n ((p.2:ℝ)/population n) (S.currentMass n p.1.1 p.2) p.1.2 f) := by
  apply measurable_from_prod_countable_left
  intro j
  let u := (j:ℝ)/population n
  let Ω := Noise M.toSamplerData n
  have h₁ : Measurable (fun p : Ω × ℝ =>
      gridTraceResidual M n u (S.currentMass n p.1 j) 0 f) :=
    (S.measurable_gridTraceResidual n j u 0 hf).comp measurable_fst
  have h₂ : Measurable (fun p : Ω × ℝ =>
      sqrt (population n) / r u * ((S.currentMass n p.1 j - r u) * p.2)) :=
    ((((S.measurable_currentMass n j).comp measurable_fst).sub_const _).mul measurable_snd).const_mul _
  convert h₁.sub h₂ using 1
  funext p
  simp [gridTraceResidual,u,mul_sub]


/-- Joint measurability and a deterministic finite-row bound on the integration interval. -/
theorem gridTraceIntegrand_regular (n : ℕ) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : Ioo (0:ℝ) H × Noise M.toSamplerData n =>
      S.gridTraceIntegrand n f p.1 p.2) ∧
    ∀ s ∈ Ioo 0 H, ∀ ω, |S.gridTraceIntegrand n f s ω| ≤ exp H * (2*C) * sqrt (population n) := by
  let U := Ioo (0:ℝ) H
  let Ω := Noise M.toSamplerData n
  obtain ⟨x,hx⟩ := M.minimum_zero
  have ht : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hr : Measurable (fun p : U × Ω => r (p.1:ℝ)) := Real.measurable_exp.comp ht.neg
  let a (p : U × Ω) : Ioo (0:ℝ) 1 := ⟨r p.1,exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr p.1.2.1)⟩
  have hc : Measurable (fun p : U × Ω => tau M (r p.1) f) := by
    change Measurable (fun p => tau M (a p) f)
    simp_rw [M.tau_eq_massAngularTrace hx]
    exact M.measurable_massAngularTrace hx (a := a) hr.subtype_mk (f := fun _ => f)
      (hf.comp measurable_snd)
  have hj : Measurable (fun p : U × Ω => completed n p.1) := (measurable_const.mul ht).nat_floor
  constructor
  · have he (p : U × Ω) : (p.1:ℝ) ≠ 0 := p.1.2.1.ne'
    have hz : Measurable (fun p : U × Ω => ((p.2,tau M (r p.1) f),completed n p.1)) :=
      (measurable_snd.prodMk hc).prodMk hj
    have hm := (S.measurable_gridTraceResidual_joint n hf).comp
      (f := fun p : U × Ω => ((p.2,tau M (r p.1) f),completed n p.1)) hz
    convert hm using 1
    funext p
    rw [gridTraceIntegrand,ite_eq_right (he p)]
    rfl
  · intro s hs ω
    have hC := (abs_nonneg _).trans (hb 0)
    rw [gridTraceIntegrand,ite_eq_right hs.1.ne']
    exact (S.abs_gridTraceResidual_global n ω hs hf hb).trans
      (mul_le_mul_of_nonneg_left (S.scaledCurrentCutoffGrid_le_sqrt n H ω) (by positivity))

/-- G4.57 for every fixed bounded Borel test. Both the integrated row norms and
the row norm of the time supremum tend to zero on the original run. -/
theorem integratedGridTraceResidual_tendsto_of_borel (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ s in Ioo 0 H,
      lpNorm (S.gridTraceIntegrand n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (supError H (fun ω v => ∫ s in 0..v, S.gridTraceIntegrand n f s ω))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let U := Ioo (0:ℝ) H
  let F (n : ℕ) (s : ℝ) := lpNorm (S.gridTraceIntegrand n f s) 2 (runLaw M.toSamplerData n)
  obtain ⟨B,_,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hQ
  have hC := (abs_nonneg _).trans (hb 0)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
  have hi : Tendsto (fun n => ∫ s in U, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => exp H * (2*C) * B) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · simpa using h
    · obtain ⟨hm,hb'⟩ := S.gridTraceIntegrand_regular n H hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (show 0 ≤ F n s from lpNorm_nonneg)]
      apply (lpNorm_mono_real ((hQ n).2.2.1.const_smul (exp H * (2*C))) (fun ω => ?_)).trans
      · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hQ n).2.2.2 (by positivity)
      · rw [gridTraceIntegrand,ite_eq_right hs.1.ne']
        exact S.abs_gridTraceResidual_global n ω hs hf hb
    · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo,
        S.ae_tendsto_lpNorm_gridTraceResidual hrev H hf hb] with s hs h
      have he (n : ℕ) : S.gridTraceIntegrand n f s = fun ω =>
          gridTraceResidual M n ((completed n s:ℝ)/population n)
            (S.currentMass n ω (completed n s)) (tau M (r s) f) f := by
        funext ω
        rw [gridTraceIntegrand,ite_eq_right hs.1.ne']
      simpa [F,he] using h 2 (by decide)
  refine ⟨hi,squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hi⟩
  obtain ⟨hm,hb'⟩ := S.gridTraceIntegrand_regular n H hf hb
  exact (lpNorm_supError_primitive_le _ hH (S.gridTraceIntegrand n f) hm hb').2

end NestedSampling.RefreshSchedule
