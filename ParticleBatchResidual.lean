module

public import ParticleBatchResidualBound

/-! # Drift linearization integrated on the physical time interval

G4.58–60 on the logarithmic mesh. The local hypothesis concerns the
record at the left endpoint. Both the ratio p/Δ and the displacement
from the polygon are removed before integrating the row norms. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The exceptional times may depend on this deterministic mark. -/
def LocalDriftConvergence (H : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n => lpNorm (fun ω =>
    predictiveDrift S n ω (completed n s) f -
      centeredRecord S n ω (completed n s) (refreshBackwardGenerator M S.moves s f))
        2 (runLaw M n)) atTop (𝓝 0)

theorem driftResidualIntegrand_tendsto (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S H f) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n =>
      lpNorm (driftResidualIntegrand S n f s) 2 (runLaw M n)) atTop (𝓝 0) := by
  obtain ⟨K,_,hD⟩ := drift_moment S hrev hH
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, hlocal] with s hs h
  let g := refreshBackwardGenerator M S.moves s f
  obtain ⟨hg,bg⟩ := generator_properties S s hs.1 hf hb
  let δ n := fraction n / step n - 1
  let b n := 4*(2*C) / Real.sqrt (population (n+1))
  have hδ : Tendsto (fun n => |δ n| * (K*C)) atTop (𝓝 0) := by
    simpa [δ] using (fraction_div_step_tendsto.sub_const 1).abs.mul_const (K*C)
  have hB : Tendsto b atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop _
  apply squeeze_zero (fun n => lpNorm_nonneg) _ (by simpa only [add_zero] using (hδ.add h).add hB)
  intro n
  let μ := runLaw M n
  let j := completed n s
  let D (ω : Noise M n) := predictiveDrift S n ω j f
  let X (ω : Noise M n) := centeredRecord S n ω j g
  let P (ω : Noise M n) := polygon S n ω s g
  obtain ⟨hm,hl⟩ := hD n j ((time_completed_le n hs.1.le).trans hs.2.le) hf hb
  have hgap (ω) : |(X-P) ω| ≤ b n := by
    rw [Pi.sub_apply, abs_sub_comm]
    exact abs_polygon_sub_record_le S n ω hs.1.le bg
  have hmX : Measurable X := measurable_const.mul ((measurable_recordMean S n j hg).sub_const _)
  have hmP : MemLp (X-P) 2 μ := .of_bound
    (hmX.sub (measurable_polygon S n s hg)).aestronglyMeasurable _ (ae_of_all _ hgap)
  have hbn : 0 ≤ b n := by have := (abs_nonneg _).trans (hb 0); unfold b; positivity
  have hv : lpNorm (X-P) 2 μ ≤ b n := (lpNorm_mono_real (memLp_const _) hgap).trans_eq
    (by simp [Real.norm_eq_abs, abs_of_nonneg hbn])
  have he : driftResidualIntegrand S n f s = δ n • D + (D-X) + (X-P) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, driftResidualIntegrand,
      cellDrift, P, X, D, j, g, δ]
    ring
  rw [he]
  apply (lpNorm_add_le' hmP (by norm_num)).trans
  refine add_le_add ((lpNorm_add_le (hm.const_smul (δ n)) (by norm_num)).trans ?_) hv
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _)) le_rfl

theorem driftResidual_moment (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, ∀ n s, s ∈ Ioo 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      lpNorm (driftResidualIntegrand S n f s) 2 (runLaw M n) ≤ K*C := by
  obtain ⟨D,_,hD⟩ := drift_moment S hrev hH
  obtain ⟨X,_,hX⟩ := polygon_moment S hrev hH
  refine ⟨D+2*X,?_⟩
  intro n s hs f hf C hb
  obtain ⟨hg,bg⟩ := generator_properties S s hs.1 hf hb
  obtain ⟨hm,hl⟩ := hD n _ ((time_completed_le n hs.1.le).trans hs.2.le) hf hb
  have hx := (hX n s ⟨hs.1.le,hs.2.le⟩ hg bg).2
  have hr := div_nonneg (fraction_pos n).le (step_pos n).le
  apply (lpNorm_sub_le (hm.const_smul (fraction n / step n)) (by norm_num)).trans
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hr]
  have hc := (div_le_one (step_pos n)).mpr (fraction_le_step n)
  exact (add_le_add ((mul_le_of_le_one_left lpNorm_nonneg hc).trans hl) hx).trans_eq (by ring)

def integratedRecordResidual (n : ℕ) (ω : Noise M n) (t : ℝ) (f : Point d → ℝ) :=
  ∫ s in 0..t, driftResidualIntegrand S n f s ω

/-- The supremum over all terminal times is taken inside row L². -/
theorem integratedRecordResidual_tendsto_of_local (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S H f) :
    Tendsto (fun n => lpNorm (supError H (fun ω v => integratedRecordResidual S n ω v f))
      2 (runLaw M n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual S n ω H f) 2
      (runLaw M n)) atTop (𝓝 0) := by
  let U := Ioo (0:ℝ) H
  let F (n : ℕ) (s : ℝ) := lpNorm (driftResidualIntegrand S n f s) 2 (runLaw M n)
  obtain ⟨K,hK⟩ := driftResidual_moment S hrev hH
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
  have hi : Tendsto (fun n => ∫ s in U, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => K*C) (fun n => ?_) (integrable_const _) (fun n => ?_)
      (driftResidualIntegrand_tendsto S hrev hH hf hb hlocal)
    · simpa using h
    · obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular S n H hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M n) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le (hK n s hs hf hb)
  constructor
  · refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hi
    obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular S n H hf hb
    exact (lpNorm_supError_primitive_le (runLaw M n) hH _ hm hb').2
  · refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hi
    obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular S n H hf hb
    simp only [integratedRecordResidual,intervalIntegral.integral_of_le hH, integral_Ioc_eq_integral_Ioo]
    exact lpNorm_setIntegral_le_setIntegral_lpNorm volume (runLaw M n) measurableSet_Ioo
      (by simp) _ hm hb'

end ParticleReview.Batch
