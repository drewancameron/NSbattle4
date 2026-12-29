module

public import ParticleWideInnovation

/-! # Drift linearization integrated on the physical time interval

G4.58–60 on the logarithmic mesh. The local hypothesis concerns the
record at the left endpoint. Both the ratio p/Δ and the displacement
from the polygon are removed before integrating the row norms. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem Wide.driftResidualIntegrand_tendsto (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S K H f) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n =>
      lpNorm (driftResidualIntegrand S (K n) f s) 2 (runLaw M (K n))) atTop (𝓝 0) := by
  obtain ⟨A,_,hgap⟩ := Wide.record_sub_polygon_bound S K hp hrev hH
  obtain ⟨L,_,hD⟩ := drift_moment S K hp hrev hH
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, hlocal] with s hs h
  let g := refreshBackwardGenerator M S.moves s f
  obtain ⟨hg,bg⟩ := generator_properties S s hs.1 hf hb
  let δ n := fraction (K n) / step (K n) - 1
  let b n := Real.sqrt (fraction (K n)) * (2*(2*C)) + fraction (K n) * (A*(2*C))
  have hδ : Tendsto (fun n => |δ n| * (L*C)) atTop (𝓝 0) := by
    simpa [δ] using ((fraction_div_step_tendsto K hp).sub_const 1).abs.mul_const (L*C)
  have hB : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (hp.sqrt.mul_const (2*(2*C))).add (hp.mul_const (A*(2*C)))
  apply squeeze_zero (fun n => lpNorm_nonneg) _ (by simpa only [add_zero] using (hδ.add h).add hB)
  intro n
  let μ := runLaw M (K n)
  let j := completed (K n) s
  let D (ω : Noise M (K n)) := predictiveDrift S (K n) ω j f
  let X (ω : Noise M (K n)) := centeredRecord S (K n) ω j g
  let P (ω : Noise M (K n)) := polygon S (K n) ω s g
  obtain ⟨hm,hl⟩ := hD n j ((time_completed_le (K n) hs.1.le).trans hs.2.le) hf hb
  obtain ⟨hmP,hv⟩ := hgap n s ⟨hs.1.le,hs.2.le⟩ hg bg
  change MemLp (X-P) 2 μ at hmP
  change lpNorm (X-P) 2 μ ≤ b n at hv
  have he : driftResidualIntegrand S (K n) f s = δ n • D + (D-X) + (X-P) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, driftResidualIntegrand,
      cellDrift, P, X, D, j, g, δ]
    ring
  rw [he]
  apply (lpNorm_add_le' hmP (by norm_num)).trans
  refine add_le_add ((lpNorm_add_le (hm.const_smul (δ n)) (by norm_num)).trans ?_) hv
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _)) le_rfl

theorem driftResidualIntegrand_tendsto (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S K H f) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n =>
      lpNorm (driftResidualIntegrand S (K n) f s) 2 (runLaw M (K n))) atTop (𝓝 0) :=
  Wide.driftResidualIntegrand_tendsto S K (fraction_tendsto K hw) hrev hH hf hb hlocal

theorem driftResidual_moment (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, ∀ n s, s ∈ Ioo 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      lpNorm (driftResidualIntegrand S (K n) f s) 2 (runLaw M (K n)) ≤ L*C := by
  obtain ⟨D,_,hD⟩ := drift_moment S K hp hrev hH
  obtain ⟨X,_,hX⟩ := polygon_moment S K hp hrev hH
  refine ⟨D+2*X,?_⟩
  intro n s hs f hf C hb
  obtain ⟨hg,bg⟩ := generator_properties S s hs.1 hf hb
  obtain ⟨hm,hl⟩ := hD n _ ((time_completed_le (K n) hs.1.le).trans hs.2.le) hf hb
  have hx := (hX n s ⟨hs.1.le,hs.2.le⟩ hg bg).2
  have hr := div_nonneg (fraction_pos (K n)).le (step_pos (K n)).le
  apply (lpNorm_sub_le (hm.const_smul (fraction (K n) / step (K n))) (by norm_num)).trans
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hr]
  have hc := (div_le_one (step_pos (K n))).mpr (fraction_le_step (K n))
  exact (add_le_add ((mul_le_of_le_one_left lpNorm_nonneg hc).trans hl) hx).trans_eq (by ring)

def integratedRecordResidual {n : ℕ} (k : Width n) (ω : Noise M k) (t : ℝ) (f : Point d → ℝ) :=
  ∫ s in 0..t, driftResidualIntegrand S k f s ω

/-- The supremum over all terminal times is taken inside row L². -/
theorem Wide.integratedRecordResidual_tendsto_of_local (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S K H f) :
    Tendsto (fun n => lpNorm (supError H (fun ω v => integratedRecordResidual S (K n) ω v f))
      2 (runLaw M (K n))) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual S (K n) ω H f) 2
      (runLaw M (K n))) atTop (𝓝 0) := by
  let U := Ioo (0:ℝ) H
  let F (n : ℕ) (s : ℝ) := lpNorm (driftResidualIntegrand S (K n) f s) 2 (runLaw M (K n))
  obtain ⟨L,hL⟩ := driftResidual_moment S K hp hrev hH
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
  have hi : Tendsto (fun n => ∫ s in U, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => L*C) (fun n => ?_) (integrable_const _) (fun n => ?_)
      (Wide.driftResidualIntegrand_tendsto S K hp hrev hH hf hb hlocal)
    · simpa using h
    · obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular S (K n) H hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M (K n)) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le (hL n s hs hf hb)
  constructor
  · refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hi
    obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular S (K n) H hf hb
    exact (lpNorm_supError_primitive_le (runLaw M (K n)) hH _ hm hb').2
  · refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hi
    obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular S (K n) H hf hb
    simp only [integratedRecordResidual,intervalIntegral.integral_of_le hH, integral_Ioc_eq_integral_Ioo]
    exact lpNorm_setIntegral_le_setIntegral_lpNorm volume (runLaw M (K n)) measurableSet_Ioo
      (by simp) _ hm hb'

theorem integratedRecordResidual_tendsto_of_local (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S K H f) :
    Tendsto (fun n => lpNorm (supError H (fun ω v => integratedRecordResidual S (K n) ω v f))
      2 (runLaw M (K n))) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual S (K n) ω H f) 2
      (runLaw M (K n))) atTop (𝓝 0) :=
  Wide.integratedRecordResidual_tendsto_of_local S K (fraction_tendsto K hw) hrev hH hf hb hlocal

end ParticleReview.Growing
