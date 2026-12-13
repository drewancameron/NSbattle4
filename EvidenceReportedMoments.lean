module

public import EvidenceResponseVariance
public import Solution
import WeakMomentConvergence
public import EvidenceReportedMomentBound

/-! # Bias and variance of the strictly stopped completed evidence

A fourth moment bound on the original rows upgrades the stopped evidence CLT
to convergence of both moments of the root-population fluctuation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace NestedSampling
variable {d m l : ℕ}

private theorem integrable_fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : MemLp X 4 μ) :
    Integrable (fun ω => (X ω ^ 2) ^ 2) μ := by
  have e : Even 4 := ⟨2, rfl⟩
  simpa only [Real.norm_eq_abs, e.pow_abs, ← pow_mul] using h.integrable_norm_pow' (p := 4)

private theorem gaussian_moments_of_fourth_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ} {v : ℝ≥0}
    (h : TendstoInDistribution X atTop id P (gaussianReal 0 v))
    {B : ℝ} (hB : ∀ n, MemLp (X n) 4 (P n) ∧ (∫ ω, X n ω ^ 4 ∂P n) ≤ B) :
    Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 0) ∧
      Tendsto (fun n => variance (X n) (P n)) atTop (𝓝 (v : ℝ)) := by
  let Q := gaussianReal 0 v
  have h2 n : MemLp (X n) 2 (P n) := (hB n).1.mono_exponent (by norm_num)
  have hZ2 : MemLp id 2 Q := memLp_id_gaussianReal' _ (by simp)
  have hZ4 : MemLp id 4 Q := memLp_id_gaussianReal' _ (by simp)
  have hi4 (n) := integrable_fourth (hB n).1
  have h2B (n) : (∫ ω, X n ω ^ 2 ∂P n) ≤ 1 + B := by
    have hb : ∀ ω, X n ω ^ 2 ≤ 1 + (X n ω ^ 2) ^ 2 := fun ω => by
      nlinarith [sq_nonneg (X n ω ^ 2 - 1)]
    have hi := integral_mono (h2 n).integrable_sq ((integrable_const 1).add (hi4 n)) hb
    refine hi.trans ?_
    change (∫ x, 1 + (X n x ^ 2)^2 ∂P n) ≤ _
    rw [integral_add (integrable_const 1) (hi4 n)]
    simpa only [integral_const, probReal_univ, one_smul, ← pow_mul] using
      add_le_add_right (hB n).2 1
  have hm := tendsto_integral_of_dist_and_sq_bound h
    (fun n => (h2 n).integrable one_le_two) (hZ2.integrable one_le_two)
    (fun n => (h2 n).integrable_sq) hZ2.integrable_sq h2B
  have hs := tendsto_integral_of_dist_and_sq_bound
    (h.continuous_comp (g := fun x : ℝ => x ^ 2) (continuous_id.pow 2))
    (fun n => (h2 n).integrable_sq) hZ2.integrable_sq hi4 (integrable_fourth hZ4)
    (fun n => by simpa only [Function.comp_apply, ← pow_mul] using (hB n).2)
  have hm0 : Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 0) := by
    simpa only [id_eq, integral_id_gaussianReal] using hm
  refine ⟨hm0, ?_⟩
  have hv := hs.sub (hm.pow 2)
  have he : (∫ x : ℝ, x ^ 2 ∂Q) - (∫ x : ℝ, x ∂Q) ^ 2 = v := by
    calc
      _ = variance id Q := (variance_eq_sub hZ2).symm
      _ = _ := variance_id_gaussianReal
  dsimp only [Q] at he
  simpa only [Function.comp_apply, id_eq, he, variance_eq_sub (h2 _), Pi.pow_apply] using hv

/-- The original row bias is little-o of the inverse square root of the population,
and its variance, scaled by the population, tends to the positive evidence diagonal
at the deterministic crossing. The reported total is evaluated at the uncapped strict hit. -/
theorem stoppedEvidence_bias_variance_tendsto (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    Tendsto (fun n => Real.sqrt (population n) * ((∫ ω, stoppedTotal M hδ n ω ∂runLaw M.toSamplerData n)
      - M.evidence)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (stoppedTotal M hδ n) (runLaw M.toSamplerData n))
      atTop (𝓝 (limitCov M F t .evidence t .evidence)) := by
  obtain ⟨_, _, _, _, _, _, _, hstop⟩ := generalJointCLT M F (t+1) (by linarith)
  obtain ⟨u, _, _, hu, _, _, hc⟩ := hstop δ hδ
  obtain rfl := hu t ht heq
  obtain ⟨_, hclt⟩ := hc (by linarith)
  obtain ⟨B, hB⟩ := stoppedEvidence_fourthMoment_bound M F hδ
  obtain ⟨hm,hv⟩ := gaussian_moments_of_fourth_bound hclt hB
  have hN (n : ℕ) : 0 < population n := by unfold population; positivity
  refine ⟨hm.congr (fun n => ?_), ?_⟩
  · let μ := runLaw M.toSamplerData n
    let c := Real.sqrt (population n)
    have hc : c ≠ 0 := (Real.sqrt_pos.mpr (hN n)).ne'
    have hi : Integrable (fun ω => c * (stoppedTotal M hδ n ω - M.evidence)) μ :=
      (hB n).1.integrable (by norm_num)
    have hz : Integrable (stoppedTotal M hδ n) μ :=
      ((hi.const_mul c⁻¹).add (integrable_const M.evidence)).congr <| ae_of_all _ (fun ω => by
        dsimp only [Pi.add_apply]
        field_simp
        ring)
    change (∫ ω, c * (stoppedTotal M hδ n ω - M.evidence) ∂μ) = _
    rw [integral_const_mul, integral_sub hz (integrable_const _), integral_const,
      probReal_univ, one_smul]
  · simpa only [variance_const_mul, variance_sub_const
      (measurable_stoppedTotal M hδ _).aestronglyMeasurable,
      Real.sq_sqrt (hN _).le, Real.coe_toNNReal _ (limitCov_evidence_pos M F ht.le).le] using hv

end NestedSampling
