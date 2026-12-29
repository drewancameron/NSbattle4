module

public import ParticleTimeTravelMotionRaw
public import ParticleSeed
import all ParticleSeed
import all ConditionalBirth
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Conditional expectation of the raw exponential times a parent weight

The parent weights may be unbounded. Each is integrable and known when
the deletion order is revealed. The original fresh seed code remains
uniform across all survivors, including all tied survivors.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem motion_product (D : SamplerData d) (n j : ℕ)
    (X : Noise D n → ℝ) (hx : Measurable[deletionSigma D n j] X)
    (hi : Integrable X (runLaw D n)) (Y : Fresh D n → ℝ)
    (hy : Measurable Y) (hj : Integrable Y (freshLaw D n)) :
    Integrable (fun ω => X ω * Y (ω.2 j).2) (runLaw D n) ∧
    (∫ ω, X ω * Y (ω.2 j).2 ∂runLaw D n) =
      (∫ ω, X ω ∂runLaw D n) * ∫ z, Y z ∂freshLaw D n := by
  let past := deletionHistory D n j
  let g := X ∘ pastSection D n j
  have hg : Measurable g := hx.comp (measurable_pastSection D n j)
  have he : g ∘ past = X := funext fun _ => hx.factorsThrough (pastSection_eq D n j _)
  have hp := history_fresh_preserving D n j
  have hh : MeasurePreserving past (runLaw D n) (pastLaw D n j) :=
    (measurePreserving_fst (μ := pastLaw D n j) (ν := freshLaw D n)).comp hp
  have hgi : Integrable g (pastLaw D n j) := (hh.integrable_comp hg.aestronglyMeasurable).mp
    (he.symm ▸ hi)
  rw [← he]
  refine ⟨hp.integrable_comp_of_integrable (hgi.mul_prod hj),?_⟩
  have hm : Measurable (fun z : DeletionHistory D n j × Fresh D n => g z.1 * Y z.2) :=
    (hg.comp measurable_fst).mul (hy.comp measurable_snd)
  exact (integral_pullback hp hm).trans ((integral_prod_mul g Y).trans
    (congrArg (fun r => r * ∫ z, Y z ∂freshLaw D n) (integral_pullback hh hg).symm))

private theorem motion_code (n j : ℕ) (a : Fin (n+1))
    (X : Noise M.toSamplerData n → ℝ) (hx : Measurable[deletionSigma M.toSamplerData n j] X)
    (hi : Integrable X (runLaw M.toSamplerData n)) :
    let Y := fun ω : Noise M.toSamplerData n =>
      (if (ω.2 j).2.1 = a then (1:ℝ) else 0) * exp (timeMotionRaw M (ω.2 j).2.2)
    Integrable (fun ω => X ω * Y ω) (runLaw M.toSamplerData n) ∧
    (∫ ω, X ω * Y ω ∂runLaw M.toSamplerData n) =
      (∫ ω, X ω ∂runLaw M.toSamplerData n) * (timeMotionCost M / (n+1:ℝ)) := by
  let D := M.toSamplerData
  let f := fun b : Fin (n+1) => if b = a then (1:ℝ) else 0
  let g := fun e : Fin M.T → Point d × ℝ => exp (timeMotionRaw M e)
  let Y := fun v : Fresh D n => f v.1 * g v.2
  have hf : Integrable f (uniformFinite (Fin (n+1))) := .of_finite
  have hy : Measurable Y := ((measurable_of_countable f).comp measurable_fst).mul
    ((measurable_timeMotionRaw M).exp.comp measurable_snd)
  have h := motion_product D n j X hx hi Y hy (hf.mul_prod (integrable_exp_timeMotionRaw M))
  have he : (∫ v, Y v ∂freshLaw D n) = timeMotionCost M / (n+1:ℝ) := by
    refine (integral_prod_mul f g (μ := uniformFinite (Fin (n+1)))
      (ν := Measure.pi fun _ : Fin M.T => M.proposal.prod unitDraw)).trans ?_
    unfold g
    rw [integral_exp_timeMotionRaw,integral_uniform_seed]
    simp [f,div_eq_inv_mul]
  rw [he] at h
  exact h

/-- Fresh seed averaging for an integrable history-dependent weight,
with the raw exponential of all proposals at the birth. -/
theorem time_motion_fresh (n j : ℕ) (W : Fin (n+1) → Noise M.toSamplerData n → ℝ)
    (hm : ∀ a, Measurable[deletionSigma M.toSamplerData n j] (W a))
    (hi : ∀ a, Integrable (W a) (runLaw M.toSamplerData n))
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[deletionSigma M.toSamplerData n j] A) :
    let Y := fun ω => W (ω.2 j).2.1 ω * exp (timeMotionRaw M (ω.2 j).2.2)
    Integrable Y (runLaw M.toSamplerData n) ∧
    (∫ ω in A, Y ω ∂runLaw M.toSamplerData n) =
      (∫ ω in A, ∑ a, W a ω ∂runLaw M.toSamplerData n) * (timeMotionCost M / (n+1:ℝ)) := by
  intro Y
  let P := runLaw M.toSamplerData n
  let V := fun (a : Fin (n+1)) (ω : Noise M.toSamplerData n) =>
    (if (ω.2 j).2.1 = a then (1:ℝ) else 0) * exp (timeMotionRaw M (ω.2 j).2.2)
  have h : Y = fun ω => ∑ a, W a ω * V a ω := by
    ext ω
    simp [Y,V,ite_mul]
  have ha : MeasurableSet A := (deletionSigma_le_completed_succ M.toSamplerData n j).trans
    ((completedFiltration M.toSamplerData n).le _) _ hA
  have hw (a) : Integrable (fun ω => W a ω * V a ω) P :=
    (motion_code M n j a _ (hm a) (hi a)).1
  rw [h]
  refine ⟨integrable_finsetSum _ (fun a _ => hw a),?_⟩
  rw [integral_finsetSum _ (fun a _ => (hw a).restrict),
    integral_finsetSum _ (fun a _ => (hi a).restrict),Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := (motion_code M n j a _ ((hm a).indicator hA) ((hi a).indicator ha)).2
  rw [integral_indicator ha] at he
  refine Eq.trans ?_ he
  rw [← integral_indicator ha]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by by_cases hω : ω ∈ A <;> simp [hω,V]

end ParticleReview.Shrinking
