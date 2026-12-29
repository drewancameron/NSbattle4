module

public import ParticleTimeWideStep
public import CopyMultiplicity
import RefreshGaussianRows
import KernelComparison

/-! # Lower bounds for history-dependent births after the order is known -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ}

def timeBirthSum (j : ℕ) (ω : Noise M.toSamplerData n) (B : Set (Point d)) : ℝ :=
  let X := live M.toSamplerData n ω j
  let v := victim M.toSamplerData X (ω.2 j).1
  ∑ a : Fin (n+1), replacementTest M (M.mass (X v)) (B.indicator (fun _ => 1))
    (X (v.succAbove a))

theorem time_travel_birth {c : ℝ} (j : ℕ)
    (B : Noise M.toSamplerData n → Set (Point d))
    (hB : MeasurableSet[(completedFiltration M.toSamplerData n j).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ B p.1})
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[deletionSigma M.toSamplerData n j] A)
    (hm : ∀ᵐ ω ∂runLaw M.toSamplerData n, ω ∈ A → c ≤ timeBirthSum M j ω (B ω) / (n+1:ℝ)) :
    c * (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
      (A ∩ {ω | birth M.toSamplerData n ω (j+1) ∈ B ω}) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let E := {ω | birth D n ω (j+1) ∈ B ω}
  let f (ω : Noise D n) := (B ω).indicator (fun _ => (1:ℝ))
  have hb (ω y) : |f ω y| ≤ 1 := by by_cases h : y ∈ B ω <;> simp [f,h]
  have hG := (deletionSigma_le_completed_succ D n j).trans ((completedFiltration D n).le _)
  have hE : MeasurableSet E := hB.preimage
    ((measurable_id.mono le_rfl ((completedFiltration D n).le j)).prodMk
      ((measurable_birth_at_completion D n j).mono ((completedFiltration D n).le _) le_rfl))
  have hI : Integrable (E.indicator (1 : Noise D n → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have ht : MeasurableSet[(deletionSigma D n j).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ B p.1} :=
    hB.preimage ((measurable_fst.mono le_rfl (completed_le_deletionSigma D n j)).prodMk
      measurable_snd)
  have hc := condExp_seedBirth (RefreshSchedule.gaussian M) n j
    (fun w _ => f w) (fun _ => measurable_const.indicator ht) (fun w _ => hb w)
  simp only [RefreshSchedule.gaussian_birth] at hc
  rw [← integral_indicator_one ((hG _ hA).inter hE),← Set.indicator_indicator,
    integral_indicator (hG _ hA),← setIntegral_condExp hG hI hA,
    mul_comm,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem (hG _ hA),
    ae_restrict_of_ae hm] with ω hω hw h
  have hf : Measurable (f ω) := measurable_const.indicator
    (hB.preimage (measurable_const.prodMk measurable_id))
  refine le_trans ?_ hω.ge
  simp only [seedBirthMean,RefreshSchedule.gaussian_live,RefreshSchedule.gaussian_moves,
    refreshProduct_gaussian_eq_replacementTest M _ _ hf (hb ω)]
  exact h hw

theorem time_travel_sum_single {j : ℕ} (ω : Noise M.toSamplerData n)
    {B : Set (Point d)} (i : Label n)
    (hi : i ≠ victim M.toSamplerData (live M.toSamplerData n ω j) (ω.2 j).1) :
    let X := live M.toSamplerData n ω j
    let v := victim M.toSamplerData X (ω.2 j).1
    replacementTest M (M.mass (X v)) (B.indicator (fun _ => 1)) (X i) ≤
      timeBirthSum M j ω B := by
  intro X v
  let f := B.indicator (fun _ => (1:ℝ))
  have hn (k : ℕ) : 0 ≤ (attemptTest M (M.mass (X v)))^[k] f := by
    induction k with
    | zero => exact fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M _ ih
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hi
  unfold timeBirthSum
  rw [← ha]
  exact Finset.single_le_sum (fun b _ => hn M.T (X (v.succAbove b))) (Finset.mem_univ a)

end ParticleReview.Shrinking
