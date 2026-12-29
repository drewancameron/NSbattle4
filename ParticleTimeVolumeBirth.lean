module

public import ParticleTimeWideStep
public import ParticleTimeVolumeGauge
import RefreshGaussianRows
import CopyMultiplicity

/-! # A small improvement at the highest live likelihood

A strict record cannot be inherited from any survivor. If it lies in a
prescribed volume shell, at least one of the attempted displacements
proposed a point in that shell. The spatial envelope charges each
attempt, uniformly over the seed, deletion threshold and fresh order.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem volume_birth_bound (B : Point d → Set (Point d))
    (hB : MeasurableSet {p : Point d × Point d | p.2 ∈ B p.1})
    (hfin : ∀ x, volume (B x) ≠ ⊤) {u : ℝ} (hvol : ∀ x, volume.real (B x) ≤ u)
    (n j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hout : ∀ ω ∈ A, ∀ a, live M.toSamplerData n ω j a ∉ B (live M.toSamplerData n ω j i)) :
    (runLaw M.toSamplerData n).real (A ∩ {ω |
      birth M.toSamplerData n ω (j+1) ∈ B (live M.toSamplerData n ω j i)}) ≤
        replacementSpatialConstant M * u * (runLaw M.toSamplerData n).real A := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let X (ω : Noise D n) := live D n ω j i
  let E := {ω | birth D n ω (j+1) ∈ B (X ω)}
  let f (ω : Noise D n) := (B (X ω)).indicator (fun _ => (1:ℝ))
  have hb (ω y) : |f ω y| ≤ 1 := by by_cases h : y ∈ B (X ω) <;> simp [f,h]
  have hG := (deletionSigma_le_completed_succ D n j).trans ((completedFiltration D n).le _)
  have hA' : MeasurableSet[deletionSigma D n j] A := completed_le_deletionSigma D n j _ hA
  have hX : Measurable[deletionSigma D n j] X :=
    (measurable_pi_apply i).comp (measurable_live_deletionHistory D n j)
  have hE : MeasurableSet E := hB.preimage
    ((hX.mono hG le_rfl).prodMk ((measurable_birth_at_completion D n j).mono
      ((completedFiltration D n).le _) le_rfl))
  have hI : Integrable (E.indicator (1 : Noise D n → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have ht : MeasurableSet[(deletionSigma D n j).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ B (X p.1)} :=
    hB.preimage ((hX.comp measurable_fst).prodMk measurable_snd)
  have hc := condExp_seedBirth (RefreshSchedule.gaussian M) n j
    (fun w _ => f w) (fun _ => measurable_const.indicator ht) (fun w _ => hb w)
  simp only [RefreshSchedule.gaussian_birth] at hc
  rw [← integral_indicator_one ((hG _ hA').inter hE),← Set.indicator_indicator,
    integral_indicator (hG _ hA'),← setIntegral_condExp hG hI hA',
    mul_comm _ (μ.real A),← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem (hG _ hA')] with ω hω hw
  have hm : MeasurableSet (B (X ω)) := hB.preimage (measurable_const.prodMk measurable_id)
  have hf : Measurable (f ω) := measurable_const.indicator hm
  have h0 : 0 ≤ f ω := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hi : Integrable (f ω) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (hfin _))
  have hv : (∫ y, f ω y) = volume.real (B (X ω)) := integral_indicator_one hm
  refine hω.le.trans ?_
  simp only [seedBirthMean,RefreshSchedule.gaussian_live,RefreshSchedule.gaussian_moves,
    refreshProduct_gaussian_eq_replacementTest M _ _ hf (hb ω)]
  apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
  let v := victim D (live D n ω j) (ω.2 j).1
  refine (Finset.sum_le_sum (g := fun _ : Fin (n+1) => replacementSpatialConstant M * u)
    (fun a _ => ?_)).trans_eq (by simp [mul_comm])
  refine (replacementTest_le_spatialEnvelope M _ hf h0 (hb ω) hi
    (live D n ω j (v.succAbove a))).trans ?_
  have he : f ω (live D n ω j (v.succAbove a)) = 0 :=
    indicator_of_notMem (hout ω hw _) _
  rw [he,zero_add,hv]
  exact mul_le_mul_of_nonneg_left (hvol _) (replacementSpatialConstant_nonneg M)

/-- Conditional on any completed event on which the tracked label
maximizes likelihood, a strict improvement by at most `u` in volume
has probability at most `C*u`. No label with tied likelihood is excluded
from the survivor average except the victim itself. -/
theorem time_volume_birth :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ), 0 < u → ∀ (n j : ℕ) (i : Label n)
      (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, wideBest M n i ω j) →
      (runLaw M.toSamplerData n).real (A ∩ {ω |
        M.likelihood (live M.toSamplerData n ω j i) <
          M.likelihood (birth M.toSamplerData n ω (j+1)) ∧
        timeVolume M (live M.toSamplerData n ω j i) - u ≤
          timeVolume M (birth M.toSamplerData n ω (j+1))}) ≤
        C*u * (runLaw M.toSamplerData n).real A := by
  have hc := replacementSpatialConstant_nonneg M
  refine ⟨replacementSpatialConstant M + 1,by positivity,?_⟩
  intro u hu n j i A hA hi
  let B := fun x => {y | M.likelihood x < M.likelihood y ∧
    timeVolume M x - u ≤ timeVolume M y}
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hV := measurable_timeVolume M
  have hB : MeasurableSet {p : Point d × Point d | p.2 ∈ B p.1} :=
    (measurableSet_lt (hL.comp measurable_fst) (hL.comp measurable_snd)).inter
      (measurableSet_le ((hV.comp measurable_fst).sub_const u) (hV.comp measurable_snd))
  have hfin (x) : volume (B x) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) (timeVolume_finite M x)
  refine (volume_birth_bound M B hB hfin (fun x => timeVolume_shell_volume M x u hu.le)
    n j i A hA ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.le) measureReal_nonneg)
  intro ω hw a h
  exact h.1.not_ge ((Finset.le_sup' (fun r => M.likelihood (live M.toSamplerData n ω j r))
    (Finset.mem_univ a)).trans_eq (Eq.symm (hi ω hw)))

end ParticleReview.Shrinking
