module

public import ParticleModerateModeMissKernel
public import ParticleModerateModeEntryKernel
public import BirthMartingale
public import CutoffDynamics
import MetropolisBirth
import ConditionalBirth
import ProofPlan

/-! # One-step birth probabilities on an arbitrary prefix event

Both bounds condition on the deletion history at step `k`, which includes
the fresh order of event `k+1`. The prefix event may be rare. The upper
bound requires every live label to lie outside the target on the event.
The lower bound requires the target to lie strictly below the current
maximum mass, so each surviving parent can reach it, including parents
tied with the victim. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Entering a target near the peak from a cloud that misses it costs at
most a constant multiple of its prior mass, on any prefix event. -/
theorem occupancy_birth_upper (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) {A : Set (Point d)} {E : Set (Noise M.toSamplerData n)},
      MeasurableSet A → (∀ x ∈ A, M.mass x < r 1) →
      MeasurableSet[deletionSigma M.toSamplerData n k] E →
      (∀ ω ∈ E, ∀ i, live M.toSamplerData n ω k i ∉ A) →
      (runLaw M.toSamplerData n).real (E ∩ {ω | birth M.toSamplerData n ω (k+1) ∈ A}) ≤
        C * M.prior.real A * (runLaw M.toSamplerData n).real E := by
  obtain ⟨C,hC,h⟩ := gaussian_mode_prediction M
  refine ⟨C,hC,?_⟩
  intro n k A E hA hs hE hx
  let μ := runLaw M.toSamplerData n
  let F := {ω : Noise M.toSamplerData n | birth M.toSamplerData n ω (k+1) ∈ A}
  let f := A.indicator (fun _ => (1:ℝ))
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hF : MeasurableSet F := measurable_birth M.toSamplerData n _ hA
  have hf : Measurable f := measurable_const.indicator hA
  have bf := mode_indicator_bound A
  have hi := (borelBirthLaw M.toSamplerData n k _ hf ⟨1,bf⟩).2.1
  have hp : ∀ ω ∈ E, survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k)
      (ω.2 k).1 f ≤ C * M.prior.real A := fun ω hω => h A hA hs _ _ (hx ω hω)
  generalize C * M.prior.real A = c' at hp ⊢
  change μ.real (E ∩ F) ≤ c' * μ.real E
  rw [← integral_indicator_one ((hG _ hE).inter hF),← Set.indicator_indicator,
    integral_indicator (hG _ hE)]
  change (∫ ω in E, f (birth M.toSamplerData n ω (k+1)) ∂μ) ≤ _
  rw [← setIntegral_condExp hG hi hE,mul_comm,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
  filter_upwards [ae_restrict_of_ae (condExp_birth M.toSamplerData n k _ hf ⟨1,bf⟩),
    ae_restrict_mem (hG _ hE)] with ω hg hω
  rw [hg]
  exact hp ω hω

/-- A target strictly below the current maximum mass, itself below the
peak radius, receives the next birth with probability at least a constant
multiple of its prior mass, on any prefix event. -/
theorem occupancy_birth_lower (M : Model d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) {B : Set (Point d)} {E : Set (Noise M.toSamplerData n)},
      MeasurableSet B → MeasurableSet[deletionSigma M.toSamplerData n k] E →
      (∀ ω ∈ E, (∀ x ∈ B, M.mass x < currentMass M n ω k) ∧ currentMass M n ω k < r 1) →
      c * M.prior.real B * (runLaw M.toSamplerData n).real E ≤
        (runLaw M.toSamplerData n).real (E ∩ {ω | birth M.toSamplerData n ω (k+1) ∈ B}) := by
  obtain ⟨c,hc,h⟩ := gaussian_mode_minor M
  refine ⟨c,hc,?_⟩
  intro n k B E hB hE hx
  let μ := runLaw M.toSamplerData n
  let F := {ω : Noise M.toSamplerData n | birth M.toSamplerData n ω (k+1) ∈ B}
  let g := B.indicator (fun _ => (1:ℝ))
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hF : MeasurableSet F := measurable_birth M.toSamplerData n _ hB
  have hg : Measurable g := measurable_const.indicator hB
  have bg := mode_indicator_bound B
  have hi := (borelBirthLaw M.toSamplerData n k _ hg ⟨1,bg⟩).2.1
  have hp : ∀ ω ∈ E, c * M.prior.real B ≤
      survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 g := by
    intro ω hω
    obtain ⟨hb,hq⟩ := hx ω hω
    let X := live M.toSamplerData n ω k
    let i := victim M.toSamplerData X (ω.2 k).1
    have he : M.mass (X i) = currentMass M n ω k :=
      ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
    have hw (j : Label n) : c * M.prior.real B ≤
        walkTest M.toSamplerData (M.likelihood (X i)) g (X j) := by
      rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _ hg bg,he]
      exact h hB hb hq _ (mass_live_le_currentMass M n ω k j)
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
      fun (j : Fin (n+1)) _ => hw (i.succAbove j))
    simp [mul_comm]
  generalize c * M.prior.real B = c' at hp ⊢
  change c' * μ.real E ≤ μ.real (E ∩ F)
  rw [← integral_indicator_one ((hG _ hE).inter hF),← Set.indicator_indicator,
    integral_indicator (hG _ hE)]
  change _ ≤ ∫ ω in E, g (birth M.toSamplerData n ω (k+1)) ∂μ
  rw [← setIntegral_condExp hG hi hE,mul_comm,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
  filter_upwards [ae_restrict_of_ae (condExp_birth M.toSamplerData n k _ hg ⟨1,bg⟩),
    ae_restrict_mem (hG _ hE)] with ω hω hw
  rw [hω]
  exact hp ω hw

end ParticleReview.Shrinking
