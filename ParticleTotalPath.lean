module

public import ParticlePathLaw
public import ParticleTotalModulus
public import StepObservationPaths

/-! # T2. Paths of exact completed signed totals

Event k uses the kth deletion and the live mean after replacement. On
a shortened final cell the raw total retains its last completed value.
The covariance includes the initial source and the entire T1 response. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}
    (F : Fin a → Point d → ℝ)

def totalValue (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  totalFluctuation S n ω t (F i)

def totalPathCov (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  generalDrivingCov M s (totalCurve S s (F i) 0) (totalCurve S s (F i))
    t (totalCurve S t (F j) 0) (totalCurve S t (F j))

theorem finiteJumpExpansion_total (hf : ∀ i, Measurable (F i)) (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      totalValue S F n ω t) := by
  let z := fun k (ω : Noise M.toSamplerData n) i =>
    Real.sqrt (population n) * (gridTotal S (F i) n ω k - ∫ x, F i x ∂M.prior)
  have hz (k) : Measurable (z k) := by
    apply Measurable.of_eval
    intro i
    have hm := measurable_totalAt S (k / population n) (hf i) n
    unfold totalAt at hm
    rw [completed_grid] at hm
    exact (hm.sub_const _).const_mul _
  simpa only [ContinuousMap.zero_apply,sub_zero] using!
    finiteJumpExpansion_completed n hH z hz 0

theorem totalPathInput (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    PathInput M H (totalValue S F) :=
  ⟨hH,finiteJumpExpansion_total S F hf hH,
    fun n ω t _ i => continuousWithinAt_totalFluctuation S (F i) n ω t,
    fun n i => ⟨_,fun ω t => totalFluctuation_bound S (bf i).choose_spec n ω t⟩,
    fun i _ => total_modulus_lpNorm S hrev hH (hf i) (bf i).choose_spec⟩

/-- Raw vector in J₁, uniform polygon, and both moment conclusions on a
single Gaussian law. H = 0 and constant tests are allowed. -/
theorem totalPathCLT (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      ScheduledPathCLT M H (totalValue S F) (totalPathCov S F) Q :=
  (totalPathInput S F hrev hH hf bf).of_reports
    (fun i => total_sup_moments S hrev hH (hf i) (bf i).choose_spec)
    S hrev hH (fun t i => Report.total t (F i) (hf i) (bf i))
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

end ParticleReview
