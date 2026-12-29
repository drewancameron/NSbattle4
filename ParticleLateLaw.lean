module

public import ParticleLateRate
public import ParticleLateInference
public import ParticleLateMark
public import ParticleHorizonTailGaussian

/-! # Unrestricted growing horizons and shrinking tolerances

The event rule can inspect the whole row. For each fixed integer time
it must eventually lie beyond that time on every stream. The first
strict likelihood stop meets this condition at every vanishing positive
tolerance, even when the tolerance is arbitrarily small.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}
variable (M) {δ u : ℕ → ℝ} {k : EventRule M}

theorem gaussian_late_stop (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ stopIndex M.toSamplerData n ω (δ n) := by
  intro l
  filter_upwards [eventually_completed_lt_index (.gaussian M) hδ hd
    (Nat.cast_nonneg (α := ℝ) l)] with n hn
  simpa only [index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
    using fun ω => (hn ω).le

theorem gaussian_late_evidence (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    LateApprox (.gaussian M) M.likelihood (evidenceAt M k) := by
  have hf := (EvidenceBounds.likelihood M).meas
  have bf (x) := (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)
  have he : evidenceAt M k =
      fun n ω => gridTotal (.gaussian M) M.likelihood n ω (k n ω) := by
    funext n ω
    exact (RefreshSchedule.gaussian_total M n ω (k n ω)).symm
  rw [he]
  exact (gaussian_uniformLate M hf bf).index hf bf hm hl

theorem gaussian_late_law (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    LateEvidenceLimits M k :=
  late_inference_limit (gaussian_late_evidence M hm hl) hl

/-- The deterministic observation is at exactly floor(N u), with no
upper growth restriction. Includes actual variance and fitted pivots. -/
theorem growingEvidence_all (hu : Tendsto u atTop atTop) :
    LateEvidenceLimits M (fun n _ => completed n (u n)) ∧
    EvidenceLimits M (fun n _ => completed n (u n)) u := by
  have hl (l : ℕ) : ∀ᶠ n in atTop, ∀ _ : Noise M.toSamplerData n,
      completed n l ≤ completed n (u n) := by
    filter_upwards [hu.eventually (eventually_ge_atTop (l:ℝ))] with n hn
    exact fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity))
  have ht := gaussian_late_law M (k := fun n _ => completed n (u n)) (fun _ => measurable_const) hl
  exact ⟨ht,ht.inference (fun _ => measurable_const) hu⟩

/-- One variance for all shrinking rates, also compared with the
finite-time deterministic variance at the exact fluid crossing. -/
theorem shrinkingEvidence_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    LateEvidenceLimits M K ∧
      ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
        Tendsto t atTop atTop ∧ EvidenceLimits M K t := by
  intro K
  have h := gaussian_late_law M (k := K) (fun _ => measurable_stopIndex ..)
    (gaussian_late_stop M hδ hd)
  choose t hpos hc _ using fun n => exists_unique_evidenceCrossing M (hδ n)
  have ht := centre_atTop M hδ hd hpos (fun n => (likelihood_gap_eq M _ _).mpr (hc n))
  exact ⟨h,t,fun n => ⟨hpos n,hc n⟩,ht,h.inference (fun _ => measurable_stopIndex ..) ht⟩

/-- The exact completed marked quadrature, including the live remainder,
with the variance fitted on the observed families through the same hit. -/
theorem shrinking_mark_all (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    ∃ V, LateMarkLimits (.gaussian M) f (fun n ω => markedTotal M n ω (K n ω) f) K V := by
  intro K
  simpa only [gaussian_gridTotal,RefreshSchedule.gaussian_stopIndex] using
    (gaussian_uniformLate M hf bf).marked_stop (RefreshSchedule.gaussian_reversible M) hf bf hδ hd

theorem growing_mark_all (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hu : Tendsto u atTop atTop) :
    ∃ V, LateMarkLimits (.gaussian M) f (fun n ω => markedTotal M n ω (completed n (u n)) f)
      (fun n _ => completed n (u n)) V := by
  have he : (fun n ω => markedTotal M n ω (completed n (u n)) f) =
      fun n => totalAt (.gaussian M) (u n) f n := by
    funext n ω
    exact (totalAt_gaussian M _ _ _ _).symm
  rw [he]
  exact (gaussian_uniformLate M hf bf).marked_horizon (RefreshSchedule.gaussian_reversible M) hf bf hu

end ParticleReview.Shrinking
