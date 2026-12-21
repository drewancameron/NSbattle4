module

public import ParticleScaleResponse
public import ParticleSupportedMean
import all EvidencePositiveEquation
import EvidencePoissonTimes

/-! # Mean of the strict-cut response under time-dependent schedules

The suffix is supported inside the next cut. At each time use the balance
of that time's ordered list, then integrate the resulting constant over
the simplex. No time derivatives of the proposal kernels occur. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d k : ℕ} {M : Model d} (S : ℝ → RefreshSchedule M) (hm : ScaleMeasurable S)
  {f : Point d → ℝ} {s t C : ℝ}

include hm

theorem integral_scaleWord (hrev : ∀ u, (S u).Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t) :
    (∫ x, scaleWord S u f x ∂M.prior) = ∫ x, f x ∂M.prior := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h₀ := hu.2 0
    have ht : Fin.tail u ∈ timeSimplex k (u 0) t := by
      refine ⟨hu.1.comp Fin.strictMono_succ, fun i => ?_⟩
      exact ⟨hu.1 (Fin.succ_pos i), (hu.2 i.succ).2⟩
    have h0 := hs.trans h₀.1.le
    have hz' := (scale_word_supported S h0 h₀.2.le hz ht).2
    have hm : Measurable (scaleWord S (Fin.tail u) f) :=
      (measurable_scaleWord S hm k hf hb).comp (measurable_const.prodMk measurable_id)
    rw [← Fin.cons_self_tail u, scaleWord_cons, integral_supportedStep (S (u 0)) (hrev (u 0)) hz'
      hm (abs_scaleWord_le S (Fin.tail u) hb)]
    exact ih h0 h₀.2.le ht

theorem integral_scaleTerm (hrev : ∀ u, (S u).Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) (k : ℕ) :
    (∫ x, scaleTerm S s t f k x ∂M.prior) =
      ((t-s)^k / k.factorial) * ∫ x, f x ∂M.prior := by
  have : IsFiniteMeasure (volume.restrict (timeSimplex k s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact timeSimplex_volume_lt_top ..⟩
  have hi : Integrable (fun p : (Fin k → ℝ) × Point d => scaleWord S p.1 f p.2)
      ((volume.restrict (timeSimplex k s t)).prod M.prior) :=
    .of_bound (measurable_scaleWord S hm k hf hb).aestronglyMeasurable C
      (ae_of_all _ fun p => abs_scaleWord_le S p.1 hb p.2)
  unfold scaleTerm
  rw [← integral_integral_swap hi]
  calc
    _ = ∫ _ in timeSimplex k s t, (∫ x, f x ∂M.prior) :=
      setIntegral_congr_fun (measurableSet_timeSimplex _ _ _)
        (fun _ hu => integral_scaleWord S hm hrev hs hst hz hf hb hu)
    _ = _ := by rw [setIntegral_const, timeSimplex_real_volume k hst, smul_eq_mul]

theorem integral_scaleEvolution (hrev : ∀ u, (S u).Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) (hz : ∀ x, r t ≤ M.mass x → f x = 0)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, scaleEvolution S s t f x ∂M.prior) =
      Real.exp (t-s) * ∫ x, f x ∂M.prior := by
  have hi (k : ℕ) : Integrable (scaleTerm S s t f k) M.prior :=
    .of_bound (measurable_scaleTerm S hm s t hf hb k).aestronglyMeasurable _
      (ae_of_all _ (abs_scaleTerm_le S hst hb k))
  unfold scaleEvolution
  rw [sum_under_integral hi ((Real.summable_pow_div_factorial (t-s)).mul_left C)
    (fun k => ae_of_all _ (abs_scaleTerm_le S hst hb k))]
  simp_rw [integral_scaleTerm S hm hrev hs hst hz hf hb]
  rw [tsum_mul_right,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

/-- The time-dependent strict-cut response retains unit constrained mean
throughout the interval, including its initial and terminal times. -/
theorem fluidLiveMean_scaleResponse (hrev : ∀ u, (S u).Reversible)
    (hs : 0 ≤ s) (hst : s ≤ t) : fluidLiveMean M s (scaleResponse S s t) = 1 := by
  let f := cutTest M (r t) (fun _ => 1)
  have he : cutTest M (r s) (scaleResponse S s t) = scaleResponse S s t := by
    funext x
    unfold cutTest
    split
    · rfl
    · exact (scaleResponse_eq_zero S hs hst x (le_of_not_gt ‹_›)).symm
  have ht : (∫ x, f x ∂M.prior) = r t := by
    simpa only [one_mul] using
      (div_eq_iff (show r t ≠ 0 from (Real.exp_pos _).ne')).mp (fluidLiveMean_one M (hs.trans hst))
  rw [fluidLiveMean,he,scaleResponse,integral_scaleEvolution S hm hrev hs hst
    (scaleCut_zero M t) (scaleCut_measurable M t) (scaleCut_bound M t),ht]
  rw [r,r,← Real.exp_add,show t - s + -t = -s by ring,div_self (Real.exp_pos _).ne']

end ParticleReview
