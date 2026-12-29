module

public import ParticleAdaptiveCutCentre
public import ParticleAdaptiveCutPolygon
public import RecordCutPathMoments

/-! # G5.69 for mixed historical records and strict moving cuts

The two arguments of the covariance use their own deterministic terminal
tests. Subtracting the deterministic fluid centres leaves covariance unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {c C κ H : ℝ} (S : AdaptiveRule M)

/-- The exact deterministic centre may depend on the row, as it does when
interpolating the physical observations before centring. -/
private theorem physical_scale_of_moments
    (X : (n : ℕ) → Noise M.toSamplerData n → ℝ → Fin a → ℝ)
    (D : ℕ → ℝ → Fin a → ℝ) {K : ℝ → Fin a → ℝ → Fin a → ℝ}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}
    (h : ProjectedPathMoments H (runLaw M.toSamplerData)
      (fun n ω t i => Real.sqrt (population n) * (X n ω t i - D n t i)) Q K) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) * |(∫ ω, X n ω t i ∂runLaw M.toSamplerData n) - D n t i| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => X n ω s i) (fun ω => X n ω t j)
        (runLaw M.toSamplerData n) - K s i t j| < ε) := by
  let Y := fun n ω t i => Real.sqrt (population n) * (X n ω t i - D n t i)
  have hY (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => Y n ω t i) 2 (runLaw M.toSamplerData n) := by
    have h1 : Integrable (fun ω => Y n ω t i) (runLaw M.toSamplerData n) := by
      simpa [coordinateProduct,Y] using (h.mixed 1 (fun _ => t) (fun _ => i)).1 n
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simpa [coordinateProduct,Y] using (h.mixed 2 (fun _ => t) (fun _ => i)).1 n
  have hX (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => X n ω t i) 2 (runLaw M.toSamplerData n) := by
    have hN : 0 < population n := by unfold population; positivity
    convert ((hY n t i).const_mul (Real.sqrt (population n))⁻¹).add
      (memLp_const (D n t i)) using 1
    funext ω
    simp [Pi.add_apply,Y,(Real.sqrt_pos.mpr hN).ne']
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    have hx := (hX n t i).integrable (by norm_num)
    simpa only [integral_const_mul, integral_sub hx (integrable_const _), integral_const,
      probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov : |covEntry (runLaw M.toSamplerData n) (Y n) s i t j - K s i t j| < ε := hn s t i j
    dsimp only [covEntry] at hcov
    have he := covariance_eq_sub (hY n s i) (hY n t j)
    simp only [Pi.mul_apply] at he
    rw [← he] at hcov
    simpa only [Y, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left ((hX n s i).integrable (by norm_num)),
      covariance_sub_const_right ((hX n t j).integrable (by norm_num)),
      ← mul_assoc, Real.mul_self_sqrt hN] using hcov

/-- Original observation scales, uniformly in both times and all list entries. -/
theorem recordCut_bias_covariance_of_moments (F : Fin a → RecordCutTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (h : ProjectedPathMoments H (runLaw M.toSamplerData) (S.recordCutValue F) Q
      (fun s i t j => oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, S.recordAt n ω t ((F i).test M t) ∂runLaw M.toSamplerData n) -
          fluidRecordMean M t ((F i).test M t)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => S.recordAt n ω s ((F i).test M s))
        (fun ω => S.recordAt n ω t ((F j).test M t)) (runLaw M.toSamplerData n) -
        oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t)| < ε) := by
  exact physical_scale_of_moments (M := M) (fun n ω t i => S.recordAt n ω t ((F i).test M t))
    (fun _ t i => fluidRecordMean M t ((F i).test M t)) h

/-- First interpolate the unscaled history, evaluating the moving test
at the time of each knot. This includes the terminal knot at H. -/
def recordCutObservationPolygon (F : Fin a → RecordCutTest d) (H : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ → Fin a → ℝ :=
  polygon H (n+2) (fun t i => S.recordAt n ω t ((F i).test M t))

theorem recordCutPolygon_eq_scaled (F : Fin a → RecordCutTest d) (H : ℝ) :
    S.recordCutPolygon F H = fun n ω t i => Real.sqrt (population n) *
      (S.recordCutObservationPolygon F H n ω t i - polygon H (n+2) (recordCutCentre M F) t i) := by
  funext n ω t i
  unfold recordCutPolygon recordCutObservationPolygon polygon
  split
  · rfl
  · simp only [recordCutValue,centeredRecord,recordCutCentre]
    ring

/-- The exact interpolated centre differs from the original fluid centre
by a uniformly negligible amount after root scaling. -/
theorem recordCutPolygon_bias_covariance_of_moments (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (h : ProjectedPathMoments H (runLaw M.toSamplerData) (S.recordCutPolygon F H) Q
      (fun s i t j => oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, S.recordCutObservationPolygon F H n ω t i ∂runLaw M.toSamplerData n) -
          recordCutCentre M F t i| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => S.recordCutObservationPolygon F H n ω s i)
        (fun ω => S.recordCutObservationPolygon F H n ω t j) (runLaw M.toSamplerData n) -
        oracleXiCov M c C κ s ((F i).test M s) t ((F j).test M t)| < ε) := by
  rw [S.recordCutPolygon_eq_scaled F H] at h
  obtain ⟨hb,hc⟩ := physical_scale_of_moments (M := M) (S.recordCutObservationPolygon F H)
    (fun n => polygon H (n+2) (recordCutCentre M F)) h
  refine ⟨?_,hc⟩
  intro ε hε
  filter_upwards [hb _ (half_pos hε),recordCutCentre_polygon_error M F hH _ (half_pos hε)]
    with n hn hd t i
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (polygon H (n+2) (recordCutCentre M F) t i) _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (hn t i) (hd t i)).trans_eq (add_halves ε)

end ParticleReview.AdaptiveRule
