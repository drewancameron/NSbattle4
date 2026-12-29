module

public import ParticleFineLaw

/-! # An explicit critical tolerance below the population mesh

Above the critical dimension, d > 4b, write p = 2b/d < 1/2 and
γ = 1/(2p) - 1 > 0. For B > 0 the tolerance

  δ_N = exp(1 - B N^γ) / N

has N δ_N → 0 and extra cutoff scale R_N = B N^γ as soon as B N^γ ≥ 1.
Hence √N/(N R_N)^p equals B^(-p) on all sufficiently late rows, a finite
positive ratio. The time law below the mesh then has both independent
contributions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {t : ℕ → ℝ} {x : Point d} {B : ℝ}

/-- The power γ = 1/(2p) - 1 of the population in the critical scale. -/
def fineExponent : ℝ := 1 / (2 * peakExponent M) - 1

/-- Above the critical dimension the peak exponent is below one half. -/
theorem peakExponent_lt_half (hdim : 4 * M.b < (d:ℝ)) : peakExponent M < 1 / 2 := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  unfold peakExponent
  rw [div_lt_iff₀ hd]
  linarith only [hdim]

theorem fineExponent_pos (hdim : 4 * M.b < (d:ℝ)) : 0 < fineExponent M := by
  have hp := peakExponent_pos M
  have hlt := peakExponent_lt_half M hdim
  have h2 : 0 < 2 * peakExponent M := by positivity
  exact sub_pos.mpr ((one_lt_div h2).mpr (by linarith only [hlt]))

/-- The critical tolerance exp(1 - B N^γ)/N. -/
def fineTolerance (B : ℝ) (n : ℕ) : ℝ :=
  exp (1 - B * population n ^ fineExponent M) / population n

theorem fineTolerance_pos (B : ℝ) (n : ℕ) : 0 < fineTolerance M B n :=
  div_pos (exp_pos _) (by unfold population; positivity)

/-- The tolerance on the population scale. -/
theorem population_mul_fineTolerance (B : ℝ) (n : ℕ) :
    population n * fineTolerance M B n = exp (1 - B * population n ^ fineExponent M) := by
  have hn : population n ≠ 0 := ne_of_gt (by unfold population; positivity)
  unfold fineTolerance
  field_simp

/-- The scale B N^γ diverges. -/
theorem fineScale_tendsto (hdim : 4 * M.b < (d:ℝ)) (hB : 0 < B) :
    Tendsto (fun n => B * population n ^ fineExponent M) atTop atTop := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact ((tendsto_rpow_atTop (fineExponent_pos M hdim)).comp hN).const_mul_atTop hB

/-- The tolerance is below the population mesh. -/
theorem fineTolerance_submesh (hdim : 4 * M.b < (d:ℝ)) (hB : 0 < B) :
    Tendsto (fun n => population n * fineTolerance M B n) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left atTop (1:ℝ)
    (tendsto_neg_atTop_atBot.comp (fineScale_tendsto M hdim hB)))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, population_mul_fineTolerance, sub_eq_add_neg]

/-- Once B N^γ ≥ 1 the extra cutoff scale is exactly B N^γ. -/
theorem fineTolerance_scale {n : ℕ} (hn : 1 ≤ B * population n ^ fineExponent M) :
    occupancyScale n (fineTolerance M B n) = B * population n ^ fineExponent M := by
  rw [occupancyScale, population_mul_fineTolerance, one_div, Real.log_inv, Real.log_exp,
    max_eq_right (by linarith only [hn])]
  ring

/-- With R = B N^γ the ratio √N/(N R)^p is exactly B^(-p). -/
theorem fineTolerance_ratio_eq (hB : 0 < B) {n : ℕ}
    (hn : 1 ≤ B * population n ^ fineExponent M) :
    occupancyTimeRatio M (fineTolerance M B) n = (B ^ peakExponent M)⁻¹ := by
  have hN : 0 < population n := by unfold population; positivity
  have hp := peakExponent_pos M
  have hmul : population n * (B * population n ^ fineExponent M) =
      B * population n ^ (1 / (2 * peakExponent M)) := by
    have he : 1 / (2 * peakExponent M) = 1 + fineExponent M := by unfold fineExponent; ring
    rw [he, Real.rpow_add hN, Real.rpow_one]
    ring
  have hroot : (population n ^ (1 / (2 * peakExponent M))) ^ peakExponent M =
      sqrt (population n) := by
    rw [← Real.rpow_mul hN.le, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have hs : 0 < sqrt (population n) := Real.sqrt_pos.mpr hN
  have hBp : 0 < B ^ peakExponent M := Real.rpow_pos_of_pos hB _
  unfold occupancyTimeRatio
  rw [fineTolerance_scale M hn, hmul, Real.mul_rpow hB.le (Real.rpow_nonneg hN.le _), hroot]
  field_simp

theorem fineTolerance_ratio_eventually (hdim : 4 * M.b < (d:ℝ)) (hB : 0 < B) :
    ∀ᶠ n in atTop, occupancyTimeRatio M (fineTolerance M B) n = (B ^ peakExponent M)⁻¹ := by
  filter_upwards [(fineScale_tendsto M hdim hB).eventually_ge_atTop 1] with n hn
  exact fineTolerance_ratio_eq M hB hn

/-- The ratio has the finite positive limit B^(-p). -/
theorem fineTolerance_ratio (hdim : 4 * M.b < (d:ℝ)) (hB : 0 < B) :
    Tendsto (occupancyTimeRatio M (fineTolerance M B)) atTop (𝓝 ((B ^ peakExponent M)⁻¹)) :=
  tendsto_const_nhds.congr' ((fineTolerance_ratio_eventually M hdim hB).mono fun _ h => h.symm)

/-- The time law at the critical tolerance and the exact fluid crossing.
The peak term has multiplier B^(-p) and the corrected evidence Gaussian 1/Z. -/
theorem submesh_time_example (hdim : 4 * M.b < (d:ℝ)) (hB : 0 < B) (hx : M.V x = 0)
    (ht : ∀ n, 0 < t n ∧
      remainderCentre M (t n) = fineTolerance M B n * deadCentre M (t n)) :
    TendstoInDistribution
      (fun n ω => sqrt (population n) * (t n - firstHitTime M (fineTolerance M B n) n ω))
      atTop (fun z => (B ^ peakExponent M)⁻¹ * z.1 + z.2 / M.evidence)
      (runLaw M.toSamplerData)
      (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) :=
  submesh_time_law M hx (fineTolerance_pos M B) (fineTolerance_submesh M hdim hB) ht
    (fineTolerance_ratio M hdim hB)

end ParticleReview.Shrinking
