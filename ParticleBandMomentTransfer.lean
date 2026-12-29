module

public import ParticleLateTransferLaw
public import WeakMomentConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Stopped moment convergence from a cubic probability tail

Doubling the clipping radius costs at most four times the squared radius
times the tail probability. The resulting geometric bound is uniform over
all sufficiently late rows, even if the pointwise bounds grow with the row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
open scoped BoundedContinuousFunction NNReal
namespace ParticleReview.Shrinking

private def bandClipSq (R : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (x^2) (R^2))
    ((continuous_id.pow 2).min continuous_const) (R^2) fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right ..

section Row
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {Y : A → ℝ}

private theorem bandClipSq_integrable (hm : AEMeasurable Y μ) (R : ℝ) :
    Integrable (fun ω => bandClipSq R (Y ω)) μ :=
  .of_bound ((bandClipSq R).continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable
    _ (ae_of_all _ fun ω => (bandClipSq R).norm_coe_le_norm (Y ω))

private theorem bandClipSq_gain (hm : AEMeasurable Y μ) (R S : ℝ) :
    (∫ ω, bandClipSq S (Y ω) ∂μ) ≤ (∫ ω, bandClipSq R (Y ω) ∂μ) +
      μ.real {ω | R ≤ |Y ω|} * S^2 := by
  let E := {ω | R ≤ |Y ω|}
  let F := toMeasurable μ E
  have hf : MeasurableSet F := measurableSet_toMeasurable _ _
  have he : μ.real F = μ.real E := by simp [F,Measure.real,measure_toMeasurable]
  have hi := (integrable_const (μ := μ) (S^2)).indicator hf
  rw [← show μ.real F = μ.real {ω | R ≤ |Y ω|} from he,← smul_eq_mul,
    ← integral_indicator_const _ hf,← integral_add (bandClipSq_integrable hm R) hi]
  apply integral_mono (bandClipSq_integrable hm S) ((bandClipSq_integrable hm R).add hi)
  intro ω
  change min (Y ω ^ 2) (S ^ 2) ≤ min (Y ω ^ 2) (R ^ 2) + F.indicator (fun _ => S^2) ω
  by_cases h : ω ∈ F
  · rw [indicator_of_mem h]
    exact (min_le_right ..).trans (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _)))
  · have h' : |Y ω| < R := lt_of_not_ge fun hω => h (subset_toMeasurable μ E hω)
    rw [indicator_of_notMem h,add_zero,min_eq_left (sq_le_sq.mpr (h'.le.trans (le_abs_self _)))]
    exact min_le_left ..

private theorem bandClipSq_error (hm : AEMeasurable Y μ) (hb : ∃ B : ℝ, ∀ ω, |Y ω| ≤ B)
    {C : ℝ} (ht : ∀ y : ℝ, 1 ≤ y → μ.real {ω | y ≤ |Y ω|} ≤ C / y ^ 3)
    {R : ℝ} (hr : 1 ≤ R) :
    dist (∫ ω, Y ω ^ 2 ∂μ) (∫ ω, bandClipSq R (Y ω) ∂μ) ≤ 8*C/R := by
  obtain ⟨B,hB⟩ := hb
  have hi : MemLp Y 2 μ := .of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)
  have hC : 0 ≤ C := by simpa using measureReal_nonneg.trans (ht 1 le_rfl)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (integral_mono (bandClipSq_integrable hm R)
    hi.integrable_sq (fun ω => min_le_left ..))),sub_le_iff_le_add]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt B (one_lt_two : (1:ℝ) < 2)
  have hb' : B ≤ 2^k * R := hk.le.trans (le_mul_of_one_le_right (by positivity) hr)
  clear hk
  induction k generalizing R with
  | zero =>
    rw [pow_zero,one_mul] at hb'
    have he : (fun ω => bandClipSq R (Y ω)) = fun ω => Y ω ^ 2 := by
      exact funext fun ω => min_eq_left (sq_le_sq.mpr ((hB ω).trans (hb'.trans (le_abs_self _))))
    rw [he]
    exact le_add_of_nonneg_left (div_nonneg (by positivity) (zero_le_one.trans hr))
  | succ k ih =>
    have hr' : 1 ≤ 2 * R := by linarith
    have h := ih hr' (by rwa [← mul_assoc,← pow_succ])
    have hu := (bandClipSq_gain hm R (2*R)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (ht R hr) (sq_nonneg _)) _)
    refine h.trans ((add_le_add le_rfl hu).trans_eq ?_)
    have hp : 0 < R := zero_lt_one.trans_le hr
    field_simp
    ring

end Row

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ}

private theorem band_second_of_clipped {u : ℕ → ℝ} {z : ℝ}
    (hm : ∀ n, AEMeasurable (X n) (P n))
    (h : ∀ l : ℕ, Tendsto (fun n => ∫ ω, bandClipSq l (X n ω) ∂P n) atTop (𝓝 (u l)))
    (hu : Tendsto u atTop (𝓝 z))
    (hb : ∀ n, ∃ B : ℝ, ∀ ω, |X n ω| ≤ B) {C : ℝ}
    (ht : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → (P n).real {ω | y ≤ |X n ω|} ≤ C / y ^ 3) :
    Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 z) := by
  refine late_limit h hu ?_
  intro ε hε
  have hc : Tendsto (fun l : ℕ => 8*C/(l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually_le_const hε,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)]
    with l hl hr
  filter_upwards [ht] with n hn
  exact (bandClipSq_error (hm n) (hb n) hn hr).trans hl

/-- A centered Gaussian limit with an eventual cubic tail yields the actual
first moment, second moment and variance on the original row laws. -/
theorem band_gaussian_moments {v : ℝ≥0}
    (h : TendstoInDistribution X atTop id P (gaussianReal 0 v))
    (hb : ∀ n, ∃ B : ℝ, ∀ ω, |X n ω| ≤ B) {C : ℝ}
    (ht : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → (P n).real {ω | y ≤ |X n ω|} ≤ C / y ^ 3) :
    Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)) ∧
    Tendsto (fun n => variance (X n) (P n)) atTop (𝓝 (v : ℝ)) := by
  let Q := gaussianReal 0 v
  have hi (n) : MemLp (X n) 2 (P n) := by
    obtain ⟨B,hB⟩ := hb n
    exact .of_bound (h.forall_aemeasurable n).aestronglyMeasurable B (ae_of_all _ hB)
  have hz : MemLp id 2 Q := memLp_id_gaussianReal' _ (by simp)
  have hq : (∫ x : ℝ, x ^ 2 ∂Q) = v := by
    simpa only [Q,Pi.pow_apply,id_eq,integral_id_gaussianReal,show (0:ℝ)^2 = 0 by norm_num,
      sub_zero] using (variance_eq_sub hz).symm.trans variance_id_gaussianReal
  have hs : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)) := by
    have hw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h
    refine band_second_of_clipped h.forall_aemeasurable
      (u := fun l => ∫ x, bandClipSq l x ∂Q) (fun l => hw (bandClipSq l)) ?_ hb ht
    rw [← hq]
    refine tendsto_integral_of_dominated_convergence (fun x => x^2)
      (fun l => (bandClipSq l).continuous.aestronglyMeasurable) hz.integrable_sq ?_ ?_
    · intro n
      refine ae_of_all _ fun x => ?_
      change ‖min (x^2) ((n:ℝ)^2)‖ ≤ x^2
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_left ..
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|] with n hn
      exact (min_eq_left (sq_le_sq.mpr (hn.trans (le_abs_self _)))).symm
  obtain ⟨B,hB⟩ := hs.bddAbove_range
  have hm : Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 0) := by
    simpa only [Q,id_eq,integral_id_gaussianReal] using tendsto_integral_of_dist_and_sq_bound h
      (fun n => (hi n).integrable one_le_two) (hz.integrable one_le_two)
      (fun n => (hi n).integrable_sq) hz.integrable_sq (B := B) (fun n => hB (mem_range_self n))
  refine ⟨hm,hs,?_⟩
  simpa only [variance_eq_sub (hi _),Pi.pow_apply,show (0:ℝ)^2 = 0 by norm_num,
    sub_zero] using hs.sub (hm.pow 2)

/-- The same tail estimate upgrades agreement in probability to agreement
in quadratic mean. -/
theorem band_second_zero (hm : ∀ n, Measurable (X n))
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).real {ω | ε ≤ |X n ω|}) atTop (𝓝 0))
    (hb : ∀ n, ∃ B : ℝ, ∀ ω, |X n ω| ≤ B) {C : ℝ}
    (ht : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → (P n).real {ω | y ≤ |X n ω|} ≤ C / y ^ 3) :
    Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 0) := by
  refine band_second_of_clipped (fun n => (hm n).aemeasurable) ?_ tendsto_const_nhds hb ht
  intro l
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
    (integral_nonneg fun _ => le_min (sq_nonneg _) (sq_nonneg _)),?_⟩
  intro ε hε
  let R := Real.sqrt (ε / 2)
  have hr : 0 < R := Real.sqrt_pos.mpr (half_pos hε)
  have he : R^2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hu := (h R hr).mul_const ((l:ℝ)^2)
  rw [zero_mul] at hu
  filter_upwards [hu.eventually_lt_const (half_pos hε)] with n hn
  refine (bandClipSq_gain (hm n).aemeasurable R l).trans_lt ?_
  have h₁ : (∫ ω, bandClipSq R (X n ω) ∂P n) ≤ R^2 := by
    simpa using integral_mono (bandClipSq_integrable ((hm n).aemeasurable (μ := P n)) R)
      (integrable_const (μ := P n) (R^2)) (fun _ => min_le_right ..)
  exact (add_lt_add_of_le_of_lt (h₁.trans_eq he) hn).trans_eq (add_halves ε)

end ParticleReview.Shrinking
