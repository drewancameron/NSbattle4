module

public import ParticleGrowingPolygonMoments
public import ParticleGrowingFluidPath

/-! # Bias and covariance of the growing-batch historical record

Given the polygon moments, the G5.69 reduction works on every closed
time interval. The exact center of the record
polygon interpolates the discrete centers. Replacing it by the fluid
record at the observation time leaves the scaled bias limit unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Polygon of the deterministic centers on the same mesh as the sample. -/
def centerAt (M : Model d) {n : ℕ} (k : Width n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  center M k (completed k t) f + cellFraction k t *
    (center M k (completed k t + 1) f - center M k (completed k t) f)

theorem polygon_eq_centered_recordAt {n : ℕ} (k : Width n) (ω : Noise M k) (t : ℝ) (f : Point d → ℝ) :
    polygon S k ω t f = Real.sqrt (population n) *
      (recordAt S k ω t f - centerAt M k t f) := by
  unfold polygon centeredRecord recordAt centerAt
  ring

include S in
/-- The two deterministic centers agree up to a uniformly negligible
root-population error on any fixed finite list of bounded Borel tests. -/
private theorem scaled_centerAt_gap (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (H : ℝ) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i, Real.sqrt (population n) *
      |centerAt M (K n) t (f i) - fluidRecordMean M t (f i)| < ε := by
  filter_upwards [eventually_all.mpr (fun i =>
    fluidPolygon_gap_uniform S K hw H (bf i).choose hε)] with n hn t i
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure (runLaw M (K n))
  have hg := hn i _ t.2 ω _ (hf i) (bf i).choose_spec
  rw [fluidPolygon,polygon_eq_centered_recordAt,← mul_sub,sub_sub_sub_cancel_left,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hg
  exact hg

/-- The moment theorem directly controls the actual uncentered record.
The deterministic center may depend on both row and observation time. -/
theorem recordAt_bias_covariance_of_moments (K : ∀ n, Width n)
    (f : Fin a → Point d → ℝ)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (h : @ProjectedPathMoments a (fun n => Noise M (K n)) (fun n => inferInstanceAs (MeasurableSpace (Noise M (K n))))
      H (fun n => runLaw M (K n)) (fun n ω t i => polygon S (K n) ω t (f i)) Q
      (fun s i t j => refreshXiCov M S.moves s (f i) t (f j))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, recordAt S (K n) ω t (f i) ∂runLaw M (K n)) - centerAt M (K n) t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => recordAt S (K n) ω s (f i))
        (fun ω => recordAt S (K n) ω t (f j)) (runLaw M (K n)) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε) := by
  let : ∀ n, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  have hY (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => polygon S (K n) ω t (f i)) 2 (runLaw M (K n)) := by
    have h1 : Integrable (fun ω => polygon S (K n) ω t (f i)) (runLaw M (K n)) := by
      simpa [coordinateProduct] using (h.mixed 1 (fun _ => t) (fun _ => i)).1 n
    apply (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr
    simpa [coordinateProduct] using (h.mixed 2 (fun _ => t) (fun _ => i)).1 n
  have hX (n : ℕ) (t : ClockInterval H) (i : Fin a) :
      MemLp (fun ω => recordAt S (K n) ω t (f i)) 2 (runLaw M (K n)) := by
    have hN : 0 < population n := by unfold population; positivity
    convert ((hY n t i).const_mul (Real.sqrt (population n))⁻¹).add
      (memLp_const (centerAt M (K n) t (f i))) using 1
    funext ω
    simp [Pi.add_apply, polygon_eq_centered_recordAt, (Real.sqrt_pos.mpr hN).ne']
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    have hx := (hX n t i).integrable (by norm_num)
    simpa only [polygon_eq_centered_recordAt, integral_const_mul, integral_sub hx (integrable_const _),
      integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov := hn s t i j
    dsimp only [covEntry] at hcov
    have he := covariance_eq_sub (hY n s i) (hY n t j)
    simp only [Pi.mul_apply] at he
    rw [← he] at hcov
    simpa only [polygon_eq_centered_recordAt, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left ((hX n s i).integrable (by norm_num)),
      covariance_sub_const_right ((hX n t j).integrable (by norm_num)),
      ← mul_assoc, Real.mul_self_sqrt hN] using hcov

theorem recordAt_fluid_bias_of_centerAt (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, recordAt S (K n) ω t (f i) ∂runLaw M (K n)) - centerAt M (K n) t (f i)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, recordAt S (K n) ω t (f i) ∂runLaw M (K n)) - fluidRecordMean M t (f i)| < ε := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), scaled_centerAt_gap S K hw H f hf bf (half_pos hε)]
    with n hn hg t i
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (centerAt M (K n) t (f i)) _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (hn t i) (hg t i)).trans_eq (add_halves _)

end ParticleReview.Growing
