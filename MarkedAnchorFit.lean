module

public import EvidenceAnchorInference
public import MarkedResponse

/-! # A common finite-attempt anchor fit for a vector of signed tests -/

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped Classical
namespace NestedSampling
variable {d n : ℕ} {ι : Type*}

/-- Countdown form of an explicit step from event j+1 back to event j.
The continuation is used without a transition outside the strict cut.
The first natural number is the remaining number of cells, the second is
the current event index. -/
def markedGridCorrection (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d) :
    ℕ → ℕ → Point d → ℝ
  | 0, _, _ => 0
  | q+1, j, x =>
    let a := r ((j : ℝ)/population n)
    let D := markedGridCorrection M φ X q (j+1)
    if recordedPotentialCut (M.V ∘ X) a (M.V x) then
      a / population n * (empiricalReplacementTest M X a φ x - φ x)
        + D x + (1 / population n) * empiricalReplacementTest M X a D x
    else D x

/-- With the endpoint k fixed, one step uses the fitted cut at j/N for both
the signed increment and the continuation. The unmodified continuation
is retained even when the seed fails this cut. -/
theorem markedGridCorrection_step (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d)
    {j k : ℕ} (hj : j < k) (x : Point d) :
    let a := r ((j : ℝ)/population n)
    let D := markedGridCorrection M φ X (k-(j+1)) (j+1)
    markedGridCorrection M φ X (k-j) j x =
      (if recordedPotentialCut (M.V ∘ X) a (M.V x) then
        a / population n * (empiricalReplacementTest M X a φ x - φ x)
      else 0) + D x +
      (if recordedPotentialCut (M.V ∘ X) a (M.V x) then
        (1 / population n) * empiricalReplacementTest M X a D x
      else 0) := by
  intro a D
  rw [show k-j = k-(j+1)+1 by omega, markedGridCorrection]
  by_cases h : recordedPotentialCut (M.V ∘ X) a (M.V x) <;> simp only [a, D] at h ⊢ <;> simp [h]

theorem measurable_markedGridCorrection (M : Model d) {φ : Point d → ℝ} (hL : Measurable φ) (q j : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {X : Ω → Label n → Point d} {x : Ω → Point d}
    (hX : Measurable X) (hx : Measurable x) :
    Measurable (fun y => markedGridCorrection M φ (X y) q j (x y)) := by
  induction q generalizing j Ω with
  | zero => exact measurable_const
  | succ q ih =>
    let a := r ((j : ℝ)/population n)
    let D := fun y => markedGridCorrection M φ (X y) q (j+1)
    have hD : Measurable (Function.uncurry D) :=
      ih (j+1) (hX.comp measurable_fst) measurable_snd
    have hv := M.V_smooth.continuous.measurable
    have hz : Measurable (fun y => M.V ∘ X y) := Measurable.of_eval fun i =>
      hv.comp (hX.eval (a := i))
    have hs := measurableSet_recordedPotentialCut hz (measurable_const (a := a)) (hv.comp hx)
    have hP := measurable_empiricalReplacementTest M hX (measurable_const (a := a))
      (f := fun _ => φ) (hL.comp measurable_snd) hx
    have hQ := measurable_empiricalReplacementTest M hX (measurable_const (a := a)) hD hx
    have hd := ih (j+1) hX hx
    simp only [markedGridCorrection]
    exact Measurable.ite hs
      ((((hP.sub (hL.comp hx)).const_mul _).add hd).add (hQ.const_mul _)) hd

theorem markedGridCorrection_likelihood (M : Model d) (X : Label n → Point d) (q j : ℕ) :
    markedGridCorrection M M.likelihood X q j = empiricalGridCorrection M X q j := by
  induction q generalizing j with
  | zero => rfl
  | succ q ih =>
    funext x
    simp only [markedGridCorrection, empiricalGridCorrection, ih]

def markedAnchorResponse (M : Model d) (φ : Point d → ℝ) (X : Label n → Point d)
    (k j : ℕ) (x : Point d) : ℝ :=
  r ((j:ℝ)/population n) * φ x + markedGridCorrection M φ X (k-j) j x

def anchorCutCovMatrix (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : ι → Point d → ℝ) : Matrix ι ι ℝ :=
  fun i j => testCov (anchorCutMean M X a) (f i) (f j)

private theorem anchorCutMean_sum [Fintype ι] (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : ι → Point d → ℝ) (t : ι → ℝ) :
    anchorCutMean M X a (fun x => ∑ i, t i * f i x) =
      ∑ i, t i * anchorCutMean M X a (f i) := by
  unfold anchorCutMean recordedCutAverage
  simp only [← Finset.sum_filter, ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

private theorem anchorCov_sum [Fintype ι] (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : ι → Point d → ℝ) (g : Point d → ℝ) (t : ι → ℝ) :
    testCov (anchorCutMean M X a) (fun x => ∑ i, t i * f i x) g =
      ∑ i, t i * testCov (anchorCutMean M X a) (f i) g := by
  simp only [testCov, Finset.sum_mul, mul_assoc, anchorCutMean_sum, mul_sub, Finset.sum_sub_distrib]

/-- Every scalar projection is an admitted-anchor variance. This includes
the empty and singleton cases through the same zero convention. -/
theorem anchorCutCovMatrix_posSemidef [Fintype ι] (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : ι → Point d → ℝ) : (anchorCutCovMatrix M X a f).PosSemidef := by
  have hs (g h : Point d → ℝ) : testCov (anchorCutMean M X a) g h =
      testCov (anchorCutMean M X a) h g := by simp only [testCov, mul_comm]
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact hs _ _
  intro t
  have h := anchorCutVariance_nonneg M X a (fun x => ∑ i, t i * f i x)
  rw [anchorCutVariance, anchorCov_sum] at h
  have he (i) := (hs (f i) (fun x => ∑ i, t i * f i x)).trans (anchorCov_sum M X a f (f i) t)
  simp only [he] at h
  simpa only [dotProduct, mulVec, star_trivial, anchorCutCovMatrix, hs, mul_comm] using h

/-- The initial covariance is separate from the sum over cells.
All entries reuse the same cloud and deterministic cell indices. -/
def markedAnchorCov (M : Model d) (φ : ι → Point d → ℝ) (n k : ℕ)
    (X : Label n → Point d) : Matrix ι ι ℝ :=
  let C := fun j : ℕ => anchorCutCovMatrix M X (r ((j:ℝ)/population n))
    (fun i => markedAnchorResponse M (φ i) X k j)
  C 0 + (population n)⁻¹ • ∑ j ∈ Finset.range k, C j

theorem markedAnchorCov_posSemidef [Fintype ι] (M : Model d) (φ : ι → Point d → ℝ) (k : ℕ)
    (X : Label n → Point d) : (markedAnchorCov M φ n k X).PosSemidef :=
  (anchorCutCovMatrix_posSemidef ..).add ((Matrix.posSemidef_sum _ fun _ _ =>
    anchorCutCovMatrix_posSemidef ..).smul (show 0 ≤ (population n)⁻¹ by unfold population; positivity))

theorem markedAnchorCov_diag (M : Model d) (φ : ι → Point d → ℝ) (k : ℕ)
    (X : Label n → Point d) (i : ι) :
    markedAnchorCov M φ n k X i i =
      anchorGridVariance M n k X (markedAnchorResponse M (φ i) X k) := by
  simp [markedAnchorCov, Matrix.sum_apply, anchorCutCovMatrix, anchorGridVariance,
    anchorCutVariance, div_eq_mul_inv, mul_comm]

def subsampledMarkedCov (M : Model d) (B : AnchorBudget) (φ : ι → Point d → ℝ) (n k : ℕ)
    (X : Label n → Point d) : Matrix ι ι ℝ :=
  markedAnchorCov M φ (B.row n) (completed (B.row n) ((k:ℝ)/population n)) (B.cloud n X)

theorem subsampledMarkedCov_likelihood (M : Model d) (B : AnchorBudget) (φ : ι → Point d → ℝ)
    (k : ℕ) (X : Label n → Point d) (i : ι) (hi : φ i = M.likelihood) :
    subsampledMarkedCov M B φ n k X i i = subsampledEvidenceVariance M B n k X := by
  rw [subsampledMarkedCov, markedAnchorCov_diag, hi]
  unfold subsampledEvidenceVariance anchorEvidenceVariance
  congr 1
  funext j x
  simp only [markedAnchorResponse, anchorGridResponse, markedGridCorrection_likelihood]

/-- At event zero the mass-one cut admits every label, including all ties.
The fitted cross-covariance uses the empirical probability measure on the
full anchor cloud, so its divisor is the anchor count. -/
theorem markedAnchorCov_zero (M : Model d) (φ : ι → Point d → ℝ)
    (X : Label n → Point d) (i j : ι) :
    markedAnchorCov M φ n 0 X i j =
      testCov (fun g => (∑ u, g (X u)) / population n) (φ i) (φ j) := by
  have hN : population n ≠ 0 := by unfold population; positivity
  have he : anchorCutMean M X 1 = fun g => (∑ u, g (X u)) / population n := by
    funext g
    have hcard : (∑ _u : Label n, (1 : ℝ)) = population n := by simp [Label,population]
    simp [anchorCutMean,recordedCutAverage,recordedPotentialCut,hcard,div_self hN]
  have hr (g : Point d → ℝ) : markedAnchorResponse M g X 0 0 = g := by
    funext x
    simp [markedAnchorResponse,markedGridCorrection,r]
  simp [markedAnchorCov,anchorCutCovMatrix,hr,r,he]

theorem subsampledMarkedCov_zero (M : Model d) (B : AnchorBudget) (φ : ι → Point d → ℝ)
    (X : Label n → Point d) (i j : ι) :
    subsampledMarkedCov M B φ n 0 X i j =
      testCov (fun g => (∑ u, g (B.cloud n X u)) / population (B.row n)) (φ i) (φ j) := by
  simp [subsampledMarkedCov,completed,markedAnchorCov_zero]

end NestedSampling
