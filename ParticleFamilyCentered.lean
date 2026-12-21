module

public import ParticleThresholdMatrix

/-! # G2. Positive semidefiniteness for conditional means

Center each mark by the observed live mean at its own event index. In the
two signed covariance slots the common-mean correction then cancels exactly.
The result is the Gram matrix of the centered sums over all initial families.
This is a pathwise identity, including on rows where a threshold is missed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped Matrix
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M)

def centeredFamilySum (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (a : Label n) : ℝ :=
  familyLive S n (completed n t) a ω (fun x => f x - S.liveMean n ω (completed n t) f)

def centeredFamilyGram (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) : ℝ :=
  (∑ a, centeredFamilySum S n ω t f a * centeredFamilySum S n ω u g a) / population n

theorem centeredFamilySum_eq (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (a : Label n) :
    centeredFamilySum S n ω t f a = familyLive S n (completed n t) a ω f -
      S.liveMean n ω (completed n t) f * familyLive S n (completed n t) a ω (fun _ => 1) := by
  simp only [centeredFamilySum,familyLive,mul_sub,Finset.sum_sub_distrib,mul_one,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem liveMean_one (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    S.liveMean n ω k (fun _ => 1) = 1 := by
  simp [RefreshSchedule.liveMean,Label]
  positivity

/-- The signed transformation at observed conditional means cancels all four
mean corrections, without a population limit or any positivity assumptions. -/
theorem centeredFamilyGram_eq (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    let m := S.liveMean n ω (completed n t) f
    let l := S.liveMean n ω (completed n u) g
    let K := fun F G => familyCovarianceFit S n ω t F u G
    let e : Point d → ℝ := fun _ => 1
    centeredFamilyGram S n ω t f u g =
      (-m) * (-l) * K e e + (-m) * K e g + (-l) * K f e + K f g := by
  intro m l K e
  let G := fun F G => markedGram S n ω t F u G
  have hm : centeredFamilyGram S n ω t f u g =
      (-m) * (-l) * G e e + (-m) * G e g + (-l) * G f e + G f g := by
    simp only [centeredFamilyGram,centeredFamilySum_eq,G,markedGram,← mul_div_assoc,
      ← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
    apply congrArg (· / _)
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold m l e
    ring
  rw [hm]
  simp only [K,G,e,familyCovarianceFit,liveMean_one,m,l]
  ring

theorem centeredFamilyGram_posSemidef (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : Fin p → ℝ) (f : Fin p → Point d → ℝ) :
    Matrix.PosSemidef (fun i j => centeredFamilyGram S n ω (t i) (f i) (t j) (f j) :
      Matrix (Fin p) (Fin p) ℝ) := by
  let A : Matrix (Fin p) (Label n) ℝ := fun i a => centeredFamilySum S n ω (t i) (f i) a
  have he : (fun i j => centeredFamilyGram S n ω (t i) (f i) (t j) (f j) :
      Matrix (Fin p) (Fin p) ℝ) = (population n)⁻¹ • (A * Aᴴ) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,star_trivial]
    exact div_eq_inv_mul _ _
  rw [he]
  exact (Matrix.posSemidef_self_mul_conjTranspose A).smul
    (show 0 ≤ (population n)⁻¹ by unfold population; positivity)

/-- Conditional-mean entries in a mixed threshold list already have the
centered Gram form. The hit index includes the capped fallback. -/
theorem fittedThresholdCov_mean_mean {H : ℝ} (Q : Fin p → Report d H)
    (i j : Fin p) (hi : (Q i).kind = .threshold 2) (hj : (Q j).kind = .threshold 2)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    fittedThresholdCov S Q n ω i j = centeredFamilyGram S n ω
      (hitTime S H (Q i).time n ω) (Q i).mark (hitTime S H (Q j).time n ω) (Q j).mark := by
  rw [centeredFamilyGram_eq]
  simp [fittedThresholdCov,fittedCoefficients,hi,hj,hitValue,hitTime,completed_grid]

/-- Restricting the fitted matrix to conditional means gives a positive
semidefinite matrix on every row. -/
theorem fittedThresholdCov_means_posSemidef {H : ℝ} (Q : Fin p → Report d H)
    (hQ : ∀ i, (Q i).kind = .threshold 2) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (fittedThresholdCov S Q n ω).PosSemidef := by
  have he : fittedThresholdCov S Q n ω = fun i j => centeredFamilyGram S n ω
      (hitTime S H (Q i).time n ω) (Q i).mark (hitTime S H (Q j).time n ω) (Q j).mark :=
    Matrix.ext fun i j => fittedThresholdCov_mean_mean S Q i j (hQ i) (hQ j) n ω
  rw [he]
  exact centeredFamilyGram_posSemidef S n ω (fun i => hitTime S H (Q i).time n ω)
    (fun i => (Q i).mark)

end ParticleReview
