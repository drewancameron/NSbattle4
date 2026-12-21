module

public import ParticleG3Gram
public import ParticleG3TotalBound
public import ParticleG3Cut

/-! # G3. The observed covariance matrix and its two-slot target -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped Matrix
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- A mark can occur in either role, at any number of times. -/
inductive G3Kind
  | cut
  | total

/-- Fitted scores depend on the run and the mark alone. -/
def g3Score (i : G3Kind) (f : Point d → ℝ) : G3Array M :=
  match i with
  | .cut => fun n k a ω => cutScore S n k a ω f
  | .total => fun n k a ω => totalScore S n k a ω f

def g3Response (i : G3Kind) (f : Point d → ℝ) (t : ℝ) : ℝ → Point d → ℝ :=
  match i with
  | .cut => fun s => refreshBackward M S.moves s t (cutTest M (r t) f)
  | .total => totalCurve S t f

def g3Target (i : G3Kind) (f : Point d → ℝ) (j : G3Kind) (g : Point d → ℝ) (t u : ℝ) :=
  let U := g3Response S i f t
  let V := g3Response S j g u
  generalDrivingCov M t (U 0) U u (V 0) V

def g3Covariance (I : Fin p → G3Kind) (F : Fin p → Point d → ℝ) (T : Fin p → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => g3Gram (g3Score S (I i) (F i)) (g3Score S (I j) (F j)) n ω (T i) (T j)

/-- One shared founder coordinate for each pair, with divisor N even
when some families have become extinct. -/
theorem founderGram_posSemidef {n : ℕ} (A : Fin p → Label n → ℝ) :
    Matrix.PosSemidef (fun i j => (∑ a, A i a * A j a) / population n :
      Matrix (Fin p) (Fin p) ℝ) := by
  let P : Matrix (Fin p) (Label n) ℝ := A
  have he : (fun i j => (∑ a, A i a * A j a) / population n :
      Matrix (Fin p) (Fin p) ℝ) = (population n)⁻¹ • (P * Pᴴ) := by
    ext i j
    rw [Matrix.smul_apply,Matrix.mul_apply]
    exact div_eq_inv_mul _ _
  rw [he]
  exact (Matrix.posSemidef_self_mul_conjTranspose P).smul
    (show 0 ≤ (population n)⁻¹ by unfold population; positivity)

theorem g3Covariance_posSemidef (I : Fin p → G3Kind) (F : Fin p → Point d → ℝ)
    (T : Fin p → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (g3Covariance S I F T n ω).PosSemidef :=
  founderGram_posSemidef (n := n) fun i a => g3Score S (I i) (F i) n (completed n (T i)) a ω

theorem g3Observed_score {H C : ℝ} {f : Point d → ℝ} (hH : 0 ≤ H) (i : G3Kind)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    ∃ B, G3Observed S H (g3Score S i f) B := by
  cases i with
  | cut => exact g3Observed_cut S hH hf bf
  | total => exact g3Observed_total S hH hf bf

theorem measurable_g3Score (i : G3Kind) {f : Point d → ℝ} (hf : Measurable f)
    (n k : ℕ) (a : Label n) : Measurable (g3Score S i f n k a) := by
  cases i with
  | cut => exact measurable_cutScore S n k a hf
  | total =>
    exact (measurable_totalScore S n k a hf).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl

end ParticleReview
