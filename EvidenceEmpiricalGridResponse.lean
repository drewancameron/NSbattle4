module

public import EvidenceEmpiricalTransition
public import EvidencePrefixResponsePivot

/-! # A finite backward response on the recorded event grid

The original initial cloud supplies the strict cuts and the quadrature for
the empirical transition. The variance evaluates this response on the live
clouds reconstructed from the prefix. `EvidenceGridFitLimit` proves
convergence of the recursion on their recorded positions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NestedSampling
variable {d n : ℕ}

/-- Countdown form of an explicit step from event j+1 back to event j.
The continuation is used without a transition outside the strict cut.
The first natural number is the remaining number of cells, the second is
the current event index. -/
def empiricalGridCorrection (M : Model d) (X : Label n → Point d) :
    ℕ → ℕ → Point d → ℝ
  | 0, _, _ => 0
  | q+1, j, x =>
    let a := r ((j : ℝ)/population n)
    let D := empiricalGridCorrection M X q (j+1)
    if recordedPotentialCut (M.V ∘ X) a (M.V x) then
      a / population n * (empiricalReplacementTest M X a M.likelihood x - M.likelihood x)
        + D x + (1 / population n) * empiricalReplacementTest M X a D x
    else D x

/-- With the endpoint k fixed, one step uses the fitted cut at j/N for both
the likelihood increment and the continuation. The unmodified continuation
is retained even when the seed fails this cut. -/
theorem empiricalGridCorrection_step (M : Model d) (X : Label n → Point d)
    {j k : ℕ} (hj : j < k) (x : Point d) :
    let a := r ((j : ℝ)/population n)
    let D := empiricalGridCorrection M X (k-(j+1)) (j+1)
    empiricalGridCorrection M X (k-j) j x =
      (if recordedPotentialCut (M.V ∘ X) a (M.V x) then
        a / population n * (empiricalReplacementTest M X a M.likelihood x - M.likelihood x)
      else 0) + D x +
      (if recordedPotentialCut (M.V ∘ X) a (M.V x) then
        (1 / population n) * empiricalReplacementTest M X a D x
      else 0) := by
  intro a D
  rw [show k-j = k-(j+1)+1 by omega, empiricalGridCorrection]
  by_cases h : recordedPotentialCut (M.V ∘ X) a (M.V x) <;> simp only [a, D] at h ⊢ <;> simp [h]

/-- At event k the correction vanishes. For earlier events the recursion
uses k-j cells. The same expression is defined for j beyond the prefix. -/
def empiricalGridResponse (M : Model d) (n k : ℕ) (p : EvidencePrefix d n k)
    (j : ℕ) (x : Point d) : ℝ :=
  r ((j : ℝ)/population n) * M.likelihood x +
    empiricalGridCorrection M p.1 (k-j) j x

@[simp] theorem empiricalGridResponse_terminal (M : Model d) (n k : ℕ)
    (p : EvidencePrefix d n k) (x : Point d) :
    empiricalGridResponse M n k p k x = r ((k : ℝ)/population n) * M.likelihood x := by
  simp [empiricalGridResponse, empiricalGridCorrection]

theorem measurable_empiricalGridCorrection (M : Model d) (q j : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {X : Ω → Label n → Point d} {x : Ω → Point d}
    (hX : Measurable X) (hx : Measurable x) :
    Measurable (fun y => empiricalGridCorrection M (X y) q j (x y)) := by
  induction q generalizing j Ω with
  | zero => exact measurable_const
  | succ q ih =>
    let a := r ((j : ℝ)/population n)
    let D := fun y => empiricalGridCorrection M (X y) q (j+1)
    have hD : Measurable (Function.uncurry D) :=
      ih (j+1) (hX.comp measurable_fst) measurable_snd
    have hv := M.V_smooth.continuous.measurable
    have hz : Measurable (fun y => M.V ∘ X y) := Measurable.of_eval fun i =>
      hv.comp (hX.eval (a := i))
    have hs := measurableSet_recordedPotentialCut hz (measurable_const (a := a)) (hv.comp hx)
    have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
    have hP := measurable_empiricalReplacementTest M hX (measurable_const (a := a))
      (f := fun _ => M.likelihood) (hL.comp measurable_snd) hx
    have hQ := measurable_empiricalReplacementTest M hX (measurable_const (a := a)) hD hx
    have hd := ih (j+1) hX hx
    simp only [empiricalGridCorrection]
    exact Measurable.ite hs
      ((((hP.sub (hL.comp hx)).const_mul _).add hd).add (hQ.const_mul _)) hd

theorem measurable_empiricalGridResponse (M : Model d) (n k j : ℕ) :
    Measurable (fun z : EvidencePrefix d n k × Point d => empiricalGridResponse M n k z.1 j z.2) :=
  ((M.toSamplerData.likelihood_measurable.comp measurable_snd).const_mul _).add
    (measurable_empiricalGridCorrection M (k-j) j (measurable_fst.comp measurable_fst) measurable_snd)

/-- Joint Borel dependence on the prefix, cell index and point. -/
theorem measurable_empiricalGridResponse_joint (M : Model d) (n k : ℕ) :
    Measurable (fun z : (EvidencePrefix d n k × Point d) × ℕ =>
      empiricalGridResponse M n k z.1.1 z.2 z.1.2) :=
  measurable_from_prod_countable_left (measurable_empiricalGridResponse M n k)

private theorem grid_mass_le_one (n j : ℕ) : r ((j : ℝ)/population n) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold population; positivity))

theorem abs_empiricalGridCorrection_le (M : Model d) (X : Label n → Point d)
    (q j : ℕ) (x : Point d) :
    |empiricalGridCorrection M X q j x| ≤ (1 + 1 / population n)^q - 1 := by
  have hN : 0 < population n := by unfold population; positivity
  induction q generalizing j x with
  | zero => simp [empiricalGridCorrection]
  | succ q ih =>
    let a := r ((j : ℝ)/population n)
    let D := empiricalGridCorrection M X q (j+1)
    let B := (1 + 1 / population n)^q - 1
    have hD (y) : |D y| ≤ B := ih (j+1) y
    have h₀ := empiricalReplacementTest_mono M X a
      (show (fun _ => (0:ℝ)) ≤ M.likelihood from fun y => (M.likelihood_pos y).le)
    have h₁ := empiricalReplacementTest_mono M X a
      (show M.likelihood ≤ (fun _ => (1:ℝ)) from fun y => M.likelihood_le_one y)
    rw [empiricalReplacementTest_const] at h₀ h₁
    have hΔ : |empiricalReplacementTest M X a M.likelihood x - M.likelihood x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h₀ x, h₁ x, M.likelihood_pos x, M.likelihood_le_one x]
    have hA : 0 < a := Real.exp_pos _
    have hf : |a / population n *
        (empiricalReplacementTest M X a M.likelihood x - M.likelihood x)| ≤
        1 / population n * 1 := by
      rw [abs_mul, abs_of_pos (div_pos hA hN)]
      exact mul_le_mul (div_le_div_of_nonneg_right (grid_mass_le_one n j) hN.le)
        hΔ (abs_nonneg _) (by positivity)
    have hp : |1 / population n * empiricalReplacementTest M X a D x| ≤
        1 / population n * B := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / population n)]
      exact mul_le_mul_of_nonneg_left (abs_empiricalReplacementTest_le M X a hD x) (by positivity)
    rw [show (1 + 1 / population n)^(q+1) - 1 =
      1 / population n * 1 + B + 1 / population n * B by unfold B; rw [pow_succ]; ring]
    simp only [empiricalGridCorrection]
    split
    · exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hf (hD x))) hp)
    · have hB := (abs_nonneg _).trans (hD x)
      exact (hD x).trans ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))

/-- Uniform over all prefixes and all event indices, including the empty prefix. -/
theorem abs_empiricalGridResponse_le (M : Model d) (n k : ℕ) (p : EvidencePrefix d n k)
    (j : ℕ) (x : Point d) :
    |empiricalGridResponse M n k p j x| ≤ Real.exp ((k : ℝ)/population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have h1 : |r ((j : ℝ)/population n) * M.likelihood x| ≤ 1 := by
    rw [abs_of_pos (mul_pos (show 0 < r _ from Real.exp_pos _) (M.likelihood_pos x))]
    exact (mul_le_mul_of_nonneg_right (grid_mass_le_one n j) (M.likelihood_pos x).le).trans
      (by simpa using M.likelihood_le_one x)
  conv_rhs => rw [show Real.exp ((k : ℝ)/population n) = 1 + (Real.exp ((k : ℝ)/population n) - 1) by ring]
  refine (abs_add_le ..).trans (add_le_add h1 ((abs_empiricalGridCorrection_le M p.1 (k-j) j x).trans ?_))
  refine sub_le_sub ?_ le_rfl
  calc
    _ ≤ Real.exp (1 / population n) ^ (k-j) := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp (1 / population n)) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.sub_le k j) hN.le)

theorem empiricalGridResponse_locallyBounded (M : Model d) (t : ℝ) :
    PrefixResponseLocallyBounded M t
      (fun n k p s => empiricalGridResponse M n k p (completed n s)) := by
  refine ⟨1, Real.exp (t+1), zero_lt_one, ?_⟩
  intro n k hk ω s _ x
  have hu : (k : ℝ)/population n ≤ t+1 := by linarith [(abs_le.mp hk).2]
  refine (abs_empiricalGridResponse_le M n k _ _ x).trans ?_
  gcongr

end NestedSampling
