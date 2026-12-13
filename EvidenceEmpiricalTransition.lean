module

public import EvidenceProposalDensity
public import EvidenceRecordedCalibration

/-! # Finite approximation of a constrained Metropolis replacement

The only anchors are the N initial positions of the recorded run. Each
attempt distributes weight among the anchors and the actual current seed.
All T iterations reuse the same anchors and require no auxiliary draws.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- The prior-proposal importance ratio for one accepted move, with the
strict recorded potential cut and empirical divisor N. -/
def empiricalMoveWeight (M : Model d) (X : Label n → Point d) (a : ℝ) (x : Point d)
    (i : Label n) : ℝ :=
  if recordedPotentialCut (M.V ∘ X) a (M.V (X i)) then
    M.toSamplerData.proposalDensity (X i - x) / max (M.p x) (M.p (X i)) / population n
  else 0

def empiricalMoveProb (M : Model d) (X : Label n → Point d) (a : ℝ) (x : Point d)
    (i : Label n) : ℝ :=
  empiricalMoveWeight M X a x i / max 1 (∑ j, empiricalMoveWeight M X a x j)

def empiricalAttemptTest (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  (∑ i, empiricalMoveProb M X a x i * f (X i)) +
    (1 - ∑ i, empiricalMoveProb M X a x i) * f x

def empiricalReplacementTest (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : Point d → ℝ) (x : Point d) : ℝ :=
  ((empiricalAttemptTest M X a)^[M.T] f) x

theorem empiricalMoveWeight_nonneg (M : Model d) (X : Label n → Point d) (a : ℝ)
    (x : Point d) (i : Label n) : 0 ≤ empiricalMoveWeight M X a x i := by
  unfold empiricalMoveWeight
  split
  · exact div_nonneg (div_nonneg (M.toSamplerData.proposalDensity_nonneg _)
      ((M.p_pos _).le.trans (le_max_left ..))) (by unfold population; positivity)
  · exact le_rfl

theorem empiricalMoveProb_nonneg (M : Model d) (X : Label n → Point d) (a : ℝ)
    (x : Point d) (i : Label n) : 0 ≤ empiricalMoveProb M X a x i :=
  div_nonneg (empiricalMoveWeight_nonneg M X a x i) (zero_le_one.trans (le_max_left ..))

theorem sum_empiricalMoveProb_le_one (M : Model d) (X : Label n → Point d) (a : ℝ)
    (x : Point d) : ∑ i, empiricalMoveProb M X a x i ≤ 1 := by
  unfold empiricalMoveProb
  rw [← Finset.sum_div, div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left ..))]
  exact le_max_right ..

theorem empiricalAttemptTest_const (M : Model d) (X : Label n → Point d) (a c : ℝ) :
    empiricalAttemptTest M X a (fun _ => c) = fun _ => c := by
  funext x
  rw [empiricalAttemptTest, ← Finset.sum_mul]
  ring

theorem empiricalAttemptTest_mono (M : Model d) (X : Label n → Point d) (a : ℝ) :
    Monotone (empiricalAttemptTest M X a) := by
  intro f g h x
  exact add_le_add (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h (X i)) (empiricalMoveProb_nonneg M X a x i))
    (mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr (sum_empiricalMoveProb_le_one M X a x)))

theorem empiricalReplacementTest_const (M : Model d) (X : Label n → Point d) (a c : ℝ) :
    empiricalReplacementTest M X a (fun _ => c) = fun _ => c :=
  Function.iterate_fixed (empiricalAttemptTest_const M X a c) M.T

theorem empiricalReplacementTest_mono (M : Model d) (X : Label n → Point d) (a : ℝ) :
    Monotone (empiricalReplacementTest M X a) :=
  (empiricalAttemptTest_mono M X a).iterate M.T

theorem abs_empiricalReplacementTest_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    |empiricalReplacementTest M X a f x| ≤ B := by
  have h₁ := empiricalReplacementTest_mono M X a
    (show (fun _ => -B) ≤ f from fun y => (abs_le.mp (hb y)).1)
  have h₂ := empiricalReplacementTest_mono M X a
    (show f ≤ (fun _ => B) from fun y => (abs_le.mp (hb y)).2)
  rw [empiricalReplacementTest_const] at h₁ h₂
  exact abs_le.mpr ⟨h₁ x,h₂ x⟩

theorem measurable_empiricalMoveWeight (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {x : Ω → Point d} (hX : Measurable X) (ha : Measurable a)
    (hx : Measurable x) (i : Label n) :
    Measurable (fun z => empiricalMoveWeight M (X z) (a z) (x z) i) := by
  have hV := M.V_smooth.continuous.measurable
  have hp := M.p_smooth.continuous.measurable
  have hz : Measurable (fun z => M.V ∘ X z) :=
    Measurable.of_eval fun j => hV.comp ((measurable_pi_apply j).comp hX)
  have hi := (measurable_pi_apply i).comp hX
  exact Measurable.ite (measurableSet_recordedPotentialCut hz ha (hV.comp hi))
    (((M.toSamplerData.measurable_proposalDensity.comp (hi.sub hx)).div
      ((hp.comp hx).max (hp.comp hi))).div_const _) measurable_const

theorem measurable_empiricalMoveProb (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {x : Ω → Point d} (hX : Measurable X) (ha : Measurable a)
    (hx : Measurable x) (i : Label n) :
    Measurable (fun z => empiricalMoveProb M (X z) (a z) (x z) i) :=
  (measurable_empiricalMoveWeight M hX ha hx i).div (measurable_const.max
    (Finset.measurable_fun_sum _ fun j _ => measurable_empiricalMoveWeight M hX ha hx j))

theorem measurable_empiricalAttemptTest (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {f : Ω → Point d → ℝ} {x : Ω → Point d} (hX : Measurable X)
    (ha : Measurable a) (hf : Measurable (Function.uncurry f)) (hx : Measurable x) :
    Measurable (fun z => empiricalAttemptTest M (X z) (a z) (f z) (x z)) := by
  have hm := measurable_empiricalMoveProb M hX ha hx
  exact (Finset.measurable_fun_sum _ fun i _ =>
    (hm i).mul (hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hX)))).add
    ((measurable_const.sub (Finset.measurable_fun_sum _ fun i _ => hm i)).mul
      (hf.comp (measurable_id.prodMk hx)))

theorem measurable_empiricalReplacementTest (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {f : Ω → Point d → ℝ} {x : Ω → Point d} (hX : Measurable X)
    (ha : Measurable a) (hf : Measurable (Function.uncurry f)) (hx : Measurable x) :
    Measurable (fun z => empiricalReplacementTest M (X z) (a z) (f z) (x z)) := by
  have hi (k : ℕ) : Measurable (Function.uncurry
      (fun z => (empiricalAttemptTest M (X z) (a z))^[k] (f z))) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      let g := fun z => (empiricalAttemptTest M (X z) (a z))^[k] (f z)
      have hg : Measurable (Function.uncurry (fun p : Ω × Point d => g p.1)) := by
        convert ih.comp (show Measurable (fun p : (Ω × Point d) × Point d => (p.1.1,p.2)) from
          (measurable_fst.comp measurable_fst).prodMk measurable_snd) using 1
        funext p
        rfl
      convert measurable_empiricalAttemptTest M (hX.comp measurable_fst)
        (ha.comp measurable_fst) hg measurable_snd using 1
      funext p
      exact congrFun (Function.iterate_succ_apply' (empiricalAttemptTest M (X p.1) (a p.1)) k (f p.1)) p.2
  convert (hi M.T).comp (measurable_id.prodMk hx) using 1
  funext z
  rfl

/-- Single-step form separating the empirical increment from the
normalization of the total proposed move mass. -/
theorem empiricalAttemptTest_eq_increment (M : Model d) (X : Label n → Point d) (a : ℝ)
    (f : Point d → ℝ) (x : Point d) :
    empiricalAttemptTest M X a f x = f x +
      (∑ i, empiricalMoveWeight M X a x i * (f (X i) - f x)) /
        max 1 (∑ i, empiricalMoveWeight M X a x i) := by
  have he : empiricalAttemptTest M X a f x =
      f x + ∑ i, empiricalMoveProb M X a x i * (f (X i) - f x) := by
    simp only [empiricalAttemptTest, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [he, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [empiricalMoveProb, div_mul_eq_mul_div]

theorem abs_empiricalAttemptTest_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    |empiricalAttemptTest M X a f x| ≤ B := by
  have h₁ := empiricalAttemptTest_mono M X a
    (show (fun _ => -B) ≤ f from fun y => (abs_le.mp (hb y)).1)
  have h₂ := empiricalAttemptTest_mono M X a
    (show f ≤ (fun _ => B) from fun y => (abs_le.mp (hb y)).2)
  rw [empiricalAttemptTest_const] at h₁ h₂
  exact abs_le.mpr ⟨h₁ x,h₂ x⟩

end NestedSampling
