module

public import ParticlePoolConditional
public import ParticleGatePrior

/-! # Reversible attempts activated by continuous functions of the cut -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {π : Measure X} {z f : X → ℝ} {B : ℝ}

structure Stage (π : Measure X) where
  K : Kernel X X
  markov : IsMarkovKernel K
  rev : K.IsReversible π
  prob : ℝ → Mix.Weight
  continuous : Continuous prob

attribute [instance] Stage.markov

namespace Stage

def move (s : Stage π) (a : ℝ) :=
  Gate.kernel s.K (fun _ _ => s.prob a) measurable_const

instance (s : Stage π) (a : ℝ) : IsMarkovKernel (s.move a) := Gate.markov _ _ _

theorem reversible [IsProbabilityMeasure π] (s : Stage π) (a : ℝ) :
    (s.move a).IsReversible π :=
  Gate.reversible _ _ measurable_const s.rev (fun _ _ => rfl)

def op (s : Stage π) (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) :=
  ∫ y, f (if z y < a then y else x) ∂s.move a x

theorem measurable_op (s : Stage π) (hz : Measurable z) (a : ℝ) (hf : Measurable f) :
    Measurable (s.op z a f) := by
  have h : Measurable (fun t : X × X => f (if z t.2 < a then t.2 else t.1)) :=
    hf.comp (Measurable.ite (measurableSet_lt (hz.comp measurable_snd) measurable_const)
      measurable_snd measurable_fst)
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := s.move a)).measurable

theorem abs_op_le (s : Stage π) (z : X → ℝ) (a : ℝ) (hb : ∀ x, |f x| ≤ B) (x : X) :
    |s.op z a f x| ≤ B := Pool.abs_expect_le _ (fun _ => hb _)

theorem op_eq (s : Stage π) (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (x : X) :
    s.op z a f x = (s.prob a).val * (∫ y, f (if z y < a then y else x) ∂s.K x) +
      (1 - (s.prob a).val) * f x := by
  let g := fun y => f (if z y < a then y else x)
  have hg : Measurable g := hf.comp
    (Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const)
  have bg (y) : |g y| ≤ B := hb _
  have gx : g x = f x := by simp [g]
  let p := s.prob a
  have ht := Gate.measurable_trial (fun _ _ : X => p) measurable_const x
  have hi : Integrable (fun w : ℝ × X => g (if w.1 < p.val then w.2 else x))
      (unitDraw.prod (s.K x)) :=
    .of_bound (hg.comp ht).aestronglyMeasurable B (ae_of_all _ fun _ => bg _)
  have hi' : Integrable g (s.K x) :=
    .of_bound hg.aestronglyMeasurable B (ae_of_all _ bg)
  change (∫ y, g y ∂(unitDraw.prod (s.K x)).map (fun w => if w.1 < p.val then w.2 else x)) = p.val * (∫ y, g y ∂s.K x) + (1 - p.val) * f x
  have hc : (∫ _ : X, (1-p.val)*f x ∂s.K x) = (1-p.val)*f x := by simp
  rw [integral_map ht.aemeasurable hg.aestronglyMeasurable,
    integral_prod_symm _ hi, ← integral_const_mul, ← hc, ← integral_add
      (hi'.const_mul p.val) (integrable_const _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (fun u : ℝ => g (if u < p.val then y else x)) =
      fun u => (Set.Iio p.val).indicator (fun _ => g y - f x) u + f x := by
    funext u
    by_cases hu : u < p.val <;> simp [hu,gx]
  change (∫ u, g (if u < p.val then y else x) ∂unitDraw) = p.val * g y + (1-p.val)*f x
  rw [e, integral_add ((integrable_const _).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator_const _ measurableSet_Iio, integral_const, measureReal_def,
    Mix.coin_true, ENNReal.toReal_ofReal p.2.1, probReal_univ, one_smul, smul_eq_mul]
  ring

end Stage

def applyList (z : X → ℝ) (a : ℝ) (l : List (Stage π)) (f : X → ℝ) : X → ℝ :=
  l.foldr (fun s g => s.op z a g) f

theorem properties (hz : Measurable z) (a : ℝ) (l : List (Stage π))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Measurable (applyList z a l f) ∧ ∀ x, |applyList z a l f x| ≤ B := by
  induction l with
  | nil => exact ⟨hf,hb⟩
  | cons s l ih => exact ⟨s.measurable_op hz a ih.1,s.abs_op_le z a ih.2⟩

def Resets (z : X → ℝ) (a : ℝ) (l : List (Stage π)) : Prop :=
  ∀ {f : X → ℝ} {B : ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
    ∃ v : ℝ, ∀ x, z x ≤ a → applyList z a l f x = v

theorem Resets.left {a : ℝ} {l : List (Stage π)} (h : Resets z a l) (k : List (Stage π)) :
    Resets z a (k ++ l) := by
  induction k with
  | nil => exact h
  | cons s k ih =>
    intro f B hf hb
    obtain ⟨v,hv⟩ := ih hf hb
    refine ⟨v,fun x hx => ?_⟩
    change (∫ y, applyList z a (k ++ l) f (if z y < a then y else x) ∂s.move a x) = v
    have he (y) : applyList z a (k ++ l) f (if z y < a then y else x) = v := by
      split
      · exact hv _ (le_of_lt ‹_›)
      · exact hv x hx
    simp_rw [he]
    simp

theorem Resets.right {a : ℝ} {l : List (Stage π)} (h : Resets z a l) (hz : Measurable z)
    (k : List (Stage π)) : Resets z a (l ++ k) := by
  intro f B hf hb
  have ht := properties hz a k hf hb
  simpa only [applyList,List.foldr_append] using h ht.1 ht.2

end ParticleReview.Slice
