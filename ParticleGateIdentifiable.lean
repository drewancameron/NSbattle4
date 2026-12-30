module

public import ParticleGateBalance
public import ParticleGateCovariance

/-! # Three proposal coordinates on a square

The three off-diagonal transition probabilities from a single corner
identify the quadratic filter. Even a family fitted to two surviving
labels cannot be expressed by varying a scalar mixture of two fixed
kernels. The base proposal here is an independent redraw. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Gate.Square
open Menu Mix.Covariance

abbrev State := Bool × Bool
abbrev prior := uniformFinite State
abbrev corner : State := (true,true)
abbrev left : State := (false,true)
abbrev down : State := (true,false)
abbrev opposite : State := (false,false)

def x (a : State) : ℝ := if a.1 then 1 else 0
def y (a : State) : ℝ := if a.2 then 1 else 0

def filterFamily := quadratic (x := x) (y := y) .of_discrete .of_discrete

def move (p : Shape) : Kernel State State :=
  kernel (Kernel.const State prior) (filterFamily.prob p) (filterFamily.section_measurable p)

instance (p : Shape) : IsMarkovKernel (move p) := by unfold move; infer_instance

theorem move_reversible (p : Shape) : (move p).IsReversible prior := by
  apply Gate.reversible _ _ _ _ (filterFamily.symm p)
  intro A B hA hB
  simp only [Kernel.const_apply,setLIntegral_const,mul_comm]

/-- Each proposed off-diagonal destination has prior mass one quarter. -/
theorem move_atom (p : Shape) {a b : State} (h : a ≠ b) :
    (move p a {b}).toReal = (chance p (x a - x b) (y a - y b) : ℝ) / 4 := by
  have hm : (prior {b}).toReal = 1/4 := by
    norm_num [prior,State,uniformFinite,Measure.uniformOfFinset_apply]
    exact Finset.card_eq_one.mpr ⟨b, by ext a; simp⟩
  rw [move,kernel_apply_set _ _ _ a (measurableSet_singleton b),
    indicator_of_notMem (show a ∉ ({b} : Set State) from h),
    add_zero,lintegral_singleton,Kernel.const_apply,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (filterFamily.prob p a b).2.1,hm]
  rw [filterFamily,quadratic_apply]
  ring

/-- Only one row is needed to identify the three entries, including
the sign of the off-diagonal entry. -/
theorem row_injective : Function.Injective (fun p => move p corner) := by
  intro p q hpq
  have he (b : State) (h : corner ≠ b) :
      chance p (x corner - x b) (y corner - y b) =
        chance q (x corner - x b) (y corner - y b) := by
    apply Subtype.ext
    have hab := congrArg (fun μ : Measure State => (μ {b}).toReal) hpq
    change (move p corner {b}).toReal = (move q corner {b}).toReal at hab
    rw [move_atom p h, move_atom q h] at hab
    linarith only [hab]
  apply chance_injective
  · simpa [x,y,corner,left] using he left (by decide)
  · simpa [x,y,corner,down] using he down (by decide)
  · simpa [x,y,corner,opposite] using he opposite (by decide)

theorem move_injective : Function.Injective move :=
  fun _ _ h => row_injective (congrArg (fun K : Kernel State State => K corner) h)

variable {τ : ℝ}

/-- Survivor labels at the corner and at b, counting multiplicity. -/
def fitted (hτ : 0 < τ) (b : State) : Shape :=
  shape hτ fun i => (features x y i corner + features x y i b) / 2

/-- In a three-label cloud place a worst-ranked state first in the fresh order.
The other two labels survive even if one of them is tied with the victim. -/
theorem fitted_realized (hτ : 0 < τ) (z : State → ℝ) (hz : ∀ a, z a ≤ z opposite)
    (b : State) :
    shape hτ (fun i => physicalMean z (features x y i) (n := 1)
      ![opposite,corner,b] ((decodeOrder 1).symm 1)) = fitted hτ b := by
  let X : Label 1 → State := ![opposite,corner,b]
  have h0 : victimRank z X ((decodeOrder 1).symm 1) = 0 := by
    unfold victimRank
    simp only [Equiv.apply_symm_apply,Equiv.Perm.one_apply]
    refine le_antisymm (Finset.min'_le _ _ ?_) (Fin.zero_le _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact le_antisymm (Finset.le_inf' _ _ fun i _ => sub_le_sub_left (hz (X i)) _)
      (Finset.inf'_le _ (Finset.mem_univ _))
  change shape hτ (fun i => physicalMean z (features x y i) X _) = _
  unfold physicalMean fitted
  simp only [h0, Fin.succAbove_zero, Nat.cast_one]
  congr 1
  funext i
  change (∑ j : Fin 2, features x y i (X j.succ)) / ((1 : ℝ) + 1) = _
  rw [Fin.sum_univ_two, one_add_one_eq_two]
  rfl

private theorem fitted_entries (hτ : 0 < τ) :
    (fitted hτ corner 0 : ℝ) = 0 ∧ (fitted hτ down 0 : ℝ) = 0 ∧
    0 < (fitted hτ left 0 : ℝ) ∧
    (fitted hτ corner 1 : ℝ) = 0 ∧ 0 < (fitted hτ down 1 : ℝ) := by
  norm_num [fitted,shape,diagX,diagY,clip,denom,trace,cross,features,x,y,corner,left,down]
  all_goals positivity

private theorem left_atom (p : Shape) :
    (move p corner {left}).toReal = (3 + (p 0 : ℝ)) / 32 := by
  rw [move_atom p (show corner ≠ left by decide)]
  norm_num [chance,form,x,y,corner,left]
  ring

private theorem mix_left (K : Bool → Kernel State State) (hK : ∀ b, IsMarkovKernel (K b))
    (w : Mix.Weight) :
    (Mix.kernel w K corner {left}).toReal =
      w.val * (K true corner {left}).toReal + (1-w.val) * (K false corner {left}).toReal := by
  let := hK true
  let := hK false
  rw [Mix.kernel_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal w.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr w.2.2)]

/-- No two fixed Markov kernels can reproduce even these fitted proposals.
The mixture weight may be chosen separately for each survivor pair. -/
theorem no_scalar_mixture (hτ : 0 < τ) (K : Bool → Kernel State State)
    (hK : ∀ b, IsMarkovKernel (K b)) :
    ¬ ∀ b : State, ∃ w : Mix.Weight, move (fitted hτ b) = Mix.kernel w K := by
  intro h
  choose w hw using h
  obtain ⟨hc,hd,hl,hc',hd'⟩ := fitted_entries hτ
  have hh (b : State) := (left_atom (fitted hτ b)).symm.trans
    ((congrArg (fun R : Kernel State State => (R corner {left}).toReal) (hw b)).trans
      (mix_left K hK (w b)))
  have he := hh corner
  have hv := hh down
  have hu := hh left
  rw [hc] at he
  rw [hd] at hv
  have hne : (K true corner {left}).toReal - (K false corner {left}).toReal ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at he hu
    linarith only [he,hu,hl]
  have hsame : w corner = w down := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show ((w corner).val - (w down).val) *
      ((K true corner {left}).toReal - (K false corner {left}).toReal) = 0 by
        linarith only [he,hv])).resolve_right hne
  have hi : fitted hτ corner = fitted hτ down := move_injective (by rw [hw,hw,hsame])
  rw [hi] at hc'
  exact hd'.ne hc'.symm

/-- Even allowing a separate weight for every cloud and every order
does not reproduce the matrix fit at population size three. -/
theorem no_cloud_mixture (hτ : 0 < τ) (z : State → ℝ) (hz : ∀ a, z a ≤ z opposite)
    (K : Bool → Kernel State State) (hK : ∀ b, IsMarkovKernel (K b)) :
    ¬ ∀ (X : Label 1 → State) (o : OrderCode 1), ∃ w : Mix.Weight,
      move (shape hτ (fun i => physicalMean z (features x y i) X o)) = Mix.kernel w K := by
  intro h
  apply no_scalar_mixture hτ K hK
  intro b
  rw [← fitted_realized hτ z hz b]
  exact h _ _

end ParticleReview.Gate.Square
