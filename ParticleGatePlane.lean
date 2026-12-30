module

public import ParticleGateRidge
public import ParticleGateDirections

/-! # Independent proposals on the square distinguish all ellipsoids

Every pair of distinct shapes can be separated by an open set of
destinations for an open set of seeds, both of positive prior mass.
Hence a fixed finite menu with nonnegative weights independent of the
seed can cover only finitely many shapes, even up to prior-null sets. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview.CurvedRidge
open Gate

def planeMove (p : Shape) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Gate.kernel (Kernel.const _ prior) (ballGate.prob p) (ballGate.section_measurable p)

instance (p : Shape) : IsMarkovKernel (planeMove p) := by unfold planeMove; infer_instance

theorem planeMove_reversible (p : Shape) : (planeMove p).IsReversible prior := by
  apply Gate.reversible _ _ _ _ (ballGate.symm p)
  intro A B hA hB
  simp only [Kernel.const_apply,setLIntegral_const,mul_comm]

private def square := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

private theorem prior_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : ℝ × ℝ}
    (ha : a ∈ U) (ha' : a ∈ square) : 0 < prior U := by
  rw [prior,unitDraw,Measure.prod_restrict,← Measure.volume_eq_prod,
    Measure.restrict_apply hU.measurableSet]
  exact (hU.inter (isOpen_Ioo.prod isOpen_Ioo)).measure_pos volume ⟨a,ha,ha'⟩

private def level (p : Shape) (z : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  let u := z.1.1 - z.2.1
  let v := z.1.2 - z.2.2
  2 * form p u v - (u ^ 2 + v ^ 2)

private theorem continuous_level (p : Shape) : Continuous (level p) := by
  unfold level form
  fun_prop

private theorem planeMove_pos {a : ℝ × ℝ} {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (ha : a ∉ V) (p : Shape) :
    0 < planeMove p a V ↔ 0 < prior ({b | level p (a,b) < 1} ∩ V) := by
  have hm : Measurable (fun b => ENNReal.ofReal (ballGate.prob p a b : ℝ)) :=
    (measurable_subtype_coe.comp (ballGate.section_measurable p).of_uncurry_left).ennreal_ofReal
  have he : Function.support (fun b => ENNReal.ofReal (ballGate.prob p a b : ℝ)) =
      {b | level p (a,b) < 1} := by
    ext b
    rw [Function.mem_support,← pos_iff_ne_zero,ENNReal.ofReal_pos,ballGate,ball_apply,ball_pos]
    rfl
  rw [planeMove,Gate.kernel_apply_set _ _ _ _ hV,indicator_of_notMem ha,add_zero,
    Kernel.const_apply,setLIntegral_pos_iff hm,he]

private theorem plane_separate {p q : Shape} {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    (hp : 0 < (ballChance p u v : ℝ)) (hq : 1 < 2 * form q u v - (u^2 + v^2)) :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ 0 < prior U ∧ 0 < prior V ∧
      ∀ a ∈ U, 0 < planeMove p a V ∧ planeMove q a V = 0 := by
  let a : ℝ × ℝ := ((1+u)/2,(1+v)/2)
  let b : ℝ × ℝ := ((1-u)/2,(1-v)/2)
  have ha : a ∈ square := by
    simp only [a,square,mem_prod,mem_Ioo]
    constructor <;> constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2,
      (abs_lt.mp hv).1,(abs_lt.mp hv).2]
  have hb : b ∈ square := by
    simp only [b,square,mem_prod,mem_Ioo]
    constructor <;> constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2,
      (abs_lt.mp hv).1,(abs_lt.mp hv).2]
  let S := {z | level p z < 1} ∩ {z | 1 < level q z}
  have ho : IsOpen S := (isOpen_lt (continuous_level p) continuous_const).inter
    (isOpen_lt continuous_const (continuous_level q))
  have hab : (a,b) ∈ S := by
    have he (w : Shape) : level w (a,b) = 2 * form w u v - (u^2 + v^2) := by
      change 2 * form w (a.1-b.1) (a.2-b.2) - ((a.1-b.1)^2 + (a.2-b.2)^2) = _
      rw [show a.1-b.1 = u by dsimp [a,b]; ring,show a.2-b.2 = v by dsimp [a,b]; ring]
    exact ⟨(he p).trans_lt ((ball_pos p u v).mp hp),hq.trans_eq (he q).symm⟩
  obtain ⟨U,V,hU,hV,haU,hbV,hUV⟩ := isOpen_prod_iff.mp ho a b hab
  have hm := prior_open hV hbV hb
  refine ⟨U,V,hU,hV,prior_open hU haU ha,hm,?_⟩
  intro x hx
  have hh (y) (hy : y ∈ V) : level p (x,y) < 1 ∧ 1 < level q (x,y) := hUV ⟨hx,hy⟩
  have hn : x ∉ V := by
    intro hy
    have h := (hh x hy).2
    norm_num [level,form] at h
  constructor
  · rw [planeMove_pos hV.measurableSet hn]
    exact hm.trans_le (measure_mono (fun y hy => ⟨(hh y hy).1,hy⟩))
  · apply nonpos_iff_eq_zero.mp
    rw [← not_lt,planeMove_pos hV.measurableSet hn]
    have he : {y | level q (x,y) < 1} ∩ V = ∅ := by
      exact eq_empty_of_forall_notMem fun y hy => (hh y hy.2).2.not_gt hy.1
    simp [he]

/-- It is enough to compare the positivity of the probabilities of open
sets. Each tested set may have a different exceptional set of seeds. -/
theorem plane_support_identifies {p q : Shape}
    (h : ∀ V : Set (ℝ × ℝ), IsOpen V →
      ∀ᵐ a ∂prior, 0 < planeMove p a V ↔ 0 < planeMove q a V) : p = q := by
  by_contra hne
  obtain ⟨u,v,hu,hv,hdir⟩ := Gate.separates hne
  have aux {p q : Shape} (hp : 0 < (ballChance p u v : ℝ))
      (hq : 1 < 2 * form q u v - (u^2 + v^2))
      (hh : ∀ V : Set (ℝ × ℝ), IsOpen V →
        ∀ᵐ a ∂prior, 0 < planeMove p a V → 0 < planeMove q a V) : False := by
    obtain ⟨U,V,_,hV,hU,_,hsep⟩ := plane_separate hu hv hp hq
    refine hU.ne' (measure_mono_null ?_ (ae_iff.mp (hh V hV)))
    intro a ha hpos
    exact (hpos (hsep a ha).1).ne' (hsep a ha).2
  rcases hdir with ⟨hp,hq⟩ | ⟨hq,hp⟩
  · exact aux hp hq fun V hV => (h V hV).mono fun _ he => he.mp
  · exact aux hq hp fun V hV => (h V hV).mono fun _ he => he.mpr

variable {ι : Type*} [Fintype ι] (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ))

/-- The same nonnegative weights work for almost every seed. -/
def PlaneRepresented (p : Shape) : Prop :=
  ∃ w : ι → ℝ≥0∞, ∀ᵐ a ∂prior, planeMove p a = ∑ j, w j • K j a

private theorem plane_active (w : ι → ℝ≥0∞) (a : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    0 < (∑ j, w j • K j a) s ↔ ∃ j ∈ {i | w i ≠ 0}, 0 < K j a s := by
  rw [Measure.finsetSum_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.mem_univ,true_and,mem_ofPred_eq,
    pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or]

private theorem plane_injection :
    ∃ A : {p | PlaneRepresented K p} → Set ι, Function.Injective A := by
  classical
  choose w hw using (fun p : {p | PlaneRepresented K p} => p.property)
  let A := fun p : {p | PlaneRepresented K p} => {j | w p j ≠ 0}
  refine ⟨A,?_⟩
  intro p q hpq
  apply Subtype.ext
  apply plane_support_identifies
  intro V _
  filter_upwards [hw p,hw q] with a ha hb
  rw [ha,hb,plane_active,plane_active]
  exact Iff.of_eq (congrArg (fun S : Set ι => ∃ j ∈ S, 0 < K j a V) hpq)

theorem plane_possible_finite : {p | PlaneRepresented K p}.Finite := by
  obtain ⟨A,hA⟩ := plane_injection K
  exact finite_coe_iff.mp (Finite.of_injective A hA)

theorem plane_possible_bound : {p | PlaneRepresented K p}.ncard ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨A,hA⟩ := plane_injection K
  rw [Set.ncard_def,← Fintype.card_set,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective A hA

end ParticleReview.CurvedRidge
