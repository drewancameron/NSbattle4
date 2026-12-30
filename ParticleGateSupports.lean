module

public import ParticleGateBall
public import ParticleGateBalance
public import ParticleMenuBridge

/-! # A moving support that no finite proposal menu can reproduce

An attempted half-step uses the nonlinear coordinate x(a) = 2a².
Its forward atom disappears at a threshold depending on the fitted
first diagonal entry. Two different thresholds disagree on an open
set of seeds of positive prior mass. A nonnegative combination of
fixed kernels can only take the union of the active supports. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Gate.Supports
open Menu

def x (a : ℝ) := 2 * a ^ 2

theorem measurable_x : Measurable x := by unfold x; fun_prop

def filterFamily := ball measurable_x (measurable_const (a := (0:ℝ)))

def move (p : Shape) : Kernel ℝ ℝ :=
  kernel (intervalWalk (1/2)) (filterFamily.prob p) (filterFamily.section_measurable p)

instance (p : Shape) : IsMarkovKernel (move p) := by unfold move; infer_instance

theorem move_reversible (p : Shape) : (move p).IsReversible unitDraw :=
  Gate.reversible _ _ _ (intervalWalk_reversible _) (filterFamily.symm p)

/-- On the lower half of the interval the only off-diagonal proposal
is the forward half-step. Equality on the ellipsoid is rejection. -/
theorem atom_pos (p : Shape) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    0 < move p a {a + 1/2} ↔ (1 + 2 * (p 0 : ℝ)) * (2*a + 1/2)^2 < 1 := by
  have hn : a ∉ ({a + 1/2} : Set ℝ) := by simp
  have h : intervalWalk (1/2) a {a + 1/2} = 2⁻¹ := by
    refine Bridge.walk_eq_half_plus (measurableSet_singleton _) ?_ ?_
    · rw [step_of_mem (show a + 1/2 ∈ Ioo (0:ℝ) 1 from
        ⟨by linarith [ha.1],by linarith [ha.2]⟩)]
      exact mem_singleton _
    · rw [step_of_notMem (show a + -(1/2) ∉ Ioo (0:ℝ) 1 from
        fun h => by linarith [ha.2,h.1])]
      exact hn
  rw [move,kernel_apply_set _ _ _ _ (measurableSet_singleton _),indicator_of_notMem hn,
    add_zero,lintegral_singleton,h]
  have h₂ : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  rw [show (0 < ENNReal.ofReal (filterFamily.prob p a (a+1/2) : ℝ) * 2⁻¹) ↔
      0 < ENNReal.ofReal (filterFamily.prob p a (a+1/2) : ℝ) from
    ⟨fun h => pos_of_ne_zero fun h₀ => h.ne' (by rw [h₀,zero_mul]),
      fun h => ENNReal.mul_pos h.ne' h₂.ne'⟩,
    ENNReal.ofReal_pos,filterFamily,ball_apply,sub_self,ball_axis]
  rw [show x a - x (a + 1/2) = -(2*a + 1/2) by unfold x; ring,neg_sq]

private theorem separate {p q : Shape} (hpq : (p 0 : ℝ) < (q 0 : ℝ)) :
    ¬ ∀ᵐ a ∂unitDraw, 0 < move p a {a + 1/2} ↔ 0 < move q a {a + 1/2} := by
  let f := fun c a : ℝ => (1 + 2 * c) * (2*a + 1/2)^2
  have hf (c) : Continuous (f c) := by unfold f; fun_prop
  obtain ⟨c,hpc,hcq⟩ := exists_between hpq
  have hz : 1 ∈ Ioo (f c 0) (f c (1/2)) := by
    unfold f
    constructor <;> linarith only [hpc,hcq,(p 0).2.1,(q 0).2.2]
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1/2)
    (hf c).continuousOn hz
  let U := (Ioo (0:ℝ) (1/2) ∩ {b | f (p 0) b < 1}) ∩ {b | 1 < f (q 0) b}
  have ho : IsOpen U := (isOpen_Ioo.inter (isOpen_lt (hf _) continuous_const)).inter
    (isOpen_lt continuous_const (hf _))
  have ha' : a ∈ U := by
    have hpos : 0 < (2*a + 1/2)^2 := by have := ha.1; positivity
    refine ⟨⟨ha,?_⟩,?_⟩
    · exact (mul_lt_mul_of_pos_right (show 1 + 2 * (p 0 : ℝ) < 1 + 2*c by linarith) hpos).trans_eq he
    · exact he.symm.trans_lt (mul_lt_mul_of_pos_right
        (show 1 + 2*c < 1 + 2 * (q 0 : ℝ) by linarith) hpos)
  intro h
  apply (ho.measure_pos volume ⟨a,ha'⟩).ne'
  rw [unitDraw,ae_restrict_iff' measurableSet_Ioo,ae_iff] at h
  refine measure_mono_null ?_ h
  intro b hb hh
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1.1.1,by linarith [hb.1.1.2]⟩
  exact (not_lt.mpr hb.2.le) ((atom_pos q hb.1.1).mp
    ((hh hb').mp ((atom_pos p hb.1.1).mpr hb.1.2)))

/-- Even agreement of the forward support for almost every prior seed
identifies the first diagonal entry. -/
theorem support_identifies {p q : Shape}
    (h : ∀ᵐ a ∂unitDraw, 0 < move p a {a + 1/2} ↔ 0 < move q a {a + 1/2}) :
    (p 0 : ℝ) = (q 0 : ℝ) := by
  rcases lt_trichotomy (p 0 : ℝ) (q 0 : ℝ) with hlt | he | hgt
  · exact (separate hlt h).elim
  · exact he
  · exact (separate hgt (h.mono fun _ ha => ha.symm)).elim

variable {ι : Type*} [Fintype ι] (K : ι → Kernel ℝ ℝ)

/-- Weights can depend on the cloud but must be fixed before the seed.
There is no normalization, measurability or reversibility requirement. -/
def Represented (p : Shape) : Prop :=
  ∃ w : ι → ℝ≥0∞, ∀ᵐ a ∂unitDraw, move p a = ∑ j, w j • K j a

def possible : Set ℝ := {c | ∃ p : Shape, (p 0 : ℝ) = c ∧ Represented K p}

private theorem active (w : ι → ℝ≥0∞) (a : ℝ) (s : Set ℝ) :
    0 < (∑ j, w j • K j a) s ↔ ∃ j ∈ {i | w i ≠ 0}, 0 < K j a s := by
  rw [Measure.finsetSum_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.mem_univ,true_and,mem_ofPred_eq,
    pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or]

/-- Any one finite family realizes only finitely many first diagonal
entries. Different choices of the nonzero coefficients cannot enlarge
this set for a fixed set of active indices. -/
theorem possible_finite : (possible K).Finite := by
  classical
  have h (c : possible K) : ∃ (p : Shape) (w : ι → ℝ≥0∞), (p 0 : ℝ) = c.val ∧
      ∀ᵐ a ∂unitDraw, move p a = ∑ j, w j • K j a := by
    obtain ⟨p,hp,w,hw⟩ := c.property
    exact ⟨p,w,hp,hw⟩
  choose p w hp hw using h
  let A := fun c : possible K => {j | w c j ≠ 0}
  apply finite_coe_iff.mp
  apply Finite.of_injective A
  intro c d hcd
  apply Subtype.ext
  rw [← hp c,← hp d]
  refine support_identifies ?_
  filter_upwards [hw c,hw d] with a hc hd
  rw [hc,hd,active,active]
  exact Iff.of_eq (congrArg (fun S : Set ι => ∃ j ∈ S, 0 < K j a {a + 1/2}) hcd)

theorem no_finite_family : ¬ ∀ p : Shape, Represented K p := by
  intro h
  apply Ioo_infinite (show (0:ℝ) < 1 from zero_lt_one)
  refine (possible_finite K).subset ?_
  intro c hc
  exact ⟨fun _ => ⟨c,hc.1.le,hc.2.le⟩,rfl,h _⟩

end ParticleReview.Gate.Supports
