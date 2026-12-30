module

public import ParticleLocationStep
public import ParticleGateFamily
public import ParticleGateTracking
public import RefreshEnvelope

/-! # A linear positive bound for ordered location steps

Each step preserves an additive constant and is bounded on nonnegative
tests by the identity plus `F.bound` times the prior mean. Thus each
attempt adds at most one such mean, even if the shapes vary across
attempts. The resulting deterministic envelope has multiplier
`1 + T * F.bound` uniformly in the cutoff, history and seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Location
open Menu
variable {d : ℕ} {M : Model d}

namespace Family
variable (F : Family (Point d) M.prior) {f : Point d → ℝ} {B : ℝ}

theorem step_le (p : Gate.Shape) (a : ℝ) (hf : Measurable f) (hn : 0 ≤ f)
    (hb : ∀ y, |f y| ≤ B) (x : Point d) :
    refreshStep M (F.kernel p) a f x ≤ f x + F.bound * ∫ y, f y ∂M.prior := by
  let g := fun y => if M.mass y < a then f y else f x
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have bg (y) : |g y| ≤ B := by unfold g; split <;> exact hb _
  have gx : g x = f x := by simp [g]
  have h (y) : |g y - g x| ≤ B + B := (abs_sub _ _).trans (add_le_add (bg y) (bg x))
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  change (∫ y, g y ∂F.kernel p x) ≤ _
  rw [F.integral_centered p x hg h,← integral_const_mul,← gx]
  refine add_le_add le_rfl (integral_mono
    ((F.integrable p x).mul_bdd (hg.sub measurable_const).aestronglyMeasurable
      (ae_of_all _ h)) (hi.const_mul _) ?_)
  intro y
  have hl : g y - g x ≤ f y := by
    rw [gx]
    unfold g
    split
    · exact sub_le_self _ (hn x)
    · simpa using hn y
  exact (mul_le_mul_of_nonneg_left hl (F.nonneg p x y)).trans
    (mul_le_mul_of_nonneg_right (F.le p x y) (hn y))

private theorem step_add_le (p : Gate.Shape) (a : ℝ) (hf : Measurable f) (hn : 0 ≤ f)
    (hb : ∀ y, |f y| ≤ B) {g : Point d → ℝ} (hg : 0 ≤ g) {c : ℝ}
    (h : ∀ y, g y ≤ f y + c) (x : Point d) :
    refreshStep M (F.kernel p) a g x ≤ f x + F.bound * (∫ y, f y ∂M.prior) + c := by
  let u := fun y => if M.mass y < a then f y else f x
  have hu : Measurable u :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const
  have hi : Integrable u (F.kernel p x) :=
    .of_bound hu.aestronglyMeasurable B (ae_of_all _ fun y => by unfold u; split <;> exact hb _)
  calc
    _ ≤ ∫ y, u y + c ∂F.kernel p x := by
      unfold refreshStep
      refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (hi.add (integrable_const _))
        (ae_of_all _ fun y => ?_)
      · dsimp only [Pi.zero_apply]
        split <;> exact hg _
      · dsimp only [u]
        split <;> exact h _
    _ = refreshStep M (F.kernel p) a f x + c := by
      rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
      rfl
    _ ≤ _ := add_le_add (F.step_le p a hf hn hb x) le_rfl

/-- The linear estimate holds even for an ordered list of distinct
location kernels from this family. -/
theorem product_le {ι : Type*} (R : ι → Kernel (Point d) (Point d))
    (hr : ∀ j, ∃ p, R j = F.kernel p) (l : List ι) (a : ℝ)
    (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ y, |f y| ≤ B) :
    0 ≤ refreshProduct M (l.map R) a f ∧
    ∀ x, refreshProduct M (l.map R) a f x ≤
      f x + (l.length : ℝ) * F.bound * ∫ y, f y ∂M.prior := by
  induction l with
  | nil => simpa [refreshProduct] using And.intro hn (fun x => le_refl (f x))
  | cons j l ih =>
    obtain ⟨p,hp⟩ := hr j
    rw [List.map_cons,hp,List.length_cons,Nat.cast_succ]
    refine ⟨refreshStep_nonneg M (F.kernel p) a ih.1,fun x => ?_⟩
    exact (F.step_add_le p a hf hn hb ih.1 ih.2 x).trans_eq (by ring)

def majorant (k : ℕ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  f x + (k : ℝ) * F.bound * ∫ y, f y ∂M.prior

theorem majorant_properties (k : ℕ) (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ y, |f y| ≤ B) :
    Measurable (F.majorant k f) ∧ 0 ≤ F.majorant k f ∧
      (∀ x, |F.majorant k f x| ≤ (1 + k * F.bound) * B) ∧
      (∫ x, F.majorant k f x ∂M.prior) = (1 + k * F.bound) * ∫ x, f x ∂M.prior := by
  have hp : 0 ≤ (k : ℝ) * F.bound := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans F.one_le)
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hu : |∫ y, f y ∂M.prior| ≤ B := by
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := M.prior) (f := f) (ae_of_all _ hb)
  refine ⟨hf.add measurable_const,fun x => add_nonneg (hn x)
    (mul_nonneg hp (integral_nonneg hn)),?_,?_⟩
  · intro x
    rw [majorant,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add (hb x) ?_)
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hu hp
  · unfold majorant
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,add_mul,one_mul]

end Family

variable {E : Type*} [MeasurableSpace E] {π : Measure E} {z : E → ℝ}
    {K : Gate.Shape → Fin M.T → Kernel E E} (D : Lift M π z K) [D.Joint]
    (F : Family (Point d) M.prior)
    (hk : ∀ p j, (D.schedule p).kernel j = F.kernel p)

def envelope (C : Selector E Gate.Shape) (H : ℝ) : (D.rule C).Envelope H where
  L := 1 + (M.T : ℝ) * F.bound
  one_le := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans F.one_le))
  op := F.majorant M.T
  properties := by
    intro f B hf hn hb
    obtain ⟨hm,hp,hb',hi⟩ := F.majorant_properties M.T hf hn hb
    exact ⟨hm,hp,hb',hi.le⟩
  dominates := by
    intro n k _ X o a f B hf hn hb
    let p := C.c n k (D.encode ∘ X) o
    change refreshProduct M (D.schedule p).moves a f ≤ F.majorant M.T f
    rw [RefreshSchedule.moves,List.ofFn_eq_map]
    intro x
    simpa only [Family.majorant,List.length_finRange] using
      (F.product_le (D.schedule p).kernel (fun j => ⟨p,hk p j⟩) (List.finRange M.T) a hf hn hb).2 x

omit [D.Joint] in
include hk in
theorem schedule_step (p q : Gate.Shape) (j : Fin M.T) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) (x : Point d) :
    |refreshStep M ((D.schedule p).kernel j) a f x -
      refreshStep M ((D.schedule q).kernel j) a f x| ≤ 2 * F.lip * dist p q := by
  rw [hk p j,hk q j]
  exact F.step_lipschitz p q a hf hb x

/-- Use a single net and a single positive majorant for every selector. -/
@[instance_reducible] def family_control (hdraw : ∀ j,
    Measurable (fun q : Gate.Shape × Point d × Point d × ℝ =>
      (D.schedule q.1).draw j q.2.1 q.2.2)) : D.LipschitzFamily where
  W := Gate.family D.schedule D.reversible (2 * F.lip)
    (mul_pos two_pos F.pos) (schedule_step D F hk)
  schedule := rfl
  bound := 2 * F.lip * M.T
  pos := mul_pos (mul_pos two_pos F.pos) (Nat.cast_pos.mpr M.T_pos)
  close p q _ := Gate.family_close D.schedule D.reversible (2 * F.lip)
    (mul_pos two_pos F.pos) (schedule_step D F hk) p q
  envelope := envelope D F hk
  measurable_draw := hdraw

end ParticleReview.Location
