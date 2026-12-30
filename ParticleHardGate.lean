module

public import ParticleHardScreen
public import ParticleHardLevel
public import ParticleHardBox

/-! # A strict, untapered ellipsoidal proposal

On the whole cube, intersect the acceptance region with the displacement
box. This makes the boundary estimate uniform even outside the prior
support. For actual covariance shapes the box condition is redundant. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
open Gate
open scoped Classical

def pass (p : Shape) (x : ℝ × ℝ) : Prop := x ∈ box ∧ level p x < 1

theorem pass_neg (p : Shape) (x : ℝ × ℝ) : pass p (-x) ↔ pass p x := by
  have aux (x : ℝ × ℝ) (hx : x ∈ box) : -x ∈ box := by
    change (-1 ≤ -x.1 ∧ -1 ≤ -x.2) ∧ (-x.1 ≤ 1 ∧ -x.2 ≤ 1)
    exact ⟨⟨by linarith only [show x.1 ≤ 1 from hx.2.1],
      by linarith only [show x.2 ≤ 1 from hx.2.2]⟩,
      by linarith only [show -1 ≤ x.1 from hx.1.1],
      by linarith only [show -1 ≤ x.2 from hx.1.2]⟩
  unfold pass
  rw [level_neg]
  exact and_congr ⟨fun h => neg_neg x ▸ aux _ h,aux x⟩ Iff.rfl

theorem measurable_pass : MeasurableSet {z : Shape × ℝ × ℝ | pass z.1 z.2} :=
  (measurable_snd measurableSet_Icc).inter
    (measurableSet_lt continuous_joint_level.measurable measurable_const)

/-- At every attempt use the same shape. Boundary equality rejects. -/
def ellipsoid : Screen (ℝ × ℝ) 3 where
  prob p a b := if pass p (b - a) then ⟨1,zero_le_one,le_rfl⟩ else ⟨0,le_rfl,zero_le_one⟩
  measurable := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurable_fst.prodMk (measurable_snd.snd.sub measurable_snd.fst)) measurable_pass
  symm p a b := by rw [← neg_sub b a,pass_neg]

theorem prob_eq (p : Shape) (a b : ℝ × ℝ) :
    (ellipsoid.prob p a b : ℝ) = if pass p (b-a) then 1 else 0 := by
  unfold ellipsoid
  dsimp only
  split <;> rfl

theorem regular_prob {m : Fin 5 → ℝ} (hm : Gate.Valid m) {τ : ℝ} (hτ : 0 < τ)
    (a b : ℝ × ℝ) :
    (ellipsoid.prob (shape hτ m) a b : ℝ) =
      if level (shape hτ m) (b-a) < 1 then 1 else 0 := by
  rw [prob_eq,pass,and_iff_right_of_imp (level_box hm hτ)]

theorem raw_prob {m : Fin 5 → ℝ} (hm : Gate.Valid m) (a b : ℝ × ℝ) :
    (ellipsoid.prob (rawShape m) a b : ℝ) =
      if level (rawShape m) (b-a) < 1 then 1 else 0 := by
  rw [prob_eq,pass,and_iff_right_of_imp (raw_level_box hm)]

theorem mismatch (p q : Shape) (x : ℝ × ℝ) (hn : ¬ (pass p x ↔ pass q x)) :
    |level p x - 1| ≤ 8 * dist p q ∧ x ∈ box := by
  by_cases hx : x ∈ box
  · have h := abs_le.mp (level_lip p q hx)
    simp only [pass,hx,true_and] at hn
    refine ⟨abs_le.mpr ?_,hx⟩
    by_cases hp : level p x < 1
    · have hq := not_lt.mp (fun hq => hn (iff_of_true hp hq))
      constructor <;> linarith only [hp,hq,h.1,dist_nonneg (x := p) (y := q)]
    · have hq := of_not_not fun hq => hn (iff_of_false hp hq)
      constructor <;> linarith only [not_lt.mp hp,hq,h.2,dist_nonneg (x := p) (y := q)]
  · exact (hn (by simp [pass,hx])).elim

end ParticleReview.Hard
