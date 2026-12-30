module

public import ParticleGateDefs

/-! # A symmetric proposal filter controlled by a two-dimensional matrix

The three coordinates in the cube specify the two diagonal increments
and the off-diagonal entry shifted by one half. Dividing the quadratic
form by one plus the squared length permits unbounded physical coordinates
while retaining a uniform Lipschitz constant. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Gate

abbrev Shape := Fin 3 → Mix.Weight

def form (p : Shape) (u v : ℝ) : ℝ :=
  (1 + (p 0 : ℝ)) * u ^ 2 + (1 + (p 1 : ℝ)) * v ^ 2 +
    2 * ((p 2 : ℝ) - 1/2) * u * v

private theorem cross_le (u v : ℝ) : |2 * u * v| ≤ u ^ 2 + v ^ 2 := by
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (u + v), sq_nonneg (u - v)]

/-- The whole parameter cube is uniformly positive definite. -/
theorem form_bounds (p : Shape) (u v : ℝ) :
    (u ^ 2 + v ^ 2) / 2 ≤ form p u v ∧ form p u v ≤ 5/2 * (u ^ 2 + v ^ 2) := by
  have h : |((p 2 : ℝ) - 1/2) * (2 * u * v)| ≤ 1/2 * (u ^ 2 + v ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul ?_ (cross_le u v) (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith only [(p 2).2.1,(p 2).2.2]
  unfold form
  constructor
  · linarith only [(abs_le.mp h).1,mul_nonneg (p 0).2.1 (sq_nonneg u),
      mul_nonneg (p 1).2.1 (sq_nonneg v)]
  · linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right (p 0).2.2 (sq_nonneg u),
      mul_le_mul_of_nonneg_right (p 1).2.2 (sq_nonneg v)]

theorem form_lip (p q : Shape) (u v : ℝ) :
    |form p u v - form q u v| ≤ 2 * dist p q * (u ^ 2 + v ^ 2) := by
  have hc (i : Fin 3) : |(p i : ℝ) - (q i : ℝ)| ≤ dist p q := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist p q i
  rw [show form p u v - form q u v =
    ((p 0 : ℝ) - (q 0 : ℝ)) * u ^ 2 + ((p 1 : ℝ) - (q 1 : ℝ)) * v ^ 2 +
    ((p 2 : ℝ) - (q 2 : ℝ)) * (2 * u * v) by unfold form; ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg v)]
  linarith only [mul_le_mul_of_nonneg_right (hc 0) (sq_nonneg u),
    mul_le_mul_of_nonneg_right (hc 1) (sq_nonneg v),
    mul_le_mul (hc 2) (cross_le u v) (abs_nonneg _) dist_nonneg]

theorem chance_bounds (p : Shape) (u v : ℝ) :
    1/4 ≤ 1/4 + form p u v / (4 * (1 + u ^ 2 + v ^ 2)) ∧
    1/4 + form p u v / (4 * (1 + u ^ 2 + v ^ 2)) < 7/8 := by
  obtain ⟨hl,hu⟩ := form_bounds p u v
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (le_trans (by positivity) hl) (by positivity))
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    linarith only [hu]

def chance (p : Shape) (u v : ℝ) : Mix.Weight :=
  ⟨1/4 + form p u v / (4 * (1 + u ^ 2 + v ^ 2)),
    le_trans (by norm_num) (chance_bounds p u v).1,
    (chance_bounds p u v).2.le.trans (by norm_num)⟩

theorem chance_lip (p q : Shape) (u v : ℝ) :
    |(chance p u v : ℝ) - (chance q u v : ℝ)| ≤ 1/2 * dist p q := by
  simp only [chance,add_sub_add_left_eq_sub,← sub_div,abs_div]
  rw [abs_of_pos (show 0 < 4 * (1 + u ^ 2 + v ^ 2) by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [form_lip p q u v,dist_nonneg (x := p) (y := q)]

/-- Three displacements suffice to distinguish all three parameters. -/
theorem chance_injective {p q : Shape} (hu : chance p 1 0 = chance q 1 0)
    (hv : chance p 0 1 = chance q 0 1) (hd : chance p 1 1 = chance q 1 1) : p = q := by
  have h₁ := congrArg Subtype.val hu
  have h₂ := congrArg Subtype.val hv
  have h₃ := congrArg Subtype.val hd
  simp only [chance,form] at h₁ h₂ h₃
  funext i
  apply Subtype.ext
  fin_cases i <;> norm_num at * <;> linarith only [h₁,h₂,h₃]

variable {E : Type*} [MeasurableSpace E] {x y : E → ℝ}

/-- Subtract the proposed features from the current ones. Simultaneous
sign reversal leaves the acceptance probability unchanged. -/
def quadratic (hx : Measurable x) (hy : Measurable y) : FilterFamily E 3 where
  prob p a b := chance p (x a - x b) (y a - y b)
  measurable := by
    apply Measurable.subtype_mk
    unfold form
    fun_prop
  symm p a b := by
    apply Subtype.ext
    simp only [chance,form]
    ring
  bound := 1/2
  pos := by norm_num
  lip p q a b := chance_lip p q _ _

theorem quadratic_apply (hx : Measurable x) (hy : Measurable y) (p : Shape) (a b : E) :
    (quadratic hx hy).prob p a b = chance p (x a - x b) (y a - y b) := rfl

end ParticleReview.Gate
