module

public import ParticleGateCovariance

/-! # A covariance-dependent ellipsoid of allowed displacements

For a realized shape, the taper vanishes on and outside the ellipsoid
in feature displacement space. Inside, the probability
goes continuously to zero at the boundary. This gives a uniform Lipschitz
bound even for a base kernel with atoms exactly on that boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Gate

def ballChance (p : Shape) (u v : ℝ) : Mix.Weight :=
  ⟨max 0 (3/8 - (chance p u v : ℝ)),le_max_left _ _,
    max_le zero_le_one (by linarith only [(chance p u v).2.1])⟩

theorem ball_pos (p : Shape) (u v : ℝ) :
    0 < (ballChance p u v : ℝ) ↔ 2 * form p u v - (u ^ 2 + v ^ 2) < 1 := by
  simp only [ballChance,chance,lt_max_iff,lt_self_iff_false,false_or,sub_pos]
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem ball_axis (p : Shape) (u : ℝ) :
    0 < (ballChance p u 0 : ℝ) ↔ (1 + 2 * (p 0 : ℝ)) * u^2 < 1 := by
  rw [ball_pos,form]
  constructor <;> intro h <;> linarith only [h]

theorem Valid.ball_iff {m : Fin 5 → ℝ} (hm : Valid m) {τ : ℝ} (hτ : 0 < τ) (u v : ℝ) :
    0 < (ballChance (shape hτ m) u v : ℝ) ↔
      u^2 + v^2 + 2 * covForm m u v / (τ + Mix.Covariance.trace m) < 1 := by
  rw [ball_pos,hm.form_eq hτ, mul_div_assoc]
  constructor <;> intro h <;> linarith only [h]

theorem Valid.ball_bounds {m : Fin 5 → ℝ} (hm : Valid m) {τ : ℝ} (hτ : 0 < τ) (u v : ℝ) :
    (u^2 + v^2 < 1/3 → 0 < (ballChance (shape hτ m) u v : ℝ)) ∧
    (0 < (ballChance (shape hτ m) u v : ℝ) → u^2 + v^2 < 1) := by
  rw [ball_pos]
  obtain ⟨hl,hu⟩ := hm.spectral hτ u v
  constructor <;> intro h <;> linarith only [hl,hu,h]

theorem ball_lip (p q : Shape) (u v : ℝ) :
    |(ballChance p u v : ℝ) - (ballChance q u v : ℝ)| ≤ 1/2 * dist p q := by
  simp only [ballChance]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; positivity
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact chance_lip p q u v

variable {E : Type*} [MeasurableSpace E] {x y : E → ℝ}

def ball (hx : Measurable x) (hy : Measurable y) : FilterFamily E 3 where
  prob p a b := ballChance p (x a - x b) (y a - y b)
  measurable := by
    apply Measurable.subtype_mk
    exact measurable_const.max (measurable_const.sub
      (measurable_subtype_coe.comp (quadratic hx hy).measurable))
  symm p a b := by
    apply Subtype.ext
    change max 0 (3/8 - ((quadratic hx hy).prob p a b : ℝ)) =
      max 0 (3/8 - ((quadratic hx hy).prob p b a : ℝ))
    rw [(quadratic hx hy).symm]
  bound := 1/2
  pos := by norm_num
  lip p q a b := ball_lip p q _ _

theorem ball_apply (hx : Measurable x) (hy : Measurable y) (p : Shape) (a b : E) :
    (ball hx hy).prob p a b = ballChance p (x a - x b) (y a - y b) := rfl

end ParticleReview.Gate
