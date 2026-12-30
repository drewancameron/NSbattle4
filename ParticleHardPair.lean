module

public import ParticleHardGate

/-! # A directional level with a prescribed surviving seed

For two surviving labels the covariance has rank at most one. Conditional
on the first label, each diagonal-direction level has finite vertical
sections in the second label. Thus fixing a seed in the comparison does
not collapse the distribution of this level to countably many values. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Hard
open Gate Mix.Covariance

def pair (a b : ℝ × ℝ) (i : Fin 5) : ℝ :=
  (features Prod.fst Prod.snd i a + features Prod.fst Prod.snd i b) / 2

theorem pair_form (a b : ℝ × ℝ) (u v : ℝ) :
    covForm (pair a b) u v = ((a.1-b.1)*u + (a.2-b.2)*v)^2 / 4 := by
  norm_num [covForm,diagX,diagY,cross,pair,features]
  ring

theorem pair_valid (a b : ℝ × ℝ) : Valid (pair a b) := by
  intro u v
  rw [pair_form]
  positivity

theorem pair_trace (a b : ℝ × ℝ) :
    trace (pair a b) = ((a.1 - b.1)^2 + (a.2 - b.2)^2) / 4 := by
  norm_num [trace,pair,features]
  ring

variable {τ : ℝ}

theorem pair_level (a b : ℝ × ℝ) (hτ : 0 < τ) :
    level (shape hτ (pair a b)) (1,1) =
      2 + 2 * (a.1 - b.1 + (a.2 - b.2))^2 / (4*τ + (a.1 - b.1)^2 + (a.2 - b.2)^2) := by
  rw [level,(pair_valid a b).form_eq hτ,pair_form,pair_trace]
  simp only [mul_one,one_pow]
  rw [show τ + ((a.1 - b.1)^2 + (a.2 - b.2)^2) / 4 =
      (4*τ + (a.1 - b.1)^2 + (a.2 - b.2)^2) / 4 by ring,
    div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
  ring

theorem pair_lower (a b : ℝ × ℝ) (hτ : 0 < τ) :
    2 ≤ level (shape hτ (pair a b)) (1,1) := by
  rw [pair_level a b hτ]
  exact le_add_of_nonneg_right (by positivity)

theorem continuous_pair_level (a : ℝ × ℝ) (hτ : 0 < τ) :
    Continuous (fun b => level (shape hτ (pair a b)) (1,1)) := by
  simp_rw [pair_level _ _ hτ]
  refine continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro b
  positivity

private theorem finite_pair_section (a : ℝ × ℝ) (hτ : 0 < τ) (x c : ℝ) :
    {y : ℝ | level (shape hτ (pair a (x,y))) (1,1) = c}.Finite := by
  let d := a.1 - x
  let e (y : ℝ) := a.2 - y
  let S := {y : ℝ | level (shape hτ (pair a (x,y))) (1,1) = c}
  have eqn (y : ℝ) (hy : y ∈ S) :
      2 * (d + e y)^2 = (c-2) * (4*τ + d^2 + (e y)^2) := by
    change level (shape hτ (pair a (x,y))) (1,1) = c at hy
    rw [pair_level a _ hτ] at hy
    exact (div_eq_iff (by dsimp [d,e]; positivity : 4*τ + d^2 + (e y)^2 ≠ 0)).mp
      (eq_sub_of_add_eq' hy)
  change S.Finite
  rcases S.eq_empty_or_nonempty with h | ⟨u,hu⟩
  · rw [h]
    exact finite_empty
  have hu' := eqn u hu
  refine (show ({u, 2*a.2 - u + 4*d/(4-c)} : Set ℝ).Finite by simp).subset ?_
  intro y hy
  have he : (e y - e u) * ((4 - c) * (e y + e u) + 4*d) = 0 := by
    linarith only [eqn y hy,hu']
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl (by unfold e at h; linarith only [h])
  · right
    have hc : 4 - c ≠ 0 := by
      intro hz
      have hd : d = 0 := by rw [hz] at h; linarith only [h]
      rw [hd,show c = 4 by linarith only [hz]] at hu'
      linarith only [hu',hτ]
    change y = 2*a.2 - u + 4*d/(4-c)
    rw [← sub_eq_iff_eq_add',eq_div_iff hc]
    unfold e at h
    linarith only [h]

/-- For each fixed surviving point, a fresh second point from the unit
square avoids every prescribed countable set of diagonal levels. -/
theorem pair_avoids (a : ℝ × ℝ) (hτ : 0 < τ) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ b ∂CurvedRidge.prior, level (shape hτ (pair a b)) (1,1) ∉ S := by
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  let F := fun b => level (shape hτ (pair a b)) (1,1)
  have hm : Measurable F := (continuous_pair_level a hτ).measurable
  refine (Measure.ae_prod_iff_ae_ae (hm hS.measurableSet).compl).mpr (ae_of_all _ fun x => ?_)
  have h : {y : ℝ | F (x,y) ∈ S}.Countable :=
    (hS.biUnion (t := fun c _ => {y | F (x,y) = c})
      (fun c _ => (finite_pair_section a hτ x c).countable)).mono fun y hy =>
        mem_iUnion.mpr ⟨F (x,y),mem_iUnion.mpr ⟨hy,rfl⟩⟩
  exact measure_eq_zero_iff_ae_notMem.mp (h.measure_zero unitDraw)

end ParticleReview.Hard
