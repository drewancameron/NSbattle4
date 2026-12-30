module

public import ParticleHardStep
public import ParticleHardRedraw

/-! # Uniform strict steps from averaged acceptance differences

The reference measure for the discrepancy is the unfiltered proposal
at the current seed. The certificate is uniform in every seed, including
the null fibers of the rank encoding. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
open Gate
variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] {π : Measure E}
    {z : E → ℝ} {K : Unit → Fin M.T → Kernel E E} {B : ℝ}

namespace Hard

/-- Integrated Lipschitz dependence, with a common constant across seeds. -/
def Averaged (G : Screen E r) (R : E → Measure E) (B : ℝ) : Prop :=
  ∀ p q x, (∫ y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ∂R x) ≤ B * dist p q

theorem Averaged.pull {F : Type*} [MeasurableSpace F] {G : Screen E r}
    {R : E → Measure E} (h : Averaged G R B) {f : F → E} (hf : Measurable f)
    {Q : F → Measure F} (hq : ∀ x, (Q x).map f = R (f x)) :
    Averaged (G.pull f hf) Q B := by
  intro p q x
  have hm (p : Fin r → Mix.Weight) : Measurable fun y => (G.prob p (f x) y : ℝ) :=
    measurable_subtype_coe.comp (G.section_measurable p).of_uncurry_left
  have hu : Measurable fun y => |(G.prob p (f x) y : ℝ) - (G.prob q (f x) y : ℝ)| :=
    continuous_abs.measurable.comp ((hm p).sub (hm q))
  have ha := h p q (f x)
  rw [← hq, integral_map hf.aemeasurable hu.aestronglyMeasurable] at ha
  exact ha

end Hard

namespace Menu.Lift
variable (D : Lift M π z K) (G : Screen E r)

/-- The lift sends every base proposal to its target law, pointwise in the seed. -/
def Projects : Prop :=
  ∀ j x, ((D.schedule ()).kernel j x).map D.encode = K () j (D.encode x)

variable (hd : D.Projects) (hg : ∀ j, Hard.Averaged G (K () j) B)

include hd hg in
theorem averaged_step (p q : Fin r → Mix.Weight) (j : Fin M.T) (a : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshStep M (((D.screened G).schedule p).kernel j) a f x -
     refreshStep M (((D.screened G).schedule q).kernel j) a f x| ≤
        2 * B * dist p q := by
  let := (D.schedule ()).markov j
  let H := G.pull D.encode D.measurable_encode
  have hp := (hg j).pull D.measurable_encode (Q := (D.schedule ()).kernel j) (hd j)
  refine (Hard.step_bound M ((D.schedule ()).kernel j) (H.prob p) (H.prob q)
    (H.section_measurable p) (H.section_measurable q) a hf hb x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp p q x) (by norm_num)

/-- The same polynomial net and ordered majorant apply to discontinuous gates. -/
@[instance_reducible] def averagedFamily (hd : D.Projects) (hB : 0 < B) (hg : ∀ j, Hard.Averaged G (K () j) B) :
    (D.screened G).LipschitzFamily where
  W := Gate.family (D.screened G).schedule (D.screened G).reversible (2 * B)
    (mul_pos two_pos hB) (D.averaged_step G hd hg)
  schedule := rfl
  bound := 2 * B * M.T
  pos := mul_pos (mul_pos two_pos hB) (Nat.cast_pos.mpr M.T_pos)
  close p q _ := Gate.family_close (D.screened G).schedule (D.screened G).reversible
    (2 * B) (mul_pos two_pos hB) (D.averaged_step G hd hg) p q
  envelope := D.screenEnvelope G
  measurable_draw := D.screen_measurable_draw G

end Menu.Lift
end ParticleReview
