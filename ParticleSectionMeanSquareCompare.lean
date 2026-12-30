module

public import ParticleSectionResponse
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Comparing expectations under the stopped pool laws

A shift by the bound of the statistic puts its range inside [0,2C].
The same event comparison then controls every level of its tail
integral, including when the two direct noise spaces differ.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

private theorem shifted_tail {U : Type} [MeasurableSpace U] (P : Measure U)
    [IsProbabilityMeasure P] {f : U → ℝ} {C : ℝ} (hf : Measurable f) (bf : ∀ u, |f u| ≤ C) :
    let T := fun t : ℝ => P.real {u | t < f u + C}
    IntegrableOn T (Ioc 0 (2*C)) ∧ (∫ u, f u ∂P) + C = ∫ t in Ioc 0 (2*C), T t := by
  intro T
  have hm : Measurable T := Antitone.measurable (fun _ _ h =>
    measureReal_mono (fun _ hu => lt_of_le_of_lt h hu))
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_),?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ T t from measureReal_nonneg)]
    exact measureReal_le_one
  have hi : Integrable f P := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf)
  have hg : Integrable (fun u => f u + C) P := hi.add (integrable_const _)
  have hn : ∀ u, 0 ≤ f u + C := fun u => neg_le_iff_add_nonneg.mp (abs_le.mp (bf u)).1
  have he := hg.integral_eq_integral_meas_lt (ae_of_all _ hn)
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  refine he.trans ?_
  have ht (t : ℝ) (h : t ∉ Iic (2*C)) : T t = 0 := by
    have hu : {u | t < f u + C} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact h (le_trans (le_of_lt hu) (by linarith only [(abs_le.mp (bf u)).2] : f u + C ≤ 2*C))
    unfold T
    rw [hu,measureReal_empty]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ht (μ := volume.restrict (Ioi 0)),
    Measure.restrict_restrict measurableSet_Iic,inter_comm]
  rfl

/-- A common event bound for two bounded real statistics gives a bound
for the difference of their expectations on their respective spaces. -/
theorem section_integral_gap {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} [IsProbabilityMeasure P] {Q : Measure V} [IsProbabilityMeasure Q]
    {f : U → ℝ} {g : V → ℝ} {C b : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hC : 0 ≤ C)
    (bf : ∀ u, |f u| ≤ C) (bg : ∀ v, |g v| ≤ C)
    (he : ∀ s : Set ℝ, MeasurableSet s → |P.real (f ⁻¹' s) - Q.real (g ⁻¹' s)| ≤ b) :
    |(∫ u, f u ∂P) - ∫ v, g v ∂Q| ≤ 2*C*b := by
  obtain ⟨h1,e1⟩ := shifted_tail P hf bf
  obtain ⟨h2,e2⟩ := shifted_tail Q hg bg
  rw [← add_sub_add_right_eq_sub (∫ u, f u ∂P) (∫ v, g v ∂Q) C,e1,e2,
    ← integral_sub h1 h2,← Real.norm_eq_abs]
  have ht (t : ℝ) : |P.real {u | t < f u + C} - Q.real {v | t < g v + C}| ≤ b :=
    he {r : ℝ | t < r + C} (measurableSet_lt measurable_const (measurable_id.add_const _))
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := b)
    (fun t _ => ht t)).trans_eq ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity),mul_comm]

end ParticleReview.Growing

namespace ParticleReview.Shared.Draws
open Pool Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {z L : X → ℝ}
    {δ : ℝ} {m : ℕ → ℕ} {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- Agreement to order o(1/N) through the hit transfers expectations
of uniformly bounded history statistics to the same order. -/
theorem Tracks.expectation (ht : S.Tracks true π m L δ)
    (T : ∀ n, History X n → ℝ) (hm : ∀ n, Measurable (T n))
    (hb : ∃ C : ℝ, ∀ n P, |T n P| ≤ C)
    (hp : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
      Slice.Through P Q i → T n P = T n Q) :
    Tendsto (fun n => population n *
      ((∫ ζ, T n (directHistory z (exactDraw S.d S.G) n ζ) ∂directLaw π (ρ.prod unitDraw) n) -
        ∫ ζ, T n (directHistory z (auxiliary (m n) z S.d S.g) n ζ)
          ∂directLaw π (ρ.prod (blockLaw ν (m n))) n)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨b,hb,h⟩ := ht
  have hlim : Tendsto (fun n => 2 * max C 0 * (population n * b n)) atTop (𝓝 0) := by
    simpa only [ite_true,mul_zero] using hb.const_mul (2 * max C 0)
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hn : 0 < population n := by unfold population; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn,mul_left_comm (2 * max C 0)]
  refine mul_le_mul_of_nonneg_left (Growing.section_integral_gap
    ((hm n).comp (Pool.measurable_directHistory S.rank (measurable_exactDraw S.md S.mG) n))
    ((hm n).comp (Pool.measurable_directHistory S.rank
      (measurable_auxiliary (m n) S.rank S.md S.mg) n))
    (le_max_right C 0) (fun _ => (hC n _).trans (le_max_left _ _))
    (fun _ => (hC n _).trans (le_max_left _ _)) ?_) hn.le
  exact fun A hA => h n (T n ⁻¹' A) (hm n hA) (fun P Q i hi hg hPQ =>
    iff_of_eq (congrArg (· ∈ A) (hp n P Q i hi hg hPQ)))

end ParticleReview.Shared.Draws
