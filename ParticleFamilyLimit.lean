module

public import ParticleFamilyRecursion
public import ParticleFamilyEndpoint
public import ParticleFamilyTerminal
public import ParticleFamilyProduct
public import ParticleClockUniform
import FluidTrim

/-! # The fixed-pair genealogical law and the uniform clock variance fit

The same two-time argument covers the diagonal at time zero, either order of
the observations and arbitrary signed bounded Borel marks.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem familyPair_small (hrev : S.Reversible) {t u B : ℝ} {U V : ℝ → Point d → ℝ}
    (h : FamilyCurve S t U B) (g : FamilyCurve S u V B) :
    FamilySmall M (fun n ω =>
      (∑ a, familyRecord S n (completed n t) a ω (U t) *
        familyRecord S n (completed n u) a ω (V u)) / population n -
      ((∑ a : Label n, U 0 (ω.1 a) * V 0 (ω.1 a)) +
        ∑ j ∈ Finset.range (completed n (min t u)),
          U (familyGrid n (j+1)) (S.birth n ω (j+1)) *
          V (familyGrid n (j+1)) (S.birth n ω (j+1))) / population n) := by
  have ha := (familyScore_small S hrev h g).add (familyScore_small S hrev g h)
  apply ((familyEndpoint_small S h g).add (ha.sub (familyQuadratic_small S h g))).congr
  intro n ω
  rw [← add_div,← sub_div,← familyPair_recursion S n ω t U u V]
  ring

/-- The initial products and the products from common births are the entire
leading term. Both seed cross terms disappear against the time decrements. -/
theorem markedGram_product (hrev : S.Reversible) {t u C D : ℝ} {f g : Point d → ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    FamilySmall M (fun n ω => markedGram S n ω t f u g - familyProduct S n ω t f u g) := by
  obtain ⟨h,he⟩ := familyCurve_cut S ht hf bf (le_max_left _ (2*D*Real.exp (2*u)))
  obtain ⟨k,ke⟩ := familyCurve_cut S hu hg bg (le_max_right (2*C*Real.exp (2*t)) _)
  have ha := FamilySmall.of_limit (M := M)
    (familyTerminal_integrable S hrev ht hu hf hg bf bg)
    (familyTerminal_limit S hrev ht hu hf hg bf bg)
  apply (ha.add (familyPair_small S hrev h k)).congr
  intro n ω
  rw [he,ke,sub_add_sub_cancel]
  rfl

/-- G1 at every fixed pair of nonnegative times, in row L¹. -/
theorem markedGramLLN (hrev : S.Reversible) : MarkedGramLLN S := by
  intro t u f g C D ht hu hf hg bf bg
  have hp : FamilySmall M (fun n ω => familyProduct S n ω t f u g - markedGramTarget S t f u g) :=
    FamilySmall.of_limit (fun n => (integrable_familyProduct S ht hu hf hg bf bg n).sub
      (integrable_const _)) (familyProduct_limit S hrev ht hu hf hg bf bg)
  have hl : FamilySmall M (fun n ω => markedGram S n ω t f u g - markedGramTarget S t f u g) :=
    ((markedGram_product S hrev ht hu hf hg bf bg).add hp).congr fun _ _ => sub_add_sub_cancel ..
  exact hl.tendsto fun n => (integrable_markedGram S n t u hf hg bf bg).sub (integrable_const _)

/-- For the unit mark the common mean term is 1 + t. -/
theorem familyGramLLN (hrev : S.Reversible) : FamilyGramLLN S := by
  intro t ht ε hε
  let f : Point d → ℝ := fun _ => 1
  have hf : Measurable f := measurable_const
  have bf (x) : |f x| ≤ 1 := abs_one.le
  have he (n) (ω : Noise M.toSamplerData n) :
      markedGram S n ω t f t f = familyGram S n ω t := by
    simp only [markedGram,familyGram,f,familyLive_one,sq]
  have hg : markedGramTarget S t f t f = gramTarget S t := by
    simp only [markedGramTarget,gramTarget,cutVariance,f,min_self,fluidLiveMean_one M ht,mul_one]
    exact add_comm ..
  have hi (n) : Integrable (fun ω => |familyGram S n ω t - gramTarget S t|) (runLaw M.toSamplerData n) := by
    simp_rw [← he,← hg]
    exact ((integrable_markedGram S n t t hf hf bf bf).sub (integrable_const _)).abs
  have hl := markedGramLLN S hrev ht ht hf hf bf bf
  simp_rw [he,hg] at hl
  have hp := ENNReal.tendsto_ofReal (hl.div_const ε)
  rw [zero_div,ENNReal.ofReal_zero] at hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => zero_le) (fun n => ?_)
  rw [← ofReal_measureReal (μ := runLaw M.toSamplerData n)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hε).mpr
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi n) ε))

/-- Uniform row L² consistency of the logged-parent clock estimator,
with the elapsed-time correction evaluated at the completed event count. -/
theorem clockFitConsistency : ClockFitConsistency S :=
  clockFitConsistency_of_familyGramLLN S (familyGramLLN S)

end ParticleReview
