module

public import ParticleSectionSurvivors
public import ParticleSectionNoise
import all ConditionalBirth

/-! # Conditional prediction from a strict historical mask

Average over fresh orders and all surviving slots before event k+1.
The strict mask omits surviving ties. Replacing the slot count N−1 by
the population N costs at most one additional unit for bounded tests.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n k : ℕ}

theorem PastOrdered.prediction_error {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : Slice.Past X n k} (ho : PastOrdered z t) (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : ∀ a x, z x ≤ a → ∀ (g : X → ℝ) (B : ℝ), Measurable g → (∀ y, |g y| ≤ B) →
      (∫ e, g (F a x e) ∂μ) = sectionStep D Q z a g x)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (o : OrderCode n) :
    |population n * directPrediction μ z F f t.2 -
      recordSum z (fun x => if z x < cut z t.2 o then sectionStep D Q z (cut z t.2 o) f x else 0) t| ≤
      1 + recordSum z ({x | z x = cut z t.2 o}.indicator 1) t := by
  let a := cut z t.2 o
  let R := recordSum z (fun x => if z x < a then sectionStep D Q z a f x else 0) t
  let S := recordSum z ({x | z x = a}.indicator 1) t
  let p := directPrediction μ z F f t.2
  change |population n * p - R| ≤ 1 + S
  rw [show population n * p - R = p + (((n:ℝ)+1) * p - R) by unfold population; ring]
  refine (abs_add_le _ _).trans (add_le_add (abs_directPrediction_le μ z F hb t.2) ?_)
  let g := fun e => f (freshBirth z F t.2 e)
  have hm : Measurable g := hf.comp (measurable_freshBirth hz hF n).of_uncurry_left
  have hi : Integrable g (directEventLaw μ n) :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
  change |((n:ℝ)+1) * (∫ e, g e ∂directEventLaw μ n) - R| ≤ S
  unfold directEventLaw at hi ⊢
  rw [integral_prod _ hi, ← integral_const_mul,
    show R = (∫ _ : OrderCode n, R ∂uniformFinite (OrderCode n)) by simp,
    ← integral_sub ((hi.integral_prod_left).const_mul _) (integrable_const R)]
  refine abs_expect_le _ fun u => ?_
  have hu : Integrable (fun e => g (u,e)) ((uniformFinite (Fin (n+1))).prod μ) :=
    .of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun _ => hb _)
  rw [integral_prod _ hu, integral_uniform_seed, mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  have he : cut z t.2 u = a := le_antisymm (Slice.le_cut z t.2 o _) (Slice.le_cut z t.2 u _)
  have hs := ho.survivor_error u (f := sectionStep D Q z a f) (B := 1)
    (fun x => abs_expect_le (D x) fun w => abs_sectionMean_le (Q w) hz hb a x)
  rw [he, one_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he]
  exact hl _ _ (Slice.le_cut z t.2 u ((victimRank z t.2 u).succAbove i)) f 1 hf hb

/-- Every pre-death maximum stays in the unit interval on one event.
Only the maximal domination hypothesis is needed for the birth rule. -/
theorem cuts_mem_unit (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n : ℕ) :
    ∀ᵐ ζ ∂directLaw π μ n, ∀ k o, cut z (Slice.past z F k ζ).2 o ∈ Icc (0:ℝ) 1 := by
  let A := z ⁻¹' Icc (0:ℝ) 1
  let g := Aᶜ.indicator (1 : X → ℝ)
  have hg : Measurable g := measurable_one.indicator (hz measurableSet_Icc).compl
  have hn : 0 ≤ g := indicator_nonneg fun _ _ => zero_le_one
  have hb (x) : |g x| ≤ 1 := by by_cases hx : x ∈ Aᶜ <;> simp [g,hx]
  have ha : ∀ᵐ x ∂π, z x ∈ Icc (0:ℝ) 1 := by
    refine ae_of_ae_map hz.aemeasurable ?_
    rw [hu, unitDraw, restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Icc
  have hi : (∫ x, g x ^ (2:ℝ) ∂π) ≤ (0:ℝ) ^ (2:ℝ) := by
    rw [Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0)]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [ha] with x hx
    simp [g, show x ∈ A from hx]
  refine ae_all_iff.mpr fun j => ?_
  have hu' := liveSum_maxStep π μ h Real.HolderConjugate.two_two hz hF hl n j hg hn hb
    le_rfl hi
  rw [mul_zero] at hu'
  have h0 (ζ) : 0 ≤ liveSum z F n j g ζ := Finset.sum_nonneg fun _ _ => hn _
  have he := (integral_eq_zero_iff_of_nonneg h0 (liveSum_integrable π μ hz hF n j hg hb)).mp
    (le_antisymm hu' (integral_nonneg h0))
  filter_upwards [he] with ζ hζ o
  by_contra hx
  have hp : 0 < liveSum z F n j g ζ := by
    refine Finset.sum_pos' (fun _ _ => hn _) ⟨victimRank z (Slice.past z F j ζ).2 o,
      Finset.mem_univ _, ?_⟩
    exact lt_of_lt_of_eq one_pos (indicator_of_mem (show _ ∈ Aᶜ from hx) (1 : X → ℝ)).symm
  exact hp.ne hζ.symm

end ParticleReview.Growing
