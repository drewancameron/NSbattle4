module

public import ParticleSectionBackward
import all ParticleSectionFluid

/-! # Edge response of the section primitive

On a strict rank strip between a cut `a` and a reference cut `r ≥ exp (-s)`,
a bounded test family that vanishes at ranks above the moving cut has a
primitive of size at most `K * exp H * |a-r|`. The strip has mass `|a-r|`,
so the two cut integrals differ by at most `K * exp H * |a-r|^2`. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing

variable {X : Type} [MeasurableSpace X] {π : Measure X} {z : X → ℝ}
    {H K s a r : ℝ} {B : ℝ → X → ℝ}

/-- The primitive is integrable under every finite measure. -/
theorem sectionPrimitive_integrable_mark (π : Measure X) [IsFiniteMeasure π]
    (hB : Measurable (Function.uncurry B)) (hb : ∀ u x, |B u x| ≤ K) (hs : s ≤ H) :
    Integrable (sectionPrimitive B H s) π := by
  have hi : Integrable (Function.uncurry B) ((volume.restrict (Ioc s H)).prod π) :=
    .of_bound hB.aestronglyMeasurable K (ae_of_all _ fun p => hb p.1 p.2)
  change Integrable (fun x => ∫ u in s..H, B u x) π
  simp only [intervalIntegral.integral_of_le hs]
  exact hi.integral_prod_right

omit [MeasurableSpace X] in
/-- Pointwise bound at ranks no smaller than the lower of the two cuts. The
test can be nonzero only for `u - s < exp H * |a-r|`. -/
theorem sectionPrimitive_edge (hb : ∀ u x, |B u x| ≤ K) (hk : 0 ≤ K)
    (hsupp : ∀ u ∈ Icc 0 H, ∀ x, Real.exp (-u) ≤ z x → B u x = 0)
    (hs : s ∈ Icc 0 H) (hle : Real.exp (-s) ≤ r) {x : X} (hx : min a r ≤ z x) :
    |sectionPrimitive B H s x| ≤ K * Real.exp H * |a-r| := by
  obtain ⟨δ,hδ⟩ : ∃ δ, δ = Real.exp H * |a-r| := ⟨_,rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  obtain ⟨m,hm⟩ : ∃ m, m = min H (s+δ) := ⟨_,rfl⟩
  have hsm : s ≤ m := by rw [hm]; exact le_min hs.2 (by linarith)
  have hmH : m ≤ H := by rw [hm]; exact min_le_left _ _
  have zero : ∀ u ∈ Ioc s H \ Ioc s m, B u x = 0 := by
    rintro u ⟨⟨hu1,hu2⟩,hu3⟩
    have hmu : m < u := by
      by_contra h
      exact hu3 ⟨hu1,not_lt.mp h⟩
    have hsu : s + δ < u := by
      rw [hm] at hmu
      rcases min_lt_iff.mp hmu with h|h
      · exact absurd hu2 (not_le.mpr h)
      · exact h
    refine hsupp u ⟨hs.1.trans hu1.le,hu2⟩ x ?_
    by_contra hc
    have h1 : min a r < Real.exp (-u) := hx.trans_lt (not_le.mp hc)
    have h2 : r - min a r ≤ |a - r| := by
      rcases le_total a r with h|h
      · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [min_eq_right h, sub_self]
        exact abs_nonneg _
    have h3 : Real.exp (-u) * (u - s) ≤ Real.exp (-s) - Real.exp (-u) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - s)) (Real.exp_pos (-u)).le
      have he : Real.exp (-s) = Real.exp (-u) * Real.exp (u - s) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      linarith
    have h4 := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hu2)) (sub_nonneg.mpr hu1.le)
    have h5 : Real.exp (-H) * (u - s) < |a - r| := by linarith
    have h6 := mul_lt_mul_of_pos_left h5 (Real.exp_pos H)
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← hδ] at h6
    linarith
  have he : sectionPrimitive B H s x = ∫ u in s..m, B u x := by
    rw [sectionPrimitive, intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_of_le hsm]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hmH) zero
  rw [he, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun u _ => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact hb u x
  rw [abs_of_nonneg (sub_nonneg.mpr hsm), mul_assoc, ← hδ]
  exact mul_le_mul_of_nonneg_left (by rw [hm]; linarith [min_le_right H (s+δ)]) hk

/-- A function bounded above the lower cut changes its cut integral by at
most the bound times the strip mass. -/
private theorem strip_bound [IsFiniteMeasure π] {f : X → ℝ} {C lo hi : ℝ}
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hlo : lo ∈ Icc (0:ℝ) 1) (hhi : hi ∈ Icc (0:ℝ) 1) (h : lo ≤ hi)
    (hf : Integrable f π) (hc : ∀ x, lo ≤ z x → |f x| ≤ C) :
    |(∫ x in {x | z x < hi}, f x ∂π) - ∫ x in {x | z x < lo}, f x ∂π| ≤ C * (hi - lo) := by
  have hs : MeasurableSet {x | z x < lo} := measurableSet_lt hz measurable_const
  have ht : {x | z x < lo} ⊆ {x | z x < hi} := fun _ h' => lt_of_lt_of_le h' h
  rw [← setIntegral_sdiff hs hf.integrableOn ht, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C) (measure_lt_top _ _)
    (fun x hx => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact hc x (not_lt.mp hx.2)
  rw [measureReal_sdiff ht hs, cut_mass hz hu hlo, cut_mass hz hu hhi]

/-- The primitive integrated below a cut `a` differs from the reference cut
`r ≥ exp (-s)` by a quadratic amount. -/
theorem response_edge {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z : X → ℝ} {H K s a r : ℝ} {B : ℝ → X → ℝ}
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hB : Measurable (Function.uncurry B)) (hb : ∀ u x, |B u x| ≤ K) (hk : 0 ≤ K)
    (hsupp : ∀ u ∈ Set.Icc 0 H, ∀ x, Real.exp (-u) ≤ z x → B u x = 0)
    (hs : s ∈ Set.Icc 0 H) (ha : a ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hle : Real.exp (-s) ≤ r) :
    |(∫ x in {x | z x < a}, sectionPrimitive B H s x ∂π) -
      ∫ x in {x | z x < r}, sectionPrimitive B H s x ∂π| ≤
      K * Real.exp H * |a-r|^2 := by
  have hi := sectionPrimitive_integrable_mark π hB hb hs.2
  have hp (x : X) (hx : min a r ≤ z x) :=
    sectionPrimitive_edge (a := a) hb hk hsupp hs hle hx
  rcases le_total a r with h|h
  · have hc := strip_bound hz hu ha hr h hi fun x hx => hp x ((min_le_left _ _).trans hx)
    rw [abs_sub_comm]
    refine hc.trans_eq ?_
    rw [abs_sub_comm a r, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · have hc := strip_bound hz hu hr ha h hi fun x hx => hp x ((min_le_right _ _).trans hx)
    refine hc.trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
