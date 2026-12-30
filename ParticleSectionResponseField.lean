module

public import ParticleSectionLimit
import all ParticleSectionFluid

/-! # The response field of a jointly measurable curve of tests

For a jointly measurable curve `B s x`, the centred record at the completed
index of `s` is jointly measurable in the time and the driving noise. For a
bounded curve it is bounded on every stream by twice the number of recorded
labels times the bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω} {ν : Measure W}
    {D : Kernel X W} {Q : Kernel W X}
    {z : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {K : ℝ}

/-- The historical sum is jointly measurable in the time of the test and the past. -/
theorem recordSum_field (hz : Measurable z) (hB : Measurable (Function.uncurry B)) (n k : ℕ) :
    Measurable (fun q : ℝ × Slice.Past X n k => recordSum z (B q.1) q.2) := by
  have hB' : Measurable (fun p : ℝ × X => B p.1 p.2) := hB
  unfold recordSum
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).add
    (Finset.measurable_fun_sum _ fun j _ => ?_)
  · have hi : Measurable (fun q : ℝ × Slice.Past X n k => q.2.2 i) := measurable_snd.snd.eval
    exact hB'.comp (measurable_fst.prodMk hi)
  · have hj : Measurable (fun q : ℝ × Slice.Past X n k => q.2.1 j) := measurable_snd.fst.eval
    exact hB'.comp (measurable_fst.prodMk (Mix.measurable_select hj.fst
      ((measurable_victimRank hz n).comp (hj.fst.prodMk hj.snd.fst))))

/-- The fluid centre is measurable in the time of the test. -/
theorem fluid_field [SFinite π] (hB : Measurable (Function.uncurry B)) (n j : ℕ) :
    Measurable (fun s : ℝ => fluid π z n j (B s)) := by
  have hs : StronglyMeasurable (fun p : ℝ × X => B p.1 p.2) := hB.stronglyMeasurable
  have h0 : Measurable (fun s : ℝ => ∫ x, B s x ∂π) :=
    (hs.integral_prod_right' (ν := π)).measurable
  have hi (i : ℕ) : Measurable (fun s : ℝ => ∫ x in {x | z x < radius n i}, B s x ∂π) :=
    (hs.integral_prod_right' (ν := π.restrict {x | z x < radius n i})).measurable
  unfold fluid inflow
  exact (h0.const_mul _).add (Finset.measurable_fun_sum _ fun i _ => (hi i).div_const _)

omit [MeasurableSpace X] in
theorem abs_recordSum_le (z : X → ℝ) {f : X → ℝ} (hb : ∀ x, |f x| ≤ K) {n k : ℕ}
    (t : Slice.Past X n k) : |recordSum z f t| ≤ (population n + k) * K := by
  unfold recordSum
  refine (abs_add_le _ _).trans ((add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hb _))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hb _))).trans_eq ?_)
  simp [Label, population, nsmul_eq_mul, add_mul]

theorem abs_fluid_le [IsProbabilityMeasure π] (hz : Measurable z) (hu : π.map z = unitDraw)
    {f : X → ℝ} (hb : ∀ x, |f x| ≤ K) (n j : ℕ) :
    |fluid π z n j f| ≤ (population n + j) * K := by
  have hn : 0 < population n := by unfold population; positivity
  have h0 : |∫ x, f x ∂π| ≤ K := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hb x)).trans_eq ?_
    simp
  have hi (i : ℕ) : |inflow π z n i f| ≤ K := by
    have hp := radius_pos n i
    rw [inflow, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x)).trans_eq ?_
    rw [cut_mass hz hu ⟨hp.le, radius_le_one n i⟩]
  unfold fluid
  calc |population n * (∫ x, f x ∂π) + ∑ i ∈ Finset.range j, inflow π z n i f|
      ≤ |population n * ∫ x, f x ∂π| + |∑ i ∈ Finset.range j, inflow π z n i f| :=
        abs_add_le _ _
    _ ≤ population n * K + ∑ _i ∈ Finset.range j, K := by
        refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i))
        rw [abs_mul, abs_of_pos hn]
        exact mul_le_mul_of_nonneg_left h0 hn.le
    _ = (population n + j) * K := by simp [add_mul]

variable [IsProbabilityMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsMarkovKernel D] [IsMarkovKernel Q]

/-- Joint measurability of the centred record at the completed index of the time. -/
theorem SectionRun.response_field (S : SectionRun π μ ν D Q z F)
    (hB : Measurable (Function.uncurry B)) (n : ℕ) :
    Measurable (fun p : ℝ × DirectNoise X Ω n =>
      let j := NestedSampling.completed n p.1
      recordSum z (B p.1) (Slice.past z F j p.2) - fluid π z n j (B p.1)) := by
  let g (j : ℕ) (p : ℝ × DirectNoise X Ω n) : ℝ :=
    recordSum z (B p.1) (Slice.past z F j p.2) - fluid π z n j (B p.1)
  have hg (j : ℕ) : Measurable (g j) :=
    ((recordSum_field S.rank hB n j).comp (measurable_fst.prodMk
      ((Slice.measurable_past S.rank S.draw n j).comp measurable_snd))).sub
      ((fluid_field hB n j).comp measurable_fst)
  have hc : Measurable (fun p : ℝ × DirectNoise X Ω n => NestedSampling.completed n p.1) :=
    (Nat.measurable_floor.comp (measurable_id.const_mul (population n))).comp measurable_fst
  change Measurable (fun p : ℝ × DirectNoise X Ω n => g (NestedSampling.completed n p.1) p)
  intro s hs
  have he : (fun p : ℝ × DirectNoise X Ω n => g (NestedSampling.completed n p.1) p) ⁻¹' s =
      ⋃ j, ({p | NestedSampling.completed n p.1 = j} ∩ g j ⁻¹' s) := by
    ext p
    simp
  rw [he]
  exact .iUnion fun j => (hc (measurableSet_singleton j)).inter (hg j hs)

/-- A bounded curve gives a bounded centred record on every stream. -/
theorem SectionRun.response_field_bound (S : SectionRun π μ ν D Q z F)
    (hb : ∀ s x, |B s x| ≤ K) {n j : ℕ}
    (s : ℝ) (ζ : DirectNoise X Ω n) :
    |recordSum z (B s) (Slice.past z F j ζ) - fluid π z n j (B s)| ≤
      2 * (population n + j) * K := by
  have h1 := abs_recordSum_le z (hb s) (Slice.past z F j ζ)
  have h2 := abs_fluid_le (π := π) S.rank S.uniform (hb s) n j
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end ParticleReview.Growing
