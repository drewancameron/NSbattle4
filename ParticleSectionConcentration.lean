module

public import ParticleSectionDrift
public import ParticleSectionRecurrence
public import ParticleSectionWordTail
public import ParticleSectionRate
public import ParticleSectionCenter

/-! # Record and current-cut concentration for a direct section sampler

The grid has two leaves, a deterministic bounded test and the constant
one. At event i+1 the drift prepends one grid letter to the test and
uses a single letter on the constant. Hence through event k the entire
discrete recursion for depths zero and one closes at depth k+1. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]

/-- Assumptions about the direct transition and its two disintegrations. -/
structure SectionRun (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (z : X → ℝ) (F : ℝ → X → Ω → X) : Prop where
  joint : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q
  rank : Measurable z
  uniform : π.map z = unitDraw
  draw : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)
  law : SectionLaw μ D Q z F
  bound : BirthBound μ D Q z F
  ordered : ∀ n, ∀ᵐ ζ ∂directLaw π μ n, ∀ j, PastOrdered z (Slice.past z F j ζ)

variable {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j d : ℕ} {H A : ℝ}

private theorem source_identity (π : Measure X) (μ : Measure Ω)
    (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ) (j : ℕ) (ζ : DirectNoise X Ω n) :
    recordSum z f (Slice.past z F j ζ) - fluid π z n j f =
      source π μ z F f j ζ + ∑ i ∈ Finset.range j,
        (directPrediction μ z F f (Slice.past z F i ζ).2 - inflow π z n i f) := by
  simp only [source,fluid,Finset.sum_sub_distrib]
  ring

theorem event_time_le (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    (j : ℝ) / population n ≤ H := by
  have hn : 0 < population n := by unfold population; positivity
  exact (div_le_iff₀' hn).mpr ((Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hn.le hH)))

def recordRadius (n : ℕ) (H A : ℝ) :=
  recordBudget n H A * Real.exp (5 * driftFactor H * H)

theorem recordRadius_small (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => recordRadius n H A / population n) atTop (𝓝 0) := by
  simpa only [zero_mul,recordRadius,div_mul_eq_mul_div] using
    (recordBudget_small hH A).mul_const (Real.exp (5 * driftFactor H * H))

theorem budget_bounds (hH : 0 ≤ H) (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ noiseBudget n H A ∧ 0 ≤ sectionBudget n (NestedSampling.completed n H)
      (A * Real.log (population n)) ∧ 0 ≤ recordBudget n H A ∧ 0 ≤ recordRadius n H A := by
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl := Real.log_nonneg hn
  have hl' := Real.log_nonneg (show 1 ≤ population n ^ 2 + 1 by nlinarith)
  have hx : 0 ≤ noiseBudget n H A := by unfold noiseBudget; positivity
  have hy : 0 ≤ sectionBudget n (NestedSampling.completed n H) (A * Real.log (population n)) :=
    by unfold sectionBudget; positivity
  exact ⟨hx,hy,by unfold recordBudget; positivity,by unfold recordRadius recordBudget; positivity⟩

/-- Unnormalised records and N times the error of the pre-death maximum.
The event contains all prefixes from the initial cloud onwards. -/
def RecordGood (π : Measure X) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (n : ℕ) (H A : ℝ) (ζ : DirectNoise X Ω n) : Prop :=
  ∀ j ≤ NestedSampling.completed n H,
    |recordSum z f (Slice.past z F j ζ) - fluid π z n j f| ≤ recordRadius n H A ∧
    ∀ o, |cut z (Slice.past z F j ζ).2 o - radius n j| * population n ≤
      3 * recordRadius n H A + 1

namespace SectionRun

variable (S : SectionRun π μ ν D Q z F)
include S

theorem close (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {ζ : DirectNoise X Ω n} (ho : ∀ j, PastOrdered z (Slice.past z F j ζ))
    (ha : ∀ j o, cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1)
    (hg : ∀ j ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F j ζ)
      (sectionBudget n (NestedSampling.completed n H) (A * Real.log (population n))))
    (hq : Quiet π μ D Q z F f n (NestedSampling.completed n H) (noiseBudget n H A) ζ) :
    RecordGood π z F f n H A ζ := by
  let k := NestedSampling.completed n H
  let R := recordBudget n H A
  let C := driftFactor H
  let E (j d : ℕ) := if j ≤ k then wordError π D Q z f (Slice.past z F j ζ) d else 0
  have hn : 0 < population n := by unfold population; positivity
  have hC : 0 ≤ C := by unfold C driftFactor; positivity
  obtain ⟨h0,h1,hR,_⟩ := budget_bounds hH hA n
  have h2 : 1 + 5 * sectionBudget n k (A * Real.log (population n)) ≤ R := by
    unfold R recordBudget k; linarith
  have h3 : noiseBudget n H A ≤ R := by unfold R recordBudget; linarith
  have he (j d) : 0 ≤ E j d := by
    unfold E
    split
    · exact wordError_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  have recu (j d : ℕ) (hjd : j+d ≤ k+1) :
      E j d ≤ (d+1 : ℝ)*R + ∑ i ∈ Finset.range j, C / population n * (E i (d+1) + E i 1 + R) := by
    by_cases hj : j ≤ k
    · rw [show E j d = _ from ite_eq_left hj]
      apply ciSup_le
      intro w
      rw [source_identity π μ]
      refine (abs_add_le _ _).trans (add_le_add
        ((hq j d hj (by omega) w).trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)))
      have hi' := (Finset.mem_range.mp hi).le.trans hj
      simp only [E,ite_eq_left hi']
      exact (hg i hi').drift (ho i) S.joint S.rank S.uniform S.draw S.law hf hb
        (ζ.2 i).1 (ha i _) (event_time_le hH hi') h2 w
    · rw [show E j d = 0 from ite_eq_right hj]
      exact add_nonneg (mul_nonneg (by positivity) hR)
        (Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg hC hn.le)
          (add_nonneg (add_nonneg (he _ _) (he _ _)) hR))
  intro j hj
  have hs (d : ℕ) (hd : d ≤ 1) :
      wordError π D Q z f (Slice.past z F j ζ) d ≤ (d+1 : ℝ) * recordRadius n H A := by
    have hx := section_recursion hn hC hR E recu j d (Nat.add_le_add hj hd)
    rw [show E j d = _ from ite_eq_left hj] at hx
    rw [recordRadius,← mul_assoc]
    refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (event_time_le hH hj) (by positivity)
  constructor
  · have he' := (wordError_le π D Q z f (Slice.past z F j ζ)
      (d := 0) (true, Fin.elim0)).trans (hs 0 (by omega))
    simpa [wordStep] using he'
  · intro o
    have hb' : recordBudget n H A ≤ recordRadius n H A :=
      le_mul_of_one_le_right hR (Real.one_le_exp (by unfold driftFactor; positivity))
    refine ((hg j hj).rank (ho j) S.rank S.uniform f o (ha j o)).trans ?_
    have hh := hs 1 le_rfl
    norm_num at hh
    unfold R k at h2
    linarith

theorem concentration (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (n : ℕ) :
    (directLaw π μ n).real {ζ | ¬ RecordGood π z F f n H A ζ} ≤
      (2 + 4 * (H+1)^2) * population n ^ (-A) := by
  let k := NestedSampling.completed n H
  have hq := (quiet_tail π μ D Q S.rank S.draw hf hb n k
    (tiltN_bounds n).1 (tiltN_bounds n).2 (noiseBudget_log hH hA n)).trans
      (noiseBudget_tail hH hA n)
  have hg := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n k
    (A * Real.log (population n))
  rw [sectionBudget_tail] at hg
  rw [add_mul]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) ((measureReal_union_le _ _).trans (add_le_add hg hq))
  filter_upwards [S.ordered n,cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n]
    with ζ ho ha
  intro he
  by_contra hn
  exact he (S.close hf hb hH hA ho ha (fun j hj => by
    by_contra hc; exact hn (.inl ⟨j,hj,hc⟩)) (by by_contra hc; exact hn (.inr hc)))

end SectionRun
end ParticleReview.Growing
