module

public import ParticleSectionConcentration
public import ParticleSectionContinuous
public import ParticleSectionTrim
import all ParticleSectionConcentration

/-! # Closing the section recursion for arbitrary noise and mesh budgets

The deterministic argument uses only two nonnegative numbers. A single
source bound and a single mesh bound give all record, maximum-rank and
prediction estimates through the specified horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] {π : Measure X}
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j : ℕ} {H M : ℝ}
    {ζ : DirectNoise X Ω n}

/-- Unnormalised records and N times the error of the pre-death maximum.
The event contains all prefixes from the initial cloud onwards. -/
def RootGood (π : Measure X) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (n : ℕ) (H M : ℝ) (ζ : DirectNoise X Ω n) : Prop :=
  ∀ j ≤ NestedSampling.completed n H,
    |recordSum z f (Slice.past z F j ζ) - fluid π z n j f| ≤ M ∧
    ∀ o, |cut z (Slice.past z F j ζ).2 o - radius n j| * population n ≤
      3 * M + 1

theorem RootGood.mono (hg : RootGood π z F f n H M ζ) {M' : ℝ} (h : M ≤ M') :
    RootGood π z F f n H M' ζ := by
  intro j hj
  obtain ⟨hr,hc⟩ := hg j hj
  exact ⟨hr.trans h, fun o => (hc o).trans (by linarith)⟩

theorem RootGood.centered [IsProbabilityMeasure π] (hg : RootGood π z F f n H M ζ)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) :
    |recordSum z f (Slice.past z F j ζ) / population n -
      sectionCenter π z (j / population n) f| ≤
      M / population n + 2 * (H+1) * H / population n := by
  have hn : 0 < population n := by unfold population; positivity
  refine (abs_sub_le _ (fluid π z n j f / population n) _).trans
    (add_le_add ?_ (fluid_gap hz hu hf hb hH hj))
  rw [← sub_div, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (hg j hj).1 hn.le

theorem RootGood.cutoff (hg : RootGood π z F f n H M ζ)
    (hH : 0 ≤ H) (hj : j ≤ NestedSampling.completed n H) (o : OrderCode n) :
    |cut z (Slice.past z F j ζ).2 o - Real.exp (-(j:ℝ) / population n)| ≤
      (3 * M + 1 + H) / population n := by
  have hn : 0 < population n := by unfold population; positivity
  rw [add_div]
  exact (abs_sub_le _ (radius n j) _).trans
    (add_le_add ((le_div_iff₀ hn).mpr ((hg j hj).2 o)) (radius_gap hH hj))


variable {W : Type} [MeasurableSpace W] [MeasurableSpace Ω]
    [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

namespace SectionRun

variable (S : SectionRun π μ ν D Q z F)
include S

private theorem word_root (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {ζ : DirectNoise X Ω n} (ho : ∀ j, PastOrdered z (Slice.past z F j ζ))
    (ha : ∀ j o, cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1)
    (hg : ∀ j ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F j ζ) B)
    (hq : Quiet π μ D Q z F f n (NestedSampling.completed n H) R ζ) :
    ∀ j ≤ NestedSampling.completed n H, ∀ d : ℕ, d ≤ 1 →
      wordError π D Q z f (Slice.past z F j ζ) d ≤ (d+1 : ℝ) *
        ((R + 1 + 5 * B) * Real.exp (5 * driftFactor H * H)) := by
  let k := NestedSampling.completed n H
  let T := R + 1 + 5 * B
  let C := driftFactor H
  let E (j d : ℕ) := if j ≤ k then wordError π D Q z f (Slice.past z F j ζ) d else 0
  have hn : 0 < population n := by unfold population; positivity
  have hC : 0 ≤ C := by unfold C driftFactor; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have h2 : 1 + 5 * B ≤ T := by unfold T; linarith
  have h3 : R ≤ T := by unfold T; linarith
  have he (j d) : 0 ≤ E j d := by
    unfold E
    split
    · exact wordError_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  have recu (j d : ℕ) (hjd : j+d ≤ k+1) :
      E j d ≤ (d+1 : ℝ)*T + ∑ i ∈ Finset.range j, C / population n * (E i (d+1) + E i 1 + T) := by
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
      exact add_nonneg (mul_nonneg (by positivity) hT)
        (Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg hC hn.le)
          (add_nonneg (add_nonneg (he _ _) (he _ _)) hT))
  intro j hj d hd
  have hx := section_recursion hn hC hT E recu j d (Nat.add_le_add hj hd)
  rw [show E j d = _ from ite_eq_left hj] at hx
  rw [← mul_assoc]
  refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (event_time_le hH hj) (by positivity)

theorem close_root (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {ζ : DirectNoise X Ω n} (ho : ∀ j, PastOrdered z (Slice.past z F j ζ))
    (ha : ∀ j o, cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1)
    (hg : ∀ j ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F j ζ) B)
    (hq : Quiet π μ D Q z F f n (NestedSampling.completed n H) R ζ) :
    RootGood π z F f n H ((R + 1 + 5 * B) * Real.exp (5 * driftFactor H * H)) ζ := by
  intro j hj
  have hs := S.word_root hf hb hH hR hB ho ha hg hq j hj
  constructor
  · have he := (wordError_le π D Q z f (Slice.past z F j ζ)
      (d := 0) (true, Fin.elim0)).trans (hs 0 (by omega))
    simpa [wordStep] using he
  · intro o
    have hT : 0 ≤ R + 1 + 5 * B := by positivity
    have ht := le_mul_of_one_le_right hT
      (Real.one_le_exp (show 0 ≤ 5 * driftFactor H * H by unfold driftFactor; positivity))
    refine ((hg j hj).rank (ho j) S.rank S.uniform f o (ha j o)).trans ?_
    have hh := hs 1 le_rfl
    norm_num at hh
    linarith

/-- The same budgets control the next conditional prediction, for every
completed prefix including the initial cloud. -/
theorem predict_root (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {ζ : DirectNoise X Ω n} (ho : ∀ j, PastOrdered z (Slice.past z F j ζ))
    (ha : ∀ j o, cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1)
    (hg : ∀ j ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F j ζ) B)
    (hq : Quiet π μ D Q z F f n (NestedSampling.completed n H) R ζ)
    (hj : j ≤ NestedSampling.completed n H) :
    |directPrediction μ z F f (Slice.past z F j ζ).2 - inflow π z n j f| ≤
      5 * driftFactor H * ((R + 1 + 5 * B) * Real.exp (5 * driftFactor H * H)) / population n := by
  let T := R + 1 + 5 * B
  have hT : 0 ≤ T := by unfold T; positivity
  have ht := le_mul_of_one_le_right hT
    (Real.one_le_exp (show 0 ≤ 5 * driftFactor H * H by unfold driftFactor; positivity))
  have hw := S.word_root hf hb hH hR hB ho ha hg hq j hj 1 le_rfl
  norm_num at hw
  have he := (hg j hj).drift (ho j) S.joint S.rank S.uniform S.draw S.law hf hb
    (ζ.2 j).1 (ha j _) (event_time_le hH hj) (show 1 + 5 * B ≤ T by unfold T; linarith)
    (d := 0) (true, Fin.elim0)
  simp only [wordStep, ↓reduceIte, Nat.zero_add] at he
  refine he.trans ?_
  have hn : 0 < population n := by unfold population; positivity
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn]
  have hd : 0 ≤ driftFactor H := by unfold driftFactor; positivity
  rw [mul_assoc 5, mul_left_comm 5]
  exact mul_le_mul_of_nonneg_left (by unfold T at *; linarith) hd

end SectionRun
end ParticleReview.Growing
