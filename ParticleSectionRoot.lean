module

public import ParticleSectionPairs
public import ParticleSectionChaining
public import ParticleSectionChainBudget
public import ParticleSectionRootClose

/-! # Root-scale concentration for exact sections without a mass floor

The bound is for one deterministic measurable unit mark on one row.
All previous events and every order at the current cloud share one
exceptional event. The constant depends only on the physical horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {H v : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem depth_tail (hH : 0 ≤ H) (hv : 0 ≤ v)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n d : ℕ) :
    (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ w : SectionWord n d,
      (∑ l ∈ Finset.range (dyadicDepth n + 2), 2 * chainLevel n d l H v) <
        |source π μ z F (wordStep D Q z f w) j ζ|} ≤ 6 * exp (-(v+d)) := by
  let Y (b : Bool) (a : Fin d → ℝ) := source (n := n) π μ z F
    (realWord D Q z (if b then f else 1) a)
  have hc : Fintype.card (SectionCell n) ≤ 2^(dyadicDepth n+1)+1 := by
    rw [Fintype.card_fin,pow_succ 2]
    have := dyadicDepth_cover n
    omega
  have he := dyadic_chain (directLaw π μ n) n (NestedSampling.completed n H) d H v Y
    (S.first_tail hH hv hf hb n d)
    (fun l => S.step_tail hH hv hf hb n d l (I := Dyadic (l+1))
      (Fintype.card_fin _).le dyadicPoint (dyadicPoint ∘ dyadicParent) parent_dist)
    (S.step_tail hH hv hf hb n d (dyadicDepth n) hc leftEdge
      (dyadicPoint ∘ toDyadic (dyadicDepth n) ∘ leftEdge)
      (fun i => dyadic_dist (leftEdge_mem_unit i) _))
  refine (measureReal_mono ?_).trans he
  rintro ζ ⟨j,hj,w,hw⟩
  rw [wordStep_eq_realWord] at hw
  exact ⟨j,hj,w.1,w.2,hw⟩

/-- All depths in the triangular recursion, with no log-population loss. -/
theorem quiet_root (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ n : ℕ, ∀ v : ℝ, 0 ≤ v →
    (directLaw π μ n).real {ζ | ¬ Quiet π μ D Q z F f n (NestedSampling.completed n H)
      (C * (1+v) * sqrt (population n)) ζ} ≤ 12 * exp (-v) := by
  obtain ⟨C,hC,hb'⟩ := chainBudget_exists hH
  refine ⟨C,hC,fun {f} hf hb n v hv => ?_⟩
  let k := NestedSampling.completed n H
  let E (d : Fin (k+2)) := {ζ : DirectNoise X Ω n | ∃ j ≤ k, ∃ w : SectionWord n d.val,
    (∑ l ∈ Finset.range (dyadicDepth n + 2), 2 * chainLevel n d l H v) <
      |source π μ z F (wordStep D Q z f w) j ζ|}
  refine (measureReal_mono (s₂ := ⋃ d, E d) ?_).trans
    ((measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum
      fun d _ => S.depth_tail hH hv hf hb n d.val).trans ?_))
  · intro ζ hζ
    by_contra h
    apply hζ
    intro j d hj hd w
    by_contra! hgt
    exact h (mem_iUnion.mpr ⟨⟨d, Nat.lt_succ_of_le hd⟩,j,hj,w,
      lt_of_le_of_lt (hb' n d v hv) hgt⟩)
  · simp_rw [neg_add,Real.exp_add,← mul_assoc,← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun d => exp (-(d:ℝ)))]
    exact (mul_le_mul_of_nonneg_left (chainFailures _) (by positivity)).trans_eq (by ring)

/-- Joint control of the historical sum, current cut and conditional
mean before the fresh order. The constant precedes the choice of mark. -/
theorem root (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ n : ℕ, ∀ v : ℝ, 0 ≤ v →
    let M := C * (1+v) * sqrt (population n)
    (directLaw π μ n).real {ζ | ¬ (RootGood π z F f n H M ζ ∧
      ∀ j ≤ NestedSampling.completed n H,
        |directPrediction μ z F f (Slice.past z F j ζ).2 - inflow π z n j f| ≤
          5 * driftFactor H * M / population n)} ≤ 14 * exp (-v) := by
  obtain ⟨A,hA,hq⟩ := S.quiet_root hH
  obtain ⟨B,hB,hb'⟩ := meshBudget_exists hH
  let C := (A+1+5*B) * exp (5 * driftFactor H * H)
  refine ⟨C, by unfold C; positivity, fun {f} hf hb n v hv => ?_⟩
  let k := NestedSampling.completed n H
  let R := A * (1+v) * sqrt (population n)
  let b := sectionBudget n k v
  have hn : (1:ℝ) ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < population n := by linarith
  have hr : 0 ≤ R := by unfold R; positivity
  have hbn : 0 ≤ b := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ population n ^ 2 + 1 by nlinarith)
    unfold b sectionBudget
    positivity
  have hu : 1 ≤ (1+v) * sqrt (population n) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr hn)
  have hc : (R + 1 + 5 * b) * exp (5 * driftFactor H * H) ≤
      C * (1+v) * sqrt (population n) := by
    unfold C
    rw [mul_assoc ((A+1+5*B) * _) (1+v), mul_right_comm (A+1+5*B)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold R
    have ht : b ≤ B * (1+v) * sqrt (population n) := hb' n v hv
    linarith
  have hm := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n k v
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans ((add_le_add hm (hq hf hb n v hv)).trans_eq (by ring)))
  filter_upwards [S.ordered n,cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n]
    with ζ ho ha
  intro he
  by_contra hn'
  have hg : ∀ j ≤ k, MeshGood D Q z (Slice.past z F j ζ) b := by
    intro j hj
    by_contra hbad
    exact hn' (.inl ⟨j,hj,hbad⟩)
  have hquiet : Quiet π μ D Q z F f n k R ζ := by
    by_contra hbad
    exact hn' (.inr hbad)
  refine he ⟨(S.close_root hf hb hH hr hbn ho ha hg hquiet).mono hc,fun j hj => ?_⟩
  exact (S.predict_root hf hb hH hr hbn ho ha hg hquiet hj).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by unfold driftFactor; positivity)) hp.le)

end SectionRun
end ParticleReview.Growing
