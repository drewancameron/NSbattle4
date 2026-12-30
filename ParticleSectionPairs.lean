module

public import ParticleSectionFamily
public import ParticleSectionMetric
public import ParticleSectionLevel
public import ParticleSectionLinearity
public import ParticleSectionDyadic
public import ParticleSectionConcentration

/-! # Simultaneous bounds for differences of section words at adjacent resolutions -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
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

theorem pair_tail (hH : 0 ≤ H) (hv : 0 ≤ v) (n d l : ℕ)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (hcard : Fintype.card ι ≤ 2 * (2^l + 1)^d)
    {g p : ι → X → ℝ} (hg : ∀ i, Measurable (g i) ∧ ∀ x, |g i x| ≤ 1)
    (hp : ∀ i, Measurable (p i) ∧ ∀ x, |p i x| ≤ 1)
    (hi : ∀ i, (∫ x, ((g i x - p i x) / 2)^2 ∂π) ≤ chainS d l ^ 2) :
    (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ i,
      2 * chainLevel n d l H v < |source π μ z F (g i) j ζ - source π μ z F (p i) j ζ|} ≤
      3 * Real.exp (-(v+d+l+1)) := by
  have ha : Real.log (Fintype.card ι) + (v+d+l+1) ≤ chainAlpha d l v := by
    refine le_trans (add_le_add_left ?_ _) (chainAlpha_le_card hv d l)
    exact Real.log_le_log (by positivity) (by exact_mod_cast hcard)
  have he := source_family_bound μ S.joint S.rank S.draw S.bound n (NestedSampling.completed n H)
    (fun i x => (g i x - p i x) / 2) (fun i => ((hg i).1.sub (hp i).1).div_const _)
    (fun i => abs_half_sub_le (hg i).2 (hp i).2) (by unfold chainS; positivity) hi
    (by positivity) ha
  refine (measureReal_mono ?_).trans he
  rintro ζ ⟨j,hj,i,h⟩
  refine ⟨j,hj,i,le_trans (chainThreshold_le hH hv n d l) ?_⟩
  rw [source_half π μ S.rank S.draw (hg i).1 (hg i).2 (hp i).1 (hp i).2,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

omit S in
private theorem leaf (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (b : Bool) :
    Measurable (if b then f else 1) ∧ ∀ x, |(if b then f else 1) x| ≤ 1 := by
  cases b
  · exact ⟨measurable_one,by simp⟩
  · exact ⟨hf,hb⟩

theorem first_tail (hH : 0 ≤ H) (hv : 0 ≤ v)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n d : ℕ) :
    (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H,
      ∃ b : Bool, ∃ a : Fin d → Dyadic 0, 2 * chainLevel n d 0 H v <
        |source π μ z F (realWord D Q z (if b then f else 1) (dyadicPoint ∘ a)) j ζ|} ≤
      3 * Real.exp (-(v+d+0+1)) := by
  let I := Bool × (Fin d → Dyadic 0)
  let g := fun i : I => realWord D Q z (if i.1 then f else 1) (dyadicPoint ∘ i.2)
  have hg (i : I) : Measurable (g i) ∧ ∀ x, |g i x| ≤ 1 :=
    realWord_unit D Q S.rank (leaf hf hb i.1).1 (leaf hf hb i.1).2 _
  have hi (i : I) : (∫ x, ((g i x - 0)/2)^2 ∂π) ≤ chainS d 0 ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (1:ℝ)) (ae_of_all _ fun x => ?_)).trans ?_
    · have hh := abs_half_sub_le (hg i).2 (g := fun _ => (0:ℝ)) (by simp) x
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hh
    · simp only [integral_const,probReal_univ,one_smul,chainS,pow_zero,mul_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have he := S.pair_tail hH hv n d 0 (ι := I) (by simp [I,Dyadic]) (g := g)
    (p := fun _ _ => 0) hg (fun _ => ⟨measurable_const,by simp⟩) hi
  simp only [Nat.cast_zero] at he
  refine (measureReal_mono ?_).trans he
  rintro ζ ⟨j,hj,b,a,h⟩
  exact ⟨j,hj,(b,a),by rw [source_zero_mark,sub_zero]; exact h⟩

theorem step_tail (hH : 0 ≤ H) (hv : 0 ≤ v)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n d l : ℕ)
    {I : Type} [Fintype I] [Nonempty I] (hI : Fintype.card I ≤ 2^(l+1)+1)
    (x y : I → ℝ) (hxy : ∀ i, |x i - y i| ≤ (1/2:ℝ)^l) :
    (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H,
      ∃ b : Bool, ∃ a : Fin d → I, 2 * chainLevel n d (l+1) H v <
        |source π μ z F (realWord D Q z (if b then f else 1) (x ∘ a)) j ζ -
         source π μ z F (realWord D Q z (if b then f else 1) (y ∘ a)) j ζ|} ≤
      3 * Real.exp (-(v+d+((l+1:ℕ):ℝ)+1)) := by
  let J := Bool × (Fin d → I)
  let g := fun (p : I → ℝ) (i : J) => realWord D Q z (if i.1 then f else 1) (p ∘ i.2)
  have hg (p : I → ℝ) (i : J) : Measurable (g p i) ∧ ∀ w, |g p i w| ≤ 1 :=
    realWord_unit D Q S.rank (leaf hf hb i.1).1 (leaf hf hb i.1).2 _
  have hi (i : J) : (∫ w, ((g x i w - g y i w) / 2)^2 ∂π) ≤ chainS d (l+1) ^ 2 :=
    (realWord_half_sq S.joint S.rank S.uniform (leaf hf hb i.1).1 (leaf hf hb i.1).2
      (a := x ∘ i.2) (b := y ∘ i.2) (fun j => hxy (i.2 j))).trans (chainS_sq d l)
  have hc : Fintype.card J ≤ 2 * (2^(l+1)+1)^d := by
    simp only [J,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hI d)
  refine (measureReal_mono ?_).trans (S.pair_tail hH hv n d (l+1) hc (hg x) (hg y) hi)
  rintro ζ ⟨j,hj,b,a,h⟩
  exact ⟨j,hj,(b,a),h⟩

end SectionRun
end ParticleReview.Growing
