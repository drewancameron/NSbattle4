module

public import ParticleSectionRoot
public import ParticleSectionSparse

/-! # Source concentration for words with small terminal marks

The squared integral of each word is bounded by the absolute integral
of its terminal mark. Charge the cardinality of the grid once per letter
and a geometric failure budget over depths. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp log sqrt)
namespace ParticleReview.Growing
open Pool

private theorem depth_threshold {K b a : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (d : ℕ) :
    2 * sqrt (K * (b + (d+1)*a) * ((d+1)*a)) + 4*((d+1)*a) ≤
      (d+1:ℝ) * (2 * sqrt (K * (b+a) * a) + 4*a) := by
  have h : K * (b + (d+1)*a) * ((d+1)*a) ≤ (d+1:ℝ)^2 * (K * (b+a) * a) := by
    calc
      _ ≤ K * ((d+1)*(b+a)) * ((d+1)*a) := by
        have hh : b + (d+1)*a ≤ (d+1:ℝ)*(b+a) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hb]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hK) (by positivity)
      _ = _ := by ring
  have he := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at he
  linarith

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H s t a : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- One bound for all prefixes, all depths in the triangular recursion,
and every grid word with a terminal mark from the given family. -/
theorem local_family (_hH : 0 ≤ H) (n : ℕ) {ι : Type} [Fintype ι] [Nonempty ι]
    (g : ι → X → ℝ) (hg : ∀ i, Measurable (g i)) (hb : ∀ i x, |g i x| ≤ 1)
    (hs : 0 ≤ s) (hi : ∀ i, (∫ x, |g i x| ∂π) ≤ s^2) (ht : 0 < t)
    (ha : log (Fintype.card ι) + log (Fintype.card (SectionCell n)) + t + 1 ≤ a) :
    (directLaw π μ n).real {ζ | ∃ j d : ℕ, j+d ≤ NestedSampling.completed n H ∧
      ∃ i, ∃ u : Fin d → SectionCell n,
      (d+1 : ℝ) * (2 * sqrt ((1+2/(n+1:ℝ)*2)^(NestedSampling.completed n H) *
        (2 * population n * s + a) * a) + 4*a) <
        |source π μ z F (realWord D Q z (g i) (leftEdge ∘ u)) j ζ|} ≤ 6 * exp (-t) := by
  let k := NestedSampling.completed n H
  let K := (1+2/(n+1:ℝ)*2)^k
  let R := 2 * sqrt (K * (2 * population n * s + a) * a) + 4*a
  let E (d : ℕ) := {ζ : DirectNoise X Ω n | ∃ j ≤ k, ∃ i, ∃ u : Fin d → SectionCell n,
    (d+1:ℝ) * R < |source π μ z F (realWord D Q z (g i) (leftEdge ∘ u)) j ζ|}
  have hι := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card ι by exact_mod_cast Fintype.card_pos)
  have hn := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card (SectionCell n) by
    exact_mod_cast Fintype.card_pos)
  have ha' : 0 ≤ a := by linarith
  have he (d : ℕ) : (directLaw π μ n).real (E d) ≤ 3 * exp (-(t+d)) := by
    let I := ι × (Fin d → SectionCell n)
    let G (w : I) := realWord D Q z (g w.1) (leftEdge ∘ w.2)
    have hG (w : I) : Measurable (G w) ∧ ∀ x, |G w x| ≤ 1 :=
      realWord_unit D Q S.rank (hg w.1) (hb w.1) _
    have hsq (w : I) : (∫ x, G w x ^ 2 ∂π) ≤ s^2 :=
      (realWord_sq_bound S.joint S.rank (hg w.1) (hb w.1) _).trans (hi w.1)
    have hcard : log (Fintype.card I) + (t+d) ≤ (d+1:ℝ) * a := by
      rw [show Fintype.card I = Fintype.card ι * Fintype.card (SectionCell n) ^ d by
        simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin],
        Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
      have ht' : log (Fintype.card (SectionCell n)) + 1 ≤ a := by linarith
      linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) d)]
    have hbound := source_family_bound μ S.joint S.rank S.draw S.bound n k G
      (fun w => (hG w).1) (fun w => (hG w).2) hs hsq (by positivity) hcard
    refine (measureReal_mono ?_).trans hbound
    rintro ζ ⟨j,hj,i,u,hbad⟩
    exact ⟨j,hj,(i,u), (depth_threshold (K := K) (b := 2 * population n * s)
      (by unfold K; positivity) (by unfold population; positivity) ha' d).trans hbad.le⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (Finset.range (k+1)) E).trans
    ((Finset.sum_le_sum fun d _ => he d).trans ?_))
  · rintro ζ ⟨j,d,hjd,i,u,hbad⟩
    change j+d ≤ k at hjd
    exact mem_iUnion₂.mpr ⟨d,Finset.mem_range.mpr (by omega),j,by omega,i,u,hbad⟩
  · simp_rw [neg_add,Real.exp_add,← mul_assoc,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (chainFailures _) (by positivity)).trans_eq (by ring)

end SectionRun
end ParticleReview.Growing
