module

public import ParticleSliceIncrement
public import ParticleSlicePositive

/-! # Time to the first positive deletion

Until a positive deletion, each positive birth increases the count by
one. At the first such deletion the potential is set to N+1 forever.
This gives a bound on the sum of the waiting probabilities on each row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology Set
namespace ParticleReview.Slice
open Pool Location
open scoped Classical

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q : ℝ} {S : Set X}

def waiting (z L : X → ℝ) (F : ℝ → X → Ω → X) (n k : ℕ) : ℝ :=
  (directLaw π μ n).real {ζ | ¬paid z L (directHistory z F n ζ) k}

def expected (z L : X → ℝ) (F : ℝ → X → Ω → X) (n k : ℕ) : ℝ :=
  ∫ ζ, potential z L (past z F k ζ) ∂directLaw π μ n

theorem expected_update (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2)) (n k : ℕ) :
    expected π μ z L F n (k+1) =
      ∫ ζ, ∫ e, nextPotential z L F (past z F k ζ) e ∂directEventLaw μ n ∂directLaw π μ n := by
  let ρ := directLaw π μ n
  let P := past z F (n := n) k
  let g := Function.uncurry (nextPotential (n := n) (k := k) z L F)
  have hp : Measurable P := measurable_past hz hF n k
  have hm : Measurable g := measurable_nextPotential hz hL hF n k
  have hi : Integrable g ((ρ.map P).prod (directEventLaw μ n)) :=
    Integrable.of_bound hm.aestronglyMeasurable (population n + 1) (ae_of_all _ fun p =>
      by change ‖nextPotential z L F p.1 p.2‖ ≤ _
         rw [Real.norm_eq_abs,abs_of_nonneg (nextPotential_nonneg z L F p.1 p.2)]
         exact nextPotential_le z L F p.1 p.2)
  have hs : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 k)) :=
    hp.prodMk measurable_snd.eval
  unfold expected
  simp_rw [← nextPotential_past z L F k]
  change (∫ ζ, g (P ζ,ζ.2 k) ∂ρ) = _
  rw [← integral_map hs.aemeasurable hm.aestronglyMeasurable, past_fresh π μ hz hF n k,
    integral_prod _ hi, integral_map hp.aemeasurable hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  rfl

theorem expected_increment (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    {n k : ℕ} (hpos : ∀ᵐ ζ ∂directLaw π μ n, ∀ i, (directHistory z F n ζ k).1 i ∈ S) :
    expected π μ z L F n k + q * waiting π μ z L F n k ≤ expected π μ z L F n (k+1) := by
  let ρ := directLaw π μ n
  let P := past z F (n := n) k
  let S := {ζ : DirectNoise X Ω n | ¬paid z L (directHistory z F n ζ) k}
  have hS : MeasurableSet S := (measurable_directHistory hz hF n (measurableSet_paid hz hL n k)).compl
  have hp : Measurable P := measurable_past hz hF n k
  have hi : Integrable (fun ζ => potential z L (P ζ)) ρ :=
    Integrable.of_bound ((measurable_potential hz hL n k).comp hp).aestronglyMeasurable
      (population n + 1) (ae_of_all _ fun ζ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (potential_nonneg z L (P ζ))]
        exact potential_le _ _ _)
  have hj : Integrable (fun ζ => ∫ e, nextPotential z L F (P ζ) e ∂directEventLaw μ n) ρ := by
    have hm := (measurable_nextPotential hz hL hF n k).comp
      ((hp.comp (measurable_fst (β := DirectEvent Ω n))).prodMk measurable_snd)
    refine Integrable.integral_prod_left (Integrable.of_bound
      hm.aestronglyMeasurable (population n + 1) (ae_of_all _ fun p => ?_))
    change ‖nextPotential z L F (P p.1) p.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (nextPotential_nonneg _ _ _ _ _)]
    exact nextPotential_le _ _ _ _ _
  have hiS : Integrable (S.indicator (1 : DirectNoise X Ω n → ℝ)) ρ :=
    (integrable_const (1:ℝ)).indicator hS
  rw [expected_update π μ hz hL hF n k]
  change (∫ ζ, potential z L (P ζ) ∂ρ) + q * ρ.real S ≤ _
  rw [← integral_indicator_one hS,← integral_const_mul,
    ← integral_add hi (hiS.const_mul q)]
  apply integral_mono_ae (hi.add (hiS.const_mul q)) hj
  filter_upwards [hpos] with ζ hζ
  have he : q * S.indicator (1 : DirectNoise X Ω n → ℝ) ζ =
      if done z L (P ζ) then 0 else q := by
    by_cases h : paid z L (directHistory z F n ζ) k <;>
      simp [Set.indicator,S,P,done_past_iff,h]
  rw [Pi.add_apply,he]
  exact increment μ hz hL hF hq1 hd (P ζ) hζ

end ParticleReview.Slice
