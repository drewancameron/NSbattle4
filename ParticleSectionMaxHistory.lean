module

public import ParticleSectionMaxLive

/-! # Integrated cost of the selected parents on the direct row -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B p q : ℝ}

theorem liveGrowth_le {n k l : ℕ} (hk : k ≤ l) (hq : 0 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    population n * (1+q/(n+1:ℝ))^k * s / (n+1:ℝ) ≤
      2 * Real.exp (2*q*l/population n) * s := by
  have hN : 0 < population n := by unfold population; positivity
  have hh : population n / (n+1:ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold population
    linarith
  have hg : (1+q/(n+1:ℝ))^k ≤ Real.exp (2*q*l/population n) := by
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1+q/(n+1:ℝ))
      (show 1+q/(n+1:ℝ) ≤ Real.exp (q/(n+1:ℝ)) by rw [add_comm]; exact Real.add_one_le_exp _) k).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp,le_div_iff₀ hN]
    calc
      _ = population n / (n+1:ℝ) * q * k := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hh hq)
        (Nat.cast_le.mpr hk) (by positivity) (by positivity)
  rw [show population n * (1+q/(n+1:ℝ))^k * s / (n+1:ℝ) =
    population n / (n+1:ℝ) * (1+q/(n+1:ℝ))^k * s by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hh hg (by positivity) zero_le_two) hs

theorem historyCost_of_birthBound (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n l : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    historyCost ((directLaw π μ n).map (directHistory z F n)) z (fun u => f u.2) l ≤
      l * 2 * Real.exp (2*q*l/population n) * (∫ x, f x ^ p ∂π) ^ (1/p) := by
  let s := (∫ x, f x ^ p ∂π) ^ (1/p)
  have hi : 0 ≤ ∫ x, f x ^ p ∂π := integral_nonneg fun x => Real.rpow_nonneg (h0 x) _
  have hs : 0 ≤ s := Real.rpow_nonneg hi _
  have he : (∫ x, f x ^ p ∂π) ≤ s ^ p := by
    unfold s
    rw [← Real.rpow_mul hi,one_div,inv_mul_cancel₀ hp.ne_zero,Real.rpow_one]
  unfold historyCost
  refine (Finset.sum_le_sum (g := fun _ => 2 * Real.exp (2*q*l/population n) * s)
    fun k hk => ?_).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; unfold s; ring)
  have hm : Measurable (fun P : Location.History X n =>
      f (input z (P k).1 (P k).2.1 (P k).2.2).2) :=
    hf.comp ((measurable_input hz n).comp (measurable_pi_apply k)).snd
  rw [integral_map (measurable_directHistory hz hF n).aemeasurable hm.aestronglyMeasurable]
  have hcost := fresh_input_le π μ hz hF n k hf h0 hb
    (g := fun t => f t.2.1) (hf.comp measurable_snd.fst) (fun _ => hb _)
    (fun _ _ _ => by simp)
  exact hcost.trans ((div_le_div_of_nonneg_right
    (liveSum_maxStep π μ h hp hz hF hl n k hf h0 hb hs he)
    (by positivity : 0 ≤ (n+1:ℝ))).trans
      (liveGrowth_le (Finset.mem_range.mp hk).le hp.symm.pos.le hs))

/-- Uniform in the exact section masses, including the realised rank of a tied parent. -/
theorem historyCost_maxStep (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hz : Measurable z)
    (ha : ∀ x, ∀ᵐ w ∂D x, Q w {y | z y = z x} = 0)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : ∀ a x (g : X → ℝ) (B : ℝ), Measurable g → (∀ y, |g y| ≤ B) →
      (∫ e, g (F a x e) ∂μ) = sectionStep D Q z a g x)
    (n l : ℕ) (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    historyCost ((directLaw π μ n).map (directHistory z F n)) z (fun u => f u.2) l ≤
      l * 2 * Real.exp (2*q*l/population n) * (∫ x, f x ^ p ∂π) ^ (1/p) := by
  refine historyCost_of_birthBound π μ h hp hz hF ?_ n l hf h0 hb
  intro g C hg hn hc a x hx
  rw [hl a x g C hg hc]
  exact (maxStep_dominates D Q hz hg hn hc hx (fun he => he ▸ ha x)).1

end ParticleReview.Growing
