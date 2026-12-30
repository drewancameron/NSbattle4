module

public import ParticleSectionMaxParent

/-! # Integrated live sums in a direct section history

The envelope may be nonlinear. At each step apply the previous bound
to two different tests, keeping the factor 1/(N-1) from the fresh slot. -/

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

def eventBirth (z : X → ℝ) (F : ℝ → X → Ω → X) (n k : ℕ) (ζ : DirectNoise X Ω n) :=
  let u := input z (directHistory z F n ζ k).1 (ζ.2 k).1 (ζ.2 k).2.1
  F u.1 u.2 (ζ.2 k).2.2

theorem eventBirth_measurable (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (n k : ℕ) : Measurable (eventBirth z F n k) := by
  have hm : Measurable (fun ζ : DirectNoise X Ω n => ζ.2 k) := measurable_snd.eval
  have hu := (measurable_input hz n).comp
    (((measurable_directHistory hz hF n).eval (a := k)).fst.prodMk
      (hm.fst.prodMk hm.snd.fst))
  exact hF.comp (hu.fst.prodMk (hu.snd.prodMk hm.snd.snd))

/-- Domination only at eligible seeds, after averaging over birth noise. -/
def BirthBound (μ : Measure Ω) (D : Kernel X W) (Q : Kernel W X)
    (z : X → ℝ) (F : ℝ → X → Ω → X) : Prop :=
  ∀ {f : X → ℝ} {B : ℝ}, Measurable f → 0 ≤ f → (∀ x, |f x| ≤ B) →
    ∀ a x, z x ≤ a → (∫ e, f (F a x e) ∂μ) ≤ maxStep D Q z f x

theorem eventBirth_bound (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∫ ζ, f (eventBirth z F n k ζ) ∂directLaw π μ n) ≤
      (∫ ζ, liveSum z F n k (maxStep D Q z f) ζ ∂directLaw π μ n) / (n+1:ℝ) :=
  fresh_input_le π μ hz hF n k (measurable_maxStep D Q hz hf)
    (maxStep_nonneg D Q z h0) (maxStep_bound D Q hz h0 hb)
    (hf.comp hF) (fun _ => hb _) (hl hf h0 hb)

private theorem liveSum_succ (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∫ ζ, liveSum z F n (k+1) f ζ ∂directLaw π μ n) ≤
      (∫ ζ, liveSum z F n k f ζ ∂directLaw π μ n) +
      (∫ ζ, liveSum z F n k (maxStep D Q z f) ζ ∂directLaw π μ n) / (n+1:ℝ) := by
  have hi : Integrable (fun ζ => f (eventBirth z F n k ζ)) (directLaw π μ n) :=
    .of_bound (hf.comp (eventBirth_measurable hz hF n k)).aestronglyMeasurable B
      (ae_of_all _ fun _ => hb _)
  refine le_trans ?_ (add_le_add le_rfl (eventBirth_bound π μ hz hF hl n k hf h0 hb))
  have hj := liveSum_integrable π μ hz hF n k hf hb
  rw [← integral_add hj hi]
  refine integral_mono (liveSum_integrable π μ hz hF n (k+1) hf hb) (hj.add hi) fun ζ => ?_
  let Y := (directHistory z F n ζ k).1
  let v := victimRank z Y (ζ.2 k).1
  let y := eventBirth z F n k ζ
  change (∑ i, f (Function.update Y v y i)) ≤ (∑ i, f (Y i)) + f y
  rw [Fin.sum_univ_succAbove (fun i => f (Function.update Y v y i)) v,
    Fin.sum_univ_succAbove (fun i => f (Y i)) v]
  simp only [Function.update_self,Function.update_of_ne (Fin.succAbove_ne _ _)]
  linarith [show 0 ≤ f (Y v) from h0 _]

theorem liveSum_maxStep (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B)
    {s : ℝ} (hs : 0 ≤ s) (hi : (∫ x, f x^p ∂π) ≤ s^p) :
    (∫ ζ, liveSum z F n k f ζ ∂directLaw π μ n) ≤
      population n * (1+q/(n+1:ℝ))^k * s := by
  have hq := hp.symm.pos
  have hN : 0 ≤ population n := by unfold population; positivity
  induction k generalizing f B s with
  | zero =>
    have hu : (∫ x, f x ∂π) ≤ s :=
      (Real.rpow_le_rpow_iff (integral_nonneg h0) hs hp.pos).mp
        ((bounded_rpow_jensen π hp.lt.le hf h0 hb).trans hi)
    have he (i : Label n) : MeasurePreserving (fun ζ : DirectNoise X Ω n => ζ.1 i)
        (directLaw π μ n) π :=
      (measurePreserving_eval (fun _ : Label n => π) i).comp measurePreserving_fst
    change (∫ ζ, ∑ i, f (ζ.1 i) ∂directLaw π μ n) ≤ _
    have hii (i : Label n) : Integrable (fun ζ => f (ζ.1 i)) (directLaw π μ n) :=
      .of_bound (hf.comp (he i).measurable).aestronglyMeasurable B (ae_of_all _ fun _ => hb _)
    rw [integral_finsetSum _ (fun i _ => hii i)]
    have hi' (i : Label n) : (∫ ζ, f (ζ.1 i) ∂directLaw π μ n) = ∫ x, f x ∂π :=
      (integral_map (he i).measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
        (by rw [(he i).map_eq])
    simpa [hi',Label,population,nsmul_eq_mul] using
      (show (∑ _i : Label n, ∫ x, f x ∂π) ≤ population n * s from by
        simpa [Label,population,nsmul_eq_mul] using mul_le_mul_of_nonneg_left hu hN)
  | succ k ih =>
    have hm : (∫ x, maxStep D Q z f x ^ p ∂π) ≤ (q*s)^p := by
      rw [Real.mul_rpow hq.le hs]
      exact (maxStep_lp h hp hz hf h0 hb).trans
        (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hq.le _))
    have ht := ih (measurable_maxStep D Q hz hf) (maxStep_nonneg D Q z h0)
      (maxStep_bound D Q hz h0 hb) (mul_nonneg hq.le hs) hm
    refine (liveSum_succ π μ hz hF hl n k hf h0 hb).trans
      ((add_le_add (ih hf h0 hb hs hi) (div_le_div_of_nonneg_right ht
        (by positivity : 0 ≤ (n+1:ℝ)))).trans_eq ?_)
    rw [pow_succ]
    ring

end ParticleReview.Growing
