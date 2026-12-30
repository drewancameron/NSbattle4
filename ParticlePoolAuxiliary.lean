module

public import ParticlePoolSampling
public import ParticlePoolConditional

/-! # A common auxiliary draw for the whole pool

This one-step sampling identity also allows the auxiliary variable to be
random given the seed. Resampling it for each candidate would generally
give a different transition. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Pool

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} [IsMarkovKernel D] {Q : Kernel W X} [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {d : X → U → W} {g : W → V → X} {z f : X → ℝ}

def auxiliary (m : ℕ) (z : X → ℝ) (d : X → U → W) (g : W → V → X)
    (a : ℝ) (x : X) (e : U × Block V m) : X :=
  let w := d x e.1
  pick z a x (g w ∘ e.2.1) e.2.2

theorem measurable_auxiliary (m : ℕ) (hz : Measurable z)
    (hd : Measurable (Function.uncurry d)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t : ℝ × X × U × Block V m => auxiliary m z d g t.1 t.2.1 t.2.2) := by
  have hw : Measurable (fun t : ℝ × X × U × Block V m => d t.2.1 t.2.2.1) :=
    hd.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have hy : Measurable (fun t : ℝ × X × U × Block V m =>
      g (d t.2.1 t.2.2.1) ∘ t.2.2.2.1) :=
    Measurable.of_eval fun _ => hg.comp (hw.prodMk measurable_snd.snd.snd.fst.eval)
  exact measurable_pick_of hz measurable_fst measurable_snd.fst hy measurable_snd.snd.snd.snd

omit [IsMarkovKernel D] in
theorem auxiliary_law (m : ℕ) (hz : Measurable z)
    (hd : Measurable (Function.uncurry d)) (hl : ∀ x, ρ.map (d x) = D x)
    (hg : Measurable (Function.uncurry g)) (hk : ∀ w, ν.map (g w) = Q w)
    (a : ℝ) (x : X) (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) :
    (∫ e, f (auxiliary m z d g a x e) ∂ρ.prod (blockLaw ν m)) = step D Q m z a f x := by
  have hm : Measurable (auxiliary m z d g a x) :=
    (measurable_auxiliary m hz hd hg).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun e => f (auxiliary m z d g a x e)) (ρ.prod (blockLaw ν m)) :=
    .of_bound (hf.comp hm).aestronglyMeasurable B (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]; exact hb _)
  have hc : Measurable (fun w => op (Q w) m z a f x) :=
    (measurable_conditional Q m hz hf hb).comp
      ((measurable_const (a := (a,x))).prodMk measurable_id)
  rw [integral_prod _ hi,step,← hl x,integral_map hd.of_uncurry_left.aemeasurable
    hc.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  let w := d x u
  let k : X → V → X := fun _ => g w
  have H := implements_sample (g := k) (R := Kernel.const X (Q w)) m hz
    (hg.comp (measurable_const.prodMk measurable_snd)) (fun _ => hk w)
  have h := H.law a x f hf hb
  have hm' : Measurable (sample m z k a x) := H.measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [integral_map hm'.aemeasurable hf.aestronglyMeasurable] at h
  exact h

end ParticleReview.Pool
