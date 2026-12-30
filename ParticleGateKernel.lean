module

public import ParticleMixDraw

/-! # Reversible thinning of a physical proposal

A fresh independent uniform is tested against a measurable function of
both endpoints. Rejection keeps the entire seed. The accepted flux is
the original proposal flux weighted by this function, including on the
diagonal. Gate.flux in ParticleGateBalance identifies the remaining
flux on the diagonal. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Gate
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
  (p : E → E → Mix.Weight) (hp : Measurable (Function.uncurry p))

include hp in
theorem measurable_trial (x : E) :
    Measurable (fun w : ℝ × E => if w.1 < (p x w.2 : ℝ) then w.2 else x) :=
  Measurable.ite (measurableSet_lt measurable_fst
    (measurable_subtype_coe.comp (hp.of_uncurry_left.comp measurable_snd)))
    measurable_snd measurable_const

def kernel : Kernel E E where
  toFun x := (unitDraw.prod (K x)).map (fun w : ℝ × E =>
    if w.1 < (p x w.2 : ℝ) then w.2 else x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm : Measurable (fun w : E × ℝ × E =>
        if w.2.1 < (p w.1 w.2.2 : ℝ) then w.2.2 else w.1) :=
      Measurable.ite (measurableSet_lt measurable_snd.fst
        (measurable_subtype_coe.comp (hp.comp (measurable_fst.prodMk measurable_snd.snd))))
        measurable_snd.snd measurable_fst
    have h := Kernel.measurable_kernel_prodMk_left
      (κ := Kernel.const E unitDraw ×ₖ K) (hm hs)
    simp only [Kernel.prod_apply, Kernel.const_apply] at h
    simp only [Measure.map_apply (measurable_trial p hp _) hs]
    exact h

theorem kernel_apply (x : E) :
    kernel K p hp x = (unitDraw.prod (K x)).map
      (fun w : ℝ × E => if w.1 < (p x w.2 : ℝ) then w.2 else x) := rfl

instance markov : IsMarkovKernel (kernel K p hp) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [kernel_apply, Measure.map_apply (measurable_trial p hp x) MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem kernel_le (x : E) : kernel K p hp x ≤ K x + Measure.dirac x := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.add_apply,Measure.dirac_apply' _ hs]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,Pi.one_apply]
    exact prob_le_one.trans (le_add_self)
  rw [indicator_of_notMem hx,add_zero,kernel_apply,
    Measure.map_apply (measurable_trial p hp x) hs]
  refine (measure_mono (t := (univ : Set ℝ) ×ˢ s) ?_).trans ?_
  · intro w hw
    refine ⟨mem_univ _,?_⟩
    rw [mem_preimage] at hw
    split at hw
    · exact hw
    · contradiction
  · rw [Measure.prod_prod,measure_univ,one_mul]

end ParticleReview.Gate
