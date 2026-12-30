module

public import ParticleGateKernel
import all RefreshBalance

/-! # Balance for a pairwise acceptance probability

The new joint flux is the old flux restricted by the gate plus the mass
of rejected proposals on the diagonal. The symmetry hypothesis concerns
the gate before the rank cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Gate
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
    (p : E → E → Mix.Weight) (hp : Measurable (Function.uncurry p))

/-- Exact attempted destination probabilities, at every starting state. -/
theorem kernel_apply_set (x : E) {s : Set E} (hs : MeasurableSet s) :
    kernel K p hp x s = (∫⁻ y in s, ENNReal.ofReal (p x y : ℝ) ∂K x) +
      s.indicator (fun z => ∫⁻ y, ENNReal.ofReal (1 - (p z y : ℝ)) ∂K z) x := by
  let f := fun w : ℝ × E => if w.1 < (p x w.2 : ℝ) then w.2 else x
  have hf : Measurable f := measurable_trial p hp x
  have hm : Measurable (fun y => ENNReal.ofReal (p x y : ℝ)) :=
    (measurable_subtype_coe.comp hp.of_uncurry_left).ennreal_ofReal
  rw [kernel_apply, Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs),
    ← lintegral_indicator hs]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, ← lintegral_add_left (hm.indicator hs)]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ s
    · have he : (fun t => (t,y)) ⁻¹' (f ⁻¹' s) = univ := by
        ext t
        simp only [mem_preimage,mem_univ,iff_true,f]
        split <;> assumption
      rw [he,measure_univ,indicator_of_mem hy,
        ← ENNReal.ofReal_add (p x y).2.1 (sub_nonneg.mpr (p x y).2.2),
        add_sub_cancel, ENNReal.ofReal_one]
    · have he : (fun t => (t,y)) ⁻¹' (f ⁻¹' s) = (Iio (p x y : ℝ))ᶜ := by
        ext t
        simp only [mem_preimage,mem_compl_iff,mem_Iio,f]
        split <;> simp_all only [not_true_eq_false,not_false_eq_true]
      rw [he,Mix.coin_false,indicator_of_notMem hy,zero_add]
  · rw [indicator_of_notMem hx,add_zero]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ s
    · have he : (fun t => (t,y)) ⁻¹' (f ⁻¹' s) = Iio (p x y : ℝ) := by
        ext t
        simp only [mem_preimage,mem_Iio,f]
        split <;> simp_all only
      rw [he,Mix.coin_true,indicator_of_mem hy]
    · have he : (fun t => (t,y)) ⁻¹' (f ⁻¹' s) = ∅ := by
        ext t
        simp only [mem_preimage,notMem_empty,iff_false,f]
        split <;> assumption
      rw [he,measure_empty,indicator_of_notMem hy]

variable {π : Measure E} [IsFiniteMeasure π]

theorem flux {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ x in A, kernel K p hp x B ∂π) =
      (∫⁻ q in A ×ˢ B, ENNReal.ofReal (p q.1 q.2 : ℝ) ∂π ⊗ₘ K) +
      ∫⁻ x in B ∩ A, ∫⁻ y, ENNReal.ofReal (1 - (p x y : ℝ)) ∂K x ∂π := by
  have hm : Measurable (Function.uncurry (fun x y => ENNReal.ofReal (p x y : ℝ))) :=
    (measurable_subtype_coe.comp hp).ennreal_ofReal
  simp_rw [kernel_apply_set K p hp _ hB]
  rw [lintegral_add_left (hm.setLIntegral_kernel_prod_right hB),
    setLIntegral_indicator hB]
  congr 1
  exact (Measure.setLIntegral_compProd hm hA hB).symm

theorem reversible (hK : K.IsReversible π) (hs : ∀ x y, p x y = p y x) :
    (kernel K p hp).IsReversible π := by
  intro A B hA hB
  rw [flux K p hp hA hB, flux K p hp hB hA, inter_comm B A]
  congr 1
  have hm : Measurable (fun q : E × E => ENNReal.ofReal (p q.1 q.2 : ℝ)) :=
    (measurable_subtype_coe.comp hp).ennreal_ofReal
  have he := setLIntegral_map (μ := π ⊗ₘ K) (hA.prod hB) hm measurable_swap
  have hpre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext; exact and_comm
  rw [reversible_swap hK,hpre] at he
  exact he.trans (lintegral_congr fun q => by rw [Prod.fst_swap,Prod.snd_swap, hs q.2 q.1])

end ParticleReview.Gate
