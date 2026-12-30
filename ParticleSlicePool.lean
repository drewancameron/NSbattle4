module

public import ParticlePoolSampling

/-! # Positive births and invariant sets for the full-prior finite pool

At cuts above the positive mass, all positive candidates pass almost
surely. Each receives at least one vote out of m + 1. The seed remains
eligible and need not itself be positive.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Slice
open Pool

variable {X : Type} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    (m : ℕ) {z L : X → ℝ} {q : ℝ}

theorem pool_drift (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (hq : 0 < q) (hq1 : q ≤ 1)
    (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q) {a : ℝ} (ha : q ≤ a) (x : X) :
    (m:ℝ) * q / (m+1) ≤ ∫ y, if 0 < L y then (1:ℝ) else 0
      ∂(blockLaw π m).map (sample m z (fun _ => id) a x) := by
  let f (y : X) := if 0 < L y then (1:ℝ) else 0
  let g (y : X) := if z y < a then f y else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const hL) measurable_const measurable_const
  have hb (y : X) : |f y| ≤ 1 := by unfold f; split <;> simp
  have h0 (y : X) : 0 ≤ f y := ite_nonneg zero_le_one le_rfl
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hg : Integrable g π := hi.indicator (measurableSet_lt hz measurable_const)
  have he : (∫ y, g y ∂π) = q := by
    calc
      _ = ∫ y, {u | z u < q}.indicator (1 : X → ℝ) y ∂π := by
        apply integral_congr_ae
        filter_upwards [hs] with y hy
        by_cases h : z y < q
        · simp [g,f,hy,h,h.trans_le ha,Set.indicator]
        · simp [g,f,hy,h,Set.indicator]
      _ = q := by
        rw [integral_indicator_one (measurableSet_lt hz measurable_const)]
        change (π (z ⁻¹' Iio q)).toReal = q
        rw [← Measure.map_apply hz measurableSet_Iio, hu, Mix.coin_true ⟨q,hq.le,hq1⟩,
          ENNReal.toReal_ofReal hq.le]
  have hl := implements_sample (μ := π) (R := Kernel.const X π) (g := fun _ => id) m hz
    measurable_snd (fun _ => Measure.map_id)
  refine le_trans ?_ (hl.law a x f hf hb).symm.le
  change _ ≤ op π m z a f x
  have hmp (i : Fin m) := measurePreserving_eval (fun _ : Fin m => π) i
  have hgi (i : Fin m) : Integrable (fun y : Fin m → X => g (y i)) (Measure.pi fun _ => π) :=
    ((hmp i).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hge (i : Fin m) :
      (∫ y : Fin m → X, g (y i) ∂Measure.pi fun _ => π) = q := by
    refine Eq.trans ?_ he
    conv_rhs => rw [← (hmp i).map_eq]
    rw [integral_map (hmp i).measurable.aemeasurable
      (by rw [(hmp i).map_eq]; exact hg.aestronglyMeasurable)]
  calc
    _ = ∫ y : Fin m → X, (∑ i, g (y i)) / ((m:ℝ)+1) ∂Measure.pi fun _ => π := by
      rw [integral_div, integral_finsetSum _ fun i _ => hgi i]
      simp [hge]
    _ ≤ _ := by
      refine integral_mono ((integrable_finsetSum _ fun i _ => hgi i).div_const _)
        (integrable_avg π m hz hf hb a x) fun y => ?_
      have hd : (1:ℝ) + (∑ i, if z (y i) < a then (1:ℝ) else 0) ≤ m + 1 := by
        have h : (∑ i, if z (y i) < a then (1:ℝ) else 0) ≤ ∑ _ : Fin m, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => by split <;> simp
        simpa [add_comm] using add_le_add_right h 1
      have hn : 0 ≤ ∑ i, g (y i) :=
        Finset.sum_nonneg fun i _ => ite_nonneg (h0 _) le_rfl
      exact (div_le_div_of_nonneg_left hn (denom_pos z a y) hd).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (h0 x)) (denom_pos z a y).le)

theorem pool_invariant (hz : Measurable z) {S : Set X} (hm : MeasurableSet S)
    (hs : ∀ᵐ y ∂π, y ∈ S) (a : ℝ) {x : X} (hx : x ∈ S) :
    ∀ᵐ y ∂(blockLaw π m).map (sample m z (fun _ => id) a x), y ∈ S := by
  have hf : Measurable (sample m z (fun _ : X => id) a x) :=
    (measurable_sample (g := fun _ => id) m hz measurable_snd).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (ae_map_iff hf.aemeasurable (p := fun y => y ∈ S) hm).mpr ?_
  have hall : ∀ᵐ w ∂blockLaw π m, ∀ i, w.1 i ∈ S := by
    apply ae_all_iff.mpr
    intro i
    have hi : MeasurePreserving (fun w : Block X m => w.1 i) (blockLaw π m) π :=
      (measurePreserving_eval (fun _ : Fin m => π) i).comp measurePreserving_fst
    exact hi.quasiMeasurePreserving.ae hs
  filter_upwards [hall] with w hw
  change pick z a x w.1 w.2 ∈ S
  rcases pick_eq z a x w.1 w.2 with he | ⟨i,_,he⟩
  · exact he.symm ▸ hx
  · exact he.symm ▸ hw i

end ParticleReview.Slice
