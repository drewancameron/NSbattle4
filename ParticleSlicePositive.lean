module

public import ParticleSliceFresh

/-! # Almost sure invariants of the labelled cloud

The event noise is independent of the cloud before the event. Thus the
exceptional set of birth draws may depend on the current cut and seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Slice
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X}

private theorem valid_event (hz : Measurable z) {S : Set X} (hS : MeasurableSet S)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hpos : ∀ v x, v ∈ S → x ∈ S → z x ≤ z v → ∀ᵐ y ∂μ.map (F (z v) x), y ∈ S)
    {n : ℕ} (k : ℕ) (Y : Label n → X) (hY : ∀ j, Y j ∈ S) (i : Label n) :
    ∀ᵐ e ∂directEventLaw μ n, (directUpdate z F k Y e).1 i ∈ S := by
  have hm : MeasurableSet {e | (directUpdate z F k Y e).1 i ∈ S} :=
    (measurable_directUpdate hz hF n k).of_uncurry_left.fst.eval hS
  unfold directEventLaw
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun o => ?_)
  refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm)).mpr
    (ae_of_all _ fun j => ?_)
  let v := victimRank z Y o
  let x := Y (v.succAbove j)
  let a := cut z Y o
  have hx : z x ≤ a := le_cut z Y o _
  have hf : Measurable (F a x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  filter_upwards [ae_of_ae_map hf.aemeasurable (hpos (Y v) x (hY v) (hY _) hx)] with u hu
  change Function.update Y v (F a x u) i ∈ S
  rw [Function.update_apply]
  split
  · exact hu
  · exact hY i

theorem valid_cloud (hz : Measurable z) {S : Set X} (hS : MeasurableSet S)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hinit : ∀ᵐ x ∂π, x ∈ S)
    (hpos : ∀ v x, v ∈ S → x ∈ S → z x ≤ z v → ∀ᵐ y ∂μ.map (F (z v) x), y ∈ S)
    (n k : ℕ) :
    ∀ᵐ ζ ∂directLaw π μ n, ∀ i, (directHistory z F n ζ k).1 i ∈ S := by
  induction k with
  | zero =>
    apply ae_all_iff.mpr
    intro i
    have h : MeasurePreserving (fun ζ : DirectNoise X Ω n => ζ.1 i)
        (directLaw π μ n) π :=
      (measurePreserving_eval (fun _ : Label n => π) i).comp measurePreserving_fst
    exact h.quasiMeasurePreserving.ae hinit
  | succ k ih =>
    let T := (Fin k → (Label n → X) × OrderCode n × Fin (n+1)) × (Label n → X)
    have hp := measurable_past hz hF n k
    have ht : ∀ᵐ t ∂(directLaw π μ n).map (past z F k), ∀ j, t.2 j ∈ S := by
      refine (ae_map_iff hp.aemeasurable ?_).mpr ih
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurable_snd.eval hS
    apply ae_all_iff.mpr
    intro i
    let P (t : T × DirectEvent Ω n) := (directUpdate z F k t.1.2 t.2).1 i ∈ S
    have hm : MeasurableSet {t | P t} :=
      ((measurable_directUpdate hz hF n k).comp
        (measurable_fst.snd.prodMk measurable_snd)).fst.eval hS
    have hf : Measurable (fun ζ : DirectNoise X Ω n => (past z F k ζ, ζ.2 k)) :=
      hp.prodMk measurable_snd.eval
    refine ae_of_ae_map (p := P) hf.aemeasurable ?_
    rw [past_fresh π μ hz hF n k, Measure.ae_prod_iff_ae_ae hm]
    exact ht.mono fun t h => valid_event μ hz hS hF hpos k t.2 h i

end ParticleReview.Slice
