module

public import ParticleGrowingCoupling
import all ParticleGrowingCoupling

/-! # Coupling by the accumulated conditional error

For each event, charge the disagreement probability at the actual cut
and selected seed in a reference history. The resulting sum depends only
on that history law, even when the joint simulator varies with pool size.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Menu Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {n : ℕ}
    {z : X → ℝ} {p : ℝ × X → ℝ}

def historyCost (ρ : Measure (History X n)) (z : X → ℝ) (p : ℝ × X → ℝ) (l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range l, ∫ P, p (input z (P k).1 (P k).2.1 (P k).2.2) ∂ρ

theorem historyCost_tendsto (ρ : Measure (History X n)) [IsProbabilityMeasure ρ]
    (hz : Measurable z) (l : ℕ) {p : ℕ → ℝ × X → ℝ}
    (hp : ∀ m, Measurable (p m)) (hb : ∀ m u, p m u ∈ Icc (0 : ℝ) 1)
    (ht : ∀ u, Tendsto (fun m => p m u) atTop (𝓝 0)) :
    Tendsto (fun m => historyCost ρ z (p m) l) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun m =>
      ∫ P, p m (input z (P k).1 (P k).2.1 (P k).2.2) ∂ρ) atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence (μ := ρ)
      (F := fun m P => p m (input z (P k).1 (P k).2.1 (P k).2.2)) (f := fun _ => (0:ℝ))
      (fun _ => 1) (fun m => ((hp m).comp
        ((measurable_input hz n).comp (measurable_pi_apply k))).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun P => ?_) (ae_of_all _ fun P => ht _)
    · simpa using hd
    rw [Real.norm_eq_abs,abs_of_nonneg (hb m _).1]
    exact (hb m _).2
  simpa only [historyCost,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.range l) fun k _ => h k

private theorem prod_le_integral {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) [IsProbabilityMeasure α] (β : Measure B) [IsProbabilityMeasure β]
    {T : Set (A × B)} (hT : MeasurableSet T) {f : A × B → ℝ} (hf : Measurable f)
    (hb : ∀ u, f u ∈ Icc (0:ℝ) 1)
    (h : ∀ a, β.real (Prod.mk a ⁻¹' T) ≤ ∫ b, f (a,b) ∂β) :
    (α.prod β).real T ≤ ∫ t, f t ∂α.prod β := by
  have hi : Integrable f (α.prod β) := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs,abs_of_nonneg (hb u).1]; exact (hb u).2)
  have hj : Integrable (T.indicator (1 : A × B → ℝ)) (α.prod β) :=
    (integrable_const (1:ℝ)).indicator hT
  rw [← integral_indicator_one hT, integral_prod _ hj, integral_prod _ hi]
  refine integral_mono hj.integral_prod_left hi.integral_prod_left fun a => ?_
  have he := h a
  rw [← integral_indicator_one (hT.preimage measurable_prodMk_left)] at he
  exact he

variable [MeasurableEq X]
    {F G : ℝ → X → Ω → X}
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem conflict_cost (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × X × Ω => G t.1 t.2.1 t.2.2))
    (n k : ℕ) (hp : Measurable p) (hb : ∀ u, p u ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ a x, μ.real {ω | F a x ω ≠ G a x ω} ≤ p (a,x)) :
    (directLaw π μ n).real {ζ | (Slice.past z F k ζ,ζ.2 k) ∈ conflict z F G univ n k} ≤
      ∫ P, p (input z (P k).1 (P k).2.1 (P k).2.2)
        ∂(directLaw π μ n).map (directHistory z F n) := by
  let P := Slice.past z F (n := n) k
  let u := fun t : Slice.Past X n k × DirectEvent Ω n =>
    input z t.1.2 t.2.1 t.2.2.1
  have hu : Measurable u :=
    (measurable_input hz n).comp (measurable_fst.snd.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have hm : MeasurableSet (conflict z F G univ n k) := by
    have ht := hu.fst.prodMk (hu.snd.prodMk measurable_snd.snd.snd)
    exact (hu MeasurableSet.univ).inter (measurableSet_eq_fun (hF.comp ht) (hG.comp ht)).compl
  have hP : Measurable P := Slice.measurable_past hz hF n k
  have hmap : Measurable (fun ζ : DirectNoise X Ω n => (Slice.past z F k ζ,ζ.2 k)) :=
    hP.prodMk measurable_snd.eval
  have hread : Measurable (fun Q : History X n => p (input z (Q k).1 (Q k).2.1 (Q k).2.2)) :=
    hp.comp ((measurable_input hz n).comp (measurable_pi_apply k))
  rw [integral_map (measurable_directHistory hz hF n).aemeasurable hread.aestronglyMeasurable]
  change (directLaw π μ n).real ((fun ζ => (Slice.past z F k ζ,ζ.2 k)) ⁻¹'
    conflict z F G univ n k) ≤ ∫ ζ, (p ∘ u) (Slice.past z F k ζ,ζ.2 k) ∂directLaw π μ n
  unfold Measure.real
  rw [← Measure.map_apply hmap hm, ← integral_map hmap.aemeasurable
    (hp.comp hu).aestronglyMeasurable, Slice.past_fresh π μ hz hF n k]
  have : IsProbabilityMeasure ((directLaw π μ n).map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  refine prod_le_integral ((directLaw π μ n).map P) (directEventLaw μ n) hm
    (hp.comp hu) (fun t => hb _) fun b => ?_
  have hB := hm.preimage (measurable_prodMk_left (x := b))
  have hpb := (hp.comp hu).comp (measurable_prodMk_left (x := b))
  refine prod_le_integral _ _ hB hpb (fun t => hb _) fun o => ?_
  refine prod_le_integral _ _ (hB.preimage (measurable_prodMk_left (x := o)))
    (hpb.comp measurable_prodMk_left) (fun t => hb _) fun i => ?_
  let v := input z b.2 o i
  change μ.real {ω | v ∈ univ ∧ F v.1 v.2 ω ≠ G v.1 v.2 ω} ≤ ∫ _ω, p v ∂μ
  rw [integral_const,probReal_univ,one_smul]
  exact (measureReal_mono fun _ h => h.2).trans (hstep v.1 v.2)

/-- Compare all labelled records through l by averaging the conditional
error over the reference law. No lower bound on the cut is required. -/
theorem disagreement_cost (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × X × Ω => G t.1 t.2.1 t.2.2))
    (n l : ℕ) (hp : Measurable p) (hb : ∀ u, p u ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ a x, μ.real {ω | F a x ω ≠ G a x ω} ≤ p (a,x)) :
    (directLaw π μ n).real {ζ | ¬ Slice.Through (directHistory z F n ζ)
      (directHistory z G n ζ) l} ≤
    historyCost ((directLaw π μ n).map (directHistory z F n)) z p l := by
  let B := fun k : ℕ => {ζ : DirectNoise X Ω n |
    (Slice.past z F k ζ,ζ.2 k) ∈ conflict z F G univ n k}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (Finset.range l) B).trans
    (Finset.sum_le_sum fun k _ => conflict_cost π μ hz hF hG n k hp hb hstep))
  intro ζ h
  by_contra hn
  apply h
  refine through_of_no_conflict ζ l (S := univ) ?_
    (fun k hk e => hn (mem_biUnion (Finset.mem_range.mpr hk) e))
  rintro ⟨k,_,hk⟩
  exact hk (mem_univ _)

/-- A single reference history law can be reused across joint simulators
with different noise spaces. -/
theorem disagreement_cost_of_identical (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × X × Ω => G t.1 t.2.1 t.2.2))
    (n l : ℕ) (hp : Measurable p) (hb : ∀ u, p u ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ a x, μ.real {ω | F a x ω ≠ G a x ω} ≤ p (a,x))
    {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} {Q : Λ → History X n}
    (he : ProbabilityTheory.IdentDistrib (directHistory z F n) Q (directLaw π μ n) ν) :
    (directLaw π μ n).real {ζ | ¬ Slice.Through (directHistory z F n ζ)
      (directHistory z G n ζ) l} ≤ historyCost (ν.map Q) z p l := by
  rw [← he.map_eq]
  exact disagreement_cost π μ hz hF hG n l hp hb hstep

end ParticleReview.Growing
