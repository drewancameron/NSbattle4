module

public import ParticlePoolDraw
public import ParticlePoolRepresentation

/-! # A direct pool from independent candidate noise and a selection uniform

All candidates are generated from the same seed. The final independent
uniform chooses an eligible index, counting the seed even on the boundary.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {R : Kernel X X} [IsMarkovKernel R] {z : X → ℝ} {μ : Measure Ω}
    {g : X → Ω → X} {m : ℕ}

abbrev Block (Ω : Type) (m : ℕ) := (Fin m → Ω) × ℝ

def blockLaw (μ : Measure Ω) (m : ℕ) : Measure (Block Ω m) :=
  (Measure.pi fun _ : Fin m => μ).prod unitDraw

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (blockLaw μ m) := by unfold blockLaw; infer_instance

def sample (m : ℕ) (z : X → ℝ) (g : X → Ω → X) (a : ℝ) (x : X) (w : Block Ω m) : X :=
  pick z a x (g x ∘ w.1) w.2

theorem measurable_sample (m : ℕ) (hz : Measurable z) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t : ℝ × X × Block Ω m => sample m z g t.1 t.2.1 t.2.2) := by
  have hy : Measurable (fun t : ℝ × X × Block Ω m => g t.2.1 ∘ t.2.2.1) :=
    Measurable.of_eval fun _ => hg.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst.eval)
  exact measurable_pick_of hz measurable_fst measurable_snd.fst hy measurable_snd.snd.snd

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem sample_boundary {a : ℝ} {x : X} (hx : z x = a) (w : Block Ω m) :
    sample m z g a x w = x ∨ z (sample m z g a x w) < z x := by
  rcases pick_eq z a x (g x ∘ w.1) w.2 with h | ⟨i,hi,he⟩
  · exact .inl h
  · right
    unfold sample
    rwa [he,hx]

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem sample_agree {a b : ℝ} (hab : a ≤ b) (x : X) (w : Block Ω m)
    (hn : ∀ i, ¬ (a ≤ z (g x (w.1 i)) ∧ z (g x (w.1 i)) < b)) :
    sample m z g a x w = sample m z g b x w :=
  pick_congr (z := z) (y := g x ∘ w.1) (fun i => ⟨fun h => h.trans_le hab,
    fun h => lt_of_not_ge fun h' => hn i ⟨h',h⟩⟩) x w.2

variable [IsProbabilityMeasure μ]

theorem implements_sample (m : ℕ) (hz : Measurable z) (hg : Measurable (Function.uncurry g))
    (hl : ∀ x, μ.map (g x) = R x) :
    Implements R m z (blockLaw μ m) (sample m z g) := by
  refine ⟨measurable_sample m hz hg,fun a x f hf B hb => ?_⟩
  let P := fun w : Block X m => pick z a x w.1 w.2
  have hm : Measurable P := measurable_pick_of hz measurable_const measurable_const
    measurable_fst measurable_snd
  have hgx : Measurable (g x) := hg.of_uncurry_left
  have hd : MeasurePreserving (fun w : Fin m → Ω => g x ∘ w)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => R x) := by
    refine ⟨Measurable.of_eval fun _ => hgx.comp (measurable_pi_apply _), ?_⟩
    rw [← hl]
    exact Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ => g x)
      (fun _ => hgx.aemeasurable)
  have he := hd.prod (MeasurePreserving.id unitDraw)
  change (∫ y, f y ∂(blockLaw μ m).map (P ∘ Prod.map (fun w => g x ∘ w) id)) = _
  rw [blockLaw,← Measure.map_map hm he.measurable,he.map_eq,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hi : Integrable (fun w => f (P w)) (blockLaw (R x) m) :=
    .of_bound (hf.comp hm).aestronglyMeasurable B (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hb _)
  rw [integral_prod _ hi]
  exact integral_pick_pool (R x) m z a f x

end ParticleReview.Pool
