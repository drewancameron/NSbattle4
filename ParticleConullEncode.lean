module

public import ParticleConullDraw

/-! # Encoding any target having a uniform measurable rank

An independent uniform variable given the smooth mass simulates the
conditional target law at that rank. This avoids a section of the score. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull

variable {d : ℕ} (M : Model d) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]

/-- Only a joint law of two coordinates is required of the smooth witness. -/
def HasUniform : Prop :=
  ∃ u : Point d → ℝ, Measurable u ∧
    M.prior.map (fun x => (M.mass x, u x)) = unitDraw.prod unitDraw

theorem exists_encoding (hM : HasUniform M) (π : Measure E) [IsProbabilityMeasure π]
    (z : E → ℝ) (hz : Measurable z) (hu : π.map z = unitDraw) :
    ∃ f : Point d → E, Measurable f ∧ M.prior.map f = π ∧
      ∀ᵐ x ∂M.prior, z (f x) = M.mass x := by
  obtain ⟨u,hm,hl⟩ := hM
  let := nonempty_of_isProbabilityMeasure π
  let D := condDistrib id z π
  have hD : (π.map z) ⊗ₘ D = π.map (fun y => (z y, y)) :=
    compProd_map_condDistrib hz.aemeasurable measurable_id.aemeasurable
  obtain ⟨g,hg,hd⟩ := uniform_draw D
  let f := fun x => g (M.mass x) (u x)
  have hf : Measurable f := hg.comp (M.measurable_mass.prodMk hm)
  have hj : M.prior.map (fun x => (M.mass x, f x)) = π.map (fun y => (z y, y)) := by
    have hpair : Measurable (fun p : ℝ × ℝ => (p.1, g p.1 p.2)) := measurable_fst.prodMk hg
    rw [← hD, hu, ← conditional_pair unitDraw D hg hd, ← hl,
      Measure.map_map hpair (M.measurable_mass.prodMk hm)]
    rfl
  have hpair : Measurable (fun y => (z y,y)) := hz.prodMk measurable_id
  refine ⟨f,hf,?_,?_⟩
  · have he := congrArg (fun μ : Measure (ℝ × E) => μ.map Prod.snd) hj
    simp only [Measure.map_map measurable_snd (M.measurable_mass.prodMk hf),
      Measure.map_map measurable_snd hpair] at he
    exact he.trans (Measure.map_id (μ := π))
  · apply ae_of_ae_map (M.measurable_mass.prodMk hf).aemeasurable
      (p := fun p => z p.2 = p.1)
    rw [hj]
    apply (ae_map_iff hpair.aemeasurable
      (show MeasurableSet {p : ℝ × E | z p.2 = p.1} from
        measurableSet_eq_fun (hz.comp measurable_snd) measurable_fst)).2
    exact ae_of_all _ fun _ => rfl

end ParticleReview.Conull
