module

public import ParticlePlateauRank

/-! # A presentation for a supplied finite-state simulator

A section sends each proposed pair to one smooth point of the same rank.
Encoding that point recovers both coordinates, so this construction leaves
the specified draw function unchanged at every seed. The section need not
preserve the smooth prior. Reversibility is obtained separately for a
reference realization with the same target kernels. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Plateau.Weights

variable {m d : ℕ} (w : Weights m) (M : Model d)

/-- Any jointly measurable implementation with the prescribed attempted
laws fits the target row recursion, including the strict rejection rule. -/
theorem exists_simulator (T : Fin M.T → w.Transition)
    (D : Fin M.T → Fin m × U → Point d × ℝ → Fin m × U)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hlaw : ∀ i x, (M.toSamplerData.proposal.prod unitDraw).map (D i x) = (T i).kernel x) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S (Fin m × U)),
      P.encode = w.decode ∘ M.mass ∧
      P.Realizes w.prior w.comparison (fun i => (T i).kernel) ∧ P.draw = D := by
  obtain ⟨s,hs,hsection⟩ := exists_massSection M
  let f := w.decode ∘ M.mass
  let g := s ∘ w.rank
  have hf : Measurable f := w.measurable_decode.comp M.measurable_mass
  have hg : Measurable g := hs.comp w.measurable_rank
  have hfg (x : Fin m × U) : f (g x) = x := by
    simp only [f, g, Function.comp_apply, hsection _ (w.rank_mem x), w.decode_rank]
  let S : RefreshSchedule M := {
    kernel := fun i => ((T i).kernel.map g).comap f hf
    markov := fun i => by
      have := Kernel.IsMarkovKernel.map (T i).kernel hg
      infer_instance
    draw := fun i x => g ∘ D i (f x)
    measurable_draw := fun i =>
      hg.comp ((hD i).comp ((hf.comp measurable_fst).prodMk measurable_snd))
    law := fun i x => by
      rw [← Measure.map_map hg (hD i).of_uncurry_left, hlaw,
        Kernel.comap_apply, Kernel.map_apply _ hg] }
  let P : RankPresentation S (Fin m × U) := {
    encode := f
    measurable_encode := hf
    likelihood := w.comparison
    measurable_likelihood := w.measurable_comparison
    nonneg := w.comparison_nonneg
    order := fun x y => by
      simp only [comparison, f, Function.comp_apply, w.rank_encode, sub_lt_sub_iff_left]
    draw := D
    measurable_draw := hD
    intertwine := fun i x e => (hfg (D i (f x) e)).symm }
  refine ⟨S, P, rfl, ⟨?_, rfl, hlaw⟩, rfl⟩
  change M.prior.map (w.decode ∘ M.mass) = _
  rw [← Measure.map_map w.measurable_decode M.measurable_mass, M.map_mass, w.map_decode]

end ParticleReview.Plateau.Weights
