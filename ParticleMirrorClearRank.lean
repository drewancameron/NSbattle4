module

public import ParticleMirrorKernel
public import RefreshRecords
import RecordDomination
import all ConditionalBirth
import all RefreshBirth

/-! # The attempted and realized ranks on the original noise rows

At a fixed event, disintegrate into revealed history and the independent
fresh block. The attempted rank identity holds for every possible seed
label simultaneously before the uniform survivor is selected. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview
variable {d : ℕ} (M : Model d)
open NestedSampling.ProofPlan

private theorem mirrorDraw_rank (i : Fin M.T) (x : Point d) :
    ∀ᵐ e ∂M.toSamplerData.proposal.prod unitDraw,
      M.mass ((mirrorSchedule M).draw i x e) = mirrorRank (M.mass x) := by
  have h := mirrorSchedule_rank M i x
  rw [← (mirrorSchedule M).law i x] at h
  exact ae_of_ae_map (((mirrorSchedule M).measurable_draw i).of_uncurry_left.aemeasurable) h

theorem mirrorDraw_live (n k : ℕ) (i : Fin M.T) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ j : Label n,
      M.mass ((mirrorSchedule M).draw i ((mirrorSchedule M).live n ω k j)
        ((ω.2 k).2.2 i)) = mirrorRank (M.mass ((mirrorSchedule M).live n ω k j)) := by
  let D := M.toSamplerData
  let S := mirrorSchedule M
  apply ae_all_iff.mpr
  intro j
  let X := fun h : DeletionHistory D n k => S.historyLive n k h j
  have hm : Measurable X := (S.measurable_historyLive n k).eval
  have he : ∀ᵐ z ∂(pastLaw D n k).prod (freshLaw D n),
      M.mass (S.draw i (X z.1) (z.2.2 i)) = mirrorRank (M.mass (X z.1)) := by
    have h1 : Measurable (fun z : DeletionHistory D n k × Fresh D n =>
        S.draw i (X z.1) (z.2.2 i)) :=
      (S.measurable_draw i).comp ((hm.comp measurable_fst).prodMk measurable_snd.snd.eval)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (M.measurable_mass.comp h1)
      (measurable_mirrorRank.comp (M.measurable_mass.comp (hm.comp measurable_fst))))).mpr
    refine ae_of_all _ fun h => ?_
    have hp : MeasurePreserving (fun v : Fresh D n => v.2 i) (freshLaw D n)
        (D.proposal.prod unitDraw) :=
      (measurePreserving_eval (fun _ : Fin D.T => D.proposal.prod unitDraw) i).comp
        measurePreserving_snd
    exact hp.quasiMeasurePreserving.ae (mirrorDraw_rank M i (X h))
  filter_upwards [(history_fresh_preserving D n k).quasiMeasurePreserving.ae he] with ω hω
  simpa only [mem_ofPred_eq,X,S,D,RefreshSchedule.historyLive_eq] using hω

theorem mirrorBirth_rank (hT : M.T = 1) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k : ℕ,
      let S := mirrorSchedule M
      let X := S.live n ω k
      let j := victim M.toSamplerData X (ω.2 k).1
      let z := M.mass (X (j.succAbove (ω.2 k).2.1))
      M.mass (S.birth n ω (k+1)) =
        if mirrorRank z < S.currentMass n ω k then mirrorRank z else z := by
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (List.length_finRange.trans hT)
  apply ae_all_iff.mpr
  intro k
  filter_upwards [mirrorDraw_live M n k i] with ω hω
  intro S X j z
  let l := j.succAbove (ω.2 k).2.1
  have hmax : M.mass (X j) = S.currentMass n ω k := S.mass_deleted_succ n ω k
  change M.mass (S.walk (M.mass (X j)) (X l) (ω.2 k).2.2) = _
  have hdraw : M.mass (S.draw i (X l) ((ω.2 k).2.2 i)) = mirrorRank z := hω l
  simp only [RefreshSchedule.walk,hi,List.foldl_cons,List.foldl_nil,RefreshSchedule.step,
    hmax,apply_ite M.mass,hdraw]
  rfl

theorem mirrorInitial_ne_half (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ i : Label n, M.mass (ω.1 i) ≠ 1/2 := by
  have he : ∀ᵐ x ∂M.prior, M.mass x ≠ 1/2 := by
    apply ae_of_ae_map M.measurable_mass.aemeasurable (p := fun z => z ≠ 1/2)
    rw [M.map_mass]
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1/2 : ℝ)))
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_initial_label M.toSamplerData n i).quasiMeasurePreserving.ae he

end ParticleReview
