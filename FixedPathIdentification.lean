module

public import RecordCutFiniteCLT
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Identifying finite vectors of continuous paths from their terminal laws (G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace NestedSampling

/-- Evaluation of one coordinate at each specified time, in the Euclidean space used
for the finite-dimensional Gaussian laws. -/
def pathEvaluation {H : ℝ} {m p : ℕ} (t : Fin p → ClockInterval H) (i : Fin p → Fin m)
    (w : LimitPaths H (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => w (t j) (i j)

theorem continuous_pathEvaluation {H : ℝ} {m p : ℕ} (t : Fin p → ClockInterval H)
    (i : Fin p → Fin m) : Continuous (pathEvaluation t i) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j =>
    (continuous_apply (i j)).comp (continuous_eval_const (t j))

/-- Finite coordinate-time evaluations determine a Borel probability measure on
the space of continuous vector paths, including a singleton horizon. -/
theorem fixedPathLaw_ext {H : ℝ} (hH : 0 ≤ H) {m : ℕ} {P Q : ProbabilityMeasure (LimitPaths H (Fin m))}
    (h : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin m),
      P.map (pathEvaluation t i) = Q.map (pathEvaluation t i)) : P = Q := by
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl, hH⟩⟩
  let τ := denseSeq (ClockInterval H)
  let R (w : LimitPaths H (Fin m)) (j : ℕ × Fin m) := w (τ j.1) j.2
  have hc : Continuous R := continuous_pi fun j =>
    (continuous_apply j.2).comp (continuous_eval_const (τ j.1))
  have hinj : Function.Injective R := by
    intro w v he
    apply DFunLike.coe_injective
    exact (denseRange_denseSeq _).equalizer w.continuous v.continuous <|
      funext fun k => funext fun i => congrFun he (k, i)
  apply Subtype.ext
  apply (hc.measurableEmbedding hinj).map_injective
  have hrestrict (I : Finset (ℕ × Fin m)) :
      P.toMeasure.map (fun w => I.restrict (R w)) = Q.toMeasure.map (fun w => I.restrict (R w)) := by
    let e := Fintype.equivFin I
    let t j := τ (e.symm j).val.1
    let i j := (e.symm j).val.2
    let reindex (v : EuclideanSpace ℝ (Fin (Fintype.card I))) (a : I) := v (e a)
    have hm : Measurable reindex := Measurable.of_eval fun a => (PiLp.continuous_apply 2 _ (e a)).measurable
    have he := congrArg (fun L => (L : ProbabilityMeasure _).toMeasure.map reindex) (h _ t i)
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hm (continuous_pathEvaluation t i).measurable] at he
    simpa only [Function.comp_def, reindex, pathEvaluation, WithLp.ofLp_toLp, t, i,
      Equiv.symm_apply_apply, Finset.restrict_def, R] using he
  have hP := ProbabilityTheory.isProjectiveLimit_map (P := P.toMeasure) hc.measurable.aemeasurable
  have hQ := ProbabilityTheory.isProjectiveLimit_map (P := Q.toMeasure) hc.measurable.aemeasurable
  exact hP.unique fun I => (hQ I).trans (hrestrict I).symm

/-- Tight continuous vector paths with convergent finite-dimensional laws converge
to a single path law realizing every specified marginal. -/
theorem exists_fixedPathLaw_of_tight_fdd {H : ℝ} (hH : 0 ≤ H) {m : ℕ}
    (P : ℕ → ProbabilityMeasure (LimitPaths H (Fin m)))
    (htight : IsTightMeasureSet (range fun n => (P n).toMeasure))
    (L : (p : ℕ) → (Fin p → ClockInterval H) → (Fin p → Fin m) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hfdd : ∀ p t i, Tendsto (fun n => (P n).map (pathEvaluation t i)) atTop (𝓝 (L p t i))) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin m)), Tendsto P atTop (𝓝 Q) ∧
      ∀ p t i, Q.map (pathEvaluation t i) = L p t i := by
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply htight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  have marg (row : ℕ → ℕ) (hr : Tendsto row atTop atTop) (Q)
      (hlim : Tendsto (P ∘ row) atTop (𝓝 Q)) (p t i) : Q.map (pathEvaluation t i) = L p t i :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_pathEvaluation t i)) ((hfdd p t i).comp hr)
  obtain ⟨Q, -, s, hs, hlim⟩ := hc.tendsto_subseq (x := P) (fun n => subset_closure (mem_range_self n))
  refine ⟨Q, ?_, marg s hs.tendsto_atTop Q hlim⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro row hr
  obtain ⟨V, -, sub, hsub, hv⟩ := hc.tendsto_subseq (x := P ∘ row)
    (fun n => subset_closure (mem_range_self (row n)))
  have he : V = Q := fixedPathLaw_ext hH fun p t i =>
    (marg (row ∘ sub) (hr.comp hsub.tendsto_atTop) V hv p t i).trans
      (marg s hs.tendsto_atTop Q hlim p t i).symm
  exact ⟨sub, he ▸ hv⟩

end NestedSampling
