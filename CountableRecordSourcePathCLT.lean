module

public import JointRecordSourcePathCLT
import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Countable products of continuous scalar paths (G4.68) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace NestedSampling
variable {ι : Type*}

/-- Evaluation of one coordinate at each specified time, in the Euclidean space used
for the finite-dimensional Gaussian laws. -/
def productPathEvaluation {H : ℝ} {p : ℕ} (t : Fin p → ClockInterval H) (i : Fin p → ι)
    (w : ι → C(ClockInterval H, ℝ)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => w (i j) (t j)

theorem continuous_productPathEvaluation {H : ℝ} {p : ℕ} (t : Fin p → ClockInterval H)
    (i : Fin p → ι) : Continuous (productPathEvaluation t i) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j =>
    (continuous_eval_const (t j)).comp (continuous_apply (i j))

/-- Finite coordinate-time evaluations determine a Borel probability measure on
the countable product of scalar path spaces, including a singleton horizon. -/
theorem productPathLaw_ext [Countable ι] {H : ℝ} (hH : 0 ≤ H) {P Q : ProbabilityMeasure (ι → C(ClockInterval H, ℝ))}
    (h : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → ι),
      P.map (productPathEvaluation t i) = Q.map (productPathEvaluation t i)) : P = Q := by
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl, hH⟩⟩
  let τ := denseSeq (ClockInterval H)
  let R (w : ι → C(ClockInterval H, ℝ)) (j : ℕ × ι) := w j.2 (τ j.1)
  have hc : Continuous R := continuous_pi fun j =>
    (continuous_eval_const (τ j.1)).comp (continuous_apply j.2)
  have hinj : Function.Injective R := by
    intro w v he
    funext i
    apply DFunLike.coe_injective
    exact (denseRange_denseSeq _).equalizer (w i).continuous (v i).continuous <|
      funext fun k => congrFun he (k, i)
  apply Subtype.ext
  apply (hc.measurableEmbedding hinj).map_injective
  have hrestrict (I : Finset (ℕ × ι)) :
      P.toMeasure.map (fun w => I.restrict (R w)) = Q.toMeasure.map (fun w => I.restrict (R w)) := by
    let e := Fintype.equivFin I
    let t j := τ (e.symm j).val.1
    let i j := (e.symm j).val.2
    let reindex (v : EuclideanSpace ℝ (Fin (Fintype.card I))) (a : I) := v (e a)
    have hm : Measurable reindex := Measurable.of_eval fun a => (PiLp.continuous_apply 2 _ (e a)).measurable
    have he := congrArg (fun L => (L : ProbabilityMeasure _).toMeasure.map reindex) (h _ t i)
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hm (continuous_productPathEvaluation t i).measurable] at he
    simpa only [Function.comp_def, reindex, productPathEvaluation, WithLp.ofLp_toLp, t, i,
      Equiv.symm_apply_apply, Finset.restrict_def, R] using he
  have hP := ProbabilityTheory.isProjectiveLimit_map (P := P.toMeasure) hc.measurable.aemeasurable
  have hQ := ProbabilityTheory.isProjectiveLimit_map (P := Q.toMeasure) hc.measurable.aemeasurable
  exact hP.unique fun I => (hQ I).trans (hrestrict I).symm

/-- Tight countable families of continuous paths with convergent finite-dimensional laws converge
to a single path law realizing every specified marginal. -/
theorem exists_productPathLaw_of_tight_fdd [Countable ι] {H : ℝ} (hH : 0 ≤ H)
    (P : ℕ → ProbabilityMeasure (ι → C(ClockInterval H, ℝ)))
    (htight : IsTightMeasureSet (range fun n => (P n).toMeasure))
    (L : (p : ℕ) → (Fin p → ClockInterval H) → (Fin p → ι) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)))
    (hfdd : ∀ p t i, Tendsto (fun n => (P n).map (productPathEvaluation t i)) atTop (𝓝 (L p t i))) :
    ∃ Q : ProbabilityMeasure (ι → C(ClockInterval H, ℝ)), Tendsto P atTop (𝓝 Q) ∧
      ∀ p t i, Q.map (productPathEvaluation t i) = L p t i := by
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply htight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  have marg (row : ℕ → ℕ) (hr : Tendsto row atTop atTop) (Q)
      (hlim : Tendsto (P ∘ row) atTop (𝓝 Q)) (p t i) : Q.map (productPathEvaluation t i) = L p t i :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_productPathEvaluation t i)) ((hfdd p t i).comp hr)
  obtain ⟨Q, -, s, hs, hlim⟩ := hc.tendsto_subseq (x := P) (fun n => subset_closure (mem_range_self n))
  refine ⟨Q, ?_, marg s hs.tendsto_atTop Q hlim⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro row hr
  obtain ⟨V, -, sub, hsub, hv⟩ := hc.tendsto_subseq (x := P ∘ row)
    (fun n => subset_closure (mem_range_self (row n)))
  have he : V = Q := productPathLaw_ext hH fun p t i =>
    (marg (row ∘ sub) (hr.comp hsub.tendsto_atTop) V hv p t i).trans
      (marg s hs.tendsto_atTop Q hlim p t i).symm
  exact ⟨sub, he ▸ hv⟩

open ProbabilityTheory

/-- The countable-product conclusion following G4.68. Each entry has the uniform
topology in time. Across the prescribed list the topology is the product topology,
and the bounded test envelope may depend on the coordinate. -/
theorem recordSourcePath_countable_clt [Countable ι] {d l : ℕ} (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {H : ℝ} (hH : 0 ≤ H) (k : ι → RecordSourceKind) (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (hspan : ∀ i, k i = .record → f i ∈ physicalWordSpan M F) :
    ∃ Q : ProbabilityMeasure (ι → C(ClockInterval H, ℝ)),
      TendstoInDistribution (fun n ω i =>
        recordSourcePath M n hH (k i) (hf i) (bf i) ω) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → ι),
        (Q.map (productPathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (recordSourceCovMatrix M (k ∘ i) t (f ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → ι) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (recordSourceCovMatrix M (k ∘ i) t (f ∘ i)), inferInstance⟩
  let μ := runLaw M.toSamplerData
  let X n (ω : Noise M.toSamplerData n) i := recordSourcePath M n hH (k i) (hf i) (bf i) ω
  have hm (n i) : Measurable (fun ω => X n ω i) :=
    measurable_recordSourcePath M n hH (k i) (hf i) (bf i)
  have hX n : Measurable (X n) := Measurable.of_eval (hm n)
  let P (n : ℕ) : ProbabilityMeasure (ι → C(ClockInterval H, ℝ)) := ⟨(μ n).map (X n), inferInstance⟩
  have ht : IsTightMeasureSet (range fun n => (P n).toMeasure) :=
    isTightMeasureSet_map_coordinates μ X hm
      (fun i => isTightMeasureSet_recordSourcePath M hH (k i) (hf i) (bf i))
  have hd (p t i) : Tendsto (fun n => (P n).map (productPathEvaluation t i)) atTop (𝓝 (L p t i)) := by
    have he (n) : (P n).map (productPathEvaluation t i) =
        (⟨(μ n).map (fun ω => WithLp.toLp 2 (fun j => X n ω (i j) (t j))), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) := by
      apply Subtype.ext
      exact Measure.map_map (continuous_productPathEvaluation t i).measurable (hX n)
    simp_rw [he]
    have hfdd : TendstoInDistribution (E := EuclideanSpace ℝ (Fin p))
        (fun n ω => WithLp.toLp 2 (fun j => X n ω (i j) (t j))) atTop id μ (L p t i).toMeasure := by
      simp only [X,recordSourcePath_apply]
      exact recordSourceValue_vector_clt M hF bF i₁ h₁ hH
        (k ∘ i) t (f ∘ i) (fun j => hf (i j)) (fun j => bf (i j)) (fun j => hspan (i j))
    have h := hfdd.tendsto
    have hid : (⟨(L p t i).toMeasure.map id, inferInstance⟩ : ProbabilityMeasure _) = L p t i :=
      Subtype.ext Measure.map_id
    rwa [hid] at h
  obtain ⟨Q,hQ,he⟩ := exists_productPathLaw_of_tight_fdd hH P ht L hd
  refine ⟨Q, ⟨fun n => (hX n).aemeasurable, aemeasurable_id, ?_⟩,
    fun p t i => congrArg Subtype.val (he p t i)⟩
  have hid : (⟨Q.toMeasure.map id, inferInstance⟩ : ProbabilityMeasure _) = Q := Subtype.ext Measure.map_id
  rw [hid]
  exact hQ

end NestedSampling
