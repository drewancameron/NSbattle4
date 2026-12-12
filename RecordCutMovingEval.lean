module

public import RecordCutSupMoments
public import RecordCutPolygonCLT

/-! # Evaluation along converging deterministic time tuples for the moment limits in G5.67–68 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d m l a k : ℕ} {H : ℝ}

/-- Append a convergent deterministic time tuple to weakly converging variables on varying rows. -/
theorem pair_deterministic_rows {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
    {V S : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {X : (n : ℕ) → Ω n → V} {Z : A → V} {t : ℕ → S} {u : S}
    (hX : TendstoInDistribution X atTop Z P Q) (hm : ∀ n, Measurable (X n))
    (ht : Tendsto t atTop (𝓝 u)) :
    TendstoInDistribution (fun n ω => (X n ω, t n)) atTop (fun w => (Z w,u)) P Q := by
  have h := hX.continuous_comp (g := fun x => (x,u)) (continuous_id.prodMk continuous_const)
  apply tendstoInDistribution_of_row_perturbation h (fun n => (hm n).prodMk measurable_const)
    (fun n => (hm n).prodMk measurable_const)
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [(Metric.tendsto_nhds.mp ht ε hε)] with n hn
  simp [Prod.mk_sub_mk,Prod.norm_mk,← dist_eq_norm,hn.not_ge]

/-- Every deterministic tuple may move along the chosen row subsequence.
Coordinates may repeat and the limiting tuple can contain either endpoint. -/
theorem recordCut_moving_product_clt (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
      recordCutPolygonPath M F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (c : Fin k → Fin a)
    (t : ℕ → Fin k → ClockInterval H) (u : Fin k → ClockInterval H) (ht : Tendsto t atTop (𝓝 u)) :
    let W := fun n (ω : Noise M.toSamplerData n) s j => fluctuation M F n ω s (recordCutCoord (i j))
    let V := fun n (ω : Noise M.toSamplerData n) s j =>
      polygon H (n+2) (fluctuation M F n ω) s (recordCutCoord (i j))
    let P := fun n => runLaw M.toSamplerData (φ n)
    let L := fun w : LimitPaths H (Fin a) => coordinateProduct u c (pathValue w)
    TendstoInDistribution (fun n ω => coordinateProduct (t n) c (W (φ n) ω)) atTop L P Q.toMeasure ∧
    TendstoInDistribution (fun n ω => coordinateProduct (t n) c (V (φ n) ω)) atTop L P Q.toMeasure := by
  intro W V P L
  let X n (ω : Noise M.toSamplerData (φ n)) :=
    ContinuousMap.pi (fun j => recordCutPolygonPath M F (φ n) H (i j) ω)
  have hx : TendstoInDistribution X atTop id P Q.toMeasure :=
    ⟨fun n => hQ.forall_aemeasurable (φ n), hQ.aemeasurable_limit, hQ.tendsto.comp hφ.tendsto_atTop⟩
  have hm (n) : Measurable (X n) := ContinuousMap.measurable_iff_eval.mpr fun s =>
    Measurable.of_eval fun j => ContinuousMap.measurable_iff_eval.mp
      (measurable_recordCutPolygonPath M F (φ n) H (i j)) s
  let f (z : LimitPaths H (Fin a) × (Fin k → ℝ)) := fun j =>
    z.1 (projIcc 0 H hH (z.2 j)) (c j)
  have hf : Continuous f := continuous_pi fun j => (continuous_apply (c j)).comp
    (continuous_eval.comp (continuous_fst.prodMk ((show Continuous (projIcc 0 H hH) from continuous_projIcc).comp
      ((continuous_apply j).comp continuous_snd))))
  have ht' : Tendsto (fun n j => (t n j : ℝ)) atTop (𝓝 (fun j => (u j : ℝ))) :=
    tendsto_pi_nhds.mpr fun j => continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp ht j)
  let A := fun n (ω : Noise M.toSamplerData (φ n)) j => W (φ n) ω (t n j) (c j)
  let B := fun n (ω : Noise M.toSamplerData (φ n)) j => V (φ n) ω (t n j) (c j)
  let Z := fun (w : LimitPaths H (Fin a)) j => w (u j) (c j)
  have hB : TendstoInDistribution B atTop Z P Q.toMeasure := by
    apply ((pair_deterministic_rows hx hm ht').continuous_comp hf).congr
    · exact fun n => ae_of_all _ fun ω => funext fun j => by simp [f,B,X,V,projIcc_of_mem _ (t n j).2]; rfl
    · exact ae_of_all _ fun w => funext fun j => by simp [f,Z,projIcc_of_mem _ (u j).2]
  obtain ⟨he,hi,htE⟩ := recordCut_pathSup_projected_polygon_error M F hH i
  have hA : TendstoInDistribution A atTop Z P Q.toMeasure := by
    apply perturbation_of_row_L2 hB
      (fun n => Measurable.of_eval fun j => measurable_recordCutValue M F (φ n) _ (i (c j)))
      (fun n => Measurable.of_eval fun j => ContinuousMap.measurable_iff_eval.mp
        (measurable_recordCutPolygonPath M F (φ n) H (i (c j))) (t n j))
      (fun n => he (φ n)) (fun n => hi (φ n)) (htE.comp hφ.tendsto_atTop)
    intro n ω
    apply (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)).mpr
    intro j
    exact (norm_le_pi_norm (W (φ n) ω (t n j) - V (φ n) ω (t n j)) (c j)).trans
      (le_ciSup (recordCut_projected_error_bddAbove M F H i (φ n) ω) (t n j))
  have hp : Continuous (fun x : Fin k → ℝ => ∏ j, x j) :=
    continuous_finsetProd _ (fun j _ => continuous_apply j)
  have hl : (fun w => ∏ j, Z w j) = L := by
    funext w
    simp [L,coordinateProduct,pathValue,fun j => (u j).2,Z]
  exact ⟨(hA.continuous_comp hp).congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ (congrFun hl)), (hB.continuous_comp hp).congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ (congrFun hl))⟩

end NestedSampling
