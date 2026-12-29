module

public import ParticleConullPathBase

/-! # Transfer a path law through a measure-preserving input map

The new process has its own measurable finite-jump expansion on every
outcome. Equality on a single event for all times determines the laws of
these raw paths and of their polygons, including the shortened last cell. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Conull.PathLimit

section
variable {a : ℕ} {H : ℝ} {Ω : Type*} [MeasurableSpace Ω] {V : Ω → ℝ → Fin a → ℝ}
theorem measurable_sup (hH : 0 ≤ H) (hj : finiteJumpExpansion (fun ζ (t : ClockInterval H) => V ζ t)) :
    Measurable (fun ζ => pathSup H (V ζ)) := by
  let e := fun ζ t => ‖V ζ t‖
  have he : (fun ζ => pathSup H (V ζ)) = supError H e := by
    funext ζ
    simp only [supError,e,abs_norm,pathSup]
  rw [he]
  apply measurable_supError_of_right hH
  · exact fun t ht => (hj.measurable_value ⟨t,ht⟩).norm
  · intro ζ t ht
    have ht' : t ∈ Icc t H := ⟨le_rfl,ht.2.le⟩
    rw [← continuousWithinAt_inter' (Icc_mem_nhdsGE ht.2),
      inter_eq_right.mpr (show Icc t H ⊆ Ici t from fun _ h => h.1),
      continuousWithinAt_iff_continuousAt_domRestrict _ ht']
    let j : Icc t H → ClockInterval H := fun s => ⟨s,ht.1.trans s.2.1,s.2.2⟩
    have hc : Continuous j := continuous_subtype_val.subtype_mk _
    have hl : Tendsto j (𝓝 ⟨t,ht'⟩) (𝓝[≥] (j ⟨t,ht'⟩)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt, Eventually.of_forall fun s => s.2.1⟩
    exact ((hj.cadlag ζ (j ⟨t,ht'⟩)).1.tendsto.comp hl).norm
  · intro ζ
    obtain ⟨B,hB⟩ := hj.bounded ζ
    exact ⟨B,fun t ht => (abs_norm _).le.trans (hB (mem_range_self (⟨t,ht⟩ : ClockInterval H)))⟩

end

variable {a : ℕ} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    {H : ℝ} {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ω' n)}
    {W : ∀ n, Ω n → ℝ → Fin a → ℝ} {V : ∀ n, Ω' n → ℝ → Fin a → ℝ}
    {K : ℝ → Fin a → ℝ → Fin a → ℝ} {Q : ProbabilityMeasure (LimitPaths H (Fin a))}

private theorem dPath_eq {p q : DPath H (Fin a)} (h : ∀ t, p.val t = q.val t) : p = q := by
  cases p
  cases q
  exact DPath.mk.injEq .. |>.mpr (funext h)

/-- A different measurable realization can be used in each population.
The source and target row spaces can live in different universes. -/
theorem transfer [∀ n, IsProbabilityMeasure (ν n)] (h : PathLimit μ H W K Q)
    (hH : 0 ≤ H) {f : ∀ n, Ω n → Ω' n} (hf : ∀ n, MeasurePreserving (f n) (μ n) (ν n))
    (he : ∀ n, ∀ᵐ ω ∂μ n, V n (f n ω) = W n ω)
    (hj : ∀ n, finiteJumpExpansion (fun ζ (t : ClockInterval H) => V n ζ t)) :
    PathLimit ν H V K Q := by
  have hm (n) (t : ClockInterval H) (i) : Measurable (fun ζ => V n ζ t i) :=
    (measurable_pi_apply i).comp ((hj n).measurable_value t)
  let B (n) (ζ : Ω' n) := polygonPath (by omega : 0 < n+2) H (V n ζ)
  have hB (n) : Measurable (B n) :=
    measurable_polygonPath _ (V n) (fun t ht => hm n ⟨t,ht⟩)
  have hp (n) : ∀ᵐ ω ∂μ n, polygon H (n+2) (V n (f n ω)) = polygon H (n+2) (W n ω) :=
    (he n).mono fun _ hω => congrArg (polygon H (n+2)) hω
  refine ⟨h.evaluations, ?_, ?_, moments_transfer h.rawMoments hf he hm
    (fun n => measurable_sup hH (hj n)), moments_transfer h.polygonMoments hf hp ?_ ?_⟩
  · obtain ⟨X,Y,hX,hY,_,_,ht⟩ := h.raw
    refine ⟨fun n => (hj n).path, Y, fun _ => ae_of_all _ fun _ _ => rfl, hY,
      inferInstance, inferInstance, fun n => ((hj n).measurable_path hH).aemeasurable,
      ht.aemeasurable_limit, ht.tendsto.congr fun n => Subtype.ext ?_⟩
    apply (identDistrib_of_inputs (hf n) ((hj n).measurable_path hH) _).map_eq
    filter_upwards [hX n, he n] with ω hx hω
    exact dPath_eq fun t => (congrFun hω t).trans (hx t).symm
  · obtain ⟨X,Y,hX,hY,_,_,ht⟩ := h.uniform
    refine ⟨B, Y, fun _ => ae_of_all _ fun _ _ => rfl, hY,
      inferInstance, inferInstance, fun n => (hB n).aemeasurable,
      ht.aemeasurable_limit, ht.tendsto.congr fun n => Subtype.ext ?_⟩
    apply (identDistrib_of_inputs (hf n) (hB n) _).map_eq
    filter_upwards [hX n, hp n] with ω hx hω
    exact ContinuousMap.ext fun t => (congrFun hω t).trans (hx t).symm
  · exact fun n t i =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_iff_eval.mp (hB n) t)
  · intro n
    have hnorm (ζ) : pathSup H (polygon H (n+2) (V n ζ)) = ‖B n ζ‖ :=
      (ContinuousMap.norm_eq_iSup_norm (B n ζ)).symm
    simp_rw [hnorm]
    exact (hB n).norm

end ParticleReview.Conull.PathLimit
