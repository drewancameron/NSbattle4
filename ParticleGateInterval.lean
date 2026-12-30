module

public import ParticleGateSeeds
public import ParticleGateSeparation

/-! # The two available seeds for a bounded atomless score

Use the identity clipped to [0,1] as the score on the physical line.
It preserves the uniform prior. On every supported cloud its actual
rank selects exactly the victim used in the forward-atom obstruction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Gate.Supports
open Menu TwinPeaks Mix.Covariance

theorem interval_map : unitDraw.map feature = unitDraw := by
  have ha : ∀ᵐ a ∂unitDraw, a ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (Measure.map_congr (g := id) (ha.mono fun _ h =>
    feature_of_mem ⟨h.1.le,h.2.le⟩)).trans Measure.map_id

theorem interval_atomless : NullSingletonClass (unitDraw.map feature) := by
  rw [interval_map,unitDraw]
  infer_instance

theorem interval_rank (a : ℝ) :
    RandomRank.scoreRank unitDraw feature a = 1 - feature a := by
  change unitDraw.real (feature ⁻¹' Ioi (feature a)) = _
  rw [← map_measureReal_apply measurable_feature measurableSet_Ioi,interval_map,
    measureReal_def,unitDraw,Measure.restrict_apply measurableSet_Ioi,Ioi_inter_Ioo,
    max_eq_left (feature_nonneg a),Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (feature_le_one a))]

theorem interval_rank_eq {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    RandomRank.scoreRank unitDraw feature a = rank a := by
  rw [interval_rank,feature_of_mem ha,rank]

variable {τ : ℝ} {m : ℕ}

/-- For the actual score and fit, no common mixture can reproduce even
which of the two forward atoms occur. Both destinations pass the strict
test from the corresponding deletion, for every fresh order. -/
def IntervalSeparation (hτ : 0 < τ) {ι : Type*} [Fintype ι] (K : ι → Kernel ℝ ℝ) : Prop :=
  ∃ A : Set (Label 1 → ℝ), MeasurableSet A ∧ 0 < Measure.pi (fun _ => unitDraw) A ∧
    ∀ X ∈ A, ∀ o : OrderCode 1,
      let z := RandomRank.scoreRank unitDraw feature
      let v := victimRank z X o
      let p := (selector measurable_feature hτ).c 1 0 X o
      (∀ i, i ≠ v → z (X i + 1/2) < z (X v) ∧ feature (X v) < feature (X i + 1/2)) ∧
      ¬ ∃ w : ι → ℝ≥0∞, ∀ i, i ≠ v →
        (0 < move p (X i) {X i + 1/2} ↔ 0 < (∑ j, w j • K j (X i)) {X i + 1/2})

theorem interval_seeds (hτ : 0 < τ) {ι : Type*} [Fintype ι] (K : ι → Kernel ℝ ℝ)
    (hK : ∀ j, IsMarkovKernel (K j)) : IntervalSeparation hτ K := by
  obtain ⟨A,hm,hp,h⟩ := no_seed_mixture hτ K hK
  let B := {X : Label 1 → ℝ | ∀ i, X i ∈ Ioo (0:ℝ) 1}
  have hb : MeasurableSet B := by
    rw [show B = ⋂ i, {X : Label 1 → ℝ | X i ∈ Ioo (0:ℝ) 1} from ofPred_forall _]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo
  have he : B ∈ ae (Measure.pi (fun _ : Label 1 => unitDraw)) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Label 1 => unitDraw) i
      ).quasiMeasurePreserving.ae (show ∀ᵐ a ∂unitDraw, a ∈ Ioo (0:ℝ) 1 from
        ae_restrict_mem measurableSet_Ioo)
  refine ⟨A ∩ B,hm.inter hb,by rwa [measure_inter_conull (mem_ae_iff.mp he)],?_⟩
  rintro X ⟨hX,hB⟩ o
  have hz (i) := interval_rank_eq (a := X i) ⟨(hB i).1.le,(hB i).2.le⟩
  have hv : victimRank (RandomRank.scoreRank unitDraw feature) X o = victimRank rank X o := by
    unfold victimRank
    simp only [hz]
  have hc : (selector measurable_feature hτ).c 1 0 X o =
      shape hτ (fun j => physicalMean rank (features x (fun _ => 0) j) X o) := by
    change shape hτ (fun j => physicalMean (RandomRank.scoreRank unitDraw feature)
      (features x (fun _ => 0) j) X o) = _
    simp only [physicalMean,hv]
  dsimp only
  rw [hv,hc]
  obtain ⟨hs,hno⟩ := h X hX o
  refine ⟨fun i hi => ?_,hno⟩
  let v := victimRank rank X o
  have hl : X v < X i + 1/2 := (sub_lt_sub_iff_left (1:ℝ)).mp (hs i hi)
  have hf : feature (X v) < feature (X i + 1/2) := by
    rw [feature_of_mem ⟨(hB v).1.le,(hB v).2.le⟩]
    exact lt_of_lt_of_le (lt_min hl (hB v).2) (le_max_right _ _)
  exact ⟨by rw [interval_rank,interval_rank]; exact sub_lt_sub_left hf _,hf⟩

/-- A single half-step simulator witnesses the common stopped laws
and the obstruction on the actual available parents. -/
theorem interval_physical (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw feature)
        (Gate.base hm (halfSteps m)),
      (∀ (p : Shape) (j : Fin m) (a : ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          (((D.gated filterFamily).presentation p).draw j a) = move p a) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ),
        (D.gated filterFamily).VectorComparison feature
          (selector measurable_feature hτ) (reference feature hτ) ∧
        ∀ {ι : Type} [Fintype ι] (K : ι → Kernel ℝ ℝ), (∀ j, IsMarkovKernel (K j)) →
          IntervalSeparation hτ K := by
  let := interval_atomless
  obtain ⟨D,hd,h⟩ := physical measurable_feature feature_nonneg ⟨1,abs_feature_le⟩ hm
  exact ⟨D,hd,fun {_} hτ => ⟨(h hτ).1,fun {_} _ K => interval_seeds hτ K⟩⟩

end ParticleReview.Gate.Supports
