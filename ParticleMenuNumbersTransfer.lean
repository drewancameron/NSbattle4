module

public import ParticleMenuCoupling
public import ParticleMenuTargetNumbers
public import ParticleAdaptiveZeroHit
public import ParticleAdaptiveZeroPosterior

/-! # Transfer from the lifted adaptive menu to the native target row

The same event of agreement serves all marks, tolerances and report
indices. This includes failed searches for a strict hit, whose index
is zero on both rows. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d n : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type}
  [MeasurableSpace ι]
  {M : Model d} {π : Measure E} {z : E → ℝ} {K : ι → Fin M.T → Kernel E E}

namespace Agreement
variable {D : Lift M π z K} [D.Joint] {C : Selector E ι} {ω : Noise M.toSamplerData n}
  (h : D.Agreement C n ω)

include h

theorem liveMean (f : E → ℝ) (k : ℕ) :
    D.targetLiveMean C n (D.inputs n ω) k f = (D.rule C).liveMean n ω k (f ∘ D.encode) := by
  simp only [targetLiveMean,h.live]
  rfl

theorem deadSum (f : E → ℝ) (k : ℕ) :
    D.targetDeadSum C n (D.inputs n ω) k f = (D.rule C).markedDeadSum n ω k (f ∘ D.encode) := by
  simp only [targetDeadSum,h.deleted,AdaptiveRule.markedDeadSum,Function.comp_apply]

theorem total (f : E → ℝ) (k : ℕ) :
    D.targetTotal C n (D.inputs n ω) k f = (D.rule C).markedTotal n ω k (f ∘ D.encode) := by
  rw [targetTotal,h.deadSum,h.liveMean]
  rfl

theorem gap (f : E → ℝ) (δ : ℝ) (k : ℕ) :
    D.targetGap C f δ n (D.inputs n ω) k = (D.rule C).zeroGap (f ∘ D.encode) δ n ω k := by
  rw [targetGap,h.deadSum,h.liveMean]
  rfl

theorem hit (f : E → ℝ) (δ : ℝ) :
    D.targetHit C f δ n (D.inputs n ω) ↔ (D.rule C).zeroHit (f ∘ D.encode) δ n ω := by
  simp only [targetHit,AdaptiveRule.zeroHit,h.gap]

/-- Equality of the strict tests at every k also transfers a possible miss. -/
theorem index (f : E → ℝ) (δ : ℝ) :
    D.targetIndex C f δ n (D.inputs n ω) = (D.rule C).zeroIndex (f ∘ D.encode) δ n ω := by
  by_cases ht : D.targetHit C f δ n (D.inputs n ω)
  · obtain ⟨ha,hb⟩ := D.targetIndex_spec C ht
    obtain ⟨hc,hd⟩ := (D.rule C).zeroIndex_spec ((h.hit f δ).mp ht)
    apply le_antisymm (D.targetIndex_le_of_hit C hc _) ((D.rule C).zeroIndex_le_of_hit ha _)
    · rw [h.gap]
      exact hd
    · rw [h.gap] at hb
      exact hb
  · rw [D.targetIndex_of_not_hit C ht,(D.rule C).zeroIndex_of_not_hit (mt (h.hit f δ).mpr ht)]

theorem posterior (f u : E → ℝ) (k : ℕ) :
    D.targetPosterior C f u n (D.inputs n ω) k =
      (D.rule C).zeroPosterior (f ∘ D.encode) (u ∘ D.encode) n ω k := by
  rw [targetPosterior_eq_div,h.total,h.total]
  rfl

theorem stoppedTotal (f u : E → ℝ) (δ : ℝ) :
    D.targetTotal C n (D.inputs n ω) (D.targetIndex C f δ n (D.inputs n ω)) u =
      (D.rule C).markedTotal n ω ((D.rule C).zeroIndex (f ∘ D.encode) δ n ω) (u ∘ D.encode) := by
  rw [h.index,h.total]

theorem stoppedPosterior (f u : E → ℝ) (δ : ℝ) :
    D.targetPosterior C f u n (D.inputs n ω) (D.targetIndex C f δ n (D.inputs n ω)) =
      (D.rule C).zeroPosterior (f ∘ D.encode) (u ∘ D.encode) n ω
        ((D.rule C).zeroIndex (f ∘ D.encode) δ n ω) := by
  rw [h.index,h.posterior]

end Agreement

variable [MeasurableEq E] (D : Lift M π z K) [D.Joint] [D.Stable] (C : Selector E ι)

/-- Any measurable report on native noise has the same law as its lifted
counterpart once equality on the common event is verified. -/
theorem transfer_identDistrib {F : Type*} [MeasurableSpace F]
    {Y : TargetNoise M E n → F} {X : Noise M.toSamplerData n → F}
    (hm : Measurable Y)
    (he : ∀ ω, D.Agreement C n ω → Y (D.inputs n ω) = X ω) :
    IdentDistrib X Y (runLaw M.toSamplerData n) (targetLaw M π n) := by
  have hi := D.measurePreserving_inputs n
  have hae : Y ∘ D.inputs n =ᵐ[runLaw M.toSamplerData n] X :=
    (D.agreement_ae C n).mono he
  refine ⟨(hm.comp hi.measurable).aemeasurable.congr hae,hm.aemeasurable,?_⟩
  rw [← hi.map_eq,Measure.map_map hm hi.measurable]
  exact Measure.map_congr hae.symm

/-- Joint law of all labelled clouds, births and deletions. -/
theorem trajectory_identDistrib (n : ℕ) :
    IdentDistrib (fun ω => (fun k => D.encode ∘ (D.rule C).live n ω k,
      D.encode ∘ (D.rule C).birth n ω,D.encode ∘ (D.rule C).deleted n ω))
      (fun ζ => (D.targetLive C n ζ,D.targetBirth C n ζ,D.targetDeleted C n ζ))
      (runLaw M.toSamplerData n) (targetLaw M π n) :=
  D.transfer_identDistrib C ((Measurable.of_eval (D.measurable_targetLive C n)).prodMk
    ((Measurable.of_eval (D.measurable_targetBirth C n)).prodMk
      (Measurable.of_eval (D.measurable_targetDeleted C n))))
    (fun _ h => Prod.ext (funext h.live) (Prod.ext (funext h.birth) (funext h.deleted)))

theorem transfer_measure {Y : Set (TargetNoise M E n)} {X : Set (Noise M.toSamplerData n)}
    (hm : MeasurableSet Y)
    (he : ∀ ω, D.Agreement C n ω → (D.inputs n ω ∈ Y ↔ ω ∈ X)) :
    runLaw M.toSamplerData n X = targetLaw M π n Y := by
  have hi := D.measurePreserving_inputs n
  rw [← hi.map_eq,Measure.map_apply hi.measurable hm]
  exact measure_congr ((D.agreement_ae C n).mono fun ω h => propext (he ω h).symm)

theorem transfer_prob {Y : ∀ n, Set (TargetNoise M E n)} {X : ∀ n, Set (Noise M.toSamplerData n)}
    (hm : ∀ n, MeasurableSet (Y n))
    (he : ∀ n ω, D.Agreement C n ω → (D.inputs n ω ∈ Y n ↔ ω ∈ X n))
    (hX : Tendsto (fun n => runLaw M.toSamplerData n (X n)) atTop (𝓝 0)) :
    Tendsto (fun n => targetLaw M π n (Y n)) atTop (𝓝 0) :=
  hX.congr fun n => D.transfer_measure C (hm n) (he n)

variable [IsProbabilityMeasure π]

theorem transfer_clt {Y : ∀ n, TargetNoise M E n → ℝ}
    {X : ∀ n, Noise M.toSamplerData n → ℝ} {v : ℝ}
    (hm : ∀ n, Measurable (Y n))
    (he : ∀ n ω, D.Agreement C n ω → Y n (D.inputs n ω) = X n ω)
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 v.toNNReal)) :
    TendstoInDistribution Y atTop id (targetLaw M π) (gaussianReal 0 v.toNNReal) :=
  ⟨fun n => (hm n).aemeasurable,aemeasurable_id,
    hX.tendsto.congr fun n => Subtype.ext (D.transfer_identDistrib C (hm n) (he n)).map_eq⟩

end ParticleReview.Menu.Lift
