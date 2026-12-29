module

public import ParticleRandomRankCLT
public import ParticleConullPathTotal

/-! # Evidence on the original state space

Use the original signed payoffs, ignoring the auxiliary coordinate. One
presentation works at all fixed horizons and for all finite lists of
times and marks. In particular the score itself may have zeros. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.RandomRank
open Conull
variable {t a : ℕ} {H : ℝ} {E : Type*} [MeasurableSpace E]

def payoffReport (v : ClockInterval H) (g : E → ℝ) (hg : Measurable g)
    (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C) : TargetReport (E × ℝ) H :=
  ⟨.total,v,g ∘ Prod.fst,hg.comp measurable_fst,⟨bg.choose,fun y => bg.choose_spec y.1⟩,
    fun _ h => nomatch h⟩

variable (μ : Measure E) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem payoff_integral {g : E → ℝ} (hg : Measurable g) :
    (∫ y, (g ∘ Prod.fst) y ∂μ.prod unitDraw) = ∫ x, g x ∂μ := by
  have he := integral_map (μ := μ.prod unitDraw) measurable_fst.aemeasurable
    hg.aestronglyMeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at he
  exact he.symm

variable [StandardBorelSpace E] {L : E → ℝ}

/-- Completion uses the exact weights and the post-replacement live mean.
Take one of the marks equal to the bounded score for evidence. -/
theorem evidenceCLT (hL : Measurable L) (ht : 0 < t) (K : Fin t → Kernel E E)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (rank μ L) (fun i => augment (K i)) ∧ S.Reversible ∧
      ∀ {H : ℝ}, 0 ≤ H → ∀ {a : ℕ} (v : Fin a → ClockInterval H) (g : Fin a → E → ℝ),
      (∀ i, Measurable (g i)) → (∀ i, ∃ C : ℝ, ∀ x, |g i x| ≤ C) →
      JointLimit P.targetLaw (fun i => P.targetTotalAt (v i) (g i ∘ Prod.fst))
        (fun i => ∫ x, g i x ∂μ)
        (fun i j => P.targetTotalCov (fun l => augment (K l))
          (v i) (g i ∘ Prod.fst) (v j) (g j ∘ Prod.fst)) := by
  obtain ⟨S,P,h,hS,_⟩ := scoreCLT μ hL ht K hK hrev
  refine ⟨S,P,h,hS,?_⟩
  intro H hH a v g hg bg
  let Q := fun i => payoffReport (v i) (g i) (hg i) (bg i)
  have hc : (fun i => P.targetCentre (Q i)) = (fun i => ∫ x, g i x ∂μ) := by
    funext i
    change (∫ y, (g i ∘ Prod.fst) y ∂P.prior) = _
    rw [h.1, payoff_integral μ (hg i)]
  rw [← hc]
  exact P.nativeJointCLT hS h hH Q (fun _ he => nomatch he)

/-- The same original payoffs as paths, centred under the original prior. -/
theorem evidencePathCLT (hL : Measurable L) (ht : 0 < t) (K : Fin t → Kernel E E)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible μ) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S (E × ℝ)),
      P.Realizes (μ.prod unitDraw) (rank μ L) (fun i => augment (K i)) ∧ S.Reversible ∧
      ∀ {H : ℝ}, 0 ≤ H → ∀ {a : ℕ} (g : Fin a → E → ℝ),
      (∀ i, Measurable (g i)) → (∀ i, ∃ C : ℝ, ∀ x, |g i x| ≤ C) →
      ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
        PathLimit P.targetLaw H (fun n ζ s i => Real.sqrt (population n) *
          (P.targetTotalAt s (g i ∘ Prod.fst) n ζ - ∫ x, g i x ∂μ))
          (P.nativeTotalPathCov (fun i => g i ∘ Prod.fst) (fun l => augment (K l))) Q := by
  obtain ⟨S,P,h,hS,_⟩ := scoreCLT μ hL ht K hK hrev
  refine ⟨S,P,h,hS,?_⟩
  intro H hH a g hg bg
  obtain ⟨Q,hQ⟩ := P.nativeTotalPathCLT (fun i => g i ∘ Prod.fst) hS h hH
    (fun i => (hg i).comp measurable_fst)
    (fun i => ⟨(bg i).choose,fun y => (bg i).choose_spec y.1⟩)
  refine ⟨Q,?_⟩
  have he : P.targetTotalValue (fun i => g i ∘ Prod.fst) = (fun n ζ s i =>
      Real.sqrt (population n) * (P.targetTotalAt s (g i ∘ Prod.fst) n ζ - ∫ x, g i x ∂μ)) := by
    funext n ζ s i
    rw [Presentation.targetTotalValue, h.1, payoff_integral μ (hg i)]
  rwa [he] at hQ

end ParticleReview.RandomRank
