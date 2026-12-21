module

public import ParticleAdaptiveRows
public import RefreshBirthKernel
import all ConditionalBirth

/-! # Target A. Conditional birth law for a predictable schedule

Disintegrate the original row using the revealed deletion history and the
independent seed and attempt draws. On each history the selected schedule
is fixed, so its usual survivor kernel applies, including for tied labels. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.AdaptiveRule

private theorem conditional_draw {Ω H Z Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure H} [IsFiniteMeasure ν]
    {Q : Measure Z} [IsProbabilityMeasure Q] {X : Ω → H} {U : Ω → Z}
    (hp : MeasurePreserving (fun ω => (X ω,U ω)) μ (ν.prod Q))
    {F : H × Z → Y} (hF : Measurable F) {W : Ω → Y} (he : ∀ ω, W ω = F (X ω,U ω))
    (K : Kernel H Y) [IsMarkovKernel K] (hK : ∀ h, K h = Q.map fun z => F (h,z)) :
    (fun ω => condDistrib W X μ (X ω)) =ᵐ[μ] fun ω => K (X ω) := by
  have hX : Measurable X := hp.measurable.fst
  have hW : Measurable W := by
    rw [funext he]
    exact hF.comp hp.measurable
  have hν : μ.map X = ν := ((measurePreserving_fst (μ := ν) (ν := Q)).comp hp).map_eq
  have hj : μ.map (fun ω => (X ω,W ω)) = μ.map X ⊗ₘ K := by
    let G (p : H × Z) := (p.1,F p)
    have hG : Measurable G := measurable_fst.prodMk hF
    have hw : (fun ω => (X ω,W ω)) = G ∘ (fun ω => (X ω,U ω)) := by
      funext ω
      rw [he]
      rfl
    rw [hw,← Measure.map_map hG hp.measurable,hp.map_eq,hν]
    ext E hE
    rw [Measure.map_apply hG hE,Measure.prod_apply (hG hE),Measure.compProd_apply hE]
    apply lintegral_congr
    intro h
    have hm : Measurable (fun z => F (h,z)) := hF.comp measurable_prodMk_left
    rw [hK h,Measure.map_apply hm (measurable_prodMk_left hE)]
    rfl
  exact ae_of_ae_map hX.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hW hj)

variable {d : ℕ} {M : Model d} (A : AdaptiveRule M)

private def draw (n k : ℕ)
    (p : ((Label n → Point d) × OrderCode n) × Fresh M.toSamplerData n) :=
  A.eventBirth k p.1.1 (p.1.2,p.2)

private theorem measurable_draw (n k : ℕ) : Measurable (A.draw n k) :=
  A.measurable_eventBirth_comp k measurable_fst.fst (measurable_fst.snd.prodMk measurable_snd)

/-- Select the fixed-schedule survivor kernel separately for each input
cloud and order, before integrating out the fresh variables. -/
def survivorKernel (n k : ℕ) : Kernel ((Label n → Point d) × OrderCode n) (Point d) where
  toFun p := (A.select n k p.1 p.2).survivorKernel n p
  measurable' := by
    change Measurable (fun p => (freshLaw M.toSamplerData n).map (fun z => A.draw n k (p,z)))
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hm (p : (Label n → Point d) × OrderCode n) :
        Measurable (fun z => A.draw n k (p,z)) := (A.measurable_draw n k).comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hm _) hE]
    exact measurable_measure_prodMk_left (A.measurable_draw n k hE)

instance (n k : ℕ) : IsMarkovKernel (A.survivorKernel n k) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure ((A.select n k p.1 p.2).survivorKernel n p)
    infer_instance

theorem survivorKernel_apply (n k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    A.survivorKernel n k (X,o) = (A.select n k X o).survivorKernel n (X,o) := rfl

@[simp] theorem fixed_survivorKernel (S : RefreshSchedule M) (n k : ℕ) :
    (fixed S).survivorKernel n k = S.survivorKernel n := by
  ext p : 1
  rfl

theorem integral_survivorKernel (n k : ℕ) (X : Label n → Point d) (o : OrderCode n)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ y, f y ∂A.survivorKernel n k (X,o)) =
      survivorRefreshMean M (A.select n k X o).moves X o f :=
  (A.select n k X o).integral_survivorKernel n X o f hf hb

/-- One null set per row and event works simultaneously for all measurable
sets of newborn locations. -/
theorem condDistrib_birth (n k : ℕ) :
    let D := M.toSamplerData
    (fun ω => condDistrib (fun ξ => A.birth n ξ (k+1)) (deletionHistory D n k)
      (runLaw D n) (deletionHistory D n k ω)) =ᵐ[runLaw D n]
      fun ω => A.survivorKernel n k (A.live n ω k,(ω.2 k).1) := by
  intro D
  let state (h : DeletionHistory D n k) := (A.historyLive n k h,h.2.2)
  have hm : Measurable state := (A.measurable_historyLive n k).prodMk measurable_snd.snd
  let K := (A.survivorKernel n k).comap state hm
  let F (p : DeletionHistory D n k × Fresh D n) := A.draw n k (state p.1,p.2)
  have hF : Measurable F := (A.measurable_draw n k).comp
    ((hm.comp measurable_fst).prodMk measurable_snd)
  have he (ω : Noise D n) :
      A.birth n ω (k+1) = F (deletionHistory D n k ω,(ω.2 k).2) := by
    simp only [F,state,draw,D,historyLive_eq]
    rfl
  have hc := conditional_draw (history_fresh_preserving D n k) hF he K (fun _ => rfl)
  refine hc.trans (Filter.Eventually.of_forall fun ω => ?_)
  change A.survivorKernel n k (A.historyLive n k (deletionHistory D n k ω),(ω.2 k).1) = _
  rw [A.historyLive_eq]

/-- The test may itself be selected from the revealed deletion history.
No exceptional set uniform in these test functions is needed here. -/
theorem condExp_birth_history (n k : ℕ)
    (f : DeletionHistory M.toSamplerData n k × Point d → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    let D := M.toSamplerData
    let H := deletionHistory D n k
    (runLaw D n)[fun ω => f (H ω,A.birth n ω (k+1)) |
      MeasurableSpace.comap H inferInstance] =ᵐ[runLaw D n]
      fun ω => survivorRefreshMean M (A.select n k (A.live n ω k) (ω.2 k).1).moves
        (A.live n ω k) (ω.2 k).1 (fun y => f (H ω,y)) := by
  intro D H
  have hm : Measurable H := (history_fresh_preserving D n k).measurable.fst
  have hy := A.measurable_birth n (k+1)
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (fun ω => f (H ω,A.birth n ω (k+1))) (runLaw D n) :=
    .of_bound (hf.comp (hm.prodMk hy)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  have he := condExp_prod_ae_eq_integral_condDistrib hm hy.aemeasurable hf.stronglyMeasurable hi
  refine he.trans ?_
  filter_upwards [A.condDistrib_birth n k] with ω hω
  rw [hω]
  exact A.integral_survivorKernel n k _ _ _ (hf.comp measurable_prodMk_left) (fun y => hC _)

/-- The prediction for a bounded Borel test counts every surviving label. -/
theorem condExp_birth (n k : ℕ) (f : Point d → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => f (A.birth n ω (k+1)) |
      MeasurableSpace.comap (deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω => survivorRefreshMean M (A.select n k (A.live n ω k) (ω.2 k).1).moves
        (A.live n ω k) (ω.2 k).1 f :=
  A.condExp_birth_history n k (fun p => f p.2) (hf.comp measurable_snd)
    ⟨hb.choose,fun p => hb.choose_spec p.2⟩

end ParticleReview.AdaptiveRule
