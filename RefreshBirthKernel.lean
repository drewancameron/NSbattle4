module

public import RefreshBirth
import all ConditionalBirth
import all MetropolisBirth

/-! # The conditional birth probability kernel of an ordered schedule

The input to the kernel is the live cloud and the revealed deletion order.
The random seed and all attempt draws are integrated out together.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling.RefreshSchedule
open ProofPlan
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem measurable_drawLaw {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure B) [IsProbabilityMeasure μ] {F : A × B → C}
    (h : Measurable F) : Measurable (fun a => μ.map (fun b => F (a,b))) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hm (a : A) : Measurable (fun b => F (a,b)) := h.comp measurable_prodMk_left
  simp_rw [Measure.map_apply (hm _) hE]
  exact measurable_measure_prodMk_left (h hE)

private theorem measurable_survivorDraw (n : ℕ) :
    Measurable (fun p : ((Label n → Point d) × OrderCode n) × Fresh M.toSamplerData n =>
      S.eventBirth p.1.1 (p.1.2,p.2) (victim M.toSamplerData p.1.1 p.1.2)) :=
  S.measurable_eventBirth measurable_fst.fst (measurable_fst.snd.prodMk measurable_snd)
    ((measurable_victim M.toSamplerData n).comp measurable_fst)

/-- Push forward the independent uniform seed index and all T attempt draws
at an arbitrary cloud and deletion order. -/
def survivorKernel (n : ℕ) : Kernel ((Label n → Point d) × OrderCode n) (Point d) where
  toFun p := ((uniformFinite (Fin (n+1))).prod
    (Measure.pi fun _ : Fin M.toSamplerData.T => M.toSamplerData.proposal.prod unitDraw)).map
      (fun v => S.eventBirth p.1 (p.2,v) (victim M.toSamplerData p.1 p.2))
  measurable' := by exact measurable_drawLaw (freshLaw M.toSamplerData n) (S.measurable_survivorDraw n)

instance (n : ℕ) : IsMarkovKernel (S.survivorKernel n) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure ((freshLaw M.toSamplerData n).map
      (fun v => S.eventBirth p.1 (p.2,v) (victim M.toSamplerData p.1 p.2)))
    infer_instance

private theorem measurable_fixedDraw (n : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    Measurable (fun v : Fresh M.toSamplerData n =>
      S.eventBirth X (o,v) (victim M.toSamplerData X o)) :=
  S.measurable_eventBirth (X := fun _ => X) (e := fun v => (o,v))
    (i := fun _ => victim M.toSamplerData X o) measurable_const
    (measurable_const.prodMk measurable_id) measurable_const

private theorem integral_survivorDraw (n : ℕ) (X : Label n → Point d) (o : OrderCode n)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ v, f (S.eventBirth X (o,v) (victim M.toSamplerData X o)) ∂freshLaw M.toSamplerData n) =
      survivorRefreshMean M S.moves X o f := by
  have hm : Measurable (fun v : Fresh M.toSamplerData n =>
      f (S.eventBirth X (o,v) (victim M.toSamplerData X o))) :=
    hf.comp (S.measurable_fixedDraw n X o)
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun _ => hb _)), integral_uniform_seed]
  let i := victim M.toSamplerData X o
  unfold survivorRefreshMean
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    S.integral_walk (M.mass (X i)) (X (i.succAbove j)) f hf hb

/-- Evaluation at every cloud, including clouds with distinct tied sites. -/
theorem integral_survivorKernel (n : ℕ) (X : Label n → Point d) (o : OrderCode n)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ y, f y ∂S.survivorKernel n (X,o)) = survivorRefreshMean M S.moves X o f := by
  let i := victim M.toSamplerData X o
  let Y := fun v : Fresh M.toSamplerData n => S.eventBirth X (o,v) i
  have hm : Measurable Y := S.measurable_fixedDraw n X o
  have he : S.survivorKernel n (X,o) = (freshLaw M.toSamplerData n).map Y := rfl
  rw [he]
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact S.integral_survivorDraw n X o f hf hb

/-- The whole conditional probability measure is identified outside one
null set per row and event, simultaneously for all measurable birth sets. -/
theorem condDistrib_birth (n k : ℕ) :
    let D := M.toSamplerData
    (fun ω => condDistrib (fun ξ => S.birth n ξ (k+1)) (deletionHistory D n k)
      (runLaw D n) (deletionHistory D n k ω)) =ᵐ[runLaw D n]
      fun ω => S.survivorKernel n (S.live n ω k, (ω.2 k).1) := by
  intro D
  classical
  have hp : Measurable (deletionHistory D n k) := (history_fresh_preserving D n k).measurable.fst
  let Y := fun ω => S.birth n ω (k+1)
  apply ae_eq_measures_of_forall_set
  intro A hA
  let f := A.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have hb (x : Point d) : |f x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [f,hx]
  have hcond := condDistrib_ae_eq_condExp (μ := runLaw D n) hp (S.measurable_birth n (k+1)) hA
  have hind : (Y ⁻¹' A).indicator (1 : Noise D n → ℝ) = fun ω => f (Y ω) := by
    funext ω
    by_cases h : Y ω ∈ A <;> simp [Set.indicator, f, h]
  change (fun ω => _) =ᵐ[runLaw D n]
    (runLaw D n)[(Y ⁻¹' A).indicator (1 : Noise D n → ℝ) |
      MeasurableSpace.comap (deletionHistory D n k) inferInstance] at hcond
  rw [hind] at hcond
  filter_upwards [hcond.trans (S.condExp_birth n k f hf ⟨1,hb⟩)] with ω heq
  rw [← measureReal_eq_measureReal_iff]
  have he := S.integral_survivorKernel n (S.live n ω k) (ω.2 k).1 f hf hb
  simp only [f,integral_indicator_const _ hA,smul_eq_mul,mul_one] at he
  exact heq.trans he.symm

end NestedSampling.RefreshSchedule
