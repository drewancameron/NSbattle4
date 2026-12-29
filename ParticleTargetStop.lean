module

public import ParticleTargetEvidence
public import ParticlePayoffLaw

/-! # Uncapped strict payoff stops on a target row

Only the encoded range needs positivity or a bound. The fallback index
on an exceptional target stream is zero. For each population the first
strict comparison succeeds almost surely and agrees pathwise under the
input coupling with the smooth-model comparison on the pulled-back payoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : RankPresentation S E} {δ t : ℝ}

structure TargetPayoff (P : RankPresentation S E) where
  value : E → ℝ
  measurable : Measurable value
  pos : ∀ x, 0 < value (P.encode x)
  bounded : ∃ C : ℝ, ∀ x, |value (P.encode x)| ≤ C

namespace TargetPayoff

def likelihood (P : RankPresentation S E) : TargetPayoff P :=
  ⟨P.likelihood,P.measurable_likelihood,targetLikelihood_pos P,targetLikelihood_bounded P⟩

variable (g : TargetPayoff P)

def lift : PositivePayoff d :=
  ⟨g.value ∘ P.encode,g.measurable.comp P.measurable_encode,g.pos,
    g.bounded.choose,g.bounded.choose_spec⟩

def gapCentre (δ t : ℝ) : ℝ :=
  (1+δ) * (r t * targetFluidMean P t g.value) - δ * ∫ y, g.value y ∂P.prior

theorem gapCentre_eq (δ t : ℝ) : g.gapCentre δ t = g.lift.gapCentre M δ t := by
  rw [gapCentre,targetFluidMean_eq P _ g.measurable,RankPresentation.prior,
    integral_map P.measurable_encode.aemeasurable g.measurable.aestronglyMeasurable]
  rfl

theorem crossing (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ g.gapCentre δ t = 0 ∧
      ∀ s : ℝ, 0 < s → g.gapCentre δ s = 0 → s = t := by
  simp_rw [gapCentre_eq]
  exact g.lift.crossing M hδ

def dead (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, eventWeight n (j+1) * g.value (P.targetDeleted n ζ (j+1))

def live (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) (k : ℕ) : ℝ :=
  remainingWeight n k * P.targetLiveMean n ζ k g.value

def clears (δ : ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) (k : ℕ) : Prop :=
  1 ≤ k ∧ g.live n ζ k < δ * g.dead n ζ k

open Classical in
def index (δ : ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) : ℕ :=
  if h : ∃ k, g.clears δ n ζ k then Nat.find h else 0

theorem measurableSet_clears (δ : ℝ) (n k : ℕ) :
    MeasurableSet {ζ | g.clears δ n ζ k} := by
  have hd : Measurable (fun ζ => g.dead n ζ k) := Finset.measurable_fun_sum _ fun j _ =>
    (g.measurable.comp (P.measurable_targetDeleted n (j+1))).const_mul _
  exact (MeasurableSet.const _).inter (measurableSet_lt
    ((P.measurable_targetLiveMean n k g.measurable).const_mul _) (hd.const_mul δ))

theorem measurableSet_exists (δ : ℝ) (n : ℕ) :
    MeasurableSet {ζ | ∃ k, g.clears δ n ζ k} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion (g.measurableSet_clears δ n)

theorem measurable_index (δ : ℝ) (n : ℕ) : Measurable (g.index δ n) := by
  classical
  let A := {ζ | ∃ k, g.clears δ n ζ k}
  have hm : Measurable (fun ζ : A => Nat.find ζ.2) := by
    apply measurable_find
    exact fun k => measurable_subtype_coe (g.measurableSet_clears δ n k)
  exact Measurable.dite hm measurable_const (g.measurableSet_exists δ n)

theorem clears_inputs (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    g.clears δ n (P.inputs n ω) k ↔
      1 ≤ k ∧ g.lift.live S n ω k < δ * g.lift.dead S n ω k := by
  simp only [clears,live,dead,P.targetLiveMean_inputs,P.targetDeleted_inputs]
  rfl

theorem exists_inputs (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ∃ k, g.clears δ n (P.inputs n ω) k := by
  simp_rw [g.clears_inputs]
  exact g.lift.stop_exists S hδ n ω

theorem index_inputs (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    g.index δ n (P.inputs n ω) = g.lift.index S hδ n ω := by
  classical
  rw [index,dite_eq_left (g.exists_inputs hδ n ω),PositivePayoff.index]
  exact Nat.find_congr' (fun {k} => g.clears_inputs δ n ω k)

/-- The run includes the first qualifying replacement. No censoring on
a fixed time interval is needed for this statement. -/
theorem index_first (hδ : 0 < δ) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, g.clears δ n ζ (g.index δ n ζ) ∧
      ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k := by
  classical
  have h : ∀ᵐ ζ ∂P.targetLaw n, ∃ k, g.clears δ n ζ k := by
    rw [← (P.measurePreserving_inputs n).map_eq]
    apply (ae_map_iff (P.measurePreserving_inputs n).measurable.aemeasurable
      (g.measurableSet_exists δ n)).mpr
    exact ae_of_all _ (g.exists_inputs hδ n)
  filter_upwards [h] with ζ hζ
  rw [index,dite_eq_left hζ]
  exact ⟨Nat.find_spec hζ,fun _ hk => Nat.find_min hζ hk⟩

theorem index_lln (hrev : S.Reversible) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre δ t = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.targetLaw n
      {ζ | ε ≤ |(g.index δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0) := by
  rw [gapCentre_eq] at heq
  apply (g.lift.index_lln S hrev hδ ht heq hε).congr
  intro n
  have hm := ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (g.measurable_index δ n)).div_const (population n)
  have ha : MeasurableSet {ζ | ε ≤ |(g.index δ n ζ : ℝ) / population n - t|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub_const t))
  rw [← (P.measurePreserving_inputs n).map_eq,Measure.map_apply
    (P.measurePreserving_inputs n).measurable ha]
  simp only [preimage_ofPred_eq,g.index_inputs hδ]

/-- A signed mark may differ from the payoff used for the stop. -/
def observed (δ : ℝ) (f : E → ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) : ℝ :=
  P.targetTotalAt (g.index δ n ζ / population n) f n ζ

theorem measurable_observed (δ : ℝ) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (g.observed δ f n) := by
  let Y (k : ℕ) := P.targetTotalAt (k / population n) f n
  have hm (k : ℕ) : Measurable (Y k) :=
    P.measurable_targetTotalAt (k / population n) hf n
  have hp : Measurable (fun q : RankPresentation.TargetNoise M E n × ℕ => Y q.2 q.1) :=
    measurable_from_prod_countable_left hm
  have he : g.observed δ f n = (fun q : RankPresentation.TargetNoise M E n × ℕ =>
      Y q.2 q.1) ∘ (fun ζ => (ζ,g.index δ n ζ)) := rfl
  rw [he]
  exact hp.comp (measurable_id.prodMk (g.measurable_index δ n))

theorem observed_inputs (hδ : 0 < δ) (f : E → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    g.observed δ f n (P.inputs n ω) = g.lift.observed S hδ (f ∘ P.encode) n ω := by
  simp only [observed,g.index_inputs hδ,P.targetTotalAt_inputs,totalAt,completed_grid]
  rfl

end TargetPayoff
end ParticleReview
