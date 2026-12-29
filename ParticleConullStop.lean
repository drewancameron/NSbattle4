module

public import ParticleConullTransfer
public import ParticlePayoffLaw

/-! # Positive payoff stops on an almost surely coupled target row

The payoff is positive and bounded on the whole target, so strict stopping
succeeds on every stream. The coupling gives the smooth index and the
reported signed total almost surely, simultaneously across event indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview.Conull
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : Presentation S E} {δ t : ℝ}

structure Payoff (P : Presentation S E) where
  value : E → ℝ
  measurable : Measurable value
  pos : ∀ y, 0 < value y
  bounded : ∃ C : ℝ, ∀ y, |value y| ≤ C

namespace Payoff

variable (g : Payoff P)

def lift : PositivePayoff d :=
  ⟨g.value ∘ P.encode,g.measurable.comp P.measurable_encode,fun _ => g.pos _,
    g.bounded.choose,fun _ => g.bounded.choose_spec _⟩

def gapCentre (δ t : ℝ) : ℝ :=
  (1+δ) * (r t * P.targetFluidMean t g.value) - δ * ∫ y, g.value y ∂P.prior

theorem gapCentre_eq (δ t : ℝ) : g.gapCentre δ t = g.lift.gapCentre M δ t := by
  rw [gapCentre,P.targetFluidMean_eq _ g.measurable,Presentation.prior,
    integral_map P.measurable_encode.aemeasurable g.measurable.aestronglyMeasurable]
  rfl

theorem crossing (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ g.gapCentre δ t = 0 ∧
      ∀ s : ℝ, 0 < s → g.gapCentre δ s = 0 → s = t := by
  simp_rw [gapCentre_eq]
  exact g.lift.crossing M hδ

def dead (n : ℕ) (ζ : Presentation.TargetNoise M E n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, eventWeight n (j+1) * g.value (P.targetDeleted n ζ (j+1))

def live (n : ℕ) (ζ : Presentation.TargetNoise M E n) (k : ℕ) : ℝ :=
  remainingWeight n k * P.targetLiveMean n ζ k g.value

def clears (δ : ℝ) (n : ℕ) (ζ : Presentation.TargetNoise M E n) (k : ℕ) : Prop :=
  1 ≤ k ∧ g.live n ζ k < δ * g.dead n ζ k

open Classical in
def index (δ : ℝ) (n : ℕ) (ζ : Presentation.TargetNoise M E n) : ℕ :=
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

/-- The very first deletion gives a positive lower bound on the accumulated
payoff thereafter. The exponentially decaying remainder eventually falls
strictly below its tolerance, even if all proposals are rejected. -/
theorem stop_exists (hδ : 0 < δ) (n : ℕ) (ζ : Presentation.TargetNoise M E n) :
    ∃ k, g.clears δ n ζ k := by
  obtain ⟨C,hC⟩ := g.bounded
  have hC0 : 0 < C := (abs_pos.mpr (g.pos (P.encode 0)).ne').trans_le (hC _)
  have step k := mul_pos (eventWeight_succ_pos n k) (g.pos (P.targetDeleted n ζ (k+1)))
  have hd : Monotone (g.dead n ζ) := monotone_nat_of_le_succ fun k => by
    rw [dead,dead,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (step k).le
  have h1 : 0 < g.dead n ζ 1 := by simpa [dead] using step 0
  have hu (k : ℕ) : P.targetLiveMean n ζ k g.value ≤ C := by
    rw [Presentation.targetLiveMean, div_le_iff₀ (by unfold population; positivity)]
    calc
      _ ≤ ∑ _ : Label n, C := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (hC (P.targetLive n ζ k i))
      _ = _ := by simp [Label, population, mul_comm]
  have hpos := div_pos (mul_pos hδ h1) hC0
  obtain ⟨j,hj⟩ := exists_nat_gt (-(Real.log (δ * g.dead n ζ 1 / C) * (n+2:ℝ)))
  have hw : remainingWeight n (j+1) < δ * g.dead n ζ 1 / C := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log hpos]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2:ℝ))).mpr
    push_cast
    linarith
  exact ⟨j+1,by omega,(mul_le_mul_of_nonneg_left (hu (j+1))
    (show 0 ≤ remainingWeight n (j+1) from (Real.exp_pos _).le)).trans_lt
      (((lt_div_iff₀ hC0).mp hw).trans_le
        (mul_le_mul_of_nonneg_left (hd (show 1 ≤ j+1 by omega)) hδ.le))⟩

theorem index_first_all (hδ : 0 < δ) (n : ℕ) (ζ : Presentation.TargetNoise M E n) :
    g.clears δ n ζ (g.index δ n ζ) ∧ ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k := by
  classical
  have he := g.stop_exists hδ n ζ
  rw [index, dite_eq_left he]
  exact ⟨Nat.find_spec he, fun _ hk => Nat.find_min he hk⟩

theorem index_first (hδ : 0 < δ) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, g.clears δ n ζ (g.index δ n ζ) ∧
      ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k :=
  ae_of_all _ (g.index_first_all hδ n)

/-- A signed mark may differ from the payoff used for the stop. -/
def observed (δ : ℝ) (f : E → ℝ) (n : ℕ) (ζ : Presentation.TargetNoise M E n) : ℝ :=
  P.targetTotalAt (g.index δ n ζ / population n) f n ζ

theorem measurable_observed (δ : ℝ) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (g.observed δ f n) := by
  let Y (k : ℕ) := P.targetTotalAt (k / population n) f n
  have hm (k : ℕ) : Measurable (Y k) :=
    P.measurable_targetTotalAt (k / population n) hf n
  have hp : Measurable (fun q : Presentation.TargetNoise M E n × ℕ => Y q.2 q.1) :=
    measurable_from_prod_countable_left hm
  have he : g.observed δ f n = (fun q : Presentation.TargetNoise M E n × ℕ =>
      Y q.2 q.1) ∘ (fun ζ => (ζ,g.index δ n ζ)) := rfl
  rw [he]
  exact hp.comp (measurable_id.prodMk (g.measurable_index δ n))

variable [MeasurableEq E]

theorem clears_inputs_ae (hrev : S.Reversible) (δ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, g.clears δ n (P.inputs n ω) k ↔
      1 ≤ k ∧ g.lift.live S n ω k < δ * g.lift.dead S n ω k := by
  filter_upwards [P.targetLive_inputs_ae hrev n] with ω h
  have hd (j) : P.targetDeleted n (P.inputs n ω) j = P.encode (S.deleted n ω j) := by
    change P.targetLive n (P.inputs n ω) (j-1)
      (P.victim (P.targetLive n (P.inputs n ω) (j-1)) (ω.2 (j-1)).1) = _
    rw [h.2.2.1,h.1]
    rfl
  intro k
  simp only [clears,live,dead,Presentation.targetLiveMean,h.1,hd]
  rfl

theorem index_inputs_ae (hrev : S.Reversible) (hδ : 0 < δ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      g.index δ n (P.inputs n ω) = g.lift.index S hδ n ω := by
  classical
  filter_upwards [g.clears_inputs_ae hrev δ n] with ω hω
  rw [index,dite_eq_left (g.stop_exists hδ n _),PositivePayoff.index]
  exact Nat.find_congr' (fun {k} => hω k)

/-- The first crossing index divided by population converges in probability
to the unique deterministic crossing. -/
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
  apply measure_congr
  filter_upwards [g.index_inputs_ae hrev hδ n] with ω hω
  simp only [mem_preimage, mem_ofPred_eq, hω]

theorem observed_inputs_ae (hrev : S.Reversible) (hδ : 0 < δ) (f : E → ℝ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      g.observed δ f n (P.inputs n ω) = g.lift.observed S hδ (f ∘ P.encode) n ω := by
  filter_upwards [g.index_inputs_ae hrev hδ n, P.observations_ae hrev n] with ω hi ho
  simp only [observed, hi, ho.2.2.1, totalAt, completed_grid]
  rfl

end Payoff
end ParticleReview.Conull
