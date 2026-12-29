module

public import ParticleTargetStoppedEvidence

/-! # Native joint limits with uncapped stopped totals

A list can contain different positive stopping payoffs and tolerances.
Each stopped total uses its own first strict index. Its terminal time in
the covariance matrix is the corresponding deterministic crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : RankPresentation S E} {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

/-- The horizon bounds the comparison times and caps the threshold
searches only. The marked payoff stops have no event cap. -/
inductive TargetStoppedReport (P : RankPresentation S E) (H : ℝ)
  | fixed (q : TargetReport E H) (hq : q.Supported P)
  | stopped (g : TargetPayoff P) {δ : ℝ} (hδ : 0 < δ) (t : ClockInterval H)
      (ht : 0 < (t:ℝ)) (heq : g.gapCentre δ t = 0)
      (f : E → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |(f ∘ P.encode) x| ≤ C)

namespace TargetStoppedReport

def lift : TargetStoppedReport P H → StoppedReport M H
  | .fixed q _ => .fixed (q.lift P)
  | .stopped g hδ t ht heq f hf bf =>
    .stopped g.lift hδ t ht ((g.gapCentre_eq _ _).symm.trans heq)
      (f ∘ P.encode) (hf.comp P.measurable_encode) bf

def time : TargetStoppedReport P H → ClockInterval H
  | .fixed q _ => q.time
  | .stopped _ _ t _ _ _ _ _ => t

def centre : TargetStoppedReport P H → ℝ
  | .fixed q _ => targetCentre P q
  | .stopped _ _ _ _ _ f _ _ => ∫ y, f y ∂P.prior

def observed : TargetStoppedReport P H → (n : ℕ) → RankPresentation.TargetNoise M E n → ℝ
  | .fixed q _ => targetStatistic P q
  | .stopped g (δ := δ) _ _ _ _ f _ _ => g.observed δ f

def nativeCurve (K : Fin M.T → Kernel E E) :
    TargetStoppedReport P H → ℝ → E → ℝ
  | .fixed q _ => q.nativeCurve P K
  | .stopped _ _ t _ _ f _ _ => targetTotalCurve P K t f

variable (q : TargetStoppedReport P H)

def scaled (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) : ℝ :=
  Real.sqrt (population n) * (q.observed n ζ - q.centre)

theorem measurable_observed (n : ℕ) : Measurable (q.observed n) := by
  cases q with
  | fixed q _ => exact measurable_targetStatistic P q n
  | stopped g _ _ _ _ _ hf _ => exact g.measurable_observed _ hf n

theorem measurable_scaled (n : ℕ) : Measurable (q.scaled n) :=
  ((q.measurable_observed n).sub_const _).const_mul _

theorem centre_eq : q.centre = target M q.lift.comparison := by
  cases q with
  | fixed q _ => exact targetCentre_eq P q
  | stopped _ _ _ _ _ _ hf _ =>
    exact integral_map P.measurable_encode.aemeasurable hf.aestronglyMeasurable

theorem observed_inputs (n : ℕ) (ω : Noise M.toSamplerData n) :
    q.observed n (P.inputs n ω) = q.lift.observed S n ω := by
  cases q with
  | fixed q _ => exact targetStatistic_inputs P q n ω
  | stopped g hδ _ _ _ f _ _ => exact g.observed_inputs hδ f n ω

theorem scaled_inputs (n : ℕ) (ω : Noise M.toSamplerData n) :
    q.scaled n (P.inputs n ω) = q.lift.scaled S n ω := by
  rw [scaled,q.observed_inputs,q.centre_eq]
  rfl

theorem time_eq : q.time = q.lift.comparison.time := by cases q <;> rfl

theorem measurable_curve (hK : ∀ i, IsMarkovKernel (K i)) (s : ℝ) :
    Measurable (q.nativeCurve K s) := by
  cases q with
  | fixed q _ => exact q.measurable_nativeCurve P hK s
  | stopped _ _ t _ _ _ hf _ => exact measurable_targetTotalCurve P hK t hf s

theorem curve_encode (h : P.Realizes π L K) {s : ℝ} (hs : s ∈ Icc 0 (q.time : ℝ)) :
    q.nativeCurve K s ∘ P.encode = reportCurve S q.lift.comparison s := by
  cases q with
  | fixed q hq => exact q.nativeCurve_encode P h hq hs
  | stopped _ _ t _ _ _ hf _ => exact targetTotalCurve_encode P h t.2.1 hf hs.1

end TargetStoppedReport

def targetStoppedCov (K : Fin M.T → Kernel E E)
    (Q : Fin p → TargetStoppedReport P H) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => targetDrivingCov P (Q i).time ((Q i).nativeCurve K)
    (Q j).time ((Q j).nativeCurve K)

theorem targetStoppedCov_eq (h : P.Realizes π L K) (Q : Fin p → TargetStoppedReport P H) :
    targetStoppedCov K Q = reportCov S (fun i => (Q i).lift.comparison) := by
  ext i j
  have he := targetDrivingCov_eq P (Q i).time.2.1 (Q j).time.2.1
    ((Q i).measurable_curve (P.realizes_markov h))
    ((Q j).measurable_curve (P.realizes_markov h))
    (fun _ hs => (Q i).curve_encode h hs) (fun _ hs => (Q j).curve_encode h hs)
  rw [(Q i).time_eq,(Q j).time_eq] at he
  rw [targetStoppedCov,(Q i).time_eq,(Q j).time_eq]
  exact he

/-- Joint target law, including all mixed moments and the actual scaled
covariances between totals at distinct random stops. -/
theorem nativeJointStoppedCLT (hrev : S.Reversible) (h : P.Realizes π L K)
    (hH : 0 ≤ H) (Q : Fin p → TargetStoppedReport P H) :
    let C := targetStoppedCov K Q
    let G := multivariateGaussian 0 C
    C.PosSemidef ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => (Q i).scaled n ζ))
      atTop id P.targetLaw G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ζ => ∏ a, (Q (j a)).scaled n ζ) (P.targetLaw n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ζ, ∏ a, (Q (j a)).scaled n ζ ∂P.targetLaw n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp ((Q i).observed n) 2 (P.targetLaw n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ζ, (Q i).observed n ζ ∂P.targetLaw n) - (Q i).centre)) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance ((Q i).observed n)
      ((Q j).observed n) (P.targetLaw n)) atTop (𝓝 (C i j))) := by
  rw [targetStoppedCov_eq h Q]
  intro C G
  obtain ⟨hs,hw,hm,hscale⟩ := jointStoppedCLT S hrev hH (fun i => (Q i).lift)
  have hP := P.measurePreserving_inputs
  have he (i n) : (Q i).observed n ∘ P.inputs n = (Q i).lift.observed S n :=
    funext ((Q i).observed_inputs _)
  refine ⟨hs,?_,?_,?_,?_,?_⟩
  · refine targetLaw_convergence P ?_ ?_ hw
    · exact fun n => (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
        (Measurable.of_eval (fun i => (Q i).measurable_scaled n))
    · intro n ω
      simp only [TargetStoppedReport.scaled_inputs]
  · intro k j
    have hprod (n) : Measurable (fun ζ => ∏ a, (Q (j a)).scaled n ζ) :=
      Finset.measurable_fun_prod _ fun a _ => (Q (j a)).measurable_scaled n
    obtain ⟨hi,hg,hl⟩ := hm.mixed k j
    refine ⟨fun n => ?_,hg,hl.congr fun n => ?_⟩
    · apply ((hP n).integrable_comp (hprod n).aestronglyMeasurable).mp
      simpa only [Function.comp_def,TargetStoppedReport.scaled_inputs] using hi n
    · rw [← (hP n).map_eq,integral_map (hP n).measurable.aemeasurable
        (hprod n).aestronglyMeasurable]
      simp only [TargetStoppedReport.scaled_inputs]
  · intro i n
    rw [← (hP n).map_eq, memLp_map_measure_iff ((Q i).measurable_observed n).aestronglyMeasurable
      (hP n).measurable.aemeasurable, he]
    exact hscale.memLp i n
  · intro i
    refine (hscale.bias i).congr fun n => ?_
    rw [← (hP n).map_eq, integral_map (hP n).measurable.aemeasurable
      ((Q i).measurable_observed n).aestronglyMeasurable, (Q i).centre_eq]
    simp only [TargetStoppedReport.observed_inputs]
  · intro i j
    refine (hscale.covariance i j).congr fun n => ?_
    rw [← (hP n).map_eq, covariance_map ((Q i).measurable_observed n).aestronglyMeasurable
      ((Q j).measurable_observed n).aestronglyMeasurable (hP n).measurable.aemeasurable,he,he]

end ParticleReview
