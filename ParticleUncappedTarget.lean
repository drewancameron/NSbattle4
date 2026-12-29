module

public import ParticleUncappedLaw
public import ParticleTargetCovariance

/-! # A3. First strict clearance on the target input law

All unbounded searches, marks and centres are evaluated on the target.
The covariance uses the transported marks for arbitrary record entries,
or native responses for supported records and all other entries.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : RankPresentation S E) {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

/-- A successful target search takes the first completed event with all
live masses strictly smaller than the cutoff. A non-hit returns zero. -/
def targetUncappedStatistic (q : TargetReport E H) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M E n) : ℝ :=
  match q.kind with
  | .threshold i => firstStrictValue n q.time (P.targetCurrentMass n ζ)
      (fun j => P.targetLiveMean n ζ j q.mark) i
  | _ => targetStatistic P q n ζ

def targetUncappedValue (q : TargetReport E H) (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) :
    ℝ := Real.sqrt (population n) * (targetUncappedStatistic P q n ζ - targetCentre P q)

theorem measurable_targetUncappedStatistic (q : TargetReport E H) (n : ℕ) :
    Measurable (targetUncappedStatistic P q n) := by
  change Measurable (fun ζ => targetUncappedStatistic P q n ζ)
  unfold targetUncappedStatistic
  cases q.kind with
  | threshold i =>
    exact measurable_firstStrictValue n q.time (P.measurable_targetCurrentMass n)
      (fun j => P.measurable_targetLiveMean n j q.measurable) i
  | record | total => exact measurable_targetStatistic P q n

theorem measurable_targetUncappedValue (q : TargetReport E H) (n : ℕ) :
    Measurable (targetUncappedValue P q n) :=
  ((measurable_targetUncappedStatistic P q n).sub_const _).const_mul _

theorem targetUncappedStatistic_inputs (q : TargetReport E H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    targetUncappedStatistic P q n (P.inputs n ω) = uncappedStatistic S (q.lift P) n ω := by
  have hq : P.targetCurrentMass n (P.inputs n ω) = S.currentMass n ω :=
    funext (P.targetCurrentMass_inputs n ω)
  unfold targetUncappedStatistic uncappedStatistic
  rw [show (q.lift P).kind = q.kind from rfl]
  cases q.kind with
  | threshold i => simp only [hq,P.targetLiveMean_inputs,TargetReport.lift]
  | record | total => exact targetStatistic_inputs P q n ω

theorem targetUncappedValue_inputs (q : TargetReport E H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    targetUncappedValue P q n (P.inputs n ω) = uncappedValue S (q.lift P) n ω := by
  rw [targetUncappedValue,targetUncappedStatistic_inputs,targetCentre_eq,uncappedValue]

/-- The bounded reports for an arbitrary rank presentation, jointly with
ordinary records and exact completed totals, use all target inputs. -/
theorem targetUncappedJointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → TargetReport E H)
    (hbounded : ∀ i, (Q i).kind ≠ .threshold 0) :
    let K := reportCov S (fun i => (Q i).lift P)
    let G := multivariateGaussian 0 K
    K.PosSemidef ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ))
      atTop id P.targetLaw G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ζ => ∏ a, targetUncappedValue P (Q (j a)) n ζ) (P.targetLaw n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ζ, ∏ a, targetUncappedValue P (Q (j a)) n ζ ∂P.targetLaw n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (targetUncappedStatistic P (Q i) n) 2 (P.targetLaw n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ζ, targetUncappedStatistic P (Q i) n ζ ∂P.targetLaw n) - targetCentre P (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (targetUncappedStatistic P (Q i) n)
      (targetUncappedStatistic P (Q j) n) (P.targetLaw n)) atTop (𝓝 (K i j))) := by
  intro K G
  obtain ⟨hs,hw,hm,hi,hb,hc⟩ := uncappedJointCLT S hrev hH (fun i => (Q i).lift P) hbounded
  have hP := P.measurePreserving_inputs
  have hX (n : ℕ) : Measurable (fun ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ)) :=
    (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
      (Measurable.of_eval (fun i => measurable_targetUncappedValue P (Q i) n))
  have he (i n) : targetUncappedStatistic P (Q i) n ∘ P.inputs n = uncappedStatistic S ((Q i).lift P) n :=
    funext (targetUncappedStatistic_inputs P _ _)
  refine ⟨hs,⟨fun n => (hX n).aemeasurable,aemeasurable_id,hw.tendsto.congr fun n => ?_⟩,
    ?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (runLaw M.toSamplerData n).map _ =
      (P.targetLaw n).map (fun ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ))
    rw [← (hP n).map_eq, Measure.map_map (hX n) (hP n).measurable]
    congr 1
    funext ω
    simp only [Function.comp_apply, targetUncappedValue_inputs]
  · intro k j
    have hprod (n) : Measurable (fun ζ => ∏ a, targetUncappedValue P (Q (j a)) n ζ) :=
      Finset.measurable_fun_prod _ fun _ _ => measurable_targetUncappedValue P _ _
    refine ⟨fun n => ?_,(hm k j).2.1,(hm k j).2.2.congr fun n => ?_⟩
    · apply ((hP n).integrable_comp (hprod n).aestronglyMeasurable).mp
      simpa only [Function.comp_def,targetUncappedValue_inputs] using (hm k j).1 n
    · rw [← (hP n).map_eq,integral_map (hP n).measurable.aemeasurable
        (hprod n).aestronglyMeasurable]
      simp only [targetUncappedValue_inputs]
  · intro i n
    rw [← (hP n).map_eq, memLp_map_measure_iff
      (measurable_targetUncappedStatistic P _ _).aestronglyMeasurable
      (hP n).measurable.aemeasurable, he]
    exact hi i n
  · intro i
    apply (hb i).congr
    intro n
    rw [← (hP n).map_eq, integral_map (hP n).measurable.aemeasurable
      (measurable_targetUncappedStatistic P _ _).aestronglyMeasurable, targetCentre_eq]
    simp only [targetUncappedStatistic_inputs]
  · intro i j
    apply (hc i j).congr
    intro n
    rw [← (hP n).map_eq, covariance_map (measurable_targetUncappedStatistic P _ _).aestronglyMeasurable
      (measurable_targetUncappedStatistic P _ _).aestronglyMeasurable (hP n).measurable.aemeasurable,
      he,he]

/-- Actual uncapped time coordinates on the target require separate
almost sure existence on that target at every population. -/
theorem targetUncappedWeak (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → TargetReport E H)
    (hfinite : ∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time) :
    (∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time ∧
        (∀ k < j, r (Q i).time ≤ P.targetCurrentMass n ζ k) ∧
        targetUncappedStatistic P (Q i) n ζ = j / population n) ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ))
      atTop id P.targetLaw (multivariateGaussian 0 (reportCov S (fun i => (Q i).lift P))) := by
  constructor
  · intro i hi n
    filter_upwards [hfinite i hi n] with ζ hζ
    obtain ⟨j,hj,hs,he⟩ := firstStrictValue_first n (Q i).time (P.targetCurrentMass n ζ)
      (fun j => P.targetLiveMean n ζ j (Q i).mark) 0 hζ
    refine ⟨j,hj,hs,?_⟩
    rw [targetUncappedStatistic,hi]
    exact he
  have hP := P.measurePreserving_inputs
  have hf (i) (hi : (Q i).kind = .threshold 0) (n) : ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (Q i).time := by
    filter_upwards [(hP n).quasiMeasurePreserving.ae (hfinite i hi n)] with ω hω
    obtain ⟨j,hj⟩ := hω
    exact ⟨j,by simpa only [P.targetCurrentMass_inputs] using hj⟩
  have hw := (uncappedWeak S hrev hH (fun i => (Q i).lift P) hf).2
  have hX (n : ℕ) : Measurable (fun ζ =>
      WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ)) :=
    (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
      (Measurable.of_eval (fun i => measurable_targetUncappedValue P (Q i) n))
  refine ⟨fun n => (hX n).aemeasurable,aemeasurable_id,hw.tendsto.congr fun n => ?_⟩
  apply Subtype.ext
  change (runLaw M.toSamplerData n).map _ =
    (P.targetLaw n).map (fun ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ))
  rw [← (hP n).map_eq, Measure.map_map (hX n) (hP n).measurable]
  congr 1
  funext ω
  simp only [Function.comp_apply, targetUncappedValue_inputs]

/-- With supported records, the covariance is computed entirely from
the target operations. No support restriction is imposed on the uncapped
reports or totals. -/
theorem nativeUncappedJointCLT (hrev : S.Reversible) (h : P.Realizes π L K)
    (hH : 0 ≤ H) (Q : Fin p → TargetReport E H) (hQ : ∀ i, (Q i).Supported P)
    (hbounded : ∀ i, (Q i).kind ≠ .threshold 0) :
    let C := targetReportCov P K Q
    let G := multivariateGaussian 0 C
    C.PosSemidef ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ))
      atTop id P.targetLaw G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ζ => ∏ a, targetUncappedValue P (Q (j a)) n ζ) (P.targetLaw n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ζ, ∏ a, targetUncappedValue P (Q (j a)) n ζ ∂P.targetLaw n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (targetUncappedStatistic P (Q i) n) 2 (P.targetLaw n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ζ, targetUncappedStatistic P (Q i) n ζ ∂P.targetLaw n) - targetCentre P (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (targetUncappedStatistic P (Q i) n)
      (targetUncappedStatistic P (Q j) n) (P.targetLaw n)) atTop (𝓝 (C i j))) := by
  rw [targetReportCov_eq P h Q hQ]
  exact targetUncappedJointCLT P hrev hH Q hbounded

/-- Target covariance for the joint weak limit including finite times. -/
theorem nativeUncappedWeak (hrev : S.Reversible) (h : P.Realizes π L K)
    (hH : 0 ≤ H) (Q : Fin p → TargetReport E H) (hQ : ∀ i, (Q i).Supported P)
    (hfinite : ∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time) :
    (∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time ∧
        (∀ k < j, r (Q i).time ≤ P.targetCurrentMass n ζ k) ∧
        targetUncappedStatistic P (Q i) n ζ = j / population n) ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetUncappedValue P (Q i) n ζ))
      atTop id P.targetLaw (multivariateGaussian 0 (targetReportCov P K Q)) := by
  rw [targetReportCov_eq P h Q hQ]
  exact targetUncappedWeak P hrev hH Q hfinite

end ParticleReview
