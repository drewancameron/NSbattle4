module

public import ParticleUncappedTarget
public import ParticleUncappedTime

/-! # A3. Moments of uncapped strict clearance times on target rows

Both almost sure clearance and the moment condition on the first successful
index J are imposed on the target run. The latter concerns J/N², while
the report remains the time J/N.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : RankPresentation S E) {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

/-- Clearance by C N² completed events almost surely gives both time hypotheses.
The constant can depend on the coordinate and the bound includes equality. -/
theorem targetTimeConditions_of_quadratic (Q : Fin p → TargetReport E H)
    (hclear : ∀ i, (Q i).kind = .threshold 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∀ᵐ ζ ∂P.targetLaw n, ∃ j : ℕ, (j : ℝ) ≤ C * population n ^ 2 ∧
        P.targetCurrentMass n ζ j < r (Q i).time) :
    (∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time) ∧
    (∀ i, (Q i).kind = .threshold 0 → ∀ k : ℕ, 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ζ => targetUncappedStatistic P (Q i) n ζ / population n
      MemLp X k (P.targetLaw n) ∧ lpNorm X k (P.targetLaw n) ≤ D) := by
  constructor
  · intro i hi n
    obtain ⟨_,_,h⟩ := hclear i hi
    filter_upwards [h n] with ζ hζ
    obtain ⟨j,_,hj⟩ := hζ
    exact ⟨j,hj⟩
  · intro i hi k hk
    obtain ⟨C,hC,h⟩ := hclear i hi
    refine ⟨C,?_⟩
    intro n X
    have hm : Measurable X := (measurable_targetUncappedStatistic P (Q i) n).div_const _
    have hb : ∀ᵐ ζ ∂P.targetLaw n, ‖X ζ‖ ≤ (fun _ => C) ζ := by
      filter_upwards [h n] with ζ hζ
      obtain ⟨j,hj,hq⟩ := hζ
      obtain ⟨m,_,hmin,he⟩ := firstStrictValue_first n (Q i).time (P.targetCurrentMass n ζ)
        (fun l => P.targetLiveMean n ζ l (Q i).mark) 0 ⟨j,hq⟩
      have hle : m ≤ j := le_of_not_gt fun hjm => hq.not_ge (hmin _ hjm)
      have hn : 0 < population n := by unfold population; positivity
      have hvalue : targetUncappedStatistic P (Q i) n ζ = m / population n := by
        rw [targetUncappedStatistic,hi]
        exact he
      unfold X
      rw [hvalue,div_div,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),← sq]
      exact (Nat.cast_le.mpr hle).trans hj
    have hc : MemLp (fun _ => C) k (P.targetLaw n) := memLp_const _
    refine ⟨hc.mono' hm.aestronglyMeasurable hb, ?_⟩
    apply (ENNReal.toReal_mono hc.eLpNorm_ne_top
      (eLpNorm_mono_ae_real hm.aestronglyMeasurable hb)).trans
    rw [toReal_eLpNorm,lpNorm_const' (by positivity) (by simp)]
    simp [Real.norm_of_nonneg hC]

/-- The uncapped time can be included alongside the other reports, records
and totals when its first successful event is almost surely finite and J/N²
has uniform positive integer moments. Both hypotheses use target inputs. -/
theorem targetUncappedTimeJointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → TargetReport E H)
    (hfinite : ∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time)
    (htail : ∀ i, (Q i).kind = .threshold 0 → ∀ k : ℕ, 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ζ => targetUncappedStatistic P (Q i) n ζ / population n
      MemLp X k (P.targetLaw n) ∧ lpNorm X k (P.targetLaw n) ≤ D) :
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
  have hP := P.measurePreserving_inputs
  have hf (i) (hi : (Q i).kind = .threshold 0) (n) : ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (Q i).time := by
    filter_upwards [(hP n).quasiMeasurePreserving.ae (hfinite i hi n)] with ω hω
    obtain ⟨j,hj⟩ := hω
    exact ⟨j,by simpa only [P.targetCurrentMass_inputs] using hj⟩
  have ht (i) (hi : (Q i).kind = .threshold 0) (k : ℕ) (hk : 0 < k) :
      ∃ D : ℝ, ∀ n,
        let X := fun ω => uncappedStatistic S ((Q i).lift P) n ω / population n
        MemLp X k (runLaw M.toSamplerData n) ∧ lpNorm X k (runLaw M.toSamplerData n) ≤ D := by
    obtain ⟨D,hD⟩ := htail i hi k hk
    refine ⟨D,?_⟩
    intro n X
    let Y := fun ζ => targetUncappedStatistic P (Q i) n ζ / population n
    have he : X = Y ∘ P.inputs n := by
      funext ω
      simp only [X,Y,Function.comp_apply,targetUncappedStatistic_inputs]
    obtain ⟨hy,hy'⟩ := hD n
    rw [he]
    exact ⟨hy.comp_measurePreserving (hP n),
      (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := k)
        hy.aestronglyMeasurable (hP n))).trans_le hy'⟩
  obtain ⟨hs,_,hm,hi,hb,hc⟩ := uncappedTimeJointCLT S hrev hH (fun i => (Q i).lift P) hf ht
  have he (i n) : targetUncappedStatistic P (Q i) n ∘ P.inputs n = uncappedStatistic S ((Q i).lift P) n :=
    funext (targetUncappedStatistic_inputs P _ _)
  refine ⟨hs,(targetUncappedWeak P hrev hH Q hfinite).2,?_,?_,?_,?_⟩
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

/-- The joint law and every covariance limit use native responses for
supported records, all four strict reports and completed marked totals. -/
theorem nativeUncappedTimeJointCLT (hrev : S.Reversible) (h : P.Realizes π L K)
    (hH : 0 ≤ H) (Q : Fin p → TargetReport E H) (hQ : ∀ i, (Q i).Supported P)
    (hfinite : ∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ζ ∂P.targetLaw n,
      ∃ j, P.targetCurrentMass n ζ j < r (Q i).time)
    (htail : ∀ i, (Q i).kind = .threshold 0 → ∀ k : ℕ, 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ζ => targetUncappedStatistic P (Q i) n ζ / population n
      MemLp X k (P.targetLaw n) ∧ lpNorm X k (P.targetLaw n) ≤ D) :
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
  exact targetUncappedTimeJointCLT P hrev hH Q hfinite htail

end ParticleReview
