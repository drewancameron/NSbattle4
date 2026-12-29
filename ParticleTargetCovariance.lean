module

public import ParticleTargetResponse

/-! # Native target covariance of completed totals and strict reports

The matrix is computed from the target prior, the target mass and the
attempt kernels. Its initial term remains present when one terminal time
is zero. The integrated term runs to the earlier endpoint as in G5.61. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : RankPresentation S E) {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

/-- Every rank presentation comes with its own target attempt laws. -/
def targetAttemptKernel (i : Fin M.T) : Kernel E E where
  toFun y := (M.toSamplerData.proposal.prod unitDraw).map (P.draw i y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
    have hm (y : E) : Measurable (P.draw i y) := (P.measurable_draw i).of_uncurry_left
    simp_rw [Measure.map_apply (hm _) hU]
    exact measurable_measure_prodMk_left ((P.measurable_draw i) hU)

theorem realizes_targetAttemptKernel :
    P.Realizes P.prior P.likelihood (targetAttemptKernel P) :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

def targetTestCov (avg : (E → ℝ) → ℝ) (f g : E → ℝ) : ℝ :=
  avg (fun y => f y * g y) - avg f * avg g

def targetDrivingCov (t : ℝ) (U : ℝ → E → ℝ) (v : ℝ) (V : ℝ → E → ℝ) : ℝ :=
  targetTestCov (fun g => ∫ y, g y ∂P.prior) (U 0) (V 0) +
    ∫ s in Ioo 0 (min t v), targetTestCov (targetFluidMean P s) (U s) (V s)

def targetReportCov (K : Fin M.T → Kernel E E)
    (Q : Fin p → TargetReport E H) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => targetDrivingCov P (Q i).time ((Q i).nativeCurve P K)
    (Q j).time ((Q j).nativeCurve P K)

theorem targetDrivingCov_eq {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    {U V : ℝ → E → ℝ} (hU : ∀ s, Measurable (U s)) (hV : ∀ s, Measurable (V s))
    {F G : ℝ → Point d → ℝ} (hF : ∀ s ∈ Icc 0 t, U s ∘ P.encode = F s)
    (hG : ∀ s ∈ Icc 0 v, V s ∘ P.encode = G s) :
    targetDrivingCov P t U v V = generalDrivingCov M t (F 0) F v (G 0) G := by
  have he {f : E → ℝ} (hf : Measurable f) :
      (∫ y, f y ∂P.prior) = ∫ x, (f ∘ P.encode) x ∂M.prior :=
    integral_map P.measurable_encode.aemeasurable hf.aestronglyMeasurable
  have hprod (s) (hs : s ∈ Icc 0 t) (hu : s ∈ Icc 0 v) :
      (fun y => U s y * V s y) ∘ P.encode = fun x => F s x * G s x := by
    rw [← hF s hs,← hG s hu]
    rfl
  have hm (s) : Measurable (fun y => U s y * V s y) := (hU s).mul (hV s)
  unfold targetDrivingCov generalDrivingCov
  congr 1
  · rw [targetTestCov, testCov, he (hm _), he (hU _), he (hV _),
      hprod 0 ⟨le_rfl,ht⟩ ⟨le_rfl,hv⟩,hF 0 ⟨le_rfl,ht⟩,hG 0 ⟨le_rfl,hv⟩]
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hst : s ∈ Icc 0 t := ⟨hs.1.le,hs.2.le.trans (min_le_left _ _)⟩
    have hsv : s ∈ Icc 0 v := ⟨hs.1.le,hs.2.le.trans (min_le_right _ _)⟩
    rw [targetTestCov,testCov,targetFluidMean_eq P _ (hm _),
      targetFluidMean_eq P _ (hU _),targetFluidMean_eq P _ (hV _),
      hprod s hst hsv,hF s hst,hG s hsv]

theorem targetReportCov_eq (h : P.Realizes π L K) (Q : Fin p → TargetReport E H)
    (hQ : ∀ i, (Q i).Supported P) :
    targetReportCov P K Q = reportCov S (fun i => (Q i).lift P) := by
  ext i j
  exact targetDrivingCov_eq P (Q i).time.2.1 (Q j).time.2.1
    ((Q i).measurable_nativeCurve P (P.realizes_markov h))
    ((Q j).measurable_nativeCurve P (P.realizes_markov h))
    (fun _ hs => (Q i).nativeCurve_encode P h (hQ i) hs)
    (fun _ hs => (Q j).nativeCurve_encode P h (hQ j) hs)

/-- All capped reports and completed totals, with optional strictly
supported record coordinates. The matrix uses only target operations with the kernels realized by P.
For the canonical attempt kernels use `realizes_targetAttemptKernel P`. -/
theorem nativeJointCLT (hrev : S.Reversible) (h : P.Realizes π L K)
    (hH : 0 ≤ H) (Q : Fin p → TargetReport E H) (hQ : ∀ i, (Q i).Supported P) :
    let C := targetReportCov P K Q
    let G := multivariateGaussian 0 C
    C.PosSemidef ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetValue P (Q i) n ζ))
      atTop id P.targetLaw G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ζ => ∏ a, targetValue P (Q (j a)) n ζ) (P.targetLaw n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ζ, ∏ a, targetValue P (Q (j a)) n ζ ∂P.targetLaw n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (targetStatistic P (Q i) n) 2 (P.targetLaw n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ζ, targetStatistic P (Q i) n ζ ∂P.targetLaw n) - targetCentre P (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (targetStatistic P (Q i) n)
      (targetStatistic P (Q j) n) (P.targetLaw n)) atTop (𝓝 (C i j))) := by
  rw [targetReportCov_eq P h Q hQ]
  exact targetJointCLT P hrev hH Q

end ParticleReview
