module

public import ParticleTargetCovariance
import all InitialPathCLT

/-! # Completed evidence with the actual target likelihood

Rank preservation controls the target likelihood on the encoded range.
No equality of the two likelihood functions or global bound off this
range is needed. The native G5.61 formula uses the target payoff at each
deletion and in the final live mean. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : RankPresentation S E) {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

theorem targetLikelihood_bounded :
    ∃ C : ℝ, ∀ x, |(P.likelihood ∘ P.encode) x| ≤ C := by
  obtain ⟨z,hz⟩ := M.minimum_zero
  refine ⟨P.likelihood (P.encode z),fun x => ?_⟩
  rw [Function.comp_apply,abs_of_nonneg (P.nonneg _),← not_lt,P.order,(M.mass_eq_zero_iff z).mpr hz]
  exact not_lt_of_ge ENNReal.toReal_nonneg

theorem targetLikelihood_pos (x : Point d) : 0 < P.likelihood (P.encode x) := by
  obtain ⟨y,hy⟩ := M.exists_potential_gt x
  exact (P.nonneg _).trans_lt ((P.order _ _).mpr ((M.mass_lt_iff_potential_lt _ _).mpr hy))

/-- Push a row law through the target initial encoding. -/
theorem targetLaw_convergence {R : Type*} [TopologicalSpace R] [MeasurableSpace R]
    [OpensMeasurableSpace R] {ν : Measure R} [IsProbabilityMeasure ν]
    {X : ∀ n, Noise M.toSamplerData n → R}
    {Y : ∀ n, RankPresentation.TargetNoise M E n → R}
    (hY : ∀ n, Measurable (Y n)) (he : ∀ n ω, Y n (P.inputs n ω) = X n ω)
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution Y atTop id P.targetLaw ν := by
  refine ⟨fun n => (hY n).aemeasurable, aemeasurable_id, hX.tendsto.congr fun n => ?_⟩
  apply Subtype.ext
  change (runLaw M.toSamplerData n).map (X n) = (P.targetLaw n).map (Y n)
  rw [← (P.measurePreserving_inputs n).map_eq,
    Measure.map_map (hY n) (P.measurePreserving_inputs n).measurable,
    show Y n ∘ P.inputs n = X n from funext (he n)]

def targetTotalCov (K : Fin M.T → Kernel E E) (t : ℝ) (f : E → ℝ)
    (v : ℝ) (g : E → ℝ) : ℝ :=
  targetDrivingCov P t (targetTotalCurve P K t f) v (targetTotalCurve P K v g)

theorem targetTotalCov_eq (h : P.Realizes π L K) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) :
    targetTotalCov P K t f v g =
      generalDrivingCov M t (totalCurve S t (f ∘ P.encode) 0) (totalCurve S t (f ∘ P.encode))
        v (totalCurve S v (g ∘ P.encode) 0) (totalCurve S v (g ∘ P.encode)) :=
  targetDrivingCov_eq P ht hv (measurable_targetTotalCurve P (P.realizes_markov h) t hf)
    (measurable_targetTotalCurve P (P.realizes_markov h) v hg)
    (fun _ hs => targetTotalCurve_encode P h ht hf hs.1)
    (fun _ hs => targetTotalCurve_encode P h hv hg hs.1)

/-- Signed or nonnegative payoffs, allowing an unbounded extension off
the encoded range. The limit also includes the zero-variance case. -/
theorem targetTotal_limit (hrev : S.Reversible) (h : P.Realizes π L K)
    {t : ℝ} (ht : 0 ≤ t) {g : E → ℝ} (hg : Measurable g)
    (bg : ∃ C : ℝ, ∀ x, |(g ∘ P.encode) x| ≤ C) :
    let v := targetTotalCov P K t g t g
    let z := ∫ y, g y ∂P.prior
    let Y := P.targetTotalAt t g
    0 ≤ v ∧
    TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
      atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  rw [targetTotalCov_eq P h ht ht hg hg]
  intro v z Y
  let q := Report.total (H := t) ⟨t,ht,le_rfl⟩ _ (hg.comp P.measurable_encode) bg
  let Q : Fin 1 → Report d t := fun _ => q
  obtain ⟨hs,hw,_,_,hb,hc⟩ := jointCLT S hrev ht Q
  let R := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hR : 0 ≤ v ∧ (multivariateGaussian 0 (reportCov S Q)).map R =
      gaussianReal 0 v.toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using!
      gaussian_initial_linear_form hs (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1)
  have hz : z = ∫ x, (g ∘ P.encode) x ∂M.prior :=
    integral_map P.measurable_encode.aemeasurable hg.aestronglyMeasurable
  have hm (n) : Measurable (Y n) := P.measurable_targetTotalAt _ hg n
  have he (n) : Y n ∘ P.inputs n = statistic S q n := funext (P.targetTotalAt_inputs _ g n)
  refine ⟨hR.1,?_,(hb 0).congr fun n => ?_,(hc 0 0).congr fun n => ?_⟩
  · have hd := hw.continuous_comp R.continuous
    have hx : TendstoInDistribution (reportValue S q) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 v.toNNReal) := by
      refine ⟨hd.forall_aemeasurable,aemeasurable_id,?_⟩
      convert! hd.tendsto using 2
      simp [hR.2]
    refine targetLaw_convergence P (fun n => ((hm n).sub_const _).const_mul _) ?_ hx
    intro n ω
    rw [reportValue_eq,hz]
    exact congrArg (fun y => Real.sqrt (population n) * (y - target M q)) (congrFun (he n) ω)
  · rw [← (P.measurePreserving_inputs n).map_eq,
      integral_map (P.measurePreserving_inputs n).measurable.aemeasurable
        (hm n).aestronglyMeasurable,hz]
    simp only [Y,P.targetTotalAt_inputs]
    rfl
  · rw [← (P.measurePreserving_inputs n).map_eq,
      variance_map (hm n).aemeasurable (P.measurePreserving_inputs n).measurable.aemeasurable,
      he,← covariance_self (statistic_memLp_two S hrev q n).aestronglyMeasurable.aemeasurable]

theorem targetEvidenceCLT (hrev : S.Reversible) (h : P.Realizes π L K)
    {t : ℝ} (ht : 0 ≤ t) :
    let v := targetTotalCov P K t P.likelihood t P.likelihood
    let z := ∫ y, P.likelihood y ∂P.prior
    let Y := P.targetTotalAt t P.likelihood
    0 ≤ v ∧
    TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
      atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) :=
  targetTotal_limit P hrev h ht P.measurable_likelihood (targetLikelihood_bounded P)

end ParticleReview
