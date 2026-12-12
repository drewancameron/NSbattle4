module

public import EvidenceProjection
public import StoppingConsistency
import Mathlib.Probability.HasLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.ProjIcc

/-! # Recovering the uncapped stopped law from the continuous polygon limit -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NestedSampling

/-- Slutsky evaluation when the row space varies. Both inputs of each pair
are pulled back by the same coordinate of the product of the row laws. -/
theorem continuous_comp_slutsky_rows
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {E : Type*} [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E} {Y : (n : ℕ) → Ω n → ℝ}
    {c : ℝ} {g : E × ℝ → ℝ} (hg : Continuous g)
    (hX : TendstoInDistribution X atTop Z μ ν) (hY : ∀ n, Measurable (Y n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |Y n ω - c|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => g (X n ω, Y n ω)) atTop (fun ω => g (Z ω, c)) μ ν := by
  let P := Measure.infinitePi μ
  have he (n : ℕ) : HasLaw (Function.eval n) (μ n) P := (measurePreserving_eval_infinitePi μ n).hasLaw
  have hX' : TendstoInDistribution (fun n ω => X n (ω n)) atTop Z (fun _ => P) ν := by
    refine ⟨fun n => ((hasLaw_map (hX.forall_aemeasurable n)).fun_comp (he n)).aemeasurable,
      hX.aemeasurable_limit, ?_⟩
    apply hX.tendsto.congr
    intro n
    exact Subtype.ext ((hasLaw_map (hX.forall_aemeasurable n)).fun_comp (he n)).map_eq.symm
  have hc' : TendstoInMeasure P (fun n ω => Y n (ω n)) atTop (fun _ => c) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    apply (hc ε hε).congr
    intro n
    exact ((he n).measure_eq (measurableSet_le measurable_const
      ((continuous_abs.measurable.comp ((hY n).sub_const c))))).symm
  have hjoint := hX'.continuous_comp_prodMk_of_tendstoInMeasure_const hg hc'
    (fun n => ((hY n).comp (measurable_pi_apply n)).aemeasurable)
  have hmeas (n : ℕ) := hg.measurable.comp_aemeasurable ((hX.forall_aemeasurable n).prodMk (hY n).aemeasurable)
  refine ⟨hmeas, hjoint.aemeasurable_limit, hjoint.tendsto.congr fun n => ?_⟩
  exact Subtype.ext ((hasLaw_map (hmeas n)).comp (he n)).map_eq


variable {d m l : ℕ} {M : Model d} {F : Tests M m l} {H : ℝ}
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}

private theorem gaussian_evidence_marginal (hg : GaussianPathLaw M F H ν) (u : ClockInterval H) :
    ν.toMeasure.map (fun w => w u .evidence) =
      gaussianReal 0 (limitCov M F u .evidence u .evidence).toNNReal := by
  simpa using (hg.2 1 (fun _ => u) (fun _ => .evidence) (fun _ => 1)).2

/-- At the capped stopping time the challenge polygon agrees with the completed
evidence fluctuation, including a possibly off-grid terminal time H. -/
private theorem polygon_stopped (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) :
    (polygon H (n+2) (fluctuation M F n ω)
      (min ((stopIndex M.toSamplerData n ω δ : ℝ) / population n) H)) .evidence =
        cappedStoppedError M δ H n ω := by
  rw [cappedStoppedError_eq_fluctuation M F]
  rcases le_total ((stopIndex M.toSamplerData n ω δ : ℝ) / population n) H with h | h
  · rw [min_eq_left h, polygon_grid]
  · simp [min_eq_right h, polygon]

/-- Evaluate the continuous polygon at the capped random event time and take
the evidence marginal of the same joint Gaussian law. -/
theorem cappedStoppedError_limit_of_polygon
    (hg : GaussianPathLaw M F H ν)
    (hp : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue)
    {δ t : ℝ} (ht : 0 ≤ t) (htH : t ≤ H)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(stopIndex M.toSamplerData n ω δ : ℝ) / population n - t|}) atTop (𝓝 0)) :
    TendstoInDistribution (cappedStoppedError M δ H) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (limitCov M F t .evidence t .evidence).toNNReal) := by
  obtain ⟨W, V, hW, hV, _, _, hw⟩ := hp
  let g (p : LimitPaths H (Coord m l) × ℝ) : ℝ :=
    p.1 (projIcc 0 H (ht.trans htH) p.2) .evidence
  have hgc : Continuous g := (continuous_apply _).comp
    (continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := ht.trans htH)).comp continuous_snd)))
  have htime (n : ℕ) : Measurable (fun ω => (stopIndex M.toSamplerData n ω δ : ℝ) / population n) :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_stopIndex _ n δ)).div_const _
  have h := continuous_comp_slutsky_rows hgc hw htime hc
  let u : ClockInterval H := ⟨t, ht, htH⟩
  have h' : TendstoInDistribution (cappedStoppedError M δ H) atTop (fun w => w u .evidence)
      (runLaw M.toSamplerData) ν.toMeasure := by
    apply h.congr
    · intro n
      filter_upwards [hW n] with ω hω
      let s := (stopIndex M.toSamplerData n ω δ : ℝ) / population n
      let a := projIcc 0 H (ht.trans htH) s
      have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity)
      have ha : (a : ℝ) = min s H := by
        simp [a, coe_projIcc, min_comm H s, max_eq_right (le_min hs (ht.trans htH))]
      change W n ω a .evidence = _
      rw [hω a, ha, polygon_stopped]
    · filter_upwards [hV] with w hw'
      dsimp [g]
      rw [projIcc_of_mem _ (show t ∈ Icc 0 H from ⟨ht, htH⟩), hw']
      simp [pathValue, u, ht, htH]
  refine ⟨h'.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! h'.tendsto using 2
  simp [gaussian_evidence_marginal hg u, u]


/-- The signed gap at an event is an exact linear combination of two
coordinates of the fluctuation at that grid time. -/
theorem scaled_stoppingGap_grid (M : Model d) (F : Tests M m l) (n k : ℕ)
    (ω : Noise M.toSamplerData n) (δ : ℝ) :
    let s := (k : ℝ) / population n
    Real.sqrt (population n) * (stoppingGap M n ω δ k - stoppingGapCentre M δ s) =
      (1+δ) * r s * fluctuation M F n ω s (.live F.likelihoodIndex) -
        δ * fluctuation M F n ω s .evidence := by
  intro s
  have hw : remainingWeight n k = r s := by simp [remainingWeight, r, s, population, neg_div]
  have hgrid : completed n s = k := completed_grid n k
  simp only [stoppingGap, stoppingGapCentre, fluctuation, observation, centre,
    F.likelihood_eq, hgrid, total, liveRemainder, hw, fluidLiveMean,
    show M.toSamplerData.likelihood = M.likelihood by rfl,
    ← deadCentre_add_remainderCentre M s, remainderCentre]
  field_simp [show r s ≠ 0 from (Real.exp_pos _).ne']
  ring

private theorem scaled_polygon_norm_tail
    {W : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l)}
    {V : LimitPaths H (Coord m l) → LimitPaths H (Coord m l)}
    (hw : TendstoInDistribution W atTop V (runLaw M.toSamplerData) ν.toMeasure)
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | η ≤ (1 / Real.sqrt (population n)) * (C * ‖W n ω‖)}) atTop (𝓝 0) := by
  let b (n : ℕ) := 1 / Real.sqrt (population n)
  have hb : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(fun (_ : Noise M.toSamplerData n) => b n) ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_quadrature_error_bound.eventually_lt_const hε)] with n hn
    have hsmall : ¬ ε ≤ |b n| := by
      rw [abs_of_nonneg (show 0 ≤ b n by dsimp [b]; positivity)]
      exact hn.not_ge
    simp [hsmall]
  have h := continuous_comp_slutsky_rows
    (g := fun p : LimitPaths H (Coord m l) × ℝ => p.2 * (C * ‖p.1‖))
    (by fun_prop) hw (fun n => measurable_const (a := b n)) hb
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (isClosed_Ici (a := η))
  simp only [ProbabilityMeasure.coe_mk, zero_mul, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_notMem (show (0 : ℝ) ∉ Ici η from not_le.mpr hη)] at hi
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  convert hi using 2
  funext n
  exact (Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ici).symm

/-- Weak convergence of the challenge polygon already gives uniform consistency
of the strict stopping gap on the event grid. -/
theorem stoppingGapConsistent_of_polygon
    (hp : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue)
    {δ : ℝ} (hδ : 0 < δ) : StoppingGapConsistent M δ H := by
  obtain ⟨W, V, hW, _, _, _, hw⟩ := hp
  intro η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (scaled_polygon_norm_tail hw (1+2*δ) hη) (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  filter_upwards [hW n] with ω hω
  rintro ⟨k, hk, herr⟩
  let s := (k : ℝ) / population n
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity)
  let u : ClockInterval H := ⟨s, hs, hk⟩
  have hb (c : Coord m l) : |fluctuation M F n ω s c| ≤ ‖W n ω‖ := by
    have hu := hω u
    change W n ω u = polygon H (n+2) (fluctuation M F n ω) ((k : ℝ) / population n) at hu
    rw [polygon_grid] at hu
    simpa only [hu, Real.norm_eq_abs] using
      (norm_le_pi_norm _ c).trans ((W n ω).norm_coe_le_norm u)
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hroot : 0 < Real.sqrt (population n) := by unfold population; positivity
  have hscaled := congrArg abs (scaled_stoppingGap_grid M F n k ω δ)
  change _ = |(1+δ) * r s * fluctuation M F n ω s (.live F.likelihoodIndex) -
      δ * fluctuation M F n ω s .evidence| at hscaled
  rw [abs_mul, abs_of_pos hroot] at hscaled
  have hbound : Real.sqrt (population n) * |stoppingGap M n ω δ k - stoppingGapCentre M δ s| ≤
      (1+2*δ) * ‖W n ω‖ := calc
    _ = _ := hscaled
    _ ≤ _ := abs_sub _ _
    _ ≤ (1+δ) * ‖W n ω‖ + δ * ‖W n ω‖ := by
      simp only [abs_mul, abs_of_pos hδ, abs_of_pos (show 0 < 1+δ by linarith),
        abs_of_pos (show 0 < r s from Real.exp_pos _)]
      gcongr
      · exact mul_le_of_le_one_right (by linarith) hr
      · exact hb _
      · exact hb _
    _ = _ := by ring
  change η ≤ (1 / Real.sqrt (population n)) * _
  rw [one_div_mul_eq_div, le_div_iff₀ hroot, mul_comm]
  exact (mul_le_mul_of_nonneg_left herr hroot.le).trans hbound

/-- The fixed-horizon Gaussian law and uniform weak polygon limit imply the
challenge's entire uncapped stopping conclusion. -/
theorem stoppedEvidenceCLT_of_polygon (hg : GaussianPathLaw M F H ν)
    (hp : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue) :
    StoppedEvidenceCLT M F H := by
  apply stoppedEvidenceCLT_of_gapConsistent M F H (fun _ hδ => stoppingGapConsistent_of_polygon hp hδ)
  intro δ hδ t ht heq htH
  exact cappedStoppedError_limit_of_polygon hg hp ht.le htH.le
    (tendsto_stopIndex_of_gapConsistent M hδ ht htH heq (stoppingGapConsistent_of_polygon hp hδ))

end NestedSampling
