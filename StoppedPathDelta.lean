module

public import Solution
public import StoppedEvidenceLLN
public import StoppingPath
import Mathlib.Analysis.Calculus.DSlope

/-! # Joint evaluation of the crossing-time fluctuation and a path observable

The signed secant of the deterministic gap is evaluated at the same event as the
polygon and the physical overshoot. Its diagonal value is the crossing derivative.
The output may retain any continuous observation of the common polygon. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling

/-- Append a real statistic converging to a constant on the same physical rows. -/
theorem prodMk_real_slutsky_rows
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E} {Y : (n : ℕ) → Ω n → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X atTop Z μ ν) (hm : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |Y n ω - c|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop (fun w => (Z w, c)) μ ν := by
  apply tendstoInDistribution_of_row_perturbation
    (hX.continuous_comp (g := fun x => (x,c)) (by fun_prop))
    (fun n => (hm n).prodMk (hY n)) (fun n => (hm n).prodMk measurable_const)
  intro ε hε
  simpa [Prod.norm_def, Real.norm_eq_abs] using hc ε hε

variable {d m l : ℕ}

/-- Physical time of the first uncapped strict hit. -/
def firstHitTime (M : Model d) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (stopIndex M.toSamplerData n ω δ : ℝ) / population n

theorem measurable_firstHitTime (M : Model d) (δ : ℝ) (n : ℕ) :
    Measurable (firstHitTime M δ n) :=
  ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_stopIndex _ n δ)).div_const _

/-- The physical polygon, including the shortened terminal cell. -/
def observationPolygon (M : Model d) (F : Tests M m l) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : LimitPaths H (Coord m l) :=
  polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω)

theorem measurable_observationPolygon (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (n : ℕ) : Measurable (observationPolygon M F H n) :=
  measurable_polygonPath (by omega) _ (fun s hs j => (measurable_pi_apply j).comp
    ((finiteJumpExpansion_fluctuation M F hH id n).measurable_value ⟨s,hs⟩))

theorem observationPolygon_clt_of_uniformWeak (M : Model d) (F : Tests M m l) {H : ℝ}
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hp : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue) :
    TendstoInDistribution (observationPolygon M F H) atTop id (runLaw M.toSamplerData) ν.toMeasure := by
  obtain ⟨W,V,hW,hV,_,_,hw⟩ := hp
  apply hw.congr
  · intro n
    filter_upwards [hW n] with ω hω
    exact ContinuousMap.ext (hω ·)
  · filter_upwards [hV] with w hw
    ext s i
    simpa [pathValue,s.2] using congrFun (hw s) i

private theorem continuous_gap_secant (M : Model d) (δ t c : ℝ)
    (hd : HasDerivAt (stoppingGapCentre M δ) (-c) t) :
    Continuous (dslope (stoppingGapCentre M δ) t) := by
  have h : stoppingGapCentre M δ = fun u => (1+δ)*remainderCentre M u - δ*M.evidence := by
    funext u
    unfold stoppingGapCentre
    rw [← deadCentre_add_remainderCentre M u]
    ring
  exact continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
    ⟨by rw [h]; exact (((continuous_remainderCentre M).const_mul _).sub continuous_const).continuousOn,
     hd.differentiableAt⟩)

private theorem gap_secant_ne_zero (M : Model d) {δ t c u : ℝ} (hδ : 0 < δ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hc : 0 < c) (hd : HasDerivAt (stoppingGapCentre M δ) (-c) t) :
    dslope (stoppingGapCentre M δ) t u ≠ 0 := by
  rcases eq_or_ne u t with rfl | h
  · simpa [hd.deriv] using hc.ne'
  rw [dslope_of_ne _ h, slope_def_field]
  apply div_ne_zero _ (sub_ne_zero.mpr h)
  apply sub_ne_zero.mpr
  intro he
  apply h
  apply (strictAntiOn_remainderCentre M).injOn hu ht
  unfold stoppingGapCentre at he
  have he' : (1+δ) * (remainderCentre M u - remainderCentre M t) = 0 := by
    linear_combination he + δ * (deadCentre_add_remainderCentre M u) -
      δ * (deadCentre_add_remainderCentre M t)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (by linarith))

set_option maxHeartbeats 2000000 in
/-- First-passage delta method on the physical rows. A continuous observable of
the polygon can be retained jointly with the root-population scaled first hit. -/
theorem firstHitTime_joint_observable (M : Model d) (F : Tests M m l)
    {δ t H c : ℝ} (hδ : 0 < δ) (ht : 0 < t) (htH : t < H)
    (heq : remainderCentre M t = δ * deadCentre M t)
    (hc : 0 < c) (hd : HasDerivAt (stoppingGapCentre M δ) (-c) t)
    (ho : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |Real.sqrt (population n) * stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ)|})
      atTop (𝓝 0))
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hp : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
      (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue)
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (B : LimitPaths H (Coord m l) × ClockInterval H → E) (hB : Continuous B)
    (Y : (n : ℕ) → Noise M.toSamplerData n → E) (hY : ∀ n, Measurable (Y n))
    (hmatch : ∀ n ω (hu : firstHitTime M δ n ω ≤ H),
      Y n ω = B (observationPolygon M F H n ω,
        ⟨firstHitTime M δ n ω, div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity), hu⟩)) :
    let u : ClockInterval H := ⟨t, ht.le, htH.le⟩
    TendstoInDistribution (fun n ω => (Real.sqrt (population n) * (firstHitTime M δ n ω - t), Y n ω))
      atTop (fun w => (((1+δ)*r t*w u (.live F.likelihoodIndex) - δ*w u .evidence)/c, B (w,u)))
      (runLaw M.toSamplerData) ν.toMeasure := by
  intro u
  let P := observationPolygon M F H
  let T := firstHitTime M δ
  let R := fun n (ω : Noise M.toSamplerData n) =>
    Real.sqrt (population n) * stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ)
  have hH := ht.le.trans htH.le
  have hmP := measurable_observationPolygon M F hH
  have hmT := measurable_firstHitTime M δ
  have hmR (n : ℕ) : Measurable (R n) := by
    have hj (j : ℕ) : Measurable (fun ω => stoppingGap M n ω δ j) :=
      (measurable_liveRemainder M.toSamplerData n j).sub ((measurable_deadSum M.toSamplerData n j).const_mul δ)
    exact ((measurable_from_prod_countable_left (f := fun p : Noise M.toSamplerData n × ℕ =>
      stoppingGap M n p.1 δ p.2) hj).comp (measurable_id.prodMk (measurable_stopIndex _ n δ))).const_mul _
  have hPT := prodMk_real_slutsky_rows (observationPolygon_clt_of_uniformWeak M F hp) hmP hmT
    (fun _ => stopIndexLLN M hδ ht heq)
  have hPTR := prodMk_real_slutsky_rows hPT (fun n => (hmP n).prodMk (hmT n)) hmR
    (c := 0) (by simpa only [sub_zero] using ho)
  let U := projIcc 0 H hH
  let slope := dslope (stoppingGapCentre M δ) t
  let D := fun p : (LimitPaths H (Coord m l) × ℝ) × ℝ =>
    let s := U p.1.2
    let v := p.1.1 s
    ((p.2 - ((1+δ)*r s*v (.live F.likelihoodIndex) - δ*v .evidence)) / slope s,
      B (p.1.1,s))
  have hU : Continuous U := continuous_projIcc
  have hs := continuous_gap_secant M δ t c hd
  have hn (s : ClockInterval H) : slope s ≠ 0 := gap_secant_ne_zero M hδ ht.le s.2.1 hc hd
  have hD : Continuous D := by
    dsimp only [D]
    apply Continuous.prodMk
    · apply Continuous.div
      · unfold r
        fun_prop
      · exact hs.comp (continuous_subtype_val.comp (hU.comp (continuous_snd.comp continuous_fst)))
      · exact fun p => hn _
    · exact hB.comp ((continuous_fst.comp continuous_fst).prodMk (hU.comp (continuous_snd.comp continuous_fst)))
  have hlim := hPTR.continuous_comp hD
  have hlim' : TendstoInDistribution (fun n ω => D ((P n ω,T n ω),R n ω)) atTop
      (fun w => (((1+δ)*r t*w u (.live F.likelihoodIndex) - δ*w u .evidence)/c, B (w,u)))
      (runLaw M.toSamplerData) ν.toMeasure := by
    apply hlim.congr (fun n => EventuallyEq.rfl)
    apply ae_of_all
    intro w
    have hu : U t = u := projIcc_of_mem _ u.2
    simp [D,hu,slope,u,hd.deriv]
    ring
  apply tendstoInDistribution_of_row_perturbation hlim'
    (fun n => (((hmT n).sub_const t).const_mul _).prodMk (hY n))
    (fun n => hD.measurable.comp (((hmP n).prodMk (hmT n)).prodMk (hmR n)))
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (stopIndexLLN M hδ ht heq (sub_pos.mpr htH)) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra hbad
  have hsmall : |T n ω - t| < H-t := lt_of_not_ge hbad
  have htime : T n ω ≤ H := by linarith [(le_abs_self (T n ω-t)).trans_lt hsmall]
  let s : ClockInterval H := ⟨T n ω, div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity), htime⟩
  have hUeq : U (T n ω) = s := projIcc_of_mem _ s.2
  have hv : P n ω s = fluctuation M F n ω s := polygon_grid n _ H _
  have hg := scaled_stoppingGap_grid M F n (stopIndex M.toSamplerData n ω δ) ω δ
  have hsec : (T n ω-t) * slope s = stoppingGapCentre M δ s := by
    simpa only [slope, smul_eq_mul, show stoppingGapCentre M δ t = 0 from sub_eq_zero.mpr heq, sub_zero]
      using sub_smul_dslope (stoppingGapCentre M δ) t (s:ℝ)
  have ha : (Real.sqrt (population n) * (T n ω - t), Y n ω) = D ((P n ω,T n ω),R n ω) := by
    dsimp only [D]
    rw [hUeq, hv, ← hmatch n ω htime]
    congr 1
    apply (eq_div_iff (hn s)).mpr
    rw [mul_assoc, hsec]
    dsimp only [R]
    change Real.sqrt (population n) * (stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ) - stoppingGapCentre M δ s) = (1+δ)*r s*fluctuation M F n ω s _ -
      δ * fluctuation M F n ω s _ at hg
    rw [← hg, mul_sub]
    ring
  change ε ≤ ‖(Real.sqrt (population n) * (T n ω - t), Y n ω) - D ((P n ω,T n ω),R n ω)‖ at hω
  simp [ha,hε.not_ge] at hω

end NestedSampling
