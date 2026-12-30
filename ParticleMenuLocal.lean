module

public import ParticleMenuCell
public import ParticleMenuResidual
import ParticleAdaptiveLocalization
import SourceRateLimits

/-! # Local drift convergence under pointwise tracking of a menu oracle

For almost every observation time, the selected walk in its physical
event cell approaches the reference walk in probability. At that fixed
time, G4.29–34 controls the fluctuation over all close walks and masses.
The G5.29 fourth moment argument handles the exceptional event. Only
after the bounded Borel test is fixed do we remove its null set of times
in G4.48–51. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
  (O : MenuOracle M) {H : ℝ}

/-- At each good time the reference parameter is fixed before the radius
and the population. The comparison with the selected schedule includes
the fresh order and uses outer probability. -/
def Tracks (H : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 H), ∃ p, O.schedule s = W.schedule p ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ¬ ∃ q, A.select n (completed n s) (A.live n ω (completed n s))
        (ω.2 (completed n s)).1 = W.schedule q ∧ W.Close q p ε}) atTop (𝓝 0)

/-- Fixed-time G4.51. The only differentiability condition concerns the
strict-cut primitive of the test. No regularity of a schedule curve is
needed in this estimate. -/
theorem menuCell_convergence (E : A.Envelope H) (hsel : A.Selects W H)
    {s : ℝ} (hs : s ∈ Ioo 0 H) (p : P)
    (htrack : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ¬ ∃ q, A.select n (completed n s) (A.live n ω (completed n s))
        (ω.2 (completed n s)).1 = W.schedule q ∧ W.Close q p ε}) atTop (𝓝 0))
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (fun ω => A.recordPredictiveDrift H n ω s f -
      A.centeredRecord n ω s (refreshBackwardGenerator M (W.schedule p).moves s f))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hH := (hs.1.trans hs.2).le
  let R := W.schedule p
  have hg : Measurable (refreshBackwardGenerator M R.moves s f) := by
    rw [refreshBackwardGenerator,ite_eq_right hs.1.ne']
    exact ((measurable_refreshProduct M R.moves R.markov_moves (r s) hf).sub_const _).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  have bg := abs_refreshBackwardGenerator_le M R.moves R.markov_moves s hb (trace_bound M hs.1 hb)
  obtain ⟨C,hC⟩ := A.menuCell_fourth W E hsel (Ioo_subset_Icc_self hs) hf hb hg bg
  apply adaptiveLocalization M _ (fun n => (hC n).1) (fun n => (hC n).2)
  intro b hb'
  let K := 2*B+1
  let F := shiftedLeaf f (tau M (r s) f) K
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  obtain ⟨L,_,hL⟩ := A.localMaximum_moment W hsel E (m := 1) hH
  obtain ⟨hm,he⟩ := A.gridTrimEnvelope_moments W E hsel 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he
  have ht := A.tendsto_lpNorm_gridTraceResidual_of_hasDerivAt W E hsel hs hf hb hd
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n => 8*B/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hψ : Tendsto (fun ε => K * (L * sourcePsi ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul,mul_zero] using
      ((continuousAt_sourcePsi_zero.tendsto.comp hi).const_mul L).const_mul K
  obtain ⟨ε,hsmall,hu',hε⟩ := ((hψ.eventually_lt_const hb').and
    ((hi.eventually_lt_const zero_lt_one).and self_mem_nhdsWithin)).exists
  obtain ⟨D,hD,hloc⟩ := A.menuCell_local_bound W p hs hf hb hε
  let X := A.localMaximum W F 0 ε
  let T := fun n ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
    (A.currentMass n ω (completed n s)) (tau M (r s) f) f
  let Y := fun n ω => K*X n H ω + |T n ω| + D*A.gridTrimEnvelope n H ω + 8*B/sqrt (population n)
  have hT := fun n => A.memLp_gridTraceResidual W E hsel n hs hf hb
  have hx := fun n => hL F hF bF n ε hε hu'.le
  refine ⟨Y,fun n => ?_,?_,?_⟩
  · exact ((((hx n).1.const_smul K).add (hT n).abs).add ((hm n).const_smul D)).add
      (memLp_const (8*B/sqrt (population n)))
  · have hrate := ((tendsto_sourceRho.const_add (sourcePsi ε)).const_mul L).const_mul K
    have hlim := ((hrate.add ht).add (he.const_mul D)).add hu
    simp only [add_zero,mul_zero] at hlim
    filter_upwards [hlim.eventually_lt_const hsmall] with n hn
    apply le_trans _ hn.le
    refine (norm_comparison (runLaw M.toSamplerData n) (hx n).1 (hT n) (hm n) hK hD
      (show 0 ≤ 8*B/sqrt (population n) by positivity) ?_).trans ?_
    · intro ω
      apply le_of_eq
      apply abs_of_nonneg
      have hX : 0 ≤ X n H ω := Real.iSup_nonneg (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
      have htrim := A.gridTrimEnvelope_nonneg n H ω
      unfold Y
      positivity
    · exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hx n).2 hK)
        le_rfl) le_rfl) le_rfl
  · have hp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (htrack (ε^2) (by positivity))
    rw [ENNReal.toReal_zero] at hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
      (Eventually.of_forall fun _ => measureReal_nonneg)
    filter_upwards [hloc] with n hn
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω hclose
    exact (lt_of_lt_of_le hω (hn ω hclose)).not_ge (le_abs_self _)

/-- A fixed Borel test has its own exceptional set of times. The oracle
schedule is used at the real observation time, including for the last
partial event cell. -/
theorem menuLocalDriftConvergence_of_borel (E : A.Envelope H) (hsel : A.Selects W H)
    (htrack : A.Tracks W O H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : A.MenuLocalDriftConvergence O H f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, htrack,
    ae_hasDerivAt_prior_cut M H hf hb] with s hs hfit hd
  obtain ⟨p,hp,hclose⟩ := hfit
  have h := A.menuCell_convergence W E hsel hs p hclose hf hb hd
  rw [← hp] at h
  exact h

end ParticleReview.AdaptiveRule
