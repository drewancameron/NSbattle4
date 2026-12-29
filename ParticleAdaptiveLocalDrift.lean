module

public import ParticleAdaptiveLocalCell
public import ParticleAdaptiveLocalOracle
public import ParticleAdaptiveResidual
public import SourceRateLimits

/-! # Local adaptive drift convergence for each deterministic Borel test

Fixed-time form of G4.51 at a differentiability point of the strict-cut primitive.
Use the oracle matrix on the realized survivor cloud before changing
both mass and time. The exceptional set in the corollary may depend on
the test, which is fixed before integrating over time in G4.60. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {c C : ℝ} (κ : ℝ)

/-- Outside a fixed mass neighborhood the same quadratic envelope as
in G4.46 absorbs the entire finite-row drift and the generator term. -/
private theorem outside_bound (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {δ : ℝ} (hδ : 0 < δ)
    (hn : 1 / population n < δ/2)
    (hbad : δ ≤ |S.currentMass n ω (completed n s) - r s|)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |S.driftResidualIntegrand c C κ H n f s ω| ≤
      ((B+B+2*(1+s)*(2*B))*(8/δ^2))*S.gridTrimEnvelope n H ω := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hs' := hs.1
  obtain ⟨hg,bg⟩ := oracleGenerator_properties M c C κ s hs.1 hf hb
  rw [driftResidualIntegrand,recordPredictiveDrift,ite_eq_right (fun h => hs.2.ne h.1)]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (S.abs_predict_le n _ hb ω) (abs_fluidMean_borel_le M hs.1.le hb))) (sqrt_nonneg _))
    (S.abs_centeredRecord_le n ω hs.1.le hg bg)).trans
  rw [mul_assoc (B+B+2*(1+s)*(2*B))]
  exact (show _ = (B+B+2*(1+s)*(2*B))*sqrt (population n) by ring).trans_le
    (mul_le_mul_of_nonneg_left (S.sqrt_le_gridTrimEnvelope n ω hs hδ hn hbad) (by positivity))

variable (hc : 0 < c) (hcC : c ≤ C)
include hc hcC

/-- Choose one deterministic prior radius first. The coefficient of the
quadratic envelope may depend on this radius. The other coefficients do not. -/
theorem driftResidualIntegrand_local_bound {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    let W := clippedFamily M hc hcC (hs.1.trans hs.2).le
    let K := 2*B+1
    let a := tau M (r s) f
    let F := shiftedLeaf f a K
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ ω,
      |S.driftResidualIntegrand c C κ H n f s ω| ≤
        (S.predictionMax c C κ n H f ω + K*S.localMaximum W F 0 ε n H ω) +
        |gridTraceResidual M n ((completed n s:ℝ)/population n)
          (S.currentMass n ω (completed n s)) a f| +
        D*S.gridTrimEnvelope n H ω + 8*B/sqrt (population n) := by
  intro W K a F
  obtain ⟨hm,bm⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  obtain ⟨δ,hδ,hnear⟩ := localWord_oracle M κ hc hcC hs (hm 0) (bm 0) hε
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  let L := (B+B+2*(1+s)*(2*B))*(8/δ^2)
  have hs' := hs.1
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨2*B + L,by positivity,?_⟩
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hnear,(hn.const_div_atTop (1:ℝ)).eventually_lt_const (half_pos hδ)] with n hnear hn'
  intro ω
  have hT := S.gridTrimEnvelope_nonneg n H ω
  let k := completed n s
  let N := population n
  let u := (k:ℝ)/N
  let q := S.currentMass n ω k
  have hN : 0 < N := by unfold N population; positivity
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)
  by_cases hq : |q-r s| < δ
  · let R := gaussianSchedule M (oracleFit M c C κ u)
    let Q := gaussianSchedule M (oracleFit M c C κ s)
    let P := survivorRefreshMean M R.moves (S.live n ω k) (ω.2 k).1 f
    have hpred : |sqrt N * (S.predict n k f ω - fluidLiveMean M s f) -
        sqrt N * (P - fluidLiveMean M s f)| ≤ S.predictionMax c C κ n H f ω := by
      rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact S.predictionGap_le_predictionMax c C κ hk f ω
    obtain ⟨z,hz⟩ := hnear q (S.currentMass_bounds n ω k) hq
    have hu : u ∈ Icc 0 H := survivor_grid_mem (hs.1.trans hs.2).le hk
    have hxi := S.le_localMaximum W hm bm hε ω hu z
    let g := fun (U : RefreshSchedule M) b => cutTest M b (refreshProduct M U.moves b (F 0))
    have hchange : |S.centeredRecord n ω u (fun x => g R q x - g Q (r s) x)| ≤
        S.localMaximum W F 0 ε n H ω := by
      change (fun x => g R q x - g Q (r s) x) = W.localTest F z at hz
      rw [hz]
      exact hxi
    have hcell := S.frozenCell_le R Q (gaussianSchedule_reversible M _) n ω hs hf hb
    rw [driftResidualIntegrand,recordPredictiveDrift,ite_eq_right (fun h => hs.2.ne h.1)]
    apply (abs_sub_le _ (sqrt N * (P - fluidLiveMean M s f)) _).trans
    apply (add_le_add hpred hcell).trans
    rw [← add_assoc,← add_assoc,← add_assoc]
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hchange hK)) le_rfl)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hT)) le_rfl
  · have hA : 0 ≤ S.localMaximum W F 0 ε n H ω :=
      Real.iSup_nonneg (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    have hP := S.predictionMax_nonneg c C κ n H f ω
    refine (S.outside_bound (c := c) (C := C) κ n ω hs hδ hn' (le_of_not_gt hq) hf hb).trans ?_
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 2*B)) hT

variable (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hS

/-- At one fixed interior time the linearization needs the physical
derivative of the cut primitive of f only, with no derivative of the
oracle matrix, the transition or the empirical fit. -/
theorem driftResidualIntegrand_tendsto_of_hasDerivAt {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (S.driftResidualIntegrand c C κ H n f s) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hH := (hs.1.trans hs.2).le
  let W := clippedFamily M hc hcC hH
  obtain ⟨E,hsel⟩ : ∃ _ : S.Envelope H, S.Selects W H := by
    rcases hS with rfl | rfl
    · exact ⟨clippedEnvelope M hc hcC κ hH,clippedSelects M hc hcC κ hH⟩
    · exact ⟨oracleEnvelope M hc hcC κ hH,oracleSelects M hc hcC κ hH⟩
  let K := 2*B+1
  let F := shiftedLeaf f (tau M (r s) f) K
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  obtain ⟨L,_,hL⟩ := S.localMaximum_moment W hsel E (m := 1) hH
  obtain ⟨hp,hpred⟩ := S.predictionMax_limit κ hc hcC hS hH ⟨hf,B,hb⟩
  obtain ⟨hm,he⟩ := S.gridTrimEnvelope_moments W E hsel 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he
  have ht := S.tendsto_lpNorm_gridTraceResidual_of_hasDerivAt W E hsel hs hf hb hd
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n => 8*B/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  apply tendsto_order.2
  refine ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg,?_⟩
  intro b hb'
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hψ : Tendsto (fun ε => K * (L * sourcePsi ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul,mul_zero] using
      ((continuousAt_sourcePsi_zero.tendsto.comp hi).const_mul L).const_mul K
  obtain ⟨ε,hsmall,hu',hε⟩ := ((hψ.eventually_lt_const hb').and
    ((hi.eventually_lt_const zero_lt_one).and self_mem_nhdsWithin)).exists
  obtain ⟨D,hD,hloc⟩ := S.driftResidualIntegrand_local_bound κ hc hcC hs hf hb hε
  have hrate := ((tendsto_sourceRho.const_add (sourcePsi ε)).const_mul L).const_mul K
  have hlim := (((hpred.add hrate).add ht).add (he.const_mul D)).add hu
  simp only [add_zero,zero_add,mul_zero] at hlim
  filter_upwards [hloc,hlim.eventually_lt_const hsmall] with n hloc hn
  let P := S.predictionMax c C κ n H f
  let X := S.localMaximum W F 0 ε n H
  let μ := runLaw M.toSamplerData n
  obtain ⟨hx,bx⟩ := hL F hF bF n ε hε hu'.le
  have hsum : MemLp (P + K • X) 2 μ := (hp n).add (hx.const_smul _)
  have hsum' : lpNorm (P + K • X) 2 μ ≤ lpNorm P 2 μ + K*(L*(sourcePsi ε+sourceRho n)) := by
    apply (lpNorm_add_le (hp n) (by norm_num)).trans
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bx hK)
  refine lt_of_le_of_lt (norm_comparison μ hsum
    (S.memLp_gridTraceResidual W E hsel n hs hf hb) (hm n) zero_le_one hD
    (show 0 ≤ 8*B/sqrt (population n) by positivity) ?_) ?_
  · intro ω
    rw [one_mul]
    exact hloc ω
  · rw [one_mul]
    exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add hsum' le_rfl) le_rfl) le_rfl) hn

/-- Fixed-time G4.51 at almost every interior time, for each fixed bounded Borel
test separately. This covers the fitted and oracle rows on their own
physical clouds with the same continuous-time oracle generator. -/
theorem localDriftConvergence_of_borel {H : ℝ} (_hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    S.LocalDriftConvergence c C κ H f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_hasDerivAt_prior_cut M H hf hb] with s hs hd
  exact S.driftResidualIntegrand_tendsto_of_hasDerivAt κ hc hcC hS hs hf hb hd

end ParticleReview.AdaptiveRule
