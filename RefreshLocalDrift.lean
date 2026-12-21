module

public import RefreshResidualTime
public import RefreshAdaptiveModulus
public import RefreshCutResidual
public import LocalPhysicalDriftLimit

/-! # Almost-everywhere drift convergence and its integrated form (G4.51, G4.60)

Each bounded Borel test has its own exceptional set of times. The supremum
in G4.60 is taken after integration of the residual. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem centeredRecord_smul (n : ℕ) (ω : Noise M.toSamplerData n)
    (t c : ℝ) (f : Point d → ℝ) :
    S.centeredRecord n ω t (c • f) = c * S.centeredRecord n ω t f :=
  S.centeredRecord_mul n ω t f c

private theorem inflow_smul (a : Icc (0:ℝ) 1) (c : ℝ) (f : Point d → ℝ) :
    refreshWordTest M S.moves (c • f) [.inflow a] =
      c • refreshWordTest M S.moves f [.inflow a] := by
  have he : refreshProduct M S.moves a (c • f) = fun x => c * refreshProduct M S.moves a f x :=
    refreshProduct_const_mul M S.moves a f c
  funext x
  by_cases h : M.mass x < a <;> simp [refreshWordTest, cutTest, h, he]

/-- The entire product preserves constants, even when the factors do not commute.
This allows a single trace shift before changing the mass parameter. -/
private theorem inflow_shifted (a : Icc (0:ℝ) 1) (c : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    refreshWordTest M S.moves (fun x => f x - c) [.inflow a] =
      cutTest M a (fun x => refreshProduct M S.moves a f x - c) := by
  have hone : refreshProduct M S.moves a (fun _ => c) = fun _ => c := by
    funext x
    rw [← S.integral_walk a x _ measurable_const (fun _ => le_refl |c|)]
    simp
  rw [S.wordOp_sub (.inflow a) hf (g := fun _ => c) measurable_const hb (fun _ => le_rfl)]
  funext x
  by_cases h : M.mass x < a <;> simp [refreshWordTest,cutTest,h,hone]

private theorem shifted_pair {f : Point d → ℝ} (hf : Measurable f)
    {B c : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : |c| ≤ B)
    (a b : Icc (0:ℝ) 1) {δ : ℝ} (hd : |a.val-b.val| < δ) :
    ∃ z : WordDifferenceIndex 1 1 0 δ,
      (fun x => cutTest M a (fun y => refreshProduct M S.moves a f y - c) x -
        cutTest M b (fun y => refreshProduct M S.moves b f y - c) x) =
        (2*B+1) • S.wordDifferenceTest (shiftedLeaf f c (2*B+1)) z := by
  let K := 2*B+1
  let G := shiftedLeaf f c K
  have hK : 0 < K := by unfold K; linarith [(abs_nonneg c).trans hc]
  have he : (fun x => f x - c) = K • G 0 := by
    funext x
    change f x - c = K * ((f x - c)/K)
    field_simp
  refine ⟨⟨0,[],[(true,a,b)],by simp,by simp,by simpa using hd⟩, ?_⟩
  rw [← S.inflow_shifted a c hf hb, ← S.inflow_shifted b c hf hb, he,
    S.inflow_smul, S.inflow_smul]
  funext x
  change K * refreshWordTest M S.moves (G 0) [.inflow a] x - K * refreshWordTest M S.moves (G 0) [.inflow b] x =
    K * (refreshWordTest M S.moves (G 0) [.inflow a] x - refreshWordTest M S.moves (G 0) [.inflow b] x)
  ring

/-- Compare at the very same trace coefficient throughout the cell. The grid
reference term cancels before changing the random parameter to r s. -/
private theorem drift_cell_bound (hrev : S.Reversible) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let u := (k:ℝ)/N
    let q := S.currentMass n ω k
    let c := tau M (r s) f
    let g := fun a => cutTest M a (fun x => refreshProduct M S.moves a f x - c)
    |S.driftResidualIntegrand H n f s ω| ≤
      |S.centeredRecord n ω u (fun x => g q x - g (r s) x)| +
        |gridTraceResidual M n u q c f| + (2*B)*S.gridTrimEnvelope n H ω + 8*B/sqrt N := by
  intro N k u q c g
  have hN : 0 < N := by unfold N population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hH := (hs.1.trans hs.2).le
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hc : |c| ≤ B := trace_bound M hs.1 hb
  have hg (a) : Measurable (g a) :=
    ((measurable_refreshProduct M S.moves S.markov_moves a hf).sub_const c).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  have bp (a x) : |refreshProduct M S.moves a f x - c| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (abs_refreshProduct_le M S.moves S.markov_moves a hb x) hc)
  have bg (a x) : |g a x| ≤ 2*B := by
    by_cases h : M.mass x < a
    · simpa [g,cutTest,h] using bp a x
    · simp [g,cutTest,h,hB]
  have h₁ : |sqrt N * (fluidLiveMean M u f - fluidLiveMean M s f)| ≤ 2*B/sqrt N := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf hb)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  have h₂ : |S.centeredRecord n ω u (g (r s)) - S.centeredRecord n ω s (g (r s))| ≤
      2 * (2*B/sqrt N) := by
    rw [abs_sub_comm,centeredRecord,centeredRecord,← mul_sub,abs_mul,abs_of_pos (sqrt_pos.mpr hN),
      sub_sub_sub_comm]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) (sqrt_nonneg _)).trans
    rw [mul_add,two_mul (2*B/sqrt N)]
    have h := grid_to_time N u s (2*B) hN (by positivity) hmesh
    exact add_le_add ((mul_le_mul_of_nonneg_left (S.abs_recordAt_sub_le n ω hu hus (bg _))
      (sqrt_nonneg _)).trans h) ((mul_le_mul_of_nonneg_left
        (abs_fluidRecordMean_time_sub_le M hu hus (hg _) (bg _)) (sqrt_nonneg _)).trans h)
  have he : sqrt N * (S.liveMean n ω k (refreshProduct M S.moves q f) - fluidLiveMean M u f) -
      S.centeredRecord n ω u (g (r s)) =
      (S.centeredRecord n ω u (g q) - S.centeredRecord n ω u (g (r s))) +
        gridTraceResidual M n u q c f + S.gridTrimRemainder n ω k (fun x => refreshProduct M S.moves q f x - c) := by
    have h := S.grid_birth_exact hrev n ω k hf hb c
    dsimp only at h
    unfold N u q g
    linear_combination h
  have h₃ := S.scaled_survivor_birth_error_le n ω k hb
  rw [← abs_of_pos (sqrt_pos.mpr hN), ← abs_mul,abs_of_pos (sqrt_pos.mpr hN)] at h₃
  have h₄ := S.abs_gridTrimRemainder_le n ω hk hH (bp q)
  rw [mul_comm] at h₄
  rw [driftResidualIntegrand,recordPredictiveDrift, ite_eq_right (fun h => hs.2.ne h.1),
    refreshBackwardGenerator, ite_eq_right hs.1.ne', S.centeredRecord_sub_bounded n ω hu (hg q) (hg _) (bg q) (bg _),
    show 8*B/sqrt N = 4*(2*B/sqrt N) by ring]
  exact cell_comparison he h₃ h₁ h₂ h₄ le_rfl

private theorem local_comparison (hrev : S.Reversible) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let u := (completed n s:ℝ)/population n
    let q := S.currentMass n ω (completed n s)
    let c := tau M (r s) f
    let K := 2*B+1
    |S.driftResidualIntegrand H n f s ω| ≤
      K * S.wordRecordModulus (shiftedLeaf f c K) 1 n H (S.cutoffLocalizationRadius n H ω) ω +
      |gridTraceResidual M n u q c f| + (2*B)*S.gridTrimEnvelope n H ω + 8*B/sqrt (population n) := by
  intro u q c K
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : u ∈ Icc 0 H :=
    ⟨by unfold u; positivity, ((div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))).trans hs.2.le⟩
  have hc : |c| ≤ B := trace_bound M hs.1 hb
  obtain ⟨hm,hh⟩ := shiftedLeaf_properties hf hb hc
  let a : Icc (0:ℝ) 1 := ⟨q,S.currentMass_bounds n ω _⟩
  let b : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
  obtain ⟨z,hz⟩ := S.shifted_pair hf hb hc a b
    (S.abs_currentMass_sub_r_lt_cutoffLocalizationRadius n ω (Ioo_subset_Icc_self hs))
  refine (S.drift_cell_bound hrev n ω hs hf hb).trans ?_
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  change |S.centeredRecord n ω u (fun x => cutTest M a (fun y => refreshProduct M S.moves a f y - c) x -
    cutTest M b (fun y => refreshProduct M S.moves b f y - c) x)| ≤ _
  rw [hz,centeredRecord_smul,abs_mul,abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (S.le_wordRecordModulus hm hh (ω := ω) hu z) hK

/-- The fixed-time version of G4.51 uses the scalar strip estimate at this one observation time.
This separates the stochastic estimate from the choice of regularity criterion. -/
theorem driftResidualIntegrand_tendsto_of_gridTraceResidual (hrev : S.Reversible)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ht : Tendsto (fun n => lpNorm (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (S.driftResidualIntegrand H n f s) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let K := 2*B+1
  have hH := (hs.1.trans hs.2).le
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  have ha := S.adaptive_wordRecordModulus_tendsto hrev hF bF 1 hH
  obtain ⟨hm,he⟩ := S.gridTrimEnvelope_moments hrev 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => 8*B/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have h := (((ha.const_mul K).add ht).add (he.const_mul (2*B))).add hd
  simp only [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => lpNorm_nonneg) (fun n => norm_comparison _
      (S.adaptive_wordRecordModulus_memLp hF bF 1 n hH)
      (S.memLp_gridTraceResidual hrev n hs hf hb) (hm n) hK (by positivity) (by positivity)
      (fun ω => S.local_comparison hrev n ω hs hf hb))

/-- G4.51 at almost every observation time for each deterministic bounded
Borel test. This is the local input for the integrated G4.60–63 estimates. -/
theorem localDriftConvergence_of_borel (hrev : S.Reversible) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    S.LocalDriftConvergence H f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_prior_cut M H hf hb] with s hs hd
  exact S.driftResidualIntegrand_tendsto_of_gridTraceResidual hrev hs hf hb
    (S.tendsto_lpNorm_gridTraceResidual_of_hasDerivAt hrev hs hf hb hd)

/-- G4.60 for every fixed bounded Borel test, including the time supremum. -/
theorem integratedRecordResidual_tendsto_of_borel (hrev : S.Reversible) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => S.integratedRecordResidual H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => S.integratedRecordResidual H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  S.integratedRecordResidual_tendsto_of_local hrev ht hf hb
    (S.localDriftConvergence_of_borel hrev H hf hb)

end NestedSampling.RefreshSchedule
