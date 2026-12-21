module

public import LocalRecordComparison
public import LocalShellStripLimit
public import AdaptiveWordModulus
public import WordShellContinuity

/-! # Physical drift convergence and the finite-dimensional record law (G4.51, G2T.57–59) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

theorem centeredRecord_smul (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t c : ℝ) (f : Point d → ℝ) :
    centeredRecord M n ω t (c • f) = c * centeredRecord M n ω t f := by
  have hr : recordAt M n ω t (c • f) = c * recordAt M n ω t f := by
    simp only [recordAt,recordMean,liveMean,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    split <;> ring
  simp only [centeredRecord,hr,← integral_fluidRecordLaw,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  ring

/-- The full fixed-attempt kernel preserves constants, so a fixed trace shift
can be included in the Borel leaf before changing the mass parameter. -/
private theorem inflow_shifted (M : Model d) (a : Icc (0:ℝ) 1) (c : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    wordTest M (fun x => f x - c) [.inflow a] =
      cutTest M a (fun x => replacementTest M a f x - c) := by
  have hone : replacementTest M a (fun _ => 1) = fun _ => 1 := by
    exact Function.iterate_fixed (show attemptTest M a (fun _ => 1) = fun _ => 1 from
      funext (attemptTest_one M a)) M.T
  have hc : wordTest M (fun _ => c) [.inflow a] = c • wordTest M (fun _ => 1) [.inflow a] := by
    rw [← wordOp_smul, show c • (fun _ : Point d => (1:ℝ)) = (fun _ => c) by ext; simp]
  rw [wordOp_sub M (.inflow a) hf (g := fun _ => c) measurable_const hb (fun _ => le_rfl),hc]
  funext x
  by_cases h : M.mass x < a <;> simp [wordTest,cutTest,h,hone]

def shiftedLeaf (f : Point d → ℝ) (c K : ℝ) (_ : Fin 1) (x : Point d) := (f x-c)/K

theorem shiftedLeaf_properties {f : Point d → ℝ} (hf : Measurable f)
    {B c : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : |c| ≤ B) :
    (∀ i, Measurable (shiftedLeaf f c (2*B+1) i)) ∧
    (∀ i x, |shiftedLeaf f c (2*B+1) i x| ≤ 1) := by
  have h : 0 < 2*B+1 := by linarith [(abs_nonneg c).trans hc]
  refine ⟨fun _ => (hf.sub_const c).div_const _, fun _ x => ?_⟩
  rw [shiftedLeaf,abs_div,abs_of_pos h,div_le_iff₀ h]
  linarith [abs_sub (f x) c,hb x]

private theorem shifted_pair (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B c : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : |c| ≤ B)
    (a b : Icc (0:ℝ) 1) {δ : ℝ} (hd : |a.val-b.val| < δ) :
    ∃ z : WordDifferenceIndex 1 1 0 δ,
      (fun x => cutTest M a (fun y => replacementTest M a f y - c) x -
        cutTest M b (fun y => replacementTest M b f y - c) x) =
        (2*B+1) • wordDifferenceTest M (shiftedLeaf f c (2*B+1)) z := by
  let K := 2*B+1
  let G := shiftedLeaf f c K
  have hK : 0 < K := by unfold K; linarith [(abs_nonneg c).trans hc]
  have he : (fun x => f x - c) = K • G 0 := by
    funext x
    change f x - c = K * ((f x - c)/K)
    field_simp
  refine ⟨⟨0,[],[(true,a,b)],by simp,by simp,by simpa using hd⟩, ?_⟩
  rw [← inflow_shifted M a c hf hb, ← inflow_shifted M b c hf hb, he,
    wordOp_smul, wordOp_smul]
  funext x
  change K * wordTest M (G 0) [.inflow a] x - K * wordTest M (G 0) [.inflow b] x =
    K * (wordTest M (G 0) [.inflow a] x - wordTest M (G 0) [.inflow b] x)
  ring

theorem grid_to_time (N u s B : ℝ) (hN : 0 < N) (hB : 0 ≤ B)
    (h : s-u ≤ 1/N) : sqrt N * (B * (s-u)) ≤ B / sqrt N := by
  have hs := sqrt_pos.mpr hN
  calc
    _ ≤ sqrt N * (B * (1/N)) := by gcongr
    _ = _ := by field_simp; rw [sq_sqrt hN.le,mul_comm]

theorem cell_comparison {w S L u v a b c T R D E U : ℝ}
    (he : w*(L-u)-a = (b-a)+T+R)
    (hs : |w*(S-L)| ≤ D) (hl : |w*(u-v)| ≤ D)
    (ht : |a-c| ≤ 2*D) (hr : |R| ≤ E) (hb : |b-a| ≤ U) :
    |w*(S-v)-c| ≤ U + |T| + E + 4*D := by
  rw [show w*(S-v)-c = w*(S-L) + w*(u-v) + (b-a) + T + R + (a-c) by
    linear_combination he]
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hs hl)) hb))
        le_rfl)) hr)) ht).trans_eq (by ring))


theorem trace_bound (M : Model d) {s : ℝ} (hs : 0 < s) {f : Point d → ℝ}
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |tau M (r s) f| ≤ B :=
  abs_tau_le_of_unit M (surface_unit_of_model M _
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩) hb

/-- Compare at the very same trace coefficient throughout the cell. The grid
reference term cancels before changing the random parameter to r s. -/
private theorem drift_cell_bound (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let u := (k:ℝ)/N
    let q := currentMass M n ω k
    let c := tau M (r s) f
    let g := fun a => cutTest M a (fun x => replacementTest M a f x - c)
    |driftResidualIntegrand M H n f s ω| ≤
      |centeredRecord M n ω u (fun x => g q x - g (r s) x)| +
        |gridTraceResidual M n u q c f| + (2*B)*gridTrimEnvelope M n H ω + 8*B/sqrt N := by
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
    ((measurable_iterate_attemptTest M a M.T hf).sub_const c).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  have bp (a x) : |replacementTest M a f x - c| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (abs_iterate_attemptTest_le M a M.T hb x) hc)
  have bg (a x) : |g a x| ≤ 2*B := by
    by_cases h : M.mass x < a
    · simpa [g,cutTest,h] using bp a x
    · simp [g,cutTest,h,hB]
  have h₁ : |sqrt N * (fluidLiveMean M u f - fluidLiveMean M s f)| ≤ 2*B/sqrt N := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf hb)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  have h₂ : |centeredRecord M n ω u (g (r s)) - centeredRecord M n ω s (g (r s))| ≤
      2 * (2*B/sqrt N) := by
    rw [abs_sub_comm,centeredRecord,centeredRecord,← mul_sub,abs_mul,abs_of_pos (sqrt_pos.mpr hN),
      sub_sub_sub_comm]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) (sqrt_nonneg _)).trans
    rw [mul_add,two_mul (2*B/sqrt N)]
    have h := grid_to_time N u s (2*B) hN (by positivity) hmesh
    exact add_le_add ((mul_le_mul_of_nonneg_left (abs_recordAt_sub_le M n ω hu hus (bg _))
      (sqrt_nonneg _)).trans h) ((mul_le_mul_of_nonneg_left
        (abs_fluidRecordMean_time_sub_le M hu hus (hg _) (bg _)) (sqrt_nonneg _)).trans h)
  have he : sqrt N * (liveMean M.toSamplerData n ω k (replacementTest M q f) - fluidLiveMean M u f) -
      centeredRecord M n ω u (g (r s)) =
      (centeredRecord M n ω u (g q) - centeredRecord M n ω u (g (r s))) +
        gridTraceResidual M n u q c f + gridTrimRemainder M n ω k (fun x => replacementTest M q f x - c) := by
    have h := grid_birth_exact M n ω k hf hb c
    dsimp only at h
    unfold N u q g
    linear_combination h
  have h₃ := scaled_survivor_birth_error_le M n ω k hf hb
  rw [← abs_of_pos (sqrt_pos.mpr hN), ← abs_mul,abs_of_pos (sqrt_pos.mpr hN)] at h₃
  have h₄ := abs_gridTrimRemainder_le M n ω hk hH (bp q)
  rw [mul_comm] at h₄
  rw [driftResidualIntegrand,recordPredictiveDrift, ite_eq_right (fun h => hs.2.ne h.1),
    backwardGenerator, ite_eq_right hs.1.ne', centeredRecord_sub_bounded M n ω hu (hg q) (hg _) (bg q) (bg _),
    show 8*B/sqrt N = 4*(2*B/sqrt N) by ring]
  exact cell_comparison he h₃ h₁ h₂ h₄ le_rfl

private theorem local_comparison (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let u := (completed n s:ℝ)/population n
    let q := currentMass M n ω (completed n s)
    let c := tau M (r s) f
    let K := 2*B+1
    |driftResidualIntegrand M H n f s ω| ≤
      K * wordRecordModulus M (shiftedLeaf f c K) 1 n H (cutoffLocalizationRadius M n H ω) ω +
      |gridTraceResidual M n u q c f| + (2*B)*gridTrimEnvelope M n H ω + 8*B/sqrt (population n) := by
  intro u q c K
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : u ∈ Icc 0 H :=
    ⟨by unfold u; positivity, ((div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))).trans hs.2.le⟩
  have hc : |c| ≤ B := trace_bound M hs.1 hb
  obtain ⟨hm,hh⟩ := shiftedLeaf_properties hf hb hc
  let a : Icc (0:ℝ) 1 := ⟨q,currentMass_bounds M n ω _⟩
  let b : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
  obtain ⟨z,hz⟩ := shifted_pair M hf hb hc a b
    (abs_currentMass_sub_r_lt_cutoffLocalizationRadius M n ω (Ioo_subset_Icc_self hs))
  refine (drift_cell_bound M n ω hs hf hb).trans ?_
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  change |centeredRecord M n ω u (fun x => cutTest M a (fun y => replacementTest M a f y - c) x -
    cutTest M b (fun y => replacementTest M b f y - c) x)| ≤ _
  rw [hz,centeredRecord_smul,abs_mul,abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (le_wordRecordModulus M hm hh (ω := ω) hu z) hK

theorem norm_comparison {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X A T E : Ω → ℝ} {K B D : ℝ}
    (ha : MemLp A 2 μ) (ht : MemLp T 2 μ) (he : MemLp E 2 μ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∀ ω, |X ω| ≤ K*A ω + |T ω| + B*E ω + D) :
    lpNorm X 2 μ ≤ K*lpNorm A 2 μ + lpNorm T 2 μ + B*lpNorm E 2 μ + D := by
  have h₁ := ha.const_smul K
  have h₂ := h₁.add ht.abs
  have h₃ := h₂.add (he.const_smul B)
  apply (lpNorm_mono_real (h₃.add (memLp_const D)) h).trans
  refine (lpNorm_add_le h₃ (by norm_num)).trans (add_le_add ?_ ?_)
  · refine (lpNorm_add_le h₂ (by norm_num)).trans (add_le_add ?_ ?_)
    · refine (lpNorm_add_le h₁ (by norm_num)).trans ?_
      simp [lpNorm_const_smul,ht.aestronglyMeasurable,Real.norm_of_nonneg hK]
    · simp [lpNorm_const_smul,Real.norm_of_nonneg hB]
  · simp [Real.norm_of_nonneg hD]

/-- Finite-row integrability of the physical residual at every interior time.
The same jointly Borel representative is used in the time integral. -/
theorem memLp_driftResidualIntegrand (M : Model d) (n : ℕ) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (p : ENNReal) :
    MemLp (driftResidualIntegrand M H n f s) p (runLaw M.toSamplerData n) := by
  obtain ⟨hm,C,hC⟩ := driftResidualIntegrand_regular M n (t := H) ⟨hs.1.le.trans hs.2.le,le_rfl⟩ hf hb
  have hsec := hm.comp ((measurable_const (a := (⟨s,hs⟩ : Ioo (0:ℝ) H))).prodMk
    (measurable_id (α := Noise M.toSamplerData n)))
  exact .of_bound hsec.aestronglyMeasurable C (ae_of_all _ (hC s hs))

/-- G4.51 uses the scalar strip estimate at this one observation time.
This separates the stochastic estimate from the choice of regularity criterion. -/
theorem driftResidualIntegrand_tendsto_of_gridTraceResidual (M : Model d)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ht : Tendsto (fun n => lpNorm (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (currentMass M n ω (completed n s)) (tau M (r s) f) f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (driftResidualIntegrand M H n f s) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let K := 2*B+1
  have hH := (hs.1.trans hs.2).le
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  have ha := adaptive_wordRecordModulus_tendsto M hF bF 1 hH
  obtain ⟨hm,he⟩ := gridTrimEnvelope_moments M 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => 8*B/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have h := (((ha.const_mul K).add ht).add (he.const_mul (2*B))).add hd
  simp only [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => lpNorm_nonneg) (fun n => norm_comparison _
      (adaptive_wordRecordModulus_memLp M hF bF 1 n hH)
      (memLp_gridTraceResidual M n hs hf hb) (hm n) hK (by positivity) (by positivity)
      (fun ω => local_comparison M n ω hs hf hb))

/-- The fixed-time form of G4.51 for every bounded Borel test at an interior
continuity point of its physical trace. G4.34 permits the single normalized
leaf (f - τ_{r s} f)/(2B+1), which is deterministic for fixed s. -/
theorem driftResidualIntegrand_tendsto_of_continuousAt_tau (M : Model d)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : ContinuousAt (fun a : ℝ => tau M a f) (r s)) :
    Tendsto (fun n => lpNorm (driftResidualIntegrand M H n f s) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) :=
  driftResidualIntegrand_tendsto_of_gridTraceResidual M hs hf hb
    (tendsto_lpNorm_gridTraceResidual M hs hf hb hc)

/-- Every fixed physical span member has its own null exceptional set. -/
theorem localDriftConvergence_of_mem_physicalWordSpan (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) {g : Point d → ℝ}
    (hg : g ∈ physicalWordSpan M F) (H : ℝ) : LocalDriftConvergence M H g := by
  obtain ⟨hm,B,hb⟩ := physicalWordSpan_measurable_bound M (fun i => (hF i).measurable) bF hg
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_continuousAt_tau_of_mem_physicalWordSpan M hF bF hg H] with s hs hc
  exact driftResidualIntegrand_tendsto_of_continuousAt_tau M hs hm hb hc

/-- G2T.57 for a fixed terminal pair, including all its ordered generators. -/
theorem recordResidualLimits_of_mem_physicalWordSpan (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) : RecordResidualLimits M t g :=
  recordResidualLimits_of_local_wordSpan M ht (fun i => (hF i).measurable) bF i₁ h₁
    (fun _ hw => localDriftConvergence_of_mem_physicalWordSpan M hF bF hw H) hg

/-- G2T.59 for the actual sampler and every challenge record coordinate. -/
theorem recordComparisonError_tendsto_of_model (M : Model d) (F : Tests M m l)
    {H t : ℝ} (ht : t ∈ Icc 0 H) (i : Fin m) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t (F.record i)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_local_wordSpan M F ht
    (fun _ h => localDriftConvergence_of_mem_physicalWordSpan M F.continuous_base F.bounded_base h H) i

/-- The finite-dimensional Gaussian law of the centered physical records,
with arbitrary deterministic times and repeated coordinates allowed. -/
theorem centeredRecord_vector_clt_of_model (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H) (i : Fin p → Fin m) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j => centeredRecord M n ω (t j) (F.record (i j))))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t (fun j => F.record (i j)))) :=
  centeredRecord_vector_clt_of_local_wordSpan M F hH t i
    (fun _ h => localDriftConvergence_of_mem_physicalWordSpan M F.continuous_base F.bounded_base h H)

end NestedSampling
