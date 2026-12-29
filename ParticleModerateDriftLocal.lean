module

public import ParticleModerateDriftDifference
import all LocalPhysicalDriftLimit

/-! # Linearized drift at deterministic interior times

The small-strip derivative is needed only almost everywhere in time,
separately for each deterministic bounded Borel mark.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {h : ℕ → ℝ} {H : ℝ}
  {ν : ∀ n, Measure (Noise M.toSamplerData n)} [∀ n, IsProbabilityMeasure (ν n)]

theorem tilt_local (hh : Scale h) (hv : Tilt (runLaw M.toSamplerData) h ν)
    {s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (driftResidualIntegrand M H n f s) 2 (ν n) / h n) atTop (𝓝 0) := by
  let K := 2*B+1
  have hH := (hs.1.trans hs.2).le
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  obtain ⟨hmY,hy⟩ := tilt_modulus M hh hH hv hF bF
  obtain ⟨hmE,he⟩ := tilt_trim M hh hH hv
  obtain ⟨P,hP,hq⟩ := tilt_cut M hh hH hv
  apply tendsto_order.2
  refine ⟨fun a ha => hh.pos.mono fun _ hn => ha.trans_le (div_nonneg lpNorm_nonneg hn.le), ?_⟩
  intro b hb'
  let ε := b / (2 * exp H * (P+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hc : exp H * ε * (P+1) < b := by
    unfold ε
    field_simp
    linarith
  obtain ⟨L,hL,hbound⟩ := gridTraceResidual_local_bound_of_hasDerivAt M hs hf hb hd hε
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n => 8*B/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hlim := ((((hy.const_mul K).add_const (exp H * ε * (P+1))).add
    (he.const_mul (2*B+L))).add (hu.div_atTop hh.grow))
  simp only [mul_zero,zero_add,add_zero] at hlim
  filter_upwards [hmE,hq,hbound,hlim.eventually_lt_const hc,
    hh.grow.eventually (eventually_ge_atTop 1)] with n hm hcut ht hn hp
  let Q := scaledCurrentCutoffGrid M n H
  let T := (exp H * ε) • (Q + fun _ => (1:ℝ))
  have hT : MemLp T 2 (ν n) := (hcut.2.2.1.add (memLp_const _)).const_smul _
  have hn' : 0 < h n := zero_lt_one.trans_le hp
  have bT : lpNorm T 2 (ν n) ≤ exp H * ε * (P+1)*h n := by
    dsimp only [T]
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ exp H*ε),
      mul_assoc (exp H*ε)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (lpNorm_add_le hcut.2.2.1 (by norm_num) (g := fun _ => (1:ℝ))).trans ?_
    simpa [add_mul] using add_le_add hcut.2.2.2 hp
  have hdom (ω) : |driftResidualIntegrand M H n f s ω| ≤
      K*wordRecordModulus M (shiftedLeaf f (tau M (r s) f) K) 1 n H (cutoffLocalizationRadius M n H ω) ω +
      |T ω| + (2*B+L)*gridTrimEnvelope M n H ω + 8*B/sqrt (population n) := by
    apply (local_comparison M n ω hs hf hb).trans
    have hu' : exp H*ε*(scaledCurrentCutoffGrid M n H ω + 1) ≤ |T ω| := le_abs_self _
    dsimp only [K]
    linarith only [hu',ht ω]
  apply lt_of_le_of_lt _ hn
  have h := norm_comparison (ν n) (hmY n) hT hm hK (by positivity : 0 ≤ 2*B+L)
    (by positivity : 0 ≤ 8*B/sqrt (population n)) hdom
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add
    (add_le_add (add_le_add le_rfl bT) le_rfl) le_rfl)) hn'.le).trans_eq ?_
  field_simp

omit [∀ n, IsProbabilityMeasure (ν n)] in
theorem tilt_dom (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 H, ∀ (f : Point d → ℝ), Measurable f →
      ∀ C : ℝ, (∀ x, |f x| ≤ C) →
        lpNorm (driftResidualIntegrand M H n f s) 2 (ν n) / h n ≤ K*C := by
  obtain ⟨B,hB,hX⟩ := record_moment M hh hH (orbital M hh hH) (order_pos h) hh.order_four
  obtain ⟨A,hA,hY⟩ := drift_moment M hh hH (orbital M hh hH) (order_pos h) hh.order_four
  obtain ⟨D,hD,hT⟩ := hv
  refine ⟨D*(A+2*B),by positivity,?_⟩
  filter_upwards [hh.pos,hX,hY,hT] with n hn hx hy ht
  intro s hs f hf C hb
  let g := backwardGenerator M s f
  have bg : ∀ x, |g x| ≤ 2*C := abs_backwardGenerator_le M s hb (trace_bound M hs.1 hb)
  obtain ⟨x,hx'⟩ := M.minimum_zero
  have hg : Measurable g := by
    have hm : Measurable (fun p : Unit × Point d => backwardGenerator M s f p.2) :=
      measurable_orderedResponse_of_angular M hx' (fun a q _ _ => M.tau_eq_massAngularTrace hx' a q)
        (k := 1) (u := fun _ _ => s) (fun _ => measurable_const) (fun _ _ => hs.1) hf hb
    exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)
  obtain ⟨hU,bU⟩ := hx g hg (2*C) bg
  obtain ⟨hV,bV⟩ := hy f hf C hb
  obtain ⟨hU',bU'⟩ := ht 2 (by norm_num) hU
  obtain ⟨hV',bV'⟩ := ht 2 (by norm_num) hV
  apply (div_le_iff₀ hn).mpr
  have hs' := Ioo_subset_Icc_self hs
  apply (lpNorm_mono_real (hV'.add hU') (fun ω => (abs_sub _ _).trans
    (add_le_add (le_sup_recordPredictiveDrift M n ω hs' hf hb)
      (le_sup_record M n ω hs' hg bg)))).trans
  exact (lpNorm_add_le hV' (by norm_num)).trans ((add_le_add
    (bV'.trans (mul_le_mul_of_nonneg_left bV hD.le))
    (bU'.trans (mul_le_mul_of_nonneg_left bU hD.le))).trans_eq (by ring))

end ParticleReview.Moderate
