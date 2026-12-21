module

public import LocalShellStripLimit

/-! # G4.48–49 at a differentiability point of the cumulative cut integral

Both the completed reference mass and the random current mass move. Linearize
at the observation mass and subtract the two errors. No regularity of the
trace at neighbouring masses is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

private theorem two_endpoint_error {F : ℝ → ℝ} {a c : ℝ} (hd : HasDerivAt F c a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q b η : ℝ}, |q-a| ≤ η → |b-a| ≤ η → η < δ →
      |F q - F b - (q-b)*c| ≤ ε * η := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def (half_pos hε))
  refine ⟨δ,hδ,?_⟩
  intro q b η hq hb hη
  have hlin {x : ℝ} (hx : |x-a| ≤ η) : |F x - F a - (x-a)*c| ≤ ε/2 * η := by
    have h' := h (show dist x a < δ by rw [Real.dist_eq]; exact hx.trans_lt hη)
    simp only [Real.norm_eq_abs,smul_eq_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left hx (half_pos hε).le)
  rw [show F q - F b - (q-b)*c =
    (F q - F a - (q-a)*c) - (F b - F a - (b-a)*c) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hlin hq) (hlin hb)).trans_eq (by ring))

/-- G4.48. The deterministic grid offset contributes at most one extra
unit to the linear term. The quadratic G4.46 envelope handles large cuts. -/
theorem gridTraceResidual_local_bound_of_hasDerivAt (M : Model d) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ ω,
      |gridTraceResidual M n ((completed n s:ℝ)/population n)
        (currentMass M n ω (completed n s)) (tau M (r s) f) f| ≤
        exp H * ε * (scaledCurrentCutoffGrid M n H ω + 1) + K * gridTrimEnvelope M n H ω := by
  obtain ⟨δ,hδ,hcont⟩ := two_endpoint_error hd hε
  have hC := (abs_nonneg _).trans (hb 0)
  have hH := (hs.1.trans hs.2).le
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n => 1 / population n) atTop (𝓝 0) := Tendsto.const_div_atTop hn _
  refine ⟨exp H * (2*C) * (4/δ), by positivity, ?_⟩
  filter_upwards [hm.eventually (gt_mem_nhds (half_pos hδ))] with n hmesh
  intro ω
  let N := population n
  let Q := scaledCurrentCutoffGrid M n H ω
  let E := gridTrimEnvelope M n H ω
  have hN : 0 < N := by unfold N population; positivity
  have hroot := sqrt_pos.mpr hN
  have hQ : 0 ≤ Q := scaledCurrentCutoffGrid_nonneg M n H ω
  have hE : (Q^2 / sqrt N) ≤ 2*E := by
    have hm : 0 ≤ sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω :=
      mul_nonneg hroot.le (historicalAtomMaximum_nonneg ..)
    have he : 1 ≤ exp (2*H) := one_le_exp_iff.mpr (by positivity)
    calc
      _ = 2 * (1/(2*sqrt N) * Q^2) := by ring
      _ ≤ 2 * (exp (2*H)/(2*sqrt N) * Q^2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (by norm_num)
  have hE' : 0 ≤ E := nonneg_of_mul_nonneg_right
    ((show 0 ≤ Q^2 / sqrt N by positivity).trans hE) (by norm_num)
  by_cases hsmall : Q / sqrt N < δ/2
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hE')
    let u := (completed n s:ℝ) / N
    let q := currentMass M n ω (completed n s)
    let η := (Q + 1 / sqrt N) / sqrt N
    have hη : η < δ := by
      unfold η
      rw [add_div,div_div,← sq,Real.sq_sqrt hN.le]
      change 1 / N < δ/2 at hmesh
      linarith only [hsmall,hmesh]
    have hq : |q - r s| ≤ η := (le_div_iff₀' hroot).mpr
      (scaledCurrentCutoff_le_grid_add M n ω (Ioo_subset_Icc_self hs))
    have hb' : |r u - r s| ≤ η := by
      have hw : remainingWeight n (completed n s) = r u := by
        simp [remainingWeight,u,N,r,population,neg_div]
      have hh := remainingWeight_sub_r_bounds n hs.1.le
      rw [hw] at hh
      rw [abs_of_nonneg hh.1]
      refine hh.2.trans ?_
      calc
        1 / N = (1 / sqrt N) / sqrt N := by field_simp; exact Real.sq_sqrt hN.le
        _ ≤ η := div_le_div_of_nonneg_right (le_add_of_nonneg_left hQ) hroot.le
    have hu : u ≤ H := (div_le_iff₀' hN).mpr
      ((Nat.floor_le (mul_nonneg hN.le hs.1.le)).trans (mul_le_mul_of_nonneg_left hs.2.le hN.le))
    have h1 : 1 / sqrt N ≤ 1 := (div_le_one hroot).mpr
      (Real.one_le_sqrt.mpr (by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hr : 0 < r u := exp_pos _
    rw [gridTraceResidual, abs_mul, abs_of_nonneg (div_nonneg hroot.le hr.le)]
    apply (mul_le_mul_of_nonneg_left (hcont hq hb' hη) (div_nonneg hroot.le hr.le)).trans
    rw [show sqrt N / r u * (ε * η) = exp u * ε * (Q + 1 / sqrt N) by
      rw [r,exp_neg,div_inv_eq_mul]; unfold η; field_simp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hε.le)
      (add_le_add le_rfl h1) (by positivity) (by positivity)
  · apply (abs_gridTraceResidual_global M n ω hs hf hb).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc (exp H * (2*C))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hsmall) hQ
    rw [div_mul_eq_mul_div Q,← sq] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith only [h,hE]

/-- Fixed-time row L² convergence at each differentiability point.
The exceptional times may depend on the fixed test. -/
theorem tendsto_lpNorm_gridTraceResidual_of_hasDerivAt (M : Model d) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (currentMass M n ω (completed n s)) (tau M (r s) f) f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  have hH := (hs.1.trans hs.2).le
  obtain ⟨B,hB,hQ⟩ := scaledCurrentCutoff_moments_order M 2 (by decide) hH
  obtain ⟨hE,hlim⟩ := gridTrimEnvelope_moments M 2 (by decide) hH
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro b hb'
  let ε := b / (2 * exp H * (B+1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : exp H * ε * (B+1) < b := by
    unfold ε
    field_simp
    linarith
  obtain ⟨K,hK,hbound⟩ := gridTraceResidual_local_bound_of_hasDerivAt M hs hf hb hd hε
  have hlim' := (hlim.const_mul K).const_add (exp H * ε * (B+1))
  rw [mul_zero,add_zero] at hlim'
  filter_upwards [hbound,hlim'.eventually (gt_mem_nhds he)] with n hdom hn
  let μ := runLaw M.toSamplerData n
  let Q := scaledCurrentCutoffGrid M n H
  let E := gridTrimEnvelope M n H
  have hq : MemLp Q 2 μ := by simpa using (hQ n).2.2.1
  have hq' : lpNorm Q 2 μ ≤ B := by simpa using (hQ n).2.2.2
  have hm : MemLp E 2 μ := by simpa using hE n
  let X := Q + fun _ => (1:ℝ)
  have hx : MemLp X 2 μ := hq.add (memLp_const _)
  have bx : lpNorm X 2 μ ≤ B+1 := by
    refine (lpNorm_add_le hq (by norm_num) (g := fun _ => (1:ℝ))).trans ?_
    simpa using add_le_add hq' (le_refl (1:ℝ))
  have hu := hx.const_smul (exp H * ε)
  refine lt_of_le_of_lt (lpNorm_mono_real (hu.add (hm.const_smul K)) hdom) ?_
  refine lt_of_le_of_lt (lpNorm_add_le hu (by norm_num)) ?_
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,
    Real.norm_of_nonneg (show 0 ≤ exp H * ε by positivity), Real.norm_of_nonneg hK]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left bx (by positivity)) le_rfl)
  simpa using hn

end NestedSampling
