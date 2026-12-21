module

public import RefreshGridExpansion
public import BorelShellDerivative
import CenteredClassDrift

/-! # Fixed-time versions of G4.48–50 at differentiability points

Both the completed reference mass and the random current mass move. Linearize
at the observation mass and subtract the two errors. No regularity of the
trace at neighbouring masses is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The strict-cut primitive is Lipschitz in its threshold, even across mass zero and one. -/
private theorem abs_cut_cumulative_sub_le (M : Model d) (a b : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |(∫ x, cutTest M a f x ∂M.prior) - ∫ x, cutTest M b f x ∂M.prior| ≤ C * |a-b| := by
  have hC := (abs_nonneg _).trans (hb 0)
  have hm : M.prior.real (M.mass ⁻¹' Ico (min a b) (max a b)) ≤ |a-b| := by
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs, abs_sub_comm]
  have hstrip := norm_setIntegral_le_of_norm_le_const (μ := M.prior)
    (s := M.mass ⁻¹' Ico (min a b) (max a b)) (f := fun x => |f x|) (C := C)
    (measure_lt_top _ _) (fun x _ => by simpa using hb x)
  rw [Real.norm_eq_abs] at hstrip
  exact (abs_prior_cutTest_sub_le_strip M a b hf hb).trans
    ((le_abs_self _).trans (hstrip.trans (mul_le_mul_of_nonneg_left hm hC)))

/-- On the whole row the current cut controls the linearization error. -/
theorem abs_gridTraceResidual_global (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f| ≤
      exp H * (2*C) * S.scaledCurrentCutoffGrid n H ω := by
  let N := population n
  let j := completed n s
  let u := (j:ℝ)/N
  let q := S.currentMass n ω j
  have hN : 0 < N := by unfold N population; positivity
  have hu : u ≤ H := (div_le_iff₀' hN).mpr
    ((Nat.floor_le (mul_nonneg hN.le hs.1.le)).trans (mul_le_mul_of_nonneg_left hs.2.le hN.le))
  have hC := (abs_nonneg _).trans (hb 0)
  have hrs : r s ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hs.1)⟩
  have hτ := abs_tau_le_of_unit M (surface_unit_of_model M _ hrs) hb
  have hQ : sqrt N * |q-r u| ≤ S.scaledCurrentCutoffGrid n H ω :=
    le_ciSup (f := fun i : Fin (completed n H + 1) =>
      sqrt N * |S.currentMass n ω i - r ((i.val:ℝ) / N)|)
      (finite_range _).bddAbove ⟨j,Nat.lt_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_left hs.2.le hN.le))⟩
  have hr : 0 < r u := exp_pos _
  rw [gridTraceResidual, abs_mul, abs_of_nonneg (div_nonneg (sqrt_nonneg _) hr.le)]
  apply le_trans (b := sqrt N / r u * (2*C * |q-r u|))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add (abs_cut_cumulative_sub_le M q (r u) hf hb)
      (mul_le_mul_of_nonneg_left hτ (abs_nonneg _))).trans_eq (by ring)
  · rw [show sqrt N / r u * (2*C * |q-r u|) = exp u * (2*C) * (sqrt N * |q-r u|) by
      rw [r,exp_neg,div_inv_eq_mul]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (by positivity)) hQ
      (by positivity) (by positivity)

/-- Measurability on the same row includes the random upper cut in the prior integral. -/
theorem measurable_gridTraceResidual (n j : ℕ) (u c : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => gridTraceResidual M n u (S.currentMass n ω j) c f) := by
  have hm : Measurable (fun z : Noise M.toSamplerData n × Point d =>
      cutTest M (S.currentMass n z.1 j) f z.2) := by
    exact (hf.comp measurable_snd).indicator (measurableSet_lt (M.measurable_mass.comp measurable_snd)
      ((S.measurable_currentMass n j).comp measurable_fst))
  have hi : Measurable (fun ω => ∫ x, cutTest M (S.currentMass n ω j) f x ∂M.prior) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  exact ((hi.sub_const _).sub (((S.measurable_currentMass n j).sub_const _).mul_const c)).const_mul _

theorem memLp_gridTraceResidual_order (hrev : S.Reversible) (n p : ℕ) (hp : 0 < p)
    {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f) p (runLaw M.toSamplerData n) := by
  obtain ⟨_,_,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev p hp (hs.1.trans hs.2).le
  have hm : MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) := (hQ n).2.2.1
  exact (hm.const_smul (exp H * (2*C))).mono'
    (S.measurable_gridTraceResidual n _ _ _ hf).aestronglyMeasurable
    (ae_of_all _ fun ω => S.abs_gridTraceResidual_global n ω hs hf hb)

theorem memLp_gridTraceResidual (hrev : S.Reversible) (n : ℕ) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f) 2 (runLaw M.toSamplerData n) := by
  simpa using S.memLp_gridTraceResidual_order hrev n 2 (by decide) hs hf hb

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

/-- At a fixed time in G4.48, the deterministic grid offset contributes at most one extra
unit to the linear term. The quadratic G4.46 envelope handles large cuts. -/
theorem gridTraceResidual_local_bound_of_hasDerivAt {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ ω,
      |gridTraceResidual M n ((completed n s:ℝ)/population n)
        (S.currentMass n ω (completed n s)) (tau M (r s) f) f| ≤
        exp H * ε * (S.scaledCurrentCutoffGrid n H ω + 1) + K * S.gridTrimEnvelope n H ω := by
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
  let Q := S.scaledCurrentCutoffGrid n H ω
  let E := S.gridTrimEnvelope n H ω
  have hN : 0 < N := by unfold N population; positivity
  have hroot := sqrt_pos.mpr hN
  have hQ : 0 ≤ Q := S.scaledCurrentCutoffGrid_nonneg n H ω
  have hE : (Q^2 / sqrt N) ≤ 2*E := by
    have hm : 0 ≤ sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω :=
      mul_nonneg hroot.le (S.historicalAtomMaximum_nonneg ..)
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
    let q := S.currentMass n ω (completed n s)
    let η := (Q + 1 / sqrt N) / sqrt N
    have hη : η < δ := by
      unfold η
      rw [add_div,div_div,← sq,Real.sq_sqrt hN.le]
      change 1 / N < δ/2 at hmesh
      linarith only [hsmall,hmesh]
    have hq : |q - r s| ≤ η := (le_div_iff₀' hroot).mpr
      (S.scaledCurrentCutoff_le_grid_add n ω (Ioo_subset_Icc_self hs))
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
  · apply (S.abs_gridTraceResidual_global n ω hs hf hb).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc (exp H * (2*C))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hsmall) hQ
    rw [div_mul_eq_mul_div Q,← sq] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith only [h,hE]

/-- Fixed-time convergence in every positive integer moment at each differentiability point.
The exceptional times may depend on the fixed test. -/
theorem tendsto_lpNorm_gridTraceResidual_order (hrev : S.Reversible)
    (p : ℕ) (hp : 0 < p) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f) p (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  have hH := (hs.1.trans hs.2).le
  obtain ⟨B,hB,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev p hp hH
  obtain ⟨hE,hlim⟩ := S.gridTrimEnvelope_moments hrev p hp hH
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro b hb'
  let ε := b / (2 * exp H * (B+1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : exp H * ε * (B+1) < b := by
    unfold ε
    field_simp
    linarith
  obtain ⟨K,hK,hbound⟩ := S.gridTraceResidual_local_bound_of_hasDerivAt hs hf hb hd hε
  have hlim' := (hlim.const_mul K).const_add (exp H * ε * (B+1))
  rw [mul_zero,add_zero] at hlim'
  filter_upwards [hbound,hlim'.eventually (gt_mem_nhds he)] with n hdom hn
  let μ := runLaw M.toSamplerData n
  let Q := S.scaledCurrentCutoffGrid n H
  let E := S.gridTrimEnvelope n H
  have hq : MemLp Q p μ := (hQ n).2.2.1
  have hq' : lpNorm Q p μ ≤ B := (hQ n).2.2.2
  have hm : MemLp E p μ := hE n
  let X := Q + fun _ => (1:ℝ)
  have hx : MemLp X p μ := hq.add (memLp_const _)
  have bx : lpNorm X p μ ≤ B+1 := by
    refine (lpNorm_add_le hq (by exact_mod_cast hp) (g := fun _ => (1:ℝ))).trans ?_
    simpa [hp.ne'] using add_le_add hq' (le_refl (1:ℝ))
  have hu := hx.const_smul (exp H * ε)
  refine lt_of_le_of_lt (lpNorm_mono_real (hu.add (hm.const_smul K)) hdom) ?_
  refine lt_of_le_of_lt (lpNorm_add_le hu (by exact_mod_cast hp)) ?_
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,
    Real.norm_of_nonneg (show 0 ≤ exp H * ε by positivity), Real.norm_of_nonneg hK]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left bx (by positivity)) le_rfl)
  simpa using hn

/-- Fixed-time G4.49 at the second moment, with both endpoints linearized at the observation mass. -/
theorem tendsto_lpNorm_gridTraceResidual_of_hasDerivAt (hrev : S.Reversible)
    {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  simpa using S.tendsto_lpNorm_gridTraceResidual_order hrev 2 (by decide) hs hf hb hd

/-- For each fixed bounded Borel test the same full-measure time set works for all moment
orders. The endpoints are excluded and no common time set across tests is required. -/
theorem ae_tendsto_lpNorm_gridTraceResidual (hrev : S.Reversible) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H), ∀ p : ℕ, 0 < p →
      Tendsto (fun n => lpNorm (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
        (S.currentMass n ω (completed n s)) (tau M (r s) f) f) p (runLaw M.toSamplerData n))
        atTop (𝓝 0) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_prior_cut M H hf hb] with s hs hd
  exact fun p hp => S.tendsto_lpNorm_gridTraceResidual_order hrev p hp hs hf hb hd

end NestedSampling.RefreshSchedule
