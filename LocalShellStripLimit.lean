module

public import CutoffGridExpansion
public import CutoffTimeStrip

/-! # The scalar shell strip at a fixed regular observation time (G4.48–49) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

private theorem tau_sub_const_of_unit (M : Model d) (a : Ioo (0:ℝ) 1)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (c : ℝ) :
    tau M a (fun x => f x - c) = tau M a f - c := by
  have hunit := surface_unit_of_model M a a.2
  have h := M.integrableOn_shell_of_tau_unit hunit hf hb
  have h' := M.integrableOn_shell_of_tau_unit hunit (f := fun _ => c) measurable_const
    (fun _ => le_refl |c|)
  simp only [tau,sub_mul] at hunit ⊢
  simp only [one_mul] at hunit
  rw [integral_sub h h',integral_const_mul,hunit,mul_one]

private theorem prior_cut_sub_eq_shell (M : Model d) {a b : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hab : a ≤ b) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (c : ℝ) :
    (∫ x, cutTest M b f x ∂M.prior) - (∫ x, cutTest M a f x ∂M.prior) - (b-a)*c =
      ∫ z in (Subtype.val ⁻¹' Ico a b : Set (Ioo (0:ℝ) 1)),
        tau M z f - c ∂(volume.comap Subtype.val) := by
  let A := {x | M.mass x < a}
  let B := {x | M.mass x < b}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hB : MeasurableSet B := measurableSet_lt M.measurable_mass measurable_const
  have hsub : A ⊆ B := fun _ h => lt_of_lt_of_le h hab
  have he : B \ A = M.mass ⁻¹' Ico a b := by
    ext x
    simp [A,B,and_comm]
  have hm : M.prior.real (B \ A) = b-a := by
    rw [measureReal_sdiff hsub hA, prior_mass_cut M hb, prior_mass_cut M ha]
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  change (∫ x, B.indicator f x ∂M.prior) - (∫ x, A.indicator f x ∂M.prior) - _ = _
  rw [integral_indicator hB,integral_indicator hA,← setIntegral_sdiff hA hi.integrableOn hsub,
    ← hm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub hi.integrableOn (integrable_const c), he,
    setIntegral_prior_eq_tau M measurableSet_Ico (hf.sub_const c) (hi.sub (integrable_const c))]
  exact integral_congr_ae (ae_of_all _ fun z => tau_sub_const_of_unit M z hf hC c)

/-- G4.48 with signed orientation, using only interior shell values. -/
theorem gridTraceResidual_eq_shell (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (c : ℝ) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    let I := ∫ z in (Subtype.val ⁻¹' cutoffMassStrip M n ω j : Set (Ioo (0:ℝ) 1)),
      tau M z f - c ∂(volume.comap Subtype.val)
    gridTraceResidual M n u q c f = sqrt (population n) / r u *
      (if r u ≤ q then I else -I) := by
  intro u q I
  have hq := currentMass_bounds M n ω j
  have hr : r u ∈ Icc 0 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (neg_nonpos.mpr (by dsimp [u,population]; positivity))⟩
  have hs : cutoffMassStrip M n ω j = Ico (min q (r u)) (max q (r u)) := rfl
  unfold gridTraceResidual
  congr 1
  dsimp only [I]
  rw [hs]
  split_ifs with h
  · rw [min_eq_right h,max_eq_left h]
    exact prior_cut_sub_eq_shell M hr hq h hf hC c
  · have h' := (not_le.mp h).le
    rw [min_eq_left h',max_eq_right h',← prior_cut_sub_eq_shell M hq hr h' hf hC c]
    dsimp only [q]
    ring

/-- A bound on the shell oscillation over the actual strip controls the
residual through the completed grid maximum. -/
theorem abs_gridTraceResidual_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) {j : ℕ} (hj : j ≤ completed n H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {c ε : ℝ} (hε : 0 ≤ ε)
    (hlocal : ∀ z : Ioo (0:ℝ) 1, (z:ℝ) ∈ cutoffMassStrip M n ω j → |tau M z f - c| ≤ ε) :
    |gridTraceResidual M n ((j:ℝ)/population n) (currentMass M n ω j) c f| ≤
      exp H * ε * scaledCurrentCutoffGrid M n H ω := by
  let N := population n
  let q := currentMass M n ω j
  let u := (j:ℝ)/N
  let ν : Measure (Ioo (0:ℝ) 1) := volume.comap Subtype.val
  let S := (Subtype.val ⁻¹' cutoffMassStrip M n ω j : Set (Ioo (0:ℝ) 1))
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hu : u ≤ H := (div_le_iff₀ hN).mpr (by
    rw [mul_comm]
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hN.le hH)))
  have hQ : sqrt N * |q-r u| ≤ scaledCurrentCutoffGrid M n H ω :=
    le_ciSup (f := fun i : Fin (completed n H + 1) =>
      sqrt N * |currentMass M n ω i - r ((i.val:ℝ) / N)|)
      (finite_range _).bddAbove ⟨j,Nat.lt_succ_of_le hj⟩
  have hν : ν S ≤ volume (cutoffMassStrip M n ω j) := by
    rw [show ν = volume.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
    exact measure_mono (image_preimage_subset _ _)
  have hfin : volume (cutoffMassStrip M n ω j) < ⊤ := by
    unfold cutoffMassStrip
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hs : ν.real S ≤ |q-r u| := by
    refine (ENNReal.toReal_mono hfin.ne hν).trans_eq ?_
    change (volume (Ico (min q (r u)) (max q (r u)))).toReal = _
    rw [Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs,abs_sub_comm]
  have hI := norm_setIntegral_le_of_norm_le_const (f := fun z : Ioo (0:ℝ) 1 => tau M z f - c)
    (C := ε) (hν.trans_lt hfin) (fun z hz => hlocal z hz)
  rw [Real.norm_eq_abs] at hI
  have hI' := hI.trans (mul_le_mul_of_nonneg_left hs hε)
  have hr : 0 < r u := exp_pos _
  rw [gridTraceResidual_eq_shell M n ω j hf hC c]
  rw [abs_mul,abs_of_nonneg (div_nonneg (sqrt_nonneg _) hr.le)]
  apply le_trans (b := sqrt N / r u * (ε * |q-r u|))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs <;> try rw [abs_neg]
    all_goals exact hI'
  · rw [show sqrt N / r u * (ε * |q-r u|) = exp u * ε * (sqrt N * |q-r u|) by
      rw [r,exp_neg,div_inv_eq_mul]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hε) hQ
      (by positivity) (by positivity)

theorem abs_gridTraceResidual_global (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |gridTraceResidual M n ((completed n s:ℝ)/population n)
      (currentMass M n ω (completed n s)) (tau M (r s) f) f| ≤
      exp H * (2*C) * scaledCurrentCutoffGrid M n H ω := by
  have hN : 0 < population n := by unfold population; positivity
  have hc := (abs_nonneg _).trans (hb 0)
  have hr : r s ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hs.1)⟩
  apply abs_gridTraceResidual_le M n ω (hs.1.trans hs.2).le
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)) hf hb (by positivity)
  intro a _
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_tau_le_of_unit M (surface_unit_of_model M a a.2) hb)
    (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb))

/-- Measurability on the same row includes the random upper cut in the prior integral. -/
theorem measurable_gridTraceResidual (M : Model d) (n j : ℕ) (u c : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => gridTraceResidual M n u (currentMass M n ω j) c f) := by
  have hm : Measurable (fun z : Noise M.toSamplerData n × Point d =>
      cutTest M (currentMass M n z.1 j) f z.2) := by
    exact (hf.comp measurable_snd).indicator (measurableSet_lt (M.measurable_mass.comp measurable_snd)
      ((measurable_currentMass M n j).comp measurable_fst))
  have hi : Measurable (fun ω => ∫ x, cutTest M (currentMass M n ω j) f x ∂M.prior) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  exact ((hi.sub_const _).sub (((measurable_currentMass M n j).sub_const _).mul_const c)).const_mul _

theorem memLp_gridTraceResidual (M : Model d) (n : ℕ) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => gridTraceResidual M n ((completed n s:ℝ)/population n)
      (currentMass M n ω (completed n s)) (tau M (r s) f) f) 2 (runLaw M.toSamplerData n) := by
  obtain ⟨_,_,hQ⟩ := scaledCurrentCutoff_moments_order M 2 (by decide) (hs.1.trans hs.2).le
  have hm : MemLp (scaledCurrentCutoffGrid M n H) 2 (runLaw M.toSamplerData n) := by
    simpa using (hQ n).2.2.1
  exact (hm.const_smul (exp H * (2*C))).mono'
    (measurable_gridTraceResidual M n _ _ _ hf).aestronglyMeasurable
    (ae_of_all _ fun ω => abs_gridTraceResidual_global M n ω hs hf hb)

/-- Localization can use a growing threshold. Once the grid mesh is below
δ/2, leaving the δ-neighborhood forces Q ≥ δ√N/2. The quadratic error
already controlled in G4.46 then dominates the complement. -/
theorem gridTraceResidual_local_bound (M : Model d) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hc : ContinuousAt (fun v : ℝ => tau M v f) (r s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ ω,
      |gridTraceResidual M n ((completed n s:ℝ)/population n)
        (currentMass M n ω (completed n s)) (tau M (r s) f) f| ≤
        exp H * ε * scaledCurrentCutoffGrid M n H ω + K * gridTrimEnvelope M n H ω := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hc ε hε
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
    apply abs_gridTraceResidual_le M n ω hH
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)) hf hb hε.le
    intro a ha
    have hdist := cutoffMassStrip_subset_timeStrip M n ω (show s ∈ Icc 0 H from ⟨hs.1.le,hs.2.le⟩) ha
    have hr : (Q + 1 / sqrt N) / sqrt N < δ := by
      rw [add_div,div_div,← sq,Real.sq_sqrt hN.le]
      change 1 / N < δ/2 at hmesh
      linarith only [hsmall,hmesh]
    have ha' : dist (a:ℝ) (r s) < δ := by rw [Real.dist_eq,abs_sub_comm]; exact hdist.trans_lt hr
    simpa only [Real.dist_eq] using (hcont ha').le
  · apply (abs_gridTraceResidual_global M n ω hs hf hb).trans
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) hQ)
    rw [mul_assoc (exp H * (2*C))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (le_of_not_gt hsmall) hQ
    rw [div_mul_eq_mul_div Q,← sq] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith only [h,hE]

/-- Fixed-time G4.49 under the original run laws. Continuity is required
only at the observed shell. The two endpoints of the strip are the completed
grid reference and the actual, random current maximum. -/
theorem tendsto_lpNorm_gridTraceResidual (M : Model d) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hc : ContinuousAt (fun v : ℝ => tau M v f) (r s)) :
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
  have he : exp H * ε * B < b := by
    unfold ε
    field_simp
    nlinarith [mul_nonneg hB hb'.le]
  obtain ⟨K,hK,hbound⟩ := gridTraceResidual_local_bound M hs hf hb hc hε
  have hlim' := (hlim.const_mul K).const_add (exp H * ε * B)
  rw [mul_zero,add_zero] at hlim'
  filter_upwards [hbound,hlim'.eventually (gt_mem_nhds he)] with n hdom hn
  let μ := runLaw M.toSamplerData n
  let Q := scaledCurrentCutoffGrid M n H
  let E := gridTrimEnvelope M n H
  have hq : MemLp Q 2 μ := by simpa using (hQ n).2.2.1
  have hq' : lpNorm Q 2 μ ≤ B := by simpa using (hQ n).2.2.2
  have hm : MemLp E 2 μ := by simpa using hE n
  have hu := hq.const_smul (exp H * ε)
  refine lt_of_le_of_lt (lpNorm_mono_real (hu.add (hm.const_smul K)) hdom) ?_
  refine lt_of_le_of_lt (lpNorm_add_le hu (by norm_num)) ?_
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,
    Real.norm_of_nonneg (show 0 ≤ exp H * ε by positivity), Real.norm_of_nonneg hK]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hq' (by positivity)) le_rfl)
  simpa using hn

end NestedSampling
