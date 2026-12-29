module

public import ParticleAdaptiveLocalStrip
import all LocalShellStripLimit
public import WordShellContinuity
import CenteredClassError

/-! # Uniform interior shell estimate for the adaptive live companion (G5.40) -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- G4.48 with signed orientation, using only interior shell values. -/
theorem gridTraceResidual_eq_shell (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (c : ℝ) :
    let u := (j:ℝ)/population n
    let q := S.currentMass n ω j
    let I := ∫ z in (Subtype.val ⁻¹' S.cutoffMassStrip n ω j : Set (Ioo (0:ℝ) 1)),
      tau M z f - c ∂(volume.comap Subtype.val)
    gridTraceResidual M n u q c f = sqrt (population n) / r u *
      (if r u ≤ q then I else -I) := by
  intro u q I
  have hq := S.currentMass_bounds n ω j
  have hr : r u ∈ Icc 0 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (neg_nonpos.mpr (by dsimp [u,population]; positivity))⟩
  have hs : S.cutoffMassStrip n ω j = Ico (min q (r u)) (max q (r u)) := rfl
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
theorem abs_gridTraceResidual_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) {j : ℕ} (hj : j ≤ completed n H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {c ε : ℝ} (hε : 0 ≤ ε)
    (hlocal : ∀ z : Ioo (0:ℝ) 1, (z:ℝ) ∈ S.cutoffMassStrip n ω j → |tau M z f - c| ≤ ε) :
    |gridTraceResidual M n ((j:ℝ)/population n) (S.currentMass n ω j) c f| ≤
      exp H * ε * S.scaledCurrentCutoffGrid n H ω := by
  let N := population n
  let q := S.currentMass n ω j
  let u := (j:ℝ)/N
  let ν : Measure (Ioo (0:ℝ) 1) := volume.comap Subtype.val
  let A := (Subtype.val ⁻¹' S.cutoffMassStrip n ω j : Set (Ioo (0:ℝ) 1))
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hu : u ≤ H := (div_le_iff₀ hN).mpr (by
    rw [mul_comm]
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hN.le hH)))
  have hQ : sqrt N * |q-r u| ≤ S.scaledCurrentCutoffGrid n H ω :=
    le_ciSup (f := fun i : Fin (completed n H + 1) =>
      sqrt N * |S.currentMass n ω i - r ((i.val:ℝ) / N)|)
      (finite_range _).bddAbove ⟨j,Nat.lt_succ_of_le hj⟩
  have hν : ν A ≤ volume (S.cutoffMassStrip n ω j) := by
    rw [show ν = volume.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
    exact measure_mono (image_preimage_subset _ _)
  have hfin : volume (S.cutoffMassStrip n ω j) < ⊤ := by
    unfold cutoffMassStrip
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hs : ν.real A ≤ |q-r u| := by
    refine (ENNReal.toReal_mono hfin.ne hν).trans_eq ?_
    change (volume (Ico (min q (r u)) (max q (r u)))).toReal = _
    rw [Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs,abs_sub_comm]
  have hI := norm_setIntegral_le_of_norm_le_const (f := fun z : Ioo (0:ℝ) 1 => tau M z f - c)
    (C := ε) (hν.trans_lt hfin) (fun z hz => hlocal z hz)
  rw [Real.norm_eq_abs] at hI
  have hI' := hI.trans (mul_le_mul_of_nonneg_left hs hε)
  have hr : 0 < r u := exp_pos _
  rw [S.gridTraceResidual_eq_shell n ω j hf hC c]
  rw [abs_mul,abs_of_nonneg (div_nonneg (sqrt_nonneg _) hr.le)]
  apply le_trans (b := sqrt N / r u * (ε * |q-r u|))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs <;> try rw [abs_neg]
    all_goals exact hI'
  · rw [show sqrt N / r u * (ε * |q-r u|) = exp u * ε * (sqrt N * |q-r u|) by
      rw [r,exp_neg,div_inv_eq_mul]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hε) hQ
      (by positivity) (by positivity)

/-- At every s ∈ (0,H] the grid maximum up to H bounds the deterministic
strip. Taking a short H gives the incoming estimate without a trace at zero. -/
theorem abs_gridTraceResidual_on_prefix (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Ioc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f| ≤
      exp H * (2*B) * S.scaledCurrentCutoffGrid n H ω := by
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hr : r s ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)⟩
  apply S.abs_gridTraceResidual_le n ω (hs.1.le.trans hs.2)
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)) hf hb (by positivity)
  intro a _
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_tau_le_of_unit M (surface_unit_of_model M a a.2) hb)
    (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb))

/-- G5.40 localized at a fixed cutoff threshold. Every mass in the oriented
strip is within R/√N + 1/N of the physical reference shell. Compactness
therefore supplies a single threshold for every observation in [η,H]. -/
theorem gridTraceResidual_interior_localization
    {η H : ℝ} (hη : 0 < η) (hηH : η ≤ H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hc : ∀ a ∈ Icc (r H) (r η), ContinuousAt (fun b : ℝ => tau M b f) a)
    {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) s, s ∈ Icc η H →
      |gridTraceResidual M n ((completed n s:ℝ)/population n)
        (S.currentMass n ω (completed n s)) (tau M (r s) f) f| ≤
        exp H * β * R + (exp H * (2*B) / R) * (S.scaledCurrentCutoffGrid n H ω)^2 := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.mem_uniformity_dist.mp
    (isCompact_Icc.uniformContinuousAt_of_continuousAt _ hc (Metric.dist_mem_uniformity hβ))
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun n => R / sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hmesh : Tendsto (fun n => 1 / population n) atTop (𝓝 0) := Tendsto.const_div_atTop hN _
  have hdist := (hroot.add hmesh).eventually_lt_const (show 0+0 < δ by simpa using hδ)
  have hB := (abs_nonneg _).trans (hb 0)
  filter_upwards [hdist] with n hn
  intro ω s hs
  let Q := S.scaledCurrentCutoffGrid n H ω
  have hpop : 0 < population n := by unfold population; positivity
  have hQ : 0 ≤ Q := S.scaledCurrentCutoffGrid_nonneg n H ω
  have hs' : s ∈ Ioc 0 H := ⟨hη.trans_le hs.1,hs.2⟩
  by_cases hsmall : Q ≤ R
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (S.abs_gridTraceResidual_le n ω (hη.le.trans hηH)
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hpop.le)) hf hb hβ.le ?_).trans
      (mul_le_mul_of_nonneg_left hsmall (by positivity))
    intro a ha
    have hr : r s ∈ Icc (r H) (r η) :=
      ⟨exp_le_exp.mpr (neg_le_neg hs.2),exp_le_exp.mpr (neg_le_neg hs.1)⟩
    have h := S.cutoffMassStrip_subset_timeStrip n ω (Ioc_subset_Icc_self hs') ha
    rw [add_div,div_div,← sq,sq_sqrt hpop.le] at h
    have hd : dist (r s) (a:ℝ) < δ :=
      h.trans_lt ((add_le_add (div_le_div_of_nonneg_right hsmall (sqrt_nonneg _)) le_rfl).trans_lt hn)
    have hτ : dist (tau M (r s) f) (tau M a f) < β := hcont hd hr
    simpa only [Real.dist_eq,abs_sub_comm (tau M (r s) f)] using hτ.le
  · apply (S.abs_gridTraceResidual_on_prefix n ω hs' hf hb).trans
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      exp H * (2*B) * Q = (exp H * (2*B) / R) * (R * Q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [sq]; gcongr; exact (not_le.mp hsmall).le)
        (by positivity)

/-- The original-row strip has an arbitrarily small measurable L² majorant
simultaneously for every time in the closed interior window. The complement
of the localization event uses the fourth moment of the grid maximum. -/
theorem gridTraceResidual_interior_envelope {P : Type} (W : WalkFamily M P) {η H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H)
    (hη : 0 < η) (hηH : η ≤ H) {f : Point d → ℝ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ D : Noise M.toSamplerData n → ℝ,
      MemLp D 2 (runLaw M.toSamplerData n) ∧ lpNorm D 2 (runLaw M.toSamplerData n) < ε ∧
      (∀ ω, 0 ≤ D ω) ∧ ∀ ω s, s ∈ Icc η H →
        |gridTraceResidual M n ((completed n s:ℝ)/population n)
          (S.currentMass n ω (completed n s)) (tau M (r s) f) f| ≤ D ω := by
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨C,hC,hQ⟩ := S.scaledCurrentCutoff_moments_order W E hsel 4 (by decide) (hη.le.trans hηH)
  let K := exp H * (2*B)
  have hK : 0 ≤ K := by unfold K; positivity
  let R := 1 + 2*K*C^2/ε
  have hR : 0 < R := by unfold R; positivity
  have htail : (K/R)*C^2 < ε/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hR]
    dsimp [R]
    field_simp
    nlinarith
  let β := ε / (2 * exp H * R)
  have hβ : 0 < β := by unfold β; positivity
  have hloc : exp H * β * R = ε/2 := by unfold β; field_simp
  have hc (a) (ha : a ∈ Icc (r H) (r η)) :
      ContinuousAt (fun b : ℝ => tau M b f) a := by
    have ha' : a ∈ Ioo (0:ℝ) 1 :=
      ⟨(exp_pos _).trans_le ha.1,ha.2.trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))⟩
    exact continuousAt_tau_wordTest M hf hb [] ha' (by simp [wordCutMasses])
  filter_upwards [S.gridTraceResidual_interior_localization hη hηH hf.measurable hb hc hR hβ]
    with n hbound
  let Q := S.scaledCurrentCutoffGrid n H
  let μ := runLaw M.toSamplerData n
  have hq : MemLp Q 4 μ := (hQ n).2.2.1
  have hq' : lpNorm Q 4 μ ≤ C := (hQ n).2.2.2
  obtain ⟨hm,hm'⟩ := lpNorm_mul_four_four_le hq hq
  have hnorm := hm'.trans (mul_self_le_mul_self lpNorm_nonneg hq')
  let D := (fun _ : Noise M.toSamplerData n => ε/2) + (K/R) • (Q*Q)
  have hconst : MemLp (fun _ : Noise M.toSamplerData n => ε/2) 2 μ := memLp_const _
  refine ⟨D,hconst.add (hm.const_smul _),?_,?_,?_⟩
  · apply lt_of_le_of_lt (lpNorm_add_le hconst (by norm_num))
    simp only [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (div_nonneg hK hR.le)]
    have hconst' : lpNorm (fun _ : Noise M.toSamplerData n => ε/2) 2 μ = ε/2 := by
      simp [Real.norm_of_nonneg (half_pos hε).le,μ]
    rw [hconst']
    linarith only [mul_le_mul_of_nonneg_left hnorm (div_nonneg hK hR.le),htail,
      sq C]
  · intro ω
    change 0 ≤ ε/2 + K/R*(Q ω * Q ω)
    positivity [mul_self_nonneg (Q ω)]
  · intro ω s hs
    simpa only [hloc,D,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sq] using hbound ω s hs

end ParticleReview.AdaptiveRule
