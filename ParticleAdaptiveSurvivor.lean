module

public import ParticleAdaptiveSurvivorBound
public import ParticleAdaptiveMoment

/-! # Target A, step 3. Survivor averages for integrable marks

For each fixed Borel mark in L¹ of the prior, take the maximum over the
pre-birth clouds through the horizon inside the row expectation. Bounded
unit marks have a common root-population bound. Truncation removes the
envelope for a fixed integrable mark without imposing a convergence rate. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
variable {H : ℝ} (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H)

include E hsel hH in
/-- The horizon constant is independent of the bounded Borel unit mark. -/
theorem integral_survivorError_unit :
    ∃ C : ℝ, ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      Integrable (S.survivorError n H f) (runLaw M.toSamplerData n) ∧
      (∫ ω, S.survivorError n H f ω ∂runLaw M.toSamplerData n) ≤ C / Real.sqrt (population n) := by
  obtain ⟨C,_,hw⟩ := S.wordOrbitRecord_uniform_order W E hsel (m := 2) 1 Nat.one_pos hH
  refine ⟨(1+2*Real.exp H)*(C*((1:ℝ)+1)^2)+E.binMomentBound 1+2, ?_⟩
  intro n f hf hb
  let F := fun i : Fin 2 => if i = 0 then (fun _ : Point d => (1:ℝ)) else f
  have hF (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have hB (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hb]
  have h₁ : F 0 = fun _ => 1 := by simp [F]
  have h₂ : F 1 = f := by simp [F]
  rw [← h₂]
  exact S.integral_survivorError_le_of_orbit W E hH hF hB h₁ n
    (by simpa only [Nat.cast_one] using hw F hF hB 0 h₁ 1 n)

private def unitTrunc (f : Point d → ℝ) (R : ℝ) (x : Point d) :=
  if R < |f x| then 0 else f x / R

private theorem unitTrunc_measurable {f : Point d → ℝ} (hf : Measurable f) (R : ℝ) :
    Measurable (unitTrunc f R) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf))
    measurable_const (hf.div_const R)

private theorem abs_unitTrunc_le (f : Point d → ℝ) {R : ℝ} (hR : 0 < R) (x : Point d) :
    |unitTrunc f R x| ≤ 1 := by
  unfold unitTrunc
  split_ifs with h
  · simp
  · rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact not_lt.mp h

private theorem unitTrunc_error (f : Point d → ℝ) {R : ℝ} (hR : 0 < R) (x : Point d) :
    |f x - R * unitTrunc f R x| = truncationTail f R x := by
  by_cases h : R < |f x| <;> simp [unitTrunc,truncationTail,h,mul_div_cancel₀ _ hR.ne']

private theorem survivorMean_trunc (n k : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) {R : ℝ} (hR : 0 < R) :
    |S.survivorMean n k ω f - R*S.survivorMean n k ω (unitTrunc f R)| ≤
      S.survivorMean n k ω (truncationTail f R) := by
  unfold survivorMean
  dsimp only
  rw [← mul_div_assoc, ← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<n+1),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl (fun _ _ => unitTrunc_error f hR _))

private theorem fluidLiveMean_trunc {f : Point d → ℝ} (hf : Measurable f)
    (hi : Integrable f M.prior) (s : ℝ) {R : ℝ} (hR : 0 < R) :
    |fluidLiveMean M s f - R * fluidLiveMean M s (unitTrunc f R)| ≤
      fluidLiveMean M s (truncationTail f R) := by
  have hm : MeasurableSet {x | M.mass x < r s} := measurableSet_lt M.measurable_mass measurable_const
  have hi' : Integrable (cutTest M (r s) f) M.prior := hi.indicator hm
  have hg : Integrable (unitTrunc f R) M.prior :=
    .of_bound (unitTrunc_measurable hf R).aestronglyMeasurable 1
      (ae_of_all _ (abs_unitTrunc_le f hR))
  have hg' : Integrable (cutTest M (r s) (unitTrunc f R)) M.prior := hg.indicator hm
  have hr : 0 < r s := Real.exp_pos _
  unfold fluidLiveMean
  rw [← mul_div_assoc, ← sub_div,abs_div,abs_of_pos hr,← integral_const_mul,
    ← integral_sub hi' (hg'.const_mul R)]
  apply div_le_div_of_nonneg_right _ hr.le
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  by_cases hx : M.mass x < r s <;> simp [cutTest,hx,unitTrunc_error f hR]

include hH in
private theorem survivorError_trunc {f : Point d → ℝ} (hf : Measurable f) (hi : Integrable f M.prior)
    {R ε : ℝ} (hR : 0 < R) (hε : ∀ s ≤ H, fluidLiveMean M s (truncationTail f R) < ε)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    S.survivorError n H f ω ≤ S.survivorMaximum n H (truncationTail f R) ω +
      R * S.survivorError n H (unitTrunc f R) ω + ε := by
  apply ciSup_le
  intro k
  let t := (k.val:ℝ)/population n
  let g := unitTrunc f R
  have hk : k.val ≤ completed n H := Nat.le_of_lt_succ k.2
  have hs := (S.survivorMean_trunc n k ω f hR).trans
    (S.le_survivorMaximum n k hk ω (truncationTail f R))
  have hU := mul_le_mul_of_nonneg_left (S.le_survivorError n k hk ω g) hR.le
  have hu : |R*S.survivorMean n k ω g - R*fluidLiveMean M t g| ≤
      R * S.survivorError n H g ω := by
    rw [← mul_sub,abs_mul,abs_of_pos hR]
    exact hU
  have hv := (fluidLiveMean_trunc hf hi t hR).trans (hε t (survivor_grid_mem hH hk).2).le
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ (R*fluidLiveMean M t g) _).trans
    (add_le_add ((abs_sub_le _ (R*S.survivorMean n k ω g) _).trans (add_le_add hs hu)) hv)

include E hsel hH

/-- Uniform integrability of the discarded parts permits the maximum over
completed grid indices to be taken inside the expectation. -/
theorem survivorError_L1 {f : Point d → ℝ} (hf : Measurable f) (hi : Integrable f M.prior) :
    (∀ n, Integrable (S.survivorError n H f) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, S.survivorError n H f ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := S.integral_survivorError_unit W E hsel hH
  have hcontrol (δ : ℝ) (hδ : 0 < δ) : ∃ R : ℝ, ∀ n,
      Integrable (S.survivorError n H f) (runLaw M.toSamplerData n) ∧
      (∫ ω, S.survivorError n H f ω ∂runLaw M.toSamplerData n) ≤
        δ + R * (C / Real.sqrt (population n)) + δ := by
    obtain ⟨R,hR,hA,hB⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((S.survivorMaximum_tail_uniform E hH hf hi hδ).and
        (fluidLiveMean_truncationTail_uniform (H := H) hf hi hδ))).exists
    refine ⟨R,fun n => ?_⟩
    let μ := runLaw M.toSamplerData n
    let X := S.survivorMaximum n H (truncationTail f R)
    let Y := S.survivorError n H (unitTrunc f R)
    obtain ⟨hX,hXb⟩ := hA n
    obtain ⟨hY,hYb⟩ := hC n (unitTrunc_measurable hf R) (abs_unitTrunc_le f hR)
    have hsum : Integrable (fun ω => X ω + R * Y ω) μ := hX.add (hY.const_mul R)
    have hU : Integrable (fun ω => X ω + R * Y ω + δ) μ := hsum.add (integrable_const δ)
    have hb := S.survivorError_trunc hH hf hi hR hB n
    have hmain := hU.mono' (S.measurable_survivorError n H hf).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (S.survivorError_nonneg n H f ω)).trans_le (hb ω))
    refine ⟨hmain, (integral_mono hmain hU hb).trans ?_⟩
    change Integrable X μ at hX
    change Integrable Y μ at hY
    rw [integral_add hsum (integrable_const _), integral_add hX (hY.const_mul R),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact add_le_add (add_le_add hXb.le (mul_le_mul_of_nonneg_left hYb hR.le)) le_rfl
  refine ⟨fun n => ((hcontrol 1 zero_lt_one).choose_spec n).1, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · exact fun a ha => Eventually.of_forall fun n => ha.trans_le
      (integral_nonneg (S.survivorError_nonneg n H f))
  intro ε hε
  obtain ⟨R,hR⟩ := hcontrol (ε/3) (by positivity)
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => C / Real.sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hn) _
  have hu := ((hc.const_mul R).const_add (ε/3)).add_const (ε/3)
  filter_upwards [hu.eventually_lt_const (show ε/3+R*0+ε/3 < ε by linarith)] with n h
  exact (hR n).2.trans_lt h

/-- Step 3. Event k+1 uses all survivors after removing the current victim.
Any prior-integrable Borel coordinate is allowed, including coordinate products. -/
theorem survivorMean_uniform {f : Point d → ℝ} (hf : Measurable f) (hi : Integrable f M.prior)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
      ε < |S.survivorMean n k ω f - fluidLiveMean M ((k:ℝ)/population n) f|}) atTop (𝓝 0) := by
  obtain ⟨hX,ht⟩ := S.survivorError_L1 W E hsel hH hf hi
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (by simpa only [zero_div] using ht.div_const ε)
  intro n
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (S.survivorError_nonneg n H f)) (hX n) ε
  rw [le_div_iff₀ hε,mul_comm]
  apply le_trans _ hm
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine measureReal_mono ?_
  rintro ω ⟨k,hk,h⟩
  exact h.le.trans (S.le_survivorError n k hk ω f)

end ParticleReview.AdaptiveRule
