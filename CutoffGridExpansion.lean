module

public import HigherCutoffMoments
public import ExactCutoffCenter

/-! # Exact quantile, strict trim and birth identities at grid times (G4.43–46) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- The boundary term retains all physical labels tied at the current mass. -/
def gridBoundaryMean (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (g : Point d → ℝ) : ℝ :=
  liveMean M.toSamplerData n ω j (fun x => if M.mass x = currentMass M n ω j then g x else 0)

/-- The combined strip and tied-label terms in G4.45, evaluated on the
already shifted test. -/
def gridTrimRemainder (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) (g : Point d → ℝ) : ℝ :=
  let u := (j:ℝ)/population n
  let q := currentMass M n ω j
  sqrt (population n) * ((∫ x, cutoffErrorDensity M u q x * g x ∂M.prior) +
    gridBoundaryMean M n ω j g)

/-- The trace coefficient in G4.44 can be chosen independently of the grid
time, for example at an observation time inside the cell. -/
def gridTraceResidual (M : Model d) (n : ℕ) (u q c : ℝ) (f : Point d → ℝ) : ℝ :=
  sqrt (population n) / r u *
    ((∫ x, cutTest M q f x ∂M.prior) - (∫ x, cutTest M (r u) f x ∂M.prior) - (q-r u)*c)

/-- Exact decomposition at the completed grid time, before centering the live mean. -/
theorem grid_liveMean_exact (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    sqrt (population n) * liveMean M.toSamplerData n ω j g =
      centeredRecord M n ω u (cutTest M q g) +
        sqrt (population n) / r u * (∫ x, cutTest M q g x ∂M.prior) +
        gridTrimRemainder M n ω j g := by
  intro u q
  have hN : 0 < population n := by unfold population; positivity
  have heq : population n * u = j := by dsimp [u]; field_simp
  have he : recordAt M n ω u (cutTest M q g) = recordMean M n ω j (cutTest M q g) := by
    simp [recordAt, completed, heq]
  rw [liveMean_eq_recordMean_cut_add_boundary, centeredRecord, he,
    fluidRecordMean_cutTest_exact M u q hg hb]
  dsimp [gridTrimRemainder,gridBoundaryMean,u,q]
  ring

/-- G4.43 includes the original maximum at j = 0 and any terminal grid point. -/
theorem grid_quantile_exact (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    sqrt (population n) * (q-r u) / r u =
      -centeredRecord M n ω u (cutTest M q (fun _ => 1)) -
        gridTrimRemainder M n ω j (fun _ => 1) := by
  intro u q
  have hone : liveMean M.toSamplerData n ω j (fun _ => 1) = 1 := by
    simp [liveMean, Label, div_self (by positivity : (n:ℝ)+2 ≠ 0)]
  have hi : (∫ x, cutTest M q (fun _ => 1) x ∂M.prior) = q := by
    change (∫ x, {x | M.mass x < q}.indicator (1 : Point d → ℝ) x ∂M.prior) = q
    rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const)]
    exact prior_mass_cut M (currentMass_bounds M n ω j)
  have h := grid_liveMean_exact M n ω j (g := fun _ => 1) measurable_const (fun _ => abs_one.le)
  dsimp only at h
  rw [hone,hi] at h
  have hr : 0 < r u := exp_pos _
  rw [mul_sub,sub_div,mul_div_cancel_right₀ _ hr.ne']
  dsimp only [u,q]
  linear_combination -h

private theorem grid_shifted_prior (M : Model d) {q : ℝ} (hq : q ∈ Icc 0 1)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) (c : ℝ) :
    (∫ x, cutTest M q (fun x => g x - c) x ∂M.prior) =
      (∫ x, cutTest M q g x ∂M.prior) - q*c := by
  have hm : MeasurableSet {x | M.mass x < q} := measurableSet_lt M.measurable_mass measurable_const
  have hi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable C (ae_of_all _ hb)
  change (∫ x, {x | M.mass x < q}.indicator (fun x => g x - c) x ∂M.prior) =
    (∫ x, {x | M.mass x < q}.indicator g x ∂M.prior) - q*c
  rw [integral_indicator hm,integral_indicator hm, integral_sub hi.integrableOn (integrable_const c),
    setIntegral_const, prior_mass_cut M hq,smul_eq_mul]

/-- G4.45 in its form before subtracting the reference record term. Applying
the strict trim to g-c absorbs the unit-mass quantile equation directly. -/
theorem grid_shifted_liveMean_exact (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C)
    (c : ℝ) (hinv : (∫ x, cutTest M (currentMass M n ω j) g x ∂M.prior) =
      ∫ x, cutTest M (currentMass M n ω j) f x ∂M.prior) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    sqrt (population n) * (liveMean M.toSamplerData n ω j g - fluidLiveMean M u f) =
      centeredRecord M n ω u (cutTest M q (fun x => g x - c)) +
        gridTraceResidual M n u q c f + gridTrimRemainder M n ω j (fun x => g x - c) := by
  intro u q
  have hN : 0 < (n:ℝ)+2 := by positivity
  have hsub : liveMean M.toSamplerData n ω j (fun x => g x - c) =
      liveMean M.toSamplerData n ω j g - c := by
    simp only [liveMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Label,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,sub_div]
    rw [mul_div_cancel_left₀ _ hN.ne']
  have h := grid_liveMean_exact M n ω j (hg.sub_const c)
    (fun x => (abs_sub _ _).trans (add_le_add_left (hb x) |c|))
  dsimp only at h
  rw [hsub,grid_shifted_prior M (currentMass_bounds M n ω j) hg hb c,hinv] at h
  have hr : 0 < r u := exp_pos _
  unfold fluidLiveMean gridTraceResidual
  rw [show (∫ x, cutTest M q f x ∂M.prior) - (∫ x, cutTest M (r u) f x ∂M.prior) - (q-r u)*c =
      ((∫ x, cutTest M q f x ∂M.prior) - q*c) - (∫ x, cutTest M (r u) f x ∂M.prior) + r u*c by ring,
      mul_add, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  dsimp only [u,q]
  linear_combination h

/-- G4.45 for the actual post-replacement live mean, with arbitrary trace c. -/
theorem grid_trim_exact (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (c : ℝ) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    let test := fun a => cutTest M a (fun x => f x - c)
    sqrt (population n) * (liveMean M.toSamplerData n ω j f - fluidLiveMean M u f) -
      centeredRecord M n ω u (test (r u)) =
      (centeredRecord M n ω u (test q) - centeredRecord M n ω u (test (r u))) +
        gridTraceResidual M n u q c f + gridTrimRemainder M n ω j (fun x => f x - c) := by
  intro u q test
  rw [grid_shifted_liveMean_exact M n ω j (f := f) hf hb c rfl]
  dsimp only [u,q,test]
  ring

/-- G4.45 for the full fixed-attempt birth kernel, before survivor
normalization. Stationarity applies only to the deterministic prior integral. -/
theorem grid_birth_exact (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (c : ℝ) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    let test := fun a => cutTest M a (fun x => replacementTest M a f x - c)
    sqrt (population n) * (liveMean M.toSamplerData n ω j (replacementTest M q f) - fluidLiveMean M u f) -
      centeredRecord M n ω u (test (r u)) =
      (centeredRecord M n ω u (test q) - centeredRecord M n ω u (test (r u))) +
        gridTraceResidual M n u q c f +
        gridTrimRemainder M n ω j (fun x => replacementTest M q f x - c) := by
  intro u q test
  have hi : (∫ x, cutTest M q (replacementTest M q f) x ∂M.prior) =
      ∫ x, cutTest M q f x ∂M.prior := by
    let S := {x | M.mass x < q}
    have hm : MeasurableSet S := measurableSet_lt M.measurable_mass measurable_const
    change (∫ x, S.indicator (replacementTest M q f) x ∂M.prior) =
      ∫ x, S.indicator f x ∂M.prior
    rw [integral_indicator hm, integral_indicator hm, integral_replacementTest_restrict M q hf hb]
  rw [grid_shifted_liveMean_exact M n ω j (g := replacementTest M q f)
    (measurable_iterate_attemptTest M q M.T hf) (abs_iterate_attemptTest_le M q M.T hb) c hi]
  dsimp only [u,q,test]
  ring

/-- One envelope for all grid times in G4.46. Multiplication by the
shifted-test bound 2C recovers both constants from that estimate. -/
def gridTrimEnvelope (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  let N := population n
  exp (2*H) / (2*sqrt N) * (scaledCurrentCutoffGrid M n H ω)^2 +
    sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω

/-- G4.46 covers arbitrary shifted tests. The bound holds on every run
and retains the sum of the absolute values of the two separate errors. -/
theorem grid_trim_errors_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {j : ℕ} {H : ℝ} (hj : j ≤ completed n H)
    {g : Point d → ℝ} {C : ℝ} (hb : ∀ x, |g x| ≤ C) (hH : 0 ≤ H) :
    let u := (j:ℝ)/population n
    let q := currentMass M n ω j
    sqrt (population n) * (|∫ x, cutoffErrorDensity M u q x * g x ∂M.prior| +
      |gridBoundaryMean M n ω j g|) ≤ gridTrimEnvelope M n H ω * C := by
  intro u q
  let N := population n
  let Q := scaledCurrentCutoffGrid M n H ω
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs := sqrt_pos.mpr hN
  have hc := (abs_nonneg _).trans (hb 0)
  have hu : u ≤ H := (div_le_iff₀ hN).mpr (by
    rw [mul_comm]
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hN.le hH)))
  have hQ : sqrt N * |q-r u| ≤ Q :=
    le_ciSup (f := fun i : Fin (completed n H + 1) =>
      sqrt N * |currentMass M n ω i - r ((i.val:ℝ) / N)|)
      (finite_range _).bddAbove ⟨j,Nat.lt_succ_of_le hj⟩
  have hsq := pow_le_pow_left₀ (mul_nonneg hs.le (abs_nonneg _)) hQ 2
  rw [mul_pow, sq_abs] at hsq
  have hr : (r u)⁻¹ ^ 2 ≤ exp (2*H) := by
    rw [r, Real.exp_neg,inv_inv,← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by push_cast; linarith)
  have he : sqrt N * ((q-r u)^2 / (2*(r u)^2)) ≤ exp (2*H)/(2*sqrt N) * Q^2 := by
    calc
      _ = (r u)⁻¹ ^ 2 / (2*sqrt N) * ((sqrt N)^2 * (q-r u)^2) := by
        have hr' : 0 < r u := exp_pos _
        field_simp
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hr (by positivity)) hsq
        (by positivity) (by positivity)
  have hstrip : |∫ x, cutoffErrorDensity M u q x * g x ∂M.prior| ≤
      (q-r u)^2 / (2*(r u)^2) * C := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le ((integrable_cutoffErrorDensity M u q).abs.mul_const C)
      (ae_of_all _ fun x => ?_)).trans
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_abs_cutoffErrorDensity_le M u
        (currentMass_bounds M n ω j).2) hc
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  have hboundary := (abs_live_boundary_le_record_atom M n ω j q hb).trans
    (mul_le_mul_of_nonneg_right (recordMean_le_historicalAtomMaximum M n ⌈N*H⌉₊ ω
      (hj.trans (Nat.floor_le_ceil _)) q) hc)
  refine (mul_le_mul_of_nonneg_left (add_le_add hstrip hboundary) hs.le).trans ?_
  unfold gridTrimEnvelope
  dsimp only
  rw [mul_add,← mul_assoc,← mul_assoc (sqrt N) _ C,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right he hc) le_rfl

theorem abs_gridTrimRemainder_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {j : ℕ} {H : ℝ} (hj : j ≤ completed n H) (hH : 0 ≤ H)
    {g : Point d → ℝ} {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    |gridTrimRemainder M n ω j g| ≤ gridTrimEnvelope M n H ω * C := by
  unfold gridTrimRemainder
  dsimp only
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)).trans
    (grid_trim_errors_le M n ω hj hb hH)

/-- The same envelope vanishes in every positive integer moment. The
quadratic term uses order 2p of the grid maximum on the original law. -/
theorem gridTrimEnvelope_moments (M : Model d) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    (∀ n, MemLp (gridTrimEnvelope M n H) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (gridTrimEnvelope M n H) p (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let A (n : ℕ) := fun ω => sqrt (population n) * historicalAtomMaximum M n ⌈population n*H⌉₊ ω
  let μ (n : ℕ) := runLaw M.toSamplerData n
  let K (n : ℕ) := exp (2*H) / (2*sqrt (population n))
  obtain ⟨C,hC,hcut⟩ := scaledCurrentCutoff_moments_order M (2*p) (by omega) hH
  let : ENNReal.HolderTriple (↑(2*p:ℕ)) (↑(2*p:ℕ)) (↑p) := by
    constructor
    rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  have hrow (n) : MemLp (gridTrimEnvelope M n H) p (μ n) ∧
      lpNorm (gridTrimEnvelope M n H) p (μ n) ≤ K n * C^2 + lpNorm (A n) p (μ n) := by
    let Q := scaledCurrentCutoffGrid M n H
    obtain ⟨hm,hb⟩ := (hcut n).2.2
    have hQQ : MemLp (Q • Q) p (μ n) := hm.smul hm
    have hA : MemLp (A n) p (μ n) := (lpNorm_scaled_historicalAtomMaximum_le_order M n p hp hH).1
    have hQQ' : lpNorm (Q • Q) p (μ n) ≤ C^2 := by
      have he := eLpNorm_smul_le_mul_eLpNorm (p := ↑(2*p:ℕ)) (q := ↑(2*p:ℕ)) (r := ↑p)
        hm.aestronglyMeasurable hm.aestronglyMeasurable
      rw [← toReal_eLpNorm]
      apply (ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top hm.eLpNorm_ne_top) he).trans
      rw [ENNReal.toReal_mul, toReal_eLpNorm, sq]
      exact mul_self_le_mul_self lpNorm_nonneg hb
    have hEq : gridTrimEnvelope M n H = K n • (Q • Q) + A n := by
      funext ω
      simp [gridTrimEnvelope,K,A,Q,sq]
    rw [hEq]
    refine ⟨(hQQ.const_smul _).add hA, (lpNorm_add_le (hQQ.const_smul _)
      (by exact_mod_cast hp)).trans (add_le_add ?_ le_rfl)⟩
    have hk : 0 ≤ K n := by dsimp [K]; positivity
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hQQ' hk
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hk : Tendsto K atTop (𝓝 0) :=
    Tendsto.const_div_atTop ((tendsto_sqrt_atTop.comp hN).const_mul_atTop (by norm_num : (0:ℝ)<2)) _
  have ha : Tendsto (fun n => lpNorm (A n) p (μ n)) atTop (𝓝 0) :=
    tendsto_lpNorm_scaled_historicalAtomMaximum_order M p hp hH
  exact ⟨fun n => (hrow n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hk.mul_const (C^2)).add ha) (fun _ => lpNorm_nonneg) (fun n => (hrow n).2)⟩

/-- The survivor correction for the birth prediction in G4.46, including
the original tie-breaking permutation at event j+1. -/
theorem scaled_survivor_birth_error_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    sqrt (population n) * |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω j)
        (ω.2 j).1 f - liveMean M.toSamplerData n ω j (replacementTest M (currentMass M n ω j) f)| ≤
      2*C/sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hs := sqrt_pos.mpr hN
  refine (mul_le_mul_of_nonneg_left
    (abs_survivorBirthMean_sub_liveReplacement_borel M n ω j hf hb) hs.le).trans_eq ?_
  field_simp
  rw [sq_sqrt hN.le,mul_comm]

end NestedSampling
