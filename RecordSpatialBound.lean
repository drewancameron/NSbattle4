module

public import BirthBracket
public import RecordTightness
public import InitialEmpiricalCLT
public import SpatialEnvelope

/-! # Finite-row spatial bound for the interpolated records (S1 Lemma 4) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace NestedSampling
variable {d : ℕ}

private def growth (n : ℕ) : ℝ := 1 + (n+1 : ℝ)⁻¹

private theorem growth_ge_one (n : ℕ) : 1 ≤ growth n := by
  exact le_add_of_nonneg_right (by positivity)

private def weightedTest (n j : ℕ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  (growth n ^ (j+1))⁻¹ * f x

private def weightedSum (D : SamplerData d) (n k : ℕ) (f : Point d → ℝ)
    (ω : Noise D n) : ℝ :=
  ∑ j ∈ Finset.range k, birthInnovation D n j (weightedTest n j f) ω

private theorem innovation_const_mul (D : SamplerData d) (n j : ℕ) (ω : Noise D n)
    (f : Point d → ℝ) (c : ℝ) :
    birthInnovation D n j (fun x => c * f x) ω = c * birthInnovation D n j f ω := by
  simp only [birthInnovation, survivorBirthMean, walkTest, integral_const_mul, ← Finset.mul_sum]
  ring

private theorem record_step_spatial (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {B b : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hb0 : 0 ≤ b) (hK : ∀ a x, replacementTest M a f x ≤ f x + b) :
    recordMean M n ω (k+1) f + b ≤ growth n * (recordMean M n ω k f + b) +
      birthInnovation M.toSamplerData n k f ω / population n := by
  let D := M.toSamplerData
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let P := survivorBirthMean D X (ω.2 k).1 f
  have hN : 0 < population n := by unfold population; positivity
  have hs : (∑ j : Fin (n+1), walkTest D (D.likelihood (X i)) f (X (i.succAbove j))) ≤
      ∑ l : Label n, (f (X l) + b) := by
    calc
      _ ≤ ∑ j : Fin (n+1), (f (X (i.succAbove j)) + b) := by
        apply Finset.sum_le_sum
        intro j _
        change walkTest M.toSamplerData (M.likelihood (X i)) f _ ≤ _
        rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ f hf hb]
        exact hK _ _
      _ ≤ _ := by
        rw [Fin.sum_univ_succAbove (fun l => f (X l) + b) i]
        exact le_add_of_nonneg_left (add_nonneg (hp _) hb0)
  have hP : P / population n ≤ (recordMean M n ω k f + b) / (n+1 : ℝ) := by
    have hlive : liveMean D n ω k f ≤ recordMean M n ω k f := by
      rw [recordMean_eq_liveMean_add_deleted]
      exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hp _) hN.le)
    have hsum : (∑ l : Label n, (f (X l) + b)) / population n = liveMean D n ω k f + b := by
      rw [Finset.sum_add_distrib, add_div]
      simp [X, liveMean, Label, population, nsmul_eq_mul]
      field_simp
    change ((∑ j : Fin (n+1), _) / (n+1 : ℝ)) / population n ≤ _
    rw [div_div, mul_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact ((div_le_div_of_nonneg_right hs hN.le).trans_eq hsum).trans (add_le_add_left hlive _)
  rw [recordMean_succ]
  change _ ≤ growth n * _ + (f _ - P) / population n
  rw [sub_div]
  dsimp only [growth]
  simp only [div_eq_mul_inv] at hP ⊢
  linarith only [hP]

private theorem record_grid_spatial (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {B b : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hb0 : 0 ≤ b) (hK : ∀ a x, replacementTest M a f x ≤ f x + b) :
    recordMean M n ω k f + b ≤ growth n ^ k *
      (liveMean M.toSamplerData n ω 0 f + b + weightedSum M.toSamplerData n k f ω / population n) := by
  induction k with
  | zero => simp [recordMean, weightedSum]
  | succ k ih =>
    let D := M.toSamplerData
    have hstep := record_step_spatial M n k ω hf hp hb hb0 hK
    refine hstep.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih
      (zero_le_one.trans (growth_ge_one n))) _).trans_eq ?_)
    have hA : growth n ≠ 0 := (zero_lt_one.trans_le (growth_ge_one n)).ne'
    have hnext : weightedSum D n (k+1) f ω = weightedSum D n k f ω +
        (growth n ^ (k+1))⁻¹ * birthInnovation D n k f ω := by
      rw [weightedSum, Finset.sum_range_succ]
      congr 1
      exact innovation_const_mul D n k ω f _
    rw [hnext, pow_succ]
    field_simp
    ring

/-- Deterministic event-dependent tests bounded by B have a birth martingale
sum with second moment at most k B². -/
theorem integral_birthInnovation_sum_sq_le (D : SamplerData d) (n k : ℕ)
    (g : ℕ → Point d → ℝ) (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (hb : ∀ j x, |g j x| ≤ B) :
    (∫ ω, (∑ j ∈ Finset.range k, birthInnovation D n j (g j) ω)^2 ∂runLaw D n) ≤ k * B^2 := by
  have hgb j : ∃ C : ℝ, ∀ x, |g j x| ≤ C := ⟨B, hb j⟩
  rw [show (fun ω => (∑ j ∈ Finset.range k, birthInnovation D n j (g j) ω)^2) =
    (fun ω => (∑ j ∈ Finset.range k, birthInnovation D n j (g j) ω) *
      (∑ j ∈ Finset.range k, birthInnovation D n j (g j) ω)) from by funext ω; ring,
    integral_birthInnovation_sum_mul D n _ g g hg hg hgb hgb]
  have hi (j) : Integrable (birthPredictableCov D n j (g j) (g j)) (runLaw D n) :=
    integrable_condExp.congr (condExp_birthInnovation_mul D n j _ _ (hg _) (hg _) (hgb _) (hgb _))
  calc
    _ ≤ ∫ _ : Noise D n, ∑ _j ∈ Finset.range k, B^2 ∂runLaw D n := by
      apply integral_mono (integrable_finsetSum _ fun j _ => hi _) (integrable_const _)
      intro ω
      apply Finset.sum_le_sum
      intro j _
      have h := abs_survivorBirthMean_le D (live D n ω j) (ω.2 j).1 (g j * g j)
        (C := B^2) (fun x => by simpa only [Pi.mul_apply, ← sq, abs_sq] using
          (sq_le_sq.mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans (hb j x))] using hb j x)))
      dsimp only [birthPredictableCov]
      exact (sub_le_self _ (mul_self_nonneg _)).trans ((le_abs_self _).trans h)
    _ = _ := by simp [nsmul_eq_mul]

private theorem weighted_bound (n j : ℕ) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (x : Point d) : |weightedTest n j f x| ≤ B := by
  have h' : 1 ≤ growth n ^ (j+1) := one_le_pow₀ (growth_ge_one n)
  rw [weightedTest, abs_mul, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h'))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h')).trans (hb x)

/-- One-sided Chebyshev bound for the discounted birth innovations through the
ceiling event. The normalized second moment is O(1/N) at fixed t. -/
private theorem weightedSum_tail (D : SamplerData d) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => runLaw D n {ω | δ ≤ weightedSum D n ⌈population n * t⌉₊ f ω / population n})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((t+1) * B^2 / δ^2) / population n) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim) (fun _ => bot_le)
  intro n
  let N := population n
  let k := ⌈N*t⌉₊
  let S := weightedSum D n k f
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hN1 : 1 ≤ N := by dsimp [N, population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk : (k : ℝ) ≤ N*(t+1) := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hN.le ht)).le
    dsimp [k]
    linarith
  have hg (j : ℕ) : Measurable (weightedTest n j f) := measurable_const.mul hf
  have hgb (j : ℕ) : ∀ x, |weightedTest n j f x| ≤ B := weighted_bound _ _ hb
  have hL : MemLp S 2 (runLaw D n) := by
    apply memLp_finsetSum
    intro j _
    apply MemLp.of_bound (integrable_birthInnovation D n j _ (hg j) ⟨_, hgb j⟩).aestronglyMeasurable (2*B)
    exact ae_of_all _ (abs_birthInnovation_le D n j _ (hgb j))
  have hvar : (∫ ω, S ω ^ 2 ∂runLaw D n) ≤ k * B^2 :=
    integral_birthInnovation_sum_sq_le D n k _ hg hgb
  let A := {ω | δ ≤ S ω / N}
  have hsub : A ⊆ {ω | (δ*N)^2 ≤ S ω ^ 2} := by
    intro ω hω
    exact pow_le_pow_left₀ (mul_nonneg hδ.le hN.le) ((le_div_iff₀ hN).mp hω) 2
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (runLaw D n) fun ω => sq_nonneg (S ω))
    hL.integrable_sq ((δ*N)^2)
  have hprob : (runLaw D n).real A ≤ ((t+1)*B^2/δ^2)/N := by
    have h1 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := runLaw D n) hsub) (sq_nonneg (δ*N))
    have h2 := (h1.trans (hmark.trans hvar)).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg B))
    apply (le_div_iff₀ hN).mpr
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    apply (mul_le_mul_iff_left₀ hN).mp
    linarith only [h2]
  change (runLaw D n) A ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (runLaw D n) A)]
  exact ENNReal.ofReal_le_ofReal hprob

private theorem growth_ceiling_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    growth n ^ ⌈population n*t⌉₊ ≤ Real.exp (t+(t+1)/(n+1)) := by
  let k := ⌈population n*t⌉₊
  have hN : 0 ≤ population n := by unfold population; positivity
  have hk := Nat.ceil_lt_add_one (mul_nonneg hN ht)
  calc
    _ ≤ (Real.exp (n+1 : ℝ)⁻¹)^k :=
      pow_le_pow_left₀ (zero_le_one.trans (growth_ge_one n))
        (by simpa only [growth, add_comm] using Real.add_one_le_exp (n+1 : ℝ)⁻¹) _
    _ = Real.exp (k * (n+1 : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity : 0 < (n+1 : ℝ))).mpr
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      dsimp [k, population] at *
      linarith

/-- The S1 spatial envelope at a fixed time for the actual interpolated records.
The scalar b can be taken to be c times the spatial integral of the test. -/
theorem recordAt_spatial_tail_of_bound (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {B b : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hb0 : 0 ≤ b) (hK : ∀ a x, replacementTest M a f x ≤ f x + b) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | Real.exp t * (∫ x, f x ∂M.prior) + (Real.exp t - 1)*b + ε ≤ recordAt M n ω t f})
      atTop (𝓝 0) := by
  let D := M.toSamplerData
  let P := ∫ x, f x ∂M.prior
  let δ := ε / (4 * Real.exp t)
  let k := fun n => ⌈population n*t⌉₊
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfit : Integrable f D.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hinit := initial_liveMean_lln D hf hfit hδ
  have hbirth := weightedSum_tail D ht hf hb hδ
  have hP : 0 ≤ P := integral_nonneg hp
  have hdecay : Tendsto (fun n : ℕ => (t+1)/(n+1 : ℝ)) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop) _
  have hfactor : Tendsto (fun n : ℕ => Real.exp (t+(t+1)/(n+1))*(P+b+2*δ))
      atTop (𝓝 (Real.exp t*(P+b+2*δ))) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp (hdecay.const_add t)).mul_const (P+b+2*δ)
  have hgap : Real.exp t*(P+b+2*δ) < Real.exp t*P+(Real.exp t-1)*b+ε+b := by
    have hcancel : Real.exp t * δ = ε/4 := by dsimp [δ]; field_simp
    linarith only [hcancel, hε]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hinit.add hbirth) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hfactor.eventually_lt_const hgap] with n hn
  let A := {ω | δ ≤ |liveMean D n ω 0 f - P|}
  let J := {ω | δ ≤ weightedSum D n (k n) f ω / population n}
  refine (measure_mono (t := A ∪ J) ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra! hbad
  have hnot : ω ∉ A ∧ ω ∉ J := not_or.mp hbad
  have h1 : liveMean D n ω 0 f < P+δ := by
    have hsmall : |liveMean D n ω 0 f - P| < δ := lt_of_not_ge hnot.1
    linarith [(abs_lt.mp hsmall).2]
  have h2 : weightedSum D n (k n) f ω / population n < δ := lt_of_not_ge hnot.2
  have hg := record_grid_spatial M n (k n) ω hf hp hb hb0 hK
  have he := (mul_le_mul_of_nonneg_left (by linarith only [h1, h2] :
      liveMean D n ω 0 f + b + weightedSum D n (k n) f ω / population n ≤ P+b+2*δ)
        (pow_nonneg (zero_le_one.trans (growth_ge_one n)) _)).trans
    (mul_le_mul_of_nonneg_right (growth_ceiling_le n ht) (by linarith : 0 ≤ P+b+2*δ))
  have hN : 0 < population n := by unfold population; positivity
  have hkt : t ≤ (k n : ℝ)/population n :=
    (le_div_iff₀ hN).mpr (by simpa [k, mul_comm] using Nat.le_ceil (population n*t))
  have hgrid : recordAt M n ω ((k n : ℝ)/population n) f = recordMean M n ω (k n) f := by
    have hx : population n * ((k n : ℝ)/population n) = k n := by field_simp
    simp [recordAt, completed, hx]
  have hmon := recordAt_mono_time M n ω ht hkt hp
  rw [hgrid] at hmon
  change Real.exp t*P + (Real.exp t-1)*b + ε ≤ recordAt M n ω t f at hω
  linarith only [hmon, hg.trans he, hω, hn]

/-- The finite-row probability of exceeding the deterministic S1 (14) envelope
by any positive margin tends to zero at every fixed time, including endpoints. -/
theorem recordAt_spatial_tail (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hi : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | Real.exp t * (∫ x, f x ∂M.prior) +
        (Real.exp t - 1) * (replacementSpatialConstant M * ∫ x, f x) + ε ≤
          recordAt M n ω t f}) atTop (𝓝 0) :=
  recordAt_spatial_tail_of_bound M ht hf hp hb
    (mul_nonneg (replacementSpatialConstant_nonneg M) (integral_nonneg hp))
    (fun a x => replacementTest_le_spatialEnvelope M a hf hp hb hi x) hε

end NestedSampling
