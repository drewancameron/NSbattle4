module

public import RefreshDrivingVector
public import RefreshRecursion
public import InitialCovariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # The scheduled driving field in row L² (G2T.52)

The orthogonal sum uses deletion-conditional covariances and the actual
uniform choice among surviving labels. Markov factors suffice. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (R : RefreshSchedule M)

theorem integral_birthInnovation_mul_eq_zero (n : ℕ)
    {r s : ℕ} (hrs : r < s) (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (∫ ω, R.birthInnovation n r f ω * R.birthInnovation n s g ω ∂runLaw M.toSamplerData n) = 0 := by
  let μ := runLaw M.toSamplerData n
  let F := completedFiltration M.toSamplerData n
  let X := R.birthInnovation n r f
  let Y := R.birthInnovation n s g
  have hX : Measurable[F s] X :=
    (R.measurable_birthInnovation_completed n r f hf hbf).mono (F.mono hrs) le_rfl
  have hY : Integrable Y μ := R.integrable_birthInnovation n s g hg hbg
  obtain ⟨C, hC⟩ := hbf
  have hXY : Integrable (X * Y) μ := hY.bdd_mul
    ((hX.mono (F.le s) le_rfl).aestronglyMeasurable)
    (ae_of_all _ (R.abs_birthInnovation_le n r f hC))
  have hzero : μ[X * Y | F s] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hXY hY).trans ?_
    filter_upwards [R.condExp_birthInnovation_completed n s g hg hbg] with ω hω
    exact mul_eq_zero_of_right _ hω
  calc
    _ = ∫ ω, μ[X * Y | F s] ω ∂μ := (integral_condExp (F.le s)).symm
    _ = 0 := (integral_congr_ae hzero).trans (by simp)

/-- Exact covariance isometry for any finite set of birth events with deterministic
event-dependent tests. Taking S = range k sums the first k completed replacements. -/
theorem integral_birthInnovation_sum_mul (n : ℕ) (S : Finset ℕ)
    (f g : ℕ → Point d → ℝ) (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hbf : ∀ k, ∃ C : ℝ, ∀ x, |f k x| ≤ C) (hbg : ∀ k, ∃ C : ℝ, ∀ x, |g k x| ≤ C) :
    (∫ ω, (∑ r ∈ S, R.birthInnovation n r (f r) ω) * (∑ s ∈ S, R.birthInnovation n s (g s) ω)
      ∂runLaw M.toSamplerData n) = ∫ ω, ∑ r ∈ S, R.birthPredictableCov n r (f r) (g r) ω ∂runLaw M.toSamplerData n := by
  let μ := runLaw M.toSamplerData n
  let X r := R.birthInnovation n r (f r)
  let Y s := R.birthInnovation n s (g s)
  let cov r := R.birthPredictableCov n r (f r) (g r)
  have hXY (r s) : Integrable (fun ω => X r ω * Y s ω) μ :=
    R.integrable_birthInnovation_mul n r s _ _ (hf r) (hg s) (hbf r) (hbg s)
  have heq (r) : μ[X r * Y r | deletionSigma M.toSamplerData n r] =ᵐ[μ] cov r :=
    R.condExp_birthInnovation_mul n r _ _ (hf r) (hg r) (hbf r) (hbg r)
  have hdiag (r) : (∫ ω, X r ω * Y r ω ∂μ) = ∫ ω, cov r ω ∂μ :=
    (integral_condExp ((deletionSigma_le_completed_succ M.toSamplerData n r).trans
      ((completedFiltration M.toSamplerData n).le _))).symm.trans (integral_congr_ae (heq r))
  have hoff (r s) (hrs : r ≠ s) : (∫ ω, X r ω * Y s ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hrs with h | h
    · exact R.integral_birthInnovation_mul_eq_zero n h _ _ (hf r) (hg s) (hbf r) (hbg s)
    · simpa only [mul_comm] using
        R.integral_birthInnovation_mul_eq_zero n h _ _ (hg s) (hf r) (hbg s) (hbf r)
  change (∫ ω, (∑ r ∈ S, X r ω) * (∑ s ∈ S, Y s ω) ∂μ) = ∫ ω, ∑ r ∈ S, cov r ω ∂μ
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum S (fun r _ => integrable_finsetSum S fun s _ => hXY r s),
    integral_finsetSum _ (fun r _ => integrable_condExp.congr (heq r))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finsetSum _ (fun s _ => hXY r s),
    Finset.sum_eq_single_of_mem r hr (fun s _ h => hoff r s h.symm)]
  exact hdiag r

/-- Deterministic event-dependent tests bounded by B have a birth martingale
sum with second moment at most k B². -/
theorem integral_birthInnovation_sum_sq_le (n k : ℕ)
    (g : ℕ → Point d → ℝ) (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (hb : ∀ j x, |g j x| ≤ B) :
    (∫ ω, (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω)^2 ∂runLaw M.toSamplerData n) ≤ k * B^2 := by
  have hgb j : ∃ C : ℝ, ∀ x, |g j x| ≤ C := ⟨B, hb j⟩
  rw [show (fun ω => (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω)^2) =
    (fun ω => (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω) *
      (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω)) from by funext ω; ring,
    R.integral_birthInnovation_sum_mul n _ g g hg hg hgb hgb]
  have hi (j) : Integrable (R.birthPredictableCov n j (g j) (g j)) (runLaw M.toSamplerData n) :=
    integrable_condExp.congr (R.condExp_birthInnovation_mul n j _ _ (hg _) (hg _) (hgb _) (hgb _))
  calc
    _ ≤ ∫ _ : Noise M.toSamplerData n, ∑ _j ∈ Finset.range k, B^2 ∂runLaw M.toSamplerData n := by
      apply integral_mono (integrable_finsetSum _ fun j _ => hi _) (integrable_const _)
      intro ω
      apply Finset.sum_le_sum
      intro j _
      have h := R.abs_survivorRefreshMean_le (R.live n ω j) (ω.2 j).1 (f := g j * g j)
        (C := B^2) (fun x => by simpa only [Pi.mul_apply, ← sq, abs_sq] using
          (sq_le_sq.mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans (hb j x))] using hb j x)))
      dsimp only [birthPredictableCov]
      exact (sub_le_self _ (mul_self_nonneg _)).trans ((le_abs_self _).trans h)
    _ = _ := by simp [nsmul_eq_mul]

theorem integral_initial_mul_birthInnovation (n k : ℕ)
    {h : (Label n → Point d) → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C)
    {f : Point d → ℝ} (hf : Measurable f) (hbf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    (∫ ω, h ω.1 * R.birthInnovation n k f ω ∂runLaw M.toSamplerData n) = 0 := by
  obtain ⟨_, hpay, hpred, hmean⟩ := R.borelBirthLaw n k f hf hbf
  change Integrable (fun ω => survivorRefreshMean M R.moves (R.live n ω k) (ω.2 k).1 f) (runLaw M.toSamplerData n) at hpred
  have hinit : AEStronglyMeasurable (fun ω : Noise M.toSamplerData n => h ω.1) (runLaw M.toSamplerData n) :=
    (hh.comp measurable_fst).aestronglyMeasurable
  have hbound := ae_of_all (runLaw M.toSamplerData n) (fun ω => hb ω.1)
  simp only [birthInnovation, mul_sub]
  rw [integral_sub (hpay.bdd_mul hinit hbound) (hpred.bdd_mul hinit hbound)]
  exact sub_eq_zero.mpr (hmean (fun history => h history.1) (hh.comp measurable_fst)
    ⟨C, fun history => hb history.1⟩)

/-- The factorial bound summed on the physical shell, uniformly in position. -/
theorem abs_backward_le_exp {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    |refreshBackward M R.moves s t f x| ≤ C * Real.exp (2 * (t-s)) := by
  have h := abs_refreshBackwardTerm_le M R.moves R.markov_moves hs hst hb
  have hsum := (Real.summable_pow_div_factorial (2*(t-s))).mul_left C
  apply (tsum_of_norm_bounded (f := fun k => refreshBackwardTerm M R.moves t f k s x) hsum.hasSum
    (fun k => h k x)).trans_eq
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- A finite row prefix with an initial test and deterministic event-dependent birth tests.
The two summands are scaled by their respective powers of the population size. -/
theorem integral_initial_add_birth_sum_sq_le (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (g : ℕ → Point d → ℝ)
    (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ j x, |g j x| ≤ B) :
    let D := M.toSamplerData
    (∫ ω, (Real.sqrt (population n) * (NestedSampling.liveMean D n ω 0 f - ∫ x, f x ∂M.prior) +
      (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω) / Real.sqrt (population n))^2
      ∂runLaw M.toSamplerData n) ≤ (1 + k / population n) * B^2 := by
  intro D
  let μ := runLaw M.toSamplerData n
  let N := population n
  let a := Real.sqrt N
  have hN : 0 < N := by dsimp [N, population]; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hN
  have ha2 : a^2 = N := Real.sq_sqrt hN.le
  let m := ∫ x, f x ∂M.prior
  let L (X : Label n → Point d) := (∑ i, f (X i)) / N - m
  let S (ω : Noise M.toSamplerData n) := ∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω
  have hLm : Measurable L :=
    ((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _
  have hL (X) : |L X| ≤ B + |m| := by
    unfold L
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => bf (X i))).trans_eq ?_)
    simp [Label, N, population, nsmul_eq_mul, mul_comm]
  have hL₂ : MemLp (fun ω : Noise M.toSamplerData n => L ω.1) 2 μ := .of_bound
    (hLm.comp measurable_fst).aestronglyMeasurable _ (ae_of_all _ fun ω => hL ω.1)
  have hS₂ : MemLp S 2 μ := memLp_finsetSum _ fun j _ => MemLp.of_bound
    (R.integrable_birthInnovation n j (g j) (hg j) ⟨B,bg j⟩).aestronglyMeasurable _
    (ae_of_all _ (R.abs_birthInnovation_le n j (g j) (bg j)))
  have hcross : (∫ ω : Noise M.toSamplerData n, L ω.1 * S ω ∂μ) = 0 := by
    simp only [S, Finset.mul_sum]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun j _ =>
        R.integral_initial_mul_birthInnovation n j hLm hL (hg j) ⟨B,bg j⟩
    · intro j _
      exact (R.integrable_birthInnovation n j _ (hg j) ⟨B,bg j⟩).bdd_mul
        (hLm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun ω => hL ω.1)
  have hf₂ : MemLp f 2 M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have hmean : (∫ ω, NestedSampling.liveMean D n ω 0 f ∂μ) = m := by
    simpa [NestedSampling.recordMean, D, μ, m] using integral_recordMean_zero M n hf bf
  have hvar : (∫ ω : Noise M.toSamplerData n, (L ω.1)^2 ∂μ) = variance f M.prior / N := by
    have h := covariance_initial_liveMean D n hf₂ hf₂
    rw [covariance_self (NestedSampling.measurable_liveMean D n 0 hf).aemeasurable,
      covariance_self hf.aemeasurable, variance_eq_integral (NestedSampling.measurable_liveMean D n 0 hf).aemeasurable,
      hmean] at h
    exact h
  have hprior : variance f M.prior ≤ B^2 := by
    apply (variance_le_expectation_sq hf.aestronglyMeasurable).trans
    exact (integral_mono hf₂.integrable_sq (integrable_const (B^2)) (fun x => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2)).trans_eq (by simp)
  have hbirth := R.integral_birthInnovation_sum_sq_le n k g hg bg
  change (∫ ω, S ω ^ 2 ∂μ) ≤ k * B^2 at hbirth
  change (∫ ω : Noise M.toSamplerData n, (a * L ω.1 + S ω / a)^2 ∂μ) ≤ _
  have he (ω : Noise M.toSamplerData n) : (a * L ω.1 + S ω / a)^2 =
      N * L ω.1^2 + 2 * (L ω.1 * S ω) + S ω^2 / N := by
    rw [← ha2]
    field_simp
    ring
  simp_rw [he]
  have i₁ : Integrable (fun ω : Noise M.toSamplerData n => N * L ω.1^2) μ := hL₂.integrable_sq.const_mul N
  have i₂ : Integrable (fun ω : Noise M.toSamplerData n => 2 * (L ω.1 * S ω)) μ :=
    (hL₂.integrable_mul hS₂).const_mul 2
  have i₁₂ : Integrable (fun ω : Noise M.toSamplerData n => N * L ω.1^2 + 2 * (L ω.1 * S ω)) μ := i₁.add i₂
  rw [integral_add i₁₂ (hS₂.integrable_sq.div_const N), integral_add i₁ i₂,
    integral_const_mul, integral_const_mul, integral_div, hcross, hvar]
  calc
    _ = variance f M.prior + (∫ ω, S ω ^ 2 ∂μ) / N := by field_simp; ring
    _ ≤ B^2 + k * B^2 / N := add_le_add hprior (div_le_div_of_nonneg_right hbirth hN.le)
    _ = _ := by dsimp [N]; ring

/-- G2T.52 under the original row law. Each completed birth uses its own
event time, and the bound is uniform in the row and the terminal time on [0,H]. -/
theorem integral_backwardNoise_sq_le {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, (R.backwardNoise t f n ω)^2 ∂runLaw M.toSamplerData n) ≤
      (1+H) * Real.exp (4*H) * C^2 := by
  let N := population n
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hmeas (s : ℝ) (hs : 0 ≤ s) : Measurable (refreshBackward M R.moves s t f) := by
    rcases le_total s t with h | h
    · exact (refreshBackwardRegular_of_model M R.moves R.markov_moves t f hf ⟨C,hb⟩ s t hs h le_rfl).1
    · rwa [refreshBackward_eq_of_le M R.moves h]
  have hbound (s : ℝ) (hs : 0 ≤ s) (x) : |refreshBackward M R.moves s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (R.abs_backward_le_exp hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [refreshBackward_eq_of_le M R.moves h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let s (j : ℕ) := ((j+1 : ℕ) : ℝ) / N
  have hs (j) : 0 ≤ s j := div_nonneg (Nat.cast_nonneg _) hN.le
  have h := R.integral_initial_add_birth_sum_sq_le n (completed n t) (hmeas 0 le_rfl)
    (fun j => refreshBackward M R.moves (s j) t f) (fun j => hmeas _ (hs j)) (hbound 0 le_rfl)
    (fun j => hbound _ (hs j))
  have hfloor : (completed n t : ℝ) ≤ N * t := Nat.floor_le (mul_nonneg hN.le ht.1)
  have hk : (completed n t : ℝ) / N ≤ H :=
    ((div_le_iff₀ hN).mpr (by simpa only [mul_comm t N] using hfloor)).trans ht.2
  apply h.trans ((mul_le_mul_of_nonneg_right (add_le_add_right hk 1) (sq_nonneg B)).trans_eq ?_)
  rw [show 4*H = 2*H + 2*H by ring, Real.exp_add]
  dsimp [B]
  ring

/-- The discrepancy in G2T.59, as a real random variable on the common physical row. -/
def recordComparisonError (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  R.centeredRecord n ω t f - R.backwardNoise t f n ω

/-- Borel evaluation of the driving field with simultaneous variation of the test,
terminal time, and physical run. In particular it permits the diagonals of G2T.57. -/
theorem measurable_backwardNoise_param {A : Type*} [MeasurableSpace A]
    (n : ℕ) {ω : A → Noise M.toSamplerData n} (hω : Measurable ω)
    {t : A → ℝ} (ht : Measurable t) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => R.backwardNoise (t a) (f a) n (ω a)) := by
  have hU (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun p : A × Point d => refreshBackward M R.moves s (t p.1) (f p.1) p.2) :=
    measurable_refreshBackward_param M R.moves R.markov_moves
      measurable_const (ht.comp measurable_fst) (fun _ => hs) measurable_snd
      (f := fun p => f p.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  have hi (i : Label n) := (hU 0 le_rfl).comp (measurable_id.prodMk
    ((measurable_pi_apply i).comp hω.fst))
  have hprior := ((hU 0 le_rfl).stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  have hN : 0 < population n := by unfold population; positivity
  have hη (j : ℕ) := R.measurable_birthInnovation_param n hω
    (measurable_const (a := j)) (f := fun a => refreshBackward M R.moves (((j+1 : ℕ) : ℝ)/population n) (t a) (f a)) (hU (((j+1 : ℕ) : ℝ)/population n) (by positivity))
  have hk : Measurable fun a => completed n (t a) := (measurable_const.mul ht).nat_floor
  have hsum := (measurable_from_prod_countable_left
    (f := fun p : A × ℕ => ∑ j ∈ Finset.range p.2, R.birthInnovation n j
      (refreshBackward M R.moves (((j+1 : ℕ) : ℝ)/population n) (t p.1) (f p.1)) (ω p.1))
    (fun k => Finset.measurable_sum (Finset.range k) fun j _ => hη j)).comp (measurable_id.prodMk hk)
  exact ((((Finset.measurable_sum _ (fun i _ => hi i)).div_const _).sub hprior).const_mul _
    |>.add (hsum.div_const _))

/-- A fixed-row envelope on the full time interval; its growth in N is harmless
for parameter integration at fixed N. -/
theorem abs_backwardNoise_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |R.backwardNoise t f n ω| ≤ 2 * Real.sqrt (population n) * (1+H) * (C * Real.exp (2*H)) := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hU {s : ℝ} (hs : 0 ≤ s) (x) : |refreshBackward M R.moves s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (R.abs_backward_le_exp hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [refreshBackward_eq_of_le M R.moves h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let D := M.toSamplerData
  have hprior : |∫ x, refreshBackward M R.moves 0 t f x ∂M.prior| ≤ B :=
    (norm_integral_le_of_norm_le_const (μ := M.prior) (f := refreshBackward M R.moves 0 t f) (C := B)
      (ae_of_all _ (hU le_rfl))).trans_eq (by simp)
  have hlive : |NestedSampling.liveMean D n ω 0 (refreshBackward M R.moves 0 t f)| ≤ B := by
    change |(∑ i, refreshBackward M R.moves 0 t f (ω.1 i)) / N| ≤ B
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hU le_rfl (ω.1 i))).trans_eq
      (by simp [Label, N, population, nsmul_eq_mul, mul_comm]))
  have hk : (completed n t : ℝ) ≤ N * H :=
    (Nat.floor_le (mul_nonneg hN.le ht.1)).trans (mul_le_mul_of_nonneg_left ht.2 hN.le)
  let η (j : ℕ) := R.birthInnovation n j (refreshBackward M R.moves (((j+1 : ℕ) : ℝ) / N) t f) ω
  have hη (j : ℕ) : |η j| ≤ 2*B := R.abs_birthInnovation_le n j _
    (hU (s := ((j+1 : ℕ) : ℝ)/N) (by positivity)) ω
  have hsum : |∑ j ∈ Finset.range (completed n t), η j| ≤ N * H * (2*B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hη j)).trans
      (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*B)))
  unfold backwardNoise generalDrivingNoise
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hlive hprior)) hroot.le)
    (div_le_div_of_nonneg_right hsum hroot.le)).trans_eq
  change Real.sqrt N * (B+B) + N*H*(2*B)/Real.sqrt N = 2*Real.sqrt N*(1+H)*B
  field_simp
  nlinarith only [Real.sq_sqrt hN.le, show Real.sqrt N ^ 2 * (H*B) = N*(H*B)
    by rw [Real.sq_sqrt hN.le], show Real.sqrt N ^ 2 * B = N * B by rw [Real.sq_sqrt hN.le]]

end NestedSampling.RefreshSchedule
