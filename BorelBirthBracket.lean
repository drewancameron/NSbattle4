module

public import TimeBirthBracket
public import BorelPrediction

/-! # Predictable birth brackets for bounded Borel tests -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- Diffuseness of mass levels gives a continuous fluid mean even when the
spatial test has no continuity. -/
theorem continuous_fluidLiveMean_borel (M : Model d) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Continuous (fun s => fluidLiveMean M s f) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hr : Continuous r := Real.continuous_exp.comp continuous_id.neg
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.div _ hr.continuousAt (Real.exp_pos _).ne'
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Eventually.of_forall fun s => (Measurable.ite
      (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    exact ae_of_all _ fun x => by
      change |if M.mass x < r s then f x else 0| ≤ B
      split_ifs <;> simp_all
  · exact integrable_const _
  · have hnull : ∀ᵐ x ∂M.prior, M.mass x ≠ r t := by
      rw [ae_iff]
      simp only [not_not]
      change M.prior (M.mass ⁻¹' {r t}) = 0
      rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton _), M.map_mass]
      exact measure_singleton _
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · apply (continuousAt_const (y := f x)).congr_of_eventuallyEq
      filter_upwards [hr.continuousAt.eventually_const_lt h] with s hs
      simp [cutTest, hs]
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hr.continuousAt.eventually_lt_const h] with s hs
      simp [cutTest, hs.not_gt]

theorem abs_fluidMean_borel_le (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |fluidLiveMean M t f| ≤ B := by
  let s : ClockInterval t := ⟨t, ht, le_rfl⟩
  let μ := strictTrimProbability M (fluidRecordPath M ht s) (fluidCutoffPath t s)
    (fluidRecordPath_cut_mass M ht s)
  rw [← fluidRecordPath_integral_cut M ht s]
  have h : |∫ x, f x ∂(μ : Measure _)| ≤ B := by
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := (μ : Measure _)) (f := f) (ae_of_all _ fun x => hb x))
  simpa only [μ, strictTrimProbability, ProbabilityMeasure.coe_mk] using h

private theorem abs_integral_sub_completed_sum_le {H : ℝ} (n : ℕ) (p : ℕ → ℝ)
    {C η : ℝ} (hb : ∀ k, |p k| ≤ C) (hη : 0 ≤ η)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 H))
    (he : ∀ t : ClockInterval H, |v t - p (completed n t)| ≤ η)
    (t : ClockInterval H) :
    |(∫ s in 0..(t:ℝ), v s) - (∑ k ∈ Finset.range (completed n t), p k) / population n|
      ≤ η * H + C / population n := by
  let N := population n
  let k := completed n t
  let F (s : ℝ) := p (completed n s)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hF : IntervalIntegrable F volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr
    have hm : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
    exact IntegrableOn.of_bound measure_Ioc_lt_top (Measurable.of_discrete.comp hm).aestronglyMeasurable
      C (ae_of_all _ fun s => hb (completed n s))
  have hV := (hv.mono (show uIcc 0 (t:ℝ) ⊆ Icc 0 H by
    rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable (μ := volume)
  have h₁ : |(∫ s in 0..(t:ℝ), v s) - ∫ s in 0..(t:ℝ), F s| ≤ η*H := by
    rw [← intervalIntegral.integral_sub hV hF, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
      (f := fun s => v s - F s) (C := η) ?_).trans
    · rw [sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_mul_of_nonneg_left t.2.2 hη
    · intro s hs
      rw [uIoc_of_le t.2.1] at hs
      exact he ⟨s, hs.1.le, hs.2.trans t.2.2⟩
  have h₂ : |(∫ s in 0..(t:ℝ), F s) - (∑ j ∈ Finset.range k, p j)/N| ≤ C/N := by
    rw [show (∫ s in 0..(t:ℝ), F s) = _ from integral_completed_step n p t.2.1]
    change |(_ + (N*(t:ℝ)-k)*p k)/N - _/N| ≤ _
    rw [add_div, add_sub_cancel_left, abs_div, abs_of_pos hN, abs_mul,
      abs_of_nonneg (show 0 ≤ N*(t:ℝ) - k from sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1)))]
    apply div_le_div_of_nonneg_right _ hN.le
    have hk : N*(t:ℝ) - k ≤ 1 := by
      change N*(t:ℝ) - ⌊N*(t:ℝ)⌋₊ ≤ 1
      linarith [Nat.lt_floor_add_one (N*(t:ℝ))]
    exact (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans (by simpa using hb k)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

private theorem completedBracketLLN_of_cellLLN (D : SamplerData d) {H : ℝ} (hH : 0 ≤ H)
    (p : ∀ n, Noise D n → ℕ → ℝ) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 H))
    {C : ℝ} (hC : ∀ n ω k, |p n ω k| ≤ C)
    (hcell : ∀ η > 0, Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H,
      η ≤ |v t - p n ω (completed n t)|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H,
      ε ≤ |(∫ s in 0..(t:ℝ), v s) - (∑ k ∈ Finset.range (completed n t), p n ω k) / population n|})
      atTop (𝓝 0) := by
  let η := (ε/2)/(H+1)
  have hη : 0 < η := div_pos (half_pos hε) (by linarith)
  have hrem : Tendsto (fun n => C/population n) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcell η hη)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hrem.eventually_lt_const (half_pos hε)] with n hn
  apply measure_mono
  rintro ω ⟨t, ht⟩
  by_contra hall
  have h := abs_integral_sub_completed_sum_le n (p n ω) (hC n ω) hη.le hv (fun s => (lt_of_not_ge (fun h => hall ⟨s, h⟩)).le) t
  have hh : η*H ≤ ε/2 := (mul_le_mul_of_nonneg_left (by linarith : H ≤ H+1) hη.le).trans_eq
    (div_mul_cancel₀ _ (by linarith))
  linarith

/-- Uniform in row probability, the next birth's conditional covariance tends
to the live-law covariance for each fixed bounded Borel pair. -/
theorem borelPredictableCovLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H, δ ≤
      |testCov (fluidLiveMean M t) f g - birthPredictableCov M.toSamplerData n (completed n t) f g ω|})
      atTop (𝓝 0) := by
  let D := M.toSamplerData
  let μ := runLaw D
  let P (n : ℕ) (ω : Noise D n) (k : ℕ) := survivorBirthMean D (live D n ω k) (ω.2 k).1
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0)
  have hC : 0 ≤ C := (abs_nonneg _).trans (bg 0)
  have bfg (x : Point d) : |(f*g) x| ≤ B*C :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  let η := δ/(2+B+C)
  have hη : 0 < η := div_pos hδ (by linarith)
  let bad (u : Point d → ℝ) (n : ℕ) := {ω : Noise D n | ∃ t : ClockInterval H,
    η ≤ |fluidLiveMean M t u - P n ω (completed n t) u|}
  have hbad (u : Point d → ℝ) (hu : Measurable u) (bu : ∃ A : ℝ, ∀ x, |u x| ≤ A) :
      Tendsto (fun n => μ n (bad u n)) atTop (𝓝 0) := borelSurvivorPredictionLLN M hH u hu bu hη
  have hlim := ((hbad (f*g) (hf.mul hg) ⟨_, bfg⟩).add (hbad f hf ⟨_, bf⟩)).add (hbad g hg ⟨_, bg⟩)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hlim)
    (fun _ => bot_le)
  intro n
  apply le_trans _ (add_le_add (measure_union_le (μ := μ n) (bad (f*g) n) (bad f n)) (le_refl ((μ n) (bad g n))))
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  rintro ω ⟨t, ht⟩
  by_contra hnot
  have h₀ : |fluidLiveMean M t (f*g) - P n ω (completed n t) (f*g)| < η :=
    lt_of_not_ge fun h => hnot (Or.inl (Or.inl ⟨t,h⟩))
  have h₁ : |fluidLiveMean M t f - P n ω (completed n t) f| < η :=
    lt_of_not_ge fun h => hnot (Or.inl (Or.inr ⟨t,h⟩))
  have h₂ : |fluidLiveMean M t g - P n ω (completed n t) g| < η :=
    lt_of_not_ge fun h => hnot (Or.inr ⟨t,h⟩)
  let A := fluidLiveMean M t
  let Q := P n ω (completed n t)
  have hprod : |A f*A g-Q f*Q g| ≤ B*η+η*C := by
    rw [show A f*A g-Q f*Q g = A f*(A g-Q g)+(A f-Q f)*Q g by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (abs_fluidMean_borel_le M t.2.1 bf) h₂.le (abs_nonneg _) hB)
      (mul_le_mul h₁.le (abs_survivorBirthMean_le D _ _ _ bg) (abs_nonneg _) hη.le)
  change δ ≤ |(A (f*g)-A f*A g)-(Q (f*g)-Q f*Q g)| at ht
  rw [show (A (f*g)-A f*A g)-(Q (f*g)-Q f*Q g) =
    (A (f*g)-Q (f*g))-(A f*A g-Q f*Q g) by ring] at ht
  have bound := ht.trans ((abs_sub _ _).trans (add_le_add h₀.le hprod))
  have hδeq : η*(2+B+C) = δ := div_mul_cancel₀ _ (by linarith)
  linarith

theorem abs_cov_borel_le (D : SamplerData d) (n k : ℕ) (ω : Noise D n)
    (f g : Point d → ℝ) {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    |birthPredictableCov D n k f g ω| ≤ B*C+B*C := by
  let P := survivorBirthMean D (live D n ω k) (ω.2 k).1
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0)
  have bfg (x : Point d) : |(f*g) x| ≤ B*C :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  change |P (f*g)-P f*P g| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (abs_survivorBirthMean_le D _ _ _ bfg) (mul_le_mul
    (abs_survivorBirthMean_le D _ _ _ bf) (abs_survivorBirthMean_le D _ _ _ bg) (abs_nonneg _) hB)

/-- Every fixed bounded Borel pair has a uniform scaled bracket law. -/
theorem borelBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
      (∑ k ∈ Finset.range (completed n t), birthPredictableCov M.toSamplerData n k f g ω) /
        population n|}) atTop (𝓝 0) := by
  have bfg (x : Point d) : |(f*g) x| ≤ B*C :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) ((abs_nonneg _).trans (bf 0)))
  have hcov : Continuous (fun s => testCov (fluidLiveMean M s) f g) :=
    (continuous_fluidLiveMean_borel M (hf.mul hg) bfg).sub
      ((continuous_fluidLiveMean_borel M hf bf).mul (continuous_fluidLiveMean_borel M hg bg))
  exact completedBracketLLN_of_cellLLN _ hH _ hcov.continuousOn
    (fun n ω k => abs_cov_borel_le _ n k ω f g bf bg)
    (fun _ h => borelPredictableCovLLN M hH f g hf hg bf bg h) hε

/-- Uniform continuity in the starting time, uniformly over positions, on the
given horizon. No topology on the spatial tests is required. -/
def UniformTimeTest {d : ℕ} (H : ℝ) (f : ℝ → Point d → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, dist s t < δ →
    ∀ x, |f s x - f t x| ≤ ε

/-- A spatially uniform Lipschitz estimate on the horizon gives the time modulus. -/
theorem uniformTimeTest_of_lipschitz {H K : ℝ} {f : ℝ → Point d → ℝ} (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, ∀ x, |f s x - f t x| ≤ K * |s-t|) :
    UniformTimeTest H f := by
  intro ε hε
  refine ⟨ε/(K+1), div_pos hε (by linarith), fun s hs t ht hd x => (h s hs t ht x).trans ?_⟩
  have hm := (lt_div_iff₀ (by linarith : 0 < K+1)).mp hd
  rw [Real.dist_eq] at hm
  linarith [abs_nonneg (s-t)]

private theorem abs_fluidMean_diff_borel_le (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f g : Point d → ℝ} {B C η : ℝ}
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C)
    (he : ∀ x, |f x-g x| ≤ η) : |fluidLiveMean M t f - fluidLiveMean M t g| ≤ η := by
  have hi (u : Point d → ℝ) (hu : Measurable u) {A : ℝ} (bu : ∀ x, |u x| ≤ A) :
      Integrable u M.prior := .of_bound hu.aestronglyMeasurable A (ae_of_all _ bu)
  have h := abs_fluidMean_borel_le M ht (f := f-g) he
  rw [fluidLiveMean_eq_setIntegral] at h
  rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral, ← sub_div,
    ← integral_sub (hi _ hf bf).integrableOn (hi _ hg bg).integrableOn]
  exact h

private theorem abs_fluidCov_sub_le (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    {f g u v : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) (bu : ∀ x, |u x| ≤ B)
    (bv : ∀ x, |v x| ≤ B) (ef : ∀ x, |f x-u x| ≤ η) (eg : ∀ x, |g x-v x| ≤ η) :
    |testCov (fluidLiveMean M t) f g - testCov (fluidLiveMean M t) u v| ≤ 4*B*η := by
  let P := fluidLiveMean M t
  have prodErr {a b c e : ℝ} (ha : |a| ≤ B) (he : |e| ≤ B)
      (hac : |a-c| ≤ η) (hbe : |b-e| ≤ η) : |a*b-c*e| ≤ 2*B*η := by
    rw [show a*b-c*e = a*(b-e)+(a-c)*e by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul ha hbe (abs_nonneg _) hB, mul_le_mul hac he (abs_nonneg _) hη]
  have bp {w z : Point d → ℝ} (bw : ∀ x, |w x| ≤ B) (bz : ∀ x, |z x| ≤ B) :
      ∀ x, |(w*z) x| ≤ B*B := fun x => (abs_mul _ _).trans_le
        (mul_le_mul (bw x) (bz x) (abs_nonneg _) hB)
  have h₁ : |P (f*g)-P (u*v)| ≤ 2*B*η := abs_fluidMean_diff_borel_le M ht
    (hf.mul hg) (hu.mul hv) (bp bf bg) (bp bu bv) (fun x => prodErr (bf x) (bv x) (ef x) (eg x))
  have h₂ : |P f * P g - P u * P v| ≤ 2*B*η :=
    prodErr (abs_fluidMean_borel_le M ht bf) (abs_fluidMean_borel_le M ht bv)
      (abs_fluidMean_diff_borel_le M ht hf hu bf bu ef) (abs_fluidMean_diff_borel_le M ht hg hv bg bv eg)
  change |(P (f*g)-P f*P g)-(P (u*v)-P u*P v)| ≤ _
  rw [show (P (f*g)-P f*P g)-(P (u*v)-P u*P v) = (P (f*g)-P (u*v))-(P f*P g-P u*P v) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem clock_floor_bounds {H : ℝ} (n : ℕ) (t : ClockInterval H) :
    (completed n t : ℝ)/population n ∈ Icc 0 H ∧
    dist ((completed n t : ℝ)/population n) (t:ℝ) ≤ 1/population n := by
  let N := population n
  let k := completed n t
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hg : (k : ℝ)/N ≤ t := (div_le_iff₀ hN).mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN.le t.2.1))
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hN.le, hg.trans t.2.2⟩, ?_⟩
  rw [dist_comm]
  change |(t:ℝ) - (k:ℝ)/N| ≤ 1/N
  rw [abs_of_nonneg (sub_nonneg.mpr hg), le_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne', mul_comm]
  exact (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one (N*(t:ℝ))).le

/-- The live cross covariance of two bounded Borel test curves is continuous.
At time t, the deletion-history covariance for the next birth tested at the
left endpoint of its cell approximates that live covariance uniformly. -/
theorem borelTimeCovariance_cellLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) :
    ContinuousOn (fun s => testCov (fluidLiveMean M s) (f s) (g s)) (Icc 0 H) ∧
    ∀ ε > 0, Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ |testCov (fluidLiveMean M t) (f t) (g t) -
        birthPredictableCov M.toSamplerData n (completed n t)
          (f ((completed n t : ℝ)/population n)) (g ((completed n t : ℝ)/population n)) ω|})
      atTop (𝓝 0) := by
  let D := M.toSamplerData
  let V (s u : ℝ) := testCov (fluidLiveMean M s) (f u) (g u)
  let P (n : ℕ) (ω : Noise D n) (k : ℕ) (u : ℝ) := birthPredictableCov D n k (f u) (g u) ω
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  have moduli (η : ℝ) (hη : 0 < η) : ∃ ρ > 0, ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H,
      dist s t < ρ → (∀ x, |f s x-f t x| ≤ η) ∧ (∀ x, |g s x-g t x| ≤ η) := by
    obtain ⟨a, ha, fa⟩ := uf η hη
    obtain ⟨b, hb, gb⟩ := ug η hη
    exact ⟨min a b, lt_min ha hb, fun s hs t ht h =>
      ⟨fa s hs t ht (lt_min_iff.mp h).1, gb s hs t ht (lt_min_iff.mp h).2⟩⟩
  have hV (c : ℝ) (hc : c ∈ Icc 0 H) : Continuous (fun s => V s c) := by
    have bfg (x : Point d) : |(f c*g c) x| ≤ B*B :=
      (abs_mul _ _).trans_le (mul_le_mul (bf c hc x) (bg c hc x) (abs_nonneg _) hB)
    exact (continuous_fluidLiveMean_borel M ((hf c hc).mul (hg c hc)) bfg).sub
      ((continuous_fluidLiveMean_borel M (hf c hc) (bf c hc)).mul
       (continuous_fluidLiveMean_borel M (hg c hc) (bg c hc)))
  have hmodV {s t : ℝ} (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) {η : ℝ} (hη : 0 ≤ η)
      (e : (∀ x, |f s x-f t x| ≤ η) ∧ (∀ x, |g s x-g t x| ≤ η)) :
      |V s s - V s t| ≤ 4*B*η :=
    abs_fluidCov_sub_le M hs.1 (hf s hs) (hg s hs) (hf t ht) (hg t ht) hB hη
      (bf s hs) (bg s hs) (bf t ht) (bg t ht) e.1 e.2
  have hv : ContinuousOn (fun s => V s s) (Icc 0 H) := by
    rw [Metric.continuousOn_iff]
    intro t ht a ha
    let η := a/(16*B+4)
    have hη : 0 < η := div_pos ha (by linarith)
    obtain ⟨ρ, hρ, hφ⟩ := moduli η hη
    obtain ⟨r', hr', h'⟩ := Metric.continuousAt_iff.mp (hV t ht).continuousAt (a/2) (half_pos ha)
    refine ⟨min ρ r', lt_min hρ hr', fun s hs hst => ?_⟩
    have hm := hmodV hs ht hη.le (hφ s hs t ht (lt_min_iff.mp hst).1)
    have hz := h' (lt_min_iff.mp hst).2
    have heq : η*(16*B+4) = a := div_mul_cancel₀ _ (by linarith)
    rw [Real.dist_eq] at hz ⊢
    exact (abs_sub_le _ (V s t) _).trans_lt (by nlinarith [mul_nonneg hB hη.le])
  have hcell (a : ℝ) (ha : 0 < a) : Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H,
      a ≤ |V t t-P n ω (completed n t) ((completed n t : ℝ)/population n)|}) atTop (𝓝 0) := by
    classical
    let η := a/(16*B+4)
    have hη : 0 < η := div_pos ha (by linarith)
    obtain ⟨ρ, hρ, hφ⟩ := moduli η hη
    obtain ⟨S, hS, hfin, hcover⟩ := finite_cover_balls_of_compact (isCompact_Icc (α := ℝ) (a := 0) (b := H)) (half_pos hρ)
    let bad (n : ℕ) (c : ℝ) := {ω : Noise D n | ∃ t : ClockInterval H,
      a/2 ≤ |V t c - P n ω (completed n t) c|}
    have hbad (c) (hc : c ∈ hfin.toFinset) : Tendsto (fun n => runLaw D n (bad n c)) atTop (𝓝 0) := by
      have hm := hS (hfin.mem_toFinset.mp hc)
      exact borelPredictableCovLLN M hH (f c) (g c) (hf c hm) (hg c hm) (bf c hm) (bg c hm) (half_pos ha)
    have hlim := tendsto_finsetSum hfin.toFinset hbad
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hlim)
      (Eventually.of_forall fun _ => bot_le)
    have hsml : Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop) _
    filter_upwards [hsml.eventually_lt_const (half_pos hρ)] with n hn
    apply le_trans _ (measure_biUnion_finset_le (μ := runLaw D n) hfin.toFinset (bad n))
    apply measure_mono
    rintro ω ⟨t, ht⟩
    obtain ⟨c, hcS, htc⟩ := Set.mem_iUnion₂.mp (hcover t.2)
    have hc := hS hcS
    have hd : dist (t:ℝ) c < ρ/2 := htc
    apply Set.mem_iUnion₂.mpr
    refine ⟨c, hfin.mem_toFinset.mpr hcS, t, ?_⟩
    by_contra! hnot
    let k := completed n t
    let u := (k:ℝ)/population n
    have hu : u ∈ Icc 0 H := (clock_floor_bounds n t).1
    have hdist : dist u c < ρ := (dist_triangle _ (t:ℝ) _).trans_lt
      ((add_lt_add ((clock_floor_bounds n t).2.trans_lt hn) hd).trans_eq (add_halves ρ))
    have ee := hφ u hu c hc hdist
    have hrow : |P n ω k u - P n ω k c| ≤ 4*B*η :=
      abs_birthPredictableCov_sub_le D n k ω (hf u hu) (hg u hu) (hf c hc) (hg c hc) hB hη.le
        (bf u hu) (bg u hu) (bf c hc) (bg c hc) ee.1 ee.2
    have hflu := hmodV t.2 hc hη.le (hφ t t.2 c hc (hd.trans (half_lt_self hρ)))
    have hηeq : η*(16*B+4) = a := div_mul_cancel₀ _ (by linarith)
    change a ≤ |V t t - P n ω k u| at ht
    rw [abs_sub_comm] at hrow
    have htri := abs_sub_le (V t t) (V t c) (P n ω k u)
    have htri' := abs_sub_le (V t c) (P n ω k c) (P n ω k u)
    change |V t c-P n ω k c| < a/2 at hnot
    linarith
  exact ⟨hv, hcell⟩

/-- For two bounded Borel spatial tests varying continuously in time in the
uniform norm, the actual birth bracket converges uniformly on the horizon.
The birth following deletion k+1 uses the tests at k/N. -/
theorem borelTimeBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
      (∑ k ∈ Finset.range (completed n t), birthPredictableCov D n k
        (f (k / population n)) (g (k / population n)) ω) / population n|}) atTop (𝓝 0) := by
  let D := M.toSamplerData
  let T (n k : ℕ) : ℝ := projIcc 0 H hH (k/population n)
  let P (n : ℕ) (ω : Noise D n) (k : ℕ) (u : ℝ) := birthPredictableCov D n k (f u) (g u) ω
  obtain ⟨hv, hleft⟩ := borelTimeCovariance_cellLLN M hH f g hf hg bf bg uf ug
  have hcell (a : ℝ) (ha : 0 < a) : Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H,
      a ≤ |testCov (fluidLiveMean M t) (f t) (g t) - P n ω (completed n t) (T n (completed n t))|})
      atTop (𝓝 0) := by
    have heq (n) (t : ClockInterval H) : T n (completed n t) = (completed n t : ℝ)/population n :=
      congrArg Subtype.val (projIcc_of_mem hH (clock_floor_bounds n t).1)
    simpa only [heq] using hleft a ha
  have hb (n) (ω : Noise D n) (k) : |P n ω k (T n k)| ≤ B*B+B*B :=
    abs_cov_borel_le D n k ω _ _ (bf _ (projIcc 0 H hH _).2) (bg _ (projIcc 0 H hH _).2)
  have h := completedBracketLLN_of_cellLLN D hH (fun n ω k => P n ω k (T n k)) hv hb hcell hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have heq (k) (hk : k ∈ Finset.range (completed n t)) : T n k = k/population n := by
    have hN : 0 < population n := by unfold population; positivity
    have hmem : (k:ℝ)/population n ∈ Icc 0 H :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hN.le).trans (clock_floor_bounds n t).1.2⟩
    simp [T, projIcc_of_mem _ hmem]
  simpa only [Finset.sum_congr rfl (fun k hk => congrArg (P n ω k) (heq k hk))] using ht

/-- The same time-dependent Borel bracket limit for the predictable cross
moments conditional on the previous completed event. -/
theorem completedBorelTimeBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[birthInnovation D n k
          (f (k / population n)) * birthInnovation D n k (g (k / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  let D := M.toSamplerData
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (borelTimeBirthBracketLLN M hH f g hf hg bf bg uf ug hε) (fun _ => bot_le)
  intro n
  let F (k : ℕ) := f (k/population n)
  let G (k : ℕ) := g (k/population n)
  let Q (k : ℕ) := (runLaw D n)[birthInnovation D n k (F k) * birthInnovation D n k (G k)
    | completedFiltration D n k]
  have hrow (k : ℕ) : ∀ᵐ ω ∂runLaw D n, (k:ℝ)/population n ∈ Icc 0 H →
      Q k ω = birthPredictableCov D n k (F k) (G k) ω := by
    by_cases h : (k:ℝ)/population n ∈ Icc 0 H
    · filter_upwards [condExp_birthInnovation_mul_completed_of_model M n k (F k) (G k)
        (hf _ h) (hg _ h) ⟨_, bf _ h⟩ ⟨_, bg _ h⟩] with ω heq
      exact fun _ => heq
    · exact ae_of_all _ fun _ hk => (h hk).elim
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr hrow] with ω heq
  rintro ⟨t, ht⟩
  have hs : (∑ k ∈ Finset.range (completed n t), Q k ω) =
      ∑ k ∈ Finset.range (completed n t), birthPredictableCov D n k (F k) (G k) ω := by
    apply Finset.sum_congr rfl
    intro k hk
    have hN : 0 ≤ population n := by unfold population; positivity
    exact heq k ⟨div_nonneg (Nat.cast_nonneg _) hN, (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hN).trans (clock_floor_bounds n t).1.2⟩
  exact ⟨t, hs ▸ ht⟩

/-- With birth j evaluated at its completed event time j/N, the scaled
completed-filtration cross bracket has the same integrated covariance limit. -/
theorem completedBorelTimeBirthBracketLLN_right (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[birthInnovation D n k
          (f ((k+1 : ℕ) / population n)) * birthInnovation D n k (g ((k+1 : ℕ) / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  let D := M.toSamplerData
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  let η := (ε/2)/(1+4*B*H)
  have hden : 0 < 1+4*B*H := by positivity
  have hη : 0 < η := div_pos (half_pos hε) hden
  obtain ⟨a, ha, fa⟩ := uf η hη
  obtain ⟨b, hb, gb⟩ := ug η hη
  have hsmall : Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (borelTimeBirthBracketLLN M hH f g hf hg bf bg uf ug (half_pos hε))
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hsmall.eventually_lt_const (lt_min ha hb)] with n hn
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let S (k : ℕ) := (k:ℝ)/N
  let Q (k : ℕ) := (runLaw D n)[birthInnovation D n k (f (S (k+1))) *
    birthInnovation D n k (g (S (k+1))) | completedFiltration D n k]
  let P (k : ℕ) (s : ℝ) := birthPredictableCov D n k (f s) (g s)
  have hrow (k : ℕ) : ∀ᵐ ω ∂runLaw D n, S (k+1) ∈ Icc 0 H → Q k ω = P k (S (k+1)) ω := by
    by_cases h : S (k+1) ∈ Icc 0 H
    · filter_upwards [condExp_birthInnovation_mul_completed_of_model M n k _ _
        (hf _ h) (hg _ h) ⟨_, bf _ h⟩ ⟨_, bg _ h⟩] with ω heq
      exact fun _ => heq
    · exact ae_of_all _ fun _ hk => (h hk).elim
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr hrow] with ω hω
  rintro ⟨t, ht⟩
  refine ⟨t, ?_⟩
  let K := completed n t
  have hK : (K:ℝ) ≤ N*H := (Nat.floor_le (mul_nonneg hN.le t.2.1)).trans
    (mul_le_mul_of_nonneg_left t.2.2 hN.le)
  have hmem {j : ℕ} (hj : j ≤ K) : S j ∈ Icc 0 H :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).mpr (by
      rw [mul_comm]; exact (Nat.cast_le.mpr hj).trans hK)⟩
  have hdiff (k : ℕ) (hk : k ∈ Finset.range K) :
      |P k (S k) ω - Q k ω| ≤ 4*B*η := by
    have h₁ := hmem (Finset.mem_range.mp hk).le
    have h₂ := hmem (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have hstep : dist (S k) (S (k+1)) = 1/N := by
      rw [dist_comm, Real.dist_eq]
      simp only [S, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
        abs_of_nonneg (div_nonneg zero_le_one hN.le)]
    rw [hω k h₂]
    apply abs_birthPredictableCov_sub_le D n k ω (hf _ h₁) (hg _ h₁) (hf _ h₂) (hg _ h₂)
      hB hη.le (bf _ h₁) (bg _ h₁) (bf _ h₂) (bg _ h₂)
      (fa _ h₁ _ h₂ (hstep.trans_lt (lt_min_iff.mp hn).1))
      (gb _ h₁ _ h₂ (hstep.trans_lt (lt_min_iff.mp hn).2))
  let L := (∑ k ∈ Finset.range K, P k (S k) ω)/N
  let R := (∑ k ∈ Finset.range K, Q k ω)/N
  have hsum : |L-R| ≤ ε/2 := by
    dsimp only [L,R]
    rw [← sub_div, abs_div, abs_of_pos hN, ← Finset.sum_sub_distrib, div_le_iff₀ hN]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum hdiff).trans
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hηeq : η*(1+4*B*H) = ε/2 := div_mul_cancel₀ _ hden.ne'
    have hbd : H*(4*B*η) ≤ ε/2 := by linarith
    calc
      _ ≤ (N*H)*(4*B*η) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (H*(4*B*η))*N := by ring
      _ ≤ (ε/2)*N := mul_le_mul_of_nonneg_right hbd hN.le
  let V := ∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)
  change ε ≤ |V-R| at ht
  change ε/2 ≤ |V-L|
  linarith [abs_sub_le V L R]

end NestedSampling
