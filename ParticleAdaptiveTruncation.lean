module

public import ParticleAdaptiveDomination
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Historical domination and survivor truncation for prior-integrable tests

For G2T.25 the unconditional record bound extends by positive truncation.
The same final record controls the tails discarded by the fit at every
event up to the horizon, including ties left after the current deletion. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- G2T.25 for a nonnegative Borel representative in L¹ of the prior.
This also proves integrability under the adaptive row law. -/
theorem integral_recordMean_le_integrable {H : ℝ} (E : S.Envelope H) (n k : ℕ) (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) (hi : Integrable f M.prior) :
    Integrable (fun ω => S.recordMean n ω k f) (runLaw M.toSamplerData n) ∧
    (∫ ω, S.recordMean n ω k f ∂runLaw M.toSamplerData n) ≤
      Real.exp (E.L * (2*H+1)) * ∫ x, f x ∂M.prior := by
  let μ := runLaw M.toSamplerData n
  let g (j : ℕ) (x : Point d) := min (f x) (j:ℝ)
  let G (j : ℕ) (ω : Noise M.toSamplerData n) := S.recordMean n ω k (g j)
  let F (ω : Noise M.toSamplerData n) := S.recordMean n ω k f
  let C := Real.exp (E.L * (2*H+1)) * ∫ x, f x ∂M.prior
  have hm j : Measurable (g j) := hf.min measurable_const
  have hn j : 0 ≤ g j := fun x => le_min (hp x) (Nat.cast_nonneg _)
  have hb j x : |g j x| ≤ j := (abs_of_nonneg (hn j x)).trans_le (min_le_right _ _)
  have hlim (x) : Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
      with i hi using (min_eq_left hi).symm
  have hG (ω) : Tendsto (fun j => G j ω) atTop (𝓝 (F ω)) :=
    ((tendsto_finsetSum Finset.univ fun i _ => hlim (ω.1 i)).div_const _).add
      ((tendsto_finsetSum (Finset.range k) fun i _ => hlim (S.birth n ω (i+1))).div_const _)
  have hbound (j) : (∫⁻ ω, ENNReal.ofReal (G j ω) ∂μ) ≤ ENNReal.ofReal C := by
    have hj : Integrable (g j) M.prior :=
      .of_bound (hm j).aestronglyMeasurable _ (ae_of_all _ (hb j))
    have hGj : Integrable (G j) μ := S.integrable_recordMean n k (hm j) (hb j)
    rw [← ofReal_integral_eq_lintegral_ofReal hGj
      (ae_of_all _ fun ω => S.recordMean_nonneg n ω k (hn j))]
    exact ENNReal.ofReal_le_ofReal ((S.integral_recordMean_le_horizon E n k hH hk
      (hm j) (hn j) (hb j)).trans (mul_le_mul_of_nonneg_left
        (integral_mono hj hi (fun _ => min_le_left _ _)) (Real.exp_pos _).le))
  have hF : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ ω, liminf (fun j => ENNReal.ofReal (G j ω)) atTop ∂μ :=
        lintegral_congr fun ω => ((ENNReal.continuous_ofReal.tendsto _).comp (hG ω)).liminf_eq.symm
      _ ≤ _ := (lintegral_liminf_le (f := fun j ω => ENNReal.ofReal (G j ω))
        (fun j => (S.measurable_recordMean n k (hm j)).ennreal_ofReal)).trans
          (liminf_le_of_frequently_le' (.of_forall hbound))
  have hnF : 0 ≤ᵐ[μ] F := ae_of_all _ fun ω => S.recordMean_nonneg n ω k hp
  have hiF : Integrable F μ :=
    ⟨(S.measurable_recordMean n k hf).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnF).mpr
      (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiF hnF] at hF
  exact ⟨hiF, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (integral_nonneg hp))).mp hF⟩

/-- The fit at birth k+1 uses exactly these n+1 labels. -/
def survivorMean (n k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) : ℝ :=
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  (∑ j : Fin (n+1), f (X (i.succAbove j))) / (n+1:ℝ)

theorem survivorMean_eq (n k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    S.survivorMean n k ω f =
      (population n * S.liveMean n ω k f - f (S.deleted n ω (k+1))) / (n+1:ℝ) := by
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  unfold liveMean population
  rw [mul_div_cancel₀ _ (by positivity), Fin.sum_univ_succAbove (fun j => f (X j)) i]
  change _ = (f (X i) + _ - f (X i)) / _
  rw [add_sub_cancel_left]
  rfl

theorem survivorMean_le_recordMean (n k J : ℕ) (ω : Noise M.toSamplerData n)
    (hk : k ≤ J) {f : Point d → ℝ} (hn : 0 ≤ f) :
    S.survivorMean n k ω f ≤ population n / (n+1:ℝ) * S.recordMean n ω J f := by
  have hN : 0 < population n := by unfold population; positivity
  have hl : S.liveMean n ω k f ≤ S.recordMean n ω J f := by
    apply le_trans _ (S.monotone_recordMean n ω hn hk)
    change _ ≤ S.recordMean n ω k f
    rw [S.recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hn _) hN.le)
  rw [survivorMean_eq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (hn _)).trans (mul_le_mul_of_nonneg_left hl hN.le)) (by positivity)

theorem measurable_survivorMean (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => S.survivorMean n k ω f) := by
  simp_rw [survivorMean_eq, liveMean]
  exact ((((Finset.measurable_fun_sum _ fun i _ => hf.comp
    ((measurable_pi_apply i).comp (S.measurable_live n k))).div_const _).const_mul
    _).sub (hf.comp (S.measurable_deleted n _))).div_const _

/-- At each birth, count every survivor but omit the actual victim. -/
def survivorMaximum (n : ℕ) (H : ℝ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ k : Fin (completed n H + 1), S.survivorMean n k ω f

theorem le_survivorMaximum (n k : ℕ) {H : ℝ} (hk : k ≤ completed n H)
    (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    S.survivorMean n k ω f ≤ S.survivorMaximum n H f ω :=
  le_ciSup (f := fun i : Fin (completed n H + 1) => S.survivorMean n i ω f)
    (finite_range _).bddAbove ⟨k, Nat.lt_succ_of_le hk⟩

theorem integral_survivorMaximum_le {H : ℝ} (E : S.Envelope H) (n : ℕ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) (hi : Integrable f M.prior) :
    Integrable (S.survivorMaximum n H f) (runLaw M.toSamplerData n) ∧
    (∫ ω, S.survivorMaximum n H f ω ∂runLaw M.toSamplerData n) ≤
      2 * Real.exp (E.L * (2*H+1)) * ∫ x, f x ∂M.prior := by
  let J := completed n H
  let X (ω : Noise M.toSamplerData n) := S.recordMean n ω J f
  have hm : Measurable (S.survivorMaximum n H f) :=
    Measurable.iSup fun k : Fin (J+1) => S.measurable_survivorMean n k hf
  have hn (ω) : 0 ≤ S.survivorMaximum n H f ω :=
    (show 0 ≤ S.survivorMean n 0 ω f from
      div_nonneg (Finset.sum_nonneg fun _ _ => hp _) (by positivity)).trans
      (S.le_survivorMaximum n 0 (Nat.zero_le _) ω f)
  have hb (ω) : S.survivorMaximum n H f ω ≤ 2 * X ω := by
    apply ciSup_le
    intro k
    have hN : population n / (n+1:ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < (n+1:ℝ))]
      unfold population
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (S.survivorMean_le_recordMean n k J ω (Nat.le_of_lt_succ k.2) hp).trans
      (mul_le_mul_of_nonneg_right hN (S.recordMean_nonneg n ω J hp))
  obtain ⟨hX,hXb⟩ := S.integral_recordMean_le_integrable E n J hH (Nat.floor_le_ceil _) hf hp hi
  have hY : Integrable (S.survivorMaximum n H f) (runLaw M.toSamplerData n) :=
    (hX.const_mul 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω =>
      (Real.norm_of_nonneg (hn ω)).trans_le (hb ω))
  refine ⟨hY, (integral_mono hY (hX.const_mul 2) hb).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hXb zero_le_two

def truncationTail (f : Point d → ℝ) (R : ℝ) (x : Point d) : ℝ :=
  if R < |f x| then |f x| else 0

theorem truncationTail_properties {f : Point d → ℝ} (hf : Measurable f)
    (hi : Integrable f M.prior) (R : ℝ) :
    Measurable (truncationTail f R) ∧ 0 ≤ truncationTail f R ∧
      Integrable (truncationTail f R) M.prior := by
  have hm : Measurable (truncationTail f R) :=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf))
      (continuous_abs.measurable.comp hf) measurable_const
  refine ⟨hm, fun x => ?_, hi.abs.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
  · simp only [truncationTail, Pi.zero_apply]
    split <;> positivity
  · simp only [Real.norm_eq_abs,truncationTail]
    split <;> simp [abs_nonneg]

theorem integral_truncationTail_tendsto {f : Point d → ℝ} (hf : Measurable f)
    (hi : Integrable f M.prior) :
    Tendsto (fun R => ∫ x, truncationTail f R x ∂M.prior) atTop (𝓝 0) := by
  have hlim (x) : Tendsto (fun R => truncationTail f R x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |f x|] with R hR
    simp [truncationTail, hR.not_gt]
  have hb (R x) : ‖truncationTail f R x‖ ≤ |f x| := by
    simp only [Real.norm_eq_abs,truncationTail]
    split <;> simp [abs_nonneg]
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := M.prior)
    (l := atTop) (F := fun R => truncationTail f R) (f := fun _ => 0)
    (fun x => |f x|) (.of_forall fun R => (truncationTail_properties hf hi R).1.aestronglyMeasurable)
    (.of_forall fun R => ae_of_all _ (hb R)) hi.abs (ae_of_all _ hlim)

/-- Step 3, unbounded part. The truncation can be chosen once for all rows
and event indices up to and including the last pre-birth cloud at H. -/
theorem survivorMaximum_tail_uniform {H : ℝ} (E : S.Envelope H) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hi : Integrable f M.prior)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ n,
      Integrable (S.survivorMaximum n H (truncationTail f R)) (runLaw M.toSamplerData n) ∧
      (∫ ω, S.survivorMaximum n H (truncationTail f R) ω ∂runLaw M.toSamplerData n) < ε := by
  have h := (integral_truncationTail_tendsto hf hi).const_mul (2 * Real.exp (E.L * (2*H+1)))
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with R hR
  intro n
  obtain ⟨hm,hp,hint⟩ := truncationTail_properties hf hi R
  obtain ⟨hu,hb⟩ := S.integral_survivorMaximum_le E n hH hm hp hint
  exact ⟨hu, hb.trans_lt hR⟩

/-- The fluid contribution discarded by the same truncation is controlled at every
event time by a single deterministic prior tail. -/
theorem fluidLiveMean_truncationTail_uniform {H : ℝ} {f : Point d → ℝ}
    (hf : Measurable f) (hi : Integrable f M.prior) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s ≤ H, fluidLiveMean M s (truncationTail f R) < ε := by
  have h := (integral_truncationTail_tendsto hf hi).const_mul (Real.exp H)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with R hR
  intro s hs
  obtain ⟨_,hp,hint⟩ := truncationTail_properties hf hi R
  refine lt_of_le_of_lt ?_ hR
  unfold fluidLiveMean r
  rw [Real.exp_neg,div_inv_eq_mul,mul_comm]
  have hau : Integrable (cutTest M (Real.exp s)⁻¹ (truncationTail f R)) M.prior :=
    hint.indicator (measurableSet_lt M.measurable_mass measurable_const)
  refine mul_le_mul_of_nonneg_left (integral_mono hau hint ?_) (Real.exp_pos _).le |>.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (integral_nonneg hp))
  intro x
  unfold cutTest
  split
  · exact le_rfl
  · exact hp x

end ParticleReview.AdaptiveRule
