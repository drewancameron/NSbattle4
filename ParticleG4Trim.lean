module

public import ParticleG4Weighted
public import ParticleG4Incidence
public import ParticleG4Cross

/-! # G4. From the physical seed average to the strict grid cut

The proposal cut remains the physical mass throughout this comparison. The
strict grid cut tests positions from reset onward, including deleted occurrences.
The victim and the change from N−1 to N each cost one occurrence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def resetTrimError (n u k : ℕ) (ω : Noise M.toSamplerData n) (W : Label n → ℝ)
    (f : Point d → ℝ) :=
  resetCrossMean S n u k ω W f - (∑ a, W a * resetRecord S n u k a ω
    (cutTest M (r (k / population n)) (refreshProduct M S.moves (S.currentMass n ω k) f))) /
      population n

theorem measurable_resetTrimError (n u k : ℕ) {W : Label n → Noise M.toSamplerData n → ℝ}
    {f : Point d → ℝ} (hW : ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W a))
    (hf : Measurable f) :
    Measurable (fun ω => resetTrimError S n u k ω (fun a => W a ω) f) := by
  have hle := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  let G ω := cutTest M (r (k / population n)) (refreshProduct M S.moves (S.currentMass n ω k) f)
  have hG {x : Noise M.toSamplerData n → Point d} (hx : Measurable x) :
      Measurable (fun ω => G ω (x ω)) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp hx) measurable_const)
      (measurable_refreshProduct_eval M S.moves S.markov_moves (S.measurable_currentMass n k)
        hx (f := fun _ => f) (hf.comp measurable_snd)) measurable_const
  refine ((measurable_resetCrossMean S n u k hW hf).mono hle le_rfl).sub
    ((Finset.measurable_fun_sum _ fun a _ => ((hW a).mono hle le_rfl).mul ?_).div_const _)
  exact (hG ((measurable_pi_apply a).comp (S.measurable_live n u))).add (Finset.measurable_fun_sum _
    fun j _ => (Measurable.ite (by by_cases hj : u ≤ j <;> simp [hj]) ((measurable_resetIncrement S n u j a).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl) measurable_const).mul (hG (S.measurable_birth n _)))

theorem resetSurvivor_bound (n u k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |resetSurvivor S n u k a ω f| ≤ C * resetSurvivorCount S n u k a ω := by
  unfold resetSurvivor resetSurvivorCount
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp [hb]

theorem resetCrossMean_eq_sum (n u k : ℕ) (ω : Noise M.toSamplerData n)
    (W : Label n → ℝ) (f : Point d → ℝ) :
    resetCrossMean S n u k ω W f = (∑ a, W a * (population n / (n+1:ℝ) *
      resetSurvivor S n u k a ω (refreshProduct M S.moves (S.currentMass n ω k) f))) /
        population n := by
  let g := refreshProduct M S.moves (S.currentMass n ω k) f
  have he : (∑ a, W a * resetSurvivor S n u k a ω g) =
      ∑ j, W (resetSurvivorFamily S n u k ω j) * g (S.live n ω k ((victimLabel S n k ω).succAbove j)) := by
    simp only [resetSurvivor,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [ite_mul,mul_ite]
  have hm : M.mass (S.live n ω k (victimLabel S n k ω)) = S.currentMass n ω k :=
    S.mass_deleted_succ n ω k
  have hN : 0 < population n := by unfold population; positivity
  rw [resetCrossMean,hm]
  conv_rhs =>
    arg 1
    arg 2
    ext a
    rw [mul_left_comm]
  rw [← Finset.mul_sum,he]
  unfold g
  field_simp

private theorem survivor_live_error (n u k : ℕ) (ω : Noise M.toSamplerData n)
    {g : Point d → ℝ} {B : ℝ} (bg : ∀ x, |g x| ≤ B) :
    (∑ a, |population n / (n+1:ℝ) * resetSurvivor S n u k a ω g -
        resetLive S n u k a ω g|) ≤ 2*B := by
  let v := resetFamily S n ω u k (victimLabel S n k ω)
  have hp : 0 < (n+1:ℝ) := by positivity
  have h (a : Label n) :
      |population n / (n+1:ℝ) * resetSurvivor S n u k a ω g - resetLive S n u k a ω g| ≤
        B * resetSurvivorCount S n u k a ω / (n+1:ℝ) + if v = a then B else 0 := by
    rw [resetLive_eq,add_comm _ (resetSurvivor ..),← sub_sub,
      ← sub_one_mul,show population n / (n+1:ℝ)-1 = 1/(n+1:ℝ) by
        unfold population; field_simp; ring,div_mul_eq_mul_div,one_mul]
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos hp]
    refine add_le_add (div_le_div_of_nonneg_right (resetSurvivor_bound S n u k a ω bg) hp.le) ?_
    unfold v
    split <;> simp [bg]
  have hsum : (∑ a, resetSurvivorCount S n u k a ω) = n+1 := by
    unfold resetSurvivorCount
    rw [Finset.sum_comm]
    simp
  apply (Finset.sum_le_sum fun a _ => h a).trans_eq
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hsum,mul_div_cancel_right₀ _ hp.ne']
  simp [two_mul]

private theorem survivor_record_error (n u k : ℕ) (hk : u ≤ k) (ω : Noise M.toSamplerData n)
    {g : Point d → ℝ} {B : ℝ} (bg : ∀ x, |g x| ≤ B) (b : ℝ) :
    let E a := population n / (n+1:ℝ) * resetSurvivor S n u k a ω g -
      resetRecord S n u k a ω (cutTest M b g)
    (∀ a, |E a| ≤ 3 * B * resetRecordCount S n u k a ω) ∧
    (∑ a, |E a|) / population n ≤
      B * (|1 - S.recordMean n ω k (cutTest M b (fun _ => 1))| + 2/population n) := by
  intro E
  have hB := (abs_nonneg _).trans (bg 0)
  have hN : 0 < population n := by unfold population; positivity
  constructor
  · intro a
    have hr : population n / (n+1:ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity),population]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs := (resetSurvivor_bound S n u k a ω bg).trans (mul_le_mul_of_nonneg_left
      ((resetSurvivorCount_le_live S n u k a ω).trans (resetLiveCount_le_record S n u k a ω)) hB)
    have hc (x) : |cutTest M b g x| ≤ B := by unfold cutTest; split <;> simp [bg,hB]
    unfold E
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ population n / (n+1:ℝ))]
    exact (add_le_add (mul_le_mul hr hs (abs_nonneg _) (by norm_num))
      (resetRecord_bound S n u k a ω hc)).trans_eq (by ring)
  · unfold E
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
      abs_sub_le _ (resetLive S n u k a ω g) _) hN.le).trans
    rw [Finset.sum_add_distrib,add_div]
    exact (add_le_add (div_le_div_of_nonneg_right (survivor_live_error S n u k ω bg) hN.le)
      (resetLive_record_cut_bound S n u k hk ω b bg)).trans_eq (by ring)

section Row
variable (hrev : S.Reversible) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (u : ℕ → ℕ)
    (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (f : ℕ → ℕ → Point d → ℝ)
    (hW : ∀ n k, k < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W n k a))
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * resetRecordCount S n (u n) k a ω)
    (hf : ∀ n k, k < completed n t → Measurable (f n k))
    (bf : ∀ n k, k < completed n t → ∀ x, |f n k x| ≤ B)

    (wzero : ∀ n k, k < u n → ∀ a ω, W n k a ω = 0)

include hrev ht hB hW bW hf bf wzero

theorem resetTrim_rate :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n k, k < completed n t →
      let X := fun ω => resetTrimError S n (u n) k ω (fun a => W n k a ω) (f n k)
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  obtain ⟨R,hR,hr⟩ := reset_weighted_rate S hrev ht hB
  refine ⟨R,hR,?_⟩
  intro n k hk X
  have hN : 0 < population n := by unfold population; positivity
  have hs : (k:ℝ)/population n ∈ Icc 0 t :=
    ⟨by positivity,(div_le_iff₀' hN).mpr
      ((Nat.cast_le.mpr hk.le).trans (Nat.floor_le (mul_nonneg hN.le ht)))⟩
  apply hr n (u n) _ hs X (measurable_resetTrimError S n (u n) k (hW n k hk) (hf n k hk))
  intro ω
  by_cases hu : u n ≤ k
  case neg =>
    have hw := wzero n k (by omega)
    refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_,?_⟩
    · simp [X,resetTrimError,resetCrossMean,hw]
    · intro a
      simp only [abs_zero]
      exact mul_nonneg hB (zero_le_one.trans (resetRecordCount_bounds S n _ _ a ω).1)
    · intro a
      simp only [abs_zero]
      exact mul_nonneg (by positivity) (zero_le_one.trans (resetRecordCount_bounds S n _ _ a ω).1)
    · simp only [abs_zero,Finset.sum_const_zero,zero_div]
      positivity
  let g := refreshProduct M S.moves (S.currentMass n ω k) (f n k)
  let b := r (k / population n)
  obtain ⟨he,hu⟩ := survivor_record_error S n (u n) k hu ω
    (abs_refreshProduct_le M S.moves S.markov_moves (S.currentMass n ω k) (bf n k hk)) b
  refine ⟨fun a => W n k a ω,fun a => population n / (n+1:ℝ) * resetSurvivor S n (u n) k a ω g -
    resetRecord S n (u n) k a ω (cutTest M b g),?_,?_,?_,?_⟩
  · simp only [X,resetTrimError,resetCrossMean_eq_sum,mul_sub,Finset.sum_sub_distrib,sub_div,g,b]
  · exact fun a => (bW n k hk a ω).trans
      (mul_le_mul_of_nonneg_left (resetRecordCount_mono S n (u n) a ω hk.le) hB)
  · exact fun a => (he a).trans
      (mul_le_mul_of_nonneg_left (resetRecordCount_mono S n (u n) a ω hk.le) (by positivity))
  · rw [completed_grid]
    exact hu

theorem resetTrim_integrable (n : ℕ) :
    Integrable (fun ω => (∑ k ∈ Finset.range (completed n t),
      resetTrimError S n (u n) k ω (fun a => W n k a ω) (f n k)) / population n)
        (runLaw M.toSamplerData n) := by
  obtain ⟨_,_,hr⟩ := resetTrim_rate S hrev ht hB u W f hW bW hf bf wzero
  exact (integrable_finsetSum _ fun k hk => (hr n k (Finset.mem_range.mp hk)).1).div_const _

theorem resetTrim_limit :
    Tendsto (fun n => ∫ ω, |(∑ k ∈ Finset.range (completed n t),
      resetTrimError S n (u n) k ω (fun a => W n k a ω) (f n k)) / population n|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨R,hR,hr⟩ := resetTrim_rate S hrev ht hB u W f hW bW hf bf wzero
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => (t*R)/Real.sqrt (Real.sqrt (population n))) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hpop)).const_div_atTop _
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) hlim
  let X k := fun ω => resetTrimError S n (u n) k ω (fun a => W n k a ω) (f n k)
  let μ := runLaw M.toSamplerData n
  let A := Finset.range (completed n t)
  have hN : 0 < population n := by unfold population; positivity
  have hi (k : ℕ) (hk : k ∈ A) : Integrable (fun ω => |X k ω|) μ :=
    (hr n k (Finset.mem_range.mp hk)).1.abs
  have hJ := (resetTrim_integrable S hrev ht hB u W f hW bW hf bf wzero n).abs
  apply (integral_mono hJ ((integrable_finsetSum _ hi).div_const _)
    (fun ω => by
      rw [abs_div,abs_of_pos hN]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) hN.le)).trans
  rw [integral_div,integral_finsetSum _ hi]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk =>
    (hr n k (Finset.mem_range.mp hk)).2) hN.le).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  have hK : (completed n t : ℝ) ≤ population n*t := Nat.floor_le (mul_nonneg hN.le ht)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (by positivity : 0 ≤ R/Real.sqrt (Real.sqrt (population n)))) hN.le).trans_eq
      (by field_simp)

end Row
end ParticleReview
