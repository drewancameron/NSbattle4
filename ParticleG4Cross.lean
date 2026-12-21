module

public import ParticleG4SeedMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import SimplexL2

/-! # G4. Predictable cross terms with a row-dependent reset

At event k+1 the seed is drawn after the deletion order. The family of its
pre-event label determines the coefficient of the newborn test. Orthogonality
of the centred scores and the third family moment give a row L² estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Survivor average of the weighted conditional birth score. -/
def resetCrossMean (n b k : ℕ) (ω : Noise M.toSamplerData n)
    (W : Label n → ℝ) (f : Point d → ℝ) : ℝ :=
  (∑ j : Fin (n+1), W (resetSurvivorFamily S n b k ω j) *
    refreshProduct M S.moves (M.mass (S.live n ω k (victimLabel S n k ω))) f
      (S.live n ω k ((victimLabel S n k ω).succAbove j))) / (n+1:ℝ)

/-- The realised cross term minus its survivor prediction. -/
def resetCrossError (n b k : ℕ) (ω : Noise M.toSamplerData n)
    (W : Label n → ℝ) (f : Point d → ℝ) : ℝ :=
  W (resetFamily S n ω b k (parentLabel S n k ω)) * f (S.birth n ω (k+1)) -
    resetCrossMean S n b k ω W f

theorem abs_resetCrossMean_le (n b k : ℕ) {W : Label n → ℝ} {f : Point d → ℝ}
    {A B : ℝ} (hW : ∀ a, |W a| ≤ A) (hf : ∀ x, |f x| ≤ B) (ω : Noise M.toSamplerData n) :
    |resetCrossMean S n b k ω W f| ≤ A * B := by
  rw [resetCrossMean, abs_div, abs_of_pos (by positivity : 0 < (n+1:ℝ)),
    div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => A*B) fun j _ => ?_).trans_eq (by simp [mul_comm])
  rw [abs_mul]
  exact mul_le_mul (hW _) (abs_refreshProduct_le M S.moves S.markov_moves _ hf _)
    (abs_nonneg _) ((abs_nonneg _).trans (hW 0))

section Step
variable (n b k : ℕ) {W : Label n → Noise M.toSamplerData n → ℝ} {f : Point d → ℝ}
  {B : ℝ} (hB : 0 ≤ B)
  (hW : ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W a))
  (bW : ∀ a ω, |W a ω| ≤ B * resetRecordCount S n b k a ω)
  (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)

include hW in
private theorem measurable_resetCrossWeight :
    Measurable[deletionSigma M.toSamplerData n k]
      (fun ω j => W (resetSurvivorFamily S n b k ω j) ω) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  apply Measurable.of_eval
  intro j
  exact (measurable_from_prod_countable_left (f := fun p : Noise M.toSamplerData n × Label n =>
    W p.2 p.1) hW).comp (measurable_id.prodMk
      ((measurable_pi_apply j).comp (measurable_resetSurvivorFamily S n b k)))

include hW hf in
theorem measurable_resetCrossMean :
    Measurable[deletionSigma M.toSamplerData n k]
      (fun ω => resetCrossMean S n b k ω (fun a => W a ω) f) := by
  have hX := S.measurable_live_deletionHistory n k
  have hV := measurable_victimLabel S n k
  have hA := measurable_resetCrossWeight S n b k hW
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
  have hselect {i : Noise M.toSamplerData n → Label n} (hi : Measurable i) :
      Measurable (fun ω => S.live n ω k (i ω)) :=
    (measurable_from_prod_countable_left (f := fun p : (Label n → Point d) × Label n =>
      p.1 p.2) measurable_pi_apply).comp (hX.prodMk hi)
  refine (Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp hA).mul ?_).div_const _
  have hJ := (measurable_of_countable (fun i : Label n => i.succAbove j)).comp hV
  exact measurable_refreshProduct_eval M S.moves S.markov_moves (M.measurable_mass.comp (hselect hV))
    (hselect hJ) (f := fun _ => f) (hf.comp measurable_snd)

include hW hf in
theorem measurable_resetCrossError :
    Measurable[completedFiltration M.toSamplerData n (k+1)]
      (fun ω => resetCrossError S n b k ω (fun a => W a ω) f) := by
  have hsub := deletionSigma_le_completed_succ M.toSamplerData n k
  have hX := (S.measurable_live_deletionHistory n k).mono hsub le_rfl
  have he : Measurable[completedFiltration M.toSamplerData n (k+1)]
      (fun ω : Noise M.toSamplerData n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory M.toSamplerData n (k+1)))
  have hbirth := @RefreshSchedule.measurable_eventBirth d n M S (Noise M.toSamplerData n)
    (completedFiltration M.toSamplerData n (k+1)) _ _ _ hX he
      ((measurable_victimLabel S n k).mono hsub le_rfl)
  have hA := (measurable_resetCrossWeight S n b k hW).mono hsub le_rfl
  have hreal := (measurable_from_prod_countable_left (f := fun p : (Fin (n+1) → ℝ) × Fin (n+1) =>
    p.1 p.2) measurable_pi_apply).comp (hA.prodMk he.snd.fst)
  exact (hreal.mul (hf.comp hbirth)).sub
    ((measurable_resetCrossMean S n b k hW hf).mono hsub le_rfl)

include hB bW in
private theorem resetCrossWeight_le (a : Label n) (ω : Noise M.toSamplerData n) :
    |W a ω| ≤ B * (1+k:ℝ) :=
  (bW a ω).trans (mul_le_mul_of_nonneg_left (resetRecordCount_bounds S n b k a ω).2 hB)

include hB bW bf in
theorem abs_resetCrossError_le (ω : Noise M.toSamplerData n) :
    |resetCrossError S n b k ω (fun a => W a ω) f| ≤ 2 * (B * (1+k:ℝ) * B) := by
  have h := resetCrossWeight_le S n b k hB bW
  rw [resetCrossError,two_mul]
  apply (abs_sub ..).trans
  refine add_le_add ?_ (abs_resetCrossMean_le S n b k (fun a => h a ω) bf ω)
  rw [abs_mul]
  exact mul_le_mul (h _ ω) (bf _) (abs_nonneg _) (by positivity)

include hB hW bW hf bf
theorem memLp_resetCrossError :
    MemLp (fun ω => resetCrossError S n b k ω (fun a => W a ω) f) 2 (runLaw M.toSamplerData n) :=
  .of_bound (((measurable_resetCrossError S n b k hW hf).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl).aestronglyMeasurable) _
    (ae_of_all _ (abs_resetCrossError_le S n b k hB bW bf))

theorem integrable_resetCrossError :
    Integrable (fun ω => resetCrossError S n b k ω (fun a => W a ω) f) (runLaw M.toSamplerData n) :=
  (memLp_resetCrossError S n b k hB hW bW hf bf).integrable (by norm_num)

private theorem memLp_resetCrossMean :
    MemLp (fun ω => resetCrossMean S n b k ω (fun a => W a ω) f) 2 (runLaw M.toSamplerData n) :=
  .of_bound (((measurable_resetCrossMean S n b k hW hf).mono
      ((deletionSigma_le_completed_succ M.toSamplerData n k).trans
       ((completedFiltration M.toSamplerData n).le _)) le_rfl).aestronglyMeasurable) _
    (ae_of_all _ fun ω => abs_resetCrossMean_le S n b k
      (fun a => resetCrossWeight_le S n b k hB bW a ω) bf ω)

theorem condExp_resetCrossError :
    (runLaw M.toSamplerData n)[fun ω => resetCrossError S n b k ω (fun a => W a ω) f |
      deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] 0 := by
  let X := fun ω => W (resetFamily S n ω b k (parentLabel S n k ω)) ω * f (S.birth n ω (k+1))
  let P := fun ω => resetCrossMean S n b k ω (fun a => W a ω) f
  have hP : Integrable P (runLaw M.toSamplerData n) :=
    (memLp_resetCrossMean S n b k hB hW bW hf bf).integrable (by norm_num)
  have hX : Integrable X (runLaw M.toSamplerData n) := by
    have h : Integrable (X - P) (runLaw M.toSamplerData n) :=
      integrable_resetCrossError S n b k hB hW bW hf bf
    simpa using h.add hP
  have he : (runLaw M.toSamplerData n)[X | deletionSigma M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] P :=
    condExp_seedBirth_mul S n k _ (measurable_resetCrossWeight S n b k hW)
      (fun ω j => resetCrossWeight_le S n b k hB bW _ ω) hf bf
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  refine (condExp_sub hX hP (deletionSigma M.toSamplerData n k)).trans ?_
  rw [condExp_of_stronglyMeasurable hm (measurable_resetCrossMean S n b k hW hf).stronglyMeasurable hP]
  filter_upwards [he] with ω hω
  exact sub_eq_zero.mpr hω

/-- An earlier cross term, or the current survivor prediction, is an
eligible multiplier. The permutation for this event may already be known. -/
theorem integral_mul_resetCrossError_eq_zero {Y : Noise M.toSamplerData n → ℝ}
    (hY : Measurable[deletionSigma M.toSamplerData n k] Y)
    (iY : MemLp Y 2 (runLaw M.toSamplerData n)) :
    (∫ ω, Y ω * resetCrossError S n b k ω (fun a => W a ω) f ∂runLaw M.toSamplerData n) = 0 := by
  let X := fun ω => resetCrossError S n b k ω (fun a => W a ω) f
  let μ := runLaw M.toSamplerData n
  have hX : MemLp X 2 μ := memLp_resetCrossError S n b k hB hW bW hf bf
  have he : μ[Y * X | deletionSigma M.toSamplerData n k] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hY.stronglyMeasurable
      (iY.integrable_mul hX) (hX.integrable (by norm_num))).trans ?_
    filter_upwards [condExp_resetCrossError S n b k hB hW bW hf bf] with ω hω
    exact mul_eq_zero_of_right _ hω
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  exact (integral_condExp hm).symm.trans ((integral_congr_ae he).trans (by simp))

theorem integral_resetCrossError_sq_le {t : ℝ} (ht : 0 ≤ t) (hk : k ≤ completed n t) :
    (∫ ω, (resetCrossError S n b k ω (fun a => W a ω) f)^2 ∂runLaw M.toSamplerData n) ≤
      (B * B)^2 * (2 * Real.exp (2*t*(2^(2+1:ℕ)-1))) := by
  let X := fun ω => resetCrossError S n b k ω (fun a => W a ω) f
  let P := fun ω => resetCrossMean S n b k ω (fun a => W a ω) f
  let μ := runLaw M.toSamplerData n
  have hX : MemLp X 2 μ := memLp_resetCrossError S n b k hB hW bW hf bf
  have hP : MemLp P 2 μ := memLp_resetCrossMean S n b k hB hW bW hf bf
  have hzero : (∫ ω, P ω * X ω ∂μ) = 0 :=
    integral_mul_resetCrossError_eq_zero S n b k hB hW bW hf bf
      (measurable_resetCrossMean S n b k hW hf) hP
  have hb (ω) : X ω ^ 2 ≤ (B*B)^2 * resetSeedSize S n b k ω ^ 2 - 2*(P ω*X ω) := by
    have ha : |X ω + P ω| ≤ B*B * resetSeedSize S n b k ω := by
      unfold X resetCrossError
      rw [show P ω = resetCrossMean S n b k ω (fun a => W a ω) f from rfl, sub_add_cancel, abs_mul]
      apply (mul_le_mul (bW _ ω) (bf _) (abs_nonneg _)
        (mul_nonneg hB (zero_le_one.trans (resetRecordCount_bounds S n b k _ ω).1))).trans_eq
      unfold resetSeedSize
      ring
    have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,mul_pow] at hs
    nlinarith [sq_nonneg (P ω)]
  refine (integral_mono hX.integrable_sq
    (((integrable_resetSeedSize_pow S n b k 2).const_mul _).sub
      ((hP.integrable_mul hX).const_mul _)) hb).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub ((integrable_resetSeedSize_pow S n b k 2).const_mul _)
      ((hP.integrable_mul hX).const_mul _),
    integral_const_mul, integral_const_mul]
  simp only [Pi.mul_apply]
  rw [hzero,mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (resetSeedSize_moments S ht n b k 2 hk) (sq_nonneg _)

end Step

section Row
variable {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (b : ℕ → ℕ)
    (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (f : ℕ → ℕ → Point d → ℝ)
    (hW : ∀ n k, k < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W n k a))
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * resetRecordCount S n (b n) k a ω)
    (hf : ∀ n k, k < completed n t → Measurable (f n k))
    (bf : ∀ n k, k < completed n t → ∀ x, |f n k x| ≤ B)

include ht hB hW bW hf bf

theorem integral_resetCross_sum_sq_le (n : ℕ) :
    (∫ ω, (∑ k ∈ Finset.range (completed n t),
      resetCrossError S n (b n) k ω (fun a => W n k a ω) (f n k))^2 ∂runLaw M.toSamplerData n) ≤
      population n * t * ((B * B)^2 * (2 * Real.exp (2*t*(2^(2+1:ℕ)-1)))) := by
  let A := Finset.range (completed n t)
  let X k := fun ω => resetCrossError S n (b n) k ω (fun a => W n k a ω) (f n k)
  let μ := runLaw M.toSamplerData n
  let F := completedFiltration M.toSamplerData n
  have hi (k : ℕ) (hk : k ∈ A) : MemLp (X k) 2 μ :=
    memLp_resetCrossError S n (b n) k hB (hW n k (Finset.mem_range.mp hk)) (bW n k (Finset.mem_range.mp hk))
      (hf n k (Finset.mem_range.mp hk)) (bf n k (Finset.mem_range.mp hk))
  have hpair (r : ℕ) (hr : r ∈ A) (s : ℕ) (hs : s ∈ A) : Integrable (fun ω => X r ω * X s ω) μ :=
    (hi r hr).integrable_mul (hi s hs)
  have hlt (r : ℕ) (hr : r ∈ A) (s : ℕ) (hs : s ∈ A) (hrs : r < s) :
      (∫ ω, X r ω * X s ω ∂μ) = 0 := by
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    have hm : Measurable[deletionSigma M.toSamplerData n s] (X r) :=
      (measurable_resetCrossError S n (b n) r (hW n r hr') (hf n r hr')).mono
        ((F.mono hrs).trans (completed_le_deletionSigma M.toSamplerData n s)) le_rfl
    exact integral_mul_resetCrossError_eq_zero S n (b n) s hB (hW n s hs') (bW n s hs')
      (hf n s hs') (bf n s hs') hm (hi r hr)
  have hne (r : ℕ) (hr : r ∈ A) (s : ℕ) (hs : s ∈ A) (hrs : s ≠ r) :
      (∫ ω, X r ω * X s ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hrs with h | h
    · simpa only [mul_comm] using hlt s hs r hr h
    · exact hlt r hr s hs h
  have hN : 0 < population n := by unfold population; positivity
  have hc : (completed n t : ℝ) ≤ population n*t := Nat.floor_le (mul_nonneg hN.le ht)
  let C := (B * B)^2 * (2 * Real.exp (2*t*(2^(2+1:ℕ)-1)))
  change (∫ ω, (∑ k ∈ A, X k ω)^2 ∂μ) ≤ population n * t * C
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun r hr => integrable_finsetSum _ (hpair r hr))]
  refine (Finset.sum_le_sum (g := fun _ => C) fun r hr => ?_).trans ?_
  · rw [integral_finsetSum _ (hpair r hr), Finset.sum_eq_single_of_mem r hr (hne r hr)]
    have h := Finset.mem_range.mp hr
    simp_rw [← sq]
    exact integral_resetCrossError_sq_le S n (b n) r hB (hW n r h) (bW n r h) (hf n r h)
      (bf n r h) ht h.le
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    exact mul_le_mul_of_nonneg_right hc (by unfold C; positivity)

/-- Both slots may depend on the row and the event. No joint regularity
of the deterministic tests is needed. -/
theorem resetCross_limit :
    Tendsto (fun n => ∫ ω, |(∑ k ∈ Finset.range (completed n t),
      resetCrossError S n (b n) k ω (fun a => W n k a ω) (f n k)) / population n|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  let C := (B * B)^2 * (2 * Real.exp (2*t*(2^(2+1:ℕ)-1)))
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => Real.sqrt (t*C/population n)) atTop (𝓝 0) := by
    simpa using (hpop.const_div_atTop (t*C)).sqrt
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) hlim
  let X k := fun ω => resetCrossError S n (b n) k ω (fun a => W n k a ω) (f n k)
  let Y := fun ω => ∑ k ∈ Finset.range (completed n t), X k ω
  let μ := runLaw M.toSamplerData n
  have hN : 0 < population n := by unfold population; positivity
  have hi : MemLp Y 2 μ := by
    refine memLp_finsetSum _ fun k hk => ?_
    have h := Finset.mem_range.mp hk
    exact memLp_resetCrossError S n (b n) k hB (hW n k h) (bW n k h) (hf n k h) (bf n k h)
  have hm : Measurable Y := by
    refine Finset.measurable_fun_sum _ fun k hk => ?_
    have h := Finset.mem_range.mp hk
    exact (measurable_resetCrossError S n (b n) k (hW n k h) (hf n k h)).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl
  change (∫ ω, |Y ω / population n| ∂μ) ≤ _
  simp_rw [abs_div,abs_of_pos hN,← Real.norm_eq_abs]
  rw [integral_div, ← lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
  apply (div_le_div_of_nonneg_right (show lpNorm Y 1 μ ≤ lpNorm Y 2 μ from
    ENNReal.toReal_mono hi.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))) hN.le).trans
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, lpNorm_two_sq_eq_integral_sq μ hm]
  apply (div_le_div_of_nonneg_right (integral_resetCross_sum_sq_le S ht hB b W f hW bW hf bf n)
    (sq_nonneg (population n))).trans_eq
  unfold C
  field_simp
end Row
end ParticleReview
