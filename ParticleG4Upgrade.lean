module
public import ParticleG4Zero
public import ParticleG4Error
public import ParticleG4Record

/-! # G4. From fixed-reset convergence in mean to convergence in row L² -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H l t C D : ℝ} {f g : Point d → ℝ}

private theorem envelope_one (H : ℝ) (n b : ℕ) (ω : Noise M.toSamplerData n) :
    1 ≤ resetEnvelope S H 2 n b ω := by
  have hN : 0 < population n := by unfold population; positivity
  rw [resetEnvelope,le_div_iff₀ hN,one_mul]
  have hi : (∑ _ : Label n, (1:ℝ)) = population n := by simp [Label,population]
  exact hi.symm.trans_le (Finset.sum_le_sum fun a _ =>
    one_le_pow₀ (resetRecordCount_bounds S n b _ a ω).1)

private theorem envelope_pow (hH : 0 ≤ H) (p n b : ℕ)
    {X : Noise M.toSamplerData n → ℝ} (hm : Measurable X) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ω, |X ω| ≤ K * resetEnvelope S H 2 n b ω) :
    Integrable (fun ω => |X ω| ^ p) (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ^ p ∂runLaw M.toSamplerData n) ≤ K^p * Real.exp (2*H*(2^(2*p)-1)) := by
  let A := resetEnvelope S H 2 n b
  have hi : Integrable (fun ω => A ω ^ p) (runLaw M.toSamplerData n) :=
    (resetRecordCount_average_pow S hH 2 p n b).1
  have hd (ω) : |X ω|^p ≤ K^p * A ω^p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) _
  have hx := (hi.const_mul (K^p)).mono'
    ((continuous_abs.measurable.comp hm).pow_const p).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (show 0 ≤ |X ω|^p by positivity)).trans_le (hd ω))
  refine ⟨hx,(integral_mono hx (hi.const_mul _) hd).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (resetRecordCount_average_pow S hH 2 p n b).2 (by positivity)

theorem resetGram_rowL2 (_hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (h : Tendsto (fun n => ∫ ω, |resetGram S n ω l t f g -
      (splitIntegral S l t f g + fluidLiveMean M t (fun x => f x * g x))|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0)) :
    RowL2 M (fun n ω => resetGram S n ω l t f g -
      (splitIntegral S l t f g + fluidLiveMean M t (fun x => f x * g x))) := by
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  let A := splitIntegral S l t f g + fluidLiveMean M t (fun x => f x * g x)
  let E n ω := resetGram S n ω l t f g - A
  let K := C*D + |A|
  have hK : 0 ≤ K := by unfold K; positivity
  have hm n : Measurable (E n) :=
    ((Finset.measurable_fun_sum _ fun a _ => (measurable_resetLive S n _ _ a hf).mul
      (measurable_resetLive S n _ _ a hg)).div_const _).sub_const _
  have hb n ω : |E n ω| ≤ K * resetEnvelope S t 2 n (completed n l) ω := by
    unfold K E
    rw [add_mul]
    apply (abs_sub ..).trans
    refine add_le_add ?_ (le_mul_of_one_le_right (abs_nonneg _) (envelope_one S t n _ ω))
    have hp : 0 < population n := by unfold population; positivity
    rw [resetGram, abs_div, abs_of_pos hp, resetEnvelope, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hp.le
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)
    have hv := resetLiveCount_le_record S n (completed n l) (completed n t) a ω
    rw [abs_mul,sq,mul_mul_mul_comm]
    exact mul_le_mul ((resetLive_bound S n _ _ a ω bf).trans (mul_le_mul_of_nonneg_left hv hC))
      ((resetLive_bound S n _ _ a ω bg).trans (mul_le_mul_of_nonneg_left hv hD))
      (abs_nonneg _) (mul_nonneg hC (zero_le_one.trans (resetRecordCount_bounds S n _ _ a ω).1))
  have hi₂ n : Integrable (fun ω => E n ω ^ 2) (runLaw M.toSamplerData n) := by
    simpa only [sq_abs] using (envelope_pow S ht 2 n _ (hm n) hK (hb n)).1
  refine ⟨fun n => (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr (hi₂ n), ?_⟩
  have hl₂ : Tendsto (fun n => ∫ ω, E n ω ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
    let L := K^3 * Real.exp (2*t*(2^(2*3:ℕ)-1))
    have hL : 0 ≤ L := by unfold L; positivity
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
    intro ε hε
    let R := (L+1)/(ε/2)
    have hR : 0 < R := by unfold R; positivity
    have hr : L/R < ε/2 := by
      rw [div_lt_iff₀ hR]
      unfold R
      rw [mul_div_cancel₀ _ (half_pos hε).ne']
      linarith
    have hl := (h.const_mul R).add_const (L/R)
    filter_upwards [hl.eventually_lt_const (show R*0+L/R < ε by linarith)] with n hn
    let μ := runLaw M.toSamplerData n
    have hi : Integrable (fun ω => |E n ω|) μ := by
      simpa only [pow_one] using (envelope_pow S ht 1 n _ (hm n) hK (hb n)).1
    have h₃ : Integrable (fun ω => |E n ω|^3) μ ∧ (∫ ω, |E n ω|^3 ∂μ) ≤ L :=
      envelope_pow S ht 3 n _ (hm n) hK (hb n)
    have hd (ω) : E n ω ^ 2 ≤ R*|E n ω| + |E n ω|^3/R := by
      rw [← sq_abs]
      rcases le_total |E n ω| R with h'|h'
      · exact (show |E n ω|^2 ≤ R*|E n ω| by rw [sq]; gcongr).trans
          (le_add_of_nonneg_right (by positivity))
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [le_div_iff₀ hR, pow_succ _ 2]
        gcongr
    refine lt_of_le_of_lt ?_ hn
    apply (integral_mono (hi₂ n)
      ((hi.const_mul _).add (h₃.1.div_const _)) hd).trans
    rw [integral_add' (hi.const_mul _) (h₃.1.div_const _), integral_const_mul, integral_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h₃.2 hR.le)
  have hroot := hl₂.sqrt
  rw [Real.sqrt_zero] at hroot
  apply hroot.congr
  intro n
  rw [← lpNorm_two_sq_eq_integral_sq _ (hm n), Real.sqrt_sq lpNorm_nonneg]

end ParticleReview
