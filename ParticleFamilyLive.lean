module

public import ParticleLiveMoments
public import ParticleHitCenter

/-! # Uniform law of large numbers for the observed live means in G1

The two-time correction uses the post-replacement live cloud at each
completed horizon. The marks can be signed bounded Borel functions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H C D : ℝ} {f g : Point d → ℝ}

theorem abs_liveMean (bf : ∀ x, |f x| ≤ C) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |S.liveMean n ω k f| ≤ C := by
  have hn : 0 < (n:ℝ)+2 := by positivity
  rw [RefreshSchedule.liveMean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum fun i _ => bf (S.live n ω k i)).trans_eq
  simp [Label, nsmul_eq_mul, mul_comm]

theorem measurable_scheduled_liveMean (hf : Measurable f) (n k : ℕ) :
    Measurable (fun ω => S.liveMean n ω k f) :=
  (Finset.measurable_fun_sum _ (fun i _ =>
    hf.comp ((measurable_pi_apply i).comp (S.measurable_live n k)))).div_const _

theorem liveMean_uniform (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    UniformRowL2 M H (fun n ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let X := fun n (ω : Noise M.toSamplerData n) t =>
    S.liveMean n ω (completed n t) f - fluidLiveMean M t f
  let Y := fun n => supError H (X n)
  let q := fun n => Real.sqrt (population n)
  have hq n : 0 < q n := by unfold q population; positivity
  have hb n ω : BddAbove (range (fun t : ClockInterval H => |X n ω t|)) :=
    ⟨C+C, forall_mem_range.mpr fun t => (abs_sub _ _).trans
      (add_le_add (abs_liveMean S bf n ω _) (abs_fluidLiveMean M t.2.1 bf))⟩
  obtain ⟨A,hA⟩ := live_sup_moment_order_borel S hrev hH 2 (by decide) C
  have hY n : MemLp (Y n) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (Y n) 2 (runLaw M.toSamplerData n) ≤ A / q n := by
    let Z := supError H (fun ω t => q n * X n ω t)
    have hz : MemLp Z 2 (runLaw M.toSamplerData n) ∧
        lpNorm Z 2 (runLaw M.toSamplerData n) ≤ A := by
      simpa only [Nat.cast_ofNat] using hA hf bf n
    have he : Z = q n • Y n := by
      funext ω
      simp only [Z, Y, supError, abs_mul, abs_of_pos (hq n)]
      exact ((OrderIso.mulLeft₀ (q n) (hq n)).map_ciSup (hb n ω)).symm
    have hY : Y n = (q n)⁻¹ • Z := by rw [he,inv_smul_smul₀ (hq n).ne']
    rw [hY,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (hq n).le),div_eq_inv_mul]
    exact ⟨hz.1.const_smul _, mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr (hq n).le)⟩
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact ⟨hb,fun n => (hY n).1, squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hY n).2)
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop _)⟩

theorem RowL2.integral_sq {X : (n : ℕ) → Noise M.toSamplerData n → ℝ} (h : RowL2 M X) :
    (∀ n, Integrable (fun ω => X n ω ^ 2) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  refine ⟨fun n => (h.1 n).integrable_sq, ?_⟩
  have hs := h.2.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
  apply hs.congr
  intro n
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (h.1 n).aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, ← one_div, Real.norm_eq_abs,
    Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (X n ω))]

theorem liveMean_uniform_sq (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    let E n := supError H (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f)
    (∀ n, Integrable (fun ω => E n ω ^ 2) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, E n ω ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  (liveMean_uniform S hrev hH hf bf).2.integral_sq

end ParticleReview
