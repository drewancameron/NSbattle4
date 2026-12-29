module

public import ParticleModerateFitLimit

/-! # Relative Lᵖ consistency for scaled variance and covariance fits -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d p : ℕ} {M : Model d} {V : ℝ} {U : ∀ n, Noise M.toSamplerData n → ℝ}

/-- If the deterministic comparison quantity times population has a nonzero
limit, the fitted-to-actual ratio converges to one in the same Lᵖ norm. -/
theorem FitLp.relative (hu : FitLp M U V p) (hp : 0 < p)
    {a : ℕ → ℝ} (ha : Tendsto (fun n => population n * a n) atTop (𝓝 V)) (hv : V ≠ 0) :
    FitLp M (fun n ω => (U n ω / population n) / a n) 1 p := by
  let c n := (population n * a n)⁻¹
  have hc : Tendsto c atTop (𝓝 V⁻¹) := ha.inv₀ hv
  have ht : Tendsto (fun n => |c n * V - 1|) atTop (𝓝 0) := by
    simpa [inv_mul_cancel₀ hv] using ((hc.mul_const V).sub_const 1).abs
  have he n : (fun ω => U n ω / population n / a n) = c n • U n := by
    funext ω
    rw [Pi.smul_apply,smul_eq_mul]
    unfold c
    ring
  refine ⟨?_,?_⟩
  · filter_upwards [hu.1] with n hn
    rw [he]
    exact hn.const_smul _
  have hlim := (hc.abs.mul hu.2).add ht
  rw [mul_zero,add_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ => lpNorm_nonneg) ?_ hlim
  filter_upwards [hu.1] with n hn
  let X ω := U n ω - V
  have hm : MemLp X p (runLaw M.toSamplerData n) := hn.sub (memLp_const _)
  have hid : (fun ω => U n ω / population n / a n - 1) =
      c n • X + fun _ => c n * V - 1 := by
    funext ω
    rw [congrFun (he n) ω,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    unfold X
    ring
  rw [hid]
  apply (lpNorm_add_le (hm.const_smul (c n)) (by exact_mod_cast hp)).trans
  rw [lpNorm_const_smul,coe_nnnorm,lpNorm_const (by positivity) (NeZero.ne _),
    probReal_univ,Real.one_rpow,mul_one]
  exact le_rfl

end ParticleReview.Shrinking
