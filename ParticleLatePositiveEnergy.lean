module

public import ParticleLatePositiveIdentity
public import EvidenceLikelihoodVariance

/-! # Controlling the change by the live variance

The whole ordered walk preserves the live law. Average the absolute
deviation from the live mean before estimating either term. No symmetry
of the composed kernel is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {f : Point d → ℝ} {s ε : ℝ}

theorem twice_deviation_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : MemLp g 2 μ) (ε : ℝ) :
    2 * ε * (∫ x, |g x - ∫ y, g y ∂μ| ∂μ) ≤ ε^2 + variance g μ := by
  let m := ∫ y, g y ∂μ
  have hi : Integrable (fun x => (g x - m)^2) μ :=
    (hg.sub (memLp_const m)).integrable_sq
  have hj : Integrable (fun x => |g x - m|) μ :=
    ((hg.integrable (by norm_num)).sub (integrable_const _)).abs
  have h := integral_mono (hj.const_mul (2*ε)) ((integrable_const (ε^2)).add hi)
    (fun x => show 2 * ε * |g x - m| ≤ ε^2 + (g x - m)^2 by
      nlinarith [sq_nonneg (ε - |g x - m|),sq_abs (g x - m)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul] at h
  rw [variance_eq_integral hg.aemeasurable]
  exact h

private theorem walk_deviation (s : ℝ) (hf : BB f) (m : ℝ) (x : Point d) :
    |refreshProduct M S.moves (r s) f x - m| ≤
      refreshProduct M S.moves (r s) (fun y => |f y - m|) x := by
  let μ := Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw
  have hi : Integrable (fun w => f (S.walk (r s) x w)) μ :=
    .of_bound (hf.meas.comp (S.measurable_walk measurable_const measurable_const
      measurable_id)).aestronglyMeasurable _ (ae_of_all _ fun _ => hf.bound.choose_spec _)
  have hd := hf.sub (.const m)
  rw [← S.integral_walk _ _ _ hf.meas hf.bound.choose_spec,
    ← S.integral_walk _ _ (fun y => |f y - m|) (continuous_abs.measurable.comp hd.meas) (fun y => (abs_abs _).trans_le (hd.bound.choose_spec y))]
  have he : (∫ w, f (S.walk (r s) x w) - m ∂μ) =
      (∫ w, f (S.walk (r s) x w) ∂μ) - m := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [← he]
  exact abs_integral_le_integral_abs

theorem responseChange_deviation (hrev : S.Reversible) (s : ℝ) (hf : BB f) (m : ℝ) :
    (∫ x, |responseChange S s f x| ∂M.prior) ≤
      2 * fluidLiveMean M s (fun y => |f y - m|) := by
  let K := refreshProduct M S.moves (r s)
  let D y := |f y - m|
  have hd := hf.sub (.const m)
  have hD : BB D :=
    ⟨(continuous_abs.measurable.comp hd.meas),_,fun y => (abs_abs _).trans_le (hd.bound.choose_spec y)⟩
  have hK : BB (K D) :=
    ⟨measurable_refreshProduct M S.moves S.markov_moves _ hD.meas,_,
      abs_refreshProduct_le M S.moves S.markov_moves _ hD.bound.choose_spec⟩
  let A := {x | M.mass x < r s}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hi : Integrable D (M.prior.restrict A) :=
    .of_bound hD.meas.aestronglyMeasurable _ (ae_of_all _ hD.bound.choose_spec)
  have hj : Integrable (K D) (M.prior.restrict A) :=
    .of_bound hK.meas.aestronglyMeasurable _ (ae_of_all _ hK.bound.choose_spec)
  have he (x) : |responseChange S s f x| = Real.exp s * A.indicator (fun y => |f y - K f y|) x := by
    rw [responseChange,abs_mul,abs_of_pos (Real.exp_pos _)]
    by_cases hx : M.mass x < r s <;> simp [supportedStep,cutTest,A,K,hx]
  have hb : (∫ x in A, |f x - K f x| ∂M.prior) ≤
      ∫ x in A, D x + K D x ∂M.prior := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
    refine ae_of_all _ fun x => ?_
    exact (abs_sub_le _ m _).trans (add_le_add le_rfl (by
      rw [abs_sub_comm]; exact walk_deviation S s hf m x))
  have hk : fluidLiveMean M s (K D) = fluidLiveMean M s D :=
    fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev)
      s hD.meas hD.bound.choose_spec
  simp_rw [he]
  rw [integral_const_mul,integral_indicator hA]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq
  rw [integral_add hi hj,mul_add]
  have ht (g : Point d → ℝ) : Real.exp s * (∫ x in A, g x ∂M.prior) = fluidLiveMean M s g := by
    unfold A
    simp only [fluidLiveMean_eq_setIntegral,div_eq_inv_mul,r,Real.exp_neg,inv_inv]
  rw [ht,ht,hk,two_mul]

theorem responseChange_energy (hrev : S.Reversible) (hs : 0 ≤ s) (hf : BB f) (hε : 0 ≤ ε) :
    2 * ε * (∫ x, |responseChange S s f x| ∂M.prior) ≤
      2 * ε^2 + 2 * testCov (fluidLiveMean M s) f f := by
  let := trimmedLaw_probability M hs
  let μ := trimmedLaw M s
  have hi : MemLp f 2 μ :=
    .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)
  have h := responseChange_deviation S hrev s hf (∫ x, f x ∂μ)
  rw [← integral_trimmedLaw] at h
  rw [liveVariance_eq M hs hi]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*ε by positivity),
    twice_deviation_le μ hi ε]

end ParticleReview.Shrinking
