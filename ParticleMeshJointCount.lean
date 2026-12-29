module

public import ParticleMeshIntervalLaplace
public import ParticleMeshBirthPrefix

/-! # A scalar count test suffices for the joint transform

The terminal value is specified only before early strict clearance. This
allows historical counts in a pure birth comparison. The base of the power
is prescribed at the terminal time, so there is no logarithmic approximation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {l a t : ℝ}

/-- At each fixed prefix the test agrees with the discounted live count
transform as long as no earlier victim lies strictly inside the cut. -/
def MeshCountTest (M : Model d) (l a t : ℝ) (T : ∀ j : ℕ, MeshTest M.toSamplerData j) : Prop :=
  ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, a / population n ≤ currentMass M n ω (completed n j) →
    (T j).value n (completed n j) ω =
      ((Real.exp (-t * Real.exp (-(j:ℝ))) : ℂ) ^ meshCellCount M l a n ω (completed n j))

theorem meshIntervalLaplace_integrable (M : Model d) (ha : l ≤ a) (ht : 0 ≤ t) (n : ℕ)
    {K : Noise M.toSamplerData n → ℕ} (hm : Measurable K) :
    Integrable (fun ω => meshIntervalLaplace M l a t n ω (K ω)) (runLaw M.toSamplerData n) :=
  .of_bound (measurable_meshIntervalLaplace M l a t n hm).aestronglyMeasurable 1
    (ae_of_all _ (fun ω => meshIntervalLaplace_le M ha ht n ω _))

namespace MeshCountTest
variable {T : ∀ j : ℕ, MeshTest M.toSamplerData j}

theorem fixed (h : MeshCountTest M l a t T) (hlow : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t) (j : ℕ) :
    Tendsto (fun n => ∫ ω, ‖meshIntervalLaplace M l a t n ω (completed n j) -
      (T j).value n (completed n j) ω‖ ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/4 := by positivity
  filter_upwards [h j, (mesh_early_limit M (hlow.trans ha) j).eventually_lt_const he] with n hn hn'
  have hm := measurable_meshIntervalLaplace M l a t n (measurable_const (a := completed n j))
  have hb := ((T j).adapted n (completed n j)).mono ((completedFiltration M.toSamplerData n).le _)
    le_rfl
  have hv := mesh_bounded_L1 (μ := runLaw M.toSamplerData n) hm hb
    (fun ω => meshIntervalLaplace_le M ha ht n ω _) ((T j).bound n _) he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine hv.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)).trans_lt
    (by linarith : ε/4+2*(ε/4) < ε))
  refine (measureReal_mono ?_).trans ((le_mul_of_one_le_left measureReal_nonneg
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ population n)).trans hn'.le)
  intro ω hω
  refine ⟨completed n j,le_rfl,lt_of_not_ge fun hq => ?_⟩
  change ε/4 ≤ ‖meshIntervalLaplace M l a t n ω (completed n j) - (T j).value n (completed n j) ω‖ at hω
  rw [hn ω hq, meshIntervalLaplace, meshTotal_cell ha hq, remainingWeight_integer,
    ← Complex.ofReal_pow, ← Real.exp_nat_mul] at hω
  have heq (k : ℕ) : -t * (Real.exp (-(j:ℝ)) * k) = k * (-t * Real.exp (-(j:ℝ))) := by ring
  rw [heq, sub_self, norm_zero] at hω
  exact he.not_ge hω

variable {K : ∀ n, Noise M.toSamplerData n → ℕ}

theorem late (h : MeshCountTest M l a t T) (hlow : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t)
    (hm : ∀ n, Measurable (K n)) (hl : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop, (∫ ω,
      ‖meshIntervalLaplace M l a t n ω (K n ω) - (T j).value n (completed n j) ω‖
        ∂runLaw M.toSamplerData n) ≤ ε := by
  filter_upwards [meshIntervalLaplace_tail M hlow ha ht hm hl (half_pos hε)] with j hj
  filter_upwards [hj,(h.fixed hlow ha ht j).eventually_lt_const (half_pos hε)] with n hn hn'
  let μ := runLaw M.toSamplerData n
  let A := fun ω => meshIntervalLaplace M l a t n ω (K n ω)
  let B := fun ω => meshIntervalLaplace M l a t n ω (completed n j)
  let C := (T j).value n (completed n j)
  have hi : Integrable A μ := meshIntervalLaplace_integrable M ha ht n (hm n)
  have hk : Integrable B μ := meshIntervalLaplace_integrable M ha ht n measurable_const
  have hv : Integrable C μ :=
    .of_bound (((T j).adapted n _).mono ((completedFiltration M.toSamplerData n).le _)
      le_rfl).aestronglyMeasurable 1 (ae_of_all _ ((T j).bound n _))
  have hr : Integrable (fun ω => ‖A ω - B ω‖) μ := (hi.sub hk).norm
  have hs : Integrable (fun ω => ‖B ω - C ω‖) μ := (hk.sub hv).norm
  refine (integral_mono (hi.sub hv).norm (hr.add hs)
    (fun ω => norm_sub_le_norm_sub_add_norm_sub (A ω) (B ω) (C ω))).trans ?_
  rw [integral_add' hr hs]
  exact (add_le_add hn hn'.le).trans_eq (add_halves ε)

/-- The population and prefix limits of the centres follow one another
from the tail estimate. Only the fixed-prefix limits are assumed. -/
theorem limits (h : MeshCountTest M l a t T) (hlow : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t)
    (hm : ∀ n, Measurable (K n)) (hl : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    {c : ℕ → ℂ} (hc : ∀ j, Tendsto (T j).centre atTop (𝓝 (c j))) :
    ∃ z : ℂ, Tendsto (fun n => ∫ ω, meshIntervalLaplace M l a t n ω (K n ω) ∂runLaw M.toSamplerData n)
      atTop (𝓝 z) ∧ Tendsto c atTop (𝓝 z) := by
  have hz (j : ℕ) : Tendsto (fun n => ∫ ω, (T j).value n (completed n j) ω
      ∂runLaw M.toSamplerData n) atTop (𝓝 (c j)) := by
    simpa only [sub_add_cancel,zero_add] using ((T j).marginal (M := M) (Nat.cast_nonneg j)).add (hc j)
  refine late_limits hz ?_
  intro ε hε
  filter_upwards [h.late hlow ha ht hm hl hε] with j hj
  filter_upwards [hj] with n hn
  have hi : Integrable ((T j).value n (completed n j)) (runLaw M.toSamplerData n) :=
    .of_bound (((T j).adapted n _).mono ((completedFiltration M.toSamplerData n).le _)
      le_rfl).aestronglyMeasurable 1 (ae_of_all _ ((T j).bound n _))
  rw [dist_eq_norm, ← integral_sub (meshIntervalLaplace_integrable M ha ht n (hm n)) hi]
  exact (norm_integral_le_integral_norm _).trans hn

theorem approx (h : MeshCountTest M l a t T) (hlow : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t)
    (hm : ∀ n, Measurable (K n)) (hl : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    {c : ℕ → ℂ} (hc : ∀ j, Tendsto (T j).centre atTop (𝓝 (c j))) {z : ℂ}
    (hz : Tendsto c atTop (𝓝 z)) :
    MeshApprox M T (fun n ω => meshIntervalLaplace M l a t n ω (K n ω)) z := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [h.late hlow ha ht hm hl he,Metric.tendsto_nhds.mp hz _ he] with j hj hj'
  filter_upwards [hj,Metric.tendsto_nhds.mp (hc j) _ he] with n hn hn'
  rw [dist_comm,dist_eq_norm] at hj' hn'
  refine (add_le_add hn ((norm_sub_le_norm_sub_add_norm_sub _ (c j) _).trans
    (add_le_add hj'.le hn'.le))).trans_eq ?_
  ring


variable {δ : ℕ → ℝ}

/-- The scalar rank total may use any measurable late index. The corrected
evidence always uses the strict physical hit, with arbitrary shrinking rate. -/
theorem joint (h : MeshCountTest M l a t T) (hlow : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t)
    (hm : ∀ n, Measurable (K n)) (hl : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    {c : ℕ → ℂ} (hc : ∀ j, Tendsto (T j).centre atTop (𝓝 (c j))) {z : ℂ}
    (hz : Tendsto c atTop (𝓝 z)) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => ∫ ω, meshIntervalLaplace M l a t n ω (K n ω) *
      Complex.exp ((u * (Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
        : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (z * (Real.exp (-(u^2/2) * lateVariance M) : ℂ))) :=
  mesh_remainder_joint M hδ hd T (fun n => meshIntervalLaplace_integrable M ha ht n (hm n))
    (h.approx hlow ha ht hm hl hc hz) u

/-- Fixed-prefix centre convergence suffices. The all-prefix limit exists
and works simultaneously for every shrinking tolerance and Fourier argument. -/
theorem strict (h : MeshCountTest M l a t T) (hlow : 0 ≤ l) (ha : l ≤ a) (ht : 0 ≤ t)
    {c : ℕ → ℂ} (hc : ∀ j, Tendsto (T j).centre atTop (𝓝 (c j))) :
    ∃ z : ℂ, Tendsto c atTop (𝓝 z) ∧ ∀ δ : ℕ → ℝ,
      (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → ∀ u : ℝ,
      Tendsto (fun n => ∫ ω, meshIntervalLaplace M l a t n ω (stopIndex M.toSamplerData n ω (δ n)) *
        Complex.exp ((u * (Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
          : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
        atTop (𝓝 (z * (Real.exp (-(u^2/2) * lateVariance M) : ℂ))) := by
  let k := fun n (_ : Noise M.toSamplerData n) => completed n (n:ℝ)
  have hl (j : ℕ) : ∀ᶠ n in atTop, ∀ ω, completed n (j:ℝ) ≤ k n ω := by
    filter_upwards [eventually_ge_atTop j] with n hn
    exact fun ω => Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
      (show 0 ≤ population n by unfold population; positivity))
  obtain ⟨z,_,hz⟩ := h.limits hlow ha ht (fun _ => measurable_const) hl hc
  exact ⟨z,hz,fun δ hδ hd => h.joint hlow ha ht (fun _ => measurable_stopIndex ..)
    (gaussian_late_stop M hδ hd) hc hz hδ hd⟩

end MeshCountTest
end ParticleReview.Shrinking
