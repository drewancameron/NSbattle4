module

public import ParticleScaleBalls

/-! # Adaptation B. Size of a rare strict mass cut -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d)

theorem scale_exp_pow (hd : 0 < d) (s : ℝ) :
    Real.exp (-s / (d:ℝ)) ^ d = r s := by
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  rfl

private theorem scaleMass_ball (m : Point d) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ s : ℝ in atTop,
      M.prior.real (ball m (a * Real.exp (-s / (d:ℝ)))) < r s ∧
      r s ≤ M.prior.real (ball m (A * Real.exp (-s / (d:ℝ)))) := by
  obtain ⟨c,C,ε,hc,hC,hε,h⟩ := scalePrior_ball M m
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) M.dim
  let a := (C+1)⁻¹
  let A := c⁻¹+1
  have ha : 0 < a := by unfold a; positivity
  have hA : 0 < A := by unfold A; positivity
  have h₁ : C * a^d < 1 := by
    unfold a
    rw [inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
    exact (lt_add_one C).trans_le (le_self_pow₀ (by linarith) hd.ne')
  have h₂ : 1 ≤ c * A^d := by
    rw [← div_le_iff₀' hc,one_div]
    exact (lt_add_one _).le.trans (le_self_pow₀ (by simp [hc.le]) hd.ne')
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / (d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.mpr hd))
  refine ⟨a,A,ha,hA,?_⟩
  filter_upwards [(ht.const_mul a).eventually (gt_mem_nhds (by simpa using hε : a * 0 < ε)),
    (ht.const_mul A).eventually (gt_mem_nhds (by simpa using hε : A * 0 < ε))] with s hsa hsA
  have hr : 0 < r s := Real.exp_pos _
  have hsmall := (h _ (mul_pos ha (Real.exp_pos _)) hsa).2
  have hlarge := (h _ (mul_pos hA (Real.exp_pos _)) hsA).1
  rw [mul_pow,scale_exp_pow hd,← mul_assoc] at hsmall hlarge
  exact ⟨hsmall.trans_lt (mul_lt_of_lt_one_left hr h₁),
    (le_mul_of_one_le_left hr.le h₂).trans hlarge⟩

/-- For a point near the minimum, all points below its potential are
at most a constant times as far away from the minimum. -/
private theorem scaleLevel_radius {m : Point d} (hm : M.V m = 0) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ x, ‖x - m‖ < ε →
      ∀ y, M.V y ≤ M.V x → ‖y-m‖ ≤ K * ‖x-m‖ := by
  obtain ⟨C,ε,hC,hε,h⟩ := scalePotential_upper M hm
  let c := M.hessianLowerBound / 2
  have hc : 0 < c := half_pos M.hessianLowerBound_pos
  have hp : 0 < C / c := div_pos hC hc
  refine ⟨Real.sqrt (C / c),ε,Real.sqrt_pos.mpr hp,hε,?_⟩
  intro x hx y hy
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0),
    mul_pow,Real.sq_sqrt hp.le,div_mul_eq_mul_div,le_div_iff₀' hc]
  exact (M.potential_quadratic_lowerBound hm y).trans (hy.trans (h x hx))

/-- Matching inner and outer radii about any minimizer. Both constants
are independent of the late log-mass time. -/
theorem scaleBalls {m : Point d} (hm : M.V m = 0) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ s : ℝ in atTop,
      ball m (a * Real.exp (-s / (d:ℝ))) ⊆ {x | M.mass x < r s} ∧
      {x | M.mass x < r s} ⊆ closedBall m (A * Real.exp (-s / (d:ℝ))) := by
  obtain ⟨a,A,ha,hA,hb⟩ := scaleMass_ball M m
  obtain ⟨K,ε,hK,hε,h⟩ := scaleLevel_radius M hm
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) M.dim
  have ht : Tendsto (fun s : ℝ => Real.exp (-s / (d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (Nat.cast_pos.mpr hd))
  refine ⟨a/K,K*A,div_pos ha hK,mul_pos hK hA,?_⟩
  filter_upwards [hb,(ht.const_mul (a/K)).eventually
    (gt_mem_nhds (by simpa using hε : a/K * 0 < ε)),
    (ht.const_mul A).eventually (gt_mem_nhds (by simpa using hε : A * 0 < ε))] with s hs hsa hsA
  constructor
  · intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    apply lt_of_le_of_lt _ hs.1
    change M.prior.real {y | M.V y ≤ M.V x} ≤ _
    refine measureReal_mono ?_
    intro y hy
    rw [mem_ball,dist_eq_norm]
    have hh := h x (hx.trans hsa) y hy
    rw [div_mul_eq_mul_div,lt_div_iff₀' hK] at hx
    exact hh.trans_lt hx
  · intro y hy
    rw [mem_closedBall,dist_eq_norm,mul_assoc]
    by_contra! hfalse
    apply (show M.mass y < r s from hy).not_ge
    apply hs.2.trans
    change _ ≤ M.prior.real {x | M.V x ≤ M.V y}
    refine measureReal_mono ?_
    intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    by_contra! hbad
    exact hfalse.not_ge ((h x (hx.trans hsA) y (le_of_not_ge hbad)).trans
      (mul_le_mul_of_nonneg_left hx.le hK.le))

/-- Uniform bound for the distance between any two points admitted by
the same strict cut. -/
theorem scaleDiameter :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℝ in atTop, ∀ x y : Point d,
      M.mass x < r s → M.mass y < r s → ‖x - y‖ ≤ D * Real.exp (-s / (d : ℝ)) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨_,A,_,hA,h⟩ := scaleBalls M hm
  refine ⟨A+A,add_pos hA hA,?_⟩
  filter_upwards [h] with s hs
  intro x y hx hy
  rw [← dist_eq_norm,add_mul]
  exact (dist_triangle_right x y m).trans
    (add_le_add (mem_closedBall.mp (hs.2 hx)) (mem_closedBall.mp (hs.2 hy)))

theorem scaleMetricDiameter :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℝ in atTop,
      diam {x | M.mass x < r s} ≤ D * Real.exp (-s / (d : ℝ)) := by
  obtain ⟨D,hD,h⟩ := scaleDiameter M
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with s hs
  exact diam_le_of_forall_dist_le (by positivity) fun x hx y hy => by
    rw [dist_eq_norm]; exact hs x y hx hy

end ParticleReview
