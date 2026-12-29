module

public import ParticleFineHazardFactor
public import ParticleFineHazardStep

/-! # Uniform entry estimate for all physical attempts

At an outside seed every partial walk has an O(t) chance to be in
the target. The rejection term in the next increment therefore costs
only O(q t). The local move density contributes O(q^(1/d) t). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d}

private theorem fine_walk_error {q t c C D : ℝ} (ht : 0 < t) (htq : t ≤ q) (hq : q ≤ 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : ∀ u, (∫ e, rankMark M t (u+e) ∂M.proposal) ≤ D*t)
    {u : Point d} (hu : t ≤ M.mass u)
    (h : ∀ y, M.mass y < q → |priorMoveFactor M M.toSamplerData.proposalDensity u y - c| ≤
      C * q^(1/(d:ℝ))) (j : ℕ) (hj : j ≤ M.T) :
    |((attemptTest M q)^[j] (rankMark M t)) u - j*c*t| ≤
      j * (C + (c+C) * (M.T * D)) * q^(1/(d:ℝ)) * t := by
  have hz : rankMark M t u = 0 := ite_eq_right hu.not_gt
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    let f := (attemptTest M q)^[j] (rankMark M t)
    let r := q^(1/(d:ℝ))
    have hq' := ht.trans_le htq
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_of_lt (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    have hr : 0 < r := Real.rpow_pos_of_pos hq' _
    have hr₁ : q ≤ r := by
      simpa only [div_one,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq' hq
        (one_div_le_one_div_of_le zero_lt_one hd)
    have hr₂ : r ≤ 1 := Real.rpow_le_one hq'.le hq (by positivity)
    have hj' := (Nat.le_succ j).trans hj
    have hf : |f u| ≤ M.T * D * t := by
      have he := inner_walk_bound hp (rankMark_bound M t)
        (fun _ hy => ite_eq_right hy.not_gt) j q u
      rw [hz,zero_add] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hD) ht.le)
    have hs : |attemptTest M q f u - f u - c*t| ≤
        C*r*t + (c+C) * (M.T * D * t) * r := by
      refine (fine_attempt_step M ht.le htq hq hc (mul_nonneg hC hr.le) h j).trans ?_
      exact add_le_add le_rfl (mul_le_mul
        (mul_le_mul (add_le_add le_rfl (mul_le_of_le_one_right hC hr₂)) hf
          (abs_nonneg _) (by positivity)) hr₁ hq'.le (by positivity))
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    have he : attemptTest M q f u - (j+1:ℝ)*c*t =
        attemptTest M q f u - f u - c*t + (f u - j*c*t) := by ring
    rw [he]
    refine (abs_add_le ..).trans ((add_le_add hs (ih hj')).trans_eq ?_)
    unfold r
    ring

theorem fine_walk_hazard (hx : M.V x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ {t : ℝ}, 0 < t →
      ∀ u, t ≤ M.mass u → M.mass u ≤ q →
      |replacementTest M q (rankMark M t) u - fineRate M x * t| ≤
        C * q^(1/(d:ℝ)) * t := by
  obtain ⟨C,hC,h⟩ := fine_factor_bound M hx
  obtain ⟨D,hD,hp⟩ := gaussian_rank_proposal M
  let c := M.toSamplerData.proposalDensity 0 / M.p x
  have hc : 0 ≤ c := div_nonneg (M.toSamplerData.proposalDensity_nonneg _) (M.p_pos _).le
  have hT : 0 < (M.T : ℝ) := Nat.cast_pos.mpr M.T_pos
  refine ⟨M.T * (C + (c+C) * (M.T * D)),by positivity,?_⟩
  filter_upwards [h,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with q hq hq'
  intro t ht u hu hu'
  have hq1 : q ≤ 1 := le_of_lt hq'
  exact fine_walk_error M ht (hu.trans hu') hq1 hc hC.le hD
    (hp t ⟨ht.le,(hu.trans hu').trans hq1⟩) hu (fun y hy => hq u y hu' hy.le) M.T le_rfl

end ParticleReview.Shrinking
