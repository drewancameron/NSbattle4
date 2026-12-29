module

public import ParticleRedrawTail
public import ParticleRedrawBellman

/-! # Bellman iteration on the physical row

At depth k combine the capped discount minus 2⁻ᵏ with the candidate
at the current cloud times 2⁻ᵏ. Its expectation is constant. On every
clearing trajectory the combination is eventually the true discount. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.RefreshSchedule Set Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {a : ℝ}

private theorem step_value (ha : a ∈ Ioo (0:ℝ) 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    redrawStep (redrawValue a) x y =
      if y < a then 1 else 2 * redrawValue a x y := by
  split
  · rename_i h
    have he (u : ℝ) : redrawValue a x (if u < y then u else x) = 1 := by
      apply redrawValue_one
      split <;> grind
    unfold redrawStep
    simp only [he,setIntegral_const,Real.volume_real_Ioo_of_le zero_le_one,sub_zero,one_smul]
  · exact (redrawValue_bellman ha hx hxy hy (le_of_not_gt ‹¬ y < a›)).symm

theorem redraw_discount (hT : M.T = 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ ω, (1/2:ℝ)^redrawHit M a ω ∂runLaw M.toSamplerData 0) =
      ∫ ω, redrawTest M (redrawValue a) ω.1 ∂runLaw M.toSamplerData 0 := by
  let S := priorRedraw M
  let μ := runLaw M.toSamplerData 0
  let V := fun k ω => redrawTest M (redrawValue a) (S.live 0 ω k)
  let R := fun k ω => redrawStep (redrawValue a)
    (redrawLow M (S.live 0 ω k)) (redrawHigh M (S.live 0 ω k))
  let J := redrawHit M a
  let D := fun k ω => (1/2:ℝ)^min (J ω) k - (1/2:ℝ)^k
  let Z := fun k ω => D k ω + (1/2:ℝ)^k * V k ω
  obtain ⟨B,hB⟩ := redrawValue_bounded a
  have hd (j : ℕ) : |(1/2:ℝ)^j| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hD (k ω) : |D k ω| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hd _) (hd _)).trans (by norm_num))
  have hi (k) : Integrable (D k) μ := by
    have hm : Measurable (D k) :=
      ((measurable_of_countable (f := fun i : ℕ => (1/2:ℝ)^i)).comp
        ((measurable_redrawHit M a).min measurable_const)).sub_const _
    exact .of_bound hm.aestronglyMeasurable 2 (ae_of_all _ (hD k))
  have hv (k) : Integrable (V k) μ :=
    redrawTest_integrable M _ (measurable_redrawValue a) ⟨B,hB⟩ k
  have hv' (k ω) : V k ω = redrawValue a (redrawLow M (S.live 0 ω k)) (S.currentMass 0 ω k) := by
    unfold V S
    rw [redrawTest_sorted M _ (redrawValue_comm a),redrawHigh_eq]
  have hr (k ω) : R k ω = if S.currentMass 0 ω k < a then 1 else 2 * V k ω := by
    obtain ⟨hx,hxy,hy⟩ := redraw_order M (S.live 0 ω k)
    unfold R
    rw [step_value ha hx hxy hy,hv']
    unfold S
    rw [redrawHigh_eq]
  have hri (k) : Integrable (R k) μ := by
    have hm : MeasurableSet {ω | S.currentMass 0 ω k < a} :=
      measurableSet_lt (S.measurable_currentMass _ _) measurable_const
    rw [funext (hr k)]
    classical
    convert Integrable.piecewise (μ := μ) hm.nullMeasurableSet ((integrable_const (μ := μ) (1:ℝ)).integrableOn)
      ((hv k).const_mul 2).integrableOn using 1
    funext ω
    simp [Set.piecewise]
  have eq (k) : (∫ ω, Z (k+1) ω ∂μ) = ∫ ω, Z k ω ∂μ := by
    have hstep : (∫ ω, V (k+1) ω ∂μ) = ∫ ω, R k ω ∂μ :=
      redraw_transition M hT _ (measurable_redrawValue a) ⟨B,hB⟩ (redrawValue_comm a) k
    unfold Z
    rw [integral_add (hi _) ((hv _).const_mul _),integral_const_mul,hstep,← integral_const_mul,
      ← integral_add (hi _) ((hri _).const_mul _)]
    apply integral_congr_ae
    filter_upwards [redrawHit_finite M hT ha] with ω hω
    have he : k < J ω ↔ a ≤ S.currentMass 0 ω k := lt_redrawHit_iff M a ω hω k
    dsimp only [D]
    rw [hr]
    by_cases h : k < J ω
    · rw [ite_eq_right (not_lt.mpr (he.mp h)),min_eq_right h,min_eq_right h.le,pow_succ]
      ring
    · have hy := not_le.mp (mt he.mpr h)
      have hw : V k ω = 1 := (hv' _ _).trans (redrawValue_one
        (max_lt (lt_of_le_of_lt (by
          unfold S
          rw [← redrawHigh_eq]
          exact (redraw_order M _).2.1) hy) hy))
      rw [ite_eq_left hy,hw,min_eq_left (Nat.le_succ_of_le (le_of_not_gt h)),
        min_eq_left (le_of_not_gt h)]
      ring
  have hc (k) : (∫ ω, Z k ω ∂μ) = ∫ ω, redrawTest M (redrawValue a) ω.1 ∂μ := by
    induction k with
    | zero => simp [Z,D,V,S,RefreshSchedule.live]
    | succ k ih => exact (eq k).trans ih
  have hl : Tendsto (fun k => ∫ ω, Z k ω ∂μ) atTop (𝓝 (∫ ω, (1/2:ℝ)^J ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2+B)
      (fun k => ((hi k).add ((hv k).const_mul _)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (hD k ω) ((mul_le_of_le_one_left (abs_nonneg _) (hd k)).trans (hB _ _))
    · filter_upwards [redrawHit_finite M hT ha] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (J ω)] with k hk
      have hy : S.currentMass 0 ω k < a := not_le.mp (mt (lt_redrawHit_iff M a ω hω k).mpr
        (not_lt.mpr hk))
      have hw : V k ω = 1 := (hv' _ _).trans (redrawValue_one
        (max_lt (lt_of_le_of_lt (by
          unfold S
          rw [← redrawHigh_eq]
          exact (redraw_order M _).2.1) hy) hy))
      simp [Z,D,hw,min_eq_left hk]
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr (fun k => (hc k).symm))

end ParticleReview
