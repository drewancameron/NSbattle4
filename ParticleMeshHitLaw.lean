module

public import ParticleMeshHitTransfer

/-! # The strict hit and the deterministic mesh have the same rank moments

Only the product of population and tolerance needs to converge to a
positive constant. The two empirical averages use the same noise. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

theorem mesh_tolerance_zero (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    Tendsto δ atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact (hρ.div_atTop hN).congr fun n => mul_div_cancel_left₀ _
    (show population n ≠ 0 by unfold population; positivity)

theorem meshIndex_crossing {t : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hp : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : Tendsto (fun n => t n + log (δ n)) atTop (𝓝 (-log M.evidence))) :
    Tendsto (fun n => t n - (meshIndex (ρ * M.evidence) n : ℝ) / population n)
      atTop (𝓝 0) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let u := ρ * M.evidence
  let s := fun n => log (population n) + -log u
  have hs : Tendsto (fun n => t n - s n) atTop (𝓝 0) := by
    have h := (ht.sub (hρ.log hp.ne')).add_const (log u)
    rw [show -log M.evidence - log ρ + log u = 0 by
      unfold u; rw [log_mul hp.ne' hz.ne']; ring] at h
    apply h.congr
    intro n
    dsimp [s]
    rw [log_mul (show population n ≠ 0 by unfold population; positivity) (hδ n).ne']
    ring
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hh := hs.add (hN.const_div_atTop 1)
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hh
  · filter_upwards [(edge_log_top (-log u)).eventually (eventually_ge_atTop 0)] with n hn
    have hN' : 0 < population n := by unfold population; positivity
    exact sub_le_sub_left ((div_le_iff₀' hN').mpr
      (Nat.floor_le (mul_nonneg hN'.le hn))) _
  · refine Eventually.of_forall fun n => ?_
    have hN' : 0 < population n := by unfold population; positivity
    have h : s n ≤ ((meshIndex u n : ℝ) + 1) / population n :=
      (le_div_iff₀' hN').mpr (Nat.lt_floor_add_one _).le
    rw [add_div] at h
    change t n - (meshIndex u n : ℝ) / population n ≤ t n - s n + 1 / population n
    linarith

theorem meshIndex_hit (hδ : ∀ n, 0 < δ n) (hp : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |firstHitTime M (δ n) n ω -
        (meshIndex (ρ * M.evidence) n : ℝ) / population n|}) atTop (𝓝 0) := by
  obtain ⟨t,_,ht,_,hs⟩ := gaussian_stopping M hδ (mesh_tolerance_zero hρ)
  obtain ⟨C,_,hc⟩ := hs (ε/2) (half_pos hε) 1 Nat.one_pos
  have h := meshIndex_crossing M hδ hp hρ ht
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_sqrt_atTop.comp hN).const_div_atTop C) (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [hc, (Metric.tendsto_nhds.mp h _ (half_pos hε))] with n hn ht'
  rw [pow_one] at hn
  rw [Real.dist_eq,sub_zero] at ht'
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  left
  have he := abs_sub_le (firstHitTime M (δ n) n ω) (t n)
    ((meshIndex (ρ * M.evidence) n : ℝ) / population n)
  change ε/2 ≤ |firstHitTime M (δ n) n ω - t n|
  linarith only [ht', le_trans hω he]

theorem meshMoment_hit (hδ : ∀ n, 0 < δ n) (hp : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    {p : ℝ} (he : 0 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤
      |meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)) -
       meshMoment M p n ω (meshIndex (ρ * M.evidence) n)|}) atTop (𝓝 0) := by
  let E := fun n => {ω | ε ≤
    |meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)) -
     meshMoment M p n ω (meshIndex (ρ * M.evidence) n)|}
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  have hh : 0 < η/3 := by positivity
  obtain ⟨A,hA,_,ha⟩ := gaussian_stop_cutoff_population M (ρ+1) hh
  obtain ⟨B,_,hb⟩ := gaussian_mesh_cutoff_population M (ρ*M.evidence) hh
  have hR : 0 < (max A B)^p := Real.rpow_pos_of_pos (hA.trans_le (le_max_left ..)) _
  have hg := meshIndex_hit M hδ hp hρ (div_pos hε hR)
  filter_upwards [ha,hb,hρ.eventually_le_const (lt_add_one ρ),hg.eventually_lt_const hh]
    with n han hbn hn hgn
  have hN : 0 < population n := by unfold population; positivity
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt ((measureReal_union_le _ _).trans
      (add_le_add (han (hδ n) hn) hbn)) hgn).trans_eq (by ring)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hbad
  have hj := (lt_of_not_ge fun h => hbad (Or.inl h)).trans_le
    (div_le_div_of_nonneg_right (le_max_left A B) hN.le)
  have hk := (lt_of_not_ge fun h => hbad (Or.inr h)).trans_le
    (div_le_div_of_nonneg_right (le_max_right A B) hN.le)
  exact (div_le_iff₀' hR).mpr (le_trans hω (meshMoment_gap M he n _ _ ω hj hk))

end ParticleReview.Shrinking
