module

public import ParticleTimeWideBase
import all ParticleLateRareMinor
import EvidenceCompactQuadrature

/-! # A uniform band for proposals from nearby seeds

The CDF at the proposed likelihood falls below a threshold with probability
at most the threshold. Translating bounded increments between nearby
seeds costs a bounded Gaussian density ratio.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem holdCDF_small (x : Point d) {ε : ℝ} (hε : 0 ≤ ε) :
    M.proposal.real {e | holdCDF M x (M.likelihood (x+e)) < ε} ≤ ε := by
  let I := {a : ℝ | holdCDF M x a < ε}
  have hI : IsLowerSet I := fun _ _ h ha => (holdCDF_mono M x h).trans_lt ha
  have : I.OrdConnected := hI.ordConnected
  let S := fun a : I => {e | M.likelihood (x+e) ≤ a.val}
  have hS : Monotone S := fun a b hab _ h => h.trans (show a.val ≤ b.val from hab)
  have hin : {e | holdCDF M x (M.likelihood (x+e)) < ε} ⊆ ⋃ a, S a :=
    fun e he => mem_iUnion.mpr ⟨⟨M.likelihood (x+e),he⟩,
      show M.likelihood (x+e) ≤ M.likelihood (x+e) from le_rfl⟩
  refine (measureReal_mono hin).trans ?_
  rw [measureReal_def,hS.measure_iUnion]
  apply (ENNReal.toReal_le_of_le_ofReal hε)
  refine iSup_le fun a => ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε).mpr
    (show holdCDF M x a ≤ ε from a.property.le)

private theorem holdCDF_unit_pos : 0 < M.proposal.real {e | ‖e‖ ≤ 1} := by
  let D := M.toSamplerData
  have hac : (volume : Measure (Point d)) ≪ M.proposal := by
    rw [show M.proposal = _ from D.proposal_eq_withDensity]
    exact withDensity_absolutelyContinuous' D.measurable_proposalDensity.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun e => (ENNReal.ofReal_pos.mpr (density_pos D e)).ne')
  have hpos : 0 < volume (ball (0 : Point d) 1) :=
    isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)
  refine lt_of_lt_of_le (ENNReal.toReal_pos
    (fun h => hpos.ne' (hac h)) (measure_ne_top M.proposal (ball 0 1))) ?_
  refine measureReal_mono ?_
  intro e he
  exact (show ‖e‖ < 1 by simpa using he).le

private theorem holdCDF_translate :
    ∃ b : ℝ, 0 < b ∧ ∀ z : Point d, ‖z‖ ≤ M.T → ∀ A : Set (Point d), MeasurableSet A →
      b * M.proposal.real {e | ‖e‖ ≤ 1 ∧ z+e ∈ A} ≤ M.proposal.real A := by
  let D := M.toSamplerData
  let Q := (D.proposalDensityBound : ℝ)
  have hQ : 0 < Q := (density_pos D 0).trans_le (D.proposalDensity_le 0)
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0 : Point d) (M.T+1)).exists_isMinOn
    (nonempty_closedBall.mpr (by positivity)) D.continuous_proposalDensity.continuousOn
  let b := D.proposalDensity w / Q
  have hb : 0 < b := div_pos (density_pos D w) hQ
  refine ⟨b,hb,?_⟩
  intro z hz A hA
  let B := {e | ‖e‖ ≤ 1 ∧ z+e ∈ A}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_norm measurable_const).inter (hA.preimage (measurable_const_add z))
  have hle : ENNReal.ofReal b * M.proposal B ≤ M.proposal A := by
    rw [show M.proposal = _ from D.proposal_eq_withDensity,
      withDensity_apply _ hB,withDensity_apply _ hA,
      ← lintegral_indicator hB,← lintegral_indicator hA,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    conv_rhs => rw [← lintegral_add_left_eq_self _ z]
    apply lintegral_mono
    intro e
    dsimp only
    by_cases he : e ∈ B
    · rw [indicator_of_mem he,indicator_of_mem he.2,← ENNReal.ofReal_mul hb.le]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (D.proposalDensity_le _) hb.le).trans ?_
      change D.proposalDensity w / Q * Q ≤ D.proposalDensity (z+e)
      rw [div_mul_cancel₀ _ hQ.ne']
      apply hw
      rw [mem_closedBall,dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add hz he.1)
    · rw [indicator_of_notMem he,mul_zero]
      exact bot_le
  simpa only [B,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le] using
    ENNReal.toReal_mono (measure_ne_top _ _) hle

private theorem holdCDF_bad_shifted {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    (hs : ∀ z : Point d, ‖z‖ ≤ M.T → ∀ A : Set (Point d), MeasurableSet A →
      b * M.proposal.real {e | ‖e‖ ≤ 1 ∧ z+e ∈ A} ≤ M.proposal.real A)
    (x y : Point d) (hxy : ‖y-x‖ ≤ M.T) :
    M.proposal.real {e | ‖e‖ ≤ 1 ∧ holdCDF M x (M.likelihood (y+e)) < ε} ≤ ε/b := by
  let A := {e | holdCDF M x (M.likelihood (x+e)) < ε}
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hpair : Measurable (fun e : Point d => (x,M.likelihood (x+e))) :=
    measurable_const.prodMk (hL.comp (measurable_const_add x))
  have hm : MeasurableSet A := ((holdCDF_measurable M).comp hpair) measurableSet_Iio
  have hbad : M.proposal.real {e | ‖e‖ ≤ 1 ∧ y-x+e ∈ A} ≤ ε/b :=
    (le_div_iff₀' hb).mpr ((hs (y-x) hxy A hm).trans (holdCDF_small M x hε))
  refine (measureReal_mono ?_).trans hbad
  rintro e ⟨he,h⟩
  refine ⟨he,?_⟩
  change holdCDF M x (M.likelihood (x+(y-x+e))) < ε
  rwa [← add_assoc,add_comm x,sub_add_cancel]

/-- A step of length at most one has a uniform chance to give no improvement while
staying above a fixed lower quantile for the original seed. -/
theorem holdCDF_band :
    ∃ ε c : ℝ, ε ∈ Ioc (0:ℝ) (1/2) ∧ 0 < c ∧ ∀ x y : Point d, ‖y-x‖ ≤ M.T →
      c ≤ M.proposal.real {e | ‖e‖ ≤ 1 ∧ M.likelihood (y+e) ≤ M.likelihood y ∧
        ε ≤ holdCDF M x (M.likelihood (y+e))} := by
  obtain ⟨b,hb,hs⟩ := holdCDF_translate M
  let U := {e : Point d | ‖e‖ ≤ 1}
  let c := M.proposal.real U / 4
  have hc : 0 < c := div_pos (holdCDF_unit_pos M) (by norm_num)
  let ε := min (b*c) (1/2)
  have hε : 0 < ε := lt_min (mul_pos hb hc) (by norm_num)
  refine ⟨ε,c,⟨hε,min_le_right ..⟩,hc,?_⟩
  intro x y hxy
  have hbad := (holdCDF_bad_shifted M hb hε.le hs x y hxy).trans
    (show ε/b ≤ c from (div_le_iff₀' hb).mpr (min_le_left ..))
  have hU : MeasurableSet U := measurableSet_le measurable_norm measurable_const
  have hhalf := holdCDF_symm_half M y hU (fun e he => by simpa [U] using he)
  have hinc : {e ∈ U | M.likelihood (y+e) ≤ M.likelihood y} ⊆
      {e | ‖e‖ ≤ 1 ∧ M.likelihood (y+e) ≤ M.likelihood y ∧
        ε ≤ holdCDF M x (M.likelihood (y+e))} ∪
      {e | ‖e‖ ≤ 1 ∧ holdCDF M x (M.likelihood (y+e)) < ε} := by
    rintro e ⟨he,h⟩
    rcases le_or_gt ε (holdCDF M x (M.likelihood (y+e))) with hgood|hbad'
    · exact Or.inl ⟨he,h,hgood⟩
    · exact Or.inr ⟨he,hbad'⟩
  have hh := hhalf.trans ((measureReal_mono hinc).trans (measureReal_union_le ..))
  unfold c at hbad ⊢
  linarith only [hbad,hh]

end ParticleReview.Shrinking
