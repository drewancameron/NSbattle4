module

public import ParticleEvidenceIntegral

/-! # G5.55–59. Two descriptions of scheduled evidence covariance

Apply the exact-width comparison first against a fixed physical report.
Fubini and the almost-everywhere live trim comparison identify one
projected slot. Applying the result twice gives the nested covariance of
RefreshConclusion, including initialization in the response formula.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling Set
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def evidenceReport (M : Model d) (hH : 0 ≤ H) : Report d H :=
  Report.total ⟨H,hH,le_rfl⟩ M.likelihood M.toSamplerData.likelihood_measurable
    ⟨1,(PositivePayoff.likelihood M).bounded⟩

/-- Mesh error in an uncentred mixed second moment of scaled reports.
The summand is estimated before integration, on every noise stream. -/
theorem evidenceCross_error (hrev : S.Reversible) (q : Report d H) (hH : 0 ≤ H) :
    ∃ K : ℝ, ∀ n,
      dist (r H * (∫ ω, reportValue S q n ω * S.centeredRecord n ω H M.likelihood
          ∂runLaw M.toSamplerData n) +
        ∫ s in Ioo 0 H, ∫ ω, evidenceCross S q n s ω ∂runLaw M.toSamplerData n)
        (∫ ω, reportValue S q n ω * reportValue S (evidenceReport M hH) n ω
          ∂runLaw M.toSamplerData n) ≤ K * (3*1/Real.sqrt (population n)) := by
  obtain ⟨K,hK⟩ := reportValue_moments S hrev q 1 (by decide)
  norm_num only [Nat.cast_one] at hK
  refine ⟨K,fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let Y := reportValue S q n
  let X := fun ω => S.centeredRecord n ω H M.likelihood
  let Z := reportValue S (evidenceReport M hH) n
  let E := evidenceCross S q n
  have hf : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have bf : ∀ x, |M.likelihood x| ≤ 1 := (PositivePayoff.likelihood M).bounded
  have hy : MemLp Y 2 μ := reportValue_memLp_two S hrev q n
  have hx : MemLp X 2 μ := reportValue_memLp_two S hrev
    (.record ⟨H,hH,le_rfl⟩ M.likelihood hf ⟨1,bf⟩) n
  have hz : MemLp Z 2 μ := reportValue_memLp_two S hrev _ n
  have hE := integrable_evidenceCross S hrev q hH n
  have hi : Integrable (fun ω => r H * (Y ω * X ω)) μ :=
    (hy.integrable_mul hx).const_mul _
  have hj : Integrable (fun ω => ∫ s in Ioo 0 H, E s ω) μ := hE.integral_prod_right
  have hk : Integrable (fun ω => Y ω * Z ω) μ := hy.integrable_mul hz
  rw [integral_integral_swap hE,← integral_const_mul,dist_eq_norm,← integral_add' hi hj,
    ← integral_sub (hi.add hj) hk]
  let c := 3*1/Real.sqrt (population n)
  have hd (ω) : ‖r H * (Y ω * X ω) + (∫ s in Ioo 0 H, E s ω) - Y ω * Z ω‖ ≤ ‖Y ω‖ * c := by
    have h := (marked_completed_projection S n ω hf bf hH).2
    rw [intervalIntegral.integral_of_le hH,← restrict_Ioo_eq_restrict_Ioc] at h
    let A := fun s => r s * (S.centeredRecord n ω s M.likelihood -
      markedLiveFluctuation S n ω s M.likelihood)
    change ‖r H * (Y ω * X ω) + (∫ s in Ioo 0 H, Y ω * A s) - Y ω * Z ω‖ ≤ _
    rw [integral_const_mul,mul_left_comm (r H),← mul_add,← mul_sub,norm_mul,
      norm_sub_rev (r H * X ω + _),Real.norm_eq_abs (Z ω - _)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  apply (norm_integral_le_of_norm_le ((hy.integrable (by norm_num)).norm.mul_const c)
    (ae_of_all _ hd)).trans
  rw [integral_mul_const,← lpNorm_one_eq_integral_norm hy.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_right (hK n).2 (by positivity)

/-- The right slot of a general report entry projected onto exact evidence. -/
theorem reportEntry_evidence (hrev : S.Reversible) (q : Report d H)
    (F : RefreshTests M S.moves m l) (hH : 0 ≤ H) :
    reportEntry S q (evidenceReport M hH) =
      refreshProjectField M S.moves F (reportField S q) H .evidence := by
  have h := ((reportField_limit S hrev q (show H ∈ Icc 0 H from ⟨hH,le_rfl⟩)
    M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded).const_mul (r H)).add
      (integral_evidenceCross_limit S hrev q hH)
  apply tendsto_nhds_unique (reportValue_second_moment S hrev q (evidenceReport M hH))
  apply h.congr_dist
  obtain ⟨K,hK⟩ := evidenceCross_error S hrev q hH
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hk := ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop (3*1)).const_mul K
  rw [mul_zero] at hk
  exact squeeze_zero (fun _ => dist_nonneg) hK hk

/-- G5.59 for a schedule. The two slots have the same terminal time. -/
theorem scheduledTotalVariance_eq (hrev : S.Reversible) (F : RefreshTests M S.moves m l)
    (hH : 0 ≤ H) :
    scheduledTotalVariance S H M.likelihood =
      refreshLimitCov M S.moves F H .evidence H .evidence := by
  let E := evidenceReport M hH
  let K := fun s f => refreshProjectField M S.moves F (refreshXiCov M S.moves s f) H .evidence
  have he (s : ℝ) (hs : s ∈ Icc 0 H) (f : Point d → ℝ)
      (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
      reportField S E s f = K s f := by
    let R := Report.record (⟨s,hs⟩ : ClockInterval H) f hf ⟨1,bf⟩
    change reportEntry S E R = _
    rw [reportEntry_comm,reportEntry_evidence S hrev R F hH]
    rfl
  have hl (s : ℝ) (hs : s ∈ Icc 0 H) := he s hs M.likelihood
    M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded
  change reportEntry S E E = refreshProjectField M S.moves F K H .evidence
  rw [reportEntry_evidence S hrev E F hH,refreshProjectField,refreshProjectField,hl H ⟨hH,le_rfl⟩]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨ha,ba⟩ := movingCut_test_bound M M.toSamplerData.likelihood_measurable
    (PositivePayoff.likelihood M).bounded (r s)
  obtain ⟨hu,bu⟩ := movingCut_test_bound M (measurable_const (a := (1:ℝ)))
    (fun _ => abs_one.le) (r s)
  simp only [evidenceIntegrand,liveProjection,hs.1.ne',ite_false,hl s hs',
    he s hs' (cutTest M (r s) M.likelihood) ha ba,he s hs' _ hu bu]

/-- The complete stopped-evidence clause of RefreshConclusion for every
fixed prior-reversible schedule and every horizon, including zero. -/
theorem scheduledStoppedEvidenceCLT (hrev : S.Reversible) (F : RefreshTests M S.moves m l)
    (H : ℝ) : S.StoppedEvidenceCLT F H := by
  intro δ hδ
  obtain ⟨t,ht,heq,hu⟩ := exists_unique_evidenceCrossing M hδ
  refine ⟨t,ht,heq,hu,fun n => (S.measurable_stopIndex n hδ).aemeasurable,
    fun n ω => S.stopExists_of_pos n ω hδ,fun _ => ?_⟩
  obtain ⟨hl,hc,_⟩ := scheduledStoppedEvidence S hrev hδ ht heq
  rw [scheduledTotalVariance_eq S hrev F ht.le] at hc
  exact ⟨hl,hc⟩

end ParticleReview
