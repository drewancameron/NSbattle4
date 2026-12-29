module

public import ParticleOccupancyStopTimeGap
import all ParticleLateStopSlow
import InitialObservationCLT

/-! # Uncorrected physical time below one population mesh width

At the critical dimension, retaining the fitted standard error for the
evidence gives a standard normal time pivot. Above that dimension the
endpoint power error tends to zero. The only extra stochastic input
here is the vanishing of population times the physical cutoff. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem submesh_time_scaled (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hgap : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ sqrt (population n) * |t n - firstHitTime M (δ n) n ω -
        (log (normalizedRemainder M δ n ω) - log M.evidence)|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => sqrt (population n) * M.evidence *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M).toNNReal) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have h := normalizedRemainder_approx M hδ (mesh_tolerance_zero hρ)
  apply tendstoInDistribution_of_row_perturbation (stop_log_clt M h.1 h.evidence_lln h.evidence.1)
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    (fun n => ((Real.measurable_log.comp (h.1 n)).sub_const _).const_mul _)
  intro ε hε
  have hg := hgap _ (div_pos hε hz)
  have he (u x y : ℝ) : ‖sqrt u * M.evidence * x - sqrt u * M.evidence * y‖ =
      sqrt u * |x-y| * M.evidence := by
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_mul,abs_of_pos hz,
      abs_of_nonneg (sqrt_nonneg _),mul_right_comm]
  simpa only [he,div_le_iff₀ hz] using hg

/-- Both versions use deterministic crossing minus physical time. The
standard error and the reported total use the same first strict hit. -/
theorem submesh_time_clt_of_gap (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hgap : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ sqrt (population n) * |t n - firstHitTime M (δ n) n ω -
        (log (normalizedRemainder M δ n ω) - log M.evidence)|}) atTop (𝓝 0)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro D K
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hclt := submesh_time_scaled M hδ hρ hgap
  constructor
  · have h := hclt.continuous_comp (g := fun x : ℝ => x / M.evidence) (by fun_prop)
    have h' : TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
        atTop (fun x => x / M.evidence) (runLaw M.toSamplerData)
        (gaussianReal 0 (lateVariance M).toNNReal) := by
      apply h.congr
      · intro n
        apply ae_of_all
        intro ω
        dsimp [D]
        field_simp
      · exact EventuallyEq.rfl
    refine ⟨h'.forall_aemeasurable,aemeasurable_id,?_⟩
    convert! h'.tendsto using 2
    have hs : NNReal.mk (M.evidence ^ 2) (sq_nonneg _) = (M.evidence ^ 2).toNNReal :=
      Subtype.ext (by simp [Real.toNNReal_of_nonneg (sq_nonneg _)])
    simp [gaussianReal_map_div_const,hs,Real.toNNReal_div' (sq_nonneg _)]
  let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
  have hk (n) : Measurable (K n) := measurable_stopIndex ..
  have hmV (n) : Measurable (V n) :=
    measurable_g3TotalCov_at_index (.gaussian M) (EvidenceBounds.likelihood M).meas
      (EvidenceBounds.likelihood M).meas n (hk n)
  have hp := studentized_gaussian_rows (lateVariance_pos M) hclt hmV
    (g3EvidenceVariance_late M (gaussian_late_stop M hδ (mesh_tolerance_zero hρ)))
  have hs := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * (p.2 / M.evidence))
    (by fun_prop) hp (measurable_evidenceAt hk) (evidenceAt_lln K)
  apply hs.congr
  · intro n
    apply ae_of_all
    intro ω
    have hy : stoppedTotal M (hδ n) n ω = evidenceAt M K n ω :=
      Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
        (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
    dsimp only
    rw [hy,g3EvidenceSE,div_div_eq_mul_div]
    change sqrt (population n) * M.evidence * D n ω / sqrt (V n ω) *
      (evidenceAt M K n ω / M.evidence) = _ / sqrt (V n ω)
    field_simp [hz.ne']
  · apply ae_of_all
    intro ω
    simp [hz.ne']

theorem submesh_time_clt_of_cutoff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hcut : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0))
    (hdim : (d:ℝ) ≤ 4 * M.b) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => sqrt (population n) * D n ω)
      atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (lateVariance M / M.evidence ^ 2).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 ≤ peakExponent M := (le_div_iff₀ hd).mpr (by linarith only [hdim])
  apply submesh_time_clt_of_gap M hδ hρ
  simpa only [← Real.sqrt_eq_rpow] using
    submesh_time_gap_of_cutoff M hδ hρ ht hcut (by norm_num) hp

theorem submesh_time_vanish_of_cutoff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hcut : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0))
    (hdim : 4 * M.b < (d:ℝ)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ (population n)^(peakExponent M) * |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0) := by
  let p := peakExponent M
  have hp : 0 < p := peakExponent_pos M
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp' : p < 1/2 := (div_lt_iff₀ hd).mpr (by linarith only [hdim])
  let w := fun n => (population n)^(-(1/2-p))
  have hw (n) : 0 < w n := by unfold w population; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hl : Tendsto w atTop (𝓝 0) := (tendsto_rpow_neg_atTop (sub_pos.mpr hp')).comp hN
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hb : 0 < min 1 (ε/2) * M.evidence / 2 := by positivity
  have hu := (submesh_time_gap_of_cutoff M hδ hρ ht hcut hp le_rfl _ (half_pos hε)).add
    (weighted_remainder M hw hl hδ hb)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR : 1 ≤ (population n)^p := Real.one_le_rpow hn hp.le
  have hs : w n * sqrt (population n) = (population n)^p := by
    unfold w
    rw [Real.sqrt_eq_rpow,← Real.rpow_add (zero_lt_one.trans_le hn),neg_sub,sub_add_cancel]
  let T := t n - firstHitTime M (δ n) n ω
  let L := log (normalizedRemainder M δ n ω) - log M.evidence
  by_contra hbad
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at hbad
  have hx := hbad.2
  rw [← mul_assoc,hs] at hx
  have hy := scaled_log hz hR (half_pos hε) hx
  have ht' := mul_le_mul_of_nonneg_left (abs_sub_le T L 0) (zero_le_one.trans hR)
  rw [sub_zero,sub_zero,mul_add] at ht'
  exact (ht'.trans_lt ((add_lt_add hbad.1 hy).trans_eq (add_halves ε))).not_ge hω

end ParticleReview.Shrinking
