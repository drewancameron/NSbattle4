module

public import ParticleHorizonSubstitution
public import ParticleG3Evidence
import all CompletedEvidenceLLN
import all EvidenceReportedMomentBound
import all EvidenceReportedMoments
import InitialObservationCLT

/-! # Evidence at locally controlled indices on the Gaussian walk

A compact limiting time may be approached by either deterministic
observations or uncapped strict stops. The fourth moment bound uses the
same control as the localization and includes every row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- An observation rule on the original sampler. -/
abbrev EventRule := ∀ n, Noise M.toSamplerData n → ℕ

def evidenceAt (k : EventRule M) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  total M.toSamplerData n ω (k n ω)

def evidenceError (k : EventRule M) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  Real.sqrt (population n) * (evidenceAt M k n ω - M.evidence)

variable {M} {k : EventRule M} {D t : ℝ}

theorem measurable_evidenceAt (hm : ∀ n, Measurable (k n)) (n : ℕ) :
    Measurable (evidenceAt M k n) :=
  measurable_total_randomIndex _ n _ (hm n)

theorem evidenceAt_lln (k : EventRule M) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |evidenceAt M k n ω - M.evidence|})
      atTop (𝓝 0) := by
  let g := PositivePayoff.likelihood M
  have hl := gridTotal_uniform_lln _ (RefreshSchedule.gaussian_reversible M)
    g.measurable g.bounded hε
  have hh := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
  intro n
  dsimp only
  rw [ofReal_measureReal]
  apply measure_mono
  intro ω hω
  refine ⟨k n ω,?_⟩
  change ε ≤ |(RefreshSchedule.gaussian M).total n ω (k n ω) - M.evidence|
  rw [RefreshSchedule.gaussian_total]
  exact hω

theorem evidenceError_grid (k : EventRule M) (n : ℕ) (ω : Noise M.toSamplerData n) :
    totalFluctuation (.gaussian M) n ω ((k n ω:ℝ)/population n) M.likelihood =
      evidenceError M k n ω := by
  simp only [totalFluctuation,totalAt,completed_grid]
  change Real.sqrt (population n) * ((RefreshSchedule.gaussian M).total n ω (k n ω) -
    M.evidence) = _
  rw [RefreshSchedule.gaussian_total]
  rfl

namespace LocalIndex
variable (h : LocalIndex (PositivePayoff.likelihood M) (.gaussian M) t D k)
  (ht : 0 ≤ t) (hd : 0 < D) (hm : ∀ n, Measurable (k n))
include h ht hd hm

private theorem fourth :
    ∃ B : ℝ, ∀ n, MemLp (evidenceError M k n) 4 (runLaw M.toSamplerData n) ∧
      (∫ ω, evidenceError M k n ω ^ 4 ∂runLaw M.toSamplerData n) ≤ B := by
  let g := PositivePayoff.likelihood M
  let S := RefreshSchedule.gaussian M
  let Y := g.control S D (t+1)
  obtain ⟨η,hη,hl⟩ := h 1 one_pos
  obtain ⟨m,hlocal⟩ := eventually_atTop.1 hl
  obtain ⟨K,_,hK⟩ := g.control_moments S (RefreshSchedule.gaussian_reversible M) hd
    (by linarith : 0 ≤ t+1) 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hK
  let c := max 1 η⁻¹
  let A := Real.sqrt (population m)
  have hc : 1 ≤ c := le_max_left ..
  have hc0 := zero_le_one.trans hc
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨(A+c*K)^4,fun n => ?_⟩
  let Z := (fun _ : Noise M.toSamplerData n => A) + c • Y n
  have hz : MemLp Z 4 (runLaw M.toSamplerData n) :=
    (memLp_const A).add ((hK n).1.const_smul c)
  have hdom (ω) : ‖evidenceError M k n ω‖ ≤ Z ω := by
    have hy : 0 ≤ Y n ω := (abs_nonneg _).trans
      (g.total_le_control S hd n ω (⟨0,le_rfl,by linarith⟩ : ClockInterval (t+1)))
    have hx : |evidenceError M k n ω| ≤ Real.sqrt (population n) := by
      rw [evidenceError,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_total_sub_evidence_le_one M n ω _)
    change |evidenceError M k n ω| ≤ A + c * Y n ω
    by_cases hn : m ≤ n
    · apply le_add_of_nonneg_of_le ha
      by_cases he : Y n ω < Real.sqrt (population n) * η
      · let u : ClockInterval (t+1) := ⟨(k n ω : ℝ)/population n,
          by unfold population; positivity,(hlocal n hn ω he).1⟩
        rw [← evidenceError_grid]
        exact (g.total_le_control S hd n ω u).trans (le_mul_of_one_le_left hy hc)
      · refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hy))
        rw [le_inv_mul_iff₀ hη,mul_comm]
        exact le_of_not_gt he
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hc0 hy)
      exact hx.trans (Real.sqrt_le_sqrt (add_le_add (Nat.cast_le.mpr (le_of_not_ge hn)) le_rfl))
  have hX := hz.mono' (((measurable_evidenceAt hm n).sub_const M.evidence).const_mul
    (Real.sqrt (population n))).aestronglyMeasurable (ae_of_all _ hdom)
  have hn : lpNorm (evidenceError M k n) 4 (runLaw M.toSamplerData n) ≤ A+c*K := by
    apply (lpNorm_mono_real hz hdom).trans
    apply (lpNorm_add_le (memLp_const A) (by norm_num)).trans
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc0]
    exact add_le_add (by simp [Real.norm_of_nonneg ha]) (mul_le_mul_of_nonneg_left (hK n).2 hc0)
  have hp := integral_nonneg_pow_bound (p := 4) (by decide) (fun ω => norm_nonneg
    (evidenceError M k n ω)) hX.norm ((lpNorm_norm hX.aestronglyMeasurable _).le.trans hn)
  exact ⟨hX,by simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hp.2⟩

/-- The deterministic time determines the limiting variance, even when
the actual event is selected on the same run. -/
theorem evidence :
    let v := evidenceAsymptoticVariance M t
    TendstoInDistribution (evidenceError M k) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 v.toNNReal) ∧
    Tendsto (fun n => ∫ ω, evidenceError M k n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (evidenceAt M k n) (runLaw M.toSamplerData n))
      atTop (𝓝 v) := by
  intro v
  have hv := limitCov_evidence_pos M (scalarEvidenceTests M) ht
  rw [limitCov_evidence_diagonal M _ ht] at hv
  have hg := completedEvidence_terminal_clt M (scalarEvidenceTests M) ht
  rw [limitCov_evidence_diagonal M _ ht] at hg
  have hl : TendstoInDistribution (evidenceError M k) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 v.toNNReal) := by
    apply tendstoInDistribution_of_row_perturbation hg
      (fun n => ((measurable_evidenceAt hm n).sub_const _).const_mul _)
      (fun n => ((measurable_total _ n _).sub_const _).const_mul _)
    have hs := h.substitution (RefreshSchedule.gaussian_reversible M) ht hd hm
      (PositivePayoff.likelihood M).measurable (PositivePayoff.likelihood M).bounded
    have he (n) (ω : Noise M.toSamplerData n) :
        totalFluctuation (.gaussian M) n ω t M.likelihood =
        Real.sqrt (population n) * (total M.toSamplerData n ω (completed n t) - M.evidence) := by
      rw [← RefreshSchedule.gaussian_total]
      rfl
    intro ε hε
    simp only [Real.norm_eq_abs]
    simpa only [he,PositivePayoff.likelihood,evidenceError_grid,evidenceError] using hs.prob ε hε
  obtain ⟨_,hB⟩ := h.fourth ht hd hm
  obtain ⟨hb,hv'⟩ := gaussian_moments_of_fourth_bound hl hB
  refine ⟨hl,hb,?_⟩
  have hn (n) : 0 ≤ population n := by unfold population; positivity
  unfold evidenceError at hv'
  simpa only [evidenceError,variance_const_mul,
    variance_sub_const (measurable_evidenceAt hm _).aestronglyMeasurable,
    Real.sq_sqrt (hn _),Real.coe_toNNReal _ hv.le,v] using hv'

end LocalIndex
end ParticleReview.Shrinking
