module

public import ParticleRawMatrix
import all ParticleRawMatrix
import Mathlib.Tactic.FinCases

/-! # A common scalar Gaussian for four raw clock observations

The time coordinate changes sign. Survival is relative to the true
mass and retains the actual capped value on a miss. Each signed
difference from the first coordinate has zero Gaussian variance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter
namespace ParticleReview
open AdaptiveRule
variable {d : ℕ} {M : Model d} {κ H b : ℝ}

private theorem clock_linear (hb : b ∈ Ico 0 H)
    {Q : ProbabilityMeasure (LimitPaths H (Fin 5))}
    (h : RawReportLaw M κ (clockReports d hb) Q) (c : Fin 5 → ℝ) :
    let Z := fun w i => normalizer b i * AdaptiveReport.evaluation (clockReports d hb) w i
    let V := rawGaussianVariance M κ b * (∑ i, c i * rawClockSigns i)^2
    0 ≤ V ∧ Q.toMeasure.map (fun w => ∑ i, c i * Z w i) = gaussianReal 0 V.toNNReal := by
  intro Z V
  have he : (∑ i, ∑ j, c i * normalizer b i * (c j * normalizer b j) *
      (clockReports d hb i).rawCov M κ (clockReports d hb j)) = V := by
    unfold V
    rw [sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination c i * c j * clockCov_eq M κ hb i j
  have hg := h.gaussian (fun i => c i * normalizer b i)
  dsimp only at hg
  rw [he] at hg
  simpa only [Z,mul_assoc] using hg

private theorem clock_map (hb : b ∈ Ico 0 H)
    {Q : ProbabilityMeasure (LimitPaths H (Fin 5))}
    (h : RawReportLaw M κ (clockReports d hb) Q) :
    let Z := fun w i => normalizer b i * AdaptiveReport.evaluation (clockReports d hb) w i
    let V := rawGaussianVariance M κ b
    0 ≤ V ∧ Q.toMeasure.map (fun w (i : Fin 4) => Z w i.castSucc) =
      (gaussianReal 0 V.toNNReal).map (fun z : ℝ => fun i : Fin 4 => ![1,1,-1,1] i * z) := by
  intro Z V
  have hm (i) : Measurable (fun w => Z w i) := by
    have hc : Continuous (fun w : LimitPaths H (Fin 5) => w (clockReports d hb i).time i) :=
      (continuous_apply i).comp (continuous_eval_const _)
    exact (hc.measurable.const_mul _).const_mul _
  have h0 : 0 ≤ V ∧ Q.toMeasure.map (fun w => Z w 0) = gaussianReal 0 V.toNNReal := by
    have hz : rawClockSigns 0 = 1 := rfl
    simpa [ite_mul,hz] using clock_linear hb h (fun j => if j = 0 then 1 else 0)
  have ha (i : Fin 5) : ∀ᵐ w ∂Q.toMeasure, Z w i = rawClockSigns i * Z w 0 := by
    have hz : rawClockSigns 0 = 1 := rfl
    have he : Q.toMeasure.map (fun w => Z w i - rawClockSigns i * Z w 0) =
        Measure.dirac 0 := by
      simpa [sub_mul,ite_mul,Finset.sum_sub_distrib,hz] using
        (clock_linear hb h (fun j => (if j = i then 1 else 0) -
          (if j = 0 then rawClockSigns i else 0))).2
    have hh : ∀ᵐ w ∂Q.toMeasure, Z w i - rawClockSigns i * Z w 0 = 0 := by
      refine ae_of_ae_map (μ := Q.toMeasure) (p := fun z => z = (0:ℝ))
        (f := fun w => Z w i - rawClockSigns i * Z w 0)
        ((hm i).sub ((hm 0).const_mul (rawClockSigns i))).aemeasurable ?_
      rw [he]
      simp
    exact hh.mono fun w hw => sub_eq_zero.mp hw
  refine ⟨h0.1,?_⟩
  rw [← h0.2,Measure.map_map (by fun_prop) (hm 0)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr ha] with w hw
  funext i
  have he : rawClockSigns i.castSucc = (![1,1,-1,1] : Fin 4 → ℝ) i := by
    fin_cases i <;> rfl
  exact (hw i.castSucc).trans (congrArg (· * Z w 0) he)

/-- Current and revealed log clocks, capped strict clearance time and
relative survival at the same fixed level, under each algorithm's own law. -/
theorem commonRawClockVector (M : Model d) (hκ : 0 < κ) (hb : b ∈ Ico 0 H) :
    0 ≤ rawGaussianVariance M κ b ∧
    ∀ S : AdaptiveRule M, S = rawRule M κ ∨ S = rawOracleRule M κ →
      TendstoInDistribution
        (fun n ω (i : Fin 4) => Real.sqrt (population n) *
          (S.clockVector H b n ω i.castSucc - ![b,b,b,1] i)) atTop
        (fun z : ℝ => fun i : Fin 4 => ![1,1,-1,1] i * z)
        (runLaw M.toSamplerData) (gaussianReal 0 (rawGaussianVariance M κ b).toNNReal) := by
  obtain ⟨Q,hL,h⟩ := commonRawGaussianReportLaw M hκ (hb.1.trans hb.2.le) (clockReports d hb)
  obtain ⟨hv,he⟩ := clock_map hb hL
  refine ⟨hv,fun S hS => ?_⟩
  let g := fun (y : Fin 5 → ℝ) (i : Fin 4) => normalizer b i.castSucc * y i.castSucc
  have hg : Continuous g := by unfold g; fun_prop
  have hlim := (h S hS).joint.continuous_comp hg
  have hcent (i : Fin 4) : normalizer b i.castSucc *
      (clockReports d hb i.castSucc).centre M = ![b,b,b,1] i := by
    fin_cases i
    · exact one_mul _
    · exact one_mul _
    · exact one_mul _
    · exact inv_mul_cancel₀ (show r b ≠ 0 from (Real.exp_pos _).ne')
  have heq (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin 4) :
      Real.sqrt (population n) * (S.clockVector H b n ω i.castSucc - ![b,b,b,1] i) =
        g (fun j => S.reportValue (clockReports d hb j) n ω) i := by
    rw [S.clockVector_eq hb,← hcent]
    dsimp only [g,AdaptiveRule.reportValue]
    ring
  simp_rw [heq]
  refine ⟨hlim.forall_aemeasurable,by fun_prop,?_⟩
  convert! hlim.tendsto using 2
  exact congrArg nhds (Subtype.ext he.symm)

end ParticleReview
