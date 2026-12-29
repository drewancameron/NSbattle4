module

public import ParticleFloorTransfer
public import ParticleMatrixVariance
public import ParticleAdaptiveHitScale
import Mathlib.Tactic.FinCases

/-! # The five scaled covariances at a fixed level

In order, the observations are the current and revealed log clocks,
the capped clearance time, relative survival and the historical record
on the strict unit cut. Only the clearance time has a negative sign. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {κ H b : ℝ}

def rawClockSigns : Fin 5 → ℝ := ![1,1,-1,1,1]

namespace AdaptiveRule

def clockVector (S : AdaptiveRule M) (H b : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : Fin 5 → ℝ :=
  ![-Real.log (S.cutoffAt .current n ω b),
    -Real.log (S.cutoffAt .revealed n ω b),
    S.hitTime H b n ω,
    S.survival H b n ω / r b,
    S.recordAt n ω b (cutTest M (r b) (fun _ => 1))]

private def clockReports (d : ℕ) (hb : b ∈ Ico 0 H) : Fin 5 → AdaptiveReport d H :=
  let t : ClockInterval H := ⟨b,hb.1,hb.2.le⟩
  ![.physical t (.logClock .current), .physical t (.logClock .revealed),
    .threshold b hb (fun _ => 1) measurable_const ⟨1,fun _ => abs_one.le⟩ 0,
    .threshold b hb (fun _ => 1) measurable_const ⟨1,fun _ => abs_one.le⟩ 1,
    .physical t (.recordCut (.unitCut d))]

private def normalizer (b : ℝ) : Fin 5 → ℝ := ![1,1,1,(r b)⁻¹,1]

private theorem clockVector_eq (S : AdaptiveRule M) (hb : b ∈ Ico 0 H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin 5) :
    S.clockVector H b n ω i =
      normalizer b i * S.reportStatistic (clockReports d hb i) n ω := by
  fin_cases i
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact div_eq_inv_mul _ _
  · exact (one_mul _).symm

private theorem clockCov_eq (M : Model d) (κ : ℝ) (hb : b ∈ Ico 0 H) (i j : Fin 5) :
    normalizer b i * (normalizer b j *
      (clockReports d hb i).rawCov M κ (clockReports d hb j)) =
      rawGaussianVariance M κ b * rawClockSigns i * rawClockSigns j := by
  let F := clockReports d hb
  have he (l) : ((F l).time : ℝ) = b := by fin_cases l <;> rfl
  have hf (l) : ((F l).test M).basis = RecordCutTest.unitCut d := by fin_cases l <;> rfl
  have hw (l) : ((F l).test M).weight b = 1 := by fin_cases l <;> rfl
  have hr : 0 < r b := Real.exp_pos _
  have hs (l) : normalizer b l * (F l).coeff = rawClockSigns l := by
    fin_cases l
    · exact one_mul _
    · exact one_mul _
    · exact one_mul _
    · exact inv_mul_cancel₀ hr.ne'
    · exact one_mul _
  change normalizer b i * (normalizer b j * (F i).rawCov M κ (F j)) = _
  rw [AdaptiveReport.rawCov,rawPhysicalCov,he,he,hf,hf,hw,hw,← hs,← hs]
  change _ * (_ * (_ * _ * (1 * 1 * rawGaussianVariance M κ b))) = _
  ring

/-- All 25 entries use actual row covariances at the same fixed level.
The theorems below assume 0 ≤ b < H. -/
def RawClockCovariance (S : AdaptiveRule M) (κ H b : ℝ) : Prop :=
  ∀ i j, Tendsto (fun n => population n *
    covariance (fun ω => S.clockVector H b n ω i) (fun ω => S.clockVector H b n ω j)
      (runLaw M.toSamplerData n)) atTop
        (𝓝 (rawGaussianVariance M κ b * rawClockSigns i * rawClockSigns j))

theorem rawClockCovariance_of_moments (S : AdaptiveRule M) (hκ : 0 < κ)
    (hb : b ∈ Ico 0 H) (hS : S = rawRule M κ ∨ S = rawOracleRule M κ)
    (hm : S.FloorMoments H) : S.RawClockCovariance κ H b := by
  obtain ⟨Q,hL,h⟩ := commonRawGaussianReportLaw M hκ (hb.1.trans hb.2.le) (clockReports d hb)
  have hs := ((h S hS).with_moments hL hm).scale
  intro i j
  rw [← clockCov_eq M κ hb i j]
  apply ((hs.covariance i j).const_mul (normalizer b j) |>.const_mul (normalizer b i)).congr
  intro n
  simp only [clockVector_eq S hb,covariance_const_mul_left,covariance_const_mul_right]
  ring

end AdaptiveRule

theorem rawOracle_clockCovariance (M : Model d) (hκ : 0 < κ) (hb : b ∈ Ico 0 H) :
    (rawOracleRule M κ).RawClockCovariance κ H b :=
  AdaptiveRule.rawClockCovariance_of_moments _ hκ hb (.inr rfl)
    (rawOracle_floorMoments M hκ (hb.1.trans hb.2.le))

theorem raw_clockCovariance_of_moments (M : Model d) (hκ : 0 < κ) (hb : b ∈ Ico 0 H)
    (hm : (rawRule M κ).FloorMoments H) :
    (rawRule M κ).RawClockCovariance κ H b :=
  AdaptiveRule.rawClockCovariance_of_moments _ hκ hb (.inl rfl) hm

end ParticleReview
