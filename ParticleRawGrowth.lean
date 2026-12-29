module

public import ParticleRawMoments
public import ParticleRawMatrix
import all ParticleRawMatrix
public import ParticleMatrixRaw

/-! # Iterated growth of the five actual scaled variances

At each level b the population limit uses one fixed cap H(b) > b.
Rarity comes second. Only then may the number of attempts grow. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ : ℝ}

inductive RawMethod
  | empirical
  | oracle

def RawMethod.rule (L : RawMethod) (M : Model d) (κ : ℝ) : AdaptiveRule M :=
  match L with
  | .empirical => rawRule M κ
  | .oracle => rawOracleRule M κ

theorem RawMethod.moments (L : RawMethod) (M : Model d) {κ H : ℝ}
    (hκ : 0 < κ) (hH : 0 ≤ H) : (L.rule M κ).FloorMoments H := by
  cases L
  · exact raw_moments M hκ hH
  · exact rawOracle_floorMoments M hκ hH

def rawClockVariance (L : RawMethod) (κ : ℝ) (i : Fin 5) (H b : ℝ) (n : ℕ) :=
  population n * variance (fun ω => (L.rule M κ).clockVector H b n ω i)
    (runLaw M.toSamplerData n)

def rawClockRatio (L : RawMethod) (H : ℝ → ℝ) (κ : ℝ) (i : Fin 5) (k : ℕ) (b : ℝ) :=
  limUnder atTop (rawClockVariance (scaleAttempts M k) L κ i (H b) b) / b

variable (L : RawMethod)

theorem rawClockVariance_population (hκ : 0 < κ) (i : Fin 5)
    {H b : ℝ} (hb : b ∈ Ico 0 H) :
    Tendsto (rawClockVariance M L κ i H b) atTop (𝓝 (rawGaussianVariance M κ b)) := by
  let S := L.rule M κ
  have hs : S = rawRule M κ ∨ S = rawOracleRule M κ := by
    cases L <;> simp [S,RawMethod.rule]
  have hH := hb.1.trans hb.2.le
  have h := S.rawClockCovariance_of_moments hκ hb hs (L.moments M hκ hH) i i
  have he : rawGaussianVariance M κ b * rawClockSigns i * rawClockSigns i =
      rawGaussianVariance M κ b := by
    fin_cases i <;> norm_num [rawClockSigns]
  rw [he] at h
  obtain ⟨_,hl,hq⟩ := commonRawGaussianReportLaw M hκ hH (AdaptiveRule.clockReports d hb)
  have hi := ((hq S hs).with_moments hl (L.moments M hκ hH)).scale.memLp i
  apply h.congr
  intro n
  have hm : MemLp (fun ω => S.clockVector H b n ω i) 2 (runLaw M.toSamplerData n) := by
    simp only [S.clockVector_eq hb]
    exact (hi n).const_mul _
  rw [covariance_self hm.aestronglyMeasurable.aemeasurable]
  rfl

variable (H : ℝ → ℝ) (hH : ∀ b, 0 ≤ b → b < H b)
include hH

/-- Apply the mixing test at the given attempt count directly to the
population limits of the actual variances. The cap is fixed at each b. -/
theorem rawClockVariance_growth (hκ : 0 < κ) (i : Fin 5) {c C δ ε : ℝ} (hc : 0 < c)
    (hb : MatrixScaleBand (fun u => κ • oracleCov M u) c C)
    (hs : MatrixScaleBounds M c C δ ε) (hmix : (1-ε)^M.T < 1/2) :
    let R := fun b => limUnder atTop (rawClockVariance M L κ i (H b) b) / b
    1 < 1/(1-2*δ^M.T) ∧ 1/(1-2*δ^M.T) ≤ liminf R atTop ∧
      liminf R atTop ≤ limsup R atTop ∧ limsup R atTop ≤ 1/(1-2*(1-ε)^M.T) := by
  intro R
  have he : R =ᶠ[atTop] fun b => rawGaussianVariance M κ b / b := by
    filter_upwards [eventually_ge_atTop 0] with b h
    exact congrArg (· / b) (rawClockVariance_population M L hκ i
      (show b ∈ Ico 0 (H b) from ⟨h,hH b h⟩)).limUnder_eq
  rw [liminf_congr he,limsup_congr he]
  exact rawGaussian_growth M hc hb hs hmix

theorem rawClockRatio_eq (hκ : 0 < κ) (i : Fin 5) (k : ℕ) :
    rawClockRatio M L H κ i k =ᶠ[atTop] rawScaleRatio M κ k := by
  filter_upwards [eventually_ge_atTop 0] with b hb
  unfold rawClockRatio rawScaleRatio
  rw [(rawClockVariance_population (scaleAttempts M k) L hκ i
    (show b ∈ Ico 0 (H b) from ⟨hb,hH b hb⟩)).limUnder_eq]

theorem rawClockRatio_eventually (hκ : 0 < κ) :
    ∃ c C δ ε, 0 < c ∧ c ≤ C ∧ MatrixScaleBand (fun u => κ • oracleCov M u) c C ∧
      MatrixScaleBounds M c C δ ε ∧ ∀ᶠ k : ℕ in atTop, ∀ i : Fin 5,
      let R := rawClockRatio M L H κ i k
      1 < 1/(1-2*δ^(k+1)) ∧
      1/(1-2*δ^(k+1)) ≤ liminf R atTop ∧
      liminf R atTop ≤ limsup R atTop ∧
      limsup R atTop ≤ 1/(1-2*(1-ε)^(k+1)) := by
  obtain ⟨c,C,δ,ε,hc,hcC,hb,hs,he⟩ := rawGaussian_eventually M hκ
  refine ⟨c,C,δ,ε,hc,hcC,hb,hs,?_⟩
  filter_upwards [he] with k hk i R
  have h := rawClockRatio_eq M L H hH hκ i k
  dsimp only [R]
  rw [liminf_congr h,limsup_congr h]
  exact hk

theorem rawClockRatio_ideal (hκ : 0 < κ) (i : Fin 5) :
    Tendsto (fun k => liminf (rawClockRatio M L H κ i k) atTop) atTop (𝓝 1) ∧
    Tendsto (fun k => limsup (rawClockRatio M L H κ i k) atTop) atTop (𝓝 1) := by
  have h k := (rawClockRatio_eq M L H hH hκ i k).symm
  obtain ⟨hl,hu⟩ := rawGaussian_ideal M hκ
  exact ⟨hl.congr (fun k => liminf_congr (h k)),hu.congr (fun k => limsup_congr (h k))⟩

theorem rawClockVariance_large :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ κ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ᶠ b : ℝ in atTop, ∀ i : Fin 5,
        D * Real.exp (γ*b) ≤ limUnder atTop (rawClockVariance M L κ i (H b) b) := by
  obtain ⟨γ,hγ,he⟩ := rawGaussian_large M
  refine ⟨γ,hγ,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with κ hs hκ
  obtain ⟨D,hD,hd⟩ := hs
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop 0] with b hb hb0 i
  rw [(rawClockVariance_population M L hκ i
    (show b ∈ Ico 0 (H b) from ⟨hb0,hH b hb0⟩)).limUnder_eq]
  exact hb

end ParticleReview
