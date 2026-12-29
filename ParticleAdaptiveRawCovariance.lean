module

public import ParticleAdaptiveRawBand
public import ParticleAdaptiveReport
import all ParticleAdaptiveBackward

/-! # Target A. The limiting covariance without clipping

Use κ times the constrained prior covariance at each integration time
in G2T.31–33. Each ordered product retains the full generator, including
the physical shell trace on the input. The covariance combines the initial
sample and innovations through the earlier endpoint, as in G2T.39–40. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {H : ℝ}

section
variable (M : Model d) (κ : ℝ)

def rawBackward (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k : ℕ, ∫ u in timeSimplex k s t,
    scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x

def rawXiCov (t : ℝ) (f : Point d → ℝ) (v : ℝ) (g : Point d → ℝ) : ℝ :=
  testCov (fun h => ∫ x, h x ∂M.prior) (rawBackward M κ 0 t f) (rawBackward M κ 0 v g) +
  ∫ s in Ioo 0 (min t v),
    testCov (fluidLiveMean M s) (rawBackward M κ s t f) (rawBackward M κ s v g)

def rawPhysicalCov (s : ℝ) (f : PhysicalTest d) (t : ℝ) (g : PhysicalTest d) : ℝ :=
  f.weight s * g.weight t * rawXiCov M κ s (f.basis.test M s) t (g.basis.test M t)

def AdaptiveReport.rawCov (q q' : AdaptiveReport d H) : ℝ :=
  q.coeff * q'.coeff * rawPhysicalCov M κ q.time (q.test M) q'.time (q'.test M)

end

namespace RawBand
variable {M : Model d} {κ c C : ℝ} (h : RawBand M κ H c C)
include h

/-- Every simplex coordinate lies in the horizon, so replacing the
covariance commutes with each ordered product and its integral. -/
theorem oracleBackward_eq {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ H) (f : Point d → ℝ) :
    oracleBackward M c C κ s t f = rawBackward M κ s t f := by
  funext x
  apply tsum_congr
  intro k
  rw [oracleBackwardTerm_eq_integral]
  apply setIntegral_congr_fun (measurableSet_timeSimplex k s t)
  intro u hu
  have he (i : Fin k) : oracleGenerator M c C κ (u i) =
      refreshBackwardGenerator M (gaussianSchedule M (κ • oracleCov M (u i))).moves (u i) := by
    unfold oracleGenerator
    rw [h.oracleFit_eq ⟨hs.trans (hu.2 i).1.le,(hu.2 i).2.le.trans ht⟩]
  simp only [oracleOrderedResponse,scaleOrderedResponse,he]

theorem oracleXiCov_eq {t v : ℝ} (ht : t ∈ Icc 0 H) (hv : v ∈ Icc 0 H)
    (f g : Point d → ℝ) : oracleXiCov M c C κ t f v g = rawXiCov M κ t f v g := by
  unfold oracleXiCov rawXiCov
  rw [h.oracleBackward_eq le_rfl ht.2 f,h.oracleBackward_eq le_rfl hv.2 g]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [h.oracleBackward_eq hs.1.le ht.2 f,h.oracleBackward_eq hs.1.le hv.2 g]

theorem physicalCov_eq {s t : ℝ} (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H)
    (f g : PhysicalTest d) :
    physicalCov M c C κ s f t g = rawPhysicalCov M κ s f t g := by
  rw [physicalCov,rawPhysicalCov,h.oracleXiCov_eq hs ht]

theorem reportCov_eq (q q' : AdaptiveReport d H) :
    AdaptiveReport.cov M c C κ q q' = AdaptiveReport.rawCov M κ q q' := by
  rw [AdaptiveReport.cov,AdaptiveReport.rawCov,h.physicalCov_eq q.time.2 q'.time.2]

end RawBand
end ParticleReview
