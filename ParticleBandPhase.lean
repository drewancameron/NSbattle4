module

public import ParticleBandPhaseCost
public import ParticleBandPhaseLimit
public import ParticleBandProjectionSource
public import ParticleBandProjectionError
import ParticleLateUniform

/-! # Gaussian projection of strict cuts and completed evidence on a fixed prefix

The initial product and every innovation use the same sampler row as
the evidence. Both contributions are centred before taking the limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {x : Point d} (u w : Fin m → ℝ) {a : ℕ → ℝ}

theorem band_projected_phase (hx : M.V x = 0) (J : ℕ) (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1)
    (hp : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) (s : ℝ) :
    ∃ T : PhaseTest M.toSamplerData J,
      (∀ n ω, T.value n (completed n J) ω =
        Complex.exp ((s * bandProjectedSource M x u w (a n) J n ω : ℝ) * Complex.I)) ∧
      Tendsto T.centre atTop (𝓝 (exp (-(s^2/2)*(bandVariance M x J * bandProjectedVar u w)) : ℂ)) := by
  let D := M.toSamplerData
  let c := s * -bandResponse M x 0
  let F n := bandPhaseFactor M u w (a n) c n
  let P n (ω : Noise D n) := ∏ j : Label n, F n (ω.1 j)
  let X n := bandProjectedBirth M u w (a n) n
  let t n := bandPhaseAngle M x s (a n) n
  let b n := bandPhaseProxy u w (a n) n
  let e n := ∑ k ∈ Finset.range (completed n J), -(t n k ^ 2 / 2) * b n k
  have hP n : Measurable[completedFiltration D n 0] (P n) := by
    have hm : Measurable[completedFiltration D n 0] (fun ω : Noise D n => ω.1) :=
      (comap_measurable (completedHistory D n 0)).fst
    exact Finset.measurable_prod _ fun j _ =>
      (bandPhaseFactor_measurable M u w _ _ _).comp ((measurable_pi_apply j).comp hm)
  have bP n (ω : Noise D n) : ‖P n ω‖ ≤ 1 := by
    simp only [P,norm_prod,F,bandPhaseFactor_norm,Finset.prod_const_one,le_refl]
  have hX n := bandProjectedBirth_measurable M u w (a n) n
  have hv := bandProjectedVar_nonneg u w hu
  have hJ : 0 < r J := exp_pos _
  have hb n k : 0 ≤ b n k := mul_nonneg hv (div_nonneg (hp n).le (exp_nonneg _))
  have hbt n i (hi : i < completed n J) : b n i ≤ bandProjectedVar u w / r J * a n := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hp n).le hJ
      ((remainingWeight_integer n J).symm.le.trans (Small.weight_anti n hi.le))) hv
  have ht n i : |t n i| ≤ |s| / sqrt (population n * a n) := by
    unfold t
    rw [bandPhaseAngle,
      abs_div,abs_mul,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (bandCoeff_bound ..)) (sqrt_nonneg _)
  have hcost := band_phase_cost D J ha hs P hP bP X hX
    (show 0 ≤ 2 * ∑ i, |w i| by positivity)
    (fun n => bandProjectedBirth_bound M u w (a n) n)
    (fun n => bandProjectedBirth_zero M u w (a n) n)
    t b (abs_nonneg s) (div_nonneg hv hJ.le) ht hb hbt
    (band_projected_error M u w hx J hu ha hs) (band_projected_abs M u w hx J hu ha hs)
  let T : PhaseTest D J := {
    value n := bandPhasePath D n (completed n J) (P n) (X n) (t n) (b n)
    adapted n := bandPhasePath_adapted (hP n) (hX n)
    bound n := bandPhasePath_bound (bP n) (hb n)
    drift := hcost.1
    variation := hcost.2
    factor := F
    measurable n := bandPhaseFactor_measurable M u w (a n) c n
    contract n := bandPhaseFactor_norm_le M u w (a n) c n
    small := bandPhaseFactor_deviation_tendsto M u w hu ha hs c
    coeff n := exp (e n)
    coeff_le n := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hb n i)
    initial n ω := (bandPhasePath_initial ω).trans (mul_comm ..) }
  refine ⟨T,fun n ω => (bandPhasePath_final ω).trans (band_phase_source M x u w hu (hp n) s J n ω),?_⟩
  have he := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (continuous_exp.continuousAt.tendsto.comp (band_phase_proxy_limit M x u w hp J s))).mul
      (bandPhaseFactor_power_tendsto M u w hu ha hs c)
  rw [← Complex.ofReal_mul,← exp_add,
    show -(s^2/2)*(bandVariance M x J - (bandResponse M x 0)^2)*bandProjectedVar u w +
      -(c^2/2)*bandProjectedVar u w = -(s^2/2)*(bandVariance M x J * bandProjectedVar u w)
      by unfold c; ring] at he
  exact he

theorem band_projected_prefix (hx : M.V x = 0) (J : ℕ) (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1)
    (hp : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) (b : ℝ) :
    let V := bandVariance M x J * bandProjectedVar u w +
      b^2 * scheduledTotalVariance (.gaussian M) J M.likelihood
    0 ≤ V ∧ TendstoInDistribution (fun n ω => bandProjectedSource M x u w (a n) J n ω + b *
      (sqrt (population n) * (totalAt (.gaussian M) J M.likelihood n ω - M.evidence)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) :=
  band_phase_limit M J (fun n => bandProjectedSource_measurable M x u w (a n) J n)
    (mul_nonneg (bandVariance_pos M x J).le (bandProjectedVar_nonneg u w hu))
    (band_projected_phase M u w hx J hu hp ha hs) b

end ParticleReview.Shrinking
