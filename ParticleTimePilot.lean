module

public import ParticleOccupancyAnnulus
public import ParticleTimeTravelCountPoint
public import ParticleMeshHitResult
import CutoffDynamics
import StoppingMeasurability

/-! # A pilot fitted to the minimum recorded live likelihood

The pilot uses the original stream and only the index and the live
minimum at a tolerance at least as large as the target tolerance. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- The pilot hit occurs no later than the target hit, even on early rows. -/
def timePilotTolerance (δ : ℕ → ℝ) (n : ℕ) := max (δ n) (1 / sqrt (population n))

/-- Estimate the peak coefficient using the earlier live minimum and index. -/
def timePilot (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let j := stopIndex M.toSamplerData n ω (timePilotTolerance δ n)
  (1 - timeTravelMin M n ω j) / (remainingWeight n j) ^ (peakExponent M)

theorem timePilot_stop_le (hδ : ∀ n, 0 < δ n) (n : ℕ) (ω : Noise M.toSamplerData n) :
    stopIndex M.toSamplerData n ω (timePilotTolerance δ n) ≤
      stopIndex M.toSamplerData n ω (δ n) :=
  stopIndex_antitone M n ω (hδ n) (le_max_left _ _)

theorem timePilot_scale (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    (∀ n, 0 < timePilotTolerance δ n) ∧ Tendsto (timePilotTolerance δ) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * timePilotTolerance δ n) atTop atTop := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hs := tendsto_sqrt_atTop.comp hN
  refine ⟨fun n => (hδ n).trans_le (le_max_left ..),?_,?_⟩
  · have h := hd.max (hs.const_div_atTop 1)
    rw [max_self] at h
    exact h
  · refine tendsto_atTop_mono (fun n => ?_) hs
    have hn : 0 < population n := by unfold population; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hn.le)
    rw [mul_one_div,le_div_iff₀ (sqrt_pos.mpr hn),Function.comp_apply,mul_self_sqrt hn.le]

/-- Attainment in the finite cloud and order reversal identify the
observable minimum with the likelihood at the maximum rank. -/
theorem timeTravelMin_eq_likelihoodMass (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    timeTravelMin M n ω j = M.likelihoodMass (currentMass M n ω j) := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => M.mass (live M.toSamplerData n ω j a))
  rw [currentMass,he,M.likelihoodMass_mass]
  refine le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ ?_)
  exact fun a _ => le_of_not_gt fun h => ((M.likelihood_lt_iff_mass_lt _ _).mp h).not_ge
    ((mass_live_le_currentMass M n ω j a).trans_eq he)

theorem measurable_timePilot (δ : ℕ → ℝ) (n : ℕ) : Measurable (timePilot M δ n) := by
  have hj := measurable_stopIndex M.toSamplerData n (timePilotTolerance δ n)
  have hm := (measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => timeTravelMin M n z.1 z.2)
    (fun j => (measurable_timeTravelMin M n j).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl)).comp (measurable_id.prodMk hj)
  exact (hm.const_sub 1).div ((measurable_of_countable
    (fun j => (remainingWeight n j) ^ (peakExponent M))).comp hj)

end ParticleReview.Shrinking
