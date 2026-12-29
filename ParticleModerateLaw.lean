module

public import ParticleModerateBackward
public import ParticleModerateDrift
public import ParticleModerateBracketRate
public import ParticleModerateHitCount
public import ParticleModerateHitLog

/-! # Moderate deviations of the strict first clearance count

The statistic in MDP is on the central-limit scale. At speed h² its
ratio to h has rate x²/(2V). The original Gaussian row uses neither
independent deletion draws nor a no-ties assumption.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} (M : Model d) {h : ℕ → ℝ} {b H t : ℝ}

/-- A deterministic-time historical record, for any bounded Borel mark
with positive limiting variance. -/
theorem record_mdp (hh : Scale h) (ht : 0 ≤ t)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hv : 0 < xiCov M t f t f) :
    MDP (runLaw M.toSamplerData) h (fun n ω => centeredRecord M n ω t f)
      (xiCov M t f t f) := by
  obtain ⟨hx,hm⟩ := backward_mgf M hh ht f hf bf
  exact (hm.mdp hh hv hx).congr hh (record_equivalent M hh ht hf bf.choose_spec)

def clearanceVariance (b : ℝ) :=
  xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1))

theorem cut_mdp (hh : Scale h) (hb : 0 < b) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => centeredRecord M n ω b (cutTest M (r b) (fun _ => 1)))
      (clearanceVariance M b) := by
  obtain ⟨hf,bf⟩ := hit_mark M b
  exact record_mdp M hh hb.le _ hf ⟨1,bf⟩ (hit_variance_pos M hb)

/-- The first strict uncapped count. Zero on non-clearance is harmless
by hit_nonclearance_negligible. The search includes the initial cloud. -/
theorem firstStrictCount_mdp (hh : Scale h) (hb : 0 < b) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => ((firstStrictCount M b n ω : ℝ) - population n * b) / sqrt (population n))
      (clearanceVariance M b) :=
  firstStrictCount_mdp_of_record M hh hb.le (cut_mdp M hh hb)

/-- Using the actual capped report gives the same principle. -/
theorem cappedCount_mdp (hh : Scale h) (hb : 0 < b) (hH : b < H) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => ((hit (.gaussian M) H b n ω : ℝ) - population n * b) / sqrt (population n))
      (clearanceVariance M b) :=
  cappedCount_mdp_of_record M hh hb.le hH (cut_mdp M hh hb)

/-- The same principle for any real-valued convention off the event of clearance. -/
theorem clearanceTime_mdp (hh : Scale h) (hb : 0 < b)
    (T : ∀ n, Noise M.toSamplerData n → ℝ)
    (hT : ∀ n ω j, currentMass M n ω j < r b →
      (∀ k < j, r b ≤ currentMass M n ω k) → T n ω = (j : ℝ) / population n) :
    MDP (runLaw M.toSamplerData) h
      (fun n ω => sqrt (population n) * (T n ω - b)) (clearanceVariance M b) :=
  (cut_mdp M hh hb).neg.congr hh (hit_uncapped_equivalent M hh hb.le T hT)

end ParticleReview.Moderate
