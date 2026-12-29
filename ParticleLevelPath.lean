module

public import ParticlePathLaw
public import ParticleLevelRaw
public import ParticleLevelMoments

/-! # A2. Joint level paths for arbitrary bounded Borel marks

Each list entry selects one of time, product survival, live mean and
weighted live mean, in that order. One trajectory gives the entire vector,
including levels missed by the cap. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {B H : ℝ}
    (F : Fin a → LevelTest d)

def levelCov (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  refreshXiCov M S.moves s (hitTest M s (F i).mark (F i).kind)
    t (hitTest M t (F j).mark (F j).kind)

theorem levelPathInput (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    PathInput M B (levelValue S F H) :=
  ⟨hB,finiteJumpExpansion_level S F H hB,
    fun n ω t ht i => continuousWithinAt_levelValue S F H n ω i t ht.1,
    fun n => level_raw_bound S F H n B,fun i _ => level_modulus_lpNorm S hrev F hB hH i⟩

/-- Both topologies and all mixed evaluation and path-supremum moments.
The joint evaluation matrix uses each signed test at its own level.
For scaled bias and actual covariance see level_bias_covariance. -/
theorem levelPathCLT (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      ScheduledPathCLT M B (levelValue S F H) (levelCov S F) Q :=
  (levelPathInput S F hrev hB hH).of_reports (level_sup_moments S hrev F hB hH.le)
    S hrev (hB.trans hH.le)
    (fun t i => Report.threshold t ⟨t.2.1,t.2.2.trans_lt hH⟩ (F i).mark
      (F i).measurable (F i).bounded (F i).kind)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

end ParticleReview
