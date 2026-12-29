module

public import ParticleHorizonEvents
import ParticleFamilyTransfer

/-! # Gaussian comparison for raw paths on expanding real intervals

The cap is fixed by the enclosing integer interval. A single error
allowance covers all real prefixes of that interval and all path events,
including ones depending on the row. The Gaussian laws agree exactly
under restriction. No growth rate is imposed on the window obtained here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d}

private theorem prefix_comparison {B D : ℝ} (hb : 0 ≤ B) (h : B ≤ D)
    {W V : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ}
    {K : ℝ → Fin a → ℝ → Fin a → ℝ}
    {P : ProbabilityMeasure (LimitPaths D (Fin a))}
    {Q : ProbabilityMeasure (LimitPaths B (Fin a))}
    (hp : ScheduledPathCLT M D W K P) (hq : ScheduledPathCLT M B V K Q)
    (hi : PathInput M D W) {ε : ℝ} (he : 0 < ε) {n : ℕ}
    (hl : polygonDistance M D W P n < ε/4)
    (hg : runLaw M.toSamplerData n {ω |
      ε/4 ≤ |pathSup D (W n ω - polygon D (n+2) (W n ω))|} ≤ ENNReal.ofReal (ε/4)) :
    RawComparison (runLaw M.toSamplerData n) (fun ω t => W n ω t) Q ε := by
  have hm := hi.measurable_polygon n
  have hd := prefixPath_levy h ((runLaw M.toSamplerData n).map (pathPolygon W D n)) P.toMeasure
  rw [Measure.map_map (measurable_prefixPath h) hm,← ProbabilityMeasure.toMeasure_map P,
    pathLaw_prefix hb h hp hq] at hd
  apply rawComparison_of_polygon he ((measurable_prefixPath h).comp hm) (hd.trans_lt hl) hg
  intro ω hω t
  rw [dist_comm,dist_eq_norm]
  exact (hi.error_le n ω (prefixTime h t)).trans ((le_abs_self _).trans (not_le.mp hω).le)

variable (S : RefreshSchedule M) (F : Fin a → PathTest d)

/-- Every deterministic choice of enclosing integer horizons J inside
one growing window works. For all sufficiently large rows the two
probability bounds hold simultaneously on all real intervals [0,B]
in [0,J n]. The actual observations use cap H (J n) throughout. -/
theorem growingRawCLT (hrev : S.Reversible) {H : ℕ → ℝ} (hH : ∀ j : ℕ, (j:ℝ) < H j) :
    ∃ (Q : ∀ B : ℝ, 0 ≤ B → ProbabilityMeasure (LimitPaths B (Fin a))) (b : ℕ → ℕ),
      (∀ B hb, ScheduledPathCLT M B (jointPathValue S F (B+1)) (jointPathCov S F) (Q B hb)) ∧
      (∀ B D hb (h : B ≤ D), (Q D (hb.trans h)).map (prefixPath h) = Q B hb) ∧
      Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ J : ℕ → ℕ, (∀ᶠ n in atTop, J n ≤ b n) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ (B : ℝ) (hb : 0 ≤ B), B ≤ J n →
          RawComparison (runLaw M.toSamplerData n)
            (fun ω t => jointPathValue S F (H (J n)) n ω t) (Q B hb) ε := by
  choose Q hQ using fun B (hb : 0 ≤ B) => jointPathCLT S F hrev hb (lt_add_one B)
  obtain ⟨P,b,hp,hm,ht,he⟩ := growingPath_distance S F hrev hH
  refine ⟨Q,b,hQ,fun B D hb h => pathLaw_prefix hb h (hQ D _) (hQ B _),
    hm,ht,fun J hj ε hε => ?_⟩
  obtain ⟨hl,hg⟩ := he J hj
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [hl.eventually_lt_const hδ,
    (RowL2.prob hg _ hδ).eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)] with n hn hn'
  intro B hb h
  exact prefix_comparison hb h (hp (J n)) (hQ B hb)
    (jointPathInput S F hrev (Nat.cast_nonneg _) (hH (J n))).1 hε hn hn'.le

end ParticleReview.Shrinking
