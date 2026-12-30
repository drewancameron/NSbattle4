module

public import ParticleMixPrior
public import ParticleMixPeaks
public import ParticleMixCovariance

/-! # A fitted step length distribution and a fitted coordinate redraw

The two-peak walk weights the long step by a clipped survivor variance.
The redraw on the square weights the first axis by the survivor fraction
inside a fixed parabolic band. Its deterministic comparator reaches the
endpoint one at the crossing of the band of half-width 1/8. Both allow the tolerance to be fixed
after specifying the level of interest. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
open Menu
variable {m : ℕ}

namespace TwinPeaks

/-- The same fitted walk and clock cover both sides of each change in
the number of components, including the saddle itself. -/
theorem physical_mixture (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw score) (walks m),
      D.MixComparison score mixFit mixClock ∧
      ∀ c : ℝ, 3 < c → c < 6 → ∃ δ : ℝ, 0 < δ ∧
        D.MixStopped score mixClock δ (-Real.log (RandomRank.above unitDraw score c)) := by
  obtain ⟨D,hD⟩ := Mix.atomlessCLT unitDraw measurable_score (fun x => (score_pos x).le)
    score_bound hm (walks m) (fun _ _ => by unfold walks; infer_instance)
    (fun _ _ => intervalWalk_reversible _)
  have h : D.MixComparison score mixFit mixClock :=
    hD.compare (Mix.measurable_varianceFeatures measurable_feature)
      (Mix.bounded_varianceFeatures abs_feature_le) Mix.continuous_varianceWeight
  refine ⟨D,h,?_⟩
  intro c hc hu
  obtain ⟨δ,hδ,he⟩ := native_crossing D hc hu
  obtain ⟨_,hs⟩ := h.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hc hu).le he⟩

end TwinPeaks

namespace CurvedRidge

def bandWeight (v : Fin 1 → ℝ) : Mix.Weight := projIcc 0 1 zero_le_one (v 0)

theorem continuous_bandWeight : Continuous bandWeight :=
  continuous_projIcc.comp (continuous_apply 0)

def mixFit : Selector (ℝ × ℝ) Mix.Weight :=
  Mix.fit _ (RandomRank.measurable_scoreRank prior measurable_score) (fun _ => feature)
    (fun _ => measurable_feature) bandWeight continuous_bandWeight

def mixClock : ℝ → Mix.Weight :=
  Mix.value prior (RandomRank.scoreRank prior score) (fun _ => feature) bandWeight

/-- Clipping has no effect on an observed fraction. All N−1 surviving
labels count, including those tied with the deleted point. -/
theorem mixFit_eq (n k : ℕ) (X : Label n → ℝ × ℝ) (o : OrderCode n) :
    (mixFit.c n k X o : ℝ) = physicalMean (RandomRank.scoreRank prior score) feature X o := by
  let z := RandomRank.scoreRank prior score
  let q := physicalMean z feature X o
  have h0 : 0 ≤ q := by
    unfold q physicalMean
    refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
    unfold feature Set.indicator
    split <;> simp
  have h1 : q ≤ 1 := by
    unfold q physicalMean
    rw [div_le_iff₀ (by positivity),one_mul]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j : Fin (n+1) => fun _ =>
      (le_abs_self _).trans (abs_feature_le (X ((victimRank z X o).succAbove j))))
  change max 0 (min 1 q) = q
  rw [min_eq_right h1,max_eq_right h0]

theorem mixClock_eq {s : ℝ} (hs : 0 ≤ s) :
    (mixClock s : ℝ) = min 1 (featureMass / r s) := by
  have hp : 0 ≤ featureMass := le_trans (by norm_num) featureMass_bounds.1
  have hr : 0 < r s := Real.exp_pos _
  change max 0 (min 1 (cutMean prior (RandomRank.scoreRank prior score) feature s)) = _
  rw [cutMean_eq hs,min_comm (featureMass / r s),min_eq_right (min_le_left _ _),
    max_eq_right (le_min zero_le_one (div_nonneg hp hr.le))]

/-- Once the fluid cut fits inside the reference band, every attempt in
the deterministic comparison redraws the first coordinate. -/
theorem mixClock_one_iff {s : ℝ} (hs : 0 ≤ s) :
    (mixClock s : ℝ) = 1 ↔ bandTime (1/8) ≤ s := by
  rw [mixClock_eq hs,min_eq_left_iff,one_le_div (show 0 < r s from Real.exp_pos _),
    featureMass,← mass_bandTime (by norm_num),r,r,Real.exp_le_exp,neg_le_neg_iff]

/-- Each of the two proposed kernels is supported on a single axis
through the parent. Crossings cover all half-widths in (0, 1/2). -/
theorem physical_mixture (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score) (axes m),
      D.MixComparison score mixFit mixClock ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ : ℝ, 0 < δ ∧
        D.MixStopped score mixClock δ (bandTime w) := by
  obtain ⟨D,hD⟩ := Mix.atomlessCLT prior measurable_score (fun p => (score_pos p).le)
    score_bound hm (axes m) (fun _ _ => by unfold axes; infer_instance)
    (fun b _ => axis_reversible unitDraw unitDraw b)
  have h : D.MixComparison score mixFit mixClock :=
    hD.compare (f := fun _ => feature) (fun _ => measurable_feature)
      (fun _ => ⟨1,abs_feature_le⟩) continuous_bandWeight
  refine ⟨D,h,?_⟩
  intro w hw hu
  obtain ⟨δ,hδ,he⟩ := native_crossing D hw hu
  obtain ⟨_,hs⟩ := h.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hw hu).le he⟩

end CurvedRidge

namespace Menu.Lift
open Mix.Covariance
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} [IsProbabilityMeasure π] {z L x y : E → ℝ}
    {K : Bool → Fin M.T → Kernel E E} {D : Lift M π z K} {τ : ℝ}

/-- A covariance fit can use singular features. The ridge is strictly
positive and the rule has no lower bound on the determinant. -/
theorem MixInference.compare_covariance (h : D.MixInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : ∃ B : ℝ, ∀ u, |x u| ≤ B)
    (by' : ∃ B : ℝ, ∀ u, |y u| ≤ B) (hτ : 0 < τ) :
    D.MixComparison L
      (Mix.fit z D.measurable_rank (features x y) (measurable_features hx hy)
        (weight hτ) (continuous_weight hτ)) (Mix.value π z (features x y) (weight hτ)) :=
  h.compare (measurable_features hx hy) (bounded_features bx by') (continuous_weight hτ)

end Menu.Lift
end ParticleReview
