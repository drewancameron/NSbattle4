module

public import ParticleAdaptivePrediction
public import ParticleAdaptivePairError
public import ParticleAdaptiveBounds

/-! # Uniform prediction moments before covariance consistency

Use the two depth-one inflow words at the very same survivor cloud,
including its actual deletion order and common strict cutoff. The
pointwise comparison uses the unit leaf and test leaf before taking
the physical event maximum. It needs no localization of the fit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling EvidenceBounds
namespace ParticleReview
variable {d : ℕ} {M : Model d} {c C H : ℝ}

namespace AdaptiveRule
variable (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

/-- G4.21 supplies both empirical tests. The unit cut, ties and victim
correction enter through the same error for every event on a row. -/
theorem predictionMax_moment (E : S.Envelope H) (hsel : S.Selects W H)
    (κ : ℝ) (horacle : (oracleRule M c C κ).Selects W H) (hH : 0 ≤ H)
    (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : Point d → ℝ), BB f → (∀ x, |f x| ≤ 1) → ∀ n, MemLp (S.predictionMax c C κ n H f) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.predictionMax c C κ n H f) p (runLaw M.toSamplerData n) ≤ B := by
  obtain ⟨A,hA,hrec⟩ := (adaptiveBounds S W E hsel hH).record 2 p hp
  obtain ⟨D,hD,herr⟩ := S.pairError_moments W E hsel p hp hH
  refine ⟨2 * (A*((1:ℝ)+1)^2 + D),by positivity,?_⟩
  intro f hf hb n
  let F := fun i : Fin 2 => if i = 0 then fun _ : Point d => (1:ℝ) else f
  have hF (i) : Measurable (F i) := by by_cases h : i = 0 <;> simp [F,h,hf.meas]
  have hB (i) (x) : |F i x| ≤ 1 := by by_cases h : i = 0 <;> simp [F,h,hb]
  let μ := runLaw M.toSamplerData n
  let X (ω) := ⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t
  let Y := S.pairError W n H
  have hdom (ω) : ‖S.predictionMax c C κ n H f ω‖ ≤ ((2:ℝ) • (X + Y)) ω := by
    rw [Real.norm_of_nonneg (S.predictionMax_nonneg ..)]
    apply S.predictionMax_le
    intro k hk
    let t := (k:ℝ)/population n
    have ht : t ∈ Icc 0 H := survivor_grid_mem hH hk
    obtain ⟨q,hq⟩ := hsel hk (S.live n ω k) (ω.2 k).1
    obtain ⟨r,hr⟩ := horacle hk (S.live n ω k) (ω.2 k).1
    obtain ⟨z,z',hz⟩ := S.predictionGap_word_le W c C κ n k ω hH hk hF hB 1 hq hr
    have hx (u : WalkOrbitIndex P 2 1) : |S.centeredRecord n ω t (W.wordOrbitTest F u)| ≤ X ω :=
      (S.le_wordOrbitRecord W hF hB ω ht.1 u).trans (le_ciSup
        (f := fun s : ClockInterval H => S.wordOrbitRecord W F 1 n ω s)
        ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds W hF hB 1 n ω s.2).2⟩ ⟨t,ht⟩)
    have he := S.le_pairError W n ω ht
    have hc : 2/sqrt (population n) ≤ 3/sqrt (population n) :=
      div_le_div_of_nonneg_right (by norm_num) (sqrt_nonneg _)
    rw [show f = F 1 by simp [F]]
    change S.predictionGap c C κ n k (F 1) ω ≤ 2 * (X ω + S.pairError W n H ω)
    linarith only [hz,hx z,hx z',he,hc]
  obtain ⟨hm,hn⟩ := hrec F hF hB 0 (by simp [F]) 1 n
  have hu : MemLp ((2:ℝ) • (X + Y)) p μ := (hm.add (herr n).1).const_smul _
  refine ⟨hu.mono' (S.measurable_predictionMax c C κ n H hf).aestronglyMeasurable
    (ae_of_all _ hdom),(lpNorm_mono_real hu hdom).trans ?_⟩
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ((lpNorm_add_le hm (by exact_mod_cast hp)).trans
    (add_le_add (by simpa only [Nat.cast_one] using hn) (herr n).2)) zero_le_two

end AdaptiveRule

/-- On the fitted rows the full event maximum has uniformly bounded
fourth moments, including on the event of a poor covariance fit. -/
theorem clippedPrediction_fourth (M : Model d) {c C H : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) {f : Point d → ℝ} (hf : BB f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      MemLp ((clippedRule M c C κ).predictionMax c C κ n H f) 4 (runLaw M.toSamplerData n) ∧
      lpNorm ((clippedRule M c C κ).predictionMax c C κ n H f) 4 (runLaw M.toSamplerData n) ≤ B := by
  obtain ⟨B,hB,h⟩ := (clippedRule M c C κ).predictionMax_moment
    (clippedFamily M hc hcC hH) (clippedEnvelope M hc hcC κ hH)
    (clippedSelects M hc hcC κ hH) κ (oracleSelects M hc hcC κ hH) hH 4 (by decide)
  exact ⟨B,hB,by simpa only [Nat.cast_ofNat] using h f hf hb⟩

end ParticleReview
