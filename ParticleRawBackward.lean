module

public import ParticleAdaptiveRawCovariance
public import ParticleAdaptiveRawActivation
public import EvidenceCovarianceRegular
import all ParticleAdaptiveBackward

/-! # Raw backward regularity and birth integrability

The series regularity of G2T.32, the exponential bound of G2T.33
and the birth integrand of G2T.39–40 for the covariance
κ Cov_{μ_s} X at each simplex time, without clipping parameters.
On a fixed horizon one inactive band identifies every ordered product,
every simplex integral and the full series with the clipped oracle.
The surface term of each generator is retained. Tests are bounded Borel. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {κ c C H : ℝ}

namespace RawBand
variable {M : Model d} (h : RawBand M κ H c C)
include h

/-- Every coordinate of the simplex is a time on the horizon, where the
clipped fit is κ times the constrained prior covariance. -/
theorem orderedResponse_eq {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ H) {k : ℕ}
    {u : Fin k → ℝ} (hu : u ∈ timeSimplex k s t) (f : Point d → ℝ) :
    oracleOrderedResponse M c C κ u f =
      scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f := by
  have he (i : Fin k) : oracleGenerator M c C κ (u i) =
      refreshBackwardGenerator M (gaussianSchedule M (κ • oracleCov M (u i))).moves (u i) := by
    unfold oracleGenerator
    rw [h.oracleFit_eq ⟨hs.trans (hu.2 i).1.le,(hu.2 i).2.le.trans ht⟩]
  simp only [oracleOrderedResponse,scaleOrderedResponse,he]

/-- Each term of the series, including depth zero, is the raw simplex integral. -/
theorem backwardTerm_eq {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ H) (f : Point d → ℝ)
    (k : ℕ) (x : Point d) :
    oracleBackwardTerm M c C κ t f k s x = ∫ u in timeSimplex k s t,
      scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x := by
  rw [oracleBackwardTerm_eq_integral]
  exact setIntegral_congr_fun (measurableSet_timeSimplex k s t)
    fun u hu => congrFun (h.orderedResponse_eq hs ht hu f) x

end RawBand

section
variable (M : Model d)

/-- The exact `AdaptiveTarget.BackwardRegular M κ H`, written out. Measurability,
a bound on the whole starting interval, integrability of each ordered product,
pointwise summability and uniform convergence of the partial sums all refer
to the raw oracle covariance at each simplex time. -/
theorem rawBackwardRegular (hκ : 0 < κ) (H : ℝ) :
    ∀ (f : Point d → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      Measurable (rawBackward M κ s t f) ∧
      (∃ B : ℝ, ∀ u ∈ Icc s t, ∀ x, |rawBackward M κ u t f x| ≤ B) ∧
      (∀ (k : ℕ) x, IntegrableOn (fun u =>
        scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x)
        (timeSimplex (k + 1) s t)) ∧
      (∀ x, Summable (fun k : ℕ => ∫ u in timeSimplex k s t,
        scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x)) ∧
      TendstoUniformly (fun N x => ∑ k ∈ Finset.range N, ∫ u in timeSimplex k s t,
        scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x)
        (rawBackward M κ s t f) atTop := by
  intro f hf bf s t hs hst ht
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  have reg := oracleBackwardRegular_of_model M c C κ H f hf bf s t hs hst ht
  have hterm (k : ℕ) (x : Point d) := h.backwardTerm_eq hs ht f k x
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← h.oracleBackward_eq hs ht f]
    exact reg.1
  · obtain ⟨B,hB⟩ := reg.2.1
    refine ⟨B,fun u hu x => ?_⟩
    rw [← h.oracleBackward_eq (hs.trans hu.1) ht f]
    exact hB u hu x
  · intro k x
    exact (reg.2.2.1 k x).congr_fun
      (fun u hu => congrFun (h.orderedResponse_eq hs ht hu f) x)
      (measurableSet_timeSimplex _ _ _)
  · intro x
    have hsum := reg.2.2.2.1 x
    simp only [hterm] at hsum
    exact hsum
  · have hu := reg.2.2.2.2
    rw [h.oracleBackward_eq hs ht f] at hu
    simp only [hterm] at hu
    exact hu

/-- After the terminal time every simplex of positive depth is empty. -/
theorem rawBackward_eq_of_le (κ : ℝ) {s t : ℝ} (hst : t ≤ s) (f : Point d → ℝ) :
    rawBackward M κ s t f = f := by
  funext x
  unfold rawBackward
  rw [tsum_eq_single 0]
  · have he : timeSimplex 0 s t = univ := by
      ext u
      simp [timeSimplex, StrictMono]
    simp [he, scaleOrderedResponse, measureReal_def, volume_pi]
  · intro k hk
    cases k with
    | zero => contradiction
    | succ k => simp [timeSimplex_eq_empty_of_le k hst]

/-- The factorial bound of G2T.32 for the raw response, with no horizon. -/
theorem abs_rawBackward_le_exp (hκ : 0 < κ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} {L : ℝ} (hb : ∀ x, |f x| ≤ L) (x : Point d) :
    |rawBackward M κ s t f x| ≤ L * Real.exp (2 * (t-s)) := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ t
  rw [← h.oracleBackward_eq hs le_rfl f]
  exact abs_oracleBackward_le_exp M c C κ hs hst hb x

/-- Borel measurability at every nonnegative starting time, on either
side of the terminal time. -/
theorem measurable_rawBackward (hκ : 0 < κ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ L : ℝ, ∀ x, |f x| ≤ L) :
    Measurable (rawBackward M κ s t f) := by
  rcases le_total s t with hst | hst
  · exact (rawBackwardRegular M hκ t f hf bf s t hs hst le_rfl).1
  · rw [rawBackward_eq_of_le M κ hst]
    exact hf

end

section
open EvidenceBounds

/-- Joint measurability in the starting time and the position, with one
bound for all nonnegative starting times, for a fixed terminal time and test. -/
theorem oracleBackward_start_bb (M : Model d) (c C κ : ℝ)
    {A : Type*} [MeasurableSpace A] {s : A → ℝ}
    (hs : Measurable s) (hs0 : ∀ y, 0 ≤ s y) (t : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {L : ℝ} (hb : ∀ x, |f x| ≤ L) :
    BB (fun p : A × Point d => oracleBackward M c C κ (s p.1) t f p.2) := by
  refine ⟨measurable_oracleBackward_param M c C κ (hs.comp measurable_fst) measurable_const
    (fun p => hs0 p.1) measurable_snd (f := fun _ => f) (hf.comp measurable_snd),
    max L (L * Real.exp (2*t)), ?_⟩
  rintro ⟨y,x⟩
  have hL : 0 ≤ L := (abs_nonneg _).trans (hb x)
  rcases le_total (s y) t with hst | hst
  · refine le_max_of_le_right ((abs_oracleBackward_le_exp M c C κ (hs0 y) hst hb x).trans ?_)
    gcongr
    linarith [hs0 y]
  · change |oracleBackward M c C κ (s y) t f x| ≤ _
    rw [oracleBackward_eq_of_le M c C κ hst]
    exact le_max_of_le_left (hb x)

/-- The birth integrand of G2T.39–40 for the clipped oracle on the open
interval before the earlier terminal time. -/
theorem oracleBirthCov_integrableOn (M : Model d) (c C κ : ℝ)
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (bg : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    IntegrableOn (fun s => testCov (fluidLiveMean M s)
      (oracleBackward M c C κ s t f) (oracleBackward M c C κ s v g)) (Ioo 0 (min t v)) := by
  let s (y : ℝ) := max 0 (min (min t v) y)
  have hs : Measurable s := measurable_const.max (measurable_const.min measurable_id)
  have h0 y : 0 ≤ s y := le_max_left _ _
  have hsH y : s y ≤ max t v :=
    (max_le (le_min ht hv) (min_le_left _ _)).trans (min_le_max ..)
  have hu := oracleBackward_start_bb M c C κ hs h0 t hf bf.choose_spec
  have hw := oracleBackward_start_bb M c C κ hs h0 v hg bg.choose_spec
  have hK : BB (fun y => testCov (fluidLiveMean M (s y))
      (oracleBackward M c C κ (s y) t f) (oracleBackward M c C κ (s y) v g)) :=
    ((hu.mul hw).fluid M hs hsH).sub ((hu.fluid M hs hsH).mul (hw.fluid M hs hsH))
  have hi := IntegrableOn.of_bound (μ := volume) (s := Ioo 0 (min t v))
    (by simp [Real.volume_Ioo]) hK.meas.aestronglyMeasurable _ (ae_of_all _ hK.bound.choose_spec)
  apply hi.congr_fun _ measurableSet_Ioo
  intro y hy
  simp [s,min_eq_right hy.2.le,max_eq_right hy.1.le]

end

/-- The exact `birth` field of `AdaptiveTarget.CovarianceRegular M κ F H`.
The two terminal times and the two bounded Borel tests are arbitrary. -/
theorem rawBirthCov_integrableOn (M : Model d) (hκ : 0 < κ) (H : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ v ∈ Icc (0 : ℝ) H,
    ∀ f g : Point d → ℝ, Measurable f → Measurable g →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    IntegrableOn (fun s => testCov (fluidLiveMean M s)
      (rawBackward M κ s t f) (rawBackward M κ s v g)) (Ioo 0 (min t v)) := by
  intro t ht v hv f g hf hg bf bg
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  apply (oracleBirthCov_integrableOn M c C κ ht.1 hv.1 hf hg bf bg).congr_fun _ measurableSet_Ioo
  intro s hs
  dsimp only
  rw [h.oracleBackward_eq hs.1.le ht.2 f,h.oracleBackward_eq hs.1.le hv.2 g]

end ParticleReview
