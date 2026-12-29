module

public import ParticleTimeFitDiagonal
public import ParticleShrinkingGaussian
import EvidenceCentre
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # A common limit on compact intervals of positive mesh ratios

For each neighbourhood of the limit, apply the diagonal lemma to the
indicator of failure to enter the neighbourhood. The ratio is the only
free parameter, since the positive crossing is unique. This gives one
row threshold for all admissible tolerances and crossings in the interval,
even when the output space has no metric.
-/

@[expose] public section
open Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {B : Type} [TopologicalSpace B] {L : B}
  (F : ℕ → ℝ → ℝ → B)
  (h : ∀ δ t : ℕ → ℝ, (∀ n, 0 < δ n) →
    (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
    ∀ ρ : ℝ, 0 < ρ → Tendsto (fun n => population n * δ n) atTop (𝓝 ρ) →
      Tendsto (fun n => F n (δ n) (t n)) atTop (𝓝 L))

include h

/-- The same row threshold works throughout the compact ratio interval. -/
theorem time_fit_compact_eventually {a b : ℝ} (ha : 0 < a) {U : Set B} (hU : U ∈ 𝓝 L) :
    ∀ᶠ n in atTop, ∀ e v : ℝ, 0 < e → 0 < v → remainderCentre M v = e * deadCentre M v →
      population n * e ∈ Icc a b → F n e v ∈ U := by
  classical
  have hN (n : ℕ) : 0 < population n := by unfold population; positivity
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let D (n : ℕ) (u : Icc a b) : Ioi (0:ℝ) :=
    ⟨u.val / population n,div_pos (ha.trans_le u.property.1) (hN n)⟩
  choose τ hτ hc hu using fun y : Ioi (0:ℝ) => exists_unique_evidenceCrossing M y.property
  let G (n : ℕ) (y : Ioi (0:ℝ)) := if F n y.val (τ y) ∈ U then (0:ℝ) else 1
  have hdiag (s : ℕ → Icc a b) (x : Icc a b) (hs : Tendsto s atTop (𝓝 x)) :
      Tendsto (fun n => G n (D n (s n))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => population n * (D n (s n)).val) atTop (𝓝 x.val) :=
      ((continuous_subtype_val.tendsto x).comp hs).congr fun n =>
        (mul_div_cancel₀ (s n).val (hN n).ne').symm
    have hf := h (fun n => (D n (s n)).val) (fun n => τ (D n (s n)))
      (fun n => (D n (s n)).property) (fun _ => ⟨hτ _,hc _⟩) x.val (ha.trans_le x.property.1) hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf.eventually_mem hU] with n hn
    exact (ite_eq_left hn).symm
  have hg := time_fit_uniform (fun n u => G n (D n u)) (fun _ => 0) hdiag univ isCompact_univ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg 1 one_pos] with n hn
  intro e v he hv hcross hr
  let u : Icc a b := ⟨population n * e,hr⟩
  let y : Ioi (0:ℝ) := ⟨e,he⟩
  have hD : D n u = y := Subtype.ext (mul_div_cancel_left₀ e (hN n).ne')
  have htest : dist (0:ℝ) (G n (D n u)) < 1 := hn u (mem_univ _)
  rw [hD] at htest
  rw [hu y v hv hcross]
  change F n y.val (τ y) ∈ U
  by_contra hbad
  simp [G,hbad,Real.dist_eq] at htest

/-- A positive lower bound and a finite upper bound on the ratios allow
oscillation when every converging ratio has the same limiting output. -/
theorem time_fit_compact {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {a b : ℝ} (ha : 0 < a) (hab : ∀ᶠ n in atTop, population n * δ n ∈ Icc a b) :
    Tendsto (fun n => F n (δ n) (t n)) atTop (𝓝 L) := by
  intro U hU
  change ∀ᶠ n in atTop, F n (δ n) (t n) ∈ U
  filter_upwards [time_fit_compact_eventually M F h (b := b) ha hU,hab] with n hn hr
  exact hn _ _ (hδ n) (ht n).1 (ht n).2 hr

end ParticleReview.Shrinking
