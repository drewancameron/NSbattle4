module

public import ParticleBandAvoid
public import ParticleBandStripLimit
public import ParticleBandShared

/-! # Historical avoidance and a strict cutoff event

One absolute error controls the joint probability for every deterministic
Borel target below twice the crossing rank. The offset is fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ε : ℝ} {x : Point d}

theorem bandMax_lt_iff (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (D : ℝ) :
    bandMax M δ t n ω < D ↔ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
      r (t n) + D * bandWidth n (t n) := by
  rw [bandMax, div_lt_iff₀ (bandWidth_pos ..), sub_lt_iff_lt_add']

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- Uniform historical avoidance jointly with any fixed sequence of
prefix-approximable events of convergent probability. -/
theorem band_avoid_prefix {E : ∀ n, Set (Noise M.toSamplerData n)} {p : ℝ}
    (hE : FinePrefix M E)
    (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 p))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : Set (Point d), MeasurableSet B →
      (∀ y ∈ B, M.mass y < 2*r (t n)) →
      |(runLaw M.toSamplerData n).real (E n ∩ {ω | ω ∈
        occupancyMissed M B n (stopIndex M.toSamplerData n ω (δ n))}) -
        exp (-(fineRate M x * bandBudget M δ n B)) * p| < ε := by
  classical
  let ok := fun n (B : Set (Point d)) => MeasurableSet B ∧ ∀ y ∈ B, M.mass y < 2*r (t n)
  let P := fun n B => (runLaw M.toSamplerData n).real (E n ∩ {ω | ω ∈
    occupancyMissed M B n (stopIndex M.toSamplerData n ω (δ n))})
  let F := fun n B => P n B - exp (-(fineRate M x * bandBudget M δ n B)) * p
  have repair {A : ℕ → Set (Point d)} (hs : ∀ᶠ n in atTop, ok n (A n)) :
      ∃ B : ℕ → Set (Point d), (∀ n, MeasurableSet (B n)) ∧
        (∀ᶠ n in atTop, ∀ y ∈ B n, M.mass y < 2*r (t n)) ∧ B =ᶠ[atTop] A := by
    let B n := if ok n (A n) then A n else ∅
    have heq : B =ᶠ[atTop] A := hs.mono fun _ h => ite_eq_left h
    refine ⟨B, fun n => ?_, ?_, heq⟩
    · unfold B
      split
      · exact ‹ok n (A n)›.1
      · exact MeasurableSet.empty
    · filter_upwards [hs, heq] with n hn h
      rw [h]
      exact hn.2
  suffices h : ∀ᶠ n in atTop, ∀ B, ok n B → |F n B| < ε from
    h.mono fun _ hn B hB hs => hn B ⟨hB,hs⟩
  refine band_uniform ok (bandBudget M δ) F ?_ (band_fill M hδ hd hbig ht)
    (band_fill_top M hδ hd hbig ht) ?_ ?_ he
  · filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop 0] with n hn B _
    exact mul_nonneg (mul_nonneg (by unfold population; positivity) measureReal_nonneg) hn
  · intro A hs τ hτ
    obtain ⟨B,hB,hs',heq⟩ := repair hs
    have hb : Tendsto (fun n => bandBudget M δ n (B n)) atTop (𝓝 τ) :=
      hτ.congr' (heq.mono fun n h => congrArg (bandBudget M δ n) h.symm)
    have h := (band_visit_joint M hx hδ hd hbig ht hB hs' hb hE hP).sub
      (((Real.continuous_exp.tendsto _).comp (hb.const_mul (fineRate M x)).neg).mul_const p)
    rw [sub_self] at h
    refine (show Tendsto (fun n => F n (B n)) atTop (𝓝 0) from h).congr' ?_
    exact heq.mono fun n h => congrArg (F n) h
  · intro A hs hτ
    obtain ⟨B,hB,hs',heq⟩ := repair hs
    have hb : Tendsto (fun n => bandBudget M δ n (B n)) atTop atTop :=
      hτ.congr' (heq.mono fun n h => congrArg (bandBudget M δ n) h.symm)
    have hp : Tendsto (fun n => P n (B n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_mono inter_subset_right)
        (band_large M hδ hd hbig ht hB hs' hb)
    have h := hp.sub
      ((tendsto_exp_neg_atTop_nhds_zero.comp (hb.const_mul_atTop (fineRate_pos M x))).mul_const p)
    rw [zero_mul, sub_self] at h
    refine (show Tendsto (fun n => F n (B n)) atTop (𝓝 0) from h).congr' ?_
    exact heq.mono fun n h => congrArg (F n) h

theorem gaussian_band_cdf (D : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | bandMax M δ t n ω < D})
      atTop (𝓝 ((gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D))) := by
  let := band_gaussian_atomless M x
  simp only [bandMax_lt_iff]
  exact (band_offset_pair M hδ hd hbig ht D 0 (measure_singleton _)
    (gaussian_band_cutoff M hx hδ hd hbig ht)).1

/-- Uniform factorization at a fixed offset. Both the historical miss
and the stopped maximum use the same uncapped strict hit. -/
theorem gaussian_band_avoid_joint (D : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : Set (Point d), MeasurableSet B →
      (∀ y ∈ B, M.mass y < 2*r (t n)) →
      |(runLaw M.toSamplerData n).real ({ω | bandMax M δ t n ω < D} ∩ {ω | ω ∈
        occupancyMissed M B n (stopIndex M.toSamplerData n ω (δ n))}) -
        exp (-(fineRate M x * bandBudget M δ n B)) *
          (gaussianReal 0 (rareCoefficient M x).toNNReal).real (Iio D)| < ε := by
  refine band_avoid_prefix M hx hδ hd hbig ht ?_ (gaussian_band_cdf M hx hδ hd hbig ht D) he
  simp only [bandMax_lt_iff]
  exact gaussian_band_prefix M hx hδ hd hbig ht D

end ParticleReview.Shrinking
