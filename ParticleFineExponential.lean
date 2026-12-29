module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The exponential law on the finer scale below the mesh

For a rate `c > 0`, `fineExponential hc` is the exponential probability law on
the real line, built from Mathlib's `expMeasure c`.  It has no atoms, puts
no mass on the negative half line, and has tail `exp (-(c * a))` on
`[a, ∞)` and on `(a, ∞)` for every `a ≥ 0`.  The values on `Iio`, `Iic`, `Ici`
and `Ioi` are given for every real endpoint, and the law is characterized
among probability measures by its distribution function.

The particle convergence results using this law are in
`ParticleFineCutoff` and `ParticleFineCollapse`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real ProbabilityTheory
namespace ParticleReview.Shrinking

/-- The exponential probability law with rate `c > 0`. -/
def fineExponential {c : ℝ} (hc : 0 < c) : ProbabilityMeasure ℝ :=
  ⟨expMeasure c, isProbabilityMeasure_expMeasure hc⟩

/-- The underlying measure is Mathlib's exponential measure. -/
theorem fineExponential_coe {c : ℝ} (hc : 0 < c) :
    (fineExponential hc : Measure ℝ) = expMeasure c := rfl

/-- The exponential law is absolutely continuous with respect to Lebesgue measure. -/
theorem fineExponential_absolutelyContinuous {c : ℝ} (hc : 0 < c) :
    (fineExponential hc : Measure ℝ) ≪ volume := by
  rw [fineExponential_coe, expMeasure, gammaMeasure]
  exact withDensity_absolutelyContinuous _ _

/-- Every point has mass zero. -/
theorem fineExponential_singleton {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fineExponential hc : Measure ℝ) {a} = 0 :=
  fineExponential_absolutelyContinuous hc (measure_singleton a)

/-- The exponential law is atomless. -/
instance fineExponential_noAtoms {c : ℝ} (hc : 0 < c) :
    NullSingletonClass (fineExponential hc : Measure ℝ) :=
  ⟨fineExponential_singleton hc⟩

/-- Every point has real mass zero. -/
theorem fineExponential_real_singleton {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fineExponential hc : Measure ℝ).real {a} = 0 := by
  simp [Measure.real, fineExponential_singleton hc a]

/-- Distribution function at every real `a`. -/
theorem fineExponential_Iic {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fineExponential hc : Measure ℝ).real (Iic a) =
      if 0 ≤ a then 1 - Real.exp (-(c * a)) else 0 := by
  have := isProbabilityMeasure_expMeasure hc
  rw [fineExponential_coe, ← cdf_eq_real, cdf_expMeasure_eq hc]

/-- Probability of the open lower half line at every real `a`. -/
theorem fineExponential_Iio {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fineExponential hc : Measure ℝ).real (Iio a) =
      if 0 ≤ a then 1 - Real.exp (-(c * a)) else 0 := by
  rw [← fineExponential_Iic hc a]
  exact measureReal_congr (Iio_ae_eq_Iic' (fineExponential_singleton hc a))

/-- Probability of the open lower half line at a nonnegative endpoint. -/
theorem fineExponential_Iio_of_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    (fineExponential hc : Measure ℝ).real (Iio a) = 1 - Real.exp (-(c * a)) := by
  rw [fineExponential_Iio hc a, ite_eq_left ha]

/-- Probability of the open lower half line at a nonpositive endpoint. -/
theorem fineExponential_Iio_of_nonpos {c a : ℝ} (hc : 0 < c) (ha : a ≤ 0) :
    (fineExponential hc : Measure ℝ).real (Iio a) = 0 := by
  rw [fineExponential_Iio hc a]
  split_ifs with h
  · have h0 : a = 0 := le_antisymm ha h
    simp [h0]
  · rfl

/-- Probability of the closed upper half line at every real `a`. -/
theorem fineExponential_Ici {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fineExponential hc : Measure ℝ).real (Ici a) =
      if 0 ≤ a then Real.exp (-(c * a)) else 1 := by
  have h : Ici a = (Iio a)ᶜ := by
    ext x
    simp
  rw [h, probReal_compl_eq_one_sub measurableSet_Iio, fineExponential_Iio hc a]
  split_ifs <;> ring

/-- The tail of the exponential law. -/
theorem fineExponential_tail {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    (fineExponential hc : Measure ℝ).real (Set.Ici a) = Real.exp (-(c * a)) := by
  rw [fineExponential_Ici hc a, ite_eq_left ha]

/-- Probability of the open upper half line at every real `a`. -/
theorem fineExponential_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fineExponential hc : Measure ℝ).real (Ioi a) =
      if 0 ≤ a then Real.exp (-(c * a)) else 1 := by
  rw [← fineExponential_Ici hc a]
  exact measureReal_congr (Ioi_ae_eq_Ici' (fineExponential_singleton hc a))

/-- The strict tail agrees with the weak tail. -/
theorem fineExponential_strict_tail {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    (fineExponential hc : Measure ℝ).real (Set.Ioi a) = Real.exp (-(c * a)) := by
  rw [fineExponential_Ioi hc a, ite_eq_left ha]

/-- The exponential law is carried by the strictly positive half line. -/
theorem fineExponential_Ioi_zero {c : ℝ} (hc : 0 < c) :
    (fineExponential hc : Measure ℝ).real (Ioi 0) = 1 := by
  rw [fineExponential_strict_tail hc le_rfl]
  simp

/-- The nonpositive half line is null. -/
theorem fineExponential_Iic_zero {c : ℝ} (hc : 0 < c) :
    (fineExponential hc : Measure ℝ) (Iic 0) = 0 := by
  have h := fineExponential_Iic hc 0
  simp only [le_refl, ite_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h

/-- Probability of a half-open interval with nonnegative endpoints. -/
theorem fineExponential_Ico {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) :
    (fineExponential hc : Measure ℝ).real (Ico a b) =
      Real.exp (-(c * a)) - Real.exp (-(c * b)) := by
  have h : Ico a b = Iio b \ Iio a := by
    ext x
    simp
  rw [h, measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio,
    fineExponential_Iio_of_nonneg hc (ha.trans hab), fineExponential_Iio_of_nonneg hc ha]
  ring

/-- A probability measure with the exponential distribution function is the exponential law. -/
theorem fineExponential_eq_of_Iic {c : ℝ} (hc : 0 < c) (μ : ProbabilityMeasure ℝ)
    (h : ∀ a : ℝ, (μ : Measure ℝ).real (Iic a) =
      if 0 ≤ a then 1 - Real.exp (-(c * a)) else 0) :
    μ = fineExponential hc := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.eq_of_cdf
  ext a
  rw [cdf_eq_real, cdf_eq_real, h a, fineExponential_Iic hc a]

/-- The exponential weak tail at every nonnegative level determines the law.
The value at zero already excludes mass below zero. -/
theorem fineExponential_eq_of_tail {c : ℝ} (hc : 0 < c) (μ : ProbabilityMeasure ℝ)
    (h : ∀ a : ℝ, 0 ≤ a → (μ : Measure ℝ).real (Ici a) = Real.exp (-(c * a))) :
    μ = fineExponential hc := by
  have hIio : ∀ a : ℝ, 0 ≤ a → (μ : Measure ℝ).real (Iio a) = 1 - Real.exp (-(c * a)) := by
    intro a ha
    have hs : Iio a = (Ici a)ᶜ := by
      ext x
      simp
    rw [hs, probReal_compl_eq_one_sub measurableSet_Ici, h a ha]
  have hneg : (μ : Measure ℝ).real (Iio 0) = 0 := by
    rw [hIio 0 le_rfl]
    simp
  -- `{a} ⊆ [a, b)` and continuity of the prescribed tail at `a` give null singletons
  have hsingle : ∀ a : ℝ, 0 ≤ a → (μ : Measure ℝ).real {a} = 0 := by
    intro a ha
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcont : ContinuousAt (fun b : ℝ => Real.exp (-(c * a)) - Real.exp (-(c * b))) a := by
      fun_prop
    have hlim : Tendsto (fun b : ℝ => Real.exp (-(c * a)) - Real.exp (-(c * b)))
        (𝓝[>] a) (𝓝 0) := by
      have := hcont.tendsto
      simp only [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ b in 𝓝[>] a,
        Real.exp (-(c * a)) - Real.exp (-(c * b)) < ε :=
      hlim.eventually (gt_mem_nhds hε)
    obtain ⟨b, hb, hab⟩ := (hev.and self_mem_nhdsWithin).exists
    have hab' : a < b := hab
    have hsub : ({a} : Set ℝ) ⊆ Ici a \ Ici b := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨mem_Ici.2 le_rfl, fun hx => absurd (mem_Ici.1 hx) (not_le.2 hab')⟩
    calc (μ : Measure ℝ).real {a}
        ≤ (μ : Measure ℝ).real (Ici a \ Ici b) := measureReal_mono hsub
      _ = Real.exp (-(c * a)) - Real.exp (-(c * b)) := by
          rw [measureReal_sdiff (Ici_subset_Ici.2 hab'.le) measurableSet_Ici,
            h a ha, h b (ha.trans hab'.le)]
      _ ≤ 0 + ε := by linarith
  refine fineExponential_eq_of_Iic hc μ fun a => ?_
  split_ifs with ha
  · have hs : Iic a = Iio a ∪ {a} := by
      ext x
      simp [le_iff_lt_or_eq]
    have hd : Disjoint (Iio a) ({a} : Set ℝ) := by
      simp
    rw [hs, measureReal_union hd (measurableSet_singleton a), hIio a ha, hsingle a ha]
    ring
  · refine le_antisymm ?_ measureReal_nonneg
    rw [← hneg]
    exact measureReal_mono (Iic_subset_Iio.2 (not_le.1 ha))

end ParticleReview.Shrinking
