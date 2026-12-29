module

public import ParticleTimeClosureDefs
public import ParticleTimeFitSlutsky
public import ParticleBandBase

/-! # The above-mesh time law on the scale of the tolerance

The exact crossing rank satisfies `r_N/δ_N → Z`. Replacing `N r_N` by
`N δ_N Z` in the above-mesh scale multiplies the statistic by a
deterministic sequence tending to one. The weak law and both actual
moments are unchanged.
-/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d)

/-- Multiplication by a deterministic sequence tending to one preserves
a weak limit on the original rows. -/
theorem rescale_law {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ∀ n, Noise M.toSamplerData n → ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) Q) :
    TendstoInDistribution (fun n ω => c n * X n ω) atTop id (runLaw M.toSamplerData) Q := by
  have h := time_fit_slutsky M (g := fun z : ℝ × ℝ => z.2 * z.1) (Y := fun n _ => c n)
    (c := 1) (continuous_snd.mul continuous_fst) hX (fun _ => measurable_const)
    (hc.comp (probabilityRows_atTop M))
  simp only [one_mul] at h
  exact h

/-- Multiplication by a deterministic sequence tending to one preserves
the limits of the mean, second moment and variance. -/
theorem rescale_moments {Q : Measure ℝ} [IsProbabilityMeasure Q] {Y : ℝ → ℝ}
    {X : ∀ n, Noise M.toSamplerData n → ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1))
    (h : TimeMoments (runLaw M.toSamplerData) X Q Y) :
    TimeMoments (runLaw M.toSamplerData) (fun n ω => c n * X n ω) Q Y := by
  obtain ⟨hi,hz,hm,hs,hv⟩ := h
  refine ⟨hi.mono fun n hn => hn.const_mul (c n),hz,?_,?_,?_⟩
  · have h := hc.mul hm
    rw [one_mul] at h
    exact h.congr fun n => (integral_const_mul _ _).symm
  · have h := (hc.pow 2).mul hs
    rw [one_pow,one_mul] at h
    refine h.congr fun n => ?_
    simp only [mul_pow]
    exact (integral_const_mul _ _).symm
  · have h := (hc.pow 2).mul hv
    rw [one_pow,one_mul] at h
    exact h.congr fun n => (variance_const_mul _ _ _).symm

/-- The above-mesh weak law and actual moments with the crossing rank
`N r_N` replaced by `N δ_N Z`. -/
theorem large_rows (M : Model d) {x : Point d} {δ t : ℕ → ℝ} (hx : M.V x = 0)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (ht : Crossing M δ t)
    (hdim : 4*M.b ≤ (d:ℝ)) :
    let p := peakExponent M
    let V := rareCoefficient M x * ((meshPeakCoefficient M x)^2 * timeBandStepConstant p) +
      (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
    let X := fun n ω => (population n * δ n * M.evidence)^((1:ℝ)/2-p) *
      ((population n)^p * (t n - firstHitTime M (δ n) n ω))
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id := by
  intro p V X
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1/2 := by
    unfold peakExponent
    rw [div_le_iff₀ hD]
    linarith
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hr0 (n : ℕ) : 0 < r (t n) := Real.exp_pos _
  let c : ℕ → ℝ := fun n => (δ n * M.evidence / r (t n))^((1:ℝ)/2-p)
  have hc : Tendsto c atTop (𝓝 1) := by
    have hr := centre_ratio M hδ hd (fun n => (ht n).1)
      (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
    have h := (tendsto_const_nhds (x := M.evidence)).div hr hZ.ne'
    rw [div_self hZ.ne'] at h
    have h2 := h.rpow_const (p := (1:ℝ)/2-p) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h2
    refine h2.congr fun n => ?_
    change (M.evidence / (r (t n) / δ n))^((1:ℝ)/2-p) =
      (δ n * M.evidence / r (t n))^((1:ℝ)/2-p)
    congr 1
    have := (hr0 n).ne'
    have := (hδ n).ne'
    field_simp
  have he : X = fun n ω => c n *
      (timeBandScale p (r (t n)) n * (t n - firstHitTime M (δ n) n ω)) := by
    funext n ω
    have hN : 0 < population n := by unfold population; positivity
    have hdz : 0 ≤ δ n * M.evidence := (mul_pos (hδ n) hZ).le
    have h1 : (population n * δ n * M.evidence)^((1:ℝ)/2-p) =
        (population n)^((1:ℝ)/2-p) * (δ n * M.evidence)^((1:ℝ)/2-p) := by
      rw [mul_assoc,Real.mul_rpow hN.le hdz]
    have h2 : (δ n * M.evidence / r (t n))^((1:ℝ)/2-p) =
        (δ n * M.evidence)^((1:ℝ)/2-p) / (r (t n))^((1:ℝ)/2-p) :=
      Real.div_rpow hdz (hr0 n).le _
    have h3 : Real.sqrt (population n) = (population n)^((1:ℝ)/2-p) * (population n)^p := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hN]
      congr 1
      ring
    have h4 : (r (t n))^((1:ℝ)/2-p) ≠ 0 := (Real.rpow_pos_of_pos (hr0 n) _).ne'
    change (population n * δ n * M.evidence)^((1:ℝ)/2-p) *
        ((population n)^p * (t n - firstHitTime M (δ n) n ω)) =
      (δ n * M.evidence / r (t n))^((1:ℝ)/2-p) *
        (Real.sqrt (population n) * (r (t n))^((1:ℝ)/2-p) *
          (t n - firstHitTime M (δ n) n ω))
    rw [h1,h2,h3,div_mul_eq_mul_div,eq_div_iff h4]
    ring
  obtain ⟨hw,hm⟩ := above_time_band_moments_model M hx hδ hd hbig ht hp
  rw [he]
  exact ⟨rescale_law M hc hw,rescale_moments M hc hm⟩

end ParticleReview.Shrinking.TimeClosure
