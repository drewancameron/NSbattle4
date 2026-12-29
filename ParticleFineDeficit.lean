module

public import ParticleMeshHitResult
public import ParticleOccupancyReciprocalCount

/-! # Deterministic bounds on the log deficit at a fine rank scale

Fix a scale `L n` tending to infinity. If the whole live cloud lies in the
strict cut `a / L n`, the scaled log deficit of the live likelihood mean is
below the peak coefficient at any larger level `b`. Conversely, when only a
small fraction of the labels lies strictly inside `b / L n`, the scaled log
deficit is at least the coefficient at any smaller level `a`. Both bounds
hold on every stream and at every event index. Every tied copy counts. No
law of the sampler enters. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling Metric
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {L : ℕ → ℝ} {a b p c : ℝ}

/-- The likelihood is antitone in the prior rank: beyond an interior rank
the likelihood is at most its value at that rank. -/
theorem likelihood_le_likelihoodMass {A : ℝ} (hA : A ∈ Set.Ioo (0:ℝ) 1) {y : Point d}
    (hy : A ≤ M.mass y) : M.likelihood y ≤ M.likelihoodMass A := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨m, hm⟩ := M.minimum_zero
  obtain ⟨w, hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
  let W : sphere (0 : Point d) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, M.mass y0 = A := ⟨_, M.mass_shellPoint_inverse hm ⟨A,hA⟩ W⟩
  rw [← hy0, M.likelihoodMass_mass]
  refine le_of_not_gt fun h => ?_
  have h1 := (M.likelihood_lt_iff_mass_lt _ _).mp h
  linarith only [h1,hy,hy0]

/-- A rank asymptotic at the peak as a two-sided window. -/
theorem meshPeak_window (hc : MeshPeak M p c) {η : ℝ} (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∀ z ∈ Set.Ioo (0:ℝ) u,
      |(1 - M.likelihoodMass z) / z^p - c| < η := by
  have h := Metric.tendsto_nhds.mp hc η hη
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨u,hu,fun z hz => ?_⟩
  have hz' : dist ((1 - M.likelihoodMass z) / z^p) c < η := hsub hz
  rwa [Real.dist_eq] at hz'

/-- A pointwise lower bound on every live label passes to the live mean. -/
theorem le_liveMean (S : SamplerData d) (n k : ℕ) (ω : Noise S n) (f : Point d → ℝ) {e : ℝ}
    (h : ∀ i, e ≤ f (live S n ω k i)) : e ≤ liveMean S n ω k f := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hc : (∑ _i : Label n, e) = e * ((n:ℝ) + 2) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [hc] at hs
  unfold liveMean
  rwa [le_div_iff₀ (by positivity)]

/-- Labels outside a strict cut each contribute a fixed likelihood deficit. -/
theorem liveMean_deficit_ge (n k : ℕ) (ω : Noise M.toSamplerData n) {A e : ℝ}
    (h : ∀ y, A ≤ M.mass y → e ≤ 1 - M.likelihood y) :
    e * (1 - strictCount M A n ω k / population n) ≤
      1 - liveMean M.toSamplerData n ω k M.likelihood := by
  have hh (y : Point d) : e * (1 - rankMark M A y) ≤ 1 - M.likelihood y := by
    unfold rankMark cutTest
    split
    · simpa using M.likelihood_le_one y
    · simpa using h y (le_of_not_gt (by assumption))
  have hN : 0 < population n := by unfold population; positivity
  have hN' := hN.ne'
  have h1 : strictCount M A n ω k =
      ∑ i, rankMark M A (live M.toSamplerData n ω k i) := rfl
  have h2 : liveMean M.toSamplerData n ω k M.likelihood * population n =
      ∑ i, M.likelihood (live M.toSamplerData n ω k i) := by
    unfold liveMean population
    exact div_mul_cancel₀ _ (by positivity)
  have hc : (∑ _i : Label n, (1:ℝ)) = population n := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,population]
    push_cast
    ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh (live M.toSamplerData n ω k i))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← h1,← h2,hc] at hs
  have he' : e * (1 - strictCount M A n ω k / population n) =
      e * (population n - strictCount M A n ω k) / population n := by
    field_simp
  rw [he',div_le_iff₀ hN]
  linarith only [hs]

/-- If the whole cloud is strictly inside rank `a / L n`, the scaled log
deficit is below the peak value at any larger level. -/
theorem fine_deficit_upper_of_peak (hp : 0 < p) (hc : 0 < c) (hpk : MeshPeak M p c)
    (hL : Tendsto L atTop atTop) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) (k : ℕ),
      currentMass M n ω k < a / L n →
      (L n)^p * (-log (liveMean M.toSamplerData n ω k M.likelihood)) < c * b^p := by
  have hap : 0 < a^p := rpow_pos_of_pos ha p
  have hPQ : c * a^p < c * b^p :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab hp) hc
  obtain ⟨m,hm1,hm2⟩ := exists_between hPQ
  have hm0 : 0 < m := (mul_pos hc hap).trans hm1
  have hQ : 0 < c * b^p := hm0.trans hm2
  have hη : 0 < m / a^p - c := sub_pos.mpr ((lt_div_iff₀ hap).mpr hm1)
  obtain ⟨u,hu,hwin⟩ := meshPeak_window M hpk hη
  have hD : Tendsto (fun n => m / (L n)^p) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hp).comp hL).const_div_atTop m
  have hgap : 0 < (c * b^p - m) / (c * b^p) := div_pos (sub_pos.mpr hm2) hQ
  filter_upwards [hL.eventually_gt_atTop 0,(hL.const_div_atTop a).eventually_lt_const hu,
    hD.eventually_lt_const hgap] with n hn hun hDn
  intro ω k hk
  have hLn : 0 < (L n)^p := rpow_pos_of_pos hn p
  have hLn' := hLn.ne'
  have hap' := hap.ne'
  obtain ⟨D,hDdef⟩ : ∃ D : ℝ, D = m / (L n)^p := ⟨_,rfl⟩
  rw [← hDdef] at hDn
  have hD0 : 0 ≤ D := hDdef ▸ (div_pos hm0 hLn).le
  have hQD : c * b^p * D < c * b^p - m := (lt_div_iff₀' hQ).mp hDn
  have hpos : 0 < 1 - D := by nlinarith only [hQD,hQ,hm0]
  have hLD : (L n)^p * D = m := by rw [hDdef]; field_simp
  have hi (i : Label n) : 1 - D ≤ M.likelihood (live M.toSamplerData n ω k i) := by
    have hz : M.mass (live M.toSamplerData n ω k i) < a / L n :=
      (mass_live_le_currentMass M n ω k i).trans_lt hk
    have hz0 : 0 ≤ M.mass (live M.toSamplerData n ω k i) := ENNReal.toReal_nonneg
    rw [← M.likelihoodMass_mass]
    rcases hz0.eq_or_lt with h0|h0
    · rw [← h0,likelihoodMass_zero]
      linarith only [hD0]
    have hw := (abs_lt.mp (hwin _ ⟨h0,hz.trans hun⟩)).2
    have hzp : 0 < (M.mass (live M.toSamplerData n ω k i))^p := rpow_pos_of_pos h0 p
    have h1 := (div_lt_iff₀ hzp).mp ((sub_lt_sub_iff_right c).mp hw)
    have h2 : (M.mass (live M.toSamplerData n ω k i))^p ≤ a^p / (L n)^p := by
      rw [← Real.div_rpow ha.le hn.le]
      exact Real.rpow_le_rpow h0.le hz.le hp.le
    have h3 : m / a^p * (M.mass (live M.toSamplerData n ω k i))^p ≤ D := by
      refine (mul_le_mul_of_nonneg_left h2 (div_pos hm0 hap).le).trans_eq ?_
      rw [hDdef]
      field_simp
    linarith only [h1,h3]
  have hlm := le_liveMean M.toSamplerData n k ω M.likelihood hi
  have hlog : -log (liveMean M.toSamplerData n ω k M.likelihood) ≤ (1 - D)⁻¹ - 1 := by
    have h1 := Real.log_le_log hpos hlm
    have h2 := Real.one_sub_inv_le_log_of_pos hpos
    linarith only [h1,h2]
  refine (mul_le_mul_of_nonneg_left hlog hLn.le).trans_lt ?_
  have he : (L n)^p * ((1 - D)⁻¹ - 1) = m / (1 - D) := by
    rw [eq_div_iff hpos.ne',mul_assoc,sub_mul,inv_mul_cancel₀ hpos.ne',← hLD]
    ring
  rw [he,div_lt_iff₀ hpos]
  linarith only [hQD]

/-- If only a small fraction of the labels lies strictly inside rank
`b / L n`, the scaled log deficit is at least the peak value at any
smaller level. The fraction counts every copy. -/
theorem fine_deficit_lower_of_peak (hp : 0 < p) (hc : 0 < c) (hpk : MeshPeak M p c)
    (hL : Tendsto L atTop atTop) (ha : 0 < a) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) (k : ℕ),
      strictCount M (b / L n) n ω k / population n < ε →
      c * a^p ≤ (L n)^p * (-log (liveMean M.toSamplerData n ω k M.likelihood)) := by
  have hb : 0 < b := ha.trans hab
  have hap : 0 < a^p := rpow_pos_of_pos ha p
  have hbp : 0 < b^p := rpow_pos_of_pos hb p
  have hPQ : c * a^p < c * b^p :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab hp) hc
  obtain ⟨m,hm1,hm2⟩ := exists_between hPQ
  have hm0 : 0 < m := (mul_pos hc hap).trans hm1
  have hη : 0 < c - m / b^p := sub_pos.mpr ((div_lt_iff₀ hbp).mpr hm2)
  obtain ⟨u,hu,hwin⟩ := meshPeak_window M hpk hη
  refine ⟨1 - c * a^p / m,sub_pos.mpr ((div_lt_one hm0).mpr hm1),?_⟩
  filter_upwards [hL.eventually_gt_atTop 0,(hL.const_div_atTop b).eventually_lt_const hu,
    (hL.const_div_atTop b).eventually_lt_const one_pos] with n hn hun h1n
  intro ω k hk
  have hLn : 0 < (L n)^p := rpow_pos_of_pos hn p
  have hLn' := hLn.ne'
  have hm0' := hm0.ne'
  have hbp' := hbp.ne'
  have hA : 0 < b / L n := div_pos hb hn
  have hw := (abs_lt.mp (hwin _ ⟨hA,hun⟩)).1
  have hdef : m / (L n)^p ≤ 1 - M.likelihoodMass (b / L n) := by
    have h1 : m / b^p < (1 - M.likelihoodMass (b / L n)) / (b / L n)^p := by
      linarith only [hw]
    have h2 := (lt_div_iff₀ (rpow_pos_of_pos hA p)).mp h1
    rw [Real.div_rpow hb.le hn.le] at h2
    refine le_of_eq_of_le ?_ h2.le
    field_simp
  have hav := liveMean_deficit_ge M n k ω (fun y hy =>
    hdef.trans (sub_le_sub_left (likelihood_le_likelihoodMass M ⟨hA,h1n⟩ hy) 1))
  have hlm : 0 < liveMean M.toSamplerData n ω k M.likelihood := by
    unfold liveMean
    exact div_pos (Finset.sum_pos (fun i _ => M.likelihood_pos _) Finset.univ_nonempty)
      (by positivity)
  have hlog := Real.log_le_sub_one_of_pos hlm
  have hfrac : c * a^p / m ≤ 1 - strictCount M (b / L n) n ω k / population n := by
    linarith only [hk]
  have hmul : c * a^p / (L n)^p ≤
      m / (L n)^p * (1 - strictCount M (b / L n) n ω k / population n) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hfrac (div_pos hm0 hLn).le)
    field_simp
  rw [← div_le_iff₀' hLn]
  linarith only [hmul,hav,hlog]

/-- Upper bound at the peak ellipsoid coefficient. -/
theorem fine_deficit_upper (hx : M.V x = 0) (hL : Tendsto L atTop atTop)
    (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) (k : ℕ),
      currentMass M n ω k < a / L n →
      (L n)^(peakExponent M) * (-log (liveMean M.toSamplerData n ω k M.likelihood)) <
        meshPeakCoefficient M x * b^(peakExponent M) :=
  fine_deficit_upper_of_peak M (peakExponent_pos M) (meshPeakCoefficient_pos M x)
    (meshPeak_ellipsoid M hx) hL ha hab

/-- Lower bound at the peak ellipsoid coefficient. -/
theorem fine_deficit_lower (hx : M.V x = 0) (hL : Tendsto L atTop atTop)
    (ha : 0 < a) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ (ω : Noise M.toSamplerData n) (k : ℕ),
      strictCount M (b / L n) n ω k / population n < ε →
      meshPeakCoefficient M x * a^(peakExponent M) ≤
        (L n)^(peakExponent M) * (-log (liveMean M.toSamplerData n ω k M.likelihood)) :=
  fine_deficit_lower_of_peak M (peakExponent_pos M) (meshPeakCoefficient_pos M x)
    (meshPeak_ellipsoid M hx) hL ha hab

end ParticleReview.Shrinking
