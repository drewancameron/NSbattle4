module

public import StoppedEvidenceLLN
public import PopulationBalance

/-! # Slope of the deterministic gap and overshoot at the first strict hit -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- Continuous likelihood in the prior mass coordinate. Only values in [0,1] matter. -/
def Model.likelihoodMass (M : Model d) : ℝ → ℝ :=
  M.exists_continuous_likelihood_mass.choose

theorem Model.continuous_likelihoodMass (M : Model d) : Continuous M.likelihoodMass :=
  M.exists_continuous_likelihood_mass.choose_spec.1

theorem Model.likelihoodMass_mass (M : Model d) (x : Point d) :
    M.likelihoodMass (M.mass x) = M.likelihood x :=
  M.exists_continuous_likelihood_mass.choose_spec.2.2 x

theorem Model.likelihoodMass_pos (M : Model d) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < M.likelihoodMass a := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨m, hm⟩ := M.minimum_zero
  obtain ⟨w, hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
  let W : sphere (0 : Point d) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have he : ∃ x, M.mass x = a := ⟨_, M.mass_shellPoint_inverse hm ⟨a,ha⟩ W⟩
  obtain ⟨x, rfl⟩ := he
  rw [M.likelihoodMass_mass]
  exact M.likelihood_pos _

theorem remainderCentre_eq_integral_mass (M : Model d) {t : ℝ} (ht : 0 ≤ t) :
    remainderCentre M t = ∫ a in (0:ℝ)..r t, M.likelihoodMass a := by
  have hr : r t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he : Iio (r t) ∩ Ioo 0 1 = Ioo 0 (r t) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_le hr⟩⟩
  have h : remainderCentre M t = ∫ x in M.mass ⁻¹' Iio (r t), M.likelihoodMass (M.mass x) ∂M.prior := by
    simp_rw [M.likelihoodMass_mass]
    exact integral_indicator (M.measurable_mass measurableSet_Iio)
  rw [h, ← setIntegral_map measurableSet_Iio M.continuous_likelihoodMass.aestronglyMeasurable
    M.measurable_mass.aemeasurable, M.map_mass, Measure.restrict_restrict measurableSet_Iio,
    he, intervalIntegral.integral_of_le (show 0 ≤ r t from (Real.exp_pos _).le), restrict_Ioo_eq_restrict_Ioc]

/-- Magnitude of the deterministic downward slope at a positive time. -/
def stoppingSlope (M : Model d) (δ t : ℝ) : ℝ :=
  (1+δ) * r t * M.likelihoodMass (r t)

theorem stoppingSlope_pos (M : Model d) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    0 < stoppingSlope M δ t :=
  mul_pos (mul_pos (by positivity) (Real.exp_pos _))
    (M.likelihoodMass_pos ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩)

theorem hasDerivAt_stoppingGapCentre (M : Model d) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stoppingGapCentre M δ) (-stoppingSlope M δ t) t := by
  have hc := M.continuous_likelihoodMass
  have hr : HasDerivAt r (-r t) t := by
    change HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t
    simpa using ((hasDerivAt_id t).neg.exp)
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (r t))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := (((hi.comp t hr).const_mul (1+δ)).sub_const (δ*M.evidence))
  rw [show -stoppingSlope M δ t = (1+δ)*(M.likelihoodMass (r t) * -r t) by
    unfold stoppingSlope; ring]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [Function.comp_apply, stoppingGapCentre, ← remainderCentre_eq_integral_mass M (le_of_lt hs)]
  linear_combination -δ * deadCentre_add_remainderCentre M s

private theorem weight_le_one (n k : ℕ) : remainingWeight n k ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))

theorem eventWeight_succ_le_mesh (n k : ℕ) :
    eventWeight n (k+1) ≤ 1 / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have he : remainingWeight n (k+1) = remainingWeight n k * Real.exp (-(1/population n)) := by
    rw [remainingWeight, remainingWeight, ← Real.exp_add]
    push_cast
    congr 1
    unfold population
    ring
  simp only [eventWeight, Nat.add_sub_cancel, he, ← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    (weight_le_one n k)).trans (by linarith [Real.one_sub_le_exp_neg (1/population n)])

private theorem likelihoodMean_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    liveMean M.toSamplerData n ω k M.likelihood ∈ Icc 0 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    calc
      _ ≤ ∑ _ : Label n, (1 : ℝ) := Finset.sum_le_sum fun i _ => M.likelihood_le_one _
      _ = _ := by simp [Label]

/-- One birth changes only one label. The old mean and the deleted likelihood
are each multiplied by the exact width, including the first event. -/
theorem stoppingGap_succ_sub_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |stoppingGap M n ω δ (k+1) - stoppingGap M n ω δ k| ≤ (2+δ) / population n := by
  let μ := fun j => liveMean M.toSamplerData n ω j M.likelihood
  let L := M.likelihood (deleted M.toSamplerData n ω (k+1))
  have hN : 0 < population n := by unfold population; positivity
  have hm : |μ (k+1) - μ k| ≤ 1 / population n := by
    dsimp only [μ]
    rw [le_div_iff₀' hN, ← abs_of_pos hN, ← abs_mul, population_mul_liveMean_succ_sub]
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (M.likelihood_pos _).le |>.trans (M.likelihood_le_one _),
      sub_le_self _ (M.likelihood_pos _).le |>.trans (M.likelihood_le_one _)⟩
  obtain ⟨hμ,hμ'⟩ := likelihoodMean_bounds M n ω k
  have hb : μ k + δ * L ∈ Icc 0 (1+δ) :=
    ⟨add_nonneg hμ (mul_nonneg hδ.le (M.likelihood_pos _).le),
      add_le_add hμ' (mul_le_of_le_one_right hδ.le (M.likelihood_le_one _))⟩
  have he : stoppingGap M n ω δ (k+1) - stoppingGap M n ω δ k =
      remainingWeight n (k+1) * (μ (k+1) - μ k) - eventWeight n (k+1) * (μ k + δ * L) := by
    simp only [stoppingGap, deadSum_succ, liveRemainder, eventWeight, Nat.add_sub_cancel,
      μ, L, show M.toSamplerData.likelihood = M.likelihood by rfl]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (eventWeight_succ_pos n k), abs_of_nonneg hb.1,
    abs_of_pos (show 0 < remainingWeight n (k+1) from Real.exp_pos _)]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (weight_le_one n _)).trans hm)
    (mul_le_mul (eventWeight_succ_le_mesh n k) hb.2 hb.1 (by positivity))).trans (by
      apply le_of_eq; ring)

/-- The strict test permits equality at all earlier events. At index zero
the live remainder alone is positive. No monotonicity of the row is used. -/
theorem stoppingGap_stopIndex_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {δ : ℝ} (hδ : 0 < δ) :
    |stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ)| ≤ (2+δ) / population n := by
  obtain ⟨hK,hlt⟩ := stopIndex_spec _ _ _ _ (stopExists_of_pos M n ω hδ)
  have hneg : stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ) < 0 := sub_neg.mpr hlt
  cases he : stopIndex M.toSamplerData n ω δ with
  | zero => omega
  | succ k =>
    have hp : 0 ≤ stoppingGap M n ω δ k := by
      by_cases hk : 1 ≤ k
      · apply sub_nonneg.mpr
        exact le_of_not_gt fun h => (Nat.not_succ_le_self k)
          (he.ge.trans (stopIndex_le_of_hit M.toSamplerData n ω δ hk h))
      · have hk0 : k = 0 := by omega
        subst k
        simpa [stoppingGap, deadSum, liveRemainder, remainingWeight,
          show M.toSamplerData.likelihood = M.likelihood by rfl] using
          (likelihoodMean_bounds M n ω 0).1
    rw [he] at hneg
    rw [abs_of_neg hneg]
    exact (neg_le_neg (sub_le_self _ hp)).trans
      ((neg_le_abs _).trans (stoppingGap_succ_sub_le M n ω k hδ))

/-- Deterministic uniform bound for the root-population overshoot. -/
theorem scaled_stoppingGap_stopIndex_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {δ : ℝ} (hδ : 0 < δ) :
    |Real.sqrt (population n) * stoppingGap M n ω δ (stopIndex M.toSamplerData n ω δ)| ≤
      (2+δ) * (1 / Real.sqrt (population n)) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (stoppingGap_stopIndex_le M n ω hδ)
    (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hN.le]

end NestedSampling
