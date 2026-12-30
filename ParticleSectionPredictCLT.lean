module

public import ParticleSectionRootClose

/-! # Uniform prediction of the birth drift for a direct section sampler

On the quiet and mesh events of the record concentration the conditional
mean of the next birth is within an explicit radius of the discrete inflow
and of its deterministic exponential centre, simultaneously at every event
through ⌊NH⌋. The radius tends to zero. No central limit theorem for the
sections is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]

variable {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j d : ℕ} {H A : ℝ}

omit [IsProbabilityMeasure π] in
private theorem strict_mass (hz : Measurable z) (hu : π.map z = unitDraw) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) : π.real {x | z x < a} = a := by
  change π.real (z ⁻¹' Iio a) = _
  rw [measureReal_def, ← Measure.map_apply hz measurableSet_Iio, hu,
    Mix.coin_true ⟨a,ha⟩, ENNReal.toReal_ofReal ha.1]

private theorem strict_change (hz : Measurable z) (hu : π.map z = unitDraw) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ 1) :
    |(∫ x in {x | z x < b}, f x ∂π) - ∫ x in {x | z x < a}, f x ∂π| ≤ b - a := by
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hc)
  have ht : {x | z x < a} ⊆ {x | z x < b} := fun _ h => lt_of_lt_of_le h hab
  rw [← setIntegral_sdiff hs hi.integrableOn ht, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hc x)).trans_eq ?_
  rw [measureReal_sdiff ht hs, strict_mass hz hu ha, strict_mass hz hu hb, one_mul]

private theorem ratio_gap {r e x y : ℝ} (he : 0 < e) (her : e ≤ r)
    (hxy : |x - y| ≤ r - e) (hy : |y| ≤ e) : |x / r - y / e| ≤ 2 * (r - e) / e := by
  have hr : 0 < r := he.trans_le her
  have hre := sub_nonneg.mpr her
  have h1 : x / r - y / e = (x - y) / r - y * (r - e) / (r * e) := by
    field_simp
    ring
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hr, abs_mul, abs_of_nonneg hre, abs_of_pos (mul_pos hr he)]
  have h2 : |x - y| / r ≤ (r - e) / e := div_le_div₀ hre hxy he her
  have h3 : |y| * (r - e) / (r * e) ≤ (r - e) / e := by
    rw [div_le_div_iff₀ (mul_pos hr he) he]
    nlinarith [mul_nonneg (mul_nonneg hre he.le) (sub_nonneg.mpr (hy.trans her))]
  have h4 : 2 * (r - e) / e = (r - e) / e + (r - e) / e := by ring
  rw [h4]
  exact add_le_add h2 h3

/-- The discrete inflow against its value on the exponential clock. -/
theorem inflow_gap (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    (hj : j ≤ NestedSampling.completed n H) :
    |inflow π z n j f - Real.exp (j / population n) *
      ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π| ≤
      2 * Real.exp H * H / population n := by
  have hn : 0 < population n := by unfold population; positivity
  have ht := event_time_le hH hj
  have hg := (le_abs_self _).trans (radius_gap hH hj)
  obtain ⟨e,he⟩ : ∃ e : ℝ, e = Real.exp (-(j:ℝ) / population n) := ⟨_,rfl⟩
  have hE : Real.exp (j / population n) = e⁻¹ := by
    rw [he, neg_div, Real.exp_neg, inv_inv]
  rw [← he] at hg ⊢
  have he0 : 0 < e := he ▸ Real.exp_pos _
  have hr1 := radius_le_one n j
  have her : e ≤ radius n j := by
    have h := inv_anti₀ (inv_pos.mpr (radius_pos n j)) (inv_radius_le_exp n j)
    rwa [inv_inv, hE, inv_inv] at h
  have hlow : Real.exp (-H) ≤ e := by
    rw [he, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg ht)
  have hu0 : e ∈ Icc (0:ℝ) 1 := ⟨he0.le,her.trans hr1⟩
  have hxy := strict_change hz hu hu0 ⟨(radius_pos n j).le,hr1⟩ her hf hb
  have hy : |∫ x in {x | z x < e}, f x ∂π| ≤ e := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun x _ => hb x)).trans_eq ?_
    rw [strict_mass hz hu hu0, one_mul]
  rw [inflow, hE, inv_mul_eq_div]
  refine (ratio_gap he0 her hxy hy).trans ?_
  calc
    2 * (radius n j - e) / e = 2 * ((radius n j - e) / e) := by ring
    _ ≤ 2 * ((H / population n) / Real.exp (-H)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (div_nonneg hH hn.le) hg (Real.exp_pos _) hlow) zero_le_two
    _ = _ := by
      rw [Real.exp_neg]
      field_simp

/-- Radius for the predicted birth mean against both reference drifts. -/
def predictRadius (n : ℕ) (H A : ℝ) :=
  driftFactor H * (5 * recordRadius n H A + H) / population n

theorem predictRadius_small (hH : 0 ≤ H) (A : ℝ) :
    Tendsto (fun n => predictRadius n H A) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => H / population n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hN).const_mul H
  have h := (((recordRadius_small hH A).const_mul 5).add hc).const_mul (driftFactor H)
  simp only [mul_zero, add_zero] at h
  refine h.congr fun n => ?_
  unfold predictRadius
  ring

/-- The conditional mean of birth j+1 given the first j events, against the
discrete inflow and against the exponential clock, at every event on the
horizon. -/
def PredictGood (π : Measure X) (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (n : ℕ) (H A : ℝ) (ζ : DirectNoise X Ω n) : Prop :=
  ∀ j ≤ NestedSampling.completed n H,
    |directPrediction μ z F f (Slice.past z F j ζ).2 - inflow π z n j f| ≤
      predictRadius n H A ∧
    |directPrediction μ z F f (Slice.past z F j ζ).2 - Real.exp (j / population n) *
      ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π| ≤ predictRadius n H A

namespace SectionRun

variable (S : SectionRun π μ ν D Q z F)
include S

/-- The realised drift at depth zero on the quiet and mesh events. -/
theorem predict (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (hA : 0 ≤ A)
    {ζ : DirectNoise X Ω n} (ho : ∀ j, PastOrdered z (Slice.past z F j ζ))
    (ha : ∀ j o, cut z (Slice.past z F j ζ).2 o ∈ Icc (0:ℝ) 1)
    (hg : ∀ j ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F j ζ)
      (sectionBudget n (NestedSampling.completed n H) (A * Real.log (population n))))
    (hq : Quiet π μ D Q z F f n (NestedSampling.completed n H) (noiseBudget n H A) ζ) :
    PredictGood π μ z F f n H A ζ := by
  intro j hj
  have hn : 0 < population n := by unfold population; positivity
  obtain ⟨h0,hb'',_,_⟩ := budget_bounds hH hA n
  have h1 : |directPrediction μ z F f (Slice.past z F j ζ).2 - inflow π z n j f| ≤
      driftFactor H * (5 * recordRadius n H A) / population n := by
    apply (S.predict_root hf hb hH h0 hb'' ho ha hg hq hj).trans_eq
    unfold recordRadius recordBudget
    ring
  have h3 := inflow_gap (π := π) S.rank S.uniform hf hb hH hj
  have h4 : driftFactor H * (5 * recordRadius n H A + H) =
      driftFactor H * (5 * recordRadius n H A) + 2 * Real.exp H * H + 2 * H := by
    unfold driftFactor
    ring
  have h5 : 0 ≤ Real.exp H * H := mul_nonneg (Real.exp_pos H).le hH
  refine ⟨h1.trans (div_le_div_of_nonneg_right (by linarith) hn.le),
    (abs_sub_le _ (inflow π z n j f) _).trans ((add_le_add h1 h3).trans ?_)⟩
  rw [predictRadius, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- One event carries the record, every pre-death cut and the birth drift. -/
theorem prediction_record (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (n : ℕ) :
    (directLaw π μ n).real {ζ | ¬ (RecordGood π z F f n H A ζ ∧
      PredictGood π μ z F f n H A ζ)} ≤ (2 + 4 * (H+1)^2) * population n ^ (-A) := by
  let k := NestedSampling.completed n H
  have hq := (quiet_tail π μ D Q S.rank S.draw hf hb n k
    (tiltN_bounds n).1 (tiltN_bounds n).2 (noiseBudget_log hH hA n)).trans
      (noiseBudget_tail hH hA n)
  have hg := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n k
    (A * Real.log (population n))
  rw [sectionBudget_tail] at hg
  rw [add_mul]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add hg hq))
  filter_upwards [S.ordered n,cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n]
    with ζ ho ha
  intro he
  by_contra hn
  have hm : ∀ j ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F j ζ)
      (sectionBudget n (NestedSampling.completed n H) (A * Real.log (population n))) :=
    fun j hj => by by_contra hc; exact hn (.inl ⟨j,hj,hc⟩)
  have hq' : Quiet π μ D Q z F f n (NestedSampling.completed n H) (noiseBudget n H A) ζ := by
    by_contra hc; exact hn (.inr hc)
  exact he ⟨S.close hf hb hH hA ho ha hm hq',S.predict hf hb hH hA ho ha hm hq'⟩

/-- The conditional mean of every birth through ⌊NH⌋ is within the radius of
the discrete inflow and of the exponential drift, off a set of polynomially
small probability. -/
theorem prediction (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (n : ℕ) :
    (directLaw π μ n).real {ζ | ¬ PredictGood π μ z F f n H A ζ} ≤
      (2 + 4 * (H+1)^2) * population n ^ (-A) := by
  have hs : {ζ : DirectNoise X Ω n | ¬ PredictGood π μ z F f n H A ζ} ⊆
      {ζ | ¬ (RecordGood π z F f n H A ζ ∧ PredictGood π μ z F f n H A ζ)} := by
    intro ζ h hc
    exact h hc.2
  exact (measureReal_mono hs).trans (S.prediction_record hf hb hH hA n)

/-- Uniform convergence in probability of the birth drift to the exponential
centre. -/
theorem prediction_tendsto (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H,
      ε < |directPrediction μ z F f (Slice.past z F j ζ).2 - Real.exp (j / population n) *
        ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π|}) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => (2 + 4 * (H+1)^2) * population n ^ (-(1:ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_neg_one, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hN).const_mul (2 + 4 * (H+1)^2)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hr
  filter_upwards [(predictRadius_small hH 1).eventually_lt_const hε] with n hn
  have hs : {ζ : DirectNoise X Ω n | ∃ j ≤ NestedSampling.completed n H,
      ε < |directPrediction μ z F f (Slice.past z F j ζ).2 - Real.exp (j / population n) *
        ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π|} ⊆
      {ζ | ¬ PredictGood π μ z F f n H 1 ζ} := by
    rintro ζ ⟨j,hj,h⟩ hc
    exact absurd ((hc j hj).2.trans hn.le) (not_le.mpr h)
  exact (measureReal_mono hs).trans (S.prediction hf hb hH zero_le_one n)

end SectionRun
end ParticleReview.Growing
