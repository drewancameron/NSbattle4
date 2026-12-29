module

public import ParticleFineHazard
public import ParticleModerateModeMissKernel
import all ParticleFineHazardStep
import all ParticleE2Volume
import KernelComparison
import FluidUniqueness

/-! # Entrance hazard for a Borel set inside the strict cut

Every partial walk applied to the indicator of a Borel set inside the
strict q-cut has restricted prior integral equal to the prior mass of
the set. From a seed outside the set and inside the closed q-cut, the
full replacement enters with probability T g(0)/p(x) times that mass,
with relative error O(q^(1/d)). The set may have prior mass zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d}

private theorem band_indicator_bound (A : Set (Point d)) (y : Point d) :
    |A.indicator (fun _ => (1:ℝ)) y| ≤ 1 := by
  by_cases hy : y ∈ A <;> simp [hy]

private theorem band_iterate_nonneg (q : ℝ) (A : Set (Point d)) (j : ℕ) :
    0 ≤ (attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ))) := by
  induction j with
  | zero => exact fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact attemptTest_nonneg M q ih

/-- Every partial walk enters a Borel set inside the peak cut with
probability at most a constant times the prior mass per attempt,
uniformly in the seed and the cutoff. -/
theorem band_iterate_kernel :
    ∃ D : ℝ, 0 < D ∧ ∀ A : Set (Point d), MeasurableSet A →
      (∀ y ∈ A, M.mass y < r 1) → ∀ (j : ℕ) (q : ℝ) (u : Point d),
      ((attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ)))) u ≤
        A.indicator (fun _ => (1:ℝ)) u + j * D * M.prior.real A := by
  obtain ⟨c,hc,hp⟩ := rare_density_lower M
  let Q := (M.toSamplerData.proposalDensityBound : ℝ)
  have hQ : 0 ≤ Q := NNReal.coe_nonneg _
  refine ⟨Q / c + 1,by positivity,?_⟩
  intro A hA hs j q u
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have h0 : 0 ≤ f := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have bf (y) : |f y| ≤ 1 := band_indicator_bound A y
  have hπ : (∫ y, A.indicator M.p y) = M.prior.real A := by
    rw [integral_indicator hA]
    change _ = (volume.withDensity (fun y => ENNReal.ofReal (M.p y))).real A
    rw [withDensity_real_apply _ hA, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => (M.p_pos y).le) M.p_smooth.continuous.aestronglyMeasurable]
  have hi := (M.integrable_priorDensity.indicator hA).const_mul (1 / c)
  have hle (y) : f y ≤ 1 / c * A.indicator M.p y := by
    by_cases hy : y ∈ A
    · simp only [f,indicator_of_mem hy,one_div,inv_mul_eq_div]
      exact (one_le_div hc).mpr (hp y (hs y hy))
    · simp [f,hy]
  have hfi : Integrable f volume := hi.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 y)]; exact hle y)
  have hint : (∫ y, f y) ≤ 1 / c * M.prior.real A := by
    refine (integral_mono hfi hi hle).trans_eq ?_
    rw [integral_const_mul,hπ]
  have hπ0 : 0 ≤ M.prior.real A := measureReal_nonneg
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  refine (iterate_attemptTest_le_spatialEnvelope M q j hf h0 bf hfi u).trans
    (add_le_add le_rfl ?_)
  calc (j:ℝ) * Q * ∫ y, f y ≤ j * Q * (1 / c * M.prior.real A) :=
        mul_le_mul_of_nonneg_left hint (mul_nonneg hj hQ)
    _ = j * (Q / c) * M.prior.real A := by ring
    _ ≤ j * (Q / c + 1) * M.prior.real A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hj) hπ0

/-- The restricted prior is invariant, so every partial walk of the
indicator keeps the prior mass of the set as its integral. -/
theorem band_integral {q : ℝ} {A : Set (Point d)} (hA : MeasurableSet A)
    (hs : ∀ y ∈ A, M.mass y < q) (j : ℕ) :
    (∫ y in {y | M.mass y < q},
      ((attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ)))) y ∂M.prior) = M.prior.real A := by
  rw [integral_iterate_attemptTest_restrict M q j (measurable_const.indicator hA)
    (band_indicator_bound A),integral_indicator hA,Measure.restrict_restrict hA,
    inter_eq_left.mpr (show A ⊆ {y | M.mass y < q} from fun y hy => hs y hy),integral_const,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,mul_one]

/-- One further attempt from any seed u: the increment of a partial
walk of the indicator is c times the prior mass, up to the variation
of the move density and a rejection term proportional to q. -/
theorem band_attempt_step {q c η : ℝ} {u : Point d} {A : Set (Point d)}
    (hA : MeasurableSet A) (hs : ∀ y ∈ A, M.mass y < q) (hq : q ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (he : 0 ≤ η)
    (h : ∀ y, M.mass y < q →
      |priorMoveFactor M M.toSamplerData.proposalDensity u y - c| ≤ η) (j : ℕ) :
    let f := (attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ)))
    |attemptTest M q f u - f u - c * M.prior.real A| ≤
      η * M.prior.real A + (c+η) * |f u| * q := by
  intro f
  have hf : Measurable f :=
    measurable_iterate_attemptTest M q j (measurable_const.indicator hA)
  have bf : ∀ y, |f y| ≤ 1 := abs_iterate_attemptTest_le M q j (band_indicator_bound A)
  have hn : ∀ y, 0 ≤ f y := band_iterate_nonneg M q A j
  let S := {y | M.mass y < q}
  have hS : MeasurableSet S := measurableSet_lt M.measurable_mass measurable_const
  let w := priorMoveFactor M M.toSamplerData.proposalDensity u
  have hw : Measurable w :=
    measurable_priorMoveFactor M M.toSamplerData.measurable_proposalDensity u
  have hμ : (M.prior.restrict S).real univ = q := by
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact prior_mass_cut M hq
  rw [attemptTest_eq_prior_quadrature M M.toSamplerData.measurable_proposalDensity
    M.toSamplerData.proposalDensity_nonneg M.toSamplerData.proposal_eq_withDensity q u hf bf,
    add_sub_cancel_left]
  change |(∫ y, S.indicator (fun y => w y * (f y - f u)) y ∂M.prior) - _| ≤ _
  rw [integral_indicator hS]
  exact fine_integral_step hw hf bf hn hc he ((ae_restrict_mem hS).mono h)
    (band_integral M hA hs j) hμ

private theorem band_walk_error {q c C D : ℝ} {A : Set (Point d)}
    (hA : MeasurableSet A) (hs : ∀ y ∈ A, M.mass y < q) (hq0 : 0 < q) (hq : q ≤ 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : ∀ (j : ℕ) (v : Point d), ((attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ)))) v ≤
      A.indicator (fun _ => (1:ℝ)) v + j * D * M.prior.real A)
    {u : Point d} (hu : u ∉ A)
    (h : ∀ y, M.mass y < q → |priorMoveFactor M M.toSamplerData.proposalDensity u y - c| ≤
      C * q^(1/(d:ℝ))) (j : ℕ) (hj : j ≤ M.T) :
    |((attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ)))) u - j*c*M.prior.real A| ≤
      j * (C + (c+C) * (M.T * D)) * q^(1/(d:ℝ)) * M.prior.real A := by
  set t := M.prior.real A with ht'
  have ht : 0 ≤ t := measureReal_nonneg
  have hz : A.indicator (fun _ => (1:ℝ)) u = 0 := indicator_of_notMem hu _
  induction j with
  | zero => simp [hu]
  | succ j ih =>
    let f := (attemptTest M q)^[j] (A.indicator (fun _ => (1:ℝ)))
    let ρ := q^(1/(d:ℝ))
    have hd : 1 ≤ (d:ℝ) := by
      exact_mod_cast Nat.one_le_of_lt (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    have hρ : 0 < ρ := Real.rpow_pos_of_pos hq0 _
    have hρ₁ : q ≤ ρ := by
      simpa only [div_one,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq
        (one_div_le_one_div_of_le zero_lt_one hd)
    have hρ₂ : ρ ≤ 1 := Real.rpow_le_one hq0.le hq (by positivity)
    have hj' := (Nat.le_succ j).trans hj
    have hf : |f u| ≤ M.T * D * t := by
      rw [abs_of_nonneg (band_iterate_nonneg M q A j u)]
      have he := hp j u
      rw [hz,zero_add] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hD) ht)
    have hs' : |attemptTest M q f u - f u - c*t| ≤
        C*ρ*t + (c+C) * (M.T * D * t) * ρ := by
      refine (band_attempt_step M hA hs ⟨hq0.le,hq⟩ hc (mul_nonneg hC hρ.le) h j).trans ?_
      exact add_le_add le_rfl (mul_le_mul
        (mul_le_mul (add_le_add le_rfl (mul_le_of_le_one_right hC hρ₂)) hf
          (abs_nonneg _) (by positivity)) hρ₁ hq0.le (by positivity))
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    have he : attemptTest M q f u - (j+1:ℝ)*c*t =
        attemptTest M q f u - f u - c*t + (f u - j*c*t) := by ring
    rw [he]
    refine (abs_add_le ..).trans ((add_le_add hs' (ih hj')).trans_eq ?_)
    unfold ρ
    ring

/-- The entrance probability of the full replacement into a Borel set
inside the strict q-cut, from any seed outside the set and inside the
closed q-cut. The error is relative to the prior mass of the set,
which may vanish. -/
theorem band_walk_hazard (M : Model d) {x : Point d} (hx : M.V x = 0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ {q : ℝ}, 0 < q → q ≤ b →
      ∀ {A : Set (Point d)}, MeasurableSet A → (∀ y ∈ A, M.mass y < q) →
      ∀ u, u ∉ A → M.mass u ≤ q →
      |replacementTest M q (A.indicator (fun _ => (1:ℝ))) u - fineRate M x * M.prior.real A| ≤
        C * q^(1/(d:ℝ)) * M.prior.real A := by
  obtain ⟨C,hC,h⟩ := fine_factor_bound M hx
  obtain ⟨D,hD,hp⟩ := band_iterate_kernel M
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  let c := M.toSamplerData.proposalDensity 0 / M.p x
  have hc : 0 ≤ c := div_nonneg (M.toSamplerData.proposalDensity_nonneg _) (M.p_pos _).le
  have hT : 0 < (M.T : ℝ) := Nat.cast_pos.mpr M.T_pos
  have hr : r 1 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)
  refine ⟨M.T * (C + (c+C) * (M.T * D)),min b (r 1),by positivity,
    lt_min hb (Real.exp_pos _),?_⟩
  intro q hq0 hqb A hA hs u hu hu'
  have hq1 : q ≤ r 1 := hqb.trans (min_le_right ..)
  have hm := hb' (show q ∈ Ioc (0:ℝ) b from ⟨hq0,hqb.trans (min_le_left ..)⟩)
  exact band_walk_error M hA hs hq0 (hq1.trans hr.le) hc hC.le hD.le
    (fun j v => hp A hA (fun y hy => (hs y hy).trans_le hq1) j q v)
    hu (fun y hy => hm u y hu' hy.le) M.T le_rfl

end ParticleReview.Shrinking
