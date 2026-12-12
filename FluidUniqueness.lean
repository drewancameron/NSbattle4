module

public import FluidTrim
public import KernelComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Domination for the deterministic inflow equation -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace NestedSampling
variable {d : ℕ}

/-- The bounded Borel test formulation of D1 (10). The unit-mass trim condition
is imposed separately when the level path is a quantile. -/
structure BorelInflow (M : Model d) (H : ℝ) (ν : ℝ → Measure (Point d))
    (q : ℝ → ℝ) : Prop where
  finite : ∀ t ∈ Icc 0 H, IsFiniteMeasure (ν t)
  mass : ∀ t ∈ Icc 0 H, (ν t).real univ = 1 + t
  equation : ∀ t ∈ Icc 0 H, ∀ (f : Point d → ℝ), Measurable f → (∀ x, f x ∈ Icc 0 1) →
    IntervalIntegrable (fun s => ∫ x, cutTest M (q s) (replacementTest M (q s) f) x ∂ν s)
      volume 0 t ∧
    (∫ x, f x ∂ν t) = (∫ x, f x ∂M.prior) +
      ∫ s in 0..t, ∫ x, cutTest M (q s) (replacementTest M (q s) f) x ∂ν s

private theorem inflow_test (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) :
    Measurable (cutTest M a (replacementTest M a f)) ∧
    (∀ x, cutTest M a (replacementTest M a f) x ∈ Icc 0 1) ∧
    (∫ x, cutTest M a (replacementTest M a f) x ∂M.prior) ≤ ∫ x, f x ∂M.prior := by
  let A := {x | M.mass x < a}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hcut (g : Point d → ℝ) : cutTest M a g = A.indicator g := rfl
  have hpos (n : ℕ) : 0 ≤ (attemptTest M a)^[n] f := by
    induction n with
    | zero => exact fun x => (hb x).1
    | succ n ih => simpa only [Function.iterate_succ_apply'] using attemptTest_nonneg M a ih
  have habs (x) : |f x| ≤ 1 := by simpa only [abs_of_nonneg (hb x).1] using (hb x).2
  refine ⟨(measurable_iterate_attemptTest M a M.T hf).indicator hA, ?_, ?_⟩
  · intro x
    by_cases hx : M.mass x < a
    · simp only [cutTest, hx, ite_true]
      exact ⟨hpos M.T x, (le_abs_self _).trans (abs_iterate_attemptTest_le M a M.T habs x)⟩
    · simp [cutTest, hx]
  · rw [hcut, integral_indicator hA, integral_replacementTest_restrict M a hf habs]
    exact setIntegral_le_integral (.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ habs))
      (ae_of_all _ fun x => (hb x).1)

/-- D1 Lemma 4 on unit-interval Borel tests. The time-ordered remainder vanishes
at factorial rate, using only finite mass and the Borel inflow identity. -/
theorem BorelInflow.integral_le_exp (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂ν t) ≤ Real.exp t * ∫ x, f x ∂M.prior := by
  have estimate (n : ℕ) : ∀ u ∈ Icc 0 H, ∀ g : Point d → ℝ, Measurable g →
      (∀ x, g x ∈ Icc 0 1) → (∫ x, g x ∂ν u) ≤ Real.exp u * (∫ x, g x ∂M.prior) +
        (1 + H) * (u ^ n / n.factorial) := by
    induction n with
    | zero =>
      intro u hu g hg hgb
      let := h.finite u hu
      have hgI : Integrable g (ν u) := .of_bound hg.aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hgb x).1] using (hgb x).2)
      have hmono := integral_mono (μ := ν u) hgI (integrable_const (1 : ℝ)) (fun x => (hgb x).2)
      rw [integral_const, smul_eq_mul, mul_one, h.mass u hu] at hmono
      have hp := integral_nonneg (μ := M.prior) fun x => (hgb x).1
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      linarith [mul_nonneg (Real.exp_pos u).le hp, hu.2]
    | succ n ih =>
      intro u hu g hg hgb
      let P := ∫ x, g x ∂M.prior
      let K := fun s => cutTest M (q s) (replacementTest M (q s) g)
      obtain ⟨hInt, heq⟩ := h.equation u hu g hg hgb
      rw [heq]
      have hc : Continuous (fun s : ℝ => Real.exp s * P + (1 + H) * (s ^ n / n.factorial)) := by
        fun_prop
      calc
        _ ≤ P + ∫ s in 0..u, Real.exp s * P + (1 + H) * (s ^ n / n.factorial) := by
          apply add_le_add_right
          apply intervalIntegral.integral_mono_on hu.1 hInt (hc.intervalIntegrable 0 u)
          intro s hs
          obtain ⟨hm, hb', hp⟩ := inflow_test M (q s) hg hgb
          exact (ih s ⟨hs.1, hs.2.trans hu.2⟩ (K s) hm hb').trans
            (add_le_add_left (mul_le_mul_of_nonneg_left hp (Real.exp_pos s).le) _)
        _ = _ := by
          rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun s => Real.exp s * P) volume 0 u)
            (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun s : ℝ => (1 + H) * (s ^ n / n.factorial)) volume 0 u),
            intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_div, integral_exp, integral_pow]
          simp only [Real.exp_zero, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ,
            Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          dsimp [P]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
  have hlim := (Real.summable_pow_div_factorial t).tendsto_atTop_zero.const_mul (1 + H)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using hlim.const_add (Real.exp t * (∫ x, f x ∂M.prior)))
  exact fun n => estimate n t ht f hf hb

private theorem indicator_mem_unit (A : Set (Point d)) (x : Point d) :
    A.indicator (1 : Point d → ℝ) x ∈ Icc 0 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Measure form of the sharp exponential upper bound in D1 Lemma 4. -/
theorem BorelInflow.measure_le_exp (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) {t : ℝ} (ht : t ∈ Icc 0 H) :
    ν t ≤ (Real.exp t).toNNReal • M.prior := by
  let := h.finite t ht
  apply Measure.le_iff.mpr
  intro A hA
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (ν t).real A ≤ ((Real.exp t).toNNReal • M.prior).real A
  have hb := h.integral_le_exp M ht (f := A.indicator (1 : Point d → ℝ)) (measurable_const.indicator hA) (indicator_mem_unit A)
  simpa only [integral_indicator_one hA, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (Real.exp_pos t).le] using hb

theorem prior_mass_cut (M : Model d) {a : ℝ} (ha : a ∈ Icc 0 1) :
    M.prior.real {x | M.mass x < a} = a := by
  change M.prior.real (M.mass ⁻¹' Iio a) = a
  rw [← map_measureReal_apply M.measurable_mass measurableSet_Iio, M.map_mass,
    measureReal_def, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo, min_eq_left ha.2,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]

/-- The moving unit-mass quantile lies above the deterministic cutoff. -/
theorem BorelInflow.cutoff_lower (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) {t : ℝ} (ht : t ∈ Icc 0 H)
    (hq : q t ∈ Icc 0 1) (hunit : (ν t).real {x | M.mass x < q t} = 1) :
    r t ≤ q t := by
  let A := {x | M.mass x < q t}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hle := h.integral_le_exp M ht (f := A.indicator (1 : Point d → ℝ)) (measurable_const.indicator hA) (indicator_mem_unit A)
  simp only [integral_indicator_one hA] at hle
  rw [show (ν t).real A = 1 from hunit, show M.prior.real A = q t from prior_mass_cut M hq] at hle
  simpa [r, Real.exp_neg] using (inv_le_iff_one_le_mul₀ (Real.exp_pos t)).mpr (by rwa [mul_comm])

private theorem prior_cut_tail (M : Model d) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (∫ x in {x | M.mass x < a}, ({x | M.mass x < b}ᶜ).indicator (1 : Point d → ℝ) x ∂M.prior)
      = max (a-b) 0 := by
  let A := {x | M.mass x < a}
  let B := {x | M.mass x < b}
  have hB : MeasurableSet B := measurableSet_lt M.measurable_mass measurable_const
  rw [setIntegral_indicator hB.compl]
  simp only [Pi.one_apply, setIntegral_one_eq_measureReal]
  change M.prior.real (A ∩ Bᶜ) = _
  rw [← Set.sdiff_eq]
  rcases le_total b a with h | h
  · have hsub : B ⊆ A := fun x hx => lt_of_lt_of_le hx h
    rw [measureReal_sdiff (μ := M.prior) hsub hB, prior_mass_cut M ha,
      prior_mass_cut M hb, max_eq_left (sub_nonneg.mpr h)]
  · have hsub : A ⊆ B := fun x hx => lt_of_lt_of_le hx h
    rw [Set.sdiff_eq_empty.mpr hsub, measureReal_empty,
      max_eq_right (sub_nonpos.mpr h)]

private theorem inflow_tail_le (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) {s : ℝ} (hs : s ∈ Icc 0 H)
    (hq : q s ∈ Icc 0 1) {a : ℝ} (ha : a ∈ Icc 0 1) :
    let g := ({x | M.mass x < a}ᶜ).indicator (1 : Point d → ℝ)
    (∫ x, cutTest M (q s) (replacementTest M (q s) g) x ∂ν s) ≤
      Real.exp s * max (q s - a) 0 := by
  intro g
  have hm : Measurable g := measurable_const.indicator
    (measurableSet_lt M.measurable_mass measurable_const).compl
  obtain ⟨hK, hbK, _⟩ := inflow_test M (q s) hm (indicator_mem_unit _)
  have hle := h.integral_le_exp M hs hK hbK
  have hcut (f : Point d → ℝ) : cutTest M (q s) f = {x | M.mass x < q s}.indicator f := rfl
  have heq : (∫ x, cutTest M (q s) (replacementTest M (q s) g) x ∂M.prior) = max (q s - a) 0 := by
    rw [hcut, integral_indicator (measurableSet_lt M.measurable_mass measurable_const),
    integral_replacementTest_restrict M _ hm (C := 1) (fun x => by
      rw [abs_of_nonneg (indicator_mem_unit _ x).1]; exact (indicator_mem_unit _ x).2),
    prior_cut_tail M hq ha]
  exact heq ▸ hle

/-- A solution of the Borel inflow equation with a strict unit-mass trim has the
explicit cutoff at every time. Testing on the complement of the current cut
reduces uniqueness to a scalar Volterra inequality. -/
theorem BorelInflow.cutoff_eq (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) (hq : ∀ s ∈ Icc 0 H, q s ∈ Icc 0 1)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1)
    {t : ℝ} (ht : t ∈ Icc 0 H) : q t = r t := by
  let C := Real.exp H
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hr (s : ℝ) : Real.exp s * r s = 1 := by simp [r, Real.exp_neg]
  have lower (s : ℝ) (hs : s ∈ Icc 0 H) := h.cutoff_lower M hs (hq s hs) (hunit s hs)
  have estimate (n : ℕ) : ∀ u ∈ Icc 0 H,
      q u ≤ r u + (C * u)^n / n.factorial := by
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith [(hq u hu).2, Real.exp_pos (-u), show r u = Real.exp (-u) from rfl]
    | succ n ih =>
      intro u hu
      let A := {x | M.mass x < q u}
      let g := Aᶜ.indicator (1 : Point d → ℝ)
      have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
      let := h.finite u hu
      obtain ⟨hI, heq⟩ := h.equation u hu g (measurable_const.indicator hA.compl) (indicator_mem_unit _)
      have hval (μ : Measure (Point d)) [IsFiniteMeasure μ] : (∫ x, g x ∂μ) = μ.real univ - μ.real A := by
        rw [show g = Aᶜ.indicator (1 : Point d → ℝ) from rfl, integral_indicator_one hA.compl,
          measureReal_compl hA]
      rw [hval, hval, h.mass u hu, show (ν u).real A = 1 from hunit u hu,
        show M.prior.real A = q u from prior_mass_cut M (hq u hu), show M.prior.real univ = 1 by simp] at heq
      let F := fun s : ℝ => 1 - Real.exp s * r u + (C^(n+1) / n.factorial) * s^n
      have hF : Continuous F := by dsimp [F]; fun_prop
      have hcomp : (∫ s in 0..u, ∫ x, cutTest M (q s) (replacementTest M (q s) g) x ∂ν s) ≤
          ∫ s in 0..u, F s := by
        apply intervalIntegral.integral_mono_on hu.1 hI (hF.intervalIntegrable 0 u)
        intro s hs
        have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans hu.2⟩
        have hrs : r u ≤ r s := Real.exp_le_exp.mpr (neg_le_neg hs.2)
        have hE : 0 ≤ (C*s)^n / n.factorial := div_nonneg (pow_nonneg (mul_nonneg hC hs.1) _) (by positivity)
        have hmax : max (q s - q u) 0 ≤ (r s - r u) + (C*s)^n / n.factorial :=
          max_le (by linarith [ih s hsH, lower u hu]) (by linarith)
        calc
          _ ≤ Real.exp s * max (q s - q u) 0 := inflow_tail_le M h hsH (hq s hsH) (hq u hu)
          _ ≤ Real.exp s * ((r s - r u) + (C*s)^n / n.factorial) :=
            mul_le_mul_of_nonneg_left hmax (Real.exp_pos s).le
          _ ≤ Real.exp s * (r s - r u) + C * ((C*s)^n / n.factorial) := by
            rw [mul_add]
            exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsH.2) hE) _
          _ = F s := by rw [mul_sub, hr]; dsimp [F]; ring
      have hFI : (∫ s in 0..u, F s) = u - 1 + r u + (C*u)^(n+1) / (n+1).factorial := by
        dsimp only [F]
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_sub (intervalIntegrable_const) (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_exp,
          intervalIntegral.integral_const_mul, integral_pow, sub_mul, hr]
        simp only [Real.exp_zero, one_mul, sub_zero, smul_eq_mul, mul_one, zero_pow (Nat.succ_ne_zero _),
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
        ring
      linarith [hFI]
  have hlim := (Real.summable_pow_div_factorial (C*t)).tendsto_atTop_zero.const_add (r t)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim)
    (fun n => estimate n t ht)) (lower t ht)

/-- At the unit-mass cutoff the dominated live measure attains its upper bound
on the entire strict cut, giving D1 (20) as a measure identity. -/
theorem BorelInflow.trim_eq (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) (hq : ∀ s ∈ Icc 0 H, q s ∈ Icc 0 1)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    (ν t).restrict {x | M.mass x < q t} =
      (Real.exp t).toNNReal • M.prior.restrict {x | M.mass x < r t} := by
  let := h.finite t ht
  have hqr := h.cutoff_eq M hq hunit ht
  rw [← hqr, ← Measure.restrict_smul]
  apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_measure (h.measure_le_exp M ht) _)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((ν t).restrict _).real univ = ((_ • M.prior).restrict _).real univ
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, measureReal_nnreal_smul_apply,
    hunit t ht, prior_mass_cut M (hq t ht), Real.coe_toNNReal _ (Real.exp_pos _).le, hqr]
  simp [r, Real.exp_neg]

/-- The historical record of any unit-trim Borel inflow agrees with the explicit
record law on every unit-interval Borel test (in particular on all Borel sets). -/
theorem BorelInflow.integral_eq_fluidRecordMean (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) (hq : ∀ s ∈ Icc 0 H, q s ∈ Icc 0 1)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂ν t) = fluidRecordMean M t f := by
  have hB x : |f x| ≤ 1 := by simpa only [abs_of_nonneg (hb x).1] using (hb x).2
  rw [(h.equation t ht f hf hb).2, fluidRecordMean_eq_prior_add_inflow M ht.1 hf hB]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans ht.2⟩
  have hcut (g : Point d → ℝ) : cutTest M (q s) g = {x | M.mass x < q s}.indicator g := rfl
  dsimp only
  rw [hcut, integral_indicator (measurableSet_lt M.measurable_mass measurable_const),
    h.trim_eq M hq hunit hsH, h.cutoff_eq M hq hunit hsH, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
    fluidLiveMean_eq_setIntegral, div_eq_mul_inv]
  simp [r, Real.exp_neg, mul_comm]

/-- Uniqueness of the pair of record measures and cutoffs in the bounded-Borel
formulation, on the whole closed horizon. -/
theorem BorelInflow.unique (M : Model d) {H : ℝ} {ν₁ ν₂ : ℝ → Measure (Point d)}
    {q₁ q₂ : ℝ → ℝ} (h₁ : BorelInflow M H ν₁ q₁) (h₂ : BorelInflow M H ν₂ q₂)
    (hq₁ : ∀ s ∈ Icc 0 H, q₁ s ∈ Icc 0 1) (hq₂ : ∀ s ∈ Icc 0 H, q₂ s ∈ Icc 0 1)
    (hunit₁ : ∀ s ∈ Icc 0 H, (ν₁ s).real {x | M.mass x < q₁ s} = 1)
    (hunit₂ : ∀ s ∈ Icc 0 H, (ν₂ s).real {x | M.mass x < q₂ s} = 1)
    {t : ℝ} (ht : t ∈ Icc 0 H) : ν₁ t = ν₂ t ∧ q₁ t = q₂ t := by
  refine ⟨?_, (h₁.cutoff_eq M hq₁ hunit₁ ht).trans (h₂.cutoff_eq M hq₂ hunit₂ ht).symm⟩
  let := h₁.finite t ht
  let := h₂.finite t ht
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h1 := h₁.integral_eq_fluidRecordMean M hq₁ hunit₁ ht (f := A.indicator 1)
    (measurable_one.indicator hA) (indicator_mem_unit A)
  have h2 := h₂.integral_eq_fluidRecordMean M hq₂ hunit₂ ht (f := A.indicator 1)
    (measurable_one.indicator hA) (indicator_mem_unit A)
  change (ν₁ t).real A = (ν₂ t).real A
  simpa only [integral_indicator_one hA] using h1.trans h2.symm

/-- Density of the explicit historical record relative to the prior. -/
def recordDensity (M : Model d) (t : ℝ) (x : Point d) : ℝ :=
  if 0 < M.mass x then min (Real.exp t) (M.mass x)⁻¹ else Real.exp t

private theorem recordDensity_nonneg (M : Model d) (t : ℝ) (x : Point d) :
    0 ≤ recordDensity M t x := by
  unfold recordDensity
  split_ifs with h
  · exact le_min (Real.exp_pos _).le (inv_nonneg.mpr h.le)
  · exact (Real.exp_pos _).le

/-- Historical record measure with density h_t(z(x)) from D1 (20). -/
def fluidRecordLaw (M : Model d) (t : ℝ) : Measure (Point d) :=
  M.prior.withDensity (fun x => ((recordDensity M t x).toNNReal : ℝ≥0∞))

instance (M : Model d) (t : ℝ) : IsFiniteMeasure (fluidRecordLaw M t) := by
  apply isFiniteMeasure_withDensity
  have hbound (x : Point d) : ((recordDensity M t x).toNNReal : ℝ≥0∞) ≤
      ((Real.exp t).toNNReal : ℝ≥0∞) := by
    apply ENNReal.coe_le_coe.mpr
    apply Real.toNNReal_mono
    unfold recordDensity
    split_ifs
    · exact min_le_left ..
    · exact le_rfl
  apply ne_of_lt
  apply (lintegral_mono (μ := M.prior) hbound).trans_lt
  simp

/-- The explicit record law realizes the manuscript's record mean as an ordinary
integral against a finite measure. -/
theorem integral_fluidRecordLaw (M : Model d) (t : ℝ) (f : Point d → ℝ) :
    (∫ x, f x ∂fluidRecordLaw M t) = fluidRecordMean M t f := by
  have hm : Measurable (recordDensity M t) := Measurable.ite
    (measurableSet_lt measurable_const M.measurable_mass)
    (measurable_const.min M.measurable_mass.inv) measurable_const
  rw [fluidRecordLaw, integral_withDensity_eq_integral_smul hm.real_toNNReal]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (recordDensity_nonneg ..)]
  rfl

/-- The explicit historical path satisfies the same Borel inflow formulation
and all-time unit trim used in uniqueness. -/
theorem borelInflow_fluidRecordLaw (M : Model d) (H : ℝ) :
    BorelInflow M H (fluidRecordLaw M) r ∧
      ∀ t ∈ Icc 0 H, (fluidRecordLaw M t).real {x | M.mass x < r t} = 1 := by
  have hrec (s : ℝ) (g : Point d → ℝ) :
      (∫ x, cutTest M (r s) g x ∂fluidRecordLaw M s) = fluidLiveMean M s g := by
    rw [integral_fluidRecordLaw, fluidRecordMean_cutTest]
  refine ⟨⟨fun _ _ => inferInstance, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [← setIntegral_one_eq_measureReal, Measure.restrict_univ, integral_fluidRecordLaw,
      fluidRecordMean_eq_prior_add_inflow M ht.1 measurable_const (C := 1) (fun _ => by simp)]
    have hone (s : ℝ) : fluidLiveMean M s (replacementTest M (r s) (fun _ => 1)) =
        fluidLiveMean M s (fun _ => 1) :=
      fluidLiveMean_replacementTest M s measurable_const (C := 1) (fun _ => by simp)
    simp only [hone]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun s hs =>
      fluidLiveMean_one M ((uIcc_of_le ht.1 ▸ hs).1))]
    simp
  · intro t ht f hf hb
    have hB x : |f x| ≤ 1 := by simpa only [abs_of_nonneg (hb x).1] using (hb x).2
    simp only [hrec, integral_fluidRecordLaw]
    exact ⟨intervalIntegrable_fluidInflow M ht.1 hf hB,
      fluidRecordMean_eq_prior_add_inflow M ht.1 hf hB⟩
  · intro t ht
    rw [← integral_indicator_one (μ := fluidRecordLaw M t)
      (measurableSet_lt M.measurable_mass (measurable_const (a := r t)))]
    exact (hrec t 1).trans (fluidLiveMean_one M ht.1)

/-- Identification of any bounded-Borel inflow solution with the explicit
finite record measure and level, simultaneously on the closed horizon. -/
theorem BorelInflow.eq_fluidRecordLaw (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)}
    {q : ℝ → ℝ} (h : BorelInflow M H ν q) (hq : ∀ s ∈ Icc 0 H, q s ∈ Icc 0 1)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1) :
    ∀ t ∈ Icc 0 H, ν t = fluidRecordLaw M t ∧ q t = r t := by
  obtain ⟨hfluid, htrim⟩ := borelInflow_fluidRecordLaw M H
  intro t ht
  exact h.unique M hfluid hq (fun s hs =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩) hunit htrim ht

end NestedSampling
