module

public import ParticleIntrinsicRank
public import ParticleIntrinsicTail

/-! # Bounded trims of a square-integrable radial mark

Assume the mark is square integrable and bounded outside a strict cut
of positive mass. Truncate inside that cut at a growing threshold. Centre
the residual by subtracting its mean times the normalised indicator of
the cut. This preserves the integral and gives pointwise and mean-square
convergence. In the application the cut lies below the crossing rank.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open NestedSampling.RankPresentation

namespace ParticleReview.Intrinsic

/-- Every strict positive reciprocal cut has positive radial mass. -/
theorem radial_cut_pos {c : ℝ} (hc : 0 < c) :
    0 < radial.real {t : ℝ | 1 / (1 + max 0 t) < c} := by
  have hb : (0:ℝ) ≤ 1 / c := by positivity
  have ht : radial.real (Ioi (1/c)) = 1 / (1 + 1/c) := by
    rw [radial,Measure.real,Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
    exact HeavyTail.prior_tail hb
  have hs : Ioi (1/c) ⊆ {t : ℝ | 1 / (1 + max 0 t) < c} := by
    intro t ht
    have h0 : 1/c < max 0 t := lt_of_lt_of_le ht (le_max_right _ _)
    have hp : 0 < max 0 t := hb.trans_lt h0
    change 1 / (1 + max 0 t) < c
    rw [div_lt_iff₀ (by positivity)]
    have : 1 < max 0 t * c := by rwa [div_lt_iff₀ hc] at h0
    nlinarith
  calc (0:ℝ) < 1 / (1 + 1/c) := by positivity
    _ = radial.real (Ioi (1/c)) := ht.symm
    _ ≤ _ := measureReal_mono hs

theorem radial_trim {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f radial)
    (h2 : Integrable (fun t => f t ^ 2) radial) {c : ℝ} (hc : 0 < c)
    (hb : ∃ B : ℝ, ∀ t : ℝ, c ≤ 1 / (1 + max 0 t) → |f t| ≤ B) :
    ∃ u : ℕ → ℝ → ℝ, (∀ k, Measurable (u k) ∧ (∃ B : ℝ, ∀ t, |u k t| ≤ B) ∧
      Integrable (fun t => (f t - u k t)^2) radial ∧ (∫ t, (f t - u k t) ∂radial) = 0 ∧
      (∀ t, c ≤ 1 / (1 + max 0 t) → f t - u k t = 0)) ∧
      Tendsto (fun k => ∫ t, (f t - u k t)^2 ∂radial) atTop (𝓝 0) ∧
      ∀ t, Tendsto (fun k => f t - u k t) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb
  let A : Set ℝ := {t | 1 / (1 + max 0 t) < c}
  have hA : MeasurableSet A := measurableSet_lt (measurable_const.div
    (measurable_const.add (measurable_const.max measurable_id))) measurable_const
  let m : ℝ := radial.real A
  have hm : 0 < m := radial_cut_pos hc
  let S (k : ℕ) : Set ℝ := A ∩ {t | (k:ℝ) < |f t|}
  have hS (k : ℕ) : MeasurableSet (S k) :=
    hA.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf))
  let one : ℝ → ℝ := A.indicator fun _ => (1:ℝ)
  have hone : Measurable one := measurable_const.indicator hA
  have ione : Integrable one radial := (integrable_const (1:ℝ)).indicator hA
  have mone : (∫ t, one t ∂radial) = m := by
    change (∫ t, A.indicator (fun _ => (1:ℝ)) t ∂radial) = m
    rw [integral_indicator_const _ hA,smul_eq_mul,mul_one]
  let a (k : ℕ) : ℝ := ∫ t, (S k).indicator f t ∂radial
  let q (k : ℕ) : ℝ := ∫ t, (S k).indicator (fun t => f t ^ 2) t ∂radial
  let r (k : ℕ) (t : ℝ) : ℝ := (S k).indicator f t - a k / m * one t
  have hr (k : ℕ) : Measurable (r k) :=
    (hf.indicator (hS k)).sub (measurable_const.mul hone)
  have hfl : MemLp f 2 radial := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h2
  have r2 (k : ℕ) : Integrable (fun t => r k t ^ 2) radial :=
    ((hfl.indicator (hS k).nullMeasurableSet).sub
      (((memLp_const (1:ℝ)).indicator hA.nullMeasurableSet).const_mul (a k / m))).integrable_sq
  have hfar (t : ℝ) : ∀ᶠ k : ℕ in atTop, t ∉ S k := by
    obtain ⟨n,hn⟩ := exists_nat_ge |f t|
    filter_upwards [eventually_ge_atTop n] with k hk ht
    exact absurd ht.2 (not_lt.mpr (hn.trans (by exact_mod_cast hk)))
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := radial)
      (F := fun (k : ℕ) t => (S k).indicator f t) (f := fun _ => (0:ℝ)) (fun t => ‖f t‖)
      (fun k => (hf.indicator (hS k)).aestronglyMeasurable) hi.norm
      (fun k => ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
      (ae_of_all _ fun t => tendsto_const_nhds.congr' ((hfar t).mono fun k hk =>
        (indicator_of_notMem hk _).symm))
    simpa using h
  have hq : Tendsto q atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := radial)
      (F := fun (k : ℕ) t => (S k).indicator (fun t => f t ^ 2) t) (f := fun _ => (0:ℝ))
      (fun t => ‖f t ^ 2‖)
      (fun k => ((hf.pow_const 2).indicator (hS k)).aestronglyMeasurable) h2.norm
      (fun k => ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
      (ae_of_all _ fun t => tendsto_const_nhds.congr' ((hfar t).mono fun k hk =>
        (indicator_of_notMem hk _).symm))
    simpa using h
  have hpt (k : ℕ) (t : ℝ) : r k t ^ 2 ≤
      2 * (S k).indicator (fun t => f t ^ 2) t + 2 * (a k / m)^2 * one t := by
    have hx : (S k).indicator (fun t => f t ^ 2) t = (S k).indicator f t ^ 2 := by
      by_cases h : t ∈ S k
      · rw [indicator_of_mem h,indicator_of_mem h]
      · rw [indicator_of_notMem h,indicator_of_notMem h,zero_pow two_ne_zero]
    have hy : one t ^ 2 = one t := by
      by_cases h : t ∈ A
      · simp [one,indicator_of_mem h]
      · simp [one,indicator_of_notMem h]
    rw [hx]
    change ((S k).indicator f t - a k / m * one t)^2 ≤ _
    nlinarith [sq_nonneg ((S k).indicator f t + a k / m * one t)]
  have hup (k : ℕ) : (∫ t, r k t ^ 2 ∂radial) ≤ 2 * q k + 2 * (a k / m)^2 * m := by
    have h := integral_mono (r2 k) (((h2.indicator (hS k)).const_mul 2).add
      (ione.const_mul (2 * (a k / m)^2))) (hpt k)
    simp only [Pi.add_apply] at h
    rwa [integral_add ((h2.indicator (hS k)).const_mul 2) (ione.const_mul _),
      integral_const_mul,integral_const_mul,mone] at h
  refine ⟨fun k t => f t - r k t,fun k => ⟨hf.sub (hr k),⟨|B| + k + |a k / m|,fun t => ?_⟩,
    ?_,?_,fun t ht => ?_⟩,?_,?_⟩
  · change |f t - r k t| ≤ _
    by_cases hta : t ∈ A
    · have h1 : one t = 1 := indicator_of_mem hta _
      by_cases hts : t ∈ S k
      · have h : f t - r k t = a k / m := by
          change f t - ((S k).indicator f t - a k / m * one t) = _
          rw [indicator_of_mem hts,h1]
          ring
        rw [h]
        linarith [abs_nonneg B,Nat.cast_nonneg (α := ℝ) k]
      · have hk : |f t| ≤ k := not_lt.mp fun h => hts ⟨hta,h⟩
        have h : f t - r k t = f t + a k / m := by
          change f t - ((S k).indicator f t - a k / m * one t) = _
          rw [indicator_of_notMem hts,h1]
          ring
        rw [h]
        linarith [abs_add_le (f t) (a k / m),abs_nonneg B]
    · have hts : t ∉ S k := fun h => hta h.1
      have h : f t - r k t = f t := by
        change f t - ((S k).indicator f t - a k / m * one t) = _
        rw [indicator_of_notMem hts,show one t = 0 from indicator_of_notMem hta _]
        ring
      rw [h]
      linarith [hB t (not_lt.mp hta),le_abs_self B,Nat.cast_nonneg (α := ℝ) k,
        abs_nonneg (a k / m)]
  · simpa only [sub_sub_cancel] using r2 k
  · simp only [sub_sub_cancel]
    change (∫ t, ((S k).indicator f t - a k / m * one t) ∂radial) = 0
    rw [integral_sub (hi.indicator (hS k)) (ione.const_mul _),integral_const_mul,mone]
    change a k - a k / m * m = 0
    rw [div_mul_cancel₀ _ hm.ne',sub_self]
  · have hta : t ∉ A := not_lt.mpr ht
    have hts : t ∉ S k := fun h => hta h.1
    change f t - (f t - ((S k).indicator f t - a k / m * one t)) = 0
    rw [indicator_of_notMem hts,show one t = 0 from indicator_of_notMem hta _]
    ring
  · simp only [sub_sub_cancel]
    have hlim : Tendsto (fun k => 2 * q k + 2 * (a k / m)^2 * m) atTop (𝓝 0) := by
      have h := ((hq.const_mul 2).add
        ((((ha.div_const m).pow 2).const_mul 2).mul_const m))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => integral_nonneg fun t => sq_nonneg _) hup
  · intro t
    simp only [sub_sub_cancel]
    have h : Tendsto (fun k => (S k).indicator f t) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((hfar t).mono fun k hk => (indicator_of_notMem hk _).symm)
    simpa only [zero_div,zero_mul,sub_zero] using h.sub ((ha.div_const m).mul_const (one t))

end ParticleReview.Intrinsic
