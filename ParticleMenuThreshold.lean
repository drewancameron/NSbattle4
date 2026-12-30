module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Thresholds with no ambiguity at almost every time

A rule which selects a menu entry by comparing a statistic with a threshold is
discontinuous where the limiting statistic equals the threshold. For an
arbitrary measurable limit `g` of time, Lebesgue almost every threshold meets
the graph of `g` on a null set of times only. The graph is measurable, and each
of its sections at a fixed time is one point, so Fubini gives the claim. The
same holds for a threshold `u + h s` moving along a deterministic measurable
curve, in particular `u + (g s + c * s)`, and for countably many limits at
once. The exceptional thresholds are in fact countable, since their level sets
are disjoint with positive measure.

The gate is the strict comparison `b < x`. At a fixed time, row convergence in
probability to a limit different from the threshold makes the gate agree with
its limiting value with probability tending to one. No measurability of the
statistic and no normalisation of the row measures is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace ParticleReview.Menu

/-! ### Almost every threshold -/

section Threshold
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {μ : Measure ℝ}

/-- Fubini on the measurable graph. The offset measure has no atoms. Each
fixed time excludes the single offset `f s - h s`. -/
theorem ae_level_ne_add [SFinite ν] [SFinite μ] [NullSingletonClass μ] {f h : α → ℝ}
    (hf : Measurable f) (hh : Measurable h) : ∀ᵐ u ∂μ, ∀ᵐ s ∂ν, f s ≠ u + h s := by
  have hm : MeasurableSet {p : ℝ × α | f p.2 ≠ p.1 + h p.2} :=
    (measurableSet_eq_fun (hf.comp measurable_snd)
      (measurable_fst.add (hh.comp measurable_snd))).compl
  rw [Measure.ae_ae_comm hm]
  refine ae_of_all _ fun s => ?_
  have hs : {u : ℝ | ¬ f s ≠ u + h s} = {f s - h s} := by
    ext u
    simp only [ne_eq, not_not, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro e <;> linarith
  rw [ae_iff, hs]
  exact measure_singleton _

/-- The fixed threshold on a general time space. -/
theorem ae_level_ne [SFinite ν] [SFinite μ] [NullSingletonClass μ] {g : α → ℝ}
    (hg : Measurable g) : ∀ᵐ u ∂μ, ∀ᵐ s ∂ν, g s ≠ u := by
  simpa using ae_level_ne_add (ν := ν) (μ := μ) hg (measurable_const (a := (0:ℝ)))

/-- The level sets of `g` are disjoint, so only countably many have positive
measure. This needs no product measure. -/
theorem countable_bad_threshold [SFinite ν] {g : α → ℝ} (hg : Measurable g) :
    {u : ℝ | ¬ ∀ᵐ s ∂ν, g s ≠ u}.Countable := by
  refine (Measure.countable_meas_level_set_pos (μ := ν) hg).mono fun u hu => ?_
  rw [mem_ofPred_eq, ae_iff] at hu
  simp only [ne_eq, not_not] at hu
  exact pos_iff_ne_zero.mpr hu

/-- The same count for an offset of a deterministic measurable curve. -/
theorem countable_bad_threshold_add [SFinite ν] {f h : α → ℝ}
    (hf : Measurable f) (hh : Measurable h) :
    {u : ℝ | ¬ ∀ᵐ s ∂ν, f s ≠ u + h s}.Countable := by
  refine (countable_bad_threshold (ν := ν) (hf.sub hh)).mono ?_
  intro u hu hn
  refine hu ?_
  filter_upwards [hn] with s hs e
  exact hs (by simp only [Pi.sub_apply]; linarith)

/-- Countability gives the almost sure statement for every atomless
offset measure, with no finiteness assumption on it. -/
theorem ae_level_ne_of_countable [SFinite ν] [NullSingletonClass μ] {g : α → ℝ} (hg : Measurable g) :
    ∀ᵐ u ∂μ, ∀ᵐ s ∂ν, g s ≠ u :=
  ae_iff.mpr ((countable_bad_threshold (ν := ν) hg).measure_zero μ)

end Threshold

/-- Lebesgue almost every threshold differs from `g` at almost every time. -/
theorem ae_threshold {g : ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ b ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume : Measure ℝ), g s ≠ b :=
  ae_level_ne hg

/-- A threshold moving along a deterministic measurable curve. -/
theorem ae_threshold_add {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume : Measure ℝ), f s ≠ u + h s :=
  ae_level_ne_add hf hh

/-- The moving threshold `u + (g s + c * s)` with a deterministic measurable
part and a constant slope in time. -/
theorem ae_threshold_slope {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (c : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume : Measure ℝ), f s ≠ u + (g s + c * s) :=
  ae_threshold_add hf (hg.add (measurable_id.const_mul c))

/-- A straight threshold `u + c * s`. -/
theorem ae_threshold_line {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume : Measure ℝ), f s ≠ u + c * s :=
  ae_threshold_add hf (measurable_id.const_mul c)

/-- The fixed threshold for the drifted statistic `g s + c * s`. -/
theorem ae_threshold_drift {g : ℝ → ℝ} (hg : Measurable g) (c : ℝ) :
    ∀ᵐ b ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume : Measure ℝ), g s + c * s ≠ b :=
  ae_threshold (hg.add (measurable_id.const_mul c))

/-- One null set of thresholds serves a countable family of limits. -/
theorem ae_threshold_countable {ι : Type*} [Countable ι] {g : ι → ℝ → ℝ}
    (hg : ∀ i, Measurable (g i)) :
    ∀ᵐ b ∂(volume : Measure ℝ), ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), g i s ≠ b :=
  ae_all_iff.mpr fun i => ae_threshold (hg i)

/-- The countable version with moving thresholds, one curve for each limit. -/
theorem ae_threshold_add_countable {ι : Type*} [Countable ι] {f h : ι → ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) (hh : ∀ i, Measurable (h i)) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), f i s ≠ u + h i s :=
  ae_all_iff.mpr fun i => ae_threshold_add (hf i) (hh i)

/-- A property of Lebesgue almost every real holds somewhere in each
nonempty open interval. -/
theorem exists_mem_Ioo_of_ae {P : ℝ → Prop} (h : ∀ᵐ u ∂(volume : Measure ℝ), P u)
    {a b : ℝ} (hab : a < b) : ∃ u ∈ Ioo a b, P u := by
  by_contra hn
  have hsub : Ioo a b ⊆ {u | ¬ P u} := fun u hu hp => hn ⟨u, hu, hp⟩
  have h0 : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.mp h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- The unambiguous thresholds are dense, for any s-finite measure on any
measurable time space. -/
theorem dense_good_threshold {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {g : α → ℝ} (hg : Measurable g) : Dense {u : ℝ | ∀ᵐ s ∂ν, g s ≠ u} :=
  dense_iff_exists_between.mpr fun _ _ hab =>
    let ⟨u, hu, h⟩ := exists_mem_Ioo_of_ae (ae_level_ne_of_countable (ν := ν) hg) hab
    ⟨u, h, hu.1, hu.2⟩

/-- Every nonempty open interval contains an unambiguous threshold. -/
theorem good_threshold_between {g : ℝ → ℝ} (hg : Measurable g) {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, ∀ᵐ s ∂(volume : Measure ℝ), g s ≠ u :=
  exists_mem_Ioo_of_ae (ae_threshold hg) hab

theorem good_threshold_between_add {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, ∀ᵐ s ∂(volume : Measure ℝ), f s ≠ u + h s :=
  exists_mem_Ioo_of_ae (ae_threshold_add hf hh) hab

theorem good_threshold_between_slope {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, ∀ᵐ s ∂(volume : Measure ℝ), f s ≠ u + (g s + c * s) :=
  exists_mem_Ioo_of_ae (ae_threshold_slope hf hg c) hab

/-- One threshold in the interval for a countable family of limits. -/
theorem good_threshold_between_countable {ι : Type*} [Countable ι] {g : ι → ℝ → ℝ}
    (hg : ∀ i, Measurable (g i)) {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), g i s ≠ u :=
  exists_mem_Ioo_of_ae (ae_threshold_countable hg) hab

theorem good_threshold_between_add_countable {ι : Type*} [Countable ι] {f h : ι → ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) (hh : ∀ i, Measurable (h i)) {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), f i s ≠ u + h i s :=
  exists_mem_Ioo_of_ae (ae_threshold_add_countable hf hh) hab

/-! ### The gate -/

/-- The strict comparison of a statistic with the threshold. Equality gives `false`. -/
def gate (b x : ℝ) : Bool := decide (b < x)

@[simp] theorem gate_eq_true {b x : ℝ} : gate b x = true ↔ b < x := by simp [gate]

@[simp] theorem gate_eq_false {b x : ℝ} : gate b x = false ↔ x ≤ b := by simp [gate]

theorem measurable_gate (b : ℝ) : Measurable (gate b) := by
  refine measurable_to_bool ?_
  have h : gate b ⁻¹' {true} = Ioi b := by ext x; simp
  rw [h]
  exact measurableSet_Ioi

/-- Joint measurability in the threshold and the statistic. -/
theorem measurable_gate_prod : Measurable fun p : ℝ × ℝ => gate p.1 p.2 := by
  refine measurable_to_bool ?_
  have h : (fun p : ℝ × ℝ => gate p.1 p.2) ⁻¹' {true} = {p | p.1 < p.2} := by ext p; simp
  rw [h]
  exact measurableSet_lt measurable_fst measurable_snd

/-- A changed gate costs at least the distance from the limit to its threshold. -/
theorem abs_le_of_gate_ne' {b c x y : ℝ} (h : gate c y ≠ gate b x) :
    |x - b| ≤ |y - x| + |c - b| := by
  have h1 := le_abs_self (y - x)
  have h2 := neg_abs_le (y - x)
  have h3 := le_abs_self (c - b)
  have h4 := neg_abs_le (c - b)
  rcases lt_or_ge c y with hy | hy <;> rcases lt_or_ge b x with hx | hx
  · exact absurd (by simp [gate, hy, hx]) h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · exact absurd (by simp [gate, not_lt.mpr hy, not_lt.mpr hx]) h

theorem abs_le_of_gate_ne {b x y : ℝ} (h : gate b y ≠ gate b x) : |x - b| ≤ |y - x| := by
  simpa using abs_le_of_gate_ne' h

section Limit
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))

/-- At a fixed time, convergence in probability along the rows to a limit
away from the threshold fixes the gate with probability tending to one. -/
theorem gate_limit (X : ∀ n, Ω n → ℝ) {x b : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |X n ω - x|}) atTop (𝓝 0))
    (hxb : x ≠ b) :
    Tendsto (fun n => μ n {ω | gate b (X n ω) ≠ gate b x}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX _ (abs_pos.mpr (sub_ne_zero.mpr hxb))) (fun _ => zero_le)
    fun _ => measure_mono fun _ hω => abs_le_of_gate_ne hω

/-- The same with a threshold fitted on the row and consistent for `b`. -/
theorem gate_limit_moving (X B : ∀ n, Ω n → ℝ) {x b : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |X n ω - x|}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |B n ω - b|}) atTop (𝓝 0))
    (hxb : x ≠ b) :
    Tendsto (fun n => μ n {ω | gate (B n ω) (X n ω) ≠ gate b x}) atTop (𝓝 0) := by
  have hε : 0 < |x - b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hxb))
  have hs := (hX _ hε).add (hB _ hε)
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  have h := abs_le_of_gate_ne' hω
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
  linarith [hc.1, hc.2]

/-- An unambiguous threshold fixes the gate at almost every time. -/
theorem gate_limit_ae (X : ∀ n, Ω n → ℝ → ℝ) {g : ℝ → ℝ} {u : ℝ}
    (hu : ∀ᵐ s ∂(volume : Measure ℝ), g s ≠ u)
    (hX : ∀ᵐ s ∂(volume : Measure ℝ), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |X n ω s - g s|}) atTop (𝓝 0)) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      Tendsto (fun n => μ n {ω | gate u (X n ω s) ≠ gate u (g s)}) atTop (𝓝 0) := by
  filter_upwards [hu, hX] with s hs hc
  exact gate_limit μ (fun n ω => X n ω s) hc hs

/-- The moving threshold `u + h s` at almost every time. -/
theorem gate_limit_ae_add (X : ∀ n, Ω n → ℝ → ℝ) {f h : ℝ → ℝ} {u : ℝ}
    (hu : ∀ᵐ s ∂(volume : Measure ℝ), f s ≠ u + h s)
    (hX : ∀ᵐ s ∂(volume : Measure ℝ), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |X n ω s - f s|}) atTop (𝓝 0)) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      Tendsto (fun n => μ n {ω | gate (u + h s) (X n ω s) ≠ gate (u + h s) (f s)})
        atTop (𝓝 0) := by
  filter_upwards [hu, hX] with s hs hc
  exact gate_limit μ (fun n ω => X n ω s) hc hs

end Limit

end ParticleReview.Menu
