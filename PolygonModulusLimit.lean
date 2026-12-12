module

public import FixedGridTimeModulus
public import RightPathModulus

/-! # G5.31 on varying rows: polygon errors and uniform modulus in row L² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling

theorem timeModulus_mono {H : ℝ} {f : ClockInterval H → ℝ}
    (hb : ∃ B : ℝ, ∀ t, |f t| ≤ B) {δ η : ℝ} (h : δ ≤ η) :
    timeModulus f δ ≤ timeModulus f η :=
  timeModulus_le (timeModulus_nonneg hb _) fun _ _ hδ => dist_le_timeModulus hb (hδ.trans_le h)

/-- Cell lengths are measured on the actual row with population n+2. -/
theorem tendsto_two_div_population : Tendsto (fun n : ℕ => 2 / (population n)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)

variable {H : ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)}

/-- The ordered modulus limit bounds any measurable nonnegative error dominated
by the raw modulus at mesh width 2/N. This includes the full sup interpolation error. -/
theorem lpNorm_tendsto_zero_of_mesh_modulus
    (w : ∀ n, Ω n → ClockInterval H → ℝ) (hb : ∀ n ω, ∃ B : ℝ, ∀ t, |w n ω t| ≤ B)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      MemLp (fun ω => timeModulus (w n ω) δ) 2 (μ n) ∧ lpNorm (fun ω => timeModulus (w n ω) δ) 2 (μ n) ≤ ε)
    {E : ∀ n, Ω n → ℝ}
    (hE : ∀ n ω, |E n ω| ≤ timeModulus (w n ω) (2 / population n)) :
    Tendsto (fun n => lpNorm (E n) 2 (μ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδn⟩ := (eventually_mem_nhdsWithin.and (hw (ε/2) (by positivity))).exists
  filter_upwards [tendsto_two_div_population.eventually_lt_const hδ, hδn] with n hn h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
  have he (ω) := (hE n ω).trans (timeModulus_mono (hb n ω) hn.le)
  exact ((lpNorm_mono_real h.1 he).trans h.2).trans_lt (by linarith)

/-- A modulus estimate for a raw coordinate transfers to its continuous polygon.
The fixed radius is chosen before the row limit. -/
theorem polygon_timeModulus_lpNorm_of_raw {ι : Type*} (i : ι) (w : ∀ n, Ω n → ℝ → ι → ℝ)
    (hb : ∀ n ω, ∃ B : ℝ, ∀ t : ClockInterval H, |w n ω t i| ≤ B)
    (hm : ∀ n δ, Measurable (fun ω => timeModulus (fun t : ClockInterval H =>
      polygon H (n+2) (w n ω) t i) δ))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval H => w n ω t i) δ
      MemLp X 2 (μ n) ∧ lpNorm X 2 (μ n) ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Y := fun ω => timeModulus (fun t : ClockInterval H => polygon H (n+2) (w n ω) t i) δ
      MemLp Y 2 (μ n) ∧ lpNorm Y 2 (μ n) ≤ ε := by
  obtain ⟨η,hη,hηn⟩ := (eventually_mem_nhdsWithin.and (hw ε hε)).exists
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < η/2 by
    change 0 < η at hη; positivity))] with δ hδ
  filter_upwards [tendsto_two_div_population.eventually_lt_const (show 0 < η/2 by
    change 0 < η at hη; positivity),hηn] with n hn h
  intro Y
  have hN : 0 < n+2 := by omega
  have hden : ((n+2 : ℕ) : ℝ) = population n := by simp [population]
  have hle (ω) : |Y ω| ≤ timeModulus (fun t : ClockInterval H => w n ω t i) η := by
    have hY : 0 ≤ Y ω := Real.iSup_nonneg fun _ => dist_nonneg
    rw [abs_of_nonneg hY]
    apply (timeModulus_polygon_le hN (w n ω) i (hb n ω) δ).trans
    apply timeModulus_mono (hb n ω)
    rw [hden]
    linarith
  exact ⟨h.1.mono' (hm n δ).aestronglyMeasurable (ae_of_all _ hle), (lpNorm_mono_real h.1 hle).trans h.2⟩

end NestedSampling
