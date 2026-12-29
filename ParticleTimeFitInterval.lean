module

public import ParticleTimeFitCoverage
import Mathlib.Probability.CDF

/-! # Finite endpoints for the inverted time pivot

For interior probability thresholds the acceptance interval is nonempty
and bounded on every stream. Taking the extreme accepted times allows
flat parts of the fitted distribution function. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {α β : ℝ}

/-- Invert the fitted law at any fixed parameter triple on the row. -/
theorem mesh_fit_interval (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (z : ℝ × ℝ × ℝ)
    (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : ℝ, l ≤ r ∧
      {s : ℝ | (meshFitLaw M z : Measure ℝ).real
        (Ioi ((population n)^peakExponent M * (s - firstHitTime M (δ n) n ω))) ∈ Icc α β} =
        Icc l r := by
  let Q := (meshFitLaw M z : Measure ℝ)
  let f := fun s : ℝ => Q.real (Ioi ((population n)^peakExponent M *
    (s - firstHitTime M (δ n) n ω)))
  let S := {s : ℝ | f s ∈ Icc α β}
  let g := fun y : ℝ => y / (population n)^peakExponent M + firstHitTime M (δ n) n ω
  have hg (y : ℝ) : f (g y) = 1 - cdf Q y := by
    have hn : 0 < population n := by unfold population; positivity
    change Q.real (Ioi ((population n)^peakExponent M *
      (y / (population n)^peakExponent M + firstHitTime M (δ n) n ω -
        firstHitTime M (δ n) n ω))) = _
    rw [add_sub_cancel_right, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne',
      ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot Q).eventually_lt_const (sub_pos.mpr hβ)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop Q).eventually_const_lt (sub_lt_self 1 hα)).exists
  have h₁ : β < f (g a) := by rw [hg]; linarith only [ha]
  have h₂ : f (g b) < α := by rw [hg]; linarith only [hb]
  have hm : Antitone f := mesh_fit_antitone M δ n ω z
  have hab : g a ≤ g b :=
    le_of_not_gt fun h => (h₂.trans_le hle).not_ge (h₁.le.trans (hm h.le))
  have hc : Continuous f :=
    (meshTimeUpper_continuous M hdim).comp
      ((continuous_const.mul (continuous_id'.sub continuous_const)).prodMk continuous_const)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' hab hc.continuousOn
    (show α ∈ Icc (f (g b)) (f (g a)) from ⟨h₂.le,hle.trans h₁.le⟩)
  have hne : S.Nonempty := ⟨s,hs.ge,hs.le.trans hle⟩
  have hsub : S ⊆ Icc (g a) (g b) := by
    intro y hy
    exact ⟨le_of_not_gt fun h => h₁.not_ge ((hm h.le).trans hy.2),
      le_of_not_gt fun h => h₂.not_ge (hy.1.trans (hm h.le))⟩
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.preimage hc) hsub
  obtain ⟨l,hl⟩ := hcomp.exists_isLeast hne
  obtain ⟨r,hr⟩ := hcomp.exists_isGreatest hne
  exact ⟨l,r,hl.2 hr.1,Subset.antisymm (fun _ h => ⟨hl.2 h,hr.2 h⟩)
    (fun _ h => ⟨hr.1.1.trans (hm h.2),(hm h.1).trans hl.1.2⟩)⟩

/-- The set of accepted candidate crossings is a closed interval with
finite endpoints. The thresholds may coincide. -/
theorem mesh_time_interval (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : ℝ, l ≤ r ∧
      {s : ℝ | meshTimeUpper M δ (fun _ => s) n ω ∈ Icc α β} = Icc l r :=
  mesh_fit_interval M hdim δ n ω (timeFitEstimate M δ n ω) hα hle hβ

/-- Measurability of the extreme accepted times follows from antitonicity
and measurability of each fixed-candidate test. -/
theorem measurable_interval_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ → Ω → ℝ) (hm : ∀ s, Measurable (f s))
    (hanti : ∀ ω, Antitone fun s => f s ω)
    (hI : ∀ ω, ∃ l r : ℝ, l ≤ r ∧ {s : ℝ | f s ω ∈ Icc α β} = Icc l r) :
    ∃ l r : Ω → ℝ, Measurable l ∧ Measurable r ∧
      ∀ ω, l ω ≤ r ω ∧ {s : ℝ | f s ω ∈ Icc α β} = Icc (l ω) (r ω) := by
  choose l r h using hI
  have mem (ω : Ω) (s : ℝ) :
      f s ω ∈ Icc α β ↔ s ∈ Icc (l ω) (r ω) :=
    Set.ext_iff.mp (h ω).2 s
  refine ⟨l,r,measurable_of_Iic ?_,measurable_of_Ici ?_,h⟩
  · intro s
    have he : l ⁻¹' Iic s = f s ⁻¹' Iic β := by
      ext ω
      have ha := (mem ω (l ω)).mpr (left_mem_Icc.mpr (h ω).1)
      have ho := hanti ω
      change l ω ≤ s ↔ f s ω ≤ β
      exact ⟨fun hs => (ho hs).trans ha.2,fun hs => le_of_not_gt fun hlt =>
        hlt.not_ge ((mem ω s).mp ⟨ha.1.trans (ho hlt.le),hs⟩).1⟩
    exact he.symm ▸ (hm s) measurableSet_Iic
  · intro s
    have he : r ⁻¹' Ici s = f s ⁻¹' Ici α := by
      ext ω
      have ha := (mem ω (r ω)).mpr (right_mem_Icc.mpr (h ω).1)
      have ho := hanti ω
      change s ≤ r ω ↔ α ≤ f s ω
      exact ⟨fun hs => ha.1.trans (ho hs),fun hs => le_of_not_gt fun hlt =>
        hlt.not_ge ((mem ω s).mp ⟨hs,(ho hlt.le).trans ha.2⟩).2⟩
    exact he.symm ▸ (hm s) measurableSet_Ici

/-- Measurable endpoints on the original row. The equality of sets also
covers flat intervals of the fitted distribution at either threshold. -/
theorem mesh_time_measurable_interval (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ)
    (n : ℕ) (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : Noise M.toSamplerData n → ℝ, Measurable l ∧ Measurable r ∧
      ∀ ω, l ω ≤ r ω ∧
        {s : ℝ | meshTimeUpper M δ (fun _ => s) n ω ∈ Icc α β} = Icc (l ω) (r ω) :=
  measurable_interval_of_antitone (fun s => meshTimeUpper M δ (fun _ => s) n)
    (fun _ => measurable_meshTimeUpper M hdim δ _ n) (mesh_time_upper_antitone M δ n)
    (fun ω => mesh_time_interval M hdim δ n ω hα hle hβ)

end ParticleReview.Shrinking
