module

public import EvidenceEmpiricalTransitionLimit

/-! # Original-cloud quadrature at moving deterministic mass levels -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace NestedSampling
open EvidenceCalibration
variable {d : ℕ}

/-- A sequence of requested masses can approach either endpoint. The cut and
the quadrature both use the original initial positions in each row. -/
theorem recordedCutAverage_consistent_of_tendsto (M : Model d) {a : ℝ} {b : ℕ → ℝ}
    (ha : a ∈ Icc 0 1) (hb : ∀ n, b n ∈ Icc 0 1) (hba : Tendsto b atTop (𝓝 a))
    {g : Point d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |recordedCutAverage M ω.1 (b n) g -
      ∫ y, cutTest M a g y ∂M.prior|}) atTop (𝓝 0) := by
  have hB0 := (abs_nonneg _).trans (hB 0)
  let η := ε / (12*(B+1))
  have hη : 0 < η := by unfold η; positivity
  have he : B*(4*η+η) < ε/2 := by
    have hid : η*(12*(B+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hB0 hη.le]
  have hc := (cdf_consistent M hη).comp (tendsto_add_atTop_nat 2)
  have hi : Integrable (cutTest M a g) M.prior := (Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)).indicator
    (measurableSet_lt M.measurable_mass measurable_const (g := fun _ => a))
  have hm : Measurable (cutTest M a g) :=
    hg.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hl := hc.add (initial_liveMean_lln M.toSamplerData hm hi (half_pos hε))
  rw [add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [Metric.tendsto_nhds.mp hba η hη] with n hn
  rw [Real.dist_eq] at hn
  let E := {X : Label n → Point d | ∃ u ∈ Icc (0 : ℝ) 1, η ≤ |cdf (M.mass ∘ X) u-u|}
  refine (measure_mono ?_).trans ((measure_union_le (Prod.fst ⁻¹' E) _).trans
    (add_le_add (recordedInitial_outer_le M n E) (le_refl _)))
  intro ω hω
  by_contra hout
  have hG (u) (hu : u ∈ Icc (0 : ℝ) 1) : |cdf (M.mass ∘ ω.1) u-u| ≤ η :=
    le_of_not_ge fun h => hout (Or.inl ⟨u,hu,h⟩)
  have hd : |recordedCutAverage M ω.1 (b n) g - liveMean M.toSamplerData n ω 0 (cutTest M a g)| < ε/2 :=
    (recordedCutQuadrature_sub_level_le M ω.1 hη hB0 hG (hb n) ha
      (fun i => g (ω.1 i)) (fun i => hB (ω.1 i))).trans_lt
        ((mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hn.le) hB0).trans_lt he)
  have hz : |liveMean M.toSamplerData n ω 0 (cutTest M a g) - ∫ y, cutTest M a g y ∂M.prior| < ε/2 :=
    lt_of_not_ge fun h => hout (Or.inr h)
  exact (not_lt_of_ge hω) ((abs_sub_le _ _ _).trans_lt ((add_lt_add hd hz).trans_eq (add_halves ε)))

end NestedSampling
