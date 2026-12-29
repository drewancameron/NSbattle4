module

public import PotentialConvexity
public import ProposalSymmetry

/-! # Likelihood of a single raw proposal

By symmetry of the increments and convexity of the potential, at least
half of every symmetric displacement set gives no improvement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The distribution function of the proposed likelihood before acceptance. -/
def holdCDF (x : Point d) (a : ℝ) : ℝ :=
  M.proposal.real {e | M.likelihood (x+e) ≤ a}

theorem holdCDF_measurable :
    Measurable (fun z : Point d × ℝ => holdCDF M z.1 z.2) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hm : MeasurableSet {z : (Point d × ℝ) × Point d |
      M.likelihood (z.1.1+z.2) ≤ z.1.2} :=
    measurableSet_le (hL.comp (measurable_fst.fst.add measurable_snd)) measurable_fst.snd
  exact (measurable_measure_prodMk_left (ν := M.proposal) hm).ennreal_toReal

theorem holdCDF_mono (x : Point d) : Monotone (holdCDF M x) :=
  fun _ _ hab => measureReal_mono fun _ h => h.trans hab

theorem holdCDF_symm_half (x : Point d) {A : Set (Point d)} (hA : MeasurableSet A)
    (hs : ∀ e ∈ A, -e ∈ A) :
    M.proposal.real A / 2 ≤ M.proposal.real {e ∈ A | M.likelihood (x+e) ≤ M.likelihood x} := by
  let B := {e ∈ A | M.likelihood (x+e) ≤ M.likelihood x}
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hm : MeasurableSet B := hA.inter
    (measurableSet_le (hL.comp (measurable_const_add x)) measurable_const)
  have hp : M.proposal.real ((fun e => -e) ⁻¹' B) = M.proposal.real B :=
    congrArg ENNReal.toReal
      (M.toSamplerData.measurePreserving_neg_proposal.measure_preimage hm.nullMeasurableSet)
  have hin : A ⊆ B ∪ ((fun e => -e) ⁻¹' B) := by
    intro e he
    have hc := M.strictConvexOn_potential.convexOn.le_on_segment
      (mem_univ _) (mem_univ _) (midpoint_mem_segment (𝕜 := ℝ) (x+e) (x-e))
    rw [midpoint_add_sub,le_max_iff,sub_eq_add_neg] at hc
    have hf (y : Point d) (h : M.V x ≤ M.V y) : M.likelihood y ≤ M.likelihood x := by
      rw [← not_lt,M.likelihood_lt_iff_mass_lt,M.mass_lt_iff_potential_lt]
      exact h.not_gt
    exact hc.elim (fun h => Or.inl ⟨he,hf _ h⟩) (fun h => Or.inr ⟨hs e he,hf _ h⟩)
  have hh := (measureReal_mono (μ := M.proposal) hin).trans (measureReal_union_le ..)
  rw [hp] at hh
  change _ ≤ M.proposal.real B
  linarith only [hh]

theorem holdCDF_half (x : Point d) : 1/2 ≤ holdCDF M x (M.likelihood x) := by
  simpa [holdCDF] using holdCDF_symm_half M x MeasurableSet.univ (fun _ _ => mem_univ _)

end ParticleReview.Shrinking
