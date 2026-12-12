module

public import FixedNoise
public import PriorMass

/-! # Positivity of the current and revealed mass cutoffs -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace NestedSampling
variable {d : ℕ}

/-- For a fixed Lebesgue-null Borel set, every live label at every event avoids
the set on one full-probability event in the row's product law. -/
theorem ae_live_notMem (D : SamplerData d) (n : ℕ) (A : Set (Point d))
    (hA : MeasurableSet A) (hnull : volume A = 0) :
    ∀ᵐ ω ∂runLaw D n, ∀ k i, live D n ω k i ∉ A := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ?_
  have hmeas : MeasurableSet {ω : Noise D n | live D n ω k i ∉ A} :=
    (measurable_live D n k).eval hA.compl
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  apply (Measure.ae_ae_comm (p := fun X e => live D n (X, e) k i ∉ A) hmeas).mpr
  exact ae_of_all _ fun e =>
    (ae_live_notMem_of_fixed_noise D n k e A hA hnull).mono fun _ h => h i

/-- Both mass cutoffs are positive simultaneously for all event indices in a row. -/
theorem positiveCutoffs (M : Model d) : PositiveCutoffs M := by
  intro n
  have hA := measurableSet_eq_fun M.V_smooth.continuous.measurable (measurable_const (a := (0 : ℝ)))
  filter_upwards [ae_live_notMem M.toSamplerData n _ hA (M.volume_potential_level 0)] with ω hω
  have hpos (k : ℕ) (i : Label n) : 0 < M.mass (live M.toSamplerData n ω k i) := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
    exact fun h => hω k i ((M.mass_eq_zero_iff _).mp h.symm)
  intro k
  constructor
  · exact (hpos k 0).trans_le
      (Finset.le_sup' (fun i => M.mass (live M.toSamplerData n ω k i)) (Finset.mem_univ 0))
  · cases k with
    | zero => simp [revealedMass]
    | succ k =>
      simpa [revealedMass, deleted] using
        hpos k (victim M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1)

end NestedSampling
