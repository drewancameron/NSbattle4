module

public import ParticlePlateauBase

/-! # Reversible proposals on augmented finite states

The attempted move samples a state from the given row and an independent
uniform coordinate. Even a diagonal transition refreshes the coordinate.
Detailed balance is checked on arbitrary measurable subsets of the product.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Plateau.Weights
variable {m : ℕ}

/-- A single attempt's transition matrix. Irreducibility is unnecessary. -/
structure Transition (w : Weights m) where
  K : Fin m → Fin m → ℝ
  nonneg : ∀ i j, 0 ≤ K i j
  stochastic : ∀ i, ∑ j, K i j = 1
  balance : ∀ i j, w.p i * K i j = w.p j * K j i

namespace Transition
variable {w : Weights m} (t : w.Transition)

def row (i : Fin m) : Measure (Fin m) :=
  Measure.sum fun j => ENNReal.ofReal (t.K i j) • Measure.dirac j

instance (i : Fin m) : IsProbabilityMeasure (t.row i) := by
  constructor
  simp only [row, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => t.nonneg i j), t.stochastic, ENNReal.ofReal_one]

/-- The attempted destination, before the strict test against the victim. -/
def kernel : Kernel (Fin m × U) (Fin m × U) :=
  ⟨fun x => (t.row x.1).prod uniform,
    (measurable_of_finite (fun i => (t.row i).prod uniform)).comp measurable_fst⟩

theorem kernel_apply (x : Fin m × U) : t.kernel x = (t.row x.1).prod uniform := rfl

instance : IsMarkovKernel t.kernel := by
  constructor
  intro x
  rw [t.kernel_apply]
  infer_instance

theorem kernel_apply_set (x : Fin m × U) {B : Set (Fin m × U)} (hB : MeasurableSet B) :
    t.kernel x B = ∑ j, ENNReal.ofReal (t.K x.1 j) * uniform (Prod.mk j ⁻¹' B) := by
  rw [t.kernel_apply, Measure.prod_apply hB]
  simp only [row, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, tsum_fintype]

/-- Conditional on any seed, the proposed state and coordinate are independent. -/
theorem kernel_state_coord (x : Fin m × U) (j : Fin m) (C : Set U) :
    t.kernel x ({j} ×ˢ C) = ENNReal.ofReal (t.K x.1 j) * uniform C := by
  rw [t.kernel_apply, Measure.prod_prod]
  simp [row, Set.indicator]

/-- The flux through a pair of measurable sets splits over state pairs.
Both endpoint factors are lengths of the corresponding coordinate sections. -/
theorem flux {A B : Set (Fin m × U)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, t.kernel x B ∂w.prior =
      ∑ i, ∑ j, ENNReal.ofReal (w.p i * t.K i j) *
        uniform (Prod.mk i ⁻¹' A) * uniform (Prod.mk j ⁻¹' B) := by
  rw [← lintegral_indicator hA, prior,
    lintegral_prod _ (((t.kernel.measurable_coe hB).indicator hA).aemeasurable)]
  simp only [stateLaw, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsec : MeasurableSet (Prod.mk i ⁻¹' A) :=
    hA.preimage (measurable_const.prodMk measurable_id)
  have hi : (fun u : U => A.indicator (fun x => t.kernel x B) (i, u)) =
      (Prod.mk i ⁻¹' A).indicator (fun _ => (t.row i).prod uniform B) := rfl
  rw [hi, lintegral_indicator_const hsec, Measure.prod_apply hB]
  simp only [row, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, tsum_fintype, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (w.pos i).le]
  ac_rfl

theorem reversible : t.kernel.IsReversible w.prior := by
  intro A B hA hB
  rw [t.flux hA hB, t.flux hB hA, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [t.balance i j, mul_right_comm]

/-- An identity transition on the original finite space. -/
def identity (w : Weights m) : w.Transition where
  K i j := if i = j then 1 else 0
  nonneg i j := by split <;> simp
  stochastic i := by simp
  balance i j := by
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]

/-- Staying in the same state still proposes a fresh coordinate. -/
theorem kernel_identity (w : Weights m) (x : Fin m × U) :
    (identity w).kernel x = uniform.map (Prod.mk x.1) := by
  rw [kernel_apply, ← Measure.dirac_prod]
  have hrow : (identity w).row x.1 = Measure.dirac x.1 := by
    ext s
    simp [row, identity, apply_ite ENNReal.ofReal]
  rw [hrow]

end Transition
end ParticleReview.Plateau.Weights
