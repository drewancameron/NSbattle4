module

public import ParticlePlateauRank

/-! # One uniform for both coordinates of an attempted move

Discard zero entries of the transition row in their original order. The
positive entries define bins. The bin containing the input gives the next
state, and its rescaled position gives the fresh coordinate. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Plateau.Weights.Transition

variable {m : ℕ} {w : Weights m} (t : w.Transition)

def support (i : Fin m) : Finset (Fin m) := Finset.univ.filter (0 < t.K i ·)

def destination (i : Fin m) : Fin (t.support i).card ↪o Fin m :=
  (t.support i).orderEmbOfFin rfl

theorem destination_pos (i : Fin m) (a : Fin (t.support i).card) :
    0 < t.K i (t.destination i a) :=
  (Finset.mem_filter.mp ((t.support i).orderEmbOfFin_mem rfl a)).2

private theorem zero_off (i j : Fin m) (h : j ∉ range (t.destination i)) : t.K i j = 0 := by
  rw [destination, Finset.range_orderEmbOfFin] at h
  exact (t.nonneg i j).antisymm' (le_of_not_gt fun hp =>
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))

def rowWeights (i : Fin m) : Weights (t.support i).card where
  p a := t.K i (t.destination i a)
  pos := t.destination_pos i
  total := by
    rw [← t.stochastic i]
    exact Fintype.sum_of_injective _ (t.destination i).injective _ _ (t.zero_off i) (fun _ => rfl)

theorem map_destination (i : Fin m) :
    (t.rowWeights i).stateLaw.map (t.destination i) = t.row i := by
  ext B hB
  rw [Measure.map_apply (measurable_of_finite _) hB, stateLaw, row,
    Measure.sum_apply _ ((measurable_of_finite _) hB), Measure.sum_apply _ hB,
    tsum_fintype, tsum_fintype]
  apply Fintype.sum_of_injective _ (t.destination i).injective
  · intro j hj
    simp [t.zero_off i j hj]
  · intro a
    simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator]
    rfl

/-- Unconstrained attempt from state i driven only by the supplied uniform z. -/
def sampleRow (i : Fin m) : ℝ → Fin m × U :=
  Prod.map (t.destination i) id ∘ (t.rowWeights i).decode

theorem measurable_sampleRow (i : Fin m) : Measurable (t.sampleRow i) :=
  ((measurable_of_finite _).prodMap measurable_id).comp (t.rowWeights i).measurable_decode

theorem map_sampleRow (i : Fin m) : unitDraw.map (t.sampleRow i) = (t.row i).prod uniform := by
  rw [sampleRow, unitDraw, ← Measure.map_map ((measurable_of_finite _).prodMap measurable_id)
    (t.rowWeights i).measurable_decode, map_decode, prior,
    ← Measure.map_prod_map _ _ (measurable_of_finite _) measurable_id, t.map_destination,
    Measure.map_id]

end ParticleReview.Plateau.Weights.Transition
