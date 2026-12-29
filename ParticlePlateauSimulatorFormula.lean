module

public import ParticlePlateauSimulatorDraw

/-! # Pointwise formulas for the transition simulator

The strict upper endpoint skips every zero entry, including a run of zeros
at a cumulative probability. For an identity state matrix the coordinate
of the unconstrained attempt is exactly the new uniform. -/

@[expose] public section
noncomputable section
open Set
namespace ParticleReview.Plateau.Weights.Transition
variable {m : ℕ} {w : Weights m} (t : w.Transition)

def rowLeft (i j : Fin m) : ℝ := ∑ k ∈ Finset.univ.filter (· < j), t.K i k

private theorem left_destination (i : Fin m) (a : Fin (t.support i).card) :
    (t.rowWeights i).left a = t.rowLeft i (t.destination i a) := by
  simp only [left, rowLeft, Finset.sum_filter]
  apply Fintype.sum_of_injective _ (t.destination i).injective
  · intro j hj
    rw [destination, Finset.range_orderEmbOfFin] at hj
    have h : t.K i j = 0 := (t.nonneg i j).antisymm' (le_of_not_gt fun hp =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    simp [h]
  · intro b
    simp only [rowWeights, OrderEmbedding.lt_iff_lt]

/-- Direct inversion formula in terms of the original, possibly sparse row. -/
theorem sampleRow_spec (i : Fin m) {z : ℝ} (hz : z ∈ U) :
    let x := t.sampleRow i z
    0 < t.K i x.1 ∧ z ∈ Ico (t.rowLeft i x.1) (t.rowLeft i x.1 + t.K i x.1) ∧
      (x.2 : ℝ) = (z - t.rowLeft i x.1) / t.K i x.1 := by
  let y := (t.rowWeights i).decode z
  have hp := t.destination_pos i y.1
  have he : (t.rowWeights i).rank y = z := (t.rowWeights i).rank_decode hz
  have hmem := (t.rowWeights i).rank_bin y
  rw [he, t.left_destination] at hmem
  refine ⟨hp, hmem, ?_⟩
  change (y.2 : ℝ) = (z - t.rowLeft i (t.destination i y.1)) / t.K i (t.destination i y.1)
  rw [rank, t.left_destination] at he
  rw [eq_div_iff hp.ne', ← he, add_sub_cancel_left, mul_comm]
  rfl

theorem sampleRow_identity (w : Weights m) (i : Fin m) (u : U) :
    (identity w).sampleRow i u = (i,u) := by
  obtain ⟨hp,_,hu⟩ := (identity w).sampleRow_spec i u.property
  have hi : ((identity w).sampleRow i u).1 = i := by
    simp only [identity] at hp
    split at hp
    · exact Eq.symm (by assumption)
    · exact False.elim (lt_irrefl _ hp)
  have hzero : (identity w).rowLeft i i = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [identity, (Finset.mem_filter.mp hj).2.ne']
  rw [hi, hzero] at hu
  exact Prod.ext hi (Subtype.ext (by simpa [identity] using hu))

end ParticleReview.Plateau.Weights.Transition
