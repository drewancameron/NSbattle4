module

public import ParticlePlateauEdge
public import ParticlePlateauMedian
public import ParticlePlateauPositive
public import ParticlePlateauTime

/-! # Terminal occupancy exactly at a bin edge

Strict clearance by the terminal grid point is the nonpositive half-line
for a centered clock measured with a later cap. Nondegeneracy matters at
this boundary. The result concerns absence at the terminal index only. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {m d : ℕ} {M : Model d} {S : RefreshSchedule M} {H : ℝ}

theorem terminal_clearance_half {E : Type*} [MeasurableSpace E] (P : RankPresentation S E)
    (hrev : S.Reversible) (hH : 0 < H) :
    Tendsto (fun n => (P.targetLaw n).real {ζ | P.targetHitSuccess H H n ζ = true})
      atTop (𝓝 (1/2)) := by
  have hv := Real.toNNReal_pos.mpr (clock_variance_pos S hrev hH)
  apply (half_of_gaussian_limit (edgeClockCLT P hrev hH.le) hv).congr
  intro n
  congr 1
  ext ζ
  have hn : 0 < Real.sqrt (population n) := by unfold population; positivity
  have hs (x : ℝ) : Real.sqrt (population n) * x ≤ 0 ↔ x ≤ 0 := by
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ hn (b := x) (c := 0))
  simp only [Set.mem_ofPred_eq, edgeClock, hs, sub_nonpos,
    P.targetHitSuccess_iff_time_le hH.le]

namespace Plateau.Weights
variable (w : Weights m) (P : RankPresentation S (Fin m × U)) (T : Fin M.T → w.Transition)

/-- Exactly at the state's left edge, terminal absence and terminal
presence are asymptotically equiprobable for every realization. -/
theorem state_edge_limit
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) (hedge : r H = w.left i) :
    Tendsto (fun n => (P.targetLaw n).real
      {ζ | ∀ j, (P.targetLive n ζ (completed n H) j).1 ≠ i}) atTop (𝓝 (1 / 2)) := by
  have hH : 0 < H := by
    have ht : r H < 1 := hedge.trans_lt
      ((lt_add_of_pos_right _ (w.pos i)).trans_le (w.right_le_one i))
    exact neg_lt_zero.mp (Real.exp_lt_one_iff.mp ht)
  obtain ⟨S₀,P₀,_,h₀,hr,_⟩ := w.exists_presentation M T
  apply w.state_edge_limit_of_clearance P T h i hedge
  exact (terminal_clearance_half P₀ hr hH).congr (w.clearance_probability_eq P₀ P T h₀ h H)

end Plateau.Weights
end ParticleReview
