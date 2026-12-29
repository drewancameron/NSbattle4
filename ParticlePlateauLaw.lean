module

public import ParticlePlateauClock
public import ParticlePlateauOccupancyFluid
public import ParticlePlateauSimulatorFormula
public import ParticlePlateauTransfer
public import ParticlePlateauUpdate
public import ParticlePlateauWitness

/-! # Finite-state evidence on the explicit simulator

A reversible smooth realization supplies the limit. Equality of the full
labelled sequence laws transfers it to every implementation on the same
attempt space, including the single-uniform construction. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d a : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U))
  (T : Fin M.T → w.Transition) {H : ℝ}

/-- A target implementation needs the attempted kernel law at every seed.
Its smooth lift can choose arbitrary representatives of the requested ranks. -/
theorem simulatorCLT (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (hH : 0 ≤ H) (g : Fin a → Fin m → ℝ) :
    w.EvidenceLaw P H g (w.evidenceCov P T hH g) := by
  obtain ⟨S₀,P₀,_,h₀,hr,_⟩ := w.exists_presentation M T
  rw [w.evidenceCov_eq P P₀ T (h.1.trans h₀.1.symm) (h.2.1.trans h₀.2.1.symm)]
  exact w.evidenceLaw_transfer P₀ P T h₀ h (w.evidenceCLT P₀ T hr h₀ hH g)

/-- A constant coordinate has an identically zero covariance row, even
when other entries are signed or nonconstant. -/
theorem evidenceCov_constant (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (hH : 0 ≤ H) (g : Fin a → Fin m → ℝ) (u v : Fin a) {c : ℝ} (hu : ∀ j, g u j = c) :
    w.evidenceCov P T hH g u v = 0 := by
  have hc := (w.simulatorCLT P T h hH g).2.2.2.2.2 u v
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr
  intro n
  rw [show estimate P H (g u) n = fun _ => c by
    rw [show g u = fun _ => c from funext hu]; exact funext (estimate_constant P H c n),
    covariance_const_left, mul_zero]

/-- The clock representation on an explicit simulator can use any
reversible reference lift of its attempted kernels. -/
theorem simulator_clocks (w : Weights (m+1)) (P : RankPresentation S (Fin (m+1) × U))
    (T : Fin M.T → w.Transition)
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    {S₀ : RefreshSchedule M} (P₀ : RankPresentation S₀ (Fin (m+1) × U))
    (hr : S₀.Reversible) (h₀ : P₀.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (hH : 0 ≤ H)
    (g : Fin a → Fin (m+1) → ℝ) (hg : ∀ u i, jump (g u) i ≠ 0 → w.edgeTime i < H) :
    w.EvidenceLaw P H g (fun u v => w.jumpCov S₀ (g u) (g v)) := by
  have he : w.evidenceCov P₀ T hH g = fun u v => w.jumpCov S₀ (g u) (g v) :=
    funext fun u => funext fun v => w.evidenceCov_clocks P₀ hH T hr h₀
      (w.mass_eq_rank_of_realizes P₀ T h₀) g u v (hg u) (hg v)
  rw [← he]
  exact w.evidenceLaw_transfer P₀ P T h₀ h (w.evidenceCLT P₀ T hr h₀ hH g)

/-- P1 with no supplied smooth model. Each attempt uses only the uniform
component of its fresh block. The same row implementation works for every
fixed horizon and every finite list of real state marks. -/
theorem finiteStateCLT {t : ℕ} (ht : 0 < t) (T : Fin t → w.Transition) :
    ∃ (S : RefreshSchedule (witness t ht)) (P : RankPresentation S (Fin m × U)),
      P.Realizes w.prior w.comparison (fun i => (T i).kernel) ∧
      P.draw = (fun i => (T i).draw) ∧ P.mass = w.rank ∧
      ∀ {H : ℝ} (hH : 0 ≤ H) {a : ℕ} (g : Fin a → Fin m → ℝ),
        w.EvidenceLaw P H g (w.evidenceCov P T hH g) := by
  obtain ⟨S,P,he,h,hD⟩ := w.exists_rowSimulator (witness t ht) T
  refine ⟨S,P,h,hD,w.mass_eq_rank he,?_⟩
  intro H hH a g
  exact w.simulatorCLT P T h hH g

/-- Explicit simulator and a common reference schedule for the covariance
of all signed payoff lists. Each nonzero jump must have cleared in fluid
time strictly before H. No such condition is imposed by finiteStateCLT. -/
theorem finiteStateClockCLT (w : Weights (m+1)) {t : ℕ} (ht : 0 < t)
    (T : Fin t → w.Transition) :
    ∃ (S : RefreshSchedule (witness t ht)) (P : RankPresentation S (Fin (m+1) × U))
      (S₀ : RefreshSchedule (witness t ht)) (P₀ : RankPresentation S₀ (Fin (m+1) × U)),
      P.Realizes w.prior w.comparison (fun i => (T i).kernel) ∧
      P.draw = (fun i => (T i).draw) ∧ P.mass = w.rank ∧
      P₀.Realizes w.prior w.comparison (fun i => (T i).kernel) ∧ S₀.Reversible ∧
      (∀ n, (P.targetLaw n).map (P.targetSequence n) =
        (P₀.targetLaw n).map (P₀.targetSequence n)) ∧
      ∀ {H : ℝ}, 0 ≤ H → ∀ {a : ℕ} (g : Fin a → Fin (m+1) → ℝ),
        (∀ u i, jump (g u) i ≠ 0 → w.edgeTime i < H) →
        w.EvidenceLaw P H g (fun u v => w.jumpCov S₀ (g u) (g v)) := by
  obtain ⟨S,P,h,hD,hm,_⟩ := w.finiteStateCLT ht T
  obtain ⟨S₀,P₀,_,h₀,hr,_⟩ := w.exists_presentation (witness t ht) T
  refine ⟨S,P,S₀,P₀,h,hD,hm,h₀,hr,P.targetSequence_law_of_realizes P₀ h h₀,?_⟩
  intro H hH a g hg
  exact w.simulator_clocks P T h P₀ hr h₀ hH g hg

end ParticleReview.Plateau.Weights
