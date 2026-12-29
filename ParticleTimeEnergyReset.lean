module

public import ParticleTimeReset
public import ParticleTimeEnergyDefs
import all ParticleTimeVolumeScale
import all ParticleTimeFreeBlock
import ParticleLateStopBracket
import StoppedPathDelta

/-! # Resetting to an eligible highest site on a completed prefix

A reset is an event of the full row and can continue after a hit.
One may require the tracked maximizing label to satisfy any specified
prefix condition, provided that some maximizing label satisfies it.
An auxiliary deterministic weight discharges the start condition of
the preparation estimate without conditioning on a future hit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem energy_reset_weight (n j : ℕ) (ω : Noise M.toSamplerData n) :
    j < stopIndex M.toSamplerData n ω (remainingWeight n (j+1)) := by
  let δ := remainingWeight n (j+1)
  have hδ : 0 < δ := exp_pos _
  have hv : remainingWeight n (stopIndex M.toSamplerData n ω δ) ≤ remainingWeight n (j+1) := by
    simpa only [index, PositivePayoff.likelihood_index, RefreshSchedule.gaussian_stopIndex]
      using weight_le (.gaussian M) hδ n ω
  rw [remainingWeight,remainingWeight,exp_le_exp] at hv
  have h := neg_le_neg_iff.mp ((div_le_div_iff_of_pos_right
    (by positivity : 0 < (n:ℝ)+2)).mp hv)
  exact Nat.cast_le.mp h

/-- A reset event given a choice of eligible maximizing labels. -/
def EnergyReset (D : ℝ) : Prop :=
  ∀ (n j : ℕ) (A : Set (Noise M.toSamplerData n)) (Q : Label n → Set (Noise M.toSamplerData n)),
    MeasurableSet[completedFiltration M.toSamplerData n j] A →
    (∀ i, MeasurableSet[completedFiltration M.toSamplerData n j] (Q i)) →
    (∀ ω ∈ A, ∃ i, wideBest M n i ω j ∧ ω ∈ Q i) →
    ∃ (i : Label n) (B : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n (j+(n+2+(n+2)))] B ∧
      2 * exp (-D*population n) * (runLaw M.toSamplerData n).real A ≤
        (runLaw M.toSamplerData n).real B ∧
      ∀ ω ∈ B, ω ∈ A ∧ ω ∈ Q i ∧ ∀ a,
        live M.toSamplerData n ω (j+(n+2+(n+2))) a = live M.toSamplerData n ω j i

theorem time_energy_reset : ∃ D : ℝ, 0 < D ∧ EnergyReset M D := by
  obtain ⟨b,hb,hr⟩ := time_reset M
  obtain ⟨D,hD,hd⟩ := volume_factorial hb
  refine ⟨D,hD,?_⟩
  intro n j A Q hA hQ hh
  let μ := runLaw M.toSamplerData n
  let I := fun i => A ∩ ({ω | wideBest M n i ω j} ∩ Q i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => μ.real (I i)) Finset.univ_nonempty
  have hs : A ⊆ ⋃ i, I i := by
    intro ω h
    obtain ⟨a,ha⟩ := hh ω h
    exact mem_iUnion.mpr ⟨a,h,ha⟩
  have hc : μ.real A ≤ population n * μ.real (I i) :=
    (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le I).trans
      ((Finset.sum_le_sum hi).trans_eq (by simp [Label, population, I, μ])))
  have hI : MeasurableSet[completedFiltration M.toSamplerData n j] (I i) :=
    hA.inter ((measurable_wideBest M n i j).inter (hQ i))
  have ht := hr n (show 0 < remainingWeight n (j+1) from exp_pos _) j i (I i) hI
    (fun ω _ => energy_reset_weight M n j ω) (fun _ h => h.2.1)
  let k := j+(n+2+(n+2))
  let B := I i ∩ {ω | ∀ a, live M.toSamplerData n ω k a = live M.toSamplerData n ω j i}
  refine ⟨i,B,?_,?_,fun _ h => ⟨h.1.1,h.1.2.2,h.2⟩⟩
  · have hj : j ≤ k := Nat.le_add_right ..
    have hF := (completedFiltration M.toSamplerData n).mono hj
    refine (hF _ hI).inter ?_
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_eq_fun ((measurable_pi_apply a).comp (Rare.live_completed M.toSamplerData n k))
      ((measurable_pi_apply i).comp ((Rare.live_completed M.toSamplerData n j).mono hF le_rfl))
  · refine le_trans ?_ ht
    have hn : 0 < population n := by unfold population; positivity
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*population n)).mp (hd n)]

theorem timeEnergyMax_eq_of_reset (E : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {x : Point d} (h : ∀ i, live M.toSamplerData n ω j i = x) :
    timeEnergyMax M E n ω j = E x := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => (congrArg E (h i)).le) ?_
  exact (congrArg E (h 0)).symm.le.trans (le_timeEnergyMax M E n ω j 0)

end ParticleReview.Shrinking
