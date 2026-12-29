module

public import ParticleRareAttemptsBound
public import ParticleRareHistory
public import CutoffDynamics

/-! # Accepted attempts after reaching a small mass

The event block with index k generates birth k+1. A window starting
after k completed events therefore reads blocks k through k+m-1.
The bound holds on any event known after the first k births. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Rare
variable {d : ℕ} (M : Model d) (n : ℕ)

def count (k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  accepted M (live M.toSamplerData n ω k) (ω.2 k)

def window (k m : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑ j ∈ Finset.range m, count M n (k+j) ω

theorem count_mem (k : ℕ) (ω : Noise M.toSamplerData n) :
    count M n k ω ∈ Icc (0:ℝ) M.T := ⟨accepted_nonneg M _ _, accepted_le M _ _⟩

theorem measurable_count (k : ℕ) : Measurable (count M n k) :=
  (measurable_accepted M n).comp ((measurable_live _ n k).prodMk measurable_snd.eval)

theorem integrable_count (k : ℕ) : Integrable (count M n k) (runLaw M.toSamplerData n) :=
  .of_bound (measurable_count M n k).aestronglyMeasurable M.T (ae_of_all _ fun ω =>
    (Real.norm_of_nonneg (count_mem M n k ω).1).trans_le (count_mem M n k ω).2)

theorem window_mem (k m : ℕ) (ω : Noise M.toSamplerData n) :
    window M n k m ω ∈ Icc (0:ℝ) (m * (M.T : ℝ)) :=
  ⟨Finset.sum_nonneg fun _ _ => (count_mem M n _ ω).1,
    (Finset.sum_le_sum fun _ _ => (count_mem M n _ ω).2).trans_eq (by simp)⟩

theorem window_one_le (k m : ℕ) (ω : Noise M.toSamplerData n) (h : window M n k m ω ≠ 0) :
    1 ≤ window M n k m ω := by
  obtain ⟨j,hj,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (accepted_one_le M _ _ hn).trans
    (Finset.single_le_sum (f := fun i => count M n (k+i) ω)
      (fun _ _ => (count_mem M n _ ω).1) hj)

/-- A zero window means every birth copies its selected survivor. -/
theorem window_zero_copy {k m : ℕ} {ω : Noise M.toSamplerData n}
    (h : window M n k m ω = 0) {j : ℕ} (hj : j < m) :
    let X := live M.toSamplerData n ω (k+j)
    let e := ω.2 (k+j)
    birth M.toSamplerData n ω (k+j+1) =
      X ((victim M.toSamplerData X e.1).succAbove e.2.1) := by
  have hz : count M n (k+j) ω = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i => count M n (k+i) ω) (fun _ _ => (count_mem M n _ ω).1)).mp h j
      (Finset.mem_range.mpr hj)
  exact accepted_zero_copy M _ _ hz

theorem window_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ (n k m : ℕ)
      (A : Set (Noise M.toSamplerData n)), MeasurableSet[completedFiltration M.toSamplerData n k] A →
      (∀ ω ∈ A, currentMass M n ω k ≤ r b) →
      (∫ ω in A, window M n k m ω ∂runLaw M.toSamplerData n) ≤
        ∫ _ in A, (m:ℝ) * (C * M.T * r b) ∂runLaw M.toSamplerData n := by
  obtain ⟨C,hC,h⟩ := accepted_bound M
  refine ⟨C,hC,fun b hb n k m A hA hq => ?_⟩
  have hm : MeasurableSet A := (completedFiltration M.toSamplerData n).le k _ hA
  have hbnd (X : Label n → Point d) (e : EventNoise M.toSamplerData n) :
      |accepted M X e| ≤ M.T :=
    (abs_of_nonneg (accepted_nonneg M X e)).trans_le (accepted_le M X e)
  have hi (j : ℕ) :
      (∫ ω in A, count M n (k+j) ω ∂runLaw M.toSamplerData n) ≤
        ∫ _ in A, C * M.T * r b ∂runLaw M.toSamplerData n := by
    have hkj := Nat.le_add_right k j
    unfold count
    rw [setIntegral_event M n (k+j) (accepted M) (measurable_accepted M n) hbnd
      ((completedFiltration M.toSamplerData n).mono hkj _ hA)]
    refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
    · exact ae_of_all _ fun _ => integral_nonneg fun _ => accepted_nonneg M _ _
    filter_upwards [ae_restrict_mem hm] with ω hω
    exact h b hb n _ fun i => (mass_live_le_currentMass M n ω _ i).trans
      ((antitone_currentMass M n ω hkj).trans (hq ω hω))
  unfold window
  rw [integral_finsetSum _ (fun i _ => (integrable_count M n (k+i)).integrableOn)]
  exact (Finset.sum_le_sum fun j _ => hi j).trans_eq (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, setIntegral_const, smul_eq_mul]
    ring)

end ParticleReview.Rare
