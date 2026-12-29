module

public import ParticleOccupancyContinue
import ConditionalBirth
import MetropolisBirth

/-! # Probability of a delayed improvement at a strict stop

Keep every label in A until the first m deletions are complete, then count
disjoint possibilities for the next birth outside A to land in B by
event 2m. A birth that stays in A may be a copy or an accepted move.
The lower bounds hold for every survivor and every tied victim.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A B : Set (Point d)} {r b : ℝ}

/-- Apply the pointwise lower bound after revealing the deletion order.
The set occupied by the pre-birth cloud and the target can coincide. -/
private theorem trap_birth (n k : ℕ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hj : ∀ x ∈ A, ∀ z ∈ A, b ≤ replacementTest M (M.mass z) (B.indicator (fun _ => 1)) x) :
    b * (runLaw M.toSamplerData n).real (occupancyMissed M Aᶜ n k) ≤
      (runLaw M.toSamplerData n).real
        (occupancyMissed M Aᶜ n k ∩ {ω | birth M.toSamplerData n ω (k+1) ∈ B}) := by
  let μ := runLaw M.toSamplerData n
  let E := occupancyMissed M Aᶜ n k
  let F := {ω : Noise M.toSamplerData n | birth M.toSamplerData n ω (k+1) ∈ B}
  let g := B.indicator (fun _ => (1:ℝ))
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hE := measurable_occupancyMissed M hA.compl n k
  have hF : MeasurableSet F := measurable_birth M.toSamplerData n _ hB
  have hg : Measurable g := measurable_const.indicator hB
  have bg := mode_indicator_bound B
  have hi := (borelBirthLaw M.toSamplerData n k _ hg ⟨1,bg⟩).2.1
  have hp : ∀ ω ∈ E, b ≤
      survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 g := by
    intro ω hω
    let X := live M.toSamplerData n ω k
    let i := victim M.toSamplerData X (ω.2 k).1
    have hm (j : Label n) : X j ∈ A := notMem_compl_iff.mp (hω k le_rfl j)
    have hw (j : Label n) : b ≤ walkTest M.toSamplerData (M.likelihood (X i)) g (X j) := by
      rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _ hg bg]
      exact hj _ (hm j) _ (hm i)
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
      fun (j : Fin (n+1)) _ => hw (i.succAbove j))
    simp [mul_comm]
  change b * μ.real E ≤ μ.real (E ∩ F)
  rw [← integral_indicator_one ((hG _ hE).inter hF),← Set.indicator_indicator,
    integral_indicator (hG _ hE)]
  change _ ≤ ∫ ω in E, g (birth M.toSamplerData n ω (k+1)) ∂μ
  rw [← setIntegral_condExp hG hi hE,mul_comm,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
  filter_upwards [ae_restrict_of_ae (condExp_birth M.toSamplerData n k _ hg ⟨1,bg⟩),
    ae_restrict_mem (hG _ hE)] with ω hω hw
  rw [hω]
  exact hp ω hw

private theorem trap_stay (n k : ℕ) (hA : MeasurableSet A) (hr : 0 ≤ r)
    (ha : ∀ x ∈ A, ∀ z ∈ A, r ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x) :
    r^k * (M.prior.real A)^(n+2) ≤
      (runLaw M.toSamplerData n).real (occupancyMissed M Aᶜ n k) := by
  let μ := runLaw M.toSamplerData n
  let P := fun i => μ.real (occupancyMissed M Aᶜ n i)
  have hinit : P 0 = (M.prior.real A)^(n+2) := by
    have he : occupancyMissed M Aᶜ n 0 = (univ.pi fun _ : Label n => A) ×ˢ univ := by
      ext ω
      simp [occupancyMissed,Set.mem_pi,live]
    unfold P μ
    rw [he,measureReal_def,runLaw,Measure.prod_prod,measure_univ,mul_one,
      Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rfl
  have hstep (i : ℕ) (_ : 0 ≤ i) : r * P i ≤ P (i+1) :=
    (trap_birth M n i hA hA ha).trans (measureReal_mono fun _ h =>
      occupancyMissed_succ M h.1 (notMem_compl_iff.mpr h.2))
  simpa only [Nat.zero_add,hinit] using occupancy_survival r hr P 0 hstep k

theorem measurable_time_trap_event (n m : ℕ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {ω : Noise M.toSamplerData n |
      (∀ k < m, ∀ i, live M.toSamplerData n ω k i ∈ A) ∧
        ∃ j ≤ 2*m, ∃ i, live M.toSamplerData n ω j i ∈ B} := by
  change MeasurableSet ({ω : Noise M.toSamplerData n |
      ∀ k < m, ∀ i, live M.toSamplerData n ω k i ∈ A} ∩
    {ω | ∃ j ≤ 2*m, ∃ i, live M.toSamplerData n ω j i ∈ B})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (measurable_live M.toSamplerData n k).eval hA
  · simp only [← exists_prop,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => (measurable_live M.toSamplerData n j).eval hB

/-- Count each first exit into B in the window m+1 through 2m.
The estimate is under the original product law, without conditioning
the reported event on initialization or on success of the exit. -/
theorem time_trap_event (n m : ℕ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) (hr : r ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (ha : ∀ x ∈ A, ∀ z ∈ A, r ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x)
    (hj : ∀ x ∈ A, ∀ z ∈ A, b ≤ replacementTest M (M.mass z) (B.indicator (fun _ => 1)) x) :
    (M.prior.real A)^(n+2) * m * r^(2*m) * b ≤
      (runLaw M.toSamplerData n).real {ω |
        (∀ k < m, ∀ i, live M.toSamplerData n ω k i ∈ A) ∧
          ∃ j ≤ 2*m, ∃ i, live M.toSamplerData n ω j i ∈ B} := by
  let μ := runLaw M.toSamplerData n
  let E := fun k => {ω : Noise M.toSamplerData n |
    (∀ l < m, ∀ i, live M.toSamplerData n ω l i ∈ A) ∧
      ∃ j ≤ k, ∃ i, live M.toSamplerData n ω j i ∈ B}
  let F := fun k => occupancyMissed M Aᶜ n k ∩ {ω | birth M.toSamplerData n ω (k+1) ∈ B}
  let c := b * (r^(2*m) * (M.prior.real A)^(n+2))
  have hstep (k : ℕ) (hl : m ≤ k) (hu : k < 2*m) :
      μ.real (E k) + c ≤ μ.real (E (k+1)) := by
    have hf : c ≤ μ.real (F k) := by
      have hrk := pow_le_pow_of_le_one hr.1 hr.2 hu.le
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hrk
        (pow_nonneg measureReal_nonneg _)).trans (trap_stay M n k hA hr.1 ha)) hb).trans
          (trap_birth M n k hA hB hj)
    have hdis : Disjoint (E k) (F k) := by
      apply Set.disjoint_left.mpr
      rintro ω ⟨_,j,hj',i,hi⟩ hω
      exact Set.disjoint_left.mp hd (notMem_compl_iff.mp (hω.1 j hj' i)) hi
    have hm : MeasurableSet (F k) :=
      (((deletionSigma_le_completed_succ M.toSamplerData n k).trans
        ((completedFiltration M.toSamplerData n).le _)) _
        (measurable_occupancyMissed M hA.compl n k)).inter
          (measurable_birth M.toSamplerData n _ hB)
    refine (add_le_add le_rfl hf).trans ?_
    rw [← measureReal_union hdis hm]
    refine measureReal_mono ?_
    rintro ω (⟨h,j,hj',i,hi⟩|h)
    · exact ⟨h,j,hj'.trans (Nat.le_succ k),i,hi⟩
    refine ⟨fun l h' i => notMem_compl_iff.mp (h.1 l (h'.le.trans hl) i),k+1,le_rfl,
      victim M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1,?_⟩
    rw [live,Function.update_self]
    exact h.2
  have hsum (l : ℕ) (hl : l ≤ m) : (l:ℝ) * c ≤ μ.real (E (m+l)) := by
    induction l with
    | zero => simpa only [Nat.cast_zero,zero_mul] using
        (measureReal_nonneg (μ := μ) (s := E (m+0)))
    | succ l ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add (ih (by omega)) le_rfl).trans (hstep (m+l) (by omega) (by omega))
  have h := hsum m le_rfl
  rw [← two_mul] at h
  refine le_trans ?_ h
  unfold c
  exact le_of_eq (by ring)

end ParticleReview.Shrinking
