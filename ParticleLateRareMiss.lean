module

public import ParticleLateRareStop
import RefreshGaussianRows
import RefreshDomination

/-! # Geometric failure of first entry on a compact live cloud

Condition on each deletion order. On the event of no visit the next
birth still has a fixed lower bound times the requested mass. The
argument also applies when all or some labels share a site. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a b : ℝ} {n j k : ℕ}

def rankMiss (S : RefreshSchedule M) (n j k : ℕ) (a : ℝ) : Set (Noise M.toSamplerData n) :=
  {ω | S.currentMass n ω j < r 1 ∧ ∀ l ≤ k, ∀ i, a ≤ M.mass (S.live n ω l i)}

private theorem miss_meas (S : RefreshSchedule M) (hj : j ≤ k) :
    MeasurableSet[deletionSigma M.toSamplerData n k] (rankMiss S n j k a) := by
  let D := M.toSamplerData
  have hd (l) (h : l ≤ k) : deletionSigma D n l ≤ deletionSigma D n k := by
    rcases h.eq_or_lt with he|he
    · exact he ▸ le_rfl
    exact (deletionSigma_le_completed_succ D n l).trans
      (((completedFiltration D n).mono he).trans (completed_le_deletionSigma D n k))
  have hc : Measurable[deletionSigma D n k] (fun ω => S.currentMass n ω j) := by
    simp_rw [← S.mass_deleted_succ]
    exact (M.measurable_mass.comp (S.measurable_deleted_deletionHistory n j)).mono (hd j hj) le_rfl
  let : MeasurableSpace (Noise D n) := deletionSigma D n k
  refine (measurableSet_lt hc measurable_const).inter ?_
  change MeasurableSet {ω : Noise D n | ∀ l ≤ k, ∀ i, a ≤ M.mass (S.live n ω l i)}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro l
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro hl
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (M.measurable_mass.comp ((S.measurable_live_deletionHistory n l).mono (hd l hl) le_rfl).eval)

private theorem miss_step
    (hc : ∀ {q : ℝ}, a ≤ q → q < r 1 → ∀ x, M.mass x ≤ q →
      b ≤ replacementTest M q (rankMark M a) x)
    (n : ℕ) (hj : j ≤ k) :
    let S := RefreshSchedule.gaussian M
    let μ := runLaw M.toSamplerData n
    μ.real (rankMiss S n j (k+1) a) ≤ exp (-b) * μ.real (rankMiss S n j k a) := by
  intro S μ
  let D := M.toSamplerData
  let A := rankMiss S n j k a
  let E := {ω | M.mass (S.birth n ω (k+1)) < a}
  have hA : MeasurableSet[deletionSigma D n k] A := miss_meas S hj
  have hE : MeasurableSet E := measurableSet_lt
    (M.measurable_mass.comp (S.measurable_birth n _)) measurable_const
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hh : rankMiss S n j (k+1) a ⊆ A \ E := by
    intro ω hw
    refine ⟨⟨hw.1,fun l hl => hw.2 l (hl.trans (Nat.le_succ k))⟩,?_⟩
    have hu := hw.2 (k+1) le_rfl (victimLabel S n k ω)
    rw [RefreshSchedule.live] at hu
    simp only [victimLabel,Function.update_self] at hu
    exact hu.not_gt
  have hg := rankMark_measurable M a
  have bg := rankMark_bound M a
  have hi := (S.borelBirthLaw n k _ hg ⟨1,bg⟩).2.1
  have he : b * μ.real A ≤ μ.real (A ∩ E) := by
    rw [← integral_indicator_one ((hG _ hA).inter hE),← Set.indicator_indicator,
      integral_indicator (hG _ hA)]
    change _ ≤ ∫ ω in A, rankMark M a (S.birth n ω (k+1)) ∂μ
    rw [← setIntegral_condExp hG hi hA,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    filter_upwards [ae_restrict_of_ae (S.condExp_birth n k _ hg ⟨1,bg⟩),
      ae_restrict_mem (hG _ hA)] with ω hω hw
    rw [hω]
    let q := S.currentMass n ω k
    have hq : a ≤ q := (hw.2 k le_rfl 0).trans (S.mass_live_le_currentMass n ω k 0)
    have hq' : q < r 1 := (S.antitone_currentMass n ω hj).trans_lt hw.1
    have hp (i) : b ≤ refreshProduct M S.moves (M.mass (S.deleted n ω (k+1)))
        (rankMark M a) (S.live n ω k i) := by
      rw [S.mass_deleted_succ,show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ hg bg]
      exact hc hq hq' _ (S.mass_live_le_currentMass n ω k i)
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
      fun (i : Fin (n+1)) _ => hp ((victimLabel S n k ω).succAbove i))
    simp [mul_comm]
  refine (measureReal_mono hh).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-b)) measureReal_nonneg))
  linarith only [he,measureReal_inter_add_sdiff (μ := μ) (s := A) hE]

theorem rankMiss_bound
    (hc : ∀ {q : ℝ}, a ≤ q → q < r 1 → ∀ x, M.mass x ≤ q →
      b ≤ replacementTest M q (rankMark M a) x) (n : ℕ) (hj : j ≤ k) :
    (runLaw M.toSamplerData n).real (rankMiss (.gaussian M) n j k a) ≤
      exp (-b * ((k:ℝ)-j)) := by
  induction k, hj using Nat.le_induction with
  | base =>
    rw [sub_self,mul_zero,exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  | succ k hk ih =>
    refine (miss_step hc n hk).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,Nat.cast_succ]
    congr 1
    ring

end ParticleReview.Shrinking
