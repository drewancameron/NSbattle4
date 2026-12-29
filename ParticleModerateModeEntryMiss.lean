module

public import ParticleModerateModeEntryKernel
public import ParticleLateRareMiss
import RefreshGaussianRows
import RefreshDomination

/-! # Absence while the moving target lies strictly below the cutoff

Any label in the target is protected from deletion while the current
mass is at least the specified radius. Thus absence on the later
cloud, intersected with this mass condition, implies absence on every
earlier cloud. This argument allows ties at the cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {A : Set (Point d)} {a b : ℝ} {n j k : ℕ}

def modeMiss (S : RefreshSchedule M) (A : Set (Point d)) (a : ℝ) (n j k : ℕ) :
    Set (Noise M.toSamplerData n) :=
  {ω | S.currentMass n ω j < r 1 ∧ a ≤ S.currentMass n ω k ∧ ∀ i, S.live n ω k i ∉ A}

private theorem mode_miss_succ (S : RefreshSchedule M) (hs : ∀ x ∈ A, M.mass x < a) :
    modeMiss S A a n j (k+1) ⊆ modeMiss S A a n j k \ {ω | S.birth n ω (k+1) ∈ A} := by
  intro ω hw
  have hq := hw.2.1.trans (S.antitone_currentMass n ω (Nat.le_succ k))
  refine ⟨⟨hw.1,hq,?_⟩,?_⟩
  · intro i hi
    by_cases hv : i = victimLabel S n k ω
    · subst i
      have hl : M.mass (S.deleted n ω (k+1)) < a := hs _ hi
      rw [S.mass_deleted_succ] at hl
      exact hq.not_gt hl
    · have he : S.live n ω (k+1) i = S.live n ω k i := by
        unfold victimLabel at hv
        rw [RefreshSchedule.live,Function.update_of_ne hv]
      exact hw.2.2 i (he.symm ▸ hi)
  · have hu := hw.2.2 (victimLabel S n k ω)
    rw [RefreshSchedule.live] at hu
    simp only [victimLabel,Function.update_self] at hu
    exact hu

theorem modeMiss_antitone (S : RefreshSchedule M) (hs : ∀ x ∈ A, M.mass x < a) :
    Antitone (modeMiss S A a n j) := by
  apply antitone_nat_of_succ_le
  intro k
  exact (mode_miss_succ S hs).trans sdiff_subset

private theorem mode_miss_meas (S : RefreshSchedule M) (hA : MeasurableSet A) (hj : j ≤ k) :
    MeasurableSet[deletionSigma M.toSamplerData n k] (modeMiss S A a n j k) := by
  let D := M.toSamplerData
  have hd : deletionSigma D n j ≤ deletionSigma D n k := by
    rcases hj.eq_or_lt with he|he
    · exact he ▸ le_rfl
    exact (deletionSigma_le_completed_succ D n j).trans
      (((completedFiltration D n).mono he).trans (completed_le_deletionSigma D n k))
  have hc (l) : Measurable[deletionSigma D n l] (fun ω => S.currentMass n ω l) := by
    simp_rw [← S.mass_deleted_succ]
    exact M.measurable_mass.comp (S.measurable_deleted_deletionHistory n l)
  let : MeasurableSpace (Noise D n) := deletionSigma D n k
  refine (measurableSet_lt ((hc j).mono hd le_rfl) measurable_const).inter
    ((measurableSet_le measurable_const (hc k)).inter ?_)
  change MeasurableSet {ω : Noise D n | ∀ i, S.live n ω k i ∉ A}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((S.measurable_live_deletionHistory n k).eval hA).compl

private theorem mode_miss_step (hA : MeasurableSet A) (hs : ∀ x ∈ A, M.mass x < a)
    (hc : ∀ {q : ℝ}, a ≤ q → q < r 1 → ∀ x, M.mass x ≤ q →
      b ≤ replacementTest M q (A.indicator (fun _ => 1)) x)
    (n : ℕ) (hj : j ≤ k) :
    let S := RefreshSchedule.gaussian M
    let μ := runLaw M.toSamplerData n
    μ.real (modeMiss S A a n j (k+1)) ≤ exp (-b) * μ.real (modeMiss S A a n j k) := by
  intro S μ
  let D := M.toSamplerData
  let B := modeMiss S A a n j k
  let E := {ω | S.birth n ω (k+1) ∈ A}
  let g := A.indicator (fun _ => (1:ℝ))
  have hB : MeasurableSet[deletionSigma D n k] B := mode_miss_meas S hA hj
  have hE : MeasurableSet E := S.measurable_birth n _ hA
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hg : Measurable g := measurable_const.indicator hA
  have bg := mode_indicator_bound A
  have hi := (S.borelBirthLaw n k g hg ⟨1,bg⟩).2.1
  have he : b * μ.real B ≤ μ.real (B ∩ E) := by
    rw [← integral_indicator_one ((hG _ hB).inter hE),← Set.indicator_indicator,
      integral_indicator (hG _ hB)]
    change _ ≤ ∫ ω in B, g (S.birth n ω (k+1)) ∂μ
    rw [← setIntegral_condExp hG hi hB,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    filter_upwards [ae_restrict_of_ae (S.condExp_birth n k _ hg ⟨1,bg⟩),
      ae_restrict_mem (hG _ hB)] with ω hω hw
    rw [hω]
    have hq' := (S.antitone_currentMass n ω hj).trans_lt hw.1
    have hp (i) : b ≤ refreshProduct M S.moves (M.mass (S.deleted n ω (k+1)))
        g (S.live n ω k i) := by
      rw [S.mass_deleted_succ,show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ hg bg]
      exact hc hw.2.1 hq' _ (S.mass_live_le_currentMass n ω k i)
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
      fun (i : Fin (n+1)) _ => hp ((victimLabel S n k ω).succAbove i))
    simp [mul_comm]
  refine (measureReal_mono (mode_miss_succ S hs)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-b)) measureReal_nonneg))
  linarith only [he,measureReal_inter_add_sdiff (μ := μ) (s := B) hE]

theorem modeMiss_bound (hA : MeasurableSet A) (hs : ∀ x ∈ A, M.mass x < a)
    (hc : ∀ {q : ℝ}, a ≤ q → q < r 1 → ∀ x, M.mass x ≤ q →
      b ≤ replacementTest M q (A.indicator (fun _ => 1)) x)
    (n : ℕ) (hj : j ≤ k) :
    (runLaw M.toSamplerData n).real (modeMiss (.gaussian M) A a n j k) ≤
      exp (-b * ((k:ℝ)-j)) := by
  induction k, hj using Nat.le_induction with
  | base =>
    rw [sub_self,mul_zero,exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  | succ k hk ih =>
    refine (mode_miss_step hA hs hc n hk).trans
      ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,Nat.cast_succ]
    congr 1
    ring

end ParticleReview.Shrinking
