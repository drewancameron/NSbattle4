module

public import ParticleUncapped

/-! # A3. Pure copying can miss a positive level forever

Every attempted move is the identity. If the original cloud contains
no point in the strict cut then no subsequent cloud does either.
This gives a positive lower bound on the probability of non-clearance
at each finite population, despite the vanishing cap-failure bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- All attempted moves retain their seed, including at a tied boundary. -/
def pureCopy : RefreshSchedule M where
  kernel _ := Kernel.id
  markov _ := inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel (Point d) (Point d)))
  draw _ x _ := x
  measurable_draw _ := measurable_fst
  law _ x := by rw [Measure.map_const, measure_univ, one_smul, Kernel.id_apply]

theorem pureCopy_reversible : (pureCopy M).Reversible := by
  intro i A B hA hB
  change (∫⁻ x in A, Kernel.id x B ∂M.prior) = ∫⁻ x in B, Kernel.id x A ∂M.prior
  simp only [Kernel.id_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB,
    lintegral_indicator_one hA, lintegral_indicator_one hB,
    Measure.restrict_apply hA, Measure.restrict_apply hB, inter_comm]

theorem pureCopy_walk (a : ℝ) (x : Point d) (w : Fin M.T → Point d × ℝ) :
    (pureCopy M).walk a x w = x := by
  unfold RefreshSchedule.walk
  generalize List.finRange M.T = js
  induction js with
  | nil => rfl
  | cons i js ih =>
    have he : (pureCopy M).step i a x (w i) = x := by
      change (if M.mass x < a then x else x) = x
      simp
    rw [List.foldl_cons,he,ih]

/-- This obstruction holds on every stream and for every number of
attempts. No assumption about eventual selection of particular parents
is needed. -/
theorem pureCopy_noHit (n : ℕ) (ω : Noise M.toSamplerData n) {a : ℝ}
    (h : ∀ i, a ≤ M.mass (ω.1 i)) : ¬ ∃ j, (pureCopy M).currentMass n ω j < a := by
  have hl (j : ℕ) (i : Label n) : a ≤ M.mass ((pureCopy M).live n ω j i) := by
    induction j generalizing i with
    | zero => exact h i
    | succ j ih =>
      let X := (pureCopy M).live n ω j
      let e := ω.2 j
      let z := victim M.toSamplerData X e.1
      have he : (pureCopy M).eventBirth X e z = X (z.succAbove e.2.1) :=
        pureCopy_walk M _ _ _
      change a ≤ M.mass (Function.update X z ((pureCopy M).eventBirth X e z) i)
      rw [he, Function.update_apply]
      split
      · exact ih (z.succAbove e.2.1)
      · exact ih i
  rintro ⟨j,hj⟩
  exact hj.not_ge ((hl j 0).trans ((pureCopy M).mass_live_le_currentMass n ω j 0))

theorem no_initial_point_prob (n : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | ∀ i, a ≤ M.mass (ω.1 i)} = (1 - a)^(n+2) := by
  let A := {x | M.mass x < a}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have he : {ω : Noise M.toSamplerData n | ∀ i, a ≤ M.mass (ω.1 i)} =
      (univ.pi fun _ : Label n => Aᶜ) ×ˢ univ := by
    ext ω
    simp [mem_pi,A]
  have hp : M.prior.real Aᶜ = 1-a := by
    rw [probReal_compl_eq_one_sub hA,prior_mass_cut M ha]
  rw [he,measureReal_def,runLaw,Measure.prod_prod,measure_univ,mul_one,
    Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  exact congrArg (· ^ (n+2)) hp

theorem pureCopy_miss_lower (n : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < (1-r b)^(n+2) ∧ (1-r b)^(n+2) ≤
      (runLaw M.toSamplerData n).real {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r b} := by
  have hr : r b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  refine ⟨pow_pos (sub_pos.mpr hr) _, ?_⟩
  rw [← no_initial_point_prob M n (a := r b) ⟨(Real.exp_pos _).le,hr.le⟩]
  exact measureReal_mono fun ω hω => pureCopy_noHit M n ω hω

/-- Thus reversibility alone cannot give the finiteness premise for
the uncapped time law, even on a single row. -/
theorem pureCopy_not_ae_clear (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ¬ ∀ᵐ ω ∂runLaw M.toSamplerData n, ∃ j, (pureCopy M).currentMass n ω j < r b := by
  intro hf
  obtain ⟨hp,hl⟩ := pureCopy_miss_lower M n hb
  exact (hp.trans_le hl).ne' ((measureReal_eq_zero_iff).mpr (ae_iff.mp hf))

end ParticleReview
