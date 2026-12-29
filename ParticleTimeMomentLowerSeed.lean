module

public import ParticleLateEdgeVisitGrowth
public import ParticleLateStopBracket
public import KernelComparison
import RefreshGaussianRows

/-! # One original survivor with a uniform chance of a high birth

The positive envelope of the low likelihood indicator is independent
of the deletion threshold. An initial label at which the envelope is
small survives intact until all low labels have gone. The fresh deletion
order may select any tied minimum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (a : ℝ)

def timeLow (x : Point d) : ℝ := if M.likelihood x ≤ a then 1 else 0

theorem timeLow_measurable : Measurable (timeLow M a) :=
  Measurable.ite (measurableSet_le (PositivePayoff.likelihood M).measurable measurable_const)
    measurable_const measurable_const

theorem timeLow_nonneg : 0 ≤ timeLow M a := by
  intro x
  unfold timeLow
  split <;> norm_num

theorem timeLow_bound (x) : |timeLow M a x| ≤ 1 := by
  unfold timeLow
  split <;> norm_num

theorem time_initial_seed :
    ∃ A : Set (Point d), MeasurableSet A ∧
      M.prior.real Aᶜ ≤ (2 * 2^M.T) * M.prior.real {x | M.likelihood x ≤ a} ∧
      ∀ x ∈ A, a < M.likelihood x ∧ ∀ q, replacementTest M q (timeLow M a) x ≤ 1/2 := by
  let f := timeLow M a
  let H k := (attemptEnvelope M)^[k] f
  have hf := timeLow_measurable M a
  have hn := timeLow_nonneg M a
  have hb := timeLow_bound M a
  have hh k := iterate_attemptEnvelope_properties M k hf hn hb
  have he (k : ℕ) : f ≤ H k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      intro x
      apply (ih x).trans
      unfold H
      rw [Function.iterate_succ_apply']
      exact le_add_of_nonneg_right (attemptTest_nonneg M 1 (hh k).2.1 x)
  let A := {x | H M.T x < 1/2}
  refine ⟨A,measurableSet_lt (hh M.T).1 measurable_const,?_,?_⟩
  · have hi : Integrable (H M.T) M.prior :=
      .of_bound (hh M.T).1.aestronglyMeasurable _ (ae_of_all _ (hh M.T).2.2)
    have hu := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hh M.T).2.1) hi (1/2)
    have heq : (∫ x, H M.T x ∂M.prior) =
        2^M.T * M.prior.real {x | M.likelihood x ≤ a} := by
      have hb' : MeasurableSet {x | M.likelihood x ≤ a} :=
        measurableSet_le (PositivePayoff.likelihood M).measurable measurable_const
      have hi' : (∫ x, timeLow M a x ∂M.prior) = M.prior.real {x | M.likelihood x ≤ a} :=
        integral_indicator_one hb'
      exact (integral_iterate_attemptEnvelope M M.T hf hn hb).trans (congrArg (2^M.T * ·) hi')
    have hA : Aᶜ = {x | 1/2 ≤ H M.T x} := by ext x; simp [A]
    rw [hA]
    linarith only [hu,heq]
  intro x hx
  have hx' : H M.T x < 1/2 := hx
  refine ⟨?_,fun q => (iterate_attemptTest_le_envelope M q M.T hf hn hb x).trans hx'.le⟩
  by_contra! h
  have hl := (he M.T x).trans_lt hx'
  simp [f,timeLow,h] at hl
  norm_num at hl

private theorem time_seed_survives (n j : ℕ) (ω : Noise M.toSamplerData n) (i : Label n)
    (h : a < M.likelihood (ω.1 i))
    (hl : M.likelihood ((RefreshSchedule.gaussian M).deleted n ω (j+1)) ≤ a) :
    (RefreshSchedule.gaussian M).live n ω j i = ω.1 i ∧
      i ≠ victimLabel (.gaussian M) n j ω := by
  let S := RefreshSchedule.gaussian M
  have hd (k : ℕ) (hk : k ≤ j) : M.likelihood (S.deleted n ω (k+1)) ≤ a := by
    refine le_trans ?_ hl
    rw [← not_lt, M.likelihood_lt_iff_mass_lt, S.mass_deleted_succ, S.mass_deleted_succ]
    exact (S.antitone_currentMass n ω hk).not_gt
  have hn (k : ℕ) (hk : k ≤ j) (he : S.live n ω k i = ω.1 i) :
      i ≠ victimLabel S n k ω := by
    intro heq
    have hx : S.deleted n ω (k+1) = ω.1 i := by
      change S.live n ω k (victimLabel S n k ω) = _
      rw [← heq,he]
    exact h.not_ge (hx ▸ hd k hk)
  have he (k : ℕ) (hk : k ≤ j) : S.live n ω k i = ω.1 i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      have hi := ih hk'
      have hi' := hn k hk' hi
      unfold victimLabel at hi'
      rw [RefreshSchedule.live, Function.update_of_ne hi']
      exact hi
  exact ⟨he j le_rfl,hn j le_rfl (he j le_rfl)⟩

theorem time_low_prediction {A : Set (Point d)}
    (hA : ∀ x ∈ A, a < M.likelihood x ∧ ∀ q, replacementTest M q (timeLow M a) x ≤ 1/2)
    (n j : ℕ) (ω : Noise M.toSamplerData n) (hg : ∃ i, ω.1 i ∈ A)
    (hl : M.likelihood ((RefreshSchedule.gaussian M).deleted n ω (j+1)) ≤ a) :
    let S := RefreshSchedule.gaussian M
    survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 (timeLow M a) ≤
      1 - 1 / (2 * population n) := by
  intro S
  let v := victimLabel S n j ω
  let q := M.mass (S.live n ω j v)
  let P := fun u : Fin (n+1) =>
    refreshProduct M S.moves q (timeLow M a) (S.live n ω j (v.succAbove u))
  have he (u) : P u = replacementTest M q (timeLow M a) (S.live n ω j (v.succAbove u)) := by
    unfold P
    rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
      refreshProduct_gaussian_eq_replacementTest M _ _ (timeLow_measurable M a) (timeLow_bound M a)]
  have hu (u) : 0 ≤ 1 - P u := by
    rw [he]
    exact sub_nonneg.mpr ((le_abs_self _).trans
      (abs_iterate_attemptTest_le M q M.T (timeLow_bound M a) _))
  obtain ⟨i,hi⟩ := hg
  obtain ⟨h₁,h₂⟩ := time_seed_survives M a n j ω i (hA _ hi).1 hl
  obtain ⟨u,hu'⟩ := Fin.exists_succAbove_eq h₂
  have hx : P u ≤ 1/2 := by
    rw [he,show v.succAbove u = i from hu',h₁]
    exact (hA _ hi).2 q
  have hs : 1/2 ≤ ∑ b, (1 - P b) :=
    (show (1:ℝ)/2 ≤ 1 - P u by linarith only [hx]).trans (Finset.single_le_sum
      (f := fun b => 1 - P b) (fun b _ => hu b) (Finset.mem_univ u))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at hs
  change (∑ b, P b) / ((n:ℝ)+1) ≤ _
  have h : 1 / (2 * population n) ≤ 1 / (2 * ((n:ℝ)+1)) :=
    one_div_le_one_div_of_le (by positivity) (by unfold population; linarith)
  refine le_trans ?_ (sub_le_sub_left h 1)
  rw [div_le_iff₀ (by positivity)]
  have heq : (1 - 1 / (2 * ((n:ℝ)+1))) * (n+1) = n+1-1/2 := by field_simp
  linarith only [heq,hs]

end ParticleReview.Shrinking
