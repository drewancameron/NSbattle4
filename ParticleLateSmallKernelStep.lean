module

public import ParticleLateSmallKernelRank
import all ParticleLateKernel
import all CutoffCellIteration

/-! # Cutoff changes outside an inner support

When both cutoffs enclose the inner cut, the two acceptance probabilities
agree throughout it. In their difference one may replace the test on that
cut by its value at the seed. Only the size off the cut and at the seed
then enter the one-step estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {a q v E : ℝ} {g : Point d → ℝ}

theorem inner_step_change :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a q v : ℝ}, a ≤ q → q ≤ r 1 → a ≤ v → v ≤ r 1 →
      ∀ {g : Point d → ℝ} {E : ℝ}, Measurable g → (∀ x, |g x| ≤ 1) →
      (∀ x, |g x| ≤ rankMark M a x + E) → ∀ x,
      |attemptTest M q g x - attemptTest M v g x| ≤
        2 * (rankMark M a x + E) * (D * |q-v|) := by
  obtain ⟨D,hD,hd⟩ := late_cell M
  refine ⟨D,hD,?_⟩
  intro a q v hq hq' hv hv' g E hg bg he x
  let G := fun y => if M.mass y < a then g x else g y
  have hm : Measurable G := Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    measurable_const hg
  have hb (y) : |G y| ≤ rankMark M a x + E := by
    unfold G
    split
    · exact he x
    · rename_i hy
      have hh := he y
      rw [rankMark,cutTest,ite_eq_right hy,zero_add] at hh
      exact hh.trans (le_add_of_nonneg_left (rankMark_nonneg ..))
  have hh : attemptTest M q g x - attemptTest M v g x =
      attemptTest M q G x - attemptTest M v G x := by
    simp only [attemptTest_eq_integral]
    rw [← integral_sub (integrable_payoff_at_seed M q hg bg x)
        (integrable_payoff_at_seed M v hg bg x),
      ← integral_sub (integrable_payoff_at_seed M q hm hb x)
        (integrable_payoff_at_seed M v hm hb x)]
    apply integral_congr_ae
    refine ae_of_all _ fun e => ?_
    have hG : G x = g x := by simp [G]
    by_cases ha : M.mass (x+e) < a
    · simp only [attemptPayoff,massAcceptance,ite_eq_left (ha.trans_le hq),
        ite_eq_left (ha.trans_le hv),sub_self]
    · simp only [attemptPayoff,hG,show G (x+e) = g (x+e) from ite_eq_right ha]
  rw [hh]
  apply (abs_attemptTest_sub_le_massCellAcceptance M
    ⟨min_le_left q v,le_max_left q v⟩ ⟨min_le_right q v,le_max_right q v⟩ hm hb x).trans
  have hpos := (abs_nonneg _).trans (he x)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := hd ((min_le_left q v).trans (le_max_left q v)) (max_le hq' hv') x
  rw [max_sub_min_eq_abs,abs_sub_comm] at hc
  exact (le_abs_self _).trans hc

variable {M} {D : ℝ}

theorem inner_step_propagate (ha : a ∈ Icc (0:ℝ) 1) (hD : 0 ≤ D)
    (hp : ∀ x, (∫ e, rankMark M a (x+e) ∂M.proposal) ≤ D*a)
    {f : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1)
    (hE : 0 ≤ E) (he : ∀ x, |f x - g x| ≤ E * (rankMark M a x + a))
    (q : ℝ) (x : Point d) :
    |attemptTest M q f x - attemptTest M q g x| ≤
      E * ((1 + D) * (rankMark M a x + a)) := by
  let A := fun y => rankMark M a y + a
  have hm := rankMark_measurable M a
  have hb (y) : |A y| ≤ 2 :=
    (abs_add_le ..).trans (by rw [abs_of_nonneg ha.1]; linarith [rankMark_bound M a y,ha.2])
  refine (abs_attemptTest_sub_le_mul M q hf hg (hm.add_const a) bf bg hb he x).trans
    (mul_le_mul_of_nonneg_left ?_ hE)
  have hu := inner_walk_bound hp (rankMark_bound M a)
    (fun _ hy => ite_eq_right hy.not_gt) 1 q x
  simp only [Function.iterate_one,Nat.cast_one,one_mul] at hu
  have ht : attemptTest M q A x = attemptTest M q (rankMark M a) x + a := by
    have hi := integrable_payoff_at_seed M q hm (rankMark_bound M a) x
    have heq (e) : attemptPayoff M q A (x,e) =
        attemptPayoff M q (rankMark M a) (x,e) + a := by
      simp only [attemptPayoff,A]
      ring
    simp only [attemptTest_eq_integral,heq,integral_add hi (integrable_const _),
      integral_const,probReal_univ,one_smul]
  rw [show (fun y => rankMark M a y + a) = A from rfl,ht]
  linarith only [(le_abs_self _).trans hu,mul_nonneg hD (rankMark_nonneg M a x)]

end ParticleReview.Shrinking
