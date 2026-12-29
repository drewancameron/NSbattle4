module

public import ParticleLateSmallKernelStep

/-! # Cutoff sensitivity for tests supported near the peak

A seed outside the inner cut contributes an extra factor of the mass
of the cut. Both the frozen and the actual cutoff must enclose it for
the second estimate. The first estimate holds at all cutoffs. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem inner_iterate_change {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ a ∈ Icc (0:ℝ) 1, ∀ x, (∫ e, rankMark M a (x+e) ∂M.proposal) ≤ D*a)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 → ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ 1) → (∀ x, a ≤ M.mass x → f x = 0) →
      ∀ {v q : ℝ}, a ≤ v → v ≤ r 1 → a ≤ q → q ≤ r 1 → ∀ x,
        |((attemptTest M q)^[k] f) x - ((attemptTest M v)^[k] f) x| ≤
          C * |q-v| * (rankMark M a x + a) := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intros
    simp
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨W,hW,hw⟩ := inner_step_change M
    refine ⟨C * (1+D) + 2 * (1+k*D) * W,by positivity,?_⟩
    intro a ha f hf bf hs v q hv hv' hq hq' x
    let G := fun b => (attemptTest M b)^[k] f
    have hm b : Measurable (G b) := measurable_iterate_attemptTest M b k hf
    have hb b : ∀ y, |G b y| ≤ 1 := abs_iterate_attemptTest_le M b k bf
    have hu := inner_step_propagate ha hD (hp a ha) (hm q) (hm v) (hb q) (hb v)
      (mul_nonneg hC (abs_nonneg _)) (h ha hf bf hs hv hv' hq hq') q x
    have ht := hw hq hq' hv hv' (hm v) (hb v)
      (inner_walk_bound (hp a ha) bf hs k v) x
    have hh : rankMark M a x + k * D * a ≤ (1 + k*D) * (rankMark M a x + a) := by
      linarith only [ha.1,mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hD) (rankMark_nonneg M a x)]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply (abs_sub_le _ (attemptTest M q (G v) x) _).trans
    exact (add_le_add hu (ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh zero_le_two) (by positivity)))).trans_eq (by ring)

theorem gaussian_small_kernel :
    ∃ C : ℝ, WalkBound M C ∧ ∀ {a : ℝ}, a ∈ Icc (0:ℝ) (r 1) →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a ≤ M.mass x → f x = 0) →
      (∀ (q : ℝ) x, |replacementTest M q f x| ≤ rankMark M a x + C * a) ∧
      ∀ {v q : ℝ}, a ≤ v → v ≤ r 1 → a ≤ q → q ≤ r 1 → ∀ x,
        |replacementTest M q f x - replacementTest M v f x| ≤
          C * |q-v| * (rankMark M a x + a) := by
  obtain ⟨D,hD,hp⟩ := gaussian_rank_proposal M
  obtain ⟨A,hA,ha⟩ := inner_iterate_change M hD hp M.T
  obtain ⟨B,hb⟩ := walkBound_exists M
  let C := max B (max A (M.T*D))
  have hb' : B ≤ C := le_max_left ..
  have ha' : A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hd' : M.T * D ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,⟨hb.pos.trans_le hb',?_⟩,?_⟩
  · intro v q hv hv' hq f hf bf x
    exact (hb.change hv hv' hq hf bf x).trans
      (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
  intro a he f hf bf hs
  have he' : a ∈ Icc (0:ℝ) 1 := ⟨he.1,he.2.trans (Real.exp_le_one_iff.mpr (by norm_num))⟩
  constructor
  · intro q x
    exact (inner_walk_bound (hp a he') bf hs M.T q x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd' he.1))
  intro v q hv hv' hq hq' x
  exact (ha he' hf bf hs hv hv' hq hq' x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha' (abs_nonneg _)) (add_nonneg (rankMark_nonneg ..) he.1))

end ParticleReview.Shrinking
