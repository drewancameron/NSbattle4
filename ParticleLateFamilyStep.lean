module

public import ParticleFamilyRecord
public import ParticleFamilyCross
public import ParticleLateSmallKernelRank
import RefreshGaussian
import RefreshGaussianRows

/-! # A quadratic increment for one founder on a strict rank cut

The coefficient of the conditional birth score is the number already
recorded in the cut, plus a constant. Charge new entries from outside
the cut to the unrestricted count of this founder. Only the seed family
receives the birth, even if the walk moves.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.Founder
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n k : ℕ}
  {a D c b : ℝ} {g : Point d → ℝ}

theorem record_nonneg (S : RefreshSchedule M) (hg : 0 ≤ g)
    (n k : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) :
    0 ≤ familyRecord S n k i ω g :=
  add_nonneg (hg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (familyIncrement_bounds S n j i ω).1 (hg _))

theorem record_live (S : RefreshSchedule M) (hg : 0 ≤ g)
    (n k : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) :
    familyLive S n k i ω g ≤ familyRecord S n k i ω g := by
  rw [familyRecord_eq_live_add_deleted]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by split <;> norm_num) (hg _))

theorem record_mono (S : RefreshSchedule M) (hg : 0 ≤ g)
    (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) :
    Monotone fun k => familyRecord S n k i ω g := by
  apply monotone_nat_of_le_succ
  intro k
  rw [familyRecord_succ]
  exact le_add_of_nonneg_right (mul_nonneg (familyIncrement_bounds S n k i ω).1 (hg _))

theorem memLp_record (S : RefreshSchedule M) (hm : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (n k : ℕ) (i : Label n) :
    MemLp (fun ω => familyRecord S n k i ω g) 2 (runLaw M.toSamplerData n) := by
  apply MemLp.of_bound ((measurable_familyRecord S n k i hm).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl).aestronglyMeasurable (1+k:ℝ)
  exact ae_of_all _ fun ω => (familyRecord_bound S n k i ω hb).trans
    ((one_mul _).trans_le (familyRecordCount_bounds S n k i ω).2)

private theorem predict (S : RefreshSchedule M) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hc : ∀ q x, refreshProduct M S.moves q g x ≤ g x + b)
    (n k : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) :
    familyCrossMean S n k ω (fun j => if j = i then 1 else 0) g ≤
      (familyRecord S n k i ω g + b * familyRecordCount S n k i ω) / (n+1:ℝ) := by
  let q := M.mass (S.live n ω k (victimLabel S n k ω))
  let x := fun j => S.live n ω k ((victimLabel S n k ω).succAbove j)
  let w := fun j => if survivorFamily S n k ω j = i then (1:ℝ) else 0
  have hw (j) : 0 ≤ w j := by unfold w; split <;> simp
  have hs : familySurvivor S n k i ω g ≤ familyLive S n k i ω g := by
    rw [familyLive_eq]
    exact le_add_of_nonneg_left (mul_nonneg (by split <;> norm_num) (hg _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hc q (x j)) (hw j)).trans
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [mul_comm _ b]
  exact add_le_add (hs.trans (record_live S hg n k i ω))
    (mul_le_mul_of_nonneg_left ((familySurvivorCount_le_live S n k i ω).trans
      (familyLiveCount_le_record S n k i ω)) hb)

def quad (c x : ℝ) := x * (x + 1) + 2*c*x

theorem quad_step (S : RefreshSchedule M) (hg : 0 ≤ g) (hm : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hb : 0 ≤ b) (hc : ∀ q x, refreshProduct M S.moves q g x ≤ g x + b)
    (hθ : 0 ≤ c) (n k : ℕ) (i : Label n) :
    ∃ U : Noise M.toSamplerData n → ℝ, Integrable U (runLaw M.toSamplerData n) ∧
      (∫ ω, U ω ∂runLaw M.toSamplerData n) = 0 ∧ ∀ ω,
        let X := familyRecord S n k i ω g
        let Y := familyRecordCount S n k i ω
        quad c (familyRecord S n (k+1) i ω g) ≤ quad c X +
          2*(X+1+c)*((X + b*Y)/(n+1:ℝ)) + U ω := by
  let μ := runLaw M.toSamplerData n
  let W := fun j (_ : Noise M.toSamplerData n) => if j = i then (1:ℝ) else 0
  let Z := fun ω => 2 * (familyRecord S n k i ω g + 1 + c)
  let B := fun ω => familyCrossError S n k ω (fun j => W j ω) g
  have hW (j) : Measurable[deletionSigma M.toSamplerData n k] (W j) := measurable_const
  have bW (j ω) : |W j ω| ≤ 1 * familyRecordCount S n k j ω := by
    rw [one_mul]
    apply le_trans _ (familyRecordCount_bounds S n k j ω).1
    unfold W
    split <;> simp
  have hZ : Measurable[deletionSigma M.toSamplerData n k] Z :=
    ((((measurable_familyRecord S n k i hm).mono (completed_le_deletionSigma M.toSamplerData n k)
      le_rfl).add_const _).add_const _).const_mul _
  have iZ : MemLp Z 2 μ :=
    (((memLp_record S hm bg n k i).add (memLp_const 1)).add (memLp_const c)).const_mul 2
  have iB : MemLp B 2 μ := memLp_familyCrossError S n k zero_le_one hW bW hm bg
  refine ⟨_,iZ.integrable_mul iB,integral_mul_familyCrossError_eq_zero S n k
    zero_le_one hW bW hm bg hZ iZ,?_⟩
  intro ω X Y
  let z := familyIncrement S n k i ω * g (S.birth n ω (k+1))
  have hz : 0 ≤ z := mul_nonneg (familyIncrement_bounds S n k i ω).1 (hg _)
  have hz' : z ≤ 1 := (mul_le_of_le_one_right (familyIncrement_bounds S n k i ω).1
    ((le_abs_self _).trans (bg _))).trans (familyIncrement_bounds S n k i ω).2
  have hX : 0 ≤ X := record_nonneg S hg n k i ω
  have hB : z ≤ (X+b*Y)/(n+1:ℝ) + B ω := by
    change z ≤ _ + (z - familyCrossMean S n k ω (fun j => if j = i then 1 else 0) g)
    linarith only [show familyCrossMean S n k ω (fun j => if j = i then 1 else 0) g ≤
      (X+b*Y)/(n+1:ℝ) from predict S hg hb hc n k i ω]
  rw [familyRecord_succ]
  change quad c (X+z) ≤ quad c X + 2*(X+1+c)*((X+b*Y)/(n+1:ℝ)) + 2*(X+1+c)*B ω
  unfold quad
  linarith only [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*(X+1+c)),
    mul_le_of_le_one_right hz hz']

end ParticleReview.Shrinking.Founder
