module

public import ParticleLateSmallKernelRank
import all CutoffCellIteration

/-! # Weighted cutoff changes for an inner test

Sum across events before integrating proposals. At a fixed proposal only
events with a cutoff disagreement contribute. At these events the proposal
is outside the inner cut. A previous accepted move can enter that cut only
by proposing a point there.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.Peak
variable {d : ℕ} {M : Model d} {a q v D L : ℝ} {f g : Point d → ℝ}

def disagree (q v b : ℝ) : ℝ :=
  if b ∈ Ico (min q v) (max q v) then 1 else 0

private theorem payoff_bound (hq : a ≤ q) (hv : a ≤ v)
    (hg : ∀ x, |g x| ≤ rankMark M a x + D) (x e : Point d) :
    |attemptPayoff M q f (x,e) - attemptPayoff M v g (x,e)| ≤
      |f x-g x| + |f (x+e)-g (x+e)| +
        disagree q v (M.mass (x+e)) * (rankMark M a x + 2*D) := by
  let y := x+e
  let α := massAcceptance M q x y
  let β := massAcceptance M v x y
  have hα : α ∈ Icc (0:ℝ) 1 := massAcceptance_mem_Icc ..
  have hβ : β ∈ Icc (0:ℝ) 1 := massAcceptance_mem_Icc ..
  have he : attemptPayoff M q f (x,e) - attemptPayoff M v g (x,e) =
      (1-α)*(f x-g x)+α*(f y-g y)+(α-β)*(g y-g x) := by
    unfold attemptPayoff
    unfold α β y
    ring
  rw [he]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hα.2),abs_of_nonneg hα.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hα.1))
      (mul_le_of_le_one_left (abs_nonneg _) hα.2)
  change |(α-β)*(g y-g x)| ≤ disagree q v (M.mass y) * _
  unfold disagree
  split
  · rename_i hy
    have hya : a ≤ M.mass y := (le_min hq hv).trans hy.1
    have hyy := hg y
    rw [rankMark,cutTest,ite_eq_right hya.not_gt,zero_add] at hyy
    rw [one_mul,abs_mul]
    have hdiff : |α-β| ≤ 1 := abs_le.mpr ⟨by linarith [hα.1,hβ.2],by linarith [hα.2,hβ.1]⟩
    apply (mul_le_of_le_one_left (abs_nonneg _) hdiff).trans
    linarith only [abs_sub (g y) (g x),hyy,hg x]
  · rename_i hy
    have heq : α = β := by
      simp only [α,β,massAcceptance]
      split_ifs with hu hw hw
      · rfl
      · exact (hy ⟨(min_le_right ..).trans (le_of_not_gt hw),hu.trans_le (le_max_left ..)⟩).elim
      · exact (hy ⟨(min_le_left ..).trans (le_of_not_gt hu),hw.trans_le (le_max_right ..)⟩).elim
      · rfl
    simp [heq]

variable {q v w : ℕ → ℝ} {j : ℕ}

private theorem attempt_sum (ha : 0 ≤ a) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hp : ∀ x, (∫ e, rankMark M a (x+e) ∂M.proposal) ≤ D*a)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i < j, a ≤ q i) (hv : ∀ i < j, a ≤ v i)
    (hd : ∀ b, (∑ i ∈ Finset.range j, w i * disagree (q i) (v i) b) ≤ L)
    {F G : ℕ → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (bF : ∀ i x, |F i x| ≤ 1) (bG : ∀ i x, |G i x| ≤ 1)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hs : ∀ i x, |G i x| ≤ rankMark M a x + A*a)
    (hi : ∀ x, (∑ i ∈ Finset.range j, w i * |F i x-G i x|) ≤ C*L*(rankMark M a x+a))
    (x : Point d) :
    (∑ i ∈ Finset.range j, w i * |attemptTest M (q i) (F i) x-attemptTest M (v i) (G i) x|) ≤
      (C*(D+2)+1+2*A)*L*(rankMark M a x+a) := by
  let Y (i) (e) := w i * |attemptPayoff M (q i) (F i) (x,e) - attemptPayoff M (v i) (G i) (x,e)|
  have hY (i) : Integrable (Y i) M.proposal :=
    ((integrable_payoff_at_seed M (q i) (hF i) (bF i) x).sub
      (integrable_payoff_at_seed M (v i) (hG i) (bG i) x)).abs.const_mul _
  have hb (i) : w i * |attemptTest M (q i) (F i) x-attemptTest M (v i) (G i) x| ≤
      ∫ e, Y i e ∂M.proposal := by
    unfold Y
    rw [attemptTest_eq_integral,attemptTest_eq_integral,← integral_sub
      (integrable_payoff_at_seed M (q i) (hF i) (bF i) x)
      (integrable_payoff_at_seed M (v i) (hG i) (bG i) x),integral_const_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (hw i)
  have hr := rankMark_nonneg M a x
  let K := C*L*(rankMark M a x+a) + L*(rankMark M a x + 2*(A*a))
  have hle (e) : (∑ i ∈ Finset.range j, Y i e) ≤ K + C*L*(rankMark M a (x+e)+a) := by
    apply (Finset.sum_le_sum fun i h =>
      mul_le_mul_of_nonneg_left (payoff_bound (f := F i) (hq i (Finset.mem_range.mp h))
        (hv i (Finset.mem_range.mp h)) (hs i) x e) (hw i)).trans
    simp only [mul_add (w _),Finset.sum_add_distrib,← mul_assoc (w _),← Finset.sum_mul]
    have hh := mul_le_mul_of_nonneg_right (hd (M.mass (x+e)))
      (show 0 ≤ rankMark M a x + 2*(A*a) by positivity)
    unfold K
    linarith only [hi x,hi (x+e),hh]
  have hir : Integrable (fun e => rankMark M a (x+e)) M.proposal :=
    .of_bound ((rankMark_measurable M a).comp (measurable_const_add x)).aestronglyMeasurable
      1 (ae_of_all _ fun _ => rankMark_bound ..)
  have hiY : Integrable (fun e => C*L*(rankMark M a (x+e)+a)) M.proposal :=
    (hir.add (integrable_const _)).const_mul _
  apply (Finset.sum_le_sum fun i _ => hb i).trans
  rw [← integral_finsetSum _ fun i _ => hY i]
  apply (integral_mono (integrable_finsetSum _ fun i _ => hY i)
    ((integrable_const K).add hiY) hle).trans
  change (∫ e, K + C*L*(rankMark M a (x+e)+a) ∂M.proposal) ≤ _
  rw [integral_add (integrable_const _) hiY,integral_const_mul,integral_add hir (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  unfold K
  linarith only [mul_le_mul_of_nonneg_left (hp x) (show 0 ≤ C*L by positivity),
    mul_nonneg (mul_nonneg (mul_nonneg hC hL) (add_nonneg hD zero_le_one)) hr,
    mul_nonneg hL ha,mul_nonneg (mul_nonneg hA hL) hr]

theorem kernel_sum (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a L : ℝ}, a ∈ Icc (0:ℝ) 1 → 0 ≤ L →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a ≤ M.mass x → f x = 0) →
      ∀ {j : ℕ} {q v w : ℕ → ℝ}, (∀ i, 0 ≤ w i) → (∀ i < j, a ≤ q i) →
      (∀ i < j, a ≤ v i) →
      (∀ b, (∑ i ∈ Finset.range j, w i * disagree (q i) (v i) b) ≤ L) → ∀ x,
      (∑ i ∈ Finset.range j, w i * |replacementTest M (q i) f x-replacementTest M (v i) f x|) ≤
        C*L*(rankMark M a x+a) := by
  obtain ⟨D,hD,hp⟩ := gaussian_rank_proposal M
  let C : ℕ → ℝ := Nat.rec 0 (fun k c => c*(D+2)+1+2*((k:ℝ)*D))
  have hc (k) : 0 ≤ C k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact show 0 ≤ C k*(D+2)+1+2*((k:ℝ)*D) by positivity
  refine ⟨C M.T,hc _,?_⟩
  intro a L ha hL f hf bf hs j q v w hw hq hv hd x
  have ih (k : ℕ) (y) :
      (∑ i ∈ Finset.range j, w i *
        |((attemptTest M (q i))^[k] f) y-((attemptTest M (v i))^[k] f) y|) ≤
        C k*L*(rankMark M a y+a) := by
    induction k generalizing y with
    | zero => simp [C]
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact attempt_sum ha.1 hD hL (hp a ha) hw hq hv hd
        (fun i => measurable_iterate_attemptTest M (q i) k hf)
        (fun i => measurable_iterate_attemptTest M (v i) k hf)
        (fun i => abs_iterate_attemptTest_le M (q i) k bf)
        (fun i => abs_iterate_attemptTest_le M (v i) k bf)
        (show 0 ≤ (k:ℝ)*D by positivity) (hc k)
        (fun i => inner_walk_bound (hp a ha) bf hs k (v i)) ih y
  exact ih M.T x

end ParticleReview.Shrinking.Peak
