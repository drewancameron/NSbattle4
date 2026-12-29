module

public import ParticleLateCriticalDrift
import all ParticleLateCriticalMove
import all ParticleLateCriticalDrift
import RefreshGaussian
import RefreshGaussianRows
import RefreshPredictionDrift

/-! # Drift between the fixed prefix and a shrinking intermediate volume

The live fraction bound η and the intermediate volume u can differ.
For each weight v above u, the off-cut normalized move costs a/v ≤ η.
Integrating over ranks only up to twice the starting weight keeps the
factor of that weight on both drift terms. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n i j k K : ℕ}
    {a η C A B D t : ℝ} {E : Set (Noise M.toSamplerData n)}
    {f : Point d → ℝ} {ω : Noise M.toSamplerData n}

theorem Kernel.band_move (h : Kernel M C) (ht : TotalControl (.gaussian M) n A)
    (hc : Control (.gaussian M) n a E B)
    (hη : 0 < η) (ha : 0 ≤ a) (he : η ≤ 1)
    (haη : a ≤ η * remainingWeight n i) (hv' : 2 * remainingWeight n i ≤ r 1)
    (hE : ∀ ω ∈ E, a ≤ (RefreshSchedule.gaussian M).currentMass n ω i)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) :
    L2Cap (runLaw M.toSamplerData n)
      (E.indicator fun ω => |(RefreshSchedule.gaussian M).liveMean n ω i
        (moveMark M f (remainingWeight n i))|)
      (C * (B + η * (A + A))) := by
  let v := remainingWeight n i
  let g := fun x => moveMark M f v x / (C*v)
  have hC := h.walk.pos
  have hp : 0 < v := Real.exp_pos _
  have hav : a ≤ v := haη.trans (mul_le_of_le_one_left hp.le he)
  have hsmall := (h.small ⟨ha,hav.trans (show v ≤ r 1 by change 2*v ≤ _ at hv'; linarith)⟩ hf bf hs).1
  have hg : Measurable g := (measurable_moveMark M hf v).div_const _
  have bg (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos (mul_pos hC hp),div_le_iff₀ (mul_pos hC hp),one_mul]
    exact h.walk.mark hf bf hp.le hv' x
  have sg (x) (hx : a ≤ M.mass x) : |g x| ≤ η := by
    unfold g
    rw [abs_div,abs_of_pos (mul_pos hC hp),div_le_iff₀ (mul_pos hC hp),
      moveMark,hs x hx,sub_zero]
    apply (hsmall v x).trans
    rw [show rankMark M a x = 0 from ite_eq_right hx.not_gt,zero_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left haη hC.le
  have hz : (∫ x, cutTest M v g x ∂M.prior) = 0 := by
    have hh (x) : cutTest M v g x = cutTest M v (moveMark M f v) x / (C*v) := by
      unfold cutTest g
      split <;> simp
    simp_rw [hh]
    rw [integral_div,moveMark_zero M hf bf,zero_div]
  apply ((split_live hc ht hη hav hE hg bg sg hz).mul hC.le).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    let L := (RefreshSchedule.gaussian M).liveMean n ω i
    have hL : L g = L (moveMark M f v) / (C*v) := by
      simp only [L,RefreshSchedule.liveMean,g,← Finset.sum_div]
      ring
    change |L (moveMark M f v)| ≤ C * |v * L g|
    rw [hL,← abs_of_pos hC,← abs_mul,abs_of_pos hC,← mul_assoc,mul_div_cancel₀ _ (mul_pos hC hp).ne']
  · simp only [indicator_of_notMem hω,mul_zero,le_refl]

private theorem band_drift (h : Kernel M C)
    (ha : 0 ≤ a) (hav : a ≤ remainingWeight n i)
    (haη : a ≤ η) (hv' : 2 * remainingWeight n i ≤ r 1)
    (hq : a ≤ (RefreshSchedule.gaussian M).currentMass n ω i)
    (hq' : (RefreshSchedule.gaussian M).currentMass n ω i ≤ r 1)
    (hl : (RefreshSchedule.gaussian M).liveMean n ω i (rankMark M a) ≤ η)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hs : ∀ x, a ≤ M.mass x → f x = 0) :
    let S := RefreshSchedule.gaussian M
    let v := remainingWeight n i
    |predictiveGap S f n ω i| ≤
      (2 / population n + |S.liveMean n ω i (moveMark M f v)|) +
        (2*η*C) * |S.currentMass n ω i - v| := by
  intro S v
  let q := S.currentMass n ω i
  let P := survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 f
  let L := S.liveMean n ω i
  have hC := h.walk.pos
  have hP : |P - L (replacementTest M q f)| ≤ 2 / population n := by
    have ht := S.abs_survivorRefreshMean_sub_liveProduct n ω i bf
    rw [mul_one,show refreshProduct M S.moves q f = replacementTest M q f by
      rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ hf bf]] at ht
    exact ht
  have hL (u w : Point d → ℝ) :
      L (fun x => u x - w x) = L u - L w := by
    simp only [L,RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
  have hx := (h.small ⟨ha,hq.trans hq'⟩ hf bf hs).2 hav
    (by linarith) hq hq'
  have hR : |L (replacementTest M q f) - L (replacementTest M v f)| ≤
      2*η*C * |q-v| := by
    rw [← hL]
    let g := fun x => C * |q-v| * (rankMark M a x + a)
    have hm : L g = C * |q-v| * (L (rankMark M a) + a) := by
      simp only [L,RefreshSchedule.liveMean,g,← Finset.mul_sum,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
        Nat.cast_ofNat]
      field_simp
    apply le_trans (b := L g)
    · unfold L RefreshSchedule.liveMean
      rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2)]
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun _ _ => hx _)) (by positivity)
    · rw [hm]
      apply (mul_le_mul_of_nonneg_left (show L (rankMark M a) + a ≤ 2*η by
        change L (rankMark M a) ≤ η at hl; linarith) (by positivity : 0 ≤ C * |q-v|)).trans_eq
      ring
  change |P - L f| ≤ (2 / population n + |L (fun x => replacementTest M v f x - f x)|) + _
  rw [hL]
  exact (abs_sub_le _ (L (replacementTest M q f)) _).trans
    ((add_le_add hP ((abs_sub_le _ (L (replacementTest M v f)) _).trans
      (add_le_add hR le_rfl))).trans_eq (by ring))

theorem Kernel.band_middle_cost (h : Kernel M C) (ht : TotalControl (.gaussian M) n A)
    (hc : Control (.gaussian M) n a E B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : 0 < η) (he : η ≤ 1) (ha : 0 ≤ a)
    (hj : 2 * remainingWeight n j ≤ r 1) (hk : a ≤ η * remainingWeight n k)
    (hstart : ∀ ω ∈ E, (RefreshSchedule.gaussian M).currentMass n ω j ≤ 2 * remainingWeight n j)
    (hm : ∀ ω ∈ E, ∀ i ≤ k, a ≤ (RefreshSchedule.gaussian M).currentMass n ω i ∧
      (RefreshSchedule.gaussian M).liveMean n ω i (rankMark M a) ≤ η)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0) :
    L2Cap (runLaw M.toSamplerData n)
      (E.indicator (predictionCost (.gaussian M) f n j (k+1)))
      (remainingWeight n j * (2/population n + C * (B + η * (A + A))) +
        2*η*C * (2 * remainingWeight n j * (A + 2/population n))) := by
  let S := RefreshSchedule.gaussian M
  have hC := h.walk.pos
  have hv (i) (hi : i ∈ Finset.Ico j (k+1)) :
      a ≤ η * remainingWeight n i ∧ 2 * remainingWeight n i ≤ r 1 := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    exact ⟨hk.trans (mul_le_mul_of_nonneg_left (weight_anti n (Nat.le_of_lt_succ h2)) hη.le),
      (mul_le_mul_of_nonneg_left (weight_anti n h1) zero_le_two).trans hj⟩
  have hp : 0 < remainingWeight n j := Real.exp_pos _
  apply cost ht (by positivity) (by positivity)
    ⟨by positivity,hj.trans (Real.exp_le_one_iff.mpr (by norm_num))⟩ (by linarith) hstart
    (fun i ω => S.liveMean n ω i (moveMark M f (remainingWeight n i)))
  · exact fun i hi => h.band_move ht hc hη ha he (hv i hi).1 (hv i hi).2
      (fun ω hω => (hm ω hω i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)).1) hf bf hs
  · intro ω hω i hi
    have hs' := hm ω hω i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)
    exact band_drift h ha ((hv i hi).1.trans (mul_le_of_le_one_left (Real.exp_pos _).le he))
      (hk.trans (mul_le_of_le_one_right hη.le (weight_one ..))) (hv i hi).2 hs'.1
      ((S.antitone_currentMass n ω (Finset.mem_Ico.mp hi).1).trans ((hstart ω hω).trans hj))
      hs'.2 hf bf hs

end ParticleReview.Shrinking.Small
