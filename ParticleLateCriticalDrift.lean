module

public import ParticleLateCriticalMove
import RefreshGaussian
import RefreshGaussianRows
import RefreshPredictionDrift

/-! # Integrating the localized prediction drift

On the first window, changing the reference cutoff costs the rank
displacement times the small live fraction, up to a term of order a.
On the second, integrate the rank displacement only up to volume 2η.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n i j k K : ℕ}
    {a η C A B D t : ℝ} {E : Set (Noise M.toSamplerData n)}
    {f : Point d → ℝ} {ω : Noise M.toSamplerData n}

private theorem localized_drift (h : Kernel M C)
    (ha : 0 ≤ a) (hη : η ≤ 1) (haη : a ≤ η^2)
    (hv : η < remainingWeight n i) (hv' : 2 * remainingWeight n i ≤ r 1)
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
  have hη0 : 0 ≤ η := by
    apply le_trans _ hl
    unfold RefreshSchedule.liveMean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by unfold rankMark cutTest; split <;> simp)
      (by positivity)
  have hav : a ≤ η := by nlinarith
  have hx := (h.small ⟨ha,hq.trans hq'⟩ hf bf hs).2 (hav.trans hv.le)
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

private theorem cost (ht : TotalControl S n A) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (ht' : t ∈ Icc (0:ℝ) 1) (hv : remainingWeight n j ≤ t)
    (hq : ∀ ω ∈ E, S.currentMass n ω j ≤ t)
    (u : ℕ → Noise M.toSamplerData n → ℝ)
    (hu : ∀ i ∈ Finset.Ico j k, L2Cap (runLaw M.toSamplerData n) (E.indicator fun ω => |u i ω|) B)
    (hd : ∀ ω ∈ E, ∀ i ∈ Finset.Ico j k, |predictiveGap S f n ω i| ≤
      2 / population n + |u i ω| + D * |S.currentMass n ω i - remainingWeight n i|) :
    L2Cap (runLaw M.toSamplerData n)
      (E.indicator (predictionCost S f n j k))
      (remainingWeight n j * (2/population n + B) + D * (t * (A + 2/population n))) := by
  let U (i : ℕ) (ω : Noise M.toSamplerData n) :=
    eventWeight n (i+1) * (2 / population n + E.indicator (fun ω => |u i ω|) ω)
  have hN : 0 < population n := by unfold population; positivity
  have hx : L2Cap (runLaw M.toSamplerData n) (fun ω => ∑ i ∈ Finset.Ico j k, U i ω)
      (remainingWeight n j * (2 / population n + B)) := by
    have hn := L2Cap.sum (μ := runLaw M.toSamplerData n) (F := U)
      (A := fun i => eventWeight n (i+1) * (2 / population n + B))
      (Finset.Ico j k) (fun i hi =>
      ((L2Cap.const _ (by positivity : 0 ≤ 2 / population n)).add (hu i hi)).mul
        (eventWeight_succ_pos ..).le)
    apply hn.weaken
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (eventWeight_Ico_le ..) (by positivity)
  apply (hx.add ((ht.area ht' j k).mul hD)).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rank_area_le S n j k ω (hq ω hω) hv) hD))
    unfold predictionCost
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    unfold U
    rw [indicator_of_mem hω]
    exact (mul_le_mul_of_nonneg_left (hd ω hω i hi) (eventWeight_succ_pos ..).le).trans_eq
      (by ring)
  · rw [indicator_of_notMem hω]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos ..).le
      (add_nonneg (by positivity) (indicator_pos (fun _ => abs_nonneg _) _)))
      (mul_nonneg hD (integral_nonneg fun a => (mismatch_bounds S n j k a ω).1))

theorem Kernel.middle_cost (h : Kernel M C) (ht : TotalControl (.gaussian M) n A)
    (hc : Control (.gaussian M) n a E B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : 0 < η) (he : η ≤ 1) (ha : 0 ≤ a) (haη : a ≤ η^2)
    (hj : 2 * remainingWeight n j ≤ r 1) (hk : η < remainingWeight n k)
    (hE : Region (.gaussian M) n j k a η E)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0) :
    L2Cap (runLaw M.toSamplerData n)
      (E.indicator (predictionCost (.gaussian M) f n j (k+1)))
      (remainingWeight n j * (2/population n + C * (B + η * (A + A))) +
        2*η*C * (1 * (A + 2/population n))) := by
  let S := RefreshSchedule.gaussian M
  have hC := h.walk.pos
  have hv (i) (hi : i ∈ Finset.Ico j (k+1)) :
      η < remainingWeight n i ∧ 2 * remainingWeight n i ≤ r 1 := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    exact ⟨hk.trans_le (weight_anti n (Nat.le_of_lt_succ h2)),
      (mul_le_mul_of_nonneg_left (weight_anti n h1) zero_le_two).trans hj⟩
  apply cost ht (by positivity) (by positivity) ⟨zero_le_one,le_rfl⟩ (weight_one n j)
    (fun ω _ => (S.currentMass_bounds n ω j).2)
    (fun i ω => S.liveMean n ω i (moveMark M f (remainingWeight n i)))
  · exact fun i hi => h.move ht hc hη ha haη (hv i hi).1 (hv i hi).2
      (fun ω hω => (hE.middle ω hω i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)).1) hf bf hs
  · intro ω hω i hi
    have hs' := hE.middle ω hω i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)
    exact localized_drift h ha he haη (hv i hi).1 (hv i hi).2 hs'.1
      ((S.antitone_currentMass n ω (Finset.mem_Ico.mp hi).1).trans (hE.start ω hω)) hs'.2 hf bf hs

theorem Kernel.tail_cost (h : Kernel M C) (ht : TotalControl (.gaussian M) n A)
    (hA : 0 ≤ A) (hη : 0 < η) (he : 2*η ≤ r 1) (hk : remainingWeight n (k+1) ≤ η)
    (hE : Region (.gaussian M) n j k a η E)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (K : ℕ) :
    L2Cap (runLaw M.toSamplerData n)
      (E.indicator (predictionCost (.gaussian M) f n (k+1) K))
      (η * (2/population n + C * (A + A)) + C * (2*η * (A + 2/population n))) := by
  let S := RefreshSchedule.gaussian M
  have hC := h.walk.pos
  have hv (i) (hi : i ∈ Finset.Ico (k+1) K) : 2 * remainingWeight n i ≤ r 1 :=
    (mul_le_mul_of_nonneg_left ((weight_anti n (Finset.mem_Ico.mp hi).1).trans hk)
      zero_le_two).trans he
  have hN : 0 < population n := by unfold population; positivity
  apply L2Cap.weaken _ (add_le_add (mul_le_mul_of_nonneg_right hk (by positivity)) le_rfl)
  apply cost ht hC.le (by positivity)
    ⟨by positivity,he.trans (Real.exp_le_one_iff.mpr (by norm_num))⟩ (by linarith) hE.stop
    (fun i ω => S.liveMean n ω i (moveMark M f (remainingWeight n i)))
  · intro i hi
    exact (ht.move h.walk hf bf i (hv i hi)).upper
      (fun _ => indicator_le_self' (fun _ _ => abs_nonneg _) _)
  · exact fun ω _ i hi => h.walk.drift hf bf n i ω (hv i hi)

end ParticleReview.Shrinking.Small
