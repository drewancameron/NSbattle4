module

public import ParticleLateRank
import StoppingCrossing

/-! # Integrated rank displacement from exact-width quadrature

At any fixed threshold every mismatched volume cell lies between
the true and assigned masses up to one mesh width. Integrating these
one-dimensional errors avoids a supremum over the test class.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def side (q a : ℝ) : ℝ := if q < a then 1 else 0

def mismatch (n j k : ℕ) (a : ℝ) (ω : Noise M.toSamplerData n) :=
  ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) *
    |side (S.currentMass n ω i) a - side (remainingWeight n i) a|

theorem mismatch_le (n j k : ℕ) (a : ℝ) (ω : Noise M.toSamplerData n) :
    mismatch S n j k a ω ≤ |gridTotal S (rankMark M a) n ω k - a| + 2 / population n := by
  let T := gridTotal S (rankMark M a) n ω k
  let v := remainingWeight n
  let m := 1 / population n
  let L := min a T - m
  let U := max a T + m
  let F := fun i => min U (max L (v i))
  have hm : 0 ≤ m := by unfold m population; positivity
  have hlu : L ≤ U := by unfold L U; linarith [show min a T ≤ max a T from min_le_max]
  have he (i) : eventWeight n (i+1) = v i - v (i+1) := rfl
  have hw (i) : v i - v (i+1) ≤ m := eventWeight_succ_le_mesh n i
  have hs (i) (hi : i ∈ Finset.Ico j k) :
      eventWeight n (i+1) * |side (S.currentMass n ω i) a - side (v i) a| ≤
      -F (i+1) - -F i := by
    have hvi : v (i+1) ≤ v i := sub_nonneg.mp (eventWeight_succ_pos n i).le
    have hmono : F (i+1) ≤ F i :=
      min_le_min le_rfl (max_le_max le_rfl hvi)
    have heq (hl : L ≤ v (i+1)) (hu : v i ≤ U) :
        -F (i+1) - -F i = eventWeight n (i+1) := by
      rw [he]
      unfold F
      rw [max_eq_right hl,max_eq_right (hl.trans hvi),min_eq_right hu,
        min_eq_right (hvi.trans hu)]
      ring
    unfold side
    by_cases h : S.currentMass n ω i < a
    · rw [ite_eq_left h]
      split
      · simp; linarith
      · rename_i h'
        have ht : v i ≤ T := rankMark_after S h (Finset.mem_Ico.mp hi).2.le
        rw [heq (by unfold L; linarith [min_le_left a T,hw i])
          (by unfold U; linarith [le_max_right a T])]
        simp
    · rw [ite_eq_right h]
      split
      · rename_i h'
        have ht : T ≤ v (i+1) := rankMark_before S (le_of_not_gt h) (Finset.mem_Ico.mp hi).2
        rw [heq (by unfold L; linarith [min_le_right a T])
          (by unfold U; linarith [le_max_left a T])]
        simp
      · simp; linarith
  rcases le_total j k with hj|hj
  · apply (Finset.sum_le_sum hs).trans
    rw [Finset.sum_Ico_sub (fun i => -F i) hj]
    have hf : F j ≤ U := min_le_left ..
    have hg : L ≤ F k := le_min hlu (le_max_left ..)
    have hdiff : U - L = |T-a| + 2 / population n := by
      unfold U L m
      rcases le_total a T with h|h
      · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    exact (show -F k - -F j ≤ U - L by linarith).trans_eq hdiff
  · simp only [mismatch,Finset.Ico_eq_empty_of_le hj,Finset.sum_empty]
    unfold population
    positivity

private theorem side_integral {η q : ℝ} (hq : 0 ≤ q) (hu : q ≤ η) :
    ∫ a in Ioc (0:ℝ) η, side q a = η - q := by
  change (∫ a in Ioc (0:ℝ) η, (Ioi q).indicator (1 : ℝ → ℝ) a) = _
  have hi : Ioi q ∩ Ioc 0 η = Ioc q η := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hq.trans_lt h.1,h.2⟩⟩
  rw [integral_indicator_one measurableSet_Ioi,measureReal_restrict_apply measurableSet_Ioi,
    hi,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hu)]

private theorem side_int {η : ℝ} (q : ℝ) :
    IntegrableOn (side q) (Ioc 0 η) volume :=
  Integrable.of_bound (show Measurable (side q) from Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun a => by simp only [side]; split <;> simp)

theorem rank_area_le (n j k : ℕ) (ω : Noise M.toSamplerData n) {η : ℝ}
    (hq : S.currentMass n ω j ≤ η) (hv : remainingWeight n j ≤ η) :
    (∑ i ∈ Finset.Ico j k, eventWeight n (i+1) *
      |S.currentMass n ω i - remainingWeight n i|) ≤
      ∫ a in Ioc 0 η, mismatch S n j k a ω := by
  unfold mismatch
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro i hi
    have hj := (Finset.mem_Ico.mp hi).1
    have hx := (S.antitone_currentMass n ω hj).trans hq
    have hy : remainingWeight n i ≤ η := by
      apply le_trans _ hv
      unfold remainingWeight
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Nat.cast_le.mpr hj)) (by positivity))
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (eventWeight_succ_pos ..).le
    have h := abs_integral_le_integral_abs (μ := volume.restrict (Ioc (0:ℝ) η))
      (f := fun a => side (S.currentMass n ω i) a - side (remainingWeight n i) a)
    rw [integral_sub (side_int _) (side_int _),side_integral (S.currentMass_bounds n ω i).1 hx,
      side_integral (show 0 ≤ remainingWeight n i from (Real.exp_pos _).le) hy,sub_sub_sub_cancel_left,abs_sub_comm] at h
    exact h
  · exact fun i _ => (((side_int _).sub (side_int _)).abs).const_mul _

end ParticleReview.Shrinking
