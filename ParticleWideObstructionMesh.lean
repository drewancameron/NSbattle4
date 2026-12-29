module

public import ParticleWideObstructionSelection
public import ParticleWideBase

/-! # Marking one side of the logarithmic mesh

When width divided by √N is unbounded, the total length of all C/√N
neighborhoods through H is arbitrarily small on arbitrarily late rows. Distinct
reference masses are separated on that scale. We can therefore
assign different values on the two sides of every mesh point.
The reference mass of batch j+1 is r(time k (j+1)). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide
variable {n : ℕ}

def ranks : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure ranks := by
  unfold ranks
  exact ⟨by simp⟩

def windows (k : Width n) (H w : ℝ) : Set ℝ :=
  ⋃ j ∈ Finset.range (completed k H),
    Ico (r (time k (j+1)) - w) (r (time k (j+1)) + w)

def rightWindows (k : Width n) (H w : ℝ) : Set ℝ :=
  ⋃ j ∈ Finset.range (completed k H),
    Ico (r (time k (j+1))) (r (time k (j+1)) + w)

theorem measurableSet_windows (k : Width n) (H w : ℝ) :
    MeasurableSet (windows k H w) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem measurableSet_rightWindows (k : Width n) (H w : ℝ) :
    MeasurableSet (rightWindows k H w) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem rightWindows_subset (k : Width n) (H : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    rightWindows k H w ⊆ windows k H w :=
  iUnion_mono fun _ => iUnion_mono fun _ => Ico_subset_Ico (sub_le_self _ hw) le_rfl

theorem windows_bound (k : Width n) {H : ℝ} (hH : 0 ≤ H) {C : ℝ} (hC : 0 ≤ C) :
    ranks.real (windows k H (C / sqrt (population n))) ≤
      (H * (2*C)) / ((width k : ℝ) / sqrt (population n)) := by
  let w := C / sqrt (population n)
  have hw : 0 ≤ w := by unfold w; positivity
  have hb (b : ℝ) : ranks.real (Ico (b-w) (b+w)) ≤ 2*w := by
    rw [ranks,measureReal_restrict_apply measurableSet_Ico]
    refine (measureReal_mono inter_subset_left (by simp)).trans ?_
    rw [volume_real_Ico, show b + w - (b - w) = 2*w by ring, max_eq_left (by positivity)]
  unfold windows
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun _ _ => hb _).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← scaled_fraction_eq]
  have hp := fraction_pos k
  have hs : 0 < sqrt (population n) := by unfold population; positivity
  calc
    _ = ((completed k H : ℝ) * fraction k) * (2*C) /
        (sqrt (population n) * fraction k) := by unfold w; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        ((sequential_le_time k _).trans (time_completed_le k hH)) (by positivity)) (by positivity)

theorem grid_gap (k : Width n) {H : ℝ} {i j : ℕ} (hij : i ≤ j)
    (hj : j < completed k H) :
    r (time k (j+1)) + r H * fraction k ≤ r (time k i) := by
  have ht := (time_mono k (Nat.le_succ j)).trans (time_succ_le_of_lt_completed k hj)
  have hc : r H ≤ r (time k j) := exp_le_exp.mpr (neg_le_neg ht)
  have hm : r (time k j) ≤ r (time k i) := exp_le_exp.mpr (neg_le_neg (time_mono k hij))
  rw [r_time_succ]
  linarith only [hm, mul_le_mul_of_nonneg_right hc (fraction_pos k).le]

theorem rightWindows_inside (k : Width n) {H w : ℝ}
    (hsep : 2*w ≤ r H * fraction k) : rightWindows k H w ⊆ Ioo 0 1 := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
  have hg := grid_gap k (Nat.zero_le j) (H := H) (Finset.mem_range.mp hj)
  rw [show time k 0 = 0 by simp [time], show r 0 = 1 by simp [r]] at hg
  have hn : 0 < r H * fraction k := mul_pos (exp_pos _) (fraction_pos _)
  exact ⟨lt_of_lt_of_le (exp_pos _) hx.1,hx.2.trans_le (by linarith only [hsep,hg,hn])⟩

theorem mem_rightWindows_iff (k : Width n) {H w : ℝ}
    (hsep : 2*w ≤ r H * fraction k) {j : ℕ} (hj : j < completed k H) {x : ℝ}
    (hx : x ∈ Ico (r (time k (j+1)) - w) (r (time k (j+1)) + w)) :
    x ∈ rightWindows k H w ↔ r (time k (j+1)) ≤ x := by
  constructor
  · intro hy
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hy
    rcases le_or_gt i j with h|h
    · exact (show r (time k (j+1)) ≤ r (time k (i+1)) from
        exp_le_exp.mpr (neg_le_neg (time_mono k (Nat.succ_le_succ h)))).trans hx'.1
    · have hg := grid_gap k (i := j+1) h (H := H) (Finset.mem_range.mp hi)
      linarith only [hg,hsep,hx.1,hx'.2]
  · exact fun hb => mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hb,hx.2⟩

variable (K : ∀ n, Width n)
    (hw : ¬ RootBound K)
include hw in
theorem windows_small {H : ℝ} (hH : 0 ≤ H) (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in atTop, ranks.real (windows (K n) H (i / sqrt (population n))) ≤ ε ∧
      2 * (i / sqrt (population n)) ≤ r H * fraction (K n) := by
  have hr : 0 < r H := exp_pos _
  let L := max (H*(2*i)/ε) (2*i/r H)
  have hf : ∃ᶠ n in atTop, L < (width (K n) : ℝ) / sqrt (population n) := by
    intro h
    exact hw ⟨L,h.mono fun n hn => le_of_not_gt hn⟩
  refine hf.mono fun n hn => ?_
  have h : (H*(2*i)) / ((width (K n) : ℝ) / sqrt (population n)) ≤ ε := by
    have hs : 0 < (width (K n) : ℝ) / sqrt (population n) := by
      unfold width population
      positivity
    have h₁ := (le_max_left _ _).trans hn.le
    rw [div_le_iff₀ hε] at h₁
    exact (div_le_iff₀ hs).mpr (by rwa [mul_comm ε])
  refine ⟨(windows_bound (K n) hH (Nat.cast_nonneg i)).trans h,?_⟩
  have h' : 2 * i / r H ≤ (width (K n) : ℝ) / sqrt (population n) := (le_max_right _ _).trans hn.le
  rw [← scaled_fraction_eq,div_le_iff₀ hr] at h'
  rw [← mul_div_assoc,div_le_iff₀ (by unfold population; positivity)]
  linarith only [h']

end ParticleReview.Growing.Wide
