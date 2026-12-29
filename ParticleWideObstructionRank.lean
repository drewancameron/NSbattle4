module

public import ParticleWideObstructionMesh

/-! # A fixed rank set with one-sided behavior at every selected endpoint

The exceptional set is common to all endpoints of a given row.
Its measure times the square root of the population is bounded by
δ/2^(i+1) while the neighborhood radius in the same units grows like i.
No regularity of a trace at the countably many grid points is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide

/-- The resulting indicator equals the right-hand step on the whole
window outside a Borel set B of negligible scaled measure. -/
theorem exists_asymmetric_set (K : ∀ n, Width n)
    (hw : ¬ RootBound K)
    {H : ℝ} (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Ioo 0 1 ∧ volume.real A ≤ δ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ℕ, ∃ B : Set ℝ, MeasurableSet B ∧
        sqrt (population (φ i)) * ranks.real B ≤ δ / 2^(i+1) ∧
        ∀ j < completed (K (φ i)) H,
          let b := r (time (K (φ i)) (j+1))
          let w := (i : ℝ) / sqrt (population (φ i))
          ∀ x ∈ Ico (b-w) (b+w), x ∉ B → (x ∈ A ↔ b ≤ x) := by
  let w (i n : ℕ) := (i : ℝ) / sqrt (population n)
  let E i n := windows (K n) H (w i n)
  let P i n := 2*w i n ≤ r H * fraction (K n)
  obtain ⟨φ,hm,hsep,hE,hB⟩ := sparse_rows (μ := ranks) E P (windows_small K hw hH) hδ
  let U i := E i (φ i)
  let V i := rightWindows (K (φ i)) H (w i (φ i))
  have hU (i) : MeasurableSet (U i) := measurableSet_windows _ _ _
  have hV (i) : MeasurableSet (V i) := measurableSet_rightWindows _ _ _
  have hVU (i) : V i ⊆ U i := rightWindows_subset _ _ (by unfold w; positivity)
  let A := marked U V
  have hA : MeasurableSet A := measurableSet_marked U V hU hV
  have ha : A ⊆ Ioo 0 1 := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact rightWindows_inside _ (hsep i) hi.1
  refine ⟨A,hA,ha,?_,φ,hm,?_⟩
  · have h : ranks.real A ≤ δ := (measureReal_mono (marked_subset hVU)).trans hE
    rwa [ranks,measureReal_restrict_apply hA,inter_eq_self_of_subset_left ha] at h
  intro i
  refine ⟨⋃ l, U (i+1+l),MeasurableSet.iUnion fun _ => hU _,hB i,?_⟩
  intro j hj b v x hx ht
  have hx' : x ∈ U i := mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,hx⟩
  exact (mem_marked_iff hVU hx' ht).trans (mem_rightWindows_iff _ (hsep i) hj hx)

private theorem ranks_Iio {a : ℝ} (ha : a ∈ Icc 0 1) :
    ranks.real (Iio a) = a := by
  rw [ranks,measureReal_restrict_apply measurableSet_Iio,Iio_inter_Ioo,min_eq_left ha.2,
    volume_real_Ioo,sub_zero,max_eq_left ha.1]

private theorem ranks_Ico {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    ranks.real (Ico a b) = b-a := by
  rw [← Iio_sdiff_Iio,measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio,
    ranks_Iio ha,ranks_Iio hb]

/-- Cumulative mass of the mark below the strict cut. -/
def cumulative (A : Set ℝ) (q : ℝ) := ranks.real (Iio q ∩ A)

private theorem cumulative_sub {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : a ≤ b) :
    cumulative A b - cumulative A a = ranks.real (Ico a b ∩ A) := by
  have h : Iio a ∩ A ⊆ Iio b ∩ A := inter_subset_inter_left A (Iio_subset_Iio hab)
  rw [cumulative,cumulative,← measureReal_sdiff h (measurableSet_Iio.inter hA),
    ← Iio_sdiff_Iio]
  congr 1
  ext x
  simp only [Set.mem_sdiff,mem_inter_iff]
  tauto

/-- The signed prior integral sees the positive part of the displacement
up to the measure of the common error set. -/
theorem cumulative_sub_posPart {A B : Set ℝ} (hA : MeasurableSet A) {b w q : ℝ}
    (hb : b ∈ Icc 0 1) (hq : q ∈ Icc 0 1) (hw : |q-b| ≤ w)
    (h : ∀ x ∈ Ico (b-w) (b+w), x ∉ B → (x ∈ A ↔ b ≤ x)) :
    |cumulative A q - cumulative A b - max (q-b) 0| ≤ ranks.real B := by
  obtain ⟨hl,hr⟩ := abs_le.mp hw
  rcases le_total b q with hle|hle
  · rw [max_eq_left (sub_nonneg.mpr hle), cumulative_sub hA hle, ← ranks_Ico hb hq hle]
    have he := measureReal_sdiff_add_inter (μ := ranks) (s := Ico b q) hA
    rw [show ranks.real (Ico b q ∩ A) - ranks.real (Ico b q) = -ranks.real (Ico b q \ A)
      by linarith only [he], abs_neg, abs_of_nonneg measureReal_nonneg]
    refine measureReal_mono ?_
    rintro x ⟨⟨hx,hx'⟩,ha⟩
    by_contra hn
    exact ha ((h x ⟨by linarith,by linarith⟩ hn).mpr hx)
  · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, abs_sub_comm, cumulative_sub hA hle,
      abs_of_nonneg measureReal_nonneg]
    refine measureReal_mono ?_
    rintro x ⟨⟨hx,hx'⟩,ha⟩
    by_contra hn
    exact hx'.not_ge ((h x ⟨by linarith,by linarith⟩ hn).mp ha)

end ParticleReview.Growing.Wide
