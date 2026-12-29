module

public import ParticlePlateauBins

/-! # Inverting the finite-state rank

The inverse exists on the entire half-open unit interval. Elsewhere it
returns the pair with rank zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Plateau.Weights

variable {m : ℕ} (w : Weights m)

private theorem sum_le_of_right_le {z : ℝ} (hz : 0 ≤ z) (s : Finset (Fin m))
    (hs : ∀ i ∈ s, w.left i + w.p i ≤ z) : ∑ i ∈ s, w.p i ≤ z := by
  rcases s.eq_empty_or_nonempty with he|hn
  · simpa [he] using hz
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image id hn
  apply le_trans _ (hs i hi)
  rw [w.right_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax j hj⟩) (fun j _ _ => (w.pos j).le)

/-- Choose the first right endpoint strictly above the rank. -/
theorem exists_bin {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) :
    ∃ i, z ∈ Ico (w.left i) (w.left i + w.p i) := by
  let s := Finset.univ.filter (fun i => z < w.left i + w.p i)
  have hn : s.Nonempty := by
    by_contra h
    apply hz.2.not_ge
    rw [← w.total]
    exact w.sum_le_of_right_le hz.1 _ fun i hi =>
      le_of_not_gt fun hlt => h ⟨i, Finset.mem_filter.mpr ⟨hi,hlt⟩⟩
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image id hn
  refine ⟨i, w.sum_le_of_right_le hz.1 _ ?_, (Finset.mem_filter.mp hi).2⟩
  intro j hj
  exact le_of_not_gt fun hlt => (Finset.mem_filter.mp hj).2.not_ge
    (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))

theorem exists_rank {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : ∃ x, w.rank x = z := by
  obtain ⟨i,hlo,hhi⟩ := w.exists_bin hz
  have hu : (z - w.left i) / w.p i ∈ U := by
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) (w.pos i).le,
      (div_lt_one (w.pos i)).mpr (by linarith)⟩
  refine ⟨(i, ⟨_,hu⟩), ?_⟩
  simp only [rank, mul_div_cancel₀ _ (w.pos i).ne', add_sub_cancel]

theorem corrected_mem (z : ℝ) : (if z ∈ U then z else 0) ∈ U := by
  split
  · assumption
  · exact ⟨le_rfl,zero_lt_one⟩

def decode (z : ℝ) : Fin m × U := (w.exists_rank (corrected_mem z)).choose

theorem rank_decode_eq (z : ℝ) : w.rank (w.decode z) = if z ∈ U then z else 0 :=
  (w.exists_rank (corrected_mem z)).choose_spec

theorem rank_decode {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) : w.rank (w.decode z) = z :=
  (w.rank_decode_eq z).trans (ite_eq_left hz)

theorem decode_rank (x : Fin m × U) : w.decode (w.rank x) = x :=
  w.rank_injective (w.rank_decode (w.rank_mem x))

theorem measurable_decode : Measurable w.decode := by
  have : StandardBorelSpace U := measurableSet_Ico.standardBorel
  apply (w.measurable_rank.measurableEmbedding w.rank_injective).measurable_comp_iff.mp
  rw [show w.rank ∘ w.decode = fun z => if z ∈ U then z else 0 from funext w.rank_decode_eq]
  exact Measurable.ite measurableSet_Ico measurable_id measurable_const

/-- The auxiliary variable is recoverable even at a bin endpoint. -/
def rankEquiv : (Fin m × U) ≃ᵐ U where
  toFun x := ⟨w.rank x, w.rank_mem x⟩
  invFun u := w.decode u
  left_inv := w.decode_rank
  right_inv u := Subtype.ext (w.rank_decode u.property)
  measurable_toFun := w.measurable_rank.subtype_mk
  measurable_invFun := w.measurable_decode.comp measurable_subtype_coe

end ParticleReview.Plateau.Weights
