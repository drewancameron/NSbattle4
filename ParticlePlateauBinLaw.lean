module

public import ParticlePlateauBinInverse

/-! # The uniform rank law

The affine map on each bin carries its weighted uniform law to restricted
Lebesgue measure. The bins partition the half-open interval pointwise. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Plateau.Weights

variable {m : ℕ} (w : Weights m)

theorem bins_union : (⋃ i, Ico (w.left i) (w.left i + w.p i)) = Ico (0:ℝ) 1 := by
  ext z
  rw [mem_iUnion]
  exact ⟨fun ⟨i,h⟩ => ⟨(w.left_nonneg i).trans h.1, h.2.trans_le (w.right_le_one i)⟩,
    fun hz => w.exists_bin hz⟩

theorem bins_disjoint :
    Pairwise (fun i j => Disjoint (Ico (w.left i) (w.left i + w.p i))
      (Ico (w.left j) (w.left j + w.p j))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hi.2.not_ge ((w.right_le_left h).trans hj.1)
  · exact hj.2.not_ge ((w.right_le_left h).trans hi.1)

/-- The state weight is the Jacobian of the within-bin parametrization. -/
theorem map_rank_bin (i : Fin m) :
    ENNReal.ofReal (w.p i) • uniform.map (w.rank ∘ Prod.mk i) =
      volume.restrict (Ico (w.left i) (w.left i + w.p i)) := by
  let F : ℝ → ℝ := fun u => w.left i + w.p i * u
  have hF : Measurable F := measurable_const.add (measurable_const_mul _)
  have hmap : ENNReal.ofReal (w.p i) • volume.map F = volume := by
    change ENNReal.ofReal (w.p i) • volume.map ((w.left i + ·) ∘ (w.p i * ·)) = volume
    rw [← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      ← Measure.map_smul _ (measurable_const_add _).aemeasurable]
    have h := Real.smul_map_volume_mul_left (w.pos i).ne'
    rw [abs_of_pos (w.pos i)] at h
    rw [h, map_add_left_eq_self]
  have hpre : F ⁻¹' Ico (w.left i) (w.left i + w.p i) = Ico (0:ℝ) 1 := by
    ext u
    simp only [F, mem_preimage, mem_Ico, le_add_iff_nonneg_right, add_lt_add_iff_left]
    exact and_congr (mul_nonneg_iff_of_pos_left (w.pos i))
      (by simpa only [mul_one] using mul_lt_mul_iff_right₀ (b := u) (c := 1) (w.pos i))
  change ENNReal.ofReal (w.p i) • uniform.map (F ∘ Subtype.val) = _
  rw [← Measure.map_map hF measurable_subtype_coe, uniform,
    map_comap_subtype_coe measurableSet_Ico, ← hpre, ← Measure.restrict_map hF measurableSet_Ico,
    ← Measure.restrict_smul, hmap]

theorem map_rank : w.prior.map w.rank = volume.restrict (Ico (0:ℝ) 1) := by
  rw [prior, stateLaw, Measure.prod_sum_left, Measure.map_sum w.measurable_rank.aemeasurable,
    ← w.bins_union, Measure.restrict_iUnion w.bins_disjoint (fun _ => measurableSet_Ico)]
  congr 1
  funext i
  rw [Measure.prod_smul_left, Measure.dirac_prod,
    Measure.map_smul _ w.measurable_rank.aemeasurable,
    Measure.map_map w.measurable_rank measurable_prodMk_left]
  exact w.map_rank_bin i

theorem map_decode : (volume.restrict (Ioo (0:ℝ) 1)).map w.decode = w.prior := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico, ← w.map_rank,
    Measure.map_map w.measurable_decode w.measurable_rank,
    show w.decode ∘ w.rank = id from funext w.decode_rank, Measure.map_id]

end ParticleReview.Plateau.Weights
