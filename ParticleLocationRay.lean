module

public import ParticleLocationSupport
import all ParticleHardRay

/-! # Separating two fitted ellipses after two strict attempts

Pick a diagonal displacement whose level straddles one. Its two halves
both pass the smaller quadratic level test. The midpoint and destination
lie inside the square and the curved band. For the other shape no
two admissible displacements can sum to a point of the test set. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge

private theorem between_levels {p q : Gate.Shape} (hp : 2 ≤ level p (1,1))
    (hpq : level p (1,1) < level q (1,1)) :
    ∃ t ∈ Ioo (0:ℝ) (3/4), level p (t,t) < 1 ∧ 1 < level q (t,t) := by
  obtain ⟨c,hpc,hcq⟩ := exists_between hpq
  have hc : 1 ∈ Ioo ((0:ℝ)^2 * c) ((3/4)^2 * c) := by
    constructor <;> linarith only [hp,hpc]
  have hf : Continuous fun t : ℝ => t^2 * c := by fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 3/4) hf.continuousOn hc
  have heq (w : Gate.Shape) : level w (t,t) = t^2 * level w (1,1) := by
    simpa using level_smul w t (1,1)
  have ht₂ := pow_pos ht.1 2
  refine ⟨t,ht,?_⟩
  rw [heq,heq]
  exact ⟨(mul_lt_mul_of_pos_left hpc ht₂).trans_eq he,
    he.symm.trans_lt (mul_lt_mul_of_pos_left hcq ht₂)⟩

theorem ray_separate {x : ℝ × ℝ} (hx : x ∈ Hard.core) {p q : Gate.Shape}
    (hp : 2 ≤ level p (1,1)) (hpq : level p (1,1) < level q (1,1))
    {w : ℝ} (hw : r (bandTime (3/8)) ≤ w) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ band (3/8) ∧ x ∉ V ∧
      0 < twoStep p w x V ∧ twoStep q w x V = 0 := by
  let V := band (3/8) ∩ {b | 1 < level q (b-x)}
  have ho : IsOpen (band (3/8)) :=
    isOpen_lt (show Continuous fun b : ℝ × ℝ => |b.2 - b.1^2| by fun_prop) continuous_const
  have hV : IsOpen V := ho.inter (isOpen_lt continuous_const
    ((continuous_level q).comp (continuous_id.sub continuous_const)))
  have hn : x ∉ V := by
    intro h
    have he : 1 < level q (x-x) := h.2
    norm_num [level,mul] at he
  refine ⟨V,hV,inter_subset_left,hn,?_,twoStep_null q w x hV.measurableSet (fun _ h => h.2.le)⟩
  obtain ⟨t,ht,hp',hq⟩ := between_levels hp hpq
  have hz := Hard.along_ray hx ht.1.le ht.2
  have hy := Hard.along_ray hx (t := t/2) (half_pos ht.1).le (by linarith only [ht.2])
  have hmem : x + (t,t) ∈ V := ⟨hz.2,by simpa only [mem_ofPred_eq,add_sub_cancel_left] using hq⟩
  have half : level p (t/2,t/2) < 1/4 := by
    rw [show (t/2,t/2) = (1/2:ℝ) • (t,t) by ext <;> simp [div_eq_mul_inv,mul_comm],
      level_smul]
    linarith only [hp']
  refine twoStep_pos hw hV inter_subset_left hmem hz.1 hy ?_ ?_
  · rw [add_sub_cancel_left]
    exact half
  · rw [add_sub_add_left_eq_sub,show (t,t) - (t/2,t/2) = (t/2,t/2) by
      ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> ring]
    exact half

end ParticleReview.Location
