module

public import ParticleTimeEnergyPacking
import all ParticleTimeEnergyPacking
import all ParticleTimeEnergyConvex
import Mathlib.Tactic.Module

/-! # The outer tube of a convex cut

Rescale the observation ball to radius two. Distance from the cut is
convex. At an exterior point it increases at least linearly on the ray
from a nearest point, so a signed coordinate step leaves the tube.
Packing translates in each of those directions gives the volume bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real NestedSampling
open scoped Pointwise
namespace ParticleReview.Shrinking
variable {d : ℕ} {F : Set (Point d)} {R u : ℝ}

private theorem travel_tube_convex (hne : F.Nonempty) (hc : IsClosed F) (hcv : Convex ℝ F)
    (x : Point d) (R : ℝ) : ConvexOn ℝ univ (fun y : Point d => infDist (x+R • y) F) := by
  refine ⟨convex_univ,?_⟩
  intro y _ z _ a b ha hb hab
  obtain ⟨p,hp,hyp⟩ := hc.exists_infDist_eq_dist hne (x+R • y)
  obtain ⟨q,hq,hzq⟩ := hc.exists_infDist_eq_dist hne (x+R • z)
  refine (infDist_le_dist_of_mem (hcv hp hq ha hb hab)).trans ?_
  dsimp only
  rw [hyp,hzq,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have he : x + R • (a • y + b • z) - (a • p + b • q) =
      a • (x + R • y - p) + b • (x + R • z - q) := by
    calc
      _ = (a+b) • x + R • (a • y + b • z) - (a • p + b • q) := by rw [hab,one_smul]
      _ = _ := by module
  rw [he]
  refine (norm_add_le ..).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,smul_eq_mul,smul_eq_mul]

private def travelDirections (d : ℕ) : Finset (Point d) := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  exact Finset.univ.image (fun i => b i) ∪ Finset.univ.image (fun i => -b i)

private theorem travelDirections_norm (v : Point d) (hv : v ∈ travelDirections d) : ‖v‖ ≤ 1 := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  unfold travelDirections at hv
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (b.orthonormal.1 i).le
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rw [norm_neg]
  exact (b.orthonormal.1 i).le

private theorem travel_tube_exit (hd : 0 < (d:ℝ)) (hne : F.Nonempty) (hc : IsClosed F)
    (hcv : Convex ℝ F) (x y : Point d) (hR : 0 < R) (hu : 0 < u) (hy : x+R • y ∉ F) :
    ∃ v ∈ travelDirections d, u < infDist (x+R • (y + (d*u/R) • v)) F := by
  classical
  let E (w : Point d) := infDist (x+R • w) F
  have hE : ConvexOn ℝ univ E := travel_tube_convex hne hc hcv x R
  have hp : 0 < E y := (hc.notMem_iff_infDist_pos hne).mp hy
  obtain ⟨p,hp',he⟩ := hc.exists_infDist_eq_dist hne (x+R • y)
  let z := R⁻¹ • (p-x)
  have hz : x+R • z = p := by unfold z; rw [smul_inv_smul₀ hR.ne',add_sub_cancel]
  have hzero : E z = 0 := by unfold E; rw [hz]; exact infDist_zero_of_mem hp'
  have hdist : E y = R*‖y-z‖ := by
    unfold E
    rw [he,dist_eq_norm,← hz,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
      Real.norm_of_nonneg hR.le]
  let t := u/E y
  have ht : 0 < t := by unfold t; positivity
  have hlen : (d:ℝ) * ‖t • (y-z)‖ ≤ d*u/R := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,le_div_iff₀ hR]
    have ht' : t * (R*‖y-z‖) = u := by rw [← hdist]; exact div_mul_cancel₀ u hp.ne'
    exact le_of_eq (by linear_combination (d:ℝ)*ht')
  by_contra! h
  have hsub : Convex ℝ {w | E w ≤ u} := by simpa using hE.convex_le u
  have hstep : E (y+t • (y-z)) ≤ u := by
    apply energy_coordinate_hull hd hsub y _ (by positivity : 0 < d*u/R) hlen
    · intro i
      exact h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    · intro i
      exact h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hr := energy_radial hE z y hzero ht
  linarith only [hp,hr,hstep,show t*E y = u from div_mul_cancel₀ u hp.ne']

private theorem travel_tube_unit (hd : 0 < (d:ℝ)) (hne : F.Nonempty) (hc : IsClosed F)
    (hcv : Convex ℝ F) (x : Point d) (hR : 0 < R) (hu : 0 < u) :
    volume.real {y : Point d | ‖y‖ < 2 ∧ x+R • y ∉ F ∧ infDist (x+R • y) F ≤ u} ≤
      (travelDirections d).card * (d*u/R) * ((2+1)^d * volume.real (ball (0 : Point d) 1)) := by
  let E (w : Point d) := infDist (x+R • w) F
  have hE : ConvexOn ℝ univ E := travel_tube_convex hne hc hcv x R
  have hm : Measurable E := (continuous_infDist_pt F).measurable.comp (by fun_prop)
  let B (v : Point d) := {g : Point d | ‖g‖ ≤ 2 ∧ E g ≤ u ∧ u < E (g + (d*u/R) • v)}
  have hfin : volume (⋃ v ∈ travelDirections d, B v) ≠ ⊤ := by
    refine measure_ne_top_of_subset (s := closedBall (0 : Point d) 2) ?_
      (measure_closedBall_lt_top (μ := volume)).ne
    intro g hg
    obtain ⟨v,_,hv⟩ := mem_iUnion₂.mp hg
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hv.1
  refine (measureReal_mono ?_ hfin).trans
    ((measureReal_biUnion_finset_le (travelDirections d) B).trans ?_)
  · rintro g ⟨hg,hg',hgu⟩
    obtain ⟨v,hv,hex⟩ := travel_tube_exit hd hne hc hcv x g hR hu hg'
    exact mem_iUnion₂.mpr ⟨v,hv,hg.le,hgu,hex⟩
  · rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => energy_pack_direction hE (travelDirections_norm v hv)
      (by positivity : 0 < d*u/R) (x := 0) (a := u) (by norm_num : (1:ℝ) ≤ 2) ?_ ?_
    · have hm' : Measurable (fun g => E (g + (d*u/R) • v)) := by fun_prop
      exact (measurableSet_le measurable_norm measurable_const).inter
        ((measurableSet_le hm measurable_const).inter (measurableSet_lt measurable_const hm'))
    · intro g hg
      rw [zero_add]
      exact hg

/-- The constant is uniform over the centre, radius and convex cut.
The set measured here lies outside the cut and within distance u of it. -/
theorem time_travel_tube (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Point d)), F.Nonempty → IsClosed F → Convex ℝ F →
      ∀ (x : Point d) {R u : ℝ}, 0 < R → 0 < u →
        volume.real (ball x (2*R) ∩ {y | y ∉ F ∧ infDist y F ≤ u}) ≤ C*u*R^(d-1) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let C := (travelDirections d).card * (d:ℝ) * ((2+1)^d * volume.real (ball (0 : Point d) 1))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro F hne hc hcv x R u hR hu
  let S := ball x (2*R) ∩ {y | y ∉ F ∧ infDist y F ≤ u}
  let B := {y : Point d | ‖y‖ < 2 ∧ x+R • y ∉ F ∧ infDist (x+R • y) F ≤ u}
  have he : (fun g => x+g) ⁻¹' S = R • B := by
    ext g
    rw [← preimage_smul_inv₀ hR.ne']
    change (x+g ∈ ball x (2*R) ∧ x+g ∉ F ∧ infDist (x+g) F ≤ u) ↔
      ‖R⁻¹ • g‖ < 2 ∧ x+R • R⁻¹ • g ∉ F ∧ infDist (x+R • R⁻¹ • g) F ≤ u
    rw [smul_inv_smul₀ hR.ne',mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),inv_mul_lt_iff₀ hR,mul_comm R]
  have hvol : volume.real S = R^d * volume.real B := by
    rw [Measure.real,← measure_preimage_add volume x S,he,
      Measure.addHaar_smul_of_nonneg volume hR.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hvol]
  refine (mul_le_mul_of_nonneg_left (travel_tube_unit hd' hne hc hcv x hR hu)
    (pow_nonneg hR.le d)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) : C ≤ C+1) hu.le) (by positivity))
  unfold C
  rw [show R^d = R^(d-1)*R by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp

end ParticleReview.Shrinking
