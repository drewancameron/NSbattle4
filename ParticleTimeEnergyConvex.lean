module

public import Challenge
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module

/-! # Finite escape directions for convex energies

If none of the signed coordinate steps leaves a convex sublevel, the
sublevel contains their convex hull. A short continuation of the ray
from the zero of the energy contradicts this inclusion.
-/

@[expose] public section
noncomputable section
open NestedSampling Set Real
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem energy_segment {S : Set (Point d)} (hS : Convex ℝ S)
    {y b : Point d} {r a : ℝ} (hr : 0 < r) (ha : |a| ≤ r)
    (hp : y + r • b ∈ S) (hm : y + r • (-b) ∈ S) :
    y + a • b ∈ S := by
  let u := (1 + a/r)/2
  let v := (1 - a/r)/2
  have h : |a/r| ≤ 1 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact ha
  have hu : 0 ≤ u := by unfold u; linarith only [(abs_le.mp h).1]
  have hv : 0 ≤ v := by unfold v; linarith only [(abs_le.mp h).2]
  have huv : u+v = 1 := by unfold u v; ring
  have huv' : u*r-v*r = a := by unfold u v; field_simp; ring
  have hh := hS hp hm hu hv huv
  rwa [smul_add,smul_add,smul_neg,smul_neg,smul_smul,smul_smul,add_add_add_comm,
    ← add_smul,huv,one_smul,← sub_eq_add_neg,← sub_smul,huv'] at hh

private theorem energy_coordinate_hull (hd : 0 < (d:ℝ))
    {S : Set (Point d)} (hS : Convex ℝ S) (y x : Point d)
    {r : ℝ} (hr : 0 < r) (hx : d * ‖x‖ ≤ r)
    (hp : ∀ i, y + r • EuclideanSpace.basisFun (Fin d) ℝ i ∈ S)
    (hm : ∀ i, y + r • (-EuclideanSpace.basisFun (Fin d) ℝ i) ∈ S) :
    y + x ∈ S := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h (i : Fin d) : y + (d:ℝ) • (x i • b i) ∈ S := by
    rw [smul_smul]
    apply energy_segment hS hr _ (hp i) (hm i)
    rw [abs_mul,abs_of_pos hd,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) hd.le).trans hx
  have hsum : ∑ _ : Fin d, (d:ℝ)⁻¹ = 1 := by simp [hd.ne']
  have hg := hS.sum_mem (t := Finset.univ) (w := fun _ : Fin d => (d:ℝ)⁻¹)
    (fun _ _ => by positivity) hsum (fun i _ => h i)
  have hb : ∑ i, x i • b i = x := b.sum_repr x
  simpa only [smul_add,inv_smul_smul₀ hd.ne',Finset.sum_add_distrib,
    ← Finset.sum_smul,hsum,one_smul,hb] using hg

private theorem energy_radial {E : Point d → ℝ} (hcv : ConvexOn ℝ Set.univ E)
    (z y : Point d) (hz : E z = 0) {t : ℝ} (ht : 0 < t) :
    (1+t)*E y ≤ E (y + t • (y-z)) := by
  have ht' : 0 < 1+t := by positivity
  have h := hcv.2 (mem_univ (y + t • (y-z))) (mem_univ z)
    (show 0 ≤ (1+t)⁻¹ by positivity) (show 0 ≤ (1+t)⁻¹*t by positivity)
    (by field_simp)
  rw [mul_smul,← smul_add] at h
  have hv : y + t • (y-z) + t • z = (1+t) • y := by module
  rw [hv,inv_smul_smul₀ ht'.ne',hz,smul_zero,add_zero,smul_eq_mul,
    le_inv_mul_iff₀ ht'] at h
  exact h

/-- A fixed finite family of unit vectors leaves each high shell in one
step of length proportional to its width divided by e^(1-β). -/
theorem time_energy_directions_convex (hd : 2 ≤ d) {E : Point d → ℝ}
    (hcv : ConvexOn ℝ Set.univ E) (z : Point d) (hz : E z = 0) {A β : ℝ}
    (hA : 0 < A) (hb : 0 < β) (hβ : β < 1)
    (hg : ∀ y : Point d, 1 ≤ E y → ‖y-z‖ ≤ A * (E y)^β) :
    ∃ C : ℝ, 0 < C ∧ ∃ s : Finset (Point d), (∀ v ∈ s, ‖v‖ ≤ 1) ∧
      ∀ (e w : ℝ), 2 ≤ e → 1 ≤ w → w ≤ e/2 →
        ∀ y : Point d, E y ∈ Icc (e-w) (e+w) →
          ∃ v ∈ s, e+w < E (y + (C*w/e^(1-β)) • v) := by
  classical
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let s := Finset.univ.image (fun i => b i) ∪ Finset.univ.image (fun i => -b i)
  refine ⟨12*d*A,by positivity,s,?_,?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hp|hm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact (b.orthonormal.1 i).le
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      rw [norm_neg]
      exact (b.orthonormal.1 i).le
  intro e w he hw hw' y hy
  have he' : 0 < e := by linarith only [he]
  have hw₀ : 0 < w := by linarith only [hw]
  have hy' : 1 ≤ E y := by linarith only [hy.1,hw',he]
  let t := 6*w/e
  let r := 12*d*A*w/e^(1-β)
  have ht : 0 < t := by unfold t; positivity
  have hr : 0 < r := by unfold r; positivity
  have hx : d * ‖t • (y-z)‖ ≤ r := by
    have hpow : (E y)^β ≤ 2*e^β := by
      refine (Real.rpow_le_rpow (by linarith only [hy']) (show E y ≤ 2*e by
        linarith only [hy.2,hw',he]) hb.le).trans ?_
      rw [Real.mul_rpow (by norm_num) he'.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hβ.le
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hg y hy').trans (mul_le_mul_of_nonneg_left hpow hA.le)) ht.le) hd'.le).trans_eq ?_
    unfold r t
    rw [Real.rpow_sub he',Real.rpow_one]
    field_simp
    ring
  by_contra! h
  have hstep : E (y + t • (y-z)) ≤ e+w := by
    exact (energy_coordinate_hull hd' (hcv.convex_le (e+w)) y _ hr hx
      (fun i => ⟨mem_univ _,h (b i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))⟩)
      (fun i => ⟨mem_univ _,h (-b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))⟩)).2
  have hl : 3*w ≤ t*E y := by
    calc
      3*w = t*(e/2) := by unfold t; field_simp; norm_num
      _ ≤ t*E y := mul_le_mul_of_nonneg_left (by linarith only [hy.1,hw']) ht.le
  linarith only [hl,hw,hy.1,(energy_radial hcv z y hz ht).trans hstep]

end ParticleReview.Shrinking
