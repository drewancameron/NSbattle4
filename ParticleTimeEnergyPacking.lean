module

public import Challenge
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Abel

/-! # Volume of a convex energy shell with short exits

For a fixed exit direction, disjoint copies of the corresponding part
of the shell fit in a ball enlarged by one. No control on the shape of
the remaining sublevel set or on the energy near the origin is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {E : Point d → ℝ}

private theorem energy_no_return (hcv : ConvexOn ℝ univ E)
    {y z : Point d} {a k : ℝ} (hy : E y ≤ a) (hz : a < E (y+z)) (hk : 1 ≤ k) :
    a < E (y+k • z) := by
  by_contra! h
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hv : Convex ℝ {x | E x ≤ a} := by simpa using hcv.convex_le a
  have hs : E ((1-k⁻¹) • y + k⁻¹ • (y+k • z)) ≤ a :=
    hv hy h (sub_nonneg.mpr (inv_le_one_of_one_le₀ hk)) (by positivity) (sub_add_cancel ..)
  rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,inv_smul_smul₀ hk'.ne'] at hs
  exact hz.not_ge hs

private theorem energy_pack_direction (hcv : ConvexOn ℝ univ E)
    {v : Point d} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    {x : Point d} {R a : ℝ} (hR : 1 ≤ R) {B : Set (Point d)} (hm : MeasurableSet B)
    (hb : ∀ g ∈ B, ‖g‖ ≤ R ∧ E (x+g) ≤ a ∧ a < E (x+g + t • v)) :
    volume.real B ≤ t * ((R+1)^d * volume.real (ball (0 : Point d) 1)) := by
  let n := ⌊1/t⌋₊ + 1
  let z := t • v
  let A (i : Fin n) := (fun g : Point d => (i.val:ℝ) • z + g) ⁻¹' B
  have hA (i : Fin n) : MeasurableSet (A i) := hm.preimage (by fun_prop)
  have hvol (i : Fin n) : volume.real (A i) = volume.real B :=
    congrArg ENNReal.toReal (measure_preimage_add volume ((i.val:ℝ) • z) B)
  have hd (i j : Fin n) (hij : i < j) : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr ?_
    intro g hi hj
    have hii := hb ((i.val:ℝ) • z + g) hi
    have hjj := hb ((j.val:ℝ) • z + g) hj
    have hk : 1 ≤ (j.val:ℝ) - i.val := by
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hu := energy_no_return hcv hii.2.1 hii.2.2 hk
    change a < E (x + ((i.val:ℝ) • z + g) + ((j.val:ℝ) - i.val) • z) at hu
    rw [sub_smul,show x + ((i.val:ℝ) • z + g) + ((j.val:ℝ) • z - (i.val:ℝ) • z) =
      x + ((j.val:ℝ) • z + g) by abel] at hu
    exact hu.not_ge hjj.2.1
  have hsub : (⋃ i, A i) ⊆ closedBall 0 (R+1) := by
    intro g hg
    obtain ⟨i,hi⟩ := mem_iUnion.mp hg
    have hi' : (i.val:ℝ) ≤ 1/t :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
    have hv' : ‖(i.val:ℝ) • z‖ ≤ 1 := by
      unfold z
      rw [smul_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hv).trans ((le_div_iff₀ ht).mp hi')
    rw [mem_closedBall,dist_eq_norm,sub_zero]
    exact (le_of_eq (congrArg norm (add_sub_cancel_left ((i.val:ℝ) • z) g).symm)).trans
      ((norm_sub_le ..).trans (add_le_add (hb _ hi).1 hv'))
  have hfin := measure_ne_top_of_subset hsub (measure_closedBall_lt_top (μ := volume)).ne
  have hsum := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  have hp : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hd i j h
    exact (hd j i h).symm
  rw [measureReal_iUnion_fintype hp hA (fun i => measure_ne_top_of_subset (subset_iUnion A i) hfin),
    Measure.addHaar_real_closedBall volume _ (by linarith : 0 ≤ R+1),
    finrank_euclideanSpace_fin] at hsum
  simp only [hvol,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have ht' : 1 ≤ t * (n:ℝ) := by
    rw [mul_comm,← div_le_iff₀ ht]
    simpa [n] using (Nat.lt_floor_add_one (1/t)).le
  refine (le_mul_of_one_le_left measureReal_nonneg ht').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum ht.le

/-- A finite family of directions gives a uniform volume bound on a
bounded region of an energy shell, at any centre of the region. -/
theorem time_energy_packing (hcv : ConvexOn ℝ univ E) (hm : Measurable E)
    {s : Finset (Point d)} (hs : ∀ v ∈ s, ‖v‖ ≤ 1) {e w t : ℝ} (ht : 0 < t)
    (hexit : ∀ y : Point d, E y ∈ Icc (e-w) (e+w) → ∃ v ∈ s, e+w < E (y + t • v))
    (x : Point d) {R : ℝ} (hR : 1 ≤ R) :
    volume.real {g : Point d | ‖g‖ ≤ R ∧ E (x+g) ∈ Icc (e-w) (e+w)} ≤
      s.card * t * ((R+1)^d * volume.real (ball (0 : Point d) 1)) := by
  let B (v : Point d) := {g : Point d | ‖g‖ ≤ R ∧ E (x+g) ≤ e+w ∧ e+w < E (x+g + t • v)}
  have hfin : volume (⋃ v ∈ s, B v) ≠ ⊤ := by
    refine measure_ne_top_of_subset (s := closedBall (0 : Point d) R) ?_
      (measure_closedBall_lt_top (μ := volume)).ne
    intro g hg
    obtain ⟨v,_,hv⟩ := mem_iUnion₂.mp hg
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hv.1
  refine (measureReal_mono ?_ hfin).trans ((measureReal_biUnion_finset_le s B).trans ?_)
  · rintro g ⟨hg,he⟩
    obtain ⟨v,hv,hex⟩ := hexit (x+g) he
    exact mem_iUnion₂.mpr ⟨v,hv,hg,he.2,hex⟩
  · rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => energy_pack_direction hcv (hs v hv) ht
      (x := x) (a := e+w) hR ?_ (fun _ hg => hg)
    have h₁ : Measurable (fun g => E (x+g)) := by fun_prop
    have h₂ : Measurable (fun g => E (x+g + t • v)) := by fun_prop
    exact (measurableSet_le measurable_norm measurable_const).inter
      ((measurableSet_le h₁ measurable_const).inter (measurableSet_lt measurable_const h₂))

end ParticleReview.Shrinking
