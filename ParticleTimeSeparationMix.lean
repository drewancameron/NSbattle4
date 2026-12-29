module

public import ParticleTimeSeparationAverage
import Mathlib.Analysis.Convex.Topology

/-! # From one large deficit to a set of directions

At any fixed anchor, the normals of the block all have gain at least
minus its travel. Their convex hull with zero has the same property.
Mix a single favorable normal with a ball in this hull.
-/

@[expose] public section
noncomputable section
open NestedSampling Metric Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking.SeparationChain

variable {d : ℕ} (C : SeparationChain d) {a b i p : ℕ}

/-- A complete block has normals covering all directions at level θ.
Only indices of positive separation enter. -/
def complete (a b : ℕ) (θ : ℝ) : Prop :=
  ∀ e : Point d, ‖e‖ = 1 → ∃ i ∈ Ico a b, 0 < C.u i ∧ θ ≤ |⟪e,C.n i⟫|

/-- One term of (5) attains at least g in this block. -/
def witness (a b : ℕ) (g : ℝ) : Prop :=
  ∃ i ∈ Ico a b, 0 < C.u i ∧ ∃ p ∈ Ico a b, g ≤ ⟪C.n i,C.x p - C.x i⟫ + C.u i

/-- Each term in (5) is a lower bound on the gain of its normal. -/
theorem normal_gain (ha : C.l ≤ a) (hb : b ≤ C.r) (hi : i ∈ Ico a b)
    (hu : 0 < C.u i) {g : ℝ} (hg : g ≤ ⟪C.n i,C.x p - C.x i⟫ + C.u i) :
    C.gain a b p g (C.n i) := by
  have h := Ico_subset_Ico ha hb hi
  rw [inner_sub_right] at hg
  constructor
  · intro j hj hjb
    have H := C.support i h hu j hj ((mem_Ico.mp hi).2.trans_le hjb)
    rw [inner_sub_right] at H ⊢
    linarith only [hg,H,mul_le_mul_of_nonneg_left (C.mono (mem_Ico.mp hi).1) C.hη]
  · intro j hj
    have H := C.bound i h hu j hj
    rw [inner_sub_right] at H ⊢
    linarith only [hg,H]

theorem mix_gain {v w : Point d} {g h s t : ℝ}
    (hv : C.gain a b p g v) (hw : C.gain a b p h w)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    {q : ℝ} (hq : q ≤ s*g+t*h) : C.gain a b p q (s • v + t • w) := by
  have aux (x : Point d) (z : ℝ) (hg : g ≤ ⟪v,x⟫ + z) (hh : h ≤ ⟪w,x⟫ + z) :
      q ≤ ⟪s • v + t • w,x⟫ + z := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [hq,mul_le_mul_of_nonneg_left hg hs,mul_le_mul_of_nonneg_left hh ht,
      congrArg (fun a : ℝ => a*z) hst]
  exact ⟨fun j hj hj' => aux _ _ (hv.1 j hj hj') (hw.1 j hj hj'),
    fun j hj => aux _ _ (hv.2 j hj) (hw.2 j hj)⟩

/-- The hull of zero and all active normals. -/
def body (a b : ℕ) : Set (Point d) :=
  convexHull ℝ (insert 0 (C.n '' (↑((Ico a b).filter fun i => 0 < C.u i) : Set ℕ)))

theorem body_compact (a b : ℕ) : IsCompact (C.body a b) :=
  (Set.Finite.insert _ ((finite_toSet _).image C.n)).isCompact_convexHull ℝ

theorem body_convex (a b : ℕ) : Convex ℝ (C.body a b) :=
  convex_convexHull ℝ _

theorem body_zero (a b : ℕ) : 0 ∈ C.body a b :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem body_normals {θ : ℝ} (hc : C.complete a b θ) (v : Point d) (hv : ‖v‖ = 1) :
    ∃ y ∈ C.body a b, θ ≤ |⟪v,y⟫| := by
  obtain ⟨i,hi,hu,h⟩ := hc v hv
  exact ⟨C.n i,subset_convexHull ℝ _ (Set.mem_insert_of_mem _
    ⟨i,mem_filter.mpr ⟨hi,hu⟩,rfl⟩),h⟩

theorem body_gain (ha : C.l ≤ a) (hb : b ≤ C.r) (hp : p ∈ Ico a b) :
    C.body a b ⊆ closedBall 0 1 ∩ {v | C.gain a b p (-(C.t b - C.t a)) v} := by
  have hab := (mem_Ico.mp hp).1.trans (mem_Ico.mp hp).2.le
  refine convexHull_min ?_ ((convex_closedBall _ _).inter ?_)
  · intro v hv
    rcases hv with rfl|⟨i,hi,rfl⟩
    · have ht := sub_nonneg.mpr (C.mono hab)
      refine ⟨mem_closedBall_self zero_le_one,?_,?_⟩
      · intro j _ hj
        rw [inner_zero_left,zero_add]
        exact (neg_nonpos.mpr ht).trans (mul_nonneg C.hη
          (sub_nonneg.mpr (C.mono (hab.trans hj))))
      · intro j _
        rw [inner_zero_left,zero_add]
        exact (neg_nonpos.mpr ht).trans C.hH
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    have hv := C.unit i (Ico_subset_Ico ha hb hi) hu
    refine ⟨mem_closedBall_zero_iff.mpr hv.le,C.normal_gain ha hb hi hu ?_⟩
    have h := abs_real_inner_le_norm (C.n i) (C.x p - C.x i)
    rw [hv,one_mul] at h
    exact (abs_le.mp (h.trans (C.span ha hb hp hi))).1.trans (le_add_of_nonneg_right hu.le)
  · intro v hv w hw s t hs ht hst
    exact C.mix_gain hv hw hs ht hst (by rw [← add_mul,hst,one_mul])

/-- Mixing maps a ball to a ball, with radius multiplied by t. -/
private theorem mix_ball {z y : Point d} {t R : ℝ} (ht : 0 < t)
    {x : Point d} (hx : x ∈ closedBall ((1-t) • y + t • z) (t * R)) :
    ∃ w ∈ closedBall z R, x = (1-t) • y + t • w := by
  refine ⟨t⁻¹ • (x - (1-t) • y),?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,← mul_le_mul_iff_right₀ ht]
    rw [show t * ‖t⁻¹ • (x - (1-t) • y) - z‖ = ‖t • (t⁻¹ • (x - (1-t) • y) - z)‖ by
      rw [norm_smul,Real.norm_of_nonneg ht.le],smul_sub,smul_inv_smul₀ ht.ne',sub_sub]
    rwa [mem_closedBall,dist_eq_norm] at hx
  · rw [smul_inv_smul₀ ht.ne',add_sub_cancel]

/-- At every anchor with gain g, mixing with weight t costs at most
t times the sum of g and the block travel. -/
theorem average_of_witness (ha : C.l ≤ a) (hb : b ≤ C.r)
    {g : ℝ} (hg : C.witness a b g) {R : ℝ} (hR : 0 ≤ R)
    {z : Point d} (hz : closedBall z R ⊆ C.body a b)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {q : ℝ}
    (hq : q ≤ (1-t)*g + t*(-(C.t b - C.t a))) :
    (t*R)^d * q ≤ C.average a - C.average b + C.η * (C.t b - C.t a) := by
  obtain ⟨i,hi,hu,p,hp,h⟩ := hg
  have hn := C.unit i (Ico_subset_Ico ha hb hi) hu
  have hB := C.body_gain ha hb hp
  apply C.gain_average ha hb hp (mul_nonneg ht.le hR)
    (z := (1-t) • C.n i + t • z)
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mix_ball ht hx
    exact convex_closedBall (0 : Point d) 1 (mem_closedBall_zero_iff.mpr hn.le)
      (hB (hz hw)).1 (sub_nonneg.mpr ht') ht.le (sub_add_cancel ..)
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mix_ball ht hx
  exact C.mix_gain (C.normal_gain ha hb hi hu h) (hB (hz hw)).2
    (sub_nonneg.mpr ht') ht.le (sub_add_cancel ..) hq

end ParticleReview.Shrinking.SeparationChain
