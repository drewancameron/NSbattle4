module

public import ParticleTimeTravelProjection

/-! # A lower-dimensional chain for an interval of nearly coplanar normals

The projected normals retain at least half their length. Normalizing
them increases the travel discount by at most the stated factor, and
the upper bound on individual deficits loses at most the width of the
band times the travel on this interval before normalization.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking
namespace SeparationChain

theorem project {d : ℕ} (C : SeparationChain (d+1)) {a b : ℕ}
    (ha : C.l ≤ a) (hab : a < b) (hb : b ≤ C.r) {θ D : ℝ}
    (ht : 0 < θ) (ht' : θ ≤ 1/2) (hD : 0 ≤ D)
    (hthin : ∃ e : Point (d+1), ‖e‖ = 1 ∧ ∀ i ∈ Ico a b, 0 < C.u i → |⟪e,C.n i⟫| < θ)
    (hbound : ∀ i ∈ Ico a b, 0 < C.u i → ∀ p ∈ Ico a b,
      ⟪C.n i,C.x p-C.x i⟫ + C.u i ≤ D) :
    ∃ P : SeparationChain d, P.η = 2*(C.η+θ) ∧ P.H = 2*(D+θ*(C.t b-C.t a)) ∧
      P.t P.r-P.t P.l = C.t b-C.t a ∧ P.mass P.l P.r = C.mass a b := by
  obtain ⟨e,he,hn⟩ := hthin
  obtain ⟨F⟩ := time_travel_projection he
  have hs := Ico_subset_Ico ha hb
  have hspan := sub_nonneg.mpr (C.mono hab.le)
  have hη := C.hη
  let r (i : ℕ) := ‖F.f (C.n i)‖
  have hr (i : ℕ) (hi : i ∈ Ico a b) (hu : 0 < C.u i) : 1/2 ≤ r i ∧ r i ≤ 1 :=
    F.bounds (C.unit i (hs hi) hu) ((hn i hi hu).le.trans ht')
  refine ⟨{ l := a, r := b, ne := hab, x := fun i => F.f (C.x i)
            n := fun i => (r i)⁻¹ • F.f (C.n i), u := C.u, t := C.t
            H := 2*(D+θ*(C.t b-C.t a)), η := 2*(C.η+θ)
            hH := by positivity
            hη := by positivity
            mono := C.mono
            nonneg := fun i hi => C.nonneg i (hs hi)
            unit := ?_
            travel := fun i hi j hj hij =>
              (F.contract _ _).trans (C.travel i (hs hi) j (hs hj) hij)
            support := ?_
            bound := ?_ },rfl,rfl,rfl,rfl⟩
  · intro i hi hu
    have hp : 0 < r i := lt_of_lt_of_le (by norm_num) (hr i hi hu).1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  · intro i hi hu j hj hij
    obtain ⟨hr₁,hr₂⟩ := hr i hi hu
    have hp : 0 < r i := lt_of_lt_of_le (by norm_num) hr₁
    have hm := (abs_le.mp (F.error he (C.n i) (C.x i) (C.x j))).1
    have hn' := mul_le_mul (hn i hi hu).le (C.travel i (hs hi) j (hs hj) hij.le)
      (norm_nonneg _) ht.le
    have h0 := C.support i (hs hi) hu j (hs hj) hij
    have ht₁ : 0 ≤ (C.η+θ)*(C.t j-C.t i) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (C.mono hij.le))
    rw [real_inner_smul_left,le_inv_mul_iff₀ hp]
    linarith only [hm,hn',h0,mul_le_mul_of_nonneg_right hr₁ ht₁,
      mul_le_mul_of_nonneg_right hr₂ hu.le]
  · intro i hi hu p hp
    obtain ⟨hr₁,hr₂⟩ := hr i hi hu
    have hpos : 0 < r i := lt_of_lt_of_le (by norm_num) hr₁
    have hm := (abs_le.mp (F.error he (C.n i) (C.x p) (C.x i))).2
    have hn' := mul_le_mul (hn i hi hu).le (C.span ha hb hp hi) (norm_nonneg _) ht.le
    rw [real_inner_smul_left,← le_sub_iff_add_le,inv_mul_le_iff₀ hpos]
    linarith only [hm,hn',hbound i hi hu p hp,
      mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ D+θ*(C.t b-C.t a) by positivity),
      mul_le_mul_of_nonneg_right hr₂ hu.le]

end SeparationChain
end ParticleReview.Shrinking
