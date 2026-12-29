module

public import ParticleTimeSeparationNormalize

/-! # Chaining separation gains in a common direction

Work with the contrapositive form of the certificate estimate. Suppose
H bounds every single deficit in (5), so it bounds every convex
combination of them. For a fixed direction, take the maximum projection
on a suffix, discounted by cumulative travel. For each earlier point
keep a lower value using H and the entire discount. This maximum
decreases when we remove points and its total drop is at most H plus
the entire travel discount.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking

/-- A sequence on an interval of indices with accumulated travel t.
The last two conditions are (1) and the assumed bound on each term
of (5) in the analytical proof. -/
structure SeparationChain (d : ℕ) where
  l : ℕ
  r : ℕ
  ne : l < r
  x : ℕ → Point d
  n : ℕ → Point d
  u : ℕ → ℝ
  t : ℕ → ℝ
  H : ℝ
  η : ℝ
  hH : 0 ≤ H
  hη : 0 ≤ η
  mono : Monotone t
  nonneg : ∀ i ∈ Ico l r, 0 ≤ u i
  unit : ∀ i ∈ Ico l r, 0 < u i → ‖n i‖ = 1
  travel : ∀ i ∈ Ico l r, ∀ j ∈ Ico l r, i ≤ j → ‖x i - x j‖ ≤ t j - t i
  support : ∀ i ∈ Ico l r, 0 < u i → ∀ j ∈ Ico l r, i < j →
    u i - η * (t j - t i) ≤ ⟪n i,x i - x j⟫
  bound : ∀ i ∈ Ico l r, 0 < u i → ∀ p ∈ Ico l r, ⟪n i,x p - x i⟫ + u i ≤ H

namespace SeparationChain
variable {d : ℕ} (C : SeparationChain d) {a b : ℕ}

/-- The mass of the half-open block. -/
def mass (a b : ℕ) : ℝ := ∑ i ∈ Ico a b, C.u i

theorem mass_nonneg (ha : C.l ≤ a) (hb : b ≤ C.r) : 0 ≤ C.mass a b :=
  sum_nonneg fun i hi => C.nonneg i (Ico_subset_Ico ha hb hi)

theorem span (ha : C.l ≤ a) (hb : b ≤ C.r) {i j : ℕ}
    (hi : i ∈ Ico a b) (hj : j ∈ Ico a b) :
    ‖C.x i - C.x j‖ ≤ C.t b - C.t a := by
  have h {i j : ℕ} (hi : i ∈ Ico a b) (hj : j ∈ Ico a b) (hij : i ≤ j) :
      ‖C.x i - C.x j‖ ≤ C.t b - C.t a := by
    have hs := Ico_subset_Ico ha hb
    exact (C.travel i (hs hi) j (hs hj) hij).trans
      (sub_le_sub (C.mono (mem_Ico.mp hj).2.le) (C.mono (mem_Ico.mp hi).1))
  rcases le_total i j with hij|hij
  · exact h hi hj hij
  · rw [norm_sub_rev]
    exact h hj hi hij

/-- Maximum remaining projection, with the full discount for points
strictly before a. At a = r the full discount applies to every point. -/
def cap (a : ℕ) (v : Point d) : ℝ :=
  (Ico C.l C.r).sup' (nonempty_Ico.mpr C.ne) fun i =>
    ⟪v,C.x i⟫ - if a ≤ i then C.η * C.t i else C.H + C.η * C.t C.r

theorem continuous_cap (a : ℕ) : Continuous (C.cap a) := by
  apply Continuous.finset_sup'_apply
  intro i _
  exact (continuous_id.inner continuous_const).sub continuous_const

theorem cap_anti (hab : a ≤ b) (v : Point d) : C.cap b v ≤ C.cap a v := by
  apply sup'_le
  intro i hi
  refine le_trans ?_ (le_sup' _ hi)
  by_cases hb : b ≤ i
  · rw [ite_eq_left hb,ite_eq_left (hab.trans hb)]
  rw [ite_eq_right hb]
  split
  · exact sub_le_sub_left
      (le_add_of_nonneg_of_le C.hH (mul_le_mul_of_nonneg_left (C.mono (mem_Ico.mp hi).2.le)
        C.hη)) _
  · exact le_rfl

theorem cap_total (v : Point d) :
    C.cap C.l v - C.cap C.r v ≤ C.H + C.η * (C.t C.r - C.t C.l) := by
  rw [sub_le_iff_le_add]
  apply sup'_le
  intro i hi
  refine le_trans ?_ (add_le_add le_rfl (le_sup' _ hi))
  rw [ite_eq_left (mem_Ico.mp hi).1,ite_eq_right (mem_Ico.mp hi).2.not_ge]
  linarith only [mul_le_mul_of_nonneg_left (C.mono (mem_Ico.mp hi).1) C.hη]

/-- A direction v realizes a common lower bound g for the deficit at
the anchor p, both against future points and against the global bound. -/
def gain (a b p : ℕ) (g : ℝ) (v : Point d) : Prop :=
  (∀ j ∈ Ico C.l C.r, b ≤ j →
    g ≤ ⟪v,C.x p - C.x j⟫ + C.η * (C.t j - C.t a)) ∧
  (∀ j ∈ Ico C.l C.r, g ≤ ⟪v,C.x p - C.x j⟫ + C.H)

/-- The current block gains g in this direction, up to its own
discount. The cap on the right telescopes over consecutive blocks. -/
theorem gain_le_cap (ha : C.l ≤ a) (hb : b ≤ C.r) {p : ℕ} (hp : p ∈ Ico a b)
    {v : Point d} {g : ℝ} (h : C.gain a b p g v) :
    g ≤ C.cap a v - C.cap b v + C.η * (C.t b - C.t a) := by
  have hv : ⟪v,C.x p⟫ - C.η * C.t p ≤ C.cap a v := by
    unfold cap
    refine le_trans ?_ (le_sup' _ (Ico_subset_Ico ha hb hp))
    rw [ite_eq_left (mem_Ico.mp hp).1]
  have ht := mul_le_mul_of_nonneg_left (C.mono (mem_Ico.mp hp).2.le) C.hη
  suffices C.cap b v ≤ C.cap a v + C.η * (C.t b - C.t a) - g by linarith
  apply sup'_le
  intro i hi
  split
  · rename_i hbi
    have hh := h.1 i hi hbi
    rw [inner_sub_right] at hh
    linarith only [hv,ht,hh]
  · have hh := h.2 i hi
    rw [inner_sub_right] at hh
    linarith only [hv,ht,hh,mul_le_mul_of_nonneg_left
      (C.mono ((mem_Ico.mp hp).1.trans ((mem_Ico.mp hp).2.le.trans hb))) C.hη]

end SeparationChain
end ParticleReview.Shrinking
