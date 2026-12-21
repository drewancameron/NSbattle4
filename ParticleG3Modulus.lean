module

public import ParticleG3Gram
import all ParticleFamilyModulus

/-! # G3. Two-time control from bounded variation of the observed scores

The summed absolute score variation costs a constant per event. The other
slot costs a third moment of the historical family sizes after Cauchy–Schwarz.
Neither observation needs to come from the same report type as the other.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M}
    {t s u H B C : ℝ} {X Y : G3Array M} {K : ℝ → ℝ → ℝ}

theorem g3Gram_comm (X Y : G3Array M) (n : ℕ) (ω : Noise M.toSamplerData n) (t u : ℝ) :
    g3Gram X Y n ω t u = g3Gram Y X n ω u t := by
  simp only [g3Gram,mul_comm]

theorem G3PairLLN.swap (h : G3PairLLN H X Y K) :
    G3PairLLN H Y X (fun u t => K t u) := by
  intro u t hu ht
  exact (h ht hu).congr fun n ω => congrArg (· - K t u) (g3Gram_comm X Y n ω t u)

theorem G3Observed.sum_diff_le (hx : G3Observed S H X B) (n : ℕ) (ω : Noise M.toSamplerData n)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ completed n H) :
    ∑ a, |X n l a ω - X n k a ω| ≤ 2*B*((l:ℝ)-k) := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    apply (Finset.sum_le_sum fun a _ => abs_sub_le _ (X n l a ω) _).trans
    rw [Finset.sum_add_distrib,Nat.cast_succ]
    exact (add_le_add (hx.step n l hl ω) (ih (l.le_succ.trans hl))).trans_eq (by ring)

theorem G3Observed.horizon_bound (hx : G3Observed S H X B) (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : t ≤ H) (a : Label n) :
    |X n (completed n t) a ω| ≤ B * familyRecordCount S n (completed n H) a ω := by
  have hk : completed n t ≤ completed n H :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht (by unfold population; positivity))
  exact (hx.bound n _ hk a ω).trans
    (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hk) hx.pos)

theorem g3Gram_bound (hx : G3Observed S H X B) (hy : G3Observed S H Y C) (n : ℕ)
    (ω : Noise M.toSamplerData n) (ht : t ≤ H) (hu : u ≤ H) :
    |g3Gram X Y n ω t u| ≤ B*C * familyEnvelope S H 2 n ω := by
  have hN : 0 < population n := by unfold population; positivity
  rw [g3Gram,abs_div,abs_of_pos hN,familyEnvelope,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hN.le
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have hf := hx.horizon_bound n ω ht a
  have hg := hy.horizon_bound n ω hu a
  exact (mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)).trans_eq (by ring)

theorem measurable_g3Gram (hx : G3Observed S H X B) (hy : G3Observed S H Y C) (n : ℕ)
    (ht : t ≤ H) (hu : u ≤ H) : Measurable (fun ω => g3Gram X Y n ω t u) := by
  have hm : Monotone (completed n) :=
    fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (by unfold population; positivity))
  exact (Finset.measurable_fun_sum _ fun a _ =>
    (hx.meas n _ (hm ht) a).mul (hy.meas n _ (hm hu) a)).div_const _

theorem integrable_g3Gram (hx : G3Observed S H X B) (hy : G3Observed S H Y C) (hH : 0 ≤ H)
    (n : ℕ) (ht : t ≤ H) (hu : u ≤ H) :
    Integrable (fun ω => g3Gram X Y n ω t u) (runLaw M.toSamplerData n) :=
  ((familyRecordCount_average_moments S hH 2 n).1.const_mul (B*C)).mono'
    (measurable_g3Gram hx hy n ht hu).aestronglyMeasurable
    (ae_of_all _ fun ω => g3Gram_bound hx hy n ω ht hu)

private theorem g3Gram_diff_le (hx : G3Observed S H X B) (hy : G3Observed S H Y C)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) (hu : u ≤ H) :
    (g3Gram X Y n ω t u - g3Gram X Y n ω s u)^2 ≤
      4*(B*C)^2*(|t-s|+1/population n)*familyEnvelope S H 3 n ω := by
  let N := population n
  let k := completed n s
  let l := completed n t
  have hB := hx.pos
  have hn : 0 < N := by dsimp [N,population]; positivity
  have hkl : k ≤ l := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hn.le)
  have hl : l ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht hn.le)
  let P a := X n l a ω
  let Q a := X n k a ω
  let R a := Y n (completed n u) a ω
  let F a := familyRecordCount S n (completed n H) a ω
  have hd (a) : 0 ≤ F a := zero_le_one.trans (familyRecordCount_bounds S n _ a ω).1
  have he := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => P a*R a-Q a*R a) (f := fun a => |P a-Q a|) (g := fun a => (2*B*C^2)*F a^3)
    (fun _ _ => abs_nonneg _) (fun a _ => by have := hd a; positivity)
    (fun a _ => sq_cross_le (hx.horizon_bound n ω ht a)
      (hx.horizon_bound n ω (hst.trans ht) a) (hy.horizon_bound n ω hu a))
  have hi : (l:ℝ)-k ≤ N*(t-s)+1 := by
    have h₁ : (l:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hn.le (hs.trans hst))
    have h₂ : N*s < k+1 := Nat.lt_floor_add_one _
    linarith
  have hsum : ∑ a, |P a-Q a| ≤ 2*B*(N*(t-s)+1) :=
    (hx.sum_diff_le n ω hkl hl).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [← Finset.mul_sum] at he
  have hpos : 0 ≤ ∑ a, F a^3 := Finset.sum_nonneg fun a _ => pow_nonneg (hd a) _
  change ((∑ a, P a * R a)/N - (∑ a, Q a * R a)/N)^2 ≤
    4*(B*C)^2*(|t-s|+1/N)*((∑ a, F a^3)/N)
  rw [← sub_div,div_pow,← Finset.sum_sub_distrib,abs_of_nonneg (sub_nonneg.mpr hst)]
  apply (div_le_div_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_right hsum (by positivity))) (sq_nonneg N)).trans_eq
  field_simp
  ring

theorem g3Gram_modulus (hx : G3Observed S H X B) (hy : G3Observed S H Y C)
    (n : ℕ) (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hu : u ≤ H) :
    (g3Gram X Y n ω t u - g3Gram X Y n ω s u)^2 ≤
      4*(B*C)^2*(|t-s|+1/population n)*familyEnvelope S H 3 n ω := by
  rcases le_total s t with h|h
  · exact g3Gram_diff_le hx hy n ω hs.1 h ht.2 hu
  · rw [sub_sq_comm,abs_sub_comm]
    exact g3Gram_diff_le hx hy n ω ht.1 h hs.2 hu

end ParticleReview
