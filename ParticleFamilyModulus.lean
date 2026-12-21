module

public import ParticleFamilyGram
public import ParticleFamilyIncidence

/-! # G1. The modulus of the marked family Gram statistic

One event changes at most two family sums. The total absolute change in
these sums over any time interval is thus controlled by its event count.
Multiplying by the other observation costs a third historical moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t s u v H C D : ℝ} {f g : Point d → ℝ}

theorem familyLive_bound_horizon (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (ht : t ≤ H) (bf : ∀ x, |f x| ≤ C) :
    |familyLive S n (completed n t) a ω f| ≤ C * familyRecordCount S n (completed n H) a ω := by
  have hN : 0 ≤ population n := by unfold population; positivity
  have hk : completed n t ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht hN)
  exact (familyLive_bound S n _ a ω bf).trans (mul_le_mul_of_nonneg_left
    ((familyLiveCount_le_record S n _ a ω).trans (familyRecordCount_mono S n a ω hk))
    ((abs_nonneg _).trans (bf 0)))

theorem markedGram_bound (n : ℕ) (ω : Noise M.toSamplerData n) (ht : t ≤ H) (hu : u ≤ H)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    |markedGram S n ω t f u g| ≤ (C*D) * familyEnvelope S H 2 n ω := by
  have hN : 0 < population n := by unfold population; positivity
  rw [markedGram,abs_div,abs_of_pos hN,familyEnvelope,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hN.le
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have hf := familyLive_bound_horizon S n a ω ht bf
  have hg := familyLive_bound_horizon S n a ω hu bg
  exact (mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)).trans_eq (by ring)

private theorem sq_cross_le {x y z C D R : ℝ}
    (hx : |x| ≤ C*R) (hy : |y| ≤ C*R) (hz : |z| ≤ D*R) :
    (x*z-y*z)^2 ≤ |x-y| * (2*C*D^2*R^3) := by
  have h₁ : |x-y| ≤ 2*C*R := (abs_sub ..).trans ((add_le_add hx hy).trans_eq (by ring))
  have h₂ : |x-y|^2 ≤ |x-y| * (2*C*R) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  rw [← sub_mul, mul_pow,← sq_abs (x-y),← sq_abs z]
  exact (mul_le_mul h₂ (pow_le_pow_left₀ (abs_nonneg _) hz 2) (sq_nonneg _)
    ((sq_nonneg _).trans h₂)).trans_eq (by ring)

private theorem markedGram_diff_le (n : ℕ) (ω : Noise M.toSamplerData n)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) (hu : u ≤ H)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    (markedGram S n ω t f u g - markedGram S n ω s f u g)^2 ≤
      4*(C*D)^2*(|t-s|+1/population n)*familyEnvelope S H 3 n ω := by
  let N := population n
  let k := completed n s
  let l := completed n t
  have hC := (abs_nonneg _).trans (bf 0)
  have hn : 0 < N := by dsimp [N,population]; positivity
  have hkl : k ≤ l := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hn.le)
  let X a := familyLive S n l a ω f
  let Y a := familyLive S n k a ω f
  let Z a := familyLive S n (completed n u) a ω g
  let R a := familyRecordCount S n (completed n H) a ω
  have hd (a) : 0 ≤ R a := zero_le_one.trans (familyRecordCount_bounds S n _ a ω).1
  have he := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => X a*Z a-Y a*Z a) (f := fun a => |X a-Y a|) (g := fun a => (2*C*D^2)*R a^3)
    (fun _ _ => abs_nonneg _) (fun a _ => by have := hd a; positivity)
    (fun a _ => sq_cross_le (familyLive_bound_horizon S n a ω ht bf)
      (familyLive_bound_horizon S n a ω (hst.trans ht) bf)
      (familyLive_bound_horizon S n a ω hu bg))
  have hi : (l:ℝ)-k ≤ N*(t-s)+1 := by
    have h₁ : (l:ℝ) ≤ N*t := Nat.floor_le (mul_nonneg hn.le (hs.trans hst))
    have h₂ : N*s < k+1 := Nat.lt_floor_add_one _
    linarith
  have hsum : ∑ a, |X a-Y a| ≤ 2*C*(N*(t-s)+1) :=
    (familyLive_l1 S n ω hkl bf).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [← Finset.mul_sum] at he
  have hpos : 0 ≤ ∑ a, R a^3 := Finset.sum_nonneg fun a _ => pow_nonneg (hd a) _
  change ((∑ a, X a * Z a)/N - (∑ a, Y a * Z a)/N)^2 ≤
    4*(C*D)^2*(|t-s|+1/N)*((∑ a, R a^3)/N)
  rw [← sub_div,div_pow,← Finset.sum_sub_distrib,abs_of_nonneg (sub_nonneg.mpr hst)]
  apply (div_le_div_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_right hsum (by positivity))) (sq_nonneg N)).trans_eq
  field_simp
  ring

theorem markedGram_modulus (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hu : u ≤ H)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    (markedGram S n ω t f u g - markedGram S n ω s f u g)^2 ≤
      4*(C*D)^2*(|t-s|+1/population n)*familyEnvelope S H 3 n ω := by
  rcases le_total s t with h|h
  · exact markedGram_diff_le S n ω hs.1 h ht.2 hu bf bg
  · rw [sub_sq_comm,abs_sub_comm]
    exact markedGram_diff_le S n ω ht.1 h hs.2 hu bf bg

end ParticleReview
