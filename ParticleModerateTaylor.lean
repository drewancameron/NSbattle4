module

public import ParticleModerateScale

/-! # Uniform one-step comparison for compensated exponentials -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace ParticleReview.Moderate

def correction (u z v : ℝ) : ℝ := u*z + u^2/2 * (z*z-v)

def Sandwich (B ε u : ℝ) : Prop :=
  ∀ z v : ℝ, |z| ≤ B → |v| ≤ B →
    Real.exp (-ε*u^2) + correction u z v ≤ Real.exp (u*z-u^2/2*v) ∧
    Real.exp (u*z-u^2/2*v) ≤ Real.exp (ε*u^2) + correction u z v

theorem sandwich_eventually {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : ℝ), Sandwich B ε u := by
  have hs (c : ℝ) {a : ℝ} (ha : 0 < a) :
      ∀ᶠ u in 𝓝 (0:ℝ), |u| * c ≤ a := by
    refine (show Tendsto (fun u : ℝ => |u| * c) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).abs.mul_const c).eventually (ge_mem_nhds ha)
  filter_upwards [hs 1 zero_lt_one, hs (2*B) zero_lt_one,
    hs ((2*B)^3) (by linarith : 0 < ε/4), hs (B*(3*B)) he,
    hs ε zero_lt_one, hs (ε^2) (by linarith : 0 < ε/2)] with u hu huB h3 h2 h1 h0
  rw [mul_one] at hu
  intro z v hz hv
  let w := z-u*v/2
  have hw : |w| ≤ 2*B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul hu hv (abs_nonneg v) zero_le_one]
  have hy : |u*w| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg u)).trans huB
  have ht := Real.exp_bound hy (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have ht' : |Real.exp (u*w) - (1 + u*w + (u*w)^2/2)| ≤ u^2 * (ε/4) := by
    refine ht.trans ?_
    have h : |u*w|^3 ≤ u^2 * (ε/4) := by
      rw [abs_mul, mul_pow, pow_succ |u|, sq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans (by gcongr) h3) (sq_nonneg _)
    rw [abs_mul] at h
    linarith [show 0 ≤ (|u| * |w|)^3 by positivity]
  have hd : |(u*w)^2/2 - u^2/2*(z*z)| ≤ u^2 * (ε/4) := by
    rw [show (u*w)^2/2 - u^2/2*(z*z) = -(u^2*(u*(v*(w+z))))/4 by unfold w; ring,
      abs_div,abs_neg,abs_mul,abs_mul,abs_mul,abs_pow, sq_abs, abs_of_pos (by norm_num : (0:ℝ)<4)]
    have ha : |w+z| ≤ 3*B := (abs_add_le ..).trans (by linarith)
    have hb : |u| * (|v| * |w+z|) ≤ ε := le_trans (by gcongr) h2
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg u)]
  have hl : |-ε*u^2| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_pos he, abs_pow, sq_abs]
    nlinarith [show u^2*ε ≤ 1 by
      rw [← sq_abs, sq, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hu).trans h1]
  have hr := Real.abs_exp_sub_one_sub_id_le hl
  have he' : (-ε*u^2)^2 ≤ u^2*(ε/2) := by
    have hp : u^2*ε^2 ≤ ε/2 := by
      rw [← sq_abs,sq,mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hu).trans h0
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg u)]
  rw [show u*z-u^2/2*v = u*w by unfold w; ring]
  have hc : correction u z v = u*w + u^2/2*(z*z) := by unfold correction w; ring
  rw [hc]
  constructor
  · linarith [(abs_le.mp ht').1,(abs_le.mp hd).1,(abs_le.mp hr).2]
  · linarith [(abs_le.mp ht').2,(abs_le.mp hd).2, Real.add_one_le_exp (ε*u^2), mul_nonneg he.le (sq_nonneg u)]

end ParticleReview.Moderate
