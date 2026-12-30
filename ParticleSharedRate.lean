module

public import ParticleSharedBudget

/-! # Growth rates for the shared-auxiliary coupling

The number of events contributes one power of the population on a fixed
horizon. Scaled second moments cost one further power. A single exponent
strictly above one controls the section budget on every fixed horizon. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Shared

def Fast (p : ℝ) (moments : Bool) (m : ℕ → ℕ) : Prop :=
  Tendsto (fun n => population n ^ (p * ((moments.toNat : ℝ) + 1)) / ((m n : ℝ)+1))
    atTop (𝓝 0)

variable {p q H ε : ℝ} {m : ℕ → ℕ} {moments : Bool}

private theorem scaled_budget (d : ℕ) (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (hm : Tendsto (fun n => population n ^ (p * ((d : ℝ)+1)) / ((m n : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun n => population n ^ d * population n *
      ((C / ((m n : ℝ)+1)) ^ (1/p))) atTop (𝓝 0) := by
  have he := ((hm.mul_const C).rpow_const (p := 1/p) (Or.inr (by positivity)))
  rw [zero_mul,Real.zero_rpow (by positivity : (1:ℝ)/p ≠ 0)] at he
  refine he.congr fun n => ?_
  have hN : 0 < population n := by unfold population; positivity
  rw [show population n ^ (p * ((d : ℝ)+1)) / ((m n : ℝ)+1) * C =
        population n ^ (p * ((d : ℝ)+1)) * (C / ((m n : ℝ)+1)) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN.le,
    show p * ((d : ℝ)+1) * (1/p) = (d : ℝ)+1 by field_simp,
    Real.rpow_add_one hN.ne',Real.rpow_natCast]

theorem rate_zero_nat (d : ℕ) (hp : p.HolderConjugate q) (hH : 0 ≤ H)
    (hm : Tendsto (fun n => population n ^ (p * ((d : ℝ)+1)) / ((m n : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun n => population n ^ d * ((completed n H : ℝ) * 2 *
      Real.exp (2*q*completed n H/population n) *
      (((1+1/(p-1)) / ((m n : ℝ) + 1)) ^ (1/p)))) atTop (𝓝 0) := by
  have hc : 0 ≤ 1 + 1/(p-1) := by have := hp.sub_one_pos; positivity
  have ht := (scaled_budget d hp.pos hc hm).mul_const (H * 2 * Real.exp (2*q*H))
  rw [zero_mul] at ht
  refine squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · have hN : 0 < population n := by unfold population; positivity
    positivity
  have hN : 0 < population n := by unfold population; positivity
  have hl : (completed n H : ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg hN.le hH)
  have he : Real.exp (2*q*completed n H/population n) ≤ Real.exp (2*q*H) := by
    rw [Real.exp_le_exp,div_le_iff₀ hN,mul_assoc (2*q) H]
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg zero_le_two hp.symm.pos.le)
  calc
    _ ≤ population n ^ d * (population n * H * 2 * Real.exp (2*q*H) *
        (((1+1/(p-1)) / ((m n : ℝ) + 1)) ^ (1/p))) := by
      gcongr
    _ = _ := by ring

theorem rate_zero (hp : p.HolderConjugate q) (hH : 0 ≤ H) (hm : Fast p moments m) :
    Tendsto (fun n => population n ^ moments.toNat * ((completed n H : ℝ) * 2 *
      Real.exp (2*q*completed n H/population n) *
      (((1+1/(p-1)) / ((m n : ℝ) + 1)) ^ (1/p)))) atTop (𝓝 0) :=
  rate_zero_nat moments.toNat hp hH hm

/-- Rounding the powers up gives positive pool sizes, including on the
first row. The power is 1+ε for weak limits and 2+ε for actual moments. -/
def powerPool (moments : Bool) (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈population n ^ ((moments.toNat : ℝ) + 1 + ε)⌉₊

theorem powerPool_pos (moments : Bool) (ε : ℝ) (n : ℕ) :
    0 < powerPool moments ε n := by
  have hN : 0 < population n := by unfold population; positivity
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN _)

theorem Fast.of_power {a : ℝ} (ha : p * ((moments.toNat : ℝ)+1) < a)
    (hm : ∀ᶠ n in atTop, population n ^ a ≤ (m n : ℝ) + 1) :
    Fast p moments m := by
  let b := p * ((moments.toNat : ℝ)+1)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ population n by unfold population; simp)
      tendsto_natCast_atTop_atTop
  have ht := ((tendsto_rpow_atTop (show 0 < a - b from sub_pos.mpr ha)).comp hN).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => by unfold population; positivity
  filter_upwards [hm] with n hn
  have hpos : 0 < population n := by unfold population; positivity
  change population n ^ b / ((m n : ℝ)+1) ≤ (population n ^ (a - b))⁻¹
  rw [Real.rpow_sub hpos, inv_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn

theorem fast_powerPool (moments : Bool) (hε : 0 < ε) :
    Fast (1 + ε/4) moments (powerPool moments ε) := by
  apply Fast.of_power (a := (moments.toNat : ℝ) + 1 + ε)
  · cases moments <;> norm_num <;> linarith
  exact Eventually.of_forall fun n => (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem powerPool_conjugate (hε : 0 < ε) :
    (1 + ε/4).HolderConjugate (1 + ε/4).conjExponent :=
  Real.HolderConjugate.conjExponent (by linarith)

theorem fast_weak_power (hε : 0 < ε) :
    Fast (1 + ε/4) false (fun n => ⌈population n ^ (1 + ε)⌉₊) := by
  simpa [Fast,powerPool] using fast_powerPool false hε

theorem fast_moment_power (hε : 0 < ε) :
    Fast (1 + ε/4) true (fun n => ⌈population n ^ (2 + ε)⌉₊) := by
  simpa [Fast,powerPool,one_add_one_eq_two] using fast_powerPool true hε

end ParticleReview.Shared
