module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Quantitative finite-chain constants for G3.23 and G3.24 -/

@[expose] public section
noncomputable section
open Real Finset
namespace NestedSampling

/-- Stop at the first dyadic scale whose width is at most the reciprocal population. -/
theorem sourceChain_terminal_radius (n : ℕ) :
    1/(2:ℝ)^(Nat.clog 2 (n+2)) ≤ 1/((n:ℝ)+2) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (n+2)

private theorem fourth_power_le_dyadic (L : ℕ) : ((L:ℝ)+2)^4 ≤ 2048*(2:ℝ)^L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    by_cases h : L < 4
    · interval_cases L <;> norm_num
    have hL : 4 ≤ (L:ℝ) := by exact_mod_cast Nat.le_of_not_gt h
    have hstep : (L:ℝ)+1+2 ≤ (7/6)*((L:ℝ)+2) := by linarith
    rw [Nat.cast_add_one, pow_succ (2:ℝ)]
    calc
      _ ≤ ((7/6)*((L:ℝ)+2))^4 := pow_le_pow_left₀ (by positivity) hstep _
      _ ≤ (7/6:ℝ)^4*(2048*(2:ℝ)^L) := by rw [mul_pow]; gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ (2:ℝ)^L by positivity]

/-- G3.24's uniform stopping-scale bound, proved directly on dyadic cells. -/
theorem sourceChain_clog_ratio (n : ℕ) :
    ((Nat.clog 2 (n+2):ℝ)+2)^2 / Real.sqrt ((n:ℝ)+2) ≤ 64 := by
  let L := Nat.clog 2 (n+2)
  have hpos : 0 < L := Nat.clog_pos (by norm_num) (by omega)
  have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n+2 by omega)
  change 2^L.pred < n+2 at hpred
  have hp : 2^L ≤ 2*(n+2) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos,pow_succ]
    omega
  have hp' : (2:ℝ)^L ≤ 2*((n:ℝ)+2) := by exact_mod_cast hp
  have hs : 0 < Real.sqrt ((n:ℝ)+2) := Real.sqrt_pos.2 (by positivity)
  apply (div_le_iff₀ hs).mpr
  apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (by norm_num) hs.le)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  change (((L:ℝ)+2)^2)^2 ≤ _
  nlinarith only [fourth_power_le_dyadic L,hp']

/-- The finite Bernstein sum, retaining the positive terminal historical width. -/
def sourceChainRaw (n : ℕ) (c : ℕ → ℕ) (κ K B : ℝ) : ℝ :=
  let N : ℝ := (n:ℝ)+2
  let L := Nat.clog 2 (n+2)
  let h₀ := Real.log (3*(c 0:ℝ))
  let h (k : ℕ) := Real.log (3*(c (k+1):ℝ)*(c k:ℝ))
  let a := 1/(2:ℝ)^L
  κ*(Real.sqrt (h₀+1)+(h₀+2)/Real.sqrt N) +
    ∑ k ∈ range L, κ*((3/(2:ℝ)^(k+1))*Real.sqrt (h k+1)+2*(h k+2)/Real.sqrt N) +
    Real.sqrt N*(2*K*B*a + 2*K*B/N*(Real.log (c L:ℝ)+2)+a)

private theorem sourceChain_dyadic_sum (L : ℕ) :
    ∑ k ∈ range L, ((k:ℝ)+2)/(2:ℝ)^(k+1) ≤ 3 := by
  have h : ∑ k ∈ range L, ((k:ℝ)+2)/(2:ℝ)^(k+1) + ((L:ℝ)+3)/(2:ℝ)^L = 3 := by
    induction L with
    | zero => norm_num
    | succ L ih =>
      calc
        _ = ∑ k ∈ range L, ((k:ℝ)+2)/(2:ℝ)^(k+1) + ((L:ℝ)+3)/(2:ℝ)^L := by
          rw [sum_range_succ,Nat.cast_add_one,pow_succ (2:ℝ) L]
          ring
        _ = 3 := ih
  linarith [show 0 ≤ ((L:ℝ)+3)/(2:ℝ)^L by positivity]

private theorem sourceChain_linear_sum (L : ℕ) :
    5 + ∑ k ∈ range L, (4*(k:ℝ)+14) ≤ 5*((L:ℝ)+2)^2 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [sum_range_succ,Nat.cast_add_one]
    nlinarith only [ih,show 0 ≤ (L:ℝ) by positivity]

private theorem sourceChain_initial_links (L : ℕ) (c : ℕ → ℕ) {v κ s : ℝ} (hv : 1 ≤ v)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hc : ∀ j, 0 < c j)
    (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    let h₀ := Real.log (3*(c 0:ℝ))
    let h (k : ℕ) := Real.log (3*(c (k+1):ℝ)*(c k:ℝ))
    κ*(Real.sqrt (h₀+1)+(h₀+2)/s) +
      ∑ k ∈ range L, κ*((3/(2:ℝ)^(k+1))*Real.sqrt (h k+1)+2*(h k+2)/s) ≤
      20*κ*Real.sqrt v + 5*κ*v*((L:ℝ)+2)^2/s := by
  dsimp only
  let h₀ := Real.log (3*(c 0:ℝ))
  let h (k : ℕ) := Real.log (3*(c (k+1):ℝ)*(c k:ℝ))
  have hv' : 0 ≤ v := by linarith
  have hc' (j) : 0 < (c j:ℝ) := by exact_mod_cast hc j
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (x := 3) (by norm_num)]
  have hb : h₀ ≤ v+2 := by
    unfold h₀
    rw [Real.log_mul (by norm_num) (hc' 0).ne']
    simpa using add_le_add h3 (hlog 0) |>.trans_eq (by ring)
  have hk (k : ℕ) : h k ≤ 2 + v*(2*(k:ℝ)+3) := by
    unfold h
    rw [Real.log_mul (mul_ne_zero (by norm_num) (hc' (k+1)).ne') (hc' k).ne',Real.log_mul (by norm_num) (hc' (k+1)).ne']
    have hsucc := hlog (k+1)
    rw [Nat.cast_add_one] at hsucc
    linarith [hlog k]
  have hb₁ : Real.sqrt (h₀+1) ≤ 2*Real.sqrt v := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hv']
    exact ⟨by positivity, by linarith⟩
  have hb₂ : h₀+2 ≤ 5*v := by linarith
  have hk₁ (k : ℕ) : Real.sqrt (h k+1) ≤ 2*((k:ℝ)+2)*Real.sqrt v := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hv']
    refine ⟨by positivity, ?_⟩
    have ha : 2*(k:ℝ)+6 ≤ (2*((k:ℝ)+2))^2 := by nlinarith [sq_nonneg (k:ℝ)]
    nlinarith only [hk k,hv,mul_le_mul_of_nonneg_right ha hv']
  have hk₂ (k : ℕ) : 2*(h k+2) ≤ (4*(k:ℝ)+14)*v := by linarith [hk k]
  have hbase : κ*(Real.sqrt (h₀+1)+(h₀+2)/s) ≤ 2*κ*Real.sqrt v + κ*v/s*5 := by
    calc
      _ ≤ κ*(2*Real.sqrt v+5*v/s) := by gcongr
      _ = _ := by ring
  have hlink (k : ℕ) : κ*((3/(2:ℝ)^(k+1))*Real.sqrt (h k+1)+2*(h k+2)/s) ≤
      (6*κ*Real.sqrt v)*(((k:ℝ)+2)/(2:ℝ)^(k+1)) + (κ*v/s)*(4*(k:ℝ)+14) := by
    calc
      _ ≤ κ*((3/(2:ℝ)^(k+1))*(2*((k:ℝ)+2)*Real.sqrt v)+(4*(k:ℝ)+14)*v/s) := by
        apply mul_le_mul_of_nonneg_left _ hκ
        exact add_le_add (mul_le_mul_of_nonneg_left (hk₁ k) (by positivity))
          (div_le_div_of_nonneg_right (hk₂ k) hs.le)
      _ = _ := by ring
  have hsum := add_le_add hbase (Finset.sum_le_sum (s := range L) (fun k _ => hlink k))
  conv at hsum =>
    rhs; arg 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact hsum.trans (by
    have ha := mul_le_mul_of_nonneg_left (sourceChain_dyadic_sum L) (by positivity : 0 ≤ 6*κ*Real.sqrt v)
    have hb' := mul_le_mul_of_nonneg_left (sourceChain_linear_sum L) (by positivity : 0 ≤ κ*v/s)
    simp only [div_eq_mul_inv] at ha hb' ⊢
    linarith only [ha,hb'])

private theorem sourceChain_terminal_le (n : ℕ) (c : ℕ → ℕ) {v K B : ℝ} (hv : 1 ≤ v)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    let N : ℝ := (n:ℝ)+2
    let L := Nat.clog 2 (n+2)
    let a := 1/(2:ℝ)^L
    Real.sqrt N*(2*K*B*a + 2*K*B/N*(Real.log (c L:ℝ)+2)+a) ≤
      v*(1+2*K*B*((L:ℝ)+4))/Real.sqrt N := by
  dsimp only
  let L := Nat.clog 2 (n+2)
  let N : ℝ := (n:ℝ)+2
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have ha := sourceChain_terminal_radius n
  change 1/(2:ℝ)^L ≤ 1/N at ha
  have h : 2*K*B*(1/(2:ℝ)^L) + 2*K*B/N*(Real.log (c L:ℝ)+2)+1/(2:ℝ)^L ≤
      2*K*B*(1/N) + 2*K*B/N*(v*((L:ℝ)+1)+2)+1/N := by
    gcongr
    exact hlog L
  apply (le_div_iff₀ hs).mpr
  change Real.sqrt N * _ * Real.sqrt N ≤ _
  rw [mul_right_comm, Real.mul_self_sqrt hN.le]
  have hh := mul_le_mul_of_nonneg_left h hN.le
  have he : N * (2*K*B*(1/N) + 2*K*B/N*(v*((L:ℝ)+1)+2)+1/N) =
      2*K*B + 2*K*B*(v*((L:ℝ)+1)+2)+1 := by field_simp
  rw [he] at hh
  exact hh.trans (by nlinarith only [hv,mul_nonneg (mul_nonneg hK hB) (sub_nonneg.mpr hv)])

/-- The G3.23 bound, through the finite stopping scale with its terminal cost. -/
theorem sourceChainBound_le (n : ℕ) (c : ℕ → ℕ) {v κ K B : ℝ} (hv : 1 ≤ v)
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hc : ∀ j, 0 < c j)
    (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    let N : ℝ := (n:ℝ)+2
    let L := Nat.clog 2 (n+2)
    sourceChainRaw n c κ K B ≤ 20*κ*Real.sqrt v + 5*κ*v*((L:ℝ)+2)^2/Real.sqrt N +
      v*(1+2*K*B*((L:ℝ)+4))/Real.sqrt N := by
  exact add_le_add (sourceChain_initial_links _ c hv hκ (Real.sqrt_pos.2 (by positivity)) hc hlog)
    (sourceChain_terminal_le n c hv hK hB hlog)

/-- The row-independent G3.24 source constant, for every entropy slope v ≥ 1. -/
theorem sourceChainBound_uniform (n : ℕ) (c : ℕ → ℕ) {v κ K B : ℝ} (hv : 1 ≤ v)
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hc : ∀ j, 0 < c j)
    (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    sourceChainRaw n c κ K B ≤ v*(400*κ+2+128*K*B) := by
  let L := Nat.clog 2 (n+2)
  let s := Real.sqrt ((n:ℝ)+2)
  have hs₁ : 1 ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+2 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs : 0 < s := by linarith
  have hv' : 0 ≤ v := by linarith
  have hbase : Real.sqrt v ≤ v := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have hscale : ((L:ℝ)+2)^2/s ≤ 64 := sourceChain_clog_ratio n
  have hlast : ((L:ℝ)+4)/s ≤ 64 :=
    (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (L:ℝ)] : (L:ℝ)+4 ≤ ((L:ℝ)+2)^2) hs.le).trans hscale
  have hconst : 1/s ≤ 1 := (div_le_one hs).2 hs₁
  have ht : v*(1+2*K*B*((L:ℝ)+4))/s ≤ v*(1+128*K*B) := by
    have ht' := add_le_add hconst (mul_le_mul_of_nonneg_left hlast (by positivity : 0 ≤ 2*K*B))
    have := mul_le_mul_of_nonneg_left ht' hv'
    simp only [div_eq_mul_inv] at this ⊢
    linarith only [this]
  have h := sourceChainBound_le n c hv hκ hK hB hc hlog
  dsimp only at h
  apply h.trans
  change 20*κ*Real.sqrt v + 5*κ*v*((L:ℝ)+2)^2/s + v*(1+2*K*B*((L:ℝ)+4))/s ≤ _
  have ha := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 20*κ)
  have hb := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 5*κ*v)
  simp only [div_eq_mul_inv] at hb ht ⊢
  nlinarith only [ha,hb,ht,mul_nonneg hκ hv',hv']

end NestedSampling
