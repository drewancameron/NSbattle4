module

public import SourceChainConstants
import Mathlib.Tactic

/-! # The deterministic localized source chain in G4.16 -/

@[expose] public section
noncomputable section
open Real Finset
namespace NestedSampling

/-- The first level reaching the prior radius, or the terminal level if earlier. -/
def localizedChainStart (n : ℕ) (σ : ℝ) : ℕ :=
  Nat.find (show ∃ j : ℕ, j = Nat.clog 2 (n+2) ∨ 1/(2:ℝ)^j ≤ σ from ⟨_, Or.inl rfl⟩)

theorem localizedChainStart_le (n : ℕ) (σ : ℝ) :
    localizedChainStart n σ ≤ Nat.clog 2 (n+2) :=
  Nat.find_min' _ (Or.inl rfl)

def sourcePsi (σ : ℝ) : ℝ := σ * sqrt (1 - log σ)

def sourceRho (n : ℕ) : ℝ := (1 + log ((n:ℝ)+2))^2 / sqrt ((n:ℝ)+2)

def localizedChainConstant (p : ℕ) (κ K B : ℝ) : ℝ :=
  100 * ((p:ℝ)+6) * (κ + K*B + 1)

/-- The G4.15 endpoint and link costs, followed by the G4.17 historical width cost. -/
def localizedChainRaw (n p : ℕ) (c : ℕ → ℕ) (κ K B σ : ℝ) (j L : ℕ) : ℝ :=
  let N : ℝ := (n:ℝ)+2
  let h₀ := Real.log (3*(c j:ℝ))
  let h (k : ℕ) := Real.log (3*(c (k+1):ℝ)*(c k:ℝ))
  let a := 1/(2:ℝ)^L
  κ*((σ+1/(2:ℝ)^j)*Real.sqrt (h₀+p)+(h₀+p)/Real.sqrt N) +
    ∑ k ∈ Ico j L, κ*((3/(2:ℝ)^(k+1))*Real.sqrt (h k+p)+2*(h k+p)/Real.sqrt N) +
    Real.sqrt N*(2*K*B*a + 2*K*B/N*(Real.log (c L:ℝ)+p)+a)

theorem sourcePsi_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ sourcePsi σ := by
  unfold sourcePsi
  positivity

theorem sourceRho_nonneg (n : ℕ) : 0 ≤ sourceRho n := by
  unfold sourceRho
  positivity

private theorem depth_bound {j : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (h : ∀ k, k < j → (2:ℝ)^k < x) : (j:ℝ)+1 ≤ 2*(1+log x) := by
  cases j with
  | zero => simpa using (by linarith [Real.log_nonneg hx] : (0:ℝ)+1 ≤ 2*(1+log x))
  | succ k =>
    have hlog := Real.log_le_log (by positivity) (h k (by omega)).le
    rw [Real.log_pow] at hlog
    have ht := Real.log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at ht
    rw [Nat.cast_add_one]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith) (Nat.cast_nonneg (α := ℝ) k)]

private theorem terminal_depth (n : ℕ) :
    (Nat.clog 2 (n+2):ℝ)+1 ≤ 2*(1+log ((n:ℝ)+2)) := by
  apply depth_bound (by linarith [Nat.cast_nonneg (α := ℝ) n])
  intro k hk
  exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk

private theorem initial_depth (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    σ * sqrt ((localizedChainStart n σ:ℝ)+1) ≤ 2 * sourcePsi σ := by
  rcases hσ.eq_or_lt with rfl | h
  · simp [sourcePsi]
  have hx : 1 ≤ σ⁻¹ := (one_le_inv₀ h).mpr hσ'
  have hd : (localizedChainStart n σ:ℝ)+1 ≤ 2*(1+log σ⁻¹) := by
    apply depth_bound hx
    intro k hk
    have ha : ¬(k = Nat.clog 2 (n+2) ∨ 1/(2:ℝ)^k ≤ σ) := Nat.find_min _ hk
    rw [lt_inv_comm₀ (by positivity) h, ← one_div]
    exact lt_of_not_ge (fun hs => ha (.inr hs))
  rw [Real.log_inv] at hd
  have hs : sqrt ((localizedChainStart n σ:ℝ)+1) ≤ 2 * sqrt (1-log σ) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (by linarith [Real.log_nonpos h.le hσ'])]
    exact ⟨by positivity, by linarith [Real.log_nonpos h.le hσ']⟩
  unfold sourcePsi
  linarith only [mul_le_mul_of_nonneg_left hs h.le]

private theorem initial_width (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    1/(2:ℝ)^(localizedChainStart n σ) ≤ σ+1/((n:ℝ)+2) := by
  have h : localizedChainStart n σ = Nat.clog 2 (n+2) ∨ 1/(2:ℝ)^(localizedChainStart n σ) ≤ σ :=
    Nat.find_spec (show ∃ j : ℕ, j = Nat.clog 2 (n+2) ∨ 1/(2:ℝ)^j ≤ σ from ⟨_, Or.inl rfl⟩)
  rcases h with h | h
  · rw [h]
    exact (sourceChain_terminal_radius n).trans (le_add_of_nonneg_left hσ)
  · exact h.trans (le_add_of_nonneg_right (by positivity))

private theorem link_sum {j L : ℕ} (hj : j ≤ L) :
    ∑ k ∈ Ico j L, 3/(2:ℝ)^(k+1)*sqrt ((k:ℝ)+1) ≤
      6 * (1/(2:ℝ)^j)*sqrt ((j:ℝ)+1) := by
  let f (k : ℕ) := 3/(2:ℝ)^k*(sqrt ((k:ℝ)+1)+1)
  have hs (k : ℕ) : 3/(2:ℝ)^(k+1)*sqrt ((k:ℝ)+1) ≤ -f (k+1) - -f k := by
    have ht : sqrt ((k:ℝ)+1+1) ≤ sqrt ((k:ℝ)+1)+1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity), Real.sqrt_nonneg ((k:ℝ)+1)]
    dsimp [f]
    rw [Nat.cast_add_one, pow_succ]
    field_simp
    linarith
  refine (sum_le_sum (s := Ico j L) (fun k _ => hs k)).trans ?_
  rw [sum_Ico_sub (fun k => -f k) hj]
  have h1 : 1 ≤ sqrt ((j:ℝ)+1) := by
    simp
  have hL : 0 ≤ f L := by unfold f; positivity
  refine (show -f L - -f j ≤ f j by linarith).trans ?_
  unfold f
  field_simp
  linarith

private theorem entropy_bounds {p k L : ℕ} {v h : ℝ} (hv : 1 ≤ v) (hk : k ≤ L)
    (hh : h ≤ 2 + v*(2*(k:ℝ)+3)) :
    sqrt (h+p) ≤ ((p:ℝ)+6)*sqrt v*sqrt ((k:ℝ)+1) ∧
    h+p ≤ ((p:ℝ)+6)*v*((L:ℝ)+1) := by
  have hv' : 0 ≤ v := by linarith
  have hk' : 0 ≤ (k:ℝ) := by positivity
  have hp' : 0 ≤ (p:ℝ) := by positivity
  have ha : h+p ≤ ((p:ℝ)+6)*v*((k:ℝ)+1) := by
    linarith only [hh,hv,mul_le_mul_of_nonneg_left hv hp',
      mul_nonneg (mul_nonneg hp' hv') hk', mul_nonneg hv' hk']
  constructor
  · apply Real.sqrt_le_iff.mpr
    rw [mul_pow, mul_pow, Real.sq_sqrt hv', Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ha.trans ?_⟩
    gcongr
    nlinarith
  · refine ha.trans ?_
    gcongr

private theorem initial_links (p : ℕ) (c : ℕ → ℕ) {j L : ℕ} {v κ s σ : ℝ}
    (hj : j ≤ L) (hv : 1 ≤ v) (hκ : 0 ≤ κ) (hs : 0 < s) (hσ : 0 ≤ σ)
    (hc : ∀ j, 0 < c j) (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    let h₀ := log (3*(c j:ℝ))
    let h (k : ℕ) := log (3*(c (k+1):ℝ)*(c k:ℝ))
    κ*((σ+1/(2:ℝ)^j)*sqrt (h₀+p)+(h₀+p)/s) +
      ∑ k ∈ Ico j L, κ*((3/(2:ℝ)^(k+1))*sqrt (h k+p)+2*(h k+p)/s) ≤
    κ*((p:ℝ)+6)*(sqrt v*((σ+7*(1/(2:ℝ)^j))*sqrt ((j:ℝ)+1))+3*v*((L:ℝ)+1)^2/s) := by
  intro h₀ h
  have hv' : 0 ≤ v := by linarith
  have hc' (i) : 0 < (c i:ℝ) := by exact_mod_cast hc i
  have h3 : log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (x := 3) (by norm_num)]
  have hb : h₀ ≤ 2 + v*(2*(j:ℝ)+3) := by
    unfold h₀
    rw [Real.log_mul (by norm_num) (hc' j).ne']
    nlinarith [hlog j, mul_nonneg hv' (Nat.cast_nonneg (α := ℝ) j)]
  have hk (k : ℕ) : h k ≤ 2 + v*(2*(k:ℝ)+3) := by
    unfold h
    rw [Real.log_mul (mul_ne_zero (by norm_num) (hc' (k+1)).ne') (hc' k).ne',
      Real.log_mul (by norm_num) (hc' (k+1)).ne']
    have hsucc := hlog (k+1)
    rw [Nat.cast_add_one] at hsucc
    linarith [hlog k]
  let A := κ*((p:ℝ)+6)*sqrt v
  let D := κ*((p:ℝ)+6)*v*((L:ℝ)+1)/s
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have base : κ*((σ+1/(2:ℝ)^j)*sqrt (h₀+p)+(h₀+p)/s) ≤
      A*((σ+1/(2:ℝ)^j)*sqrt ((j:ℝ)+1))+D := by
    obtain ⟨ha, hb'⟩ := entropy_bounds (p := p) hv hj hb
    calc
      _ ≤ κ*((σ+1/(2:ℝ)^j)*(((p:ℝ)+6)*sqrt v*sqrt ((j:ℝ)+1))+
          ((p:ℝ)+6)*v*((L:ℝ)+1)/s) := by gcongr
      _ = _ := by unfold A D; ring
  have link (k : ℕ) (hmem : k ∈ Ico j L) :
      κ*((3/(2:ℝ)^(k+1))*sqrt (h k+p)+2*(h k+p)/s) ≤
        A*(3/(2:ℝ)^(k+1)*sqrt ((k:ℝ)+1))+2*D := by
    obtain ⟨ha, hb'⟩ := entropy_bounds (p := p) hv (mem_Ico.mp hmem).2.le (hk k)
    calc
      _ ≤ κ*((3/(2:ℝ)^(k+1))*(((p:ℝ)+6)*sqrt v*sqrt ((k:ℝ)+1))+
          2*(((p:ℝ)+6)*v*((L:ℝ)+1))/s) := by gcongr
      _ = _ := by unfold A D; ring
  refine (add_le_add base (sum_le_sum link)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ico]
  have hcard : ((L-j:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L j
  calc
    _ ≤ A*((σ+1/(2:ℝ)^j)*sqrt ((j:ℝ)+1))+D +
        (A*(6*(1/(2:ℝ)^j)*sqrt ((j:ℝ)+1)) + (L:ℝ)*(2*D)) :=
      add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (link_sum hj) hA)
        (mul_le_mul_of_nonneg_right hcard (by positivity)))
    _ ≤ _ := by
      have hD' := mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hD
      unfold A D at *
      simp only [div_eq_mul_inv] at hD hD' ⊢
      linarith only [hD, hD']

private theorem terminal_cost (n p : ℕ) (c : ℕ → ℕ) {v K B : ℝ}
    (hv : 1 ≤ v) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    let N : ℝ := (n:ℝ)+2
    let L := Nat.clog 2 (n+2)
    let a := 1/(2:ℝ)^L
    sqrt N*(2*K*B*a + 2*K*B/N*(log (c L:ℝ)+p)+a) ≤
      (2*K*B+1)*((p:ℝ)+6)*(v*((L:ℝ)+1)^2/sqrt N) := by
  intro N L a
  have hN : 0 < N := by unfold N; positivity
  have hs : 0 < sqrt N := by positivity
  have ha : a ≤ 1/N := sourceChain_terminal_radius n
  have h : 2*K*B*a + 2*K*B/N*(log (c L:ℝ)+p)+a ≤
      2*K*B*(1/N) + 2*K*B/N*(v*((L:ℝ)+1)+p)+1/N := by
    gcongr
    exact hlog L
  conv_rhs => rw [← mul_div_assoc]
  apply (le_div_iff₀ hs).mpr
  rw [mul_right_comm, Real.mul_self_sqrt hN.le]
  refine (mul_le_mul_of_nonneg_left h hN.le).trans ?_
  rw [show N * (2*K*B*(1/N) + 2*K*B/N*(v*((L:ℝ)+1)+p)+1/N) =
    2*K*B + 2*K*B*(v*((L:ℝ)+1)+p)+1 by field_simp]
  have hv' : 0 ≤ v := by linarith
  have hL : 1 ≤ (L:ℝ)+1 := by simp
  have hvL : 1 ≤ v*((L:ℝ)+1) := one_le_mul_of_one_le_of_one_le hv hL
  have hb : 1 + (v*((L:ℝ)+1)+p) ≤ ((p:ℝ)+6)*(v*((L:ℝ)+1)^2) := by
    calc
      _ ≤ ((p:ℝ)+6)*(v*((L:ℝ)+1)) := by
        linarith only [hvL, mul_le_mul_of_nonneg_left hvL (Nat.cast_nonneg (α := ℝ) p)]
      _ ≤ _ := by gcongr; exact le_self_pow₀ hL (by decide)
  have hb' : 1 ≤ ((p:ℝ)+6)*(v*((L:ℝ)+1)^2) := by
    linarith [Nat.cast_nonneg (α := ℝ) p]
  linarith only [hb', mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*K*B by positivity)]

private theorem linear_rate (n : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    v*((Nat.clog 2 (n+2):ℝ)+1)^2/sqrt ((n:ℝ)+2) ≤ 4*(v*sourceRho n) := by
  have hv' : 0 ≤ v := by linarith
  calc
    _ ≤ v*(2*(1+log ((n:ℝ)+2)))^2/sqrt ((n:ℝ)+2) := by
      gcongr
      exact terminal_depth n
    _ = _ := by unfold sourceRho; ring

private theorem radius_rate (n : ℕ) {v σ : ℝ} (hv : 1 ≤ v) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    let j := localizedChainStart n σ
    sqrt v*((σ+7*(1/(2:ℝ)^j))*sqrt ((j:ℝ)+1)) ≤
      16*(sqrt v*sourcePsi σ) + 28*(v*sourceRho n) := by
  intro j
  let N : ℝ := (n:ℝ)+2
  let L := Nat.clog 2 (n+2)
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 0 < N := by linarith
  have hv' : 0 ≤ v := by linarith
  have hvs : sqrt v ≤ v := Real.sqrt_le_iff.mpr ⟨hv', by nlinarith⟩
  have hNs : sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hN'.le, by nlinarith⟩
  have hj : (j:ℝ) ≤ L := by exact_mod_cast localizedChainStart_le n σ
  have hjs : sqrt ((j:ℝ)+1) ≤ ((L:ℝ)+1)^2 := by
    calc
      _ ≤ (j:ℝ)+1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) j]⟩
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have ht : sqrt v*(1/N*sqrt ((j:ℝ)+1)) ≤ 4*(v*sourceRho n) := by
    calc
      _ ≤ v*(1/sqrt N*((L:ℝ)+1)^2) := by gcongr
      _ = v*((L:ℝ)+1)^2/sqrt N := by ring
      _ ≤ _ := linear_rate n hv
  have ha : 1/(2:ℝ)^j ≤ σ+1/N := initial_width n hσ
  calc
    _ ≤ sqrt v*((σ+7*(σ+1/N))*sqrt ((j:ℝ)+1)) := by gcongr
    _ ≤ _ := by
      have hb : σ*sqrt ((j:ℝ)+1) ≤ 2*sourcePsi σ := initial_depth n hσ hσ'
      linarith only [ht, mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg v)]

private theorem combine_rates {a b x y κ D P : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ≤ 16*x+28*y) (hb : b ≤ 4*y) :
    κ*P*(a+3*b)+(2*D+1)*P*b ≤ 100*P*(κ+D+1)*(x+y) := by
  calc
    _ ≤ κ*P*(16*x+28*y+3*(4*y))+(2*D+1)*P*(4*y) := by gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ κ*P*x by positivity, show 0 ≤ κ*P*y by positivity,
        show 0 ≤ D*P*x by positivity, show 0 ≤ D*P*y by positivity,
        show 0 ≤ P*x by positivity, show 0 ≤ P*y by positivity]

/-- G4.16 after summation, for all radii including zero, with the final positive remainder. -/
theorem localizedChainRaw_le (n p : ℕ) (c : ℕ → ℕ) {v κ K B σ : ℝ} (hv : 1 ≤ v)
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hc : ∀ j, 0 < c j) (hlog : ∀ j, Real.log (c j:ℝ) ≤ v*((j:ℝ)+1)) :
    localizedChainRaw n p c κ K B σ (localizedChainStart n σ) (Nat.clog 2 (n+2)) ≤
      localizedChainConstant p κ K B * (sqrt v * sourcePsi σ + v * sourceRho n) := by
  have hv' : 0 ≤ v := by linarith
  have ha := initial_links p c (localizedChainStart_le n σ) hv hκ
    (Real.sqrt_pos.mpr (show 0 < (n:ℝ)+2 by positivity)) hσ hc hlog
  have hb := terminal_cost n p c hv hK hB hlog
  refine (add_le_add ha hb).trans ?_
  rw [show 3*v*((Nat.clog 2 (n+2):ℝ)+1)^2/sqrt ((n:ℝ)+2) =
    3*(v*((Nat.clog 2 (n+2):ℝ)+1)^2/sqrt ((n:ℝ)+2)) by ring]
  unfold localizedChainConstant
  rw [show 2*K*B = 2*(K*B) by ring]
  exact combine_rates hκ (mul_nonneg hK hB) (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (sourcePsi_nonneg hσ))
    (mul_nonneg hv' (sourceRho_nonneg n)) (radius_rate n hv hσ hσ') (linear_rate n hv)

end NestedSampling
