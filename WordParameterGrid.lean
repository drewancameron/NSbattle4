module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! # Uniform mass cells and finite word templates for G3.19 and G3.27 -/

@[expose] public section
noncomputable section
open Set

namespace NestedSampling

/-- The grid has `j + 1` closed cells, including both mass endpoints. -/
def wordGridLower (j : ℕ) (i : Fin (j+1)) : Icc (0:ℝ) 1 :=
  ⟨(i.val:ℝ)/(j+1), by positivity, by
    apply (div_le_one (by positivity : (0:ℝ) < j+1)).2
    exact_mod_cast i.isLt.le⟩

def wordGridUpper (j : ℕ) (i : Fin (j+1)) : Icc (0:ℝ) 1 :=
  ⟨((i.val:ℝ)+1)/(j+1), by positivity, by
    apply (div_le_one (by positivity : (0:ℝ) < j+1)).2
    exact_mod_cast i.isLt⟩

theorem wordGrid_ordered (j : ℕ) (i : Fin (j+1)) : wordGridLower j i ≤ wordGridUpper j i := by
  change (i.val:ℝ)/(j+1) ≤ (i.val+1:ℝ)/(j+1)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem wordGrid_width (j : ℕ) (i : Fin (j+1)) :
    (wordGridUpper j i).val - (wordGridLower j i).val = 1/(j+1) := by
  unfold wordGridUpper wordGridLower
  dsimp
  ring

/-- Use the right-hand cell at ties, and the last cell at mass one. -/
def wordGridCell (j : ℕ) (a : Icc (0:ℝ) 1) : Fin (j+1) :=
  ⟨min ⌊a.val * (j+1)⌋₊ j, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem wordGrid_covers (j : ℕ) (a : Icc (0:ℝ) 1) :
    a.val ∈ Icc (wordGridLower j (wordGridCell j a)).val (wordGridUpper j (wordGridCell j a)).val := by
  have h : (0:ℝ) < j+1 := by positivity
  constructor
  · apply (div_le_iff₀ h).2
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg a.2.1 h.le))
  · apply (le_div_iff₀ h).2
    change a.val * (j+1) ≤ ((min ⌊a.val*(j+1)⌋₊ j : ℕ):ℝ)+1
    rw [Nat.cast_min, ← min_add_add_right]
    exact le_min (Nat.lt_floor_add_one _).le (by simpa using mul_le_mul_of_nonneg_right a.2.2 h.le)

/-- For width coefficient `D`, the grid has `floor ((D/ε)^2) + 1` cells. -/
def wordGridLevel (D ε : ℝ) : ℕ := ⌊(D/ε)^2⌋₊

theorem wordGrid_size (D ε : ℝ) : (wordGridLevel D ε : ℝ) + 1 ≤ 1 + (D/ε)^2 := by
  unfold wordGridLevel
  linarith [Nat.floor_le (sq_nonneg (D/ε))]

theorem wordGrid_scaled_width {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    D * Real.sqrt (1 / ((wordGridLevel D ε : ℝ)+1)) ≤ ε := by
  let m : ℝ := (wordGridLevel D ε : ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hfloor : (D/ε)^2 ≤ m := (Nat.lt_floor_add_one _).le
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hε)] at hfloor
  have hs : (Real.sqrt (1/m))^2 = 1/m := Real.sq_sqrt (by positivity)
  have hh : (D * Real.sqrt (1/m))^2 ≤ ε^2 := by
    rw [mul_pow, hs, mul_one_div, div_le_iff₀ hm]
    linarith
  exact (sq_le_sq₀ (mul_nonneg hD (Real.sqrt_nonneg _)) hε.le).mp hh

/-- Store the depth and pad the unused positions to a common length. -/
abbrev WordTemplate (m n : ℕ) (α : Type*) := Fin m × Fin (n+1) × (Fin n → α)

def WordTemplate.letters {m n : ℕ} {α : Type*} (s : WordTemplate m n α) : List α :=
  List.ofFn fun i : Fin s.2.1.val => s.2.2 (i.castLE (Nat.le_of_lt_succ s.2.1.isLt))

theorem WordTemplate.length_letters {m n : ℕ} {α : Type*} (s : WordTemplate m n α) :
    s.letters.length ≤ n := by simp [letters, Nat.le_of_lt_succ s.2.1.isLt]

theorem WordTemplate.exists_letters {α : Type*} (pad : α) {m n : ℕ} (i : Fin m)
    (w : List α) (hw : w.length ≤ n) :
    ∃ s : WordTemplate m n α, s.1 = i ∧ s.letters = w := by
  let s : WordTemplate m n α := (i, ⟨w.length, Nat.lt_succ_of_le hw⟩,
    fun p => if h : p.val < w.length then w[p.val] else pad)
  refine ⟨s,rfl,?_⟩
  simp [s,letters]

theorem card_wordTemplate (m n : ℕ) (α : Type*) [Fintype α] :
    Fintype.card (WordTemplate m n α) = m * (n+1) * (Fintype.card α)^n := by
  simp [WordTemplate, mul_assoc]


/-- Radius used at dyadic chaining level `ℓ`. -/
def wordDyadicRadius (ℓ : ℕ) : ℝ := 1/(2:ℝ)^ℓ

theorem wordDyadicRadius_pos (ℓ : ℕ) : 0 < wordDyadicRadius ℓ := by
  unfold wordDyadicRadius
  positivity

/-- Count one shared grid coordinate for each letter and allow `q` letter kinds. -/
theorem wordGrid_log_count {m q b d D : ℝ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hb : 1 ≤ b) (_hd : 0 ≤ d) (hD : 0 ≤ D) (n ℓ : ℕ) (hscale : D ≤ d*b^n) :
    Real.log (m * (n+1) * (q * ((wordGridLevel D (wordDyadicRadius ℓ):ℝ)+1))^n) ≤
      (1 + Real.log m + Real.log q + Real.log (1+d^2) + 2*Real.log b + 2*Real.log 2) *
        (n+1)^2 * (ℓ+1) := by
  let j := wordGridLevel D (wordDyadicRadius ℓ)
  have hbn : 1 ≤ b^n := one_le_pow₀ hb
  have hℓ : 1 ≤ (2:ℝ)^ℓ := one_le_pow₀ (by norm_num)
  have hprod : 1 ≤ (b^n)^2 * ((2:ℝ)^ℓ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hbn) (one_le_pow₀ hℓ)
  have hj : (j:ℝ)+1 ≤ (1+d^2)*(b^n)^2*((2:ℝ)^ℓ)^2 := calc
    (j:ℝ)+1 ≤ 1 + (D/wordDyadicRadius ℓ)^2 := wordGrid_size _ _
    _ ≤ 1 + (d*b^n*(2:ℝ)^ℓ)^2 := by
      simp only [wordDyadicRadius, div_div_eq_mul_div, div_one]
      gcongr
    _ ≤ _ := by nlinarith only [hprod]
  have hm' : 0 < m := by linarith
  have hq' : 0 < q := by linarith
  have hb' : 0 < b := by linarith
  have hj' : 0 < (j:ℝ)+1 := by positivity
  have hlog := Real.log_le_log hj' hj
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  have hln : Real.log ((n:ℝ)+1) ≤ n := by
    linarith [Real.log_le_sub_one_of_pos (x := (n:ℝ)+1) (by positivity)]
  change Real.log (m * (n+1) * (q * ((j:ℝ)+1))^n) ≤ _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hm'.ne' (by positivity),
      Real.log_pow,Real.log_mul hq'.ne' hj'.ne']
  let A : ℝ := ((n:ℝ)+1)^2*((ℓ:ℝ)+1)
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hl : 0 ≤ (ℓ:ℝ) := by positivity
  have hbase : ((n:ℝ)+1)^2 ≤ A := le_mul_of_one_le_right (by positivity) (by linarith)
  have h1 : 1 ≤ A := (one_le_pow₀ (by linarith : 1 ≤ (n:ℝ)+1)).trans hbase
  have hnA : (n:ℝ) ≤ A := (by nlinarith [sq_nonneg (n:ℝ)] : (n:ℝ) ≤ ((n:ℝ)+1)^2).trans hbase
  have hn2A : (n:ℝ)^2 ≤ A := (by nlinarith : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2).trans hbase
  have hnlA : (n:ℝ)*(ℓ:ℝ) ≤ A := by
    dsimp [A]
    gcongr
    · nlinarith [sq_nonneg (n:ℝ)]
    · linarith
  have hld : 0 ≤ Real.log (1+d^2) := Real.log_nonneg (by nlinarith [sq_nonneg d])
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfinal := add_le_add (add_le_add (show Real.log m ≤ Real.log m*A by
        simpa using mul_le_mul_of_nonneg_left h1 (Real.log_nonneg hm)) hnA)
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hnA (Real.log_nonneg hq)) (mul_le_mul_of_nonneg_right hnA hld))
      (add_le_add (mul_le_mul_of_nonneg_right hn2A (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_nonneg hb)))
        (mul_le_mul_of_nonneg_right hnlA (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl2))))
  rw [mul_assoc _ _ ((ℓ:ℝ)+1)]
  change _ ≤ _ * A
  nlinarith only [hfinal, mul_le_mul_of_nonneg_left hlog hn,hln]

end NestedSampling
