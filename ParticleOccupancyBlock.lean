module

public import Challenge

/-! # Successive blocks in the occupancy recursion

A finite deterministic recursion. Read `x i` as the probability of `t`
successes by index `i` without a visit to the forbidden set, and `y i`
as the same probability for `t + 1` successes. Avoidance costs a factor
`s` per event, and a success is a disjoint alternative of chance at
least `β ≤ s`. One block of length `l` then gains at least
`s ^ l * (1 - exp (-β * l))`. Iterating over `m` blocks and continuing
avoidance to a later index gives the product bound. -/

@[expose] public section
noncomputable section
namespace ParticleReview.Shrinking

/-- Avoidance alone loses at most a factor `s` per event. -/
theorem occupancy_survival (s : ℝ) (hs : 0 ≤ s) (x : ℕ → ℝ) (j : ℕ)
    (h1 : ∀ i, j ≤ i → s * x i ≤ x (i + 1)) (l : ℕ) :
    s ^ l * x j ≤ x (j + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc s ^ (l + 1) * x j = s * (s ^ l * x j) := by ring
      _ ≤ s * x (j + l) := mul_le_mul_of_nonneg_left ih hs
      _ ≤ x (j + l + 1) := h1 (j + l) (Nat.le_add_right j l)

/-- The block bound with the exact geometric miss factor `(1 - β) ^ l`. -/
theorem occupancy_block_pow (s β : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ β)
    (hbs : β ≤ s) (x y : ℕ → ℝ) (j l : ℕ) (hx : 0 ≤ x j) (hy : 0 ≤ y j)
    (h1 : ∀ i, j ≤ i → s * x i ≤ x (i + 1))
    (h2 : ∀ i, j ≤ i → s * y i + β * (x i - y i) ≤ y (i + 1)) :
    s ^ l * (1 - (1 - β) ^ l) * x j ≤ y (j + l) := by
  induction l with
  | zero => simpa using hy
  | succ l ih =>
    have hxl := occupancy_survival s hs x j h1 l
    have h2' := h2 (j + l) (Nat.le_add_right j l)
    have hpow : 0 ≤ (1 - β) ^ l := pow_nonneg (by linarith) l
    have hsl : 0 ≤ s ^ l * x j := mul_nonneg (pow_nonneg hs l) hx
    have e1 : (s - β) * (s ^ l * (1 - (1 - β) ^ l) * x j) ≤ (s - β) * y (j + l) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have e2 : β * (s ^ l * x j) ≤ β * x (j + l) := mul_le_mul_of_nonneg_left hxl hb
    have e3 : 0 ≤ β * (1 - s) * (1 - β) ^ l * (s ^ l * x j) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb (by linarith)) hpow) hsl
    have e4 : s ^ (l + 1) * (1 - (1 - β) ^ (l + 1)) * x j
        = (s - β) * (s ^ l * (1 - (1 - β) ^ l) * x j) + β * (s ^ l * x j)
          - β * (1 - s) * (1 - β) ^ l * (s ^ l * x j) := by ring
    have e5 : y (j + (l + 1)) = y (j + l + 1) := rfl
    rw [e4, e5]
    linarith

/-- One block of length `l` starting at `j`. With `x i` the probability of
`t` successes without a forbidden visit and `y i` that of `t + 1`, the
block converts mass at `j` into mass at `j + l` with factor
`s ^ l * (1 - exp (-β * l))`. -/
theorem occupancy_block (s β : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ β)
    (hbs : β ≤ s) (x y : ℕ → ℝ) (j l : ℕ) (hx : 0 ≤ x j) (hy : 0 ≤ y j)
    (h1 : ∀ i, j ≤ i → s * x i ≤ x (i + 1))
    (h2 : ∀ i, j ≤ i → s * y i + β * (x i - y i) ≤ y (i + 1)) :
    s ^ l * (1 - Real.exp (-β * l)) * x j ≤ y (j + l) := by
  have hpow := occupancy_block_pow s β hs hs1 hb hbs x y j l hx hy h1 h2
  have h0 : 0 ≤ 1 - β := by linarith
  have hexp : 1 - β ≤ Real.exp (-β) := by
    have := Real.add_one_le_exp (-β)
    linarith
  have hle : (1 - β) ^ l ≤ Real.exp (-β * l) := by
    calc (1 - β) ^ l ≤ Real.exp (-β) ^ l := pow_le_pow_left₀ h0 hexp l
      _ = Real.exp (-β * l) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  refine le_trans ?_ hpow
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs l)) hx

/-- `m` successive blocks of length `l` starting at `j`, followed by
avoidance until `u`. Here `x t i` is the probability of `t` successes by
index `i` without a forbidden visit. -/
theorem occupancy_blocks (s β : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ β)
    (hbs : β ≤ s) (x : ℕ → ℕ → ℝ) (j l m u : ℕ) (hu : j + m * l ≤ u)
    (hx : ∀ t, t ≤ m → ∀ i, j ≤ i → 0 ≤ x t i)
    (h1 : ∀ t, t ≤ m → ∀ i, j ≤ i → s * x t i ≤ x t (i + 1))
    (h2 : ∀ t, t < m → ∀ i, j ≤ i →
      s * x (t + 1) i + β * (x t i - x (t + 1) i) ≤ x (t + 1) (i + 1)) :
    s ^ (u - j) * (1 - Real.exp (-β * l)) ^ m * x 0 j ≤ x m u := by
  have he : 0 ≤ 1 - Real.exp (-β * l) := by
    have hneg : -β * (l : ℝ) ≤ 0 := by
      have := mul_nonneg hb (Nat.cast_nonneg (α := ℝ) l)
      linarith
    have := Real.exp_le_one_iff.mpr hneg
    linarith
  have key : ∀ t, t ≤ m →
      s ^ (t * l) * (1 - Real.exp (-β * l)) ^ t * x 0 j ≤ x t (j + t * l) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ht' : t < m := ht
      have ih' := ih ht'.le
      have hblk := occupancy_block s β hs hs1 hb hbs (x t) (x (t + 1)) (j + t * l) l
        (hx t ht'.le _ (Nat.le_add_right _ _)) (hx (t + 1) ht _ (Nat.le_add_right _ _))
        (fun i hi => h1 t ht'.le i (le_trans (Nat.le_add_right _ _) hi))
        (fun i hi => h2 t ht' i (le_trans (Nat.le_add_right _ _) hi))
      have hidx : j + (t + 1) * l = j + t * l + l := by ring
      rw [hidx]
      calc s ^ ((t + 1) * l) * (1 - Real.exp (-β * l)) ^ (t + 1) * x 0 j
          = s ^ l * (1 - Real.exp (-β * l))
              * (s ^ (t * l) * (1 - Real.exp (-β * l)) ^ t * x 0 j) := by ring
        _ ≤ s ^ l * (1 - Real.exp (-β * l)) * x t (j + t * l) :=
            mul_le_mul_of_nonneg_left ih' (mul_nonneg (pow_nonneg hs l) he)
        _ ≤ x (t + 1) (j + t * l + l) := hblk
  have hsurv := occupancy_survival s hs (x m) (j + m * l)
    (fun i hi => h1 m le_rfl i (le_trans (Nat.le_add_right _ _) hi)) (u - (j + m * l))
  have hidx : j + m * l + (u - (j + m * l)) = u := by omega
  rw [hidx] at hsurv
  have hexp : u - j = (u - (j + m * l)) + m * l := by omega
  rw [hexp]
  calc s ^ (u - (j + m * l) + m * l) * (1 - Real.exp (-β * l)) ^ m * x 0 j
      = s ^ (u - (j + m * l))
          * (s ^ (m * l) * (1 - Real.exp (-β * l)) ^ m * x 0 j) := by ring
    _ ≤ s ^ (u - (j + m * l)) * x m (j + m * l) :=
        mul_le_mul_of_nonneg_left (key m le_rfl) (pow_nonneg hs _)
    _ ≤ x m u := hsurv

end ParticleReview.Shrinking
