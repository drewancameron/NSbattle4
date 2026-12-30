module

public import ParticleSectionScale

/-! # Scalar levels for the chained source bound

Purely scalar estimates for the dyadic chaining argument of the analytical
source bound. At chaining level l and depth d the second moment budget is
`chainS d l`, the exponent is `chainAlpha d l v` and the source threshold
2√(Bα)+4α is at most `chainLevel n d l H v`, whose sum over levels is of
order √N. -/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
namespace ParticleReview.Growing

/-- The second moment budget at chaining level l and depth d. -/
def chainS (d l : ℕ) : ℝ := 2 * (d+1:ℝ) * (3/4:ℝ)^l

/-- The exponent at chaining level l and depth d with excess v. -/
def chainAlpha (d l : ℕ) (v : ℝ) : ℝ := 6 * (d+1:ℝ) * (l+1:ℝ) * (1+v)

/-- The source threshold at chaining level l, summable over l on the root-population scale. -/
def chainLevel (n d l : ℕ) (H v : ℝ) : ℝ :=
  100 * Real.exp (8*H) * (d+1:ℝ) * (1+v) * (l+1:ℝ) *
    (Real.sqrt (population n) * (7/8:ℝ)^l + 1)

/-- The scalar inequality behind `chainThreshold_le`. -/
theorem chainThreshold_scalar {F E N s D m w q r : ℝ} (hF0 : 0 ≤ F) (hF : F ≤ E)
    (hE : 1 ≤ E) (hs0 : 0 ≤ s) (hs : s^2 = N) (hD : 1 ≤ D) (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr : r ≤ q^2) :
    2 * Real.sqrt (F * (2*N*(2*D*r) + 6*D*m*w) * (6*D*m*w)) + 4*(6*D*m*w) ≤
      100*E*D*w*m*(s*q+1) := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = D*m*w := ⟨_, rfl⟩
  have h6 : 6*D*m*w = 6*P := by rw [hPdef]; ring
  have hmw : 1 ≤ m*w := one_le_mul_of_one_le_of_one_le hm hw
  have hD0 : 0 ≤ D := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hDP : D ≤ P := by
    rw [hPdef, mul_assoc]
    exact le_mul_of_one_le_right hD0 hmw
  have hP1 : 1 ≤ P := hD.trans hDP
  have hP0 : 0 ≤ P := by linarith
  have hN0 : 0 ≤ N := by rw [← hs]; positivity
  have hsq0 : 0 ≤ s*q := mul_nonneg hs0 hq
  have hEE : E ≤ E^2 := by nlinarith
  have step1 : F * (2*N*(2*D*r) + 6*P) ≤ E * (4*N*D*q^2 + 6*P) := by
    refine mul_le_mul hF ?_ (by positivity) hE0
    have := mul_le_mul_of_nonneg_left hr (mul_nonneg hN0 hD0)
    nlinarith
  have step2 : E * (4*N*D*q^2 + 6*P) * (6*P) ≤ E * (36*P^2*(s^2*q^2+1)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE0
    rw [← hs]
    have h1 : D*P ≤ P*P := mul_le_mul_of_nonneg_right hDP hP0
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ s^2*q^2 by positivity)
    have h3 : 0 ≤ s^2*q^2*(P*P) := by positivity
    nlinarith
  have step3 : E * (36*P^2*(s^2*q^2+1)) ≤ E^2 * (36*P^2*(s*q+1)^2) := by
    refine mul_le_mul hEE ?_ (by positivity) (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have key : F * (2*N*(2*D*r) + 6*P) * (6*P) ≤ (6*E*P*(s*q+1))^2 := by
    calc
      _ ≤ E * (4*N*D*q^2 + 6*P) * (6*P) :=
        mul_le_mul_of_nonneg_right step1 (by positivity)
      _ ≤ E * (36*P^2*(s^2*q^2+1)) := step2
      _ ≤ E^2 * (36*P^2*(s*q+1)^2) := step3
      _ = _ := by ring
  have hroot : Real.sqrt (F * (2*N*(2*D*r) + 6*P) * (6*P)) ≤ 6*E*P*(s*q+1) := by
    refine (Real.sqrt_le_sqrt key).trans ?_
    rw [Real.sqrt_sq (by positivity)]
  have hY : P ≤ E*P*(s*q+1) := by
    have h1 : P ≤ E*P := le_mul_of_one_le_left hP0 hE
    have h2 : E*P ≤ E*P*(s*q+1) :=
      le_mul_of_one_le_right (mul_nonneg hE0 hP0) (by linarith)
    exact h1.trans h2
  have hY0 : 0 ≤ E*P*(s*q+1) := hP0.trans hY
  rw [h6]
  have hfin : 100*E*D*w*m*(s*q+1) = 100*(E*P*(s*q+1)) := by rw [hPdef]; ring
  rw [hfin]
  linarith

/-- The threshold 2√(Bα)+4α of the stopped source bound is at most the chain level. -/
theorem chainThreshold_le {H v : ℝ} (hH : 0 ≤ H) (hv : 0 ≤ v) (n d l : ℕ) :
    let a := chainAlpha d l v
    let B := (1+2/(n+1:ℝ)*2)^(NestedSampling.completed n H) *
      (2 * population n * chainS d l + a)
    2 * Real.sqrt (B*a) + 4*a ≤ chainLevel n d l H v := by
  intro a B
  have hN0 : (0:ℝ) ≤ population n := by unfold population; positivity
  have hr : (3/4:ℝ)^l ≤ ((7/8:ℝ)^l)^2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) l
  have h := chainThreshold_scalar
    (F := (1+2/(n+1:ℝ)*2)^(NestedSampling.completed n H)) (E := Real.exp (8*H))
    (N := population n) (s := Real.sqrt (population n)) (D := (d+1:ℝ)) (m := (l+1:ℝ))
    (w := 1+v) (q := (7/8:ℝ)^l) (r := (3/4:ℝ)^l)
    (by positivity) (sectionBudget_factor_le hH n)
    (Real.one_le_exp (by positivity)) (Real.sqrt_nonneg _) (Real.sq_sqrt hN0)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    (by linarith) (by positivity) (by positivity) hr
  exact h

/-- The squared budget at the next level dominates the dyadic second moment 2d·2^(-l). -/
theorem chainS_sq (d l : ℕ) : 2 * d * (1/2:ℝ)^l ≤ chainS d (l+1) ^ 2 := by
  have h1 : (1/2:ℝ)^l ≤ (9/16:ℝ)^l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
  have h2 : ((3/4:ℝ)^l)^2 = (9/16:ℝ)^l := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h3 : chainS d (l+1) ^ 2 = 9/4 * (d+1:ℝ)^2 * (9/16:ℝ)^l := by
    rw [← h2]
    unfold chainS
    ring
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : 2 * (d:ℝ) ≤ 9/4 * (d+1:ℝ)^2 := by nlinarith [sq_nonneg ((d:ℝ)-1)]
  rw [h3]
  exact mul_le_mul h4 h1 (by positivity) (by positivity)

/-- The exponent covers the logarithm of the number of pairs at level l with excess v+d+l+1. -/
theorem chainAlpha_le_card {v : ℝ} (hv : 0 ≤ v) (d l : ℕ) :
    Real.log (2 * ((2:ℝ)^l+1)^d) + (v+d+l+1) ≤ chainAlpha d l v := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have h20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hp : (0:ℝ) < 2^l + 1 := by positivity
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hlog : Real.log ((2:ℝ)^l+1) ≤ (l+1:ℝ) := by
    have h : (2:ℝ)^l + 1 ≤ 2^(l+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := l)]
    calc
      _ ≤ Real.log ((2:ℝ)^(l+1)) := Real.log_le_log hp h
      _ = ((l+1:ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (l+1:ℝ) := by
        push_cast
        nlinarith
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hdl := mul_le_mul_of_nonneg_left hlog hd
  unfold chainAlpha
  nlinarith [mul_nonneg hd hl, mul_nonneg (mul_nonneg hd hl) hv, mul_nonneg hd hv,
    mul_nonneg hl hv]

end ParticleReview.Growing
