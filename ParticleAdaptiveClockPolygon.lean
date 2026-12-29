module

public import ParticleAdaptiveMassPolygon
public import ParticleAdaptiveTaylor

/-! # Interpolation before and after taking the logarithm (G5.52)

Apply the tangent inequality for log at the fluid mass of one endpoint.
The Taylor error at that endpoint and the mass offset bound the entire
logarithmic change. Convex interpolation keeps each mass and each clock
between nearby values, even in the shortened last cell.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real
namespace ParticleReview

/-- Interpolate the physical mass before taking its negative logarithm,
or interpolate the negative logarithms of the physical masses. -/
inductive ClockInterpolation
  | massFirst
  | logFirst

namespace AdaptiveRule
variable {d : ℕ} {M : Model d} {H : ℝ} (S : AdaptiveRule M)

def interpolatedClock (order : ClockInterpolation) (h : CutoffKind) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  sqrt (population n) * ((match order with
    | .massFirst => -log (S.cutoffPolygon H n ω t h)
    | .logFirst => polygon H (n+2) (fun u j => -log (S.cutoffAt j n ω u)) t h) - t)

/-- Affine centring commutes with the actual polygon, including the partial
last cell and its assigned right endpoint. -/
theorem interpolatedClock_logFirst (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) :
    S.interpolatedClock .logFirst h H n ω t =
      polygon H (n+2) (fun u j => S.scaledLogClock j n ω u) t h := by
  by_cases hlast : H = 0 ∨ (t:ℝ) = H
  · simp only [interpolatedClock,polygon,ite_eq_left hlast,scaledLogClock]
  let N := population n
  let k := completed n t
  let a := (k:ℝ) / N
  let b := min H (((k:ℝ)+1) / N)
  have hN : 0 < N := by unfold N population; positivity
  have ha : a ≤ t := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le t.2.1))
  have hb : (t:ℝ) < b :=
    lt_min (lt_of_le_of_ne t.2.2 (fun h => hlast (.inr h)))
      ((lt_div_iff₀' hN).mpr (Nat.lt_floor_add_one (N*t)))
  let θ := ((t:ℝ) - a) / (b-a)
  have he : (t:ℝ) = (1-θ)*a + θ*b := by
    have hba : b-a ≠ 0 := (sub_pos.mpr (ha.trans_lt hb)).ne'
    unfold θ
    field_simp
    ring
  let f := fun s => -log (S.cutoffAt h n ω s)
  simp only [interpolatedClock,polygon,ite_eq_right hlast,
    show ((n+2 : ℕ):ℝ) = N by simp [N,population]]
  change sqrt N * ((1-θ)*f a + θ*f b - t) =
    (1-θ) * (sqrt N * (f a - a)) + θ * (sqrt N * (f b - b))
  linear_combination -sqrt N * he

private theorem log_change_le {x y t : ℝ} (hy : 0 < y) (A : ℝ) (hA : 0 ≤ A) :
    A * (log y - log x) ≤ |A * (-log x - t) + A * (x-r t) / r t| +
      exp t * (A * |y-x|) := by
  have hr : 0 < r t := exp_pos _
  have hl := log_le_sub_one_of_pos (div_pos hy hr)
  rw [log_div hy.ne' hr.ne', show log (r t) = -t by simp [r]] at hl
  calc
    _ = (A * (-log x - t) + A * (x-r t) / r t) +
        A * (log y - -t - (y / r t - 1)) + exp t * (A * (y-x)) := by
      rw [show exp t = (r t)⁻¹ by simp [r,exp_neg]]
      field_simp
      ring
    _ ≤ _ := add_le_add
      ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr hl))).trans
        (le_abs_self _))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hA) (exp_pos _).le)

private theorem log_polygon_near {n : ℕ} (w : ℝ → CutoffKind → ℝ)
    (h : CutoffKind) (t : ClockInterval H) {z C : ℝ}
    (hp : ∀ u : ClockInterval H, 0 < w u h)
    (hnear : ∀ u : ClockInterval H, dist u t ≤ 1 / ((n+2 : ℕ):ℝ) → |log (w u h) - z| ≤ C) :
    0 < polygon H (n+2) w t h ∧ |log (polygon H (n+2) w t h) - z| ≤ C := by
  let a := exp (z-C)
  let b := exp (z+C)
  have hdist : dist (polygon H (n+2) w t h) ((a+b)/2) ≤ (b-a)/2 := by
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    obtain ⟨hl,hr⟩ := abs_le.mp (hnear u hu)
    have h₁ : a ≤ w u h := (le_log_iff_exp_le (hp u)).mp (by linarith)
    have h₂ : w u h ≤ b := (log_le_iff_le_exp (hp u)).mp (by linarith)
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith
  rw [Real.dist_eq,abs_le] at hdist
  have h₁ : a ≤ polygon H (n+2) w t h := by linarith
  have h₂ : polygon H (n+2) w t h ≤ b := by linarith
  have hpos := (exp_pos _).trans_le h₁
  have hl := (le_log_iff_exp_le hpos).mpr h₁
  have hr := (log_le_iff_le_exp hpos).mpr h₂
  exact ⟨hpos,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- One almost sure event suffices for all times, cutoff conventions and
orders of interpolation. The terminal current mass is positive on this event. -/
theorem ae_interpolatedClock_le (E : S.Envelope H) (hH : 0 ≤ H) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ h (t : ClockInterval H),
      0 < S.cutoffPolygon H n ω t h ∧ ∀ order,
        |S.interpolatedClock order h H n ω t - S.scaledLogClock h n ω t| ≤
          S.clockTaylorBound n H ω + exp H * S.scaledCutoffOffsetSup n H ω := by
  filter_upwards [S.ae_currentMass_pos E n (completed n H) hH (Nat.floor_le_ceil _),
    S.ae_clockTaylor_le E hH n] with ω hpos hT h t
  let B := S.clockTaylorBound n H ω + exp H * S.scaledCutoffOffsetSup n H ω
  let A := sqrt (population n)
  have hA : 0 < A := by unfold A population; positivity
  let q := S.cutoffAt h n ω
  have hq (u : ClockInterval H) : q u = S.currentMass n ω (completed n u) ∨
      q u = S.revealedMass n ω (completed n u) := by
    cases h
    · exact .inl rfl
    · exact .inr rfl
  have hp (u : ClockInterval H) : 0 < q u :=
    hpos.trans_le (S.terminal_currentMass_le n ω u.2 (hq u))
  have hchange (u v : ClockInterval H) (hu : dist u v ≤ 1 / population n) :
      log (q u) - log (q v) ≤ B / A := by
    rw [le_div_iff₀' hA]
    exact (log_change_le (hp u) A hA.le).trans (add_le_add (hT _ v.2 _ (hq v))
      (mul_le_mul (exp_le_exp.mpr v.2.2) (S.cutoffAt_gap_le_offset h n ω u v hu)
        (mul_nonneg hA.le (abs_nonneg _)) (exp_pos _).le))
  have hnear (u : ClockInterval H) (hu : dist u t ≤ 1 / ((n+2 : ℕ):ℝ)) :
      |log (q u) - log (q t)| ≤ B / A := by
    have hd : dist u t ≤ 1 / population n := by simpa [population] using hu
    exact abs_sub_le_iff.mpr ⟨hchange u t hd, hchange t u (by rwa [dist_comm])⟩
  obtain ⟨h₁,h₂⟩ := log_polygon_near (n := n) (fun u j => S.cutoffAt j n ω u) h t hp hnear
  refine ⟨h₁,fun order => ?_⟩
  unfold interpolatedClock scaledLogClock
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos hA,← le_div_iff₀' hA]
  cases order with
  | massFirst =>
    rw [neg_sub_neg,abs_sub_comm]
    exact h₂
  | logFirst =>
    rw [← Real.dist_eq]
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    rw [Real.dist_eq,neg_sub_neg,abs_sub_comm]
    exact hnear u hu

end AdaptiveRule
end ParticleReview
