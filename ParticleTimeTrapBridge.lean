module

public import ParticleTimeTrapEvent
public import ParticleTimeTrapPath

/-! # A lower probability bound for a large physical delay

Combine the first exit estimate with the loss of early dead weight.
The first strict hit remains uncapped and uses the live mean after
the stopping replacement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A B : Set (Point d)} {r b L : ℝ}

theorem time_trap_probability (n m : ℕ) (hm : 0 < m)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) (hr : r ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b)
    (ha : ∀ x ∈ A, ∀ z ∈ A, r ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x)
    (hj : ∀ x ∈ A, ∀ z ∈ A, b ≤ replacementTest M (M.mass z) (B.indicator (fun _ => 1)) x)
    (hlo : ∀ x ∈ A, M.likelihood x ≤ exp (-(m:ℝ)))
    (hhi : ∀ x ∈ B, exp (-L) ≤ M.likelihood x) :
    (M.prior.real A)^(n+2) * m * r^(2*m) * b ≤
      (runLaw M.toSamplerData n).real {ω | 3*(m:ℝ) + m / population n - L -
        log (2*population n) ≤ firstHitTime M (exp (-3*(m:ℝ))) n ω} := by
  refine (time_trap_event M n m hA hB hd hr hb ha hj).trans (measureReal_mono ?_)
  rintro ω ⟨hl,j,hj',i,hi⟩
  exact time_trap_delay_of_live M ω hm hj' (fun k hk i => hlo _ (hl k hk i))
    ⟨i,hhi _ hi⟩

end ParticleReview.Shrinking
