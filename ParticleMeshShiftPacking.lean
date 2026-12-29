module

public import Challenge
public import ParticleMeshShiftTent
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Choose

/-! # Atomlessness from packing finitely many coupled shifts

Each shifted statistic has the same limiting test integrals after the
two successive limits. On one row the coupled shifts are separated
outside a small event. A single tent bounds the mass of any proposed
atom through both limits without a joint distributional limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {Q : Measure ℝ} [IsProbabilityMeasure Q]
  (X : ℝ → ℕ → ∀ n, Noise M.toSamplerData n → ℝ)
  (hX : ∀ l j n, Measurable (X l j n))
  (hlaw : ∀ l : ℝ, 0 ≤ l → ∀ f : ℝ →ᵇ ℝ, ∃ b : ℕ → ℝ,
    (∀ j, Tendsto (fun n => ∫ ω, f (X l j n ω) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (b j))) ∧ Tendsto b atTop (𝓝 (∫ y, f y ∂Q)))

include hX hlaw

/-- First let n grow at fixed j, then let j grow. Both limits use
one fixed spacing, one fixed separation and one fixed test. -/
theorem mesh_shift_pack {m : ℕ} {h δ ε : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hsep : ∀ᶠ j in atTop, ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | ¬ ∀ a b : Fin m, a < b →
        δ ≤ X (a.val * h) j n ω - X (b.val * h) j n ω} ≤ ε) (x : ℝ) :
    (m:ℝ) * Q.real {x} ≤ 1 + ε * m := by
  let f := meshShiftTent x hδ
  choose b hn hj using fun i : Fin m =>
    hlaw (i.val * h) (mul_nonneg (Nat.cast_nonneg _) hh.le) f
  have hlim : Tendsto (fun j => ∑ i, b i j) atTop (𝓝 (m * ∫ y, f y ∂Q)) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      tendsto_finsetSum Finset.univ (fun i _ => hj i)
  refine (mul_le_mul_of_nonneg_left (mesh_shift_tent_atom Q x hδ)
    (Nat.cast_nonneg m)).trans (le_of_tendsto hlim ?_)
  filter_upwards [hsep] with j hsep'
  refine le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => hn i j)) ?_
  filter_upwards [hsep'] with n he
  exact mesh_shift_tent_bound (runLaw M.toSamplerData n) x hδ
    (fun i : Fin m => X (i.val * h) j n) (fun _ => hX _ _ _) he

/-- Arbitrarily many separated shifts with the same iterated marginal
limit exclude every atom. The spacing and the separation are allowed to
depend on both the number of shifts and the exceptional probability. -/
theorem mesh_shift_atomless
    (hsep : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ h δ : ℝ, 0 < h ∧ 0 < δ ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
        {ω | ¬ ∀ a b : Fin m, a < b →
          δ ≤ X (a.val * h) j n ω - X (b.val * h) j n ω} ≤ ε) :
    NullSingletonClass Q := by
  refine ⟨fun x => (measureReal_eq_zero_iff (measure_ne_top Q {x})).mp ?_⟩
  refine le_antisymm (le_of_not_gt fun hx => ?_) measureReal_nonneg
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (Q.real {x} / 2))
  obtain ⟨h,δ,hh,hδ,hs⟩ := hsep m _ (half_pos hx)
  have hp := mesh_shift_pack M X hX hlaw hh hδ hs x
  linarith only [hp,(div_lt_iff₀ (half_pos hx)).mp hm]

end ParticleReview.Shrinking
