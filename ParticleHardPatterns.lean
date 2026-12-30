module

public import ParticleHardRay
public import ParticleHardCut
public import ParticleHardPair
import all ParticleHardSeparation

/-! # Finitely many support patterns at one surviving seed

Fix the seed and the destination cut applied to the menu. Once the set
of nonzero coefficients is fixed, every open destination test has a
fixed positivity answer. Restricted to the curved band and away from
the seed, those answers determine the diagonal level of the hard filter.
A second independent survivor almost surely avoids all these levels. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Hard
open CurvedRidge

variable {ι : Type*} [Fintype ι] (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ))

/-- Possible diagonal levels when menu destinations must also belong
to S. The weights can depend on the seed and on both fitting labels. -/
def seedLevels (a : ℝ × ℝ) (S : Set (ℝ × ℝ)) : Set ℝ :=
  {c | ∃ p : Gate.Shape, 2 ≤ level p (1,1) ∧ level p (1,1) = c ∧
    ∃ w : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → a ∉ V →
      (0 < move p a V ↔ 0 < (∑ i, w i • K i a) (V ∩ S))}

variable {a : ℝ × ℝ}

private theorem seed_injection (ha : a ∈ core) (S : Set (ℝ × ℝ)) :
    ∃ A : seedLevels K a S → Set ι, Function.Injective A := by
  classical
  have h (c : seedLevels K a S) :
      ∃ (p : Gate.Shape) (w : ι → ℝ≥0∞), 2 ≤ level p (1,1) ∧ level p (1,1) = c.val ∧
        ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → a ∉ V →
          (0 < move p a V ↔ 0 < (∑ i, w i • K i a) (V ∩ S)) := by
    obtain ⟨p,hp,hc,w,hw⟩ := c.property
    exact ⟨p,w,hp,hc,hw⟩
  choose p w hp hc hw using h
  let A := fun c : seedLevels K a S => {i | w c i ≠ 0}
  refine ⟨A,?_⟩
  intro c d hcd
  apply Subtype.ext
  rw [← hc c,← hc d]
  refine ray_identifies ha (hp c) (hp d) ?_
  intro V hV hsub hn
  change 0 < move (p c) a V ↔ 0 < move (p d) a V
  rw [hw c V hV hsub hn,hw d V hV hsub hn,active,active]
  exact Iff.of_eq (congrArg (fun T : Set ι => ∃ i ∈ T, 0 < K i a (V ∩ S)) hcd)

theorem seedLevels_finite (ha : a ∈ core) (S : Set (ℝ × ℝ)) :
    (seedLevels K a S).Finite := by
  obtain ⟨A,hA⟩ := seed_injection K ha S
  exact finite_coe_iff.mp (Finite.of_injective A hA)

theorem seedLevels_bound (ha : a ∈ core) (S : Set (ℝ × ℝ)) :
    (seedLevels K a S).ncard ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨A,hA⟩ := seed_injection K ha S
  rw [Set.ncard_def,← Fintype.card_set,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective A hA

variable {τ : ℝ}

/-- Fix S before drawing the second label. There is no regularity
requirement on the weights selected after the draw. -/
theorem seed_avoids_set (ha : a ∈ core) (hτ : 0 < τ) (S : Set (ℝ × ℝ)) :
    ∀ᵐ b ∂prior, ¬ ∃ w : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ),
      IsOpen V → V ⊆ band (3/8) → a ∉ V →
        (0 < move (Gate.shape hτ (pair a b)) a V ↔ 0 < (∑ i, w i • K i a) (V ∩ S)) := by
  filter_upwards [pair_avoids a hτ (seedLevels_finite K ha S).countable] with b hb
  exact fun h => hb ⟨_,pair_lower a b hτ,rfl,h⟩

/-- Test the fixed strict band rank cut on the menu side. Exceptional
destinations under the prior might be charged by a menu kernel. -/
theorem seed_avoids (ha : a ∈ core) (hτ : 0 < τ) :
    ∀ᵐ b ∂prior, ¬ ∃ w : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ),
      IsOpen V → V ⊆ band (3/8) → a ∉ V →
        (0 < move (Gate.shape hτ (pair a b)) a V ↔
          0 < (∑ i, w i • K i a)
            (V ∩ {x | RandomRank.scoreRank prior score x < r (bandTime (3/8))})) :=
  seed_avoids_set K ha hτ _

end ParticleReview.Hard
