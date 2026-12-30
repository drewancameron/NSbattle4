module

public import ParticleSharedSlow
public import ParticleSharedFinite
public import ParticleSharedExamples

/-! # Stopped comparison with a subpolynomial overhead -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared
open Pool Growing Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {π : Measure X} [IsProbabilityMeasure π]

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- N^(d+1) with overhead exp((log N)^(3/4)), rounded down. -/
def subpowerPool (moments : Bool) (n : ℕ) : ℕ :=
  ⌊population n ^ (moments.toNat+1) *
    Real.exp (Real.sqrt (slowRoot n) * slowRoot n)⌋₊

theorem subpower_lower (moments : Bool) (A : ℝ) :
    ∀ᶠ n in atTop, population n ^ (moments.toNat+1) * Real.exp (A * slowRoot n)
      ≤ (subpowerPool moments n : ℝ) + 1 := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp slowRoot_tendsto).eventually
    (eventually_ge_atTop A)] with n hn
  have h : 0 ≤ population n := by unfold population; positivity
  refine le_trans ?_ (Nat.lt_floor_add_one _).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hn (slowRoot_nonneg n))) (by positivity)

/-- The same choice is eventually below each fixed extra power. -/
theorem subpower_upper (moments : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (subpowerPool moments n : ℝ) ≤
      population n ^ ((moments.toNat : ℝ) + 1 + ε) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp slowRoot_tendsto).eventually
    (eventually_ge_atTop (1/ε))] with n hn
  have h : 0 < population n := by unfold population; positivity
  have hs := slowRoot_nonneg n
  have he : Real.sqrt (slowRoot n) ≤ ε * slowRoot n := by
    have ht : 1 ≤ ε * Real.sqrt (slowRoot n) := (div_le_iff₀' hε).mp hn
    have hu := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (slowRoot n))
    rwa [one_mul,mul_assoc,Real.mul_self_sqrt hs] at hu
  rw [Real.rpow_add h,Real.rpow_add_one h.ne',Real.rpow_natCast,Real.rpow_def_of_pos h]
  refine (Nat.floor_le (by positivity : 0 ≤ population n ^ (moments.toNat+1) *
    Real.exp (Real.sqrt (slowRoot n) * slowRoot n))).trans ?_
  rw [pow_succ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← slowRoot_mul_self,mul_comm _ ε,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he hs

namespace Draws

variable [MeasurableEq X] (S : Draws D Q z ρ ν)

variable {η : Measure W} [IsProbabilityMeasure η] {p q H : ℝ}
    {moments : Bool} {m : ℕ → ℕ} [∀ w, NullSingletonClass ((Q w).map z)]

theorem horizon_slow (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hH : 0 ≤ H) (hm : ∀ A : ℝ, ∀ᶠ n in atTop, population n ^ (moments.toNat+1) *
      Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1) :
    Tendsto (fun n => population n ^ moments.toNat * S.failure π n (m n) (completed n H))
      atTop (𝓝 0) := by
  obtain ⟨a,b,hab,hl⟩ := slow_rate moments.toNat hH hm
  exact squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (S.bound h (hab n) n (m n) (completed n H))
      (by unfold population; positivity)) hl

theorem comparison_slow (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hm : ∀ A : ℝ, ∀ᶠ n in atTop, population n ^ (moments.toNat+1) *
      Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n)))
      z L (exactDraw S.d S.G) (fun n => auxiliary (m n) z S.d S.g) := by
  intro δ hδ
  refine compare_of_agree (μ := fun n => jointLaw ρ ν (m n))
    (ν := fun n => ρ.prod (blockLaw ν (m n))) (F := fun n => S.reference (m n))
    (G := fun n => S.finite (m n)) (P := fun n => auxiliary (m n) z S.d S.g)
    S.rank hL h0 hj (fun n => S.measurable_reference (m n)) (fun n => S.measurable_finite (m n))
    (fun n => measurable_auxiliary (m n) S.rank S.md S.mg)
    (fun n => S.exact_history π n (m n)) (fun n => S.pool_history π n (m n)) ?_ hδ
  intro b hb
  obtain ⟨t,stop,rest⟩ := hj.comparison hb
  exact agree_of_horizon (μ := fun n => jointLaw ρ ν (m n))
    (F := fun n => S.reference (m n)) (G := fun n => S.finite (m n))
    S.rank hL (fun n => S.exact_history π n (m n)) (rest (lt_add_one t)).1
    (S.horizon_slow h (stop.positive.trans (lt_add_one t)).le hm)

theorem tracks_slow (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hm : ∀ A : ℝ, ∀ᶠ n in atTop, population n ^ (moments.toNat+1) *
      Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1)
    {B b c r δ : ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) :
    S.Tracks moments π m L δ := by
  obtain ⟨H,hH,miss⟩ := S.miss_small π hL h0 hu hb hl hr hd hδ
  exact S.tracks (agree_of_horizon S.rank hL (fun n => S.exact_history π n (m n)) miss
    (S.horizon_slow h hH hm))

end Draws

namespace Square
open Pool.Square (rank measurable_rank)

theorem subpower (moments : Bool) {δ : ℝ} (hδ : 0 < δ) :
    implementation.Tracks moments prior (subpowerPool moments)
      (fun x => if rank x < 1/2 then 1 else 0) δ :=
  implementation.tracks_slow joint (subpower_lower moments)
    (Measurable.ite (measurableSet_lt measurable_rank measurable_const)
      measurable_const measurable_const)
    (fun x => by split <;> norm_num) (B := 1) (fun x => by split <;> norm_num)
    (b := 1) one_pos (fun x hx => by rw [ite_eq_left hx]) (by norm_num) average_half hδ

end Square
end ParticleReview.Shared
