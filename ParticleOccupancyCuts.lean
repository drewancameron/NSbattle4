module

public import ParticleOccupancyStopScale
public import ParticleModerateModeWindow

/-! # Strict rank cuts on the occupancy scale

For a fixed `a > 0` the strict cut has prior rank below
`a / (N * R_N)`, where `N = population n` and `R_N = occupancyScale n (δ n)`.
A deterministic Borel set splits the cut into the part inside the set and
the part outside it.  Eventually in `n` the cut has prior mass exactly
`a / (N * R_N)`, so the two scaled volumes add to `a`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

variable {d : ℕ}

/-- Strict rank cut of mass `a / (N * R_N)`. -/
def occupancyCut (M : Model d) (δ : ℕ → ℝ) (a : ℝ) (n : ℕ) : Set (Point d) :=
  {x | M.mass x < a / (population n * occupancyScale n (δ n))}

/-- The part of the scaled strict cut inside the moving set. -/
def occupancyInside (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d)) (a : ℝ) (n : ℕ) :
    Set (Point d) :=
  D n ∩ occupancyCut M δ a n

/-- The part of the scaled strict cut missing from the moving set. -/
def occupancyOutside (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d)) (a : ℝ) (n : ℕ) :
    Set (Point d) :=
  occupancyCut M δ a n \ D n

/-- Criterion (1) of the occupancy review, required at every fixed positive `a`. -/
def OccupancyCondition (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d)) : Prop :=
  ∀ a : ℝ, 0 < a →
    Tendsto (fun n => population n * occupancyScale n (δ n) *
      M.prior.real (occupancyOutside M δ D a n) *
      exp (-(population n * M.prior.real (occupancyInside M δ D a n) * log (1 / δ n))))
      atTop (𝓝 0)

theorem occupancyNorm_pos (n : ℕ) (δ : ℝ) : 0 < population n * occupancyScale n δ :=
  mul_pos (by unfold population; positivity) (occupancyScale_pos n δ)

theorem population_le_occupancyNorm (n : ℕ) (δ : ℝ) :
    population n ≤ population n * occupancyScale n δ :=
  le_mul_of_one_le_right (by unfold population; positivity) (one_le_occupancyScale n δ)

theorem measurable_occupancyCut (M : Model d) (δ : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    MeasurableSet (occupancyCut M δ a n) :=
  measurableSet_lt M.measurable_mass measurable_const

theorem measurable_occupancyInside (M : Model d) (δ : ℕ → ℝ) {D : ℕ → Set (Point d)}
    (hD : ∀ n, MeasurableSet (D n)) (a : ℝ) (n : ℕ) :
    MeasurableSet (occupancyInside M δ D a n) :=
  (hD n).inter (measurable_occupancyCut M δ a n)

theorem measurable_occupancyOutside (M : Model d) (δ : ℕ → ℝ) {D : ℕ → Set (Point d)}
    (hD : ∀ n, MeasurableSet (D n)) (a : ℝ) (n : ℕ) :
    MeasurableSet (occupancyOutside M δ D a n) :=
  (measurable_occupancyCut M δ a n).diff (hD n)

theorem occupancyInside_subset (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d)) (a : ℝ)
    (n : ℕ) : occupancyInside M δ D a n ⊆ D n :=
  inter_subset_left

theorem occupancyInside_subset_cut (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d)) (a : ℝ)
    (n : ℕ) : occupancyInside M δ D a n ⊆ occupancyCut M δ a n :=
  inter_subset_right

theorem occupancyOutside_subset_cut (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d)) (a : ℝ)
    (n : ℕ) : occupancyOutside M δ D a n ⊆ occupancyCut M δ a n :=
  sdiff_subset

theorem occupancyInside_disjoint_outside (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d))
    (a : ℝ) (n : ℕ) : Disjoint (occupancyInside M δ D a n) (occupancyOutside M δ D a n) :=
  disjoint_left.mpr fun _ hx hy => hy.2 hx.1

theorem occupancyInside_union_outside (M : Model d) (δ : ℕ → ℝ) (D : ℕ → Set (Point d))
    (a : ℝ) (n : ℕ) :
    occupancyInside M δ D a n ∪ occupancyOutside M δ D a n = occupancyCut M δ a n := by
  rw [occupancyInside, occupancyOutside, inter_comm, inter_union_sdiff]

/-- The cut mass is monotone in the scaled level. -/
theorem occupancyCut_mono (M : Model d) (δ : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    occupancyCut M δ a n ⊆ occupancyCut M δ b n := fun _ hx =>
  lt_of_lt_of_le hx (div_le_div_of_nonneg_right hab (occupancyNorm_pos n (δ n)).le)

/-- Eventually the scaled strict cut is below rank exp(-1), has its nominal prior
mass, and the scaled volumes inside and outside a Borel set add to `a`. -/
theorem occupancy_volume (M : Model d) (δ : ℕ → ℝ) {D : ℕ → Set (Point d)}
    (hD : ∀ n, MeasurableSet (D n)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, a / (population n * occupancyScale n (δ n)) < r 1 ∧
      M.prior.real (occupancyCut M δ a n) = a / (population n * occupancyScale n (δ n)) ∧
      population n * occupancyScale n (δ n) * M.prior.real (occupancyInside M δ D a n) +
        population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n)
        = a := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(hN.const_div_atTop a).eventually_lt_const
    (show (0:ℝ) < r 1 from exp_pos _)] with n hn
  have hs := occupancyNorm_pos n (δ n)
  have h1 : a / (population n * occupancyScale n (δ n)) < r 1 :=
    (div_le_div_of_nonneg_left ha.le (by unfold population; positivity)
      (population_le_occupancyNorm n (δ n))).trans_lt hn
  have hr : r 1 ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hcut : M.prior.real (occupancyCut M δ a n) =
      a / (population n * occupancyScale n (δ n)) :=
    prior_mass_cut M ⟨(div_pos ha hs).le, h1.le.trans hr⟩
  refine ⟨h1, hcut, ?_⟩
  rw [← mul_add, occupancyInside, occupancyOutside, inter_comm,
    measureReal_inter_add_sdiff (hD n), hcut]
  exact mul_div_cancel₀ a hs.ne'

end ParticleReview.Shrinking
