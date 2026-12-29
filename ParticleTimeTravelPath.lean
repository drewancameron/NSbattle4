module

public import ParticleTimeTravelStep
public import ParticleTimeSeparationNormalize

/-! # Separation along a single path through the closed live cuts

Start at the initial point of a backward trace and translate the minimizer
to the origin. Each epoch contributes one point and separation equal to its
goodness indicator times the common thickness. Its two adjacent steps can
each use the epoch travel bound.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ} (ω : Noise M.toSamplerData n)
  {l m : ℕ} {R u : ℝ} {G D : ℕ → ℝ}

def timeTravelPrepend {α : Type*} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => f i

def timeTravelGap (u : ℝ) (G : ℕ → ℝ) := timeTravelPrepend 0 (fun i => u*G i)

def timeTravelCost (R : ℝ) (D : ℕ → ℝ) (i : ℕ) : ℝ :=
  D i + timeTravelPrepend 0 D i + 4*R

private theorem travel_path_separated {z : Point d} (hz : M.V z = 0)
    {a : ℕ → Label n} {y : ℕ → Point d} (hu : 0 < u)
    (hp : ∀ i < m, TimeTravelPoint M ω l i R u (G i) (D i) (a i) (a (i+1)) (y i)) :
    TimeSeparation (m+1)
      (timeTravelPrepend (live M.toSamplerData n ω 0 (a 0) - z) (fun i => y i - z))
      (timeTravelGap u G) := by
  rintro (_|i) hi hpos
  · exact (lt_irrefl (0:ℝ) hpos).elim
  change 0 < u*G i at hpos
  have hg : 0 < G i := pos_of_mul_pos_right hpos hu.le
  have ht := (hp i (by omega)).2.2.2 hg
  obtain ⟨v,hv,hv'⟩ := time_travel_cut_direction M n ω (l*(i+1)) hpos ht
  refine ⟨v,hv,?_,?_⟩
  · change u * G i ≤ ⟪v,y i - z⟫
    rw [inner_sub_right]
    linarith only [hv' z (time_travel_origin M hz n ω (l*(i+1)))]
  · rintro (_|j) hij hj
    · omega
    have he : y j ∈ timeTravelCut M n ω (l*(i+1)) :=
      time_travel_nested M n ω (Nat.mul_le_mul_left l (show i+1 ≤ j by omega))
        (hp j (by omega)).1
    change ⟪v,y j - z⟫ ≤ ⟪v,y i - z⟫ - u * G i
    rw [inner_sub_right,inner_sub_right]
    linarith only [hv' (y j) he]

private theorem travel_path_cost {a : ℕ → Label n} {y : ℕ → Point d}
    (hR : 0 ≤ R)
    (hp : ∀ i < m, TimeTravelPoint M ω l i R u (G i) (D i) (a i) (a (i+1)) (y i))
    (z : Point d) :
    let x := timeTravelPrepend (live M.toSamplerData n ω 0 (a 0) - z) (fun i => y i - z)
    ∀ i, i+1 < m+1 → ‖x (i+1)-x i‖ ≤ timeTravelCost R D i := by
  intro x i hi
  have h := (hp i (by omega)).2.1
  cases i with
  | zero =>
    change ‖y 0 - z - (live M.toSamplerData n ω 0 (a 0) - z)‖ ≤ D 0 + 0 + 4*R
    rw [sub_sub_sub_cancel_right]
    rw [Nat.mul_zero] at h
    linarith only [h,hR]
  | succ i =>
    change ‖y (i+1) - z - (y i - z)‖ ≤ D (i+1) + D i + 4*R
    rw [sub_sub_sub_cancel_right]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (live M.toSamplerData n ω (l*(i+1)) (a (i+1))) _).trans ?_
    linarith only [h,(hp i (by omega)).2.2.1]

/-- Local witnesses can be selected simultaneously along a trace ending at
any given terminal label, without a condition on the other terminal labels. -/
theorem time_travel_path {z : Point d} (hz : M.V z = 0) (hR : 0 ≤ R) (hu : 0 < u)
    (hs : ∀ i < m, TimeTravelStep M ω l i R u (G i) (D i)) :
    ∃ x : ℕ → Point d,
      ‖x 0‖ ≤ timeEnergyMax M (fun y => ‖y‖) n ω 0 + ‖z‖ ∧
      TimeSeparation (m+1) x (timeTravelGap u G) ∧
      ∀ i, i+1 < m+1 → ‖x (i+1)-x i‖ ≤ timeTravelCost R D i := by
  obtain ⟨a,y,_,hp⟩ := time_travel_trace M ω hs 0
  refine ⟨_,?_,travel_path_separated M ω hz hu hp,travel_path_cost M ω hR hp z⟩
  exact (norm_sub_le ..).trans (add_le_add_left
    (le_timeEnergyMax M (fun y => ‖y‖) n ω 0 (a 0)) _)

end ParticleReview.Shrinking
