module

public import ParticleMirrorClear
public import ParticleMirrorPopulation
public import ParticleSuccess

/-! # Uncapped strict clearance for one mirror attempt

The count uses ranks at indices 0 through N²−1. On the full-measure event of mirror
clearance at one half this returns the uncapped first passage index
simultaneously for all levels up to log 2. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview
variable {d : ℕ} (M : Model d) {b : ℝ}

def mirrorHit (b : ℝ) (n : ℕ) := hit (mirrorSchedule M) (population n) b n
def mirrorHitTime (b : ℝ) (n : ℕ) := hitTime (mirrorSchedule M) (population n) b n
def mirrorSurvival (b : ℝ) (n : ℕ) := survival (mirrorSchedule M) (population n) b n

theorem completed_population (n : ℕ) : completed n (population n) = (n+2)^2 := by
  have hN : 0 < population n := by unfold population; positivity
  have he : (((n+2)^2:ℕ):ℝ) / population n = population n := by
    rw [div_eq_iff hN.ne']
    unfold population
    push_cast
    ring
  exact (congrArg (completed n) he.symm).trans (completed_grid n ((n+2)^2))

theorem mirrorHit_le (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    mirrorHit M b n ω ≤ (n+2)^2 :=
  (hit_le _ _ _ _ _).trans_eq (completed_population n)

/-- The comparison uses every completed index, including zero and N². -/
theorem mirrorHit_first (hT : M.T = 1) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ b ≤ log 2, ∀ j : ℕ,
      j < mirrorHit M b n ω ↔ r b ≤ (mirrorSchedule M).currentMass n ω j := by
  filter_upwards [mirror_clearance M hT n] with ω hω
  intro b hb j
  have hr : 1/2 ≤ r b := by
    rw [r,exp_neg,one_div]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr hb).trans_eq (exp_log (by norm_num)))
  rw [mirrorHit,lt_hit_iff,completed_population]
  refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
  exact lt_of_not_ge fun h => (hω.trans_le hr).not_ge
    (hj.trans ((mirrorSchedule M).antitone_currentMass n ω h))

theorem mirrorHit_strict (hT : M.T = 1) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ b ≤ log 2,
      (mirrorSchedule M).currentMass n ω (mirrorHit M b n ω) < r b ∧
      ∀ j < mirrorHit M b n ω, r b ≤ (mirrorSchedule M).currentMass n ω j := by
  filter_upwards [mirrorHit_first M hT n] with ω hω
  exact fun b hb => ⟨not_le.mp (mt (hω b hb _).mpr (lt_irrefl _)),
    fun j hj => (hω b hb j).mp hj⟩

theorem mirrorHit_eq_fixed (b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (h : (mirrorSchedule M).currentMass n ω (completed n 2) < r b) :
    mirrorHit M b n ω = hit (mirrorSchedule M) 2 b n ω := by
  let S := mirrorSchedule M
  have hl : completed n 2 ≤ completed n (population n) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left
      (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]) (by unfold population; positivity))
  apply le_antisymm
  · apply le_of_not_gt
    intro hh
    exact ((hit_success_iff S 2 b n ω).mpr h).not_ge
      ((lt_hit_iff S _ b n ω _).mp hh).2
  · apply le_of_not_gt
    intro hh
    obtain ⟨hk,hq⟩ := (lt_hit_iff S 2 b n ω _).mp hh
    exact (lt_irrefl (mirrorHit M b n ω))
      ((lt_hit_iff S _ b n ω _).mpr ⟨hk.trans_le hl,hq⟩)

end ParticleReview
