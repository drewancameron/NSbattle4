module

public import ParticleBandHighInput
public import ParticleLateCriticalRegion
import all ParticleLateCriticalRegion

/-! # Twelfth-power exception bound for two late windows

The positive total at the intermediate index controls every earlier
live fraction in the strict cut. Two additional rank tests localize the
maximum at the beginning and end of the middle window. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n i j k : ℕ}
    {a η A D : ℝ}

private theorem upper (h : TotalControl S n A) (hη : 0 < η) (ha : a ∈ Icc (0:ℝ) 1)
    (hv : remainingWeight n i + η ≤ a) :
    (runLaw M.toSamplerData n).real {ω | a < S.currentMass n ω i} ≤ (A / η)^12 := by
  refine (measureReal_mono ?_).trans ((h.rank ha (i+1)).tail hη)
  intro ω hω
  change a < S.currentMass n ω i at hω
  change η ≤ |gridTotal S (rankMark M a) n ω (i+1) - a|
  apply le_trans _ (neg_le_abs _)
  linarith only [hv,rankMark_before S hω.le (Nat.lt_succ_self i),
    Small.weight_anti n (Nat.le_succ i)]

theorem region_exists (h : TotalControl S n (A / Real.sqrt (population n)))
    (hη : 0 < η) (he : 2*η ≤ 1) (hj : remainingWeight n j + η ≤ r 1)
    (hk : η < remainingWeight n k) (hk' : remainingWeight n (k+1) ≤ η)
    (hD : Cap (runLaw M.toSamplerData n) (fun ω => gridTotal S (rankMark M a) n ω k)
      (D * (a + 1 / population n))) :
    ∃ E, (runLaw M.toSamplerData n).real Eᶜ ≤
      (D * (a + 1 / population n) / η^2)^12 + 2 * (A / Real.sqrt (population n) / η)^12 ∧
      Small.Region S n j k a η E := by
  let F := {ω | η^2 ≤ gridTotal S (rankMark M a) n ω k}
  let G := {ω | r 1 < S.currentMass n ω j}
  let H := {ω | 2*η < S.currentMass n ω (k+1)}
  have hf := hD.tail (by positivity : 0 < η^2)
  have hg := upper h hη ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by norm_num)⟩ hj
  have hh := upper h hη (a := 2*η) ⟨by positivity,he⟩ (i := k+1) (by linarith only [hk'])
  refine ⟨(F ∪ (G ∪ H))ᶜ,?_,?_⟩
  · rw [compl_compl,two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hf
      ((measureReal_union_le _ _).trans (add_le_add hg hh)))
  · refine ⟨fun ω hω => le_of_not_gt fun ht => hω (.inr (.inl ht)),?_,
      fun ω hω => le_of_not_gt fun ht => hω (.inr (.inr ht))⟩
    exact fun ω hω => Small.middle_bound hη (by linarith only [he,hη]) hk
      (lt_of_not_ge fun ht => hω (.inl ht))

end ParticleReview.Shrinking.High
