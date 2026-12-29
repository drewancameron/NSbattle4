module

public import ParticleRawAgreement
import all ParticleRawAgreement
public import ParticleAdaptiveObservations

/-! # Transfer of uniform comparisons to the actual survivor fits

The reference and the raw trajectory agree through the fractional birth
off the clip activation event. On that event only the raw error has to
be bounded. A fourth moment of the physical coordinates suffices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

/-- The reference error remains in the second moment. No moment rate on
the agreement event, nor any conditioning of the raw row, is needed. -/
theorem raw_uniform_comparison (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (E : (S : AdaptiveRule M) → (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ)
    (hm : ∀ n, Measurable (supError H (E A n)))
    (hr : ∀ {c C : ℝ}, 0 < c → c ≤ C → ∀ S : AdaptiveRule M,
      S = clippedRule M c C κ ∨ S = oracleRule M c C κ → UniformRowL2 M H (E S))
    (he : ∀ (S : AdaptiveRule M) n ω, A.PrefixAgreement S ω (completed n H) →
      ∀ t : ClockInterval H, E A n ω t = E S n ω t)
    (F : Fin a → PhysicalTest d) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ n ω (t : ClockInterval H),
      |E A n ω t| ≤ D * (‖A.physicalValue F n ω t‖ + 1)) :
    UniformRowL2 M H (E A) := by
  obtain ⟨c,C,band⟩ := rawBand_exists M hκ H
  obtain ⟨S,hS,agree⟩ := band.reference hH hA
  have ref := hr band.pos band.lt.le S hS
  let X := fun n ω => pathSup H (A.physicalValue F n ω)
  let B := clipActivation M c C κ H
  let Y := fun n => X n + (fun _ => (1:ℝ))
  let Z := fun n => (B n).indicator (Y n)
  have hB : ∀ n, MeasurableSet (B n) := measurableSet_clipActivation M c C κ H
  have hY (n) : Measurable (Y n) := (A.measurable_physical_pathSup F hH n).add measurable_const
  obtain ⟨U,hU⟩ := (raw_moments_both M hκ hH hA).physical F (2*2) (by decide)
  have hy (n) : MemLp (Y n) (↑(2*2:ℕ)) (runLaw M.toSamplerData n) ∧
      lpNorm (Y n) (↑(2*2:ℕ)) (runLaw M.toSamplerData n) ≤ U + 1 := by
    refine ⟨(hU n).1.add (memLp_const _), (lpNorm_add_le (hU n).1 (by norm_num)).trans ?_⟩
    exact add_le_add (hU n).2.1 (by simp)
  have hz : RowL2 M Z := by
    have h := RawBand.gap_of_agreement (M := M) (X := Y) (Y := Y) (Z := Z)
      (by decide : 0 < 2) (fun n => (hY n).indicator (hB n)) hB (band.activation_tendsto hH)
      (fun n ω h => indicator_of_notMem h _) (fun n ω => by
        by_cases h : ω ∈ B n <;> simp [Z,h]) hy hy
    simpa only [RowL2, Nat.cast_ofNat] using h
  have hd (n) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
      |E A n ω t| ≤ D * Y n ω :=
    (hb n ω t).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (le_ciSup ((A.finiteJumpExpansion_physical F hH n).bounded ω) t) 1) hD)
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  refine ⟨fun n ω => ⟨_,forall_mem_range.mpr (hd n ω)⟩,
    (ref.2.add (hz.const_mul D)).of_dom (fun n => (hm n).aestronglyMeasurable) ?_⟩
  intro n ω
  have hs : 0 ≤ supError H (E S n) ω :=
    Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  rw [abs_of_nonneg (show 0 ≤ supError H (E A n) ω from
    Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
  by_cases h : ω ∈ B n
  · rw [show Z n ω = Y n ω from indicator_of_mem h _]
    exact (ciSup_le (hd n ω)).trans (le_add_of_nonneg_left hs)
  · rw [show Z n ω = 0 from indicator_of_notMem h _, mul_zero,add_zero]
    exact le_of_eq (iSup_congr fun t : ClockInterval H =>
      congrArg (fun x : ℝ => |x|) (he S n ω (agree n ω h) t))

end ParticleReview
