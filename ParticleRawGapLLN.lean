module

public import ParticleRawObservationMoments
public import ParticleFamilyTransfer
import EvidenceInference

/-! # Uniform convergence of the exact adaptive stopping gap

Use the dead and remaining coordinates of the same vector, at the
same completed event. The estimate is uniform over the closed horizon,
even when its last cell ends between two consecutive events.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {κ H : ℝ}

namespace AdaptiveRule
variable (A : AdaptiveRule M)

/-- The whole gap error tends to zero in the row L² norm of its supremum. -/
theorem gap_uniformRowL2 (hH : 0 ≤ H) (hfloor : A.FloorMoments H) (δ : ℝ) :
    UniformRowL2 M H (fun n ω t =>
      (A.remainder n ω (completed n t) - δ * A.dead n ω (completed n t)) -
      (remainderCentre M t - δ * deadCentre M t)) := by
  let F := scalarEvidenceTests M
  let X := fun n ω => pathSup H (A.extended F n ω)
  let E := fun n ω t =>
    (A.remainder n ω (completed n t) - δ * A.dead n ω (completed n t)) -
    (remainderCentre M t - δ * deadCentre M t)
  let Y := fun n => (sqrt (population n))⁻¹ • X n
  obtain ⟨C,hC⟩ := A.extended_pathSup_moment_order F hH hfloor 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hC
  have hy : RowL2 M Y := by
    refine ⟨fun n => (hC n).1.const_smul _, squeeze_zero
      (g := fun n => C / sqrt (population n)) (fun _ => lpNorm_nonneg) ?_ ?_⟩
    · intro n
      unfold Y
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (hC n).2.1 (inv_nonneg.mpr (sqrt_nonneg _))).trans_eq
        (div_eq_inv_mul C _).symm
    · have hN : Tendsto population atTop atTop :=
        tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
      exact (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C
  have hj := A.finiteJumpExpansion_extended F hH
  have he (n ω t) : E n ω t = (sqrt (population n))⁻¹ *
      (A.extended F n ω t (.inr .remainder) - δ * A.extended F n ω t (.inr .dead)) := by
    have hn : 0 < population n := by unfold population; positivity
    simp only [E,extended]
    field_simp
    ring
  have hb (n ω) (t : ClockInterval H) : |E n ω t| ≤ (1+|δ|) * Y n ω := by
    have h (i) : |A.extended F n ω t i| ≤ X n ω :=
      (norm_le_pi_norm _ i).trans (le_ciSup ((hj n).bounded ω) t)
    rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) (inv_nonneg.mpr (sqrt_nonneg _))).trans
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add (h _) (mul_le_mul_of_nonneg_left
      (h _) (abs_nonneg _))) (inv_nonneg.mpr (sqrt_nonneg _))).trans_eq ?_
    simp only [Y,Pi.smul_apply,smul_eq_mul]
    ring
  have hm (n) : Measurable (supError H (E n)) := by
    let g := fun ω (s : ℝ) => E n ω (projIcc 0 H hH s)
    have hg : supError H (E n) = supError H g := by
      funext ω
      exact iSup_congr fun t => by simp only [g,projIcc_of_mem _ t.2]
    rw [hg]
    apply measurable_supError_of_right hH
    · intro t _
      simp only [g,he]
      have hx := (hj n).measurable_value (projIcc 0 H hH t)
      have hx' (i : Coord 0 2 ⊕ EvidencePart) := (measurable_pi_apply i).comp hx
      exact ((hx' (.inr .remainder)).sub ((hx' (.inr .dead)).const_mul δ)).const_mul _
    · intro ω t _
      simp only [g,he]
      have hc := ((hj n).cadlag ω (projIcc 0 H hH t)).1.comp
        continuous_projIcc.continuousWithinAt (fun _ h => monotone_projIcc hH h)
      exact continuousWithinAt_const.mul ((continuousWithinAt_pi.mp hc (.inr .remainder)).sub
        ((continuousWithinAt_const (b := δ)).mul (continuousWithinAt_pi.mp hc (.inr .dead))))
    · exact fun ω => ⟨_,fun s _ => hb n ω (projIcc 0 H hH s)⟩
  refine ⟨fun n ω => ⟨_,forall_mem_range.mpr (hb n ω)⟩,
    (hy.const_mul (1+|δ|)).of_dom (fun n => (hm n).aestronglyMeasurable) ?_⟩
  intro n ω
  have h0 : 0 ≤ supError H (E n) ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
  exact (abs_of_nonneg h0).trans_le (ciSup_le (hb n ω))

/-- Outer probability of any gap error on the closed time interval. -/
theorem gap_lln (hH : 0 ≤ H) (hfloor : A.FloorMoments H) (δ ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ |(A.remainder n ω (completed n t) - δ * A.dead n ω (completed n t)) -
        (remainderCentre M t - δ * deadCentre M t)|}) atTop (𝓝 0) := by
  have h := A.gap_uniformRowL2 hH hfloor δ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2.prob ε hε)
    (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨t,ht⟩
  exact (ht.trans (le_ciSup (h.1 n ω) t)).trans (le_abs_self _)

end AdaptiveRule

/-- Uniform gap LLN for both raw rules, with the actual strict stopping statistic. -/
theorem raw_gap_lln (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H) {A : AdaptiveRule M}
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) (δ ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ |(A.remainder n ω (completed n t) - δ * A.dead n ω (completed n t)) -
        (remainderCentre M t - δ * deadCentre M t)|}) atTop (𝓝 0) :=
  A.gap_lln hH (raw_moments_both M hκ hH hA) δ ε hε

end ParticleReview
