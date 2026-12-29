module

public import ParticleRawObservationJumps
public import ParticleRawEvidenceProjection
public import ExtendedEvidencePathLimit

/-! # Joint extended evidence on the adaptive path -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} {H : ℝ} {M : Model d} {κ : ℝ} (S : AdaptiveRule M)

/-- The sole grid weight discrepancy in the remainder is at most 1/√N.
The dead part is the physical total minus that same completed remainder. -/
theorem raw_extended_error_bound (F : Tests M m l)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H)
    (x : LimitPaths H (Coord m l)) {E : ℝ} (h : ‖S.scaled F n ω t - x t‖ ≤ E) :
    ‖S.extended F n ω t - extendedEvidencePath M F x t‖ ≤
      2*E + 1/sqrt (population n) := by
  let Y := S.scaled F n ω t
  let R := S.extended F n ω t (.inr .remainder)
  let j : Coord m l := Coord.live F.likelihoodIndex
  let D := 1/sqrt (population n)
  have hE := (norm_nonneg _).trans h
  have hD : 0 ≤ D := by unfold D; positivity
  have hc (c) : |Y c - x t c| ≤ E := (norm_le_pi_norm (Y-x t) c).trans h
  have hr : |r t| ≤ 1 := by
    rw [abs_of_pos (show 0 < r t from exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)
  have hrem : |R-r t*x t j| ≤ D+E := by
    obtain ⟨hlo,hhi⟩ := S.remainder_projection_bounds F n ω t.2.1
    apply (abs_sub_le _ (r t*Y j) _).trans
    refine add_le_add ((abs_of_nonneg hlo).le.trans hhi) ?_
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (hc j)
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 2*E+D by positivity)).mpr
  rintro (c | (_ | _ | _))
  · exact (hc c).trans (by linarith)
  · change |S.extended F n ω t (.inr .dead) - (x t .evidence - r t*x t j)| ≤ _
    rw [S.dead_fluctuation_eq_total_sub_remainder,sub_sub_sub_comm]
    exact (abs_sub ..).trans ((add_le_add (hc .evidence) hrem).trans_eq (by dsimp [D]; ring))
  · exact hrem.trans (by linarith)
  · exact (hc .evidence).trans (by linarith)

/-- The extended J₁ statement of the challenge on the same limiting law ν.
One finite-vector path contains all original slots and the three evidence parts. -/
theorem raw_extended_j1Weak (F : Tests M m l) (hH : 0 ≤ H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l)))
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖S.scaled F n ω t - X n ω t‖ ≤ E n ω) :
    J1Weak H (runLaw M.toSamplerData) ν.toMeasure (S.extended F) (withEvidenceLimit M F) := by
  let g := extendedEvidencePath (H := H) M F
  let A (n : ℕ) := 1/sqrt (population n)
  let B (n : ℕ) := (2:ℝ) • E n + fun _ => A n
  have hb (n) : MemLp (B n) 2 (runLaw M.toSamplerData n) := ((hiE n).const_smul _).add (memLp_const _)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hA : Tendsto A atTop (𝓝 0) := Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hB : Tendsto (fun n => lpNorm (B n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
    have hl := (htE.const_mul 2).add hA
    simp only [mul_zero,add_zero] at hl
    apply squeeze_zero (fun _ => lpNorm_nonneg) _ hl
    intro n
    refine (lpNorm_add_le ((hiE n).const_smul (2:ℝ)) (by norm_num)).trans ?_
    exact le_of_eq (by simp [A,lpNorm_const_smul])
  refine ⟨S.extendedRawPath F hH, continuousDPath ∘ g, fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => extendedEvidencePath_apply M F w t),
    inferInstance,inferInstance,?_⟩
  exact tendstoInDistribution_DPath_of_uniform_L2
    (hX.continuous_comp (continuous_extendedEvidencePath M F))
    (S.measurable_extendedRawPath F hH) hb hB
    (fun n ω t => raw_extended_error_bound S F n ω t (X n ω) (hclose n ω t))

end ParticleReview
