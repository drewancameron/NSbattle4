module

public import EvidenceObservationPaths
public import EvidenceProjection
public import J1UniformTransfer

/-! # Joint vector J₁ transfer for the completed dead, remainder and total evidence -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- The extended continuous path uses the same total and live likelihood
coordinates as the full observation vector. -/
def extendedEvidencePath (M : Model d) (F : Tests M m l)
    (w : LimitPaths H (Coord m l)) : LimitPaths H (Coord m l ⊕ EvidencePart) where
  toFun t c := match c with
    | .inl j => w t j
    | .inr .dead => w t .evidence - r t * w t (.live F.likelihoodIndex)
    | .inr .remainder => r t * w t (.live F.likelihoodIndex)
    | .inr .total => w t .evidence
  continuous_toFun := by
    have hw (c : Coord m l) : Continuous (fun t => w t c) := (continuous_apply c).comp w.continuous
    have hr : Continuous (fun t : ClockInterval H => r t) :=
      (show Continuous r by unfold r; fun_prop).comp continuous_subtype_val
    apply continuous_pi
    rintro (c | (_ | _ | _))
    · exact hw c
    · exact (hw .evidence).sub (hr.mul (hw _))
    · exact hr.mul (hw _)
    · exact hw .evidence

theorem continuous_extendedEvidencePath (M : Model d) (F : Tests M m l) :
    Continuous (extendedEvidencePath (H := H) M F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let D := LimitPaths H (Coord m l) × ClockInterval H
  have hw (c : Coord m l) : Continuous (fun p : D => p.1 p.2 c) :=
    (continuous_apply c).comp (show Continuous (fun p : D => p.1 p.2) from continuous_eval)
  have hr : Continuous (fun p : D => r p.2) :=
    (show Continuous r by unfold r; fun_prop).comp (continuous_subtype_val.comp continuous_snd)
  apply continuous_pi
  rintro (c | (_ | _ | _))
  · exact hw c
  · exact (hw .evidence).sub (hr.mul (hw _))
  · exact hr.mul (hw _)
  · exact hw .evidence

theorem extendedEvidencePath_apply (M : Model d) (F : Tests M m l)
    (w : LimitPaths H (Coord m l)) (t : ClockInterval H) :
    extendedEvidencePath M F w t = withEvidenceLimit M F w t := by
  funext c
  rcases c with c | (_ | _ | _) <;>
    simp [extendedEvidencePath,withEvidenceLimit,pathValue,t.2]

/-- The sole grid weight discrepancy in the remainder is at most 1/√N.
The dead part is the physical total minus that same completed remainder. -/
theorem withEvidence_uniform_error_bound (M : Model d) (F : Tests M m l)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H)
    (x : LimitPaths H (Coord m l)) {E : ℝ} (h : ‖fluctuation M F n ω t - x t‖ ≤ E) :
    ‖withEvidence M F n ω t - extendedEvidencePath M F x t‖ ≤
      2*E + 1/sqrt (population n) := by
  let Y := fluctuation M F n ω t
  let R := withEvidence M F n ω t (.inr .remainder)
  let j : Coord m l := Coord.live F.likelihoodIndex
  let D := 1/sqrt (population n)
  have hE := (norm_nonneg _).trans h
  have hD : 0 ≤ D := by unfold D; positivity
  have hc (c) : |Y c - x t c| ≤ E := (norm_le_pi_norm (Y-x t) c).trans h
  have hr : |r t| ≤ 1 := by
    rw [abs_of_pos (show 0 < r t from exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)
  have hrem : |R-r t*x t j| ≤ D+E := by
    obtain ⟨hlo,hhi⟩ := remainder_projection_bounds M F n ω t.2.1
    apply (abs_sub_le _ (r t*Y j) _).trans
    refine add_le_add ((abs_of_nonneg hlo).le.trans hhi) ?_
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (hc j)
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 2*E+D by positivity)).mpr
  rintro (c | (_ | _ | _))
  · exact (hc c).trans (by linarith)
  · change |withEvidence M F n ω t (.inr .dead) - (x t .evidence - r t*x t j)| ≤ _
    rw [dead_fluctuation_eq_total_sub_remainder,sub_sub_sub_comm]
    exact (abs_sub ..).trans ((add_le_add (hc .evidence) hrem).trans_eq (by dsimp [D]; ring))
  · exact hrem.trans (by linarith)
  · exact (hc .evidence).trans (by linarith)

/-- The extended J₁ statement of the challenge on the same limiting law ν.
One finite-vector path contains all original slots and the three evidence parts. -/
theorem withEvidence_j1Weak_of_uniform_approximation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l)))
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖fluctuation M F n ω t - X n ω t‖ ≤ E n ω) :
    J1Weak H (runLaw M.toSamplerData) ν.toMeasure (withEvidence M F) (withEvidenceLimit M F) := by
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
  refine ⟨withEvidenceRawPath M F hH, continuousDPath ∘ g, fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => extendedEvidencePath_apply M F w t),
    inferInstance,inferInstance,?_⟩
  exact tendstoInDistribution_DPath_of_uniform_L2
    (hX.continuous_comp (continuous_extendedEvidencePath M F))
    (measurable_withEvidenceRawPath M F hH) hb hB
    (fun n ω t => withEvidence_uniform_error_bound M F n ω t (X n ω) (hclose n ω t))

end NestedSampling
