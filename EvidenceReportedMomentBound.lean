module

public import EvidenceRecordedLiveVariance
public import ObservationSupMoments
public import StoppingMeasurability

/-! # Moment control at the uncapped first strict hit

If the run is still active at a sufficiently late deterministic grid event,
its total there is at most half the population evidence. Thus the fluctuation
at that grid event controls the root-population error even at a much later hit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

private theorem remainder_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    liveRemainder M.toSamplerData n ω k ∈ Icc 0 (remainingWeight n k) := by
  have hb := abs_recordedLiveMean_le M n ω ((k : ℝ)/population n)
    (fun x => (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x))
  rw [completed_grid] at hb
  have hmean : 0 ≤ liveMean M.toSamplerData n ω k M.likelihood :=
    div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity)
  exact ⟨mul_nonneg (Real.exp_pos _).le hmean,
    mul_le_of_le_one_right (Real.exp_pos _).le ((le_abs_self _).trans hb)⟩

private theorem abs_total_sub_evidence_le_one (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) : |total M.toSamplerData n ω k - M.evidence| ≤ 1 := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hZ1 : M.evidence ≤ 1 := (integral_mono M.integrable_likelihood
    (integrable_const (1:ℝ)) M.likelihood_le_one).trans_eq (by simp)
  obtain ⟨hD, hD'⟩ := deadSum_bounds M n ω k
  obtain ⟨hR, hR'⟩ := remainder_bounds M n ω k
  unfold total
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem reported_error_domination (M : Model d) (F : Tests M m l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧ ∀ n (ω : Noise M.toSamplerData n),
      |Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence)| ≤
        C * supError H (fun ω t => fluctuation M F n ω t .evidence) ω := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hδ1 : 0 < 1+δ := by linarith
  have hsmall := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually_lt_const
    (show 0 < δ * (M.evidence / 2) / (1+δ) by positivity)
  obtain ⟨b, hb, hpos⟩ := (hsmall.and (eventually_ge_atTop (1:ℕ))).exists
  change Real.exp (-(b:ℝ)) < _ at hb
  have hb' := (lt_div_iff₀ hδ1).mp hb
  let C := max 1 (2 / M.evidence)
  have hc : 1 ≤ C := le_max_left ..
  refine ⟨b, C, Nat.cast_nonneg _, zero_le_one.trans hc, ?_⟩
  intro n ω
  let k := stopIndex M.toSamplerData n ω δ
  let J := (n+2)*b
  let U := supError b (fun ω t => fluctuation M F n ω t .evidence) ω
  have hN : 0 < population n := by unfold population; positivity
  have hsqrt := Real.sqrt_nonneg (population n)
  have hj : (J:ℝ)/population n = b := by
    dsimp [J, population]
    push_cast
    field_simp
  have hp (i : ℕ) (hi : i ≤ J) :
      |Real.sqrt (population n) * (total M.toSamplerData n ω i - M.evidence)| ≤ U := by
    let s : ClockInterval (b:ℝ) := ⟨(i:ℝ)/population n, by positivity,
      (div_le_div_of_nonneg_right (by exact_mod_cast hi) hN.le).trans hj.le⟩
    have hv : |fluctuation M F n ω s .evidence| ≤ U := by
      apply le_ciSup (f := fun t : ClockInterval (b:ℝ) => |fluctuation M F n ω t .evidence|) _ s
      refine ⟨Real.sqrt (population n), forall_mem_range.mpr fun t => ?_⟩
      change |Real.sqrt _ * (total _ _ _ _ - M.evidence)| ≤ _
      rw [abs_mul, abs_of_nonneg hsqrt]
      exact mul_le_of_le_one_right hsqrt (abs_total_sub_evidence_le_one ..)
    simpa only [fluctuation, observation, centre, s, completed_grid] using hv
  have hstop : stoppedTotal M hδ n ω = total M.toSamplerData n ω k :=
    Option.some.inj ((reportedEvidence_of_pos M hδ n ω).symm.trans
      (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω hδ)))
  rw [hstop]
  change _ ≤ C * U
  by_cases hk : k ≤ J
  · exact (hp k hk).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (hp k hk)) hc)
  have hj1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hg : δ * deadSum M.toSamplerData n ω J ≤ liveRemainder M.toSamplerData n ω J :=
    le_of_not_gt (fun hit => hk (stopIndex_le_of_hit _ _ _ _ hj1 hit))
  have hw : remainingWeight n J = Real.exp (-(b:ℝ)) := by
    change Real.exp (-(J:ℝ)/population n) = _
    rw [neg_div, hj]
  have hR := (remainder_bounds M n ω J).2
  rw [hw] at hR
  have hT : total M.toSamplerData n ω J ≤ M.evidence/2 := by
    unfold total
    nlinarith [mul_le_mul_of_nonneg_right hR hδ.le]
  have hhalf : M.evidence/2 ≤ |total M.toSamplerData n ω J - M.evidence| := by
    linarith [neg_le_abs (total M.toSamplerData n ω J - M.evidence)]
  have hunit : 1 ≤ C * |total M.toSamplerData n ω J - M.evidence| := by
    calc
      1 = 2 / M.evidence * (M.evidence / 2) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right ..) hhalf (by positivity) (zero_le_one.trans hc)
  have hend := hp J le_rfl
  rw [abs_mul, abs_of_nonneg hsqrt] at hend ⊢
  calc
    _ ≤ Real.sqrt (population n) := mul_le_of_le_one_right hsqrt (abs_total_sub_evidence_le_one ..)
    _ ≤ Real.sqrt (population n) * (C * |total _ _ _ J - M.evidence|) := le_mul_of_one_le_right hsqrt hunit
    _ = C * (Real.sqrt (population n) * |total _ _ _ J - M.evidence|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hend (zero_le_one.trans hc)

/-- On the original rows the fourth moments of the uncapped reported errors
are bounded uniformly after root-population scaling. -/
theorem stoppedEvidence_fourthMoment_bound (M : Model d) (F : Tests M m l)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ n, let X := fun ω => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence)
      MemLp X 4 (runLaw M.toSamplerData n) ∧ (∫ ω, X ω ^ 4 ∂runLaw M.toSamplerData n) ≤ B := by
  obtain ⟨H,C,hH,hC,hd⟩ := reported_error_domination M F hδ
  obtain ⟨D,hD⟩ := evidence_sup_moment_order M F hH 4 (by norm_num)
  refine ⟨(C*D)^4, ?_⟩
  intro n X
  obtain ⟨hm,hn⟩ := hD n
  have hX : MemLp X 4 (runLaw M.toSamplerData n) :=
    (hm.const_smul C).mono' ((measurable_stoppedTotal M hδ n).sub_const _ |>.const_mul _).aestronglyMeasurable
      (ae_of_all _ (hd n))
  have hnorm := (lpNorm_mono_real (hm.const_smul C) (f := X) (hd n)).trans_eq
    (lpNorm_const_smul ..)
  rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hC] at hnorm
  have hB := hnorm.trans (mul_le_mul_of_nonneg_left hn hC)
  have ha := integral_nonneg_pow_bound (p := 4) (by norm_num) (fun ω => norm_nonneg (X ω))
    hX.norm ((lpNorm_norm hX.aestronglyMeasurable _).le.trans hB)
  exact ⟨hX, by simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using ha.2⟩

end NestedSampling
