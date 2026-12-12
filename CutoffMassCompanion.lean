module

public import MovingCutMeasurability
public import HigherSpacingMoments
public import CutoffGridExpansion
public import AdaptiveWordModulus

/-! # Uniform current and revealed mass companions (G4.47) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

private def cutoffOne (_ : Fin 1) (_ : Point d) : ℝ := 1

private theorem currentMass_cell_error (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) :
    let N := population n
    let q := currentMass M n ω (completed n s)
    |sqrt N * (q-r s) + r s * centeredRecord M n ω s (cutTest M (r s) (fun _ => 1))| ≤
      wordRecordModulus M cutoffOne 1 n H (cutoffLocalizationRadius M n H ω) ω +
      gridTrimEnvelope M n H ω + (3+2*(1+H))/sqrt N := by
  intro N q
  let j := completed n s
  let u := (j:ℝ)/N
  let χ := fun a => cutTest M a (fun _ => 1)
  let X := fun t a => centeredRecord M n ω t (χ a)
  let E := gridTrimRemainder M n ω j (fun _ => 1)
  let W := wordRecordModulus M cutoffOne 1 n H (cutoffLocalizationRadius M n H ω) ω
  have hH := hs.1.trans hs.2
  have hN : 0 < N := by unfold N population; positivity
  have hw := sqrt_pos.mpr hN
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
  have hj : j ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hr : r u - r s ∈ Icc 0 (1/N) := by
    simpa only [remainingWeight,r,u,N,j,population,neg_div] using remainingWeight_sub_r_bounds n hs.1
  have hm (a) : Measurable (χ a) := measurable_const.indicator
    (measurableSet_lt M.measurable_mass measurable_const)
  have hb (a x) : |χ a x| ≤ 1 := by unfold χ cutTest; split <;> norm_num
  have hpair : |X u q - X u (r s)| ≤ W := by
    let a : Icc (0:ℝ) 1 := ⟨q,currentMass_bounds M n ω _⟩
    let b : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩
    let z : WordDifferenceIndex 1 1 0 (cutoffLocalizationRadius M n H ω) :=
      ⟨0,[],[(false,a,b)],by simp,by simp,by
        simpa [a,b,q] using abs_currentMass_sub_r_lt_cutoffLocalizationRadius M n ω hs⟩
    unfold X
    rw [← centeredRecord_sub_bounded M n ω hu (hm _) (hm _) (hb _) (hb _)]
    exact le_wordRecordModulus M (F := cutoffOne) (fun _ => measurable_const) (fun _ _ => abs_one.le)
      (ω := ω) (show u ∈ Icc 0 H from ⟨hu,hus.trans hs.2⟩) z
  have ht : |X s (r s) - X u (r s)| ≤ 2 / sqrt N := by
    have hsmall : sqrt N * (1*(s-u)) ≤ 1 / sqrt N := by
      rw [one_mul]
      apply (mul_le_mul_of_nonneg_left hmesh hw.le).trans_eq
      field_simp
      exact sq_sqrt hN.le
    unfold X
    rw [centeredRecord,centeredRecord,← mul_sub,abs_mul,abs_of_pos hw,sub_sub_sub_comm]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) hw.le).trans
    rw [mul_add,show 2/sqrt N = 1/sqrt N + 1/sqrt N by ring]
    exact add_le_add ((mul_le_mul_of_nonneg_left (abs_recordAt_sub_le M n ω hu hus (hb _))
      hw.le).trans hsmall) ((mul_le_mul_of_nonneg_left
        (abs_fluidRecordMean_time_sub_le M hu hus (hm _) (hb _)) hw.le).trans hsmall)
  have hd : |(r u-r s)*(sqrt N-X s (r s))| ≤ (1+2*(1+H))/sqrt N := by
    have hX := abs_centeredRecord_le M n ω hs.1 (hm (r s)) (hb _)
    rw [abs_mul,abs_of_nonneg hr.1]
    refine (mul_le_mul hr.2 ((abs_sub ..).trans (add_le_add le_rfl hX)) (abs_nonneg _)
      (by positivity)).trans ?_
    rw [abs_of_pos hw,mul_one]
    calc
      _ ≤ 1/N * (sqrt N + 2*sqrt N*(1+H)) := by gcongr; exact hs.2
      _ = _ := by field_simp; rw [sq_sqrt hN.le]
  have hE : |E| ≤ gridTrimEnvelope M n H ω := by
    simpa only [mul_one] using abs_gridTrimRemainder_le M n ω hj hH
      (g := fun _ => 1) (fun _ => abs_one.le)
  have hq : sqrt N * (q-r u) = (-X u q - E)*r u :=
    (div_eq_iff (show r u ≠ 0 from (exp_pos _).ne')).mp (grid_quantile_exact M n ω j)
  have hru : |r u| ≤ 1 := by rw [r,abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr hu
  change |sqrt N * (q-r s) + r s * X s (r s)| ≤ _
  rw [show sqrt N * (q-r s) + r s * X s (r s) =
      (X u (r s) - X u q - E + (X s (r s) - X u (r s))) * r u +
      (r u-r s)*(sqrt N-X s (r s)) by linear_combination hq]
  rw [abs_sub_comm] at hpair
  refine (abs_add_le ..).trans ((add_le_add ?_ hd).trans_eq
    (show (W + gridTrimEnvelope M n H ω + 2/sqrt N) + _ = _ by ring))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hru).trans ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add hpair hE)) ht))

/-- Both mass companions use the same strictly trimmed, interpolated record.
Only the completed-event cutoff differs. -/
def cutoffMassError (M : Model d) (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) : ℝ :=
  let Q := match h with
    | .current => currentMass M n ω
    | .revealed => revealedMass M n ω
  sqrt (population n) * (Q (completed n s)-r s) +
    r s * (sqrt (population n) * (recordAt M n ω s (cutTest M (r s) (fun _ => 1)) - 1))

private def massErrorBound (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :=
  wordRecordModulus M cutoffOne 1 n H (cutoffLocalizationRadius M n H ω) ω +
    gridTrimEnvelope M n H ω + (3+2*(1+H))/sqrt (population n) + scaledCutoffOffsetSup M n H ω

private theorem cutoffMassError_le (M : Model d) (h : CutoffKind) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Icc 0 H) :
    |cutoffMassError M h n ω s| ≤ massErrorBound M n H ω := by
  have hcur := currentMass_cell_error M n ω hs
  dsimp only at hcur
  rw [centeredRecord,fluidRecordMean_cutTest,fluidLiveMean_one M hs.1] at hcur
  have h₀ : 0 ≤ scaledCutoffOffsetSup M n H ω :=
    mul_nonneg (sqrt_nonneg _) (Real.iSup_nonneg fun _ => abs_nonneg _)
  cases h with
  | current => exact hcur.trans (le_add_of_nonneg_right h₀)
  | revealed =>
    have hdelta : |sqrt (population n) *
        (revealedMass M n ω (completed n s) - currentMass M n ω (completed n s))| ≤
        scaledCutoffOffsetSup M n H ω := by
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_sub_comm]
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      apply le_ciSup (f := fun t : ClockInterval H =>
        |currentMass M n ω (completed n t) - revealedMass M n ω (completed n t)|) _ ⟨s,hs⟩
      refine ⟨initialSpacing M n ω,forall_mem_range.mpr fun t => ?_⟩
      have h := revealed_sub_current_le_initialSpacing M n ω (completed n t)
      rw [abs_sub_comm,abs_of_nonneg h.1]
      exact h.2
    rw [show cutoffMassError M .revealed n ω s = cutoffMassError M .current n ω s +
        sqrt (population n) * (revealedMass M n ω (completed n s) -
          currentMass M n ω (completed n s)) by simp only [cutoffMassError]; ring]
    exact (abs_add_le ..).trans (add_le_add hcur hdelta)

/-- Measurability includes the initial maximum, all strict crossings and
the actual assigned terminal value. -/
theorem measurable_sup_cutoffMassError (M : Model d) (h : CutoffKind) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) : Measurable (supError H (cutoffMassError M h n)) := by
  let Q := match h with
    | .current => currentMass M n
    | .revealed => revealedMass M n
  have hQ (k) : Measurable (fun ω => Q ω k) := by
    cases h with
    | current => exact measurable_currentMass M n k
    | revealed =>
      cases k with
      | zero => exact measurable_const
      | succ j =>
        change Measurable (fun ω => revealedMass M n ω (j+1))
        simp_rw [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]
        exact measurable_currentMass M n j
  have he : cutoffMassError M h n = fun ω s =>
      sqrt (population n) * (Q ω (completed n s)-r s) +
        r s * (sqrt (population n) * (recordAt M n ω s (cutTest M (r s) (fun _ => 1)) - 1)) := by
    cases h <;> rfl
  apply measurable_supError_of_right hH _ _ (fun ω => ⟨massErrorBound M n H ω,
    fun _ hs => cutoffMassError_le M h n ω hs⟩)
  · intro s _
    have hm : Measurable (cutTest M (r s) (fun _ => 1)) := measurable_const.indicator
      (measurableSet_lt M.measurable_mass measurable_const)
    rw [he]
    exact (((hQ _).sub_const _).const_mul _).add
      ((((measurable_recordAt M n s hm).sub_const _).const_mul _).const_mul _)
  · intro ω t _
    have hq : Tendsto (fun s => Q ω (completed n s)) (𝓝[≥] t) (𝓝 (Q ω (completed n t))) :=
      tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
        congrArg (Q ω) hs.symm)
    have hr : Tendsto r (𝓝[≥] t) (𝓝 (r t)) :=
      (show Continuous r by unfold r; fun_prop).continuousWithinAt
    have hx := (continuousWithinAt_movingCut_recordAt M n ω (fun _ => 1) t).tendsto
    rw [he]
    exact ((hq.sub hr).const_mul _).add (hr.mul ((hx.sub_const _).const_mul _))

/-- Pass a pathwise bound on every physical time to the exact supremum
and moment convention in the companion statement. -/
theorem vanishesInL2_of_uniform_bound (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {e : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ}
    (hm : ∀ n, Measurable (supError H (e n)))
    (B : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hb : ∀ n, MemLp (B n) 2 (runLaw M.toSamplerData n))
    (hl : Tendsto (fun n => lpNorm (B n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hd : ∀ n ω t, t ∈ Icc 0 H → |e n ω t| ≤ B n ω) : VanishesInL2 M H e := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hsup n ω : ‖supError H (e n) ω‖ ≤ B n ω := by
    have hn : 0 ≤ supError H (e n) ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact ciSup_le fun t : ClockInterval H => hd n ω t t.2
  refine ⟨fun n => ((hb n).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hsup n))).integrable_sq, ?_⟩
  have he n : errorNorm (runLaw M.toSamplerData n) H 2 (e n) =
      lpNorm (supError H (e n)) 2 (runLaw M.toSamplerData n) := by
    rw [errorNorm,← lpNorm_two_sq_eq_integral_sq _ (hm n),Real.pow_rpow_inv_natCast
      lpNorm_nonneg (by norm_num)]
  simp_rw [he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => lpNorm_nonneg) (fun n => lpNorm_mono_real (hb n) (hsup n))

/-- G4.47 for the current cutoff and its revealed counterpart. The same
bound includes the one-cell offset from the initial spacing estimate. -/
theorem cutoffMassError_vanishesInL2 (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (h : CutoffKind) : VanishesInL2 M H (cutoffMassError M h) := by
  let A (n : ℕ) := fun ω => wordRecordModulus M cutoffOne 1 n H (cutoffLocalizationRadius M n H ω) ω
  let D (n : ℕ) := (3+2*(1+H))/sqrt (population n)
  let μ (n) := runLaw M.toSamplerData n
  have hm (i) : Measurable (cutoffOne (d := d) i) := measurable_const
  have hb (i x) : |cutoffOne (d := d) i x| ≤ 1 := abs_one.le
  have ha (n) : MemLp (A n) 2 (μ n) := adaptive_wordRecordModulus_memLp M hm hb 1 n hH
  have hal := adaptive_wordRecordModulus_tendsto M hm hb 1 hH
  obtain ⟨he,hel⟩ := gridTrimEnvelope_moments M 2 (by decide) hH
  have hx (n) : MemLp (scaledCutoffOffsetSup M n H) 2 (μ n) :=
    (scaledCutoffOffsetSup_moment_order M n 2 (by decide) hH).1
  have hxl := tendsto_lpNorm_scaledCutoffOffsetSup M 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at he hel hxl
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto D atTop (𝓝 0) := Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hlim := ((hal.add hel).add hd).add hxl
  simp only [add_zero] at hlim
  refine vanishesInL2_of_uniform_bound M hH (fun n => measurable_sup_cutoffMassError M h n hH)
    (fun n => massErrorBound M n H) (fun n => (((ha n).add (he n)).add
      (memLp_const (D n))).add (hx n)) ?_ (fun n ω _ hs => cutoffMassError_le M h n ω hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => lpNorm_nonneg)
  intro n
  let U := A n + gridTrimEnvelope M n H
  let V := U + fun _ => D n
  have hu : MemLp U 2 (μ n) := (ha n).add (he n)
  have hv : MemLp V 2 (μ n) := hu.add (memLp_const _)
  change lpNorm (V + scaledCutoffOffsetSup M n H) 2 (μ n) ≤ _
  refine (lpNorm_add_le hv (by norm_num)).trans (add_le_add ?_ le_rfl)
  refine (lpNorm_add_le hu (by norm_num)).trans (add_le_add
    (lpNorm_add_le (ha n) (by norm_num)) ?_)
  simp [Real.norm_of_nonneg (show 0 ≤ D n by unfold D; positivity)]

/-- The mass field of CompanionEstimates for every nonnegative horizon. -/
theorem mass_companion_of_model (M : Model d) (F : Tests M m l) {H : ℝ} (hH : 0 ≤ H)
    (h : CutoffKind) : VanishesInL2 M H (fun n ω t =>
      let Y := fluctuation M F n ω t
      Y (massCoord h) + r t * Y (.cut F.oneIndex)) := by
  have he (n : ℕ) (ω : Noise M.toSamplerData n) (s : ℝ) (hs : 0 ≤ s) :
      fluctuation M F n ω s (massCoord h) + r s * fluctuation M F n ω s (.cut F.oneIndex) =
      cutoffMassError M h n ω s := by
    cases h <;> simp only [fluctuation,massCoord,observation,centre,F.one_eq,
      fluidLiveMean_one M hs,cutoffMassError]
  unfold VanishesInL2 errorNorm supError
  simp_rw [show ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H),
    fluctuation M F n ω t (massCoord h) + r t * fluctuation M F n ω t (.cut F.oneIndex) =
      cutoffMassError M h n ω t from fun n ω t => he n ω t t.2.1]
  exact cutoffMassError_vanishesInL2 M hH h

end NestedSampling
