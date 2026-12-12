module

public import FullSourceApproximation
public import CompletedEvidenceComparison

/-! # Original-row uniform approximation of every challenge coordinate (G5.41, G5.44, G5.51 and G5.55) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- The full projection of the original row's common continuous source. -/
def fullObservationApprox (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) : LimitPaths H (Coord m l) :=
  fullObservationProjection M F hH (fullSourcePolygon M F hH n ω)

theorem measurable_fullObservationApprox (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fullObservationApprox M F hH n) :=
  (fullObservationProjection M F hH).continuous.measurable.comp (measurable_fullSourcePolygon M F hH n)

theorem fullObservationApprox_converges (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (Q : ProbabilityMeasure (LimitPaths H (FullSourceSlot m l))) (hQ : FullSourceLaw M F hH Q) :
    TendstoInDistribution (fullObservationApprox M F hH) atTop id (runLaw M.toSamplerData)
      (Q.map (fullObservationProjection M F hH)).toMeasure := by
  have hx := hQ.converges.continuous_comp (fullObservationProjection M F hH).continuous
  refine ⟨hx.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
  have he n : (fullObservationProjection M F hH ∘ fullSourcePolygon M F hH n) =
      fullObservationApprox M F hH n := rfl
  simpa only [he,Function.comp_id,ProbabilityMeasure.toMeasure_map,Measure.map_id] using hx.tendsto

private structure SmallBound (M : Model d) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ) : Prop where
  nonneg : ∀ n ω, 0 ≤ E n ω
  measurable : ∀ n, Measurable (E n)
  memLp : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)
  small : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

private theorem SmallBound.add {M : Model d} {A B : (n : ℕ) → Noise M.toSamplerData n → ℝ}
    (ha : SmallBound M A) (hb : SmallBound M B) : SmallBound M (fun n => A n + B n) :=
  ⟨fun n ω => add_nonneg (ha.nonneg n ω) (hb.nonneg n ω),fun n => (ha.measurable n).add (hb.measurable n),
    fun n => (ha.memLp n).add (hb.memLp n),
    squeeze_zero (fun _ => lpNorm_nonneg) (fun n => lpNorm_add_le (ha.memLp n) (by norm_num))
      (by simpa using ha.small.add hb.small)⟩

private theorem SmallBound.scale {M : Model d} {A : (n : ℕ) → Noise M.toSamplerData n → ℝ}
    (ha : SmallBound M A) {k : ℝ} (hk : 0 ≤ k) : SmallBound M (fun n => k • A n) := by
  refine ⟨fun n ω => mul_nonneg hk (ha.nonneg n ω),fun n => (ha.measurable n).const_mul _,
    fun n => (ha.memLp n).const_smul _,?_⟩
  simp_rw [lpNorm_const_smul]
  simpa only [mul_zero] using ha.small.const_mul (‖k‖₊ : ℝ)

private theorem small_sup_of_vanishes {M : Model d}
    {e : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ} (he : VanishesInL2 M H e)
    (hm : ∀ n, Measurable (supError H (e n))) : SmallBound M (fun n => supError H (e n)) := by
  refine ⟨fun _ _ => Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _,hm,
    fun n => (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr (he.1 n), ?_⟩
  have h n : errorNorm (runLaw M.toSamplerData n) H 2 (e n) = lpNorm (supError H (e n)) 2
      (runLaw M.toSamplerData n) := by
    rw [errorNorm,← lpNorm_two_sq_eq_integral_sq _ (hm n),pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  simpa only [← h] using he.2

private theorem mesh_small (M : Model d) :
    SmallBound M (fun n _ => 2 / sqrt (population n)) := by
  refine ⟨fun n _ => by positivity,fun _ => measurable_const,fun _ => memLp_const _,?_⟩
  have ha (n) : 0 ≤ 2 / sqrt (population n) := by positivity
  have he n : lpNorm (fun _ : Noise M.toSamplerData n => 2 / sqrt (population n)) 2 (runLaw M.toSamplerData n) = 2 / sqrt (population n) := by
    simp [Real.norm_of_nonneg (ha n)]
  simp_rw [he]
  exact Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)) _

private theorem mass_error_envelope (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |fluctuation M F n ω t (massCoord h) + r t * fluctuation M F n ω t (.cut F.oneIndex)| ≤ E n ω := by
  refine ⟨fun n => supError H (cutoffMassError M h n),small_sup_of_vanishes (cutoffMassError_vanishesInL2 M hH h)
    (fun n => measurable_sup_cutoffMassError M h n hH),?_⟩
  intro n ω t
  have he (u : ClockInterval H) : cutoffMassError M h n ω u =
      fluctuation M F n ω u (massCoord h) + r u * fluctuation M F n ω u (.cut F.oneIndex) := by
    cases h <;> simp only [fluctuation,massCoord,observation,centre,F.one_eq,fluidLiveMean_one M u.2.1,cutoffMassError]
  rw [← he]
  apply le_ciSup (f := fun t : ClockInterval H => |cutoffMassError M h n ω t|) _ t
  obtain ⟨B,hB⟩ := recordCut_raw_bound M F n H (.inr F.oneIndex)
  refine ⟨scaledCurrentCutoffSup M n H ω + 2 + B, forall_mem_range.mpr fun u => ?_⟩
  rw [he]
  apply (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [fluctuation_massCoord,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact scaled_cutoffAt_sub_r_le M h n ω u.2
  · rw [abs_mul,abs_of_pos (show 0 < r u from exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr u.2.1))).trans (hB ω u)

private theorem clock_error_envelope (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |fluctuation M F n ω t (clockCoord h) - fluctuation M F n ω t (.cut F.oneIndex)| ≤ E n ω := by
  let e n ω t := fluctuation M F n ω t (clockCoord h) - fluctuation M F n ω t (.cut F.oneIndex)
  refine ⟨fun n => supError H (e n),small_sup_of_vanishes (clock_companion_of_model M F hH h)
    (fun n => measurable_sup_clock_sub_cut M F h n hH),?_⟩
  intro n ω t
  obtain ⟨B,hB⟩ := bddAbove_clockCoord M F h n H ω
  obtain ⟨C,hC⟩ := recordCut_raw_bound M F n H (.inr F.oneIndex)
  exact le_ciSup (f := fun u : ClockInterval H => |e n ω u|) ⟨B+C,forall_mem_range.mpr fun u =>
    (abs_sub ..).trans (add_le_add (hB (mem_range_self u)) (hC ω u))⟩ t

/-- For each row the bound holds at every time and coordinate on the same
run. The evidence term includes the deterministic completed-quadrature error. -/
theorem fullObservationApprox_raw_error (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H), ‖fluctuation M F n ω t - fullObservationApprox M F hH n ω t‖ ≤ E n ω := by
  let P := fullSourcePolygon M F hH
  let X := fullObservationApprox M F hH
  let G := evidenceTests M F
  obtain ⟨A,hmA,hiA,hlA,hA⟩ := fullSourcePolygon_raw_error M F hH
  have ha : SmallBound M A := ⟨fun n ω => (norm_nonneg _).trans (hA n ω ⟨0,le_rfl,hH⟩),hmA,hiA,hlA⟩
  have hslot n ω (t : ClockInterval H) u : |fluctuation M G n ω t (fullSourceCoord m l u) - P n ω t u| ≤ A n ω :=
    (norm_le_pi_norm ((fun u => fluctuation M G n ω t (fullSourceCoord m l u)) - P n ω t) u).trans (hA n ω t)
  have hcut n ω (t : ClockInterval H) j : |fluctuation M F n ω t (.cut j) - P n ω t (fullSourceCut j)| ≤ A n ω := by
    simpa only [fullSourceCoord_cut,G,evidenceTests,fluctuation,observation,centre] using hslot n ω t (fullSourceCut j)
  have hlive n ω (t : ClockInterval H) j : |fluctuation M F n ω t (.live j) - P n ω t (fullSourceLive j)| ≤ A n ω := by
    simpa only [fullSourceCoord_live,G,evidenceTests,fluctuation,observation,centre] using hslot n ω t (fullSourceLive j)
  have hL n ω (t : ClockInterval H) :
      |centeredRecord M n ω t M.likelihood - P n ω t (fullSourceLikelihood m l)| ≤ A n ω := by
    simpa only [fullSourceCoord_likelihood,fluctuation,observation,centre,G,evidenceTests,Fin.cases_zero,centeredRecord]
      using hslot n ω t (fullSourceLikelihood m l)
  have hmass (h : CutoffKind) : ∃ E, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |fluctuation M F n ω t (massCoord h) - X n ω t (massCoord h)| ≤ E n ω := by
    obtain ⟨E,hE,hd⟩ := mass_error_envelope M F hH h
    refine ⟨fun n => E n + A n,hE.add ha,?_⟩
    intro n ω t
    have he : X n ω t (massCoord h) = -(r t)*P n ω t (fullSourceCut F.oneIndex) := by cases h <;> rfl
    rw [he,show fluctuation M F n ω t (massCoord h) - -(r t)*P n ω t (fullSourceCut F.oneIndex) =
      (fluctuation M F n ω t (massCoord h) + r t*fluctuation M F n ω t (.cut F.oneIndex)) -
      r t*(fluctuation M F n ω t (.cut F.oneIndex) - P n ω t (fullSourceCut F.oneIndex)) by ring]
    apply (abs_sub ..).trans (add_le_add (hd n ω t) ?_)
    rw [abs_mul,abs_of_pos (show 0 < r t from exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1))).trans (hcut ..)
  have hclock (h : CutoffKind) : ∃ E, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |fluctuation M F n ω t (clockCoord h) - X n ω t (clockCoord h)| ≤ E n ω := by
    obtain ⟨E,hE,hd⟩ := clock_error_envelope M F hH h
    refine ⟨fun n => E n + A n,hE.add ha,?_⟩
    intro n ω t
    have he : X n ω t (clockCoord h) = P n ω t (fullSourceCut F.oneIndex) := by cases h <;> rfl
    rw [he]
    exact (abs_sub_le _ (fluctuation M F n ω t (.cut F.oneIndex)) _).trans
      (add_le_add (hd n ω t) (hcut n ω t F.oneIndex))
  have hall (c : Coord m l) : ∃ E, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |fluctuation M F n ω t c - X n ω t c| ≤ E n ω := by
    cases c with
    | record j =>
      refine ⟨A,ha,fun n ω t => ?_⟩
      change |fluctuation M F n ω t (.record j) - P n ω t (fullSourceRecord j)| ≤ A n ω
      simpa only [fullSourceCoord_record,G,evidenceTests,fluctuation,observation,centre,Fin.cases_succ]
        using hslot n ω t (fullSourceRecord j)
    | cut j => exact ⟨A,ha,fun n ω t => hcut n ω t j⟩
    | live j => exact ⟨A,ha,fun n ω t => hlive n ω t j⟩
    | current => exact hmass .current
    | revealed => exact hmass .revealed
    | currentClock => exact hclock .current
    | revealedClock => exact hclock .revealed
    | evidence =>
      let K := 1+2*H
      have hk : 0 ≤ K := by dsimp [K]; positivity
      refine ⟨fun n => (fun _ => 2 / sqrt (population n)) + K • A n,
        (mesh_small M).add (ha.scale hk),?_⟩
      intro n ω t
      apply (abs_sub_le _ (evidenceLiveProjection M F n ω t) _).trans
      apply add_le_add (abs_completedEvidence_sub_liveProjection M F n ω t.2.1) _
      let p := (sourceSlotPath (fullSourceLikelihood m l) (P n ω),
        sourceSlotPath (fullSourceLive F.likelihoodIndex) (P n ω))
      exact (abs_sub_evidenceProjectionPath_le hH p (fun s => centeredRecord M n ω s M.likelihood)
        (fun s => fluctuation M F n ω s (.live F.likelihoodIndex)) (hL n ω)
        (fun s => hlive n ω s F.likelihoodIndex) t (intervalIntegrable_evidenceLiveIntegrand M F n ω t.2.1)).trans_eq
        (show _ = K * A n ω by dsimp [K]; ring)
  choose B hB hd using hall
  refine ⟨fun n => ∑ c, B c n,?_,?_,?_,?_⟩
  · intro n
    simpa only [← Finset.sum_apply] using Finset.measurable_sum Finset.univ (fun c _ => (hB c).measurable n)
  · intro n
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := fun c => B c n) (fun c _ => (hB c).memLp n)
  · exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => lpNorm_sum_le (fun c _ => (hB c).memLp n) (by norm_num))
      (by simpa using tendsto_finsetSum Finset.univ (fun c _ => (hB c).small))
  · intro n ω t
    change _ ≤ (∑ c, B c n) ω
    rw [Finset.sum_apply]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun c _ => (hB c).nonneg n ω)).mpr fun c =>
      (hd c n ω t).trans (Finset.single_le_sum (f := fun c => B c n ω) (fun c _ => (hB c).nonneg n ω)
        (Finset.mem_univ c))

end NestedSampling
