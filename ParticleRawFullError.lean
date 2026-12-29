module

public import ParticleRawCompanions
public import ParticleRawEvidenceProjection
public import FullObservationProjection
import all FullObservationApproximation

/-! # Uniform approximation of the actual adaptive vector on each row -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} {H : ℝ} {M : Model d} {κ : ℝ} (S : AdaptiveRule M)

/-- For each row the bound holds at every time and coordinate on the same
run. The evidence term includes the deterministic completed-quadrature error. -/
theorem raw_full_error (F : Tests M m l) (hκ : 0 < κ) (hH : 0 ≤ H)
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ)
    (P : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (FullSourceSlot m l))
    (hp : ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ RowL2 M E ∧ ∀ n ω (t : ClockInterval H),
      ‖(fun u => S.scaled (evidenceTests M F) n ω t (fullSourceCoord m l u)) - P n ω t‖ ≤ E n ω) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H), ‖S.scaled F n ω t - fullObservationProjection M F hH (P n ω) t‖ ≤ E n ω := by
  let X := fun n ω => fullObservationProjection M F hH (P n ω)
  let G := evidenceTests M F
  obtain ⟨A,hmA,⟨hiA,hlA⟩,hA⟩ := hp
  have ha : SmallBound M A := ⟨fun n ω => (norm_nonneg _).trans (hA n ω ⟨0,le_rfl,hH⟩),hmA,hiA,hlA⟩
  have hslot n ω (t : ClockInterval H) u : |S.scaled G n ω t (fullSourceCoord m l u) - P n ω t u| ≤ A n ω :=
    (norm_le_pi_norm ((fun u => S.scaled G n ω t (fullSourceCoord m l u)) - P n ω t) u).trans (hA n ω t)
  have hcut n ω (t : ClockInterval H) j : |S.scaled F n ω t (.cut j) - P n ω t (fullSourceCut j)| ≤ A n ω := by
    simpa only [fullSourceCoord_cut,G,evidenceTests,AdaptiveRule.scaled,AdaptiveRule.observe,centre] using hslot n ω t (fullSourceCut j)
  have hlive n ω (t : ClockInterval H) j : |S.scaled F n ω t (.live j) - P n ω t (fullSourceLive j)| ≤ A n ω := by
    simpa only [fullSourceCoord_live,G,evidenceTests,AdaptiveRule.scaled,AdaptiveRule.observe,centre] using hslot n ω t (fullSourceLive j)
  have hL n ω (t : ClockInterval H) :
      |S.centeredRecord n ω t M.likelihood - P n ω t (fullSourceLikelihood m l)| ≤ A n ω := by
    simpa only [fullSourceCoord_likelihood,AdaptiveRule.scaled,AdaptiveRule.observe,centre,G,evidenceTests,Fin.cases_zero,AdaptiveRule.centeredRecord]
      using hslot n ω t (fullSourceLikelihood m l)
  have hmass (h : CutoffKind) : ∃ E, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |S.scaled F n ω t (massCoord h) - X n ω t (massCoord h)| ≤ E n ω := by
    let E := fun n => supError H (S.massResidual h n)
    have hr := raw_massComparison hκ hH hS h
    have hE : SmallBound M E := ⟨fun _ _ => Real.iSup_nonneg fun _ => abs_nonneg _,
      fun n => (S.massResidual_sup h n hH).1,hr.2.1,hr.2.2⟩
    have hd n ω (t : ClockInterval H) :
        |S.scaled F n ω t (massCoord h) + r t * S.scaled F n ω t (.cut F.oneIndex)| ≤ E n ω := by
      rw [S.scaled_one]
      have hv := (S.massResidual_sup h n hH).2 ω t t.2
      cases h <;> exact hv
    refine ⟨fun n => E n + A n,hE.add ha,?_⟩
    intro n ω t
    have he : X n ω t (massCoord h) = -(r t)*P n ω t (fullSourceCut F.oneIndex) := by cases h <;> rfl
    rw [he,show S.scaled F n ω t (massCoord h) - -(r t)*P n ω t (fullSourceCut F.oneIndex) =
      (S.scaled F n ω t (massCoord h) + r t*S.scaled F n ω t (.cut F.oneIndex)) -
      r t*(S.scaled F n ω t (.cut F.oneIndex) - P n ω t (fullSourceCut F.oneIndex)) by ring]
    apply (abs_sub ..).trans (add_le_add (hd n ω t) ?_)
    rw [abs_mul,abs_of_pos (show 0 < r t from exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1))).trans (hcut ..)
  have hclock (h : CutoffKind) : ∃ E, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |S.scaled F n ω t (clockCoord h) - X n ω t (clockCoord h)| ≤ E n ω := by
    let E := fun n => supError H (S.clockResidual h n)
    have hr := raw_clockComparison hκ hH hS h
    have hE : SmallBound M E := ⟨fun _ _ => Real.iSup_nonneg fun _ => abs_nonneg _,
      fun n => (S.clockResidual_sup h n hH).1,hr.2.1,hr.2.2⟩
    have hd n ω (t : ClockInterval H) :
        |S.scaled F n ω t (clockCoord h) - S.scaled F n ω t (.cut F.oneIndex)| ≤ E n ω := by
      rw [S.scaled_one]
      have hv := (S.clockResidual_sup h n hH).2 ω t t.2
      cases h <;> exact hv
    refine ⟨fun n => E n + A n,hE.add ha,?_⟩
    intro n ω t
    have he : X n ω t (clockCoord h) = P n ω t (fullSourceCut F.oneIndex) := by cases h <;> rfl
    rw [he]
    exact (abs_sub_le _ (S.scaled F n ω t (.cut F.oneIndex)) _).trans
      (add_le_add (hd n ω t) (hcut n ω t F.oneIndex))
  have hall (c : Coord m l) : ∃ E, SmallBound M E ∧ ∀ n ω (t : ClockInterval H),
      |S.scaled F n ω t c - X n ω t c| ≤ E n ω := by
    cases c with
    | record j =>
      refine ⟨A,ha,fun n ω t => ?_⟩
      change |S.scaled F n ω t (.record j) - P n ω t (fullSourceRecord j)| ≤ A n ω
      simpa only [fullSourceCoord_record,G,evidenceTests,AdaptiveRule.scaled,AdaptiveRule.observe,centre,Fin.cases_succ]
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
      obtain ⟨hi,he⟩ := S.evidence_projection_bound n ω t.2.1
      have hl (s : ℝ) : S.scaled F n ω s (.live F.likelihoodIndex) =
          sqrt (population n) * (S.liveMean n ω (completed n s) M.likelihood -
            fluidLiveMean M s M.likelihood) := by
        simp only [AdaptiveRule.scaled,AdaptiveRule.observe,centre,F.likelihood_eq]
      simp_rw [← hl] at hi he
      apply (abs_sub_le _ (r t * S.centeredRecord n ω t M.likelihood +
        ∫ s in (0:ℝ)..(t:ℝ), r s * (S.centeredRecord n ω s M.likelihood -
          S.scaled F n ω s (.live F.likelihoodIndex))) _).trans
      apply add_le_add (he.trans (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
        (sqrt_nonneg _))) _
      let p := (sourceSlotPath (fullSourceLikelihood m l) (P n ω),
        sourceSlotPath (fullSourceLive F.likelihoodIndex) (P n ω))
      exact (abs_sub_evidenceProjectionPath_le hH p (fun s => S.centeredRecord n ω s M.likelihood)
        (fun s => S.scaled F n ω s (.live F.likelihoodIndex)) (hL n ω)
        (fun s => hlive n ω s F.likelihoodIndex) t hi).trans_eq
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

end ParticleReview
