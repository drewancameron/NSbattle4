module

public import ParticleConullResponse
public import ParticleConullTransfer

/-! # Supported records under almost sure rank agreement

Extend the smooth terminal test by zero outside its strict cut. This gives
pointwise support on the full smooth space, including exceptional seeds,
without changing any initial or historical observation almost surely. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E)

/-- Thresholds and totals are unrestricted. An ordinary record must vanish
outside its strict terminal cut, including on the boundary itself. -/
def Supported (q : TargetReport E H) : Prop :=
  q.kind = .record → ∀ y, r q.time ≤ P.rank y → q.mark y = 0

/-- The additional smooth cut applies only to the ordinary record case. -/
def supportedLift (q : TargetReport E H) : Report d H where
  kind := q.kind
  time := q.time
  mark := match q.kind with
    | .record => cutTest M (r q.time) (q.mark ∘ P.encode)
    | _ => q.mark ∘ P.encode
  measurable := by
    have hm := q.measurable.comp P.measurable_encode
    cases q.kind with
    | record =>
      exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hm measurable_const
    | threshold | total => exact hm
  bounded := by
    obtain ⟨C,hC⟩ := q.bounded
    refine ⟨C,fun x => ?_⟩
    cases q.kind with
    | record =>
      dsimp only [cutTest]
      split
      · exact hC _
      · exact (abs_zero.trans_le ((abs_nonneg _).trans (hC (P.encode x))))
    | threshold | total => exact hC _
  interior := q.interior

theorem supportedLift_eq (q : TargetReport E H) (hq : q.kind ≠ .record) :
    P.supportedLift q = P.lift q := by
  unfold supportedLift lift
  congr 1
  cases hk : q.kind with
  | record => exact (hq hk).elim
  | threshold | total => rfl

private theorem supported_mark (q : TargetReport E H) (hq : P.Supported q)
    {x : Point d} (hx : P.rank (P.encode x) = M.mass x) :
    (q.mark ∘ P.encode) x = (P.supportedLift q).mark x := by
  by_cases hk : q.kind = .record
  · simp only [supportedLift, hk, cutTest, Function.comp_apply]
    split
    · rfl
    · next h => exact hq hk _ (hx.symm ▸ not_lt.mp h)
  · rw [P.supportedLift_eq q hk]
    rfl

theorem nativeCurve_supported {π : Measure E} {L : E → ℝ} {K : Fin M.T → Kernel E E}
    {A : Set (Point d)} (h : P.Realizes π L K) (hA : P.StableSeeds A)
    (q : TargetReport E H) (hq : P.Supported q) {s : ℝ} (hs : s ∈ Icc 0 (q.time : ℝ))
    {x : Point d} (hx : x ∈ A) :
    P.nativeCurve K q s (P.encode x) = reportCurve S (P.supportedLift q) s x := by
  by_cases hk : q.kind = .record
  · have hz (y : Point d) (hy : r q.time ≤ M.mass y) : (P.supportedLift q).mark y = 0 := by
      simp only [supportedLift, hk, cutTest, ite_eq_right hy.not_gt]
    have he := P.targetEvolution_encode h hA s q.time q.measurable
      (P.supportedLift q).measurable (fun y hy => P.supported_mark q hq (hA y hy).1) x hx
    rw [← backward_supported S hs.1 hs.2 hz] at he
    have htest : P.signedTest q = q.mark := by funext y; simp only [signedTest, hk]
    simpa only [nativeCurve, reportCurve, supportedLift, htest, hk] using he
  · rw [P.supportedLift_eq q hk]
    exact P.nativeCurve_encode h hA q hk hs hx

theorem targetCentre_supported (q : TargetReport E H) (hq : P.Supported q) :
    P.targetCentre q = target M (P.supportedLift q) := by
  rw [P.targetCentre_eq]
  by_cases hk : q.kind = .record
  · have hkind : (P.supportedLift q).kind = .record := hk
    have hkind' : (P.lift q).kind = .record := hk
    simp only [target, hkind, hkind', NestedSampling.fluidRecordMean]
    apply integral_congr_ae
    filter_upwards [P.rank_encode] with x hx
    exact congrArg (_ * ·) (P.supported_mark q hq hx)
  · rw [P.supportedLift_eq q hk]

/-- One event of full probability covers all supported marks, including
the birth used by a fractional endpoint. Its rank is read in the updated
victim slot immediately after that birth. -/
theorem targetStatistic_supported_ae [MeasurableEq E] (hrev : S.Reversible) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ q : TargetReport E H, P.Supported q →
      P.targetStatistic q n (P.inputs n ω) = statistic S (P.supportedLift q) n ω := by
  filter_upwards [P.targetLive_inputs_ae hrev n, P.targetStatistic_inputs_ae (H := H) hrev n]
    with ω h hstat
  have hl (k i) : P.rank (P.encode (S.live n ω k i)) = M.mass (S.live n ω k i) := by
    have he := h.2.1 k i
    rw [h.1] at he
    exact he
  have hb (j : ℕ) : P.rank (P.encode (S.birth n ω (j+1))) = M.mass (S.birth n ω (j+1)) := by
    have he := hl (j+1) (NestedSampling.victim M.toSamplerData (S.live n ω j) (ω.2 j).1)
    simp only [RefreshSchedule.live, Function.update_self] at he
    exact he
  intro q hq
  rw [hstat]
  by_cases hk : q.kind = .record
  · have hkind : (P.supportedLift q).kind = .record := hk
    have hkind' : (P.lift q).kind = .record := hk
    have h0 (i) : (P.lift q).mark (S.live n ω 0 i) = (P.supportedLift q).mark (S.live n ω 0 i) :=
      P.supported_mark q hq (hl 0 i)
    have hj (j) : (P.lift q).mark (S.birth n ω (j+1)) =
        (P.supportedLift q).mark (S.birth n ω (j+1)) := P.supported_mark q hq (hb j)
    have ht : (P.lift q).time = (P.supportedLift q).time := rfl
    simp only [statistic, hkind, hkind', ht, RefreshSchedule.recordAt, RefreshSchedule.recordMean,
      RefreshSchedule.liveMean, h0, hj]
  · rw [P.supportedLift_eq q hk]

end ParticleReview.Conull.Presentation
