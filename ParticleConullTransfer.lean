module

public import ParticleConullReports
public import ParticleConullJoint
public import ParticleConullRow

/-! # The joint finite-list limit on the target input law

A single full probability event works for every deterministic time, cut
and bounded Borel mark. This includes the fractional record birth and the
post-event remainder, and makes no assumption of eventual clearance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] [MeasurableEq E] (P : Presentation S E)

theorem observations_ae (hrev : S.Reversible) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      (∀ k, P.targetCurrentMass n (P.inputs n ω) k = S.currentMass n ω k) ∧
      (∀ t g, P.targetRecordAt n (P.inputs n ω) t g = S.recordAt n ω t (g ∘ P.encode)) ∧
      (∀ t g, P.targetTotalAt t g n (P.inputs n ω) = totalAt S t (g ∘ P.encode) n ω) ∧
      (∀ H b g i, P.targetHitValue H b g i n (P.inputs n ω) =
        hitValue S H b (g ∘ P.encode) i n ω) := by
  filter_upwards [P.targetLive_inputs_ae hrev n] with ω h
  obtain ⟨hl,hr,hv,hb⟩ := h
  have hc (k) : P.targetCurrentMass n (P.inputs n ω) k = S.currentMass n ω k := by
    simp only [targetCurrentMass, hr, RefreshSchedule.currentMass]
  have hd (j) : P.targetDeleted n (P.inputs n ω) j = P.encode (S.deleted n ω j) := by
    change P.targetLive n (P.inputs n ω) (j-1)
      (P.victim (P.targetLive n (P.inputs n ω) (j-1)) (ω.2 (j-1)).1) = _
    rw [hv,hl]
    rfl
  have hm (k g) : P.targetLiveMean n (P.inputs n ω) k g = S.liveMean n ω k (g ∘ P.encode) := by
    simp only [targetLiveMean, hl]
    rfl
  refine ⟨hc,?_,?_,?_⟩
  · intro t g
    simp only [targetRecordAt,hb]
    rfl
  · intro t g
    simp only [targetTotalAt,hd,hm,totalAt,Function.comp_apply]
  · intro H b g i
    simp only [targetHitValue,targetHit,hc,hm,hitValue,hit]

theorem targetStatistic_inputs_ae (hrev : S.Reversible) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ q : TargetReport E H,
      P.targetStatistic q n (P.inputs n ω) = statistic S (P.lift q) n ω := by
  filter_upwards [P.observations_ae hrev n] with ω h
  intro q
  simp only [targetStatistic,statistic,lift]
  cases q.kind with
  | record => exact h.2.1 _ _
  | threshold i => exact h.2.2.2 _ _ _ _
  | total => exact h.2.2.1 _ _

theorem targetJointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) :
    JointLimit P.targetLaw (fun i => P.targetStatistic (Q i)) (fun i => P.targetCentre (Q i))
      (reportCov S (fun i => P.lift (Q i))) := by
  simp only [P.targetCentre_eq]
  apply (smoothJointLimit S hrev hH (fun i => P.lift (Q i))).transfer
  intro n
  have hm : Measurable (fun ζ i => P.targetStatistic (Q i) n ζ) :=
    Measurable.of_eval fun i => P.measurable_targetStatistic _ _
  have hi := P.measurePreserving_inputs n
  have he : (fun ω i => P.targetStatistic (Q i) n (P.inputs n ω)) =ᵐ[runLaw M.toSamplerData n]
      fun ω i => statistic S (P.lift (Q i)) n ω := by
    filter_upwards [P.targetStatistic_inputs_ae (H := H) hrev n] with ω h
    exact funext fun i => h (Q i)
  refine ⟨(hm.comp hi.measurable).aemeasurable.congr he,hm.aemeasurable,?_⟩
  rw [← hi.map_eq, Measure.map_map hm hi.measurable]
  exact Measure.map_congr he.symm

theorem target_simultaneous_failure_bound (hrev : S.Reversible) {B H : ℝ}
    (hB : 0 ≤ B) (hH : B < H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ b ∈ Icc 0 B, P.targetHitSuccess H b n ζ = false} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := hit_failure_bound S hrev hB hH p hp
  refine ⟨C,hC,fun n => ?_⟩
  have he : {ζ | ∃ b ∈ Icc 0 B, P.targetHitSuccess H b n ζ = false} =
      {ζ | r B ≤ P.targetCurrentMass n ζ (completed n H)} := by
    ext ζ
    simp only [mem_ofPred_eq, targetHitSuccess, decide_eq_false_iff_not, not_lt]
    exact ⟨fun ⟨_,hb,hq⟩ => (Real.exp_le_exp.mpr (neg_le_neg hb.2)).trans hq,
      fun hq => ⟨B,⟨hB,le_rfl⟩,hq⟩⟩
  rw [he, Measure.real, ← (P.measurePreserving_inputs n).map_eq,
    Measure.map_apply (P.measurePreserving_inputs n).measurable
      (measurableSet_le measurable_const (P.measurable_targetCurrentMass n _))]
  have he' : P.inputs n ⁻¹' {ζ | r B ≤ P.targetCurrentMass n ζ (completed n H)}
      =ᵐ[runLaw M.toSamplerData n] {ω | r B ≤ S.currentMass n ω (completed n H)} := by
    filter_upwards [P.observations_ae hrev n] with ω hω
    simp only [mem_preimage, mem_ofPred_eq, hω.1]
  rw [measure_congr he']
  exact h n

end ParticleReview.Conull.Presentation
