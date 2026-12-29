module

public import ParticleLateStrip
public import ParticleLateJoint
public import ParticleLateRate
public import ParticleLatePositiveIff
public import ParticleLatePosteriorGram

/-! # Unrestricted late inference for regular reversible schedules

The schedule is fixed before the row limit. Its ordered transition
acts at the actual cutoff. A common fit may be computed at a different
late index from any of the coordinates being estimated. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d p : ℕ} {M : Model d} {C : ℝ} {S : RefreshSchedule M}

theorem ScheduleBound.late_joint (h : ScheduleBound S C)
    (F : Fin p → Point d → ℝ) (hf : ∀ i, BB (F i))
    (V : ∀ n, Noise M.toSamplerData n → Fin p → ℝ)
    (hv : ∀ i, (∀ n ω, V n ω i = infiniteTotal S (F i) n ω) ∨
      ∃ k : EventRule M, (∀ n, Measurable (k n)) ∧
        (∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) ∧
        ∀ n ω, V n ω i = gridTotal S (F i) n ω (k n ω)) :
    let K := lateMatrix S F
    let m := fun i => ∫ x, F i x ∂M.prior
    let W := fun n ω i => Real.sqrt (population n) * (V n ω i - m i)
    K.PosSemidef ∧ ReportScale M V m K ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (W n ω)) atTop id
        (runLaw M.toSamplerData) (multivariateGaussian 0 K) ∧
      ∀ (c : Fin p → ℝ) {J : EventRule M}, (∀ n, Measurable (J n)) →
        (∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) →
        LateMarkLimits S (fun x => ∑ i, c i * F i x)
          (fun n ω => ∑ i, c i * V n ω i) J (∑ i, ∑ j, c i * c j * K i j) := by
  have ha (i) : LateApprox S (F i) (fun n ω => V n ω i) := by
    have u := h.uniformLate (hf i).meas (hf i).bound.choose_spec
    rcases hv i with he | ⟨k,hm,hl,he⟩
    · simp_rw [he]
      exact u.infinite (hf i).meas (hf i).bound.choose_spec
    · simp_rw [he]
      exact u.index (hf i).meas (hf i).bound.choose_spec hm hl
  obtain ⟨hp,hs,hd⟩ := lateJointCLT h.rev hf ha
  exact ⟨hp,hs,hd,fun c {_} => lateContrast h.rev hf ha c⟩

theorem ScheduleBound.shrinking_mark (h : ScheduleBound S C)
    {f : Point d → ℝ} (hf : BB f) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) :
    let J := fun n ω => S.stopIndex n ω (δ n)
    let V := lateMarkVariance S f
    LateMarkLimits S f (fun n ω => gridTotal S f n ω (J n ω)) J V ∧
    G3MeanConsistency M (fun n ω => lateCov S f f n ω (J n ω) (J n ω)) V ∧
    (0 < V ↔ ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) := by
  intro J V
  obtain ⟨v,hv⟩ := (h.uniformLate hf.meas hf.bound.choose_spec).marked_stop
    h.rev hf.meas hf.bound.choose_spec hδ hd
  rw [show V = v from hv.limit.limUnder_eq]
  exact ⟨hv,hv.fit_mean hf (fun n => S.measurable_stopIndex n (hδ n)),
    lateMarkedVariance_pos_iff S h.rev hf hv.limit⟩

end ParticleReview.Shrinking
