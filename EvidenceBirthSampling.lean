module

public import EvidenceOuterConcentration
public import EvidencePriorRejection
public import EvidenceCalibrationTarget

/-! # The simulated birth contribution conditional on the independent fit -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.EvidenceAuxiliary
open EvidenceBounds
variable {d m J K : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- One sequence for prior rejection, followed by K independent inner streams. -/
abbrev BirthSeed (d K : ℕ) (Ω : Type*) := (ℕ → Point d) × (Fin K → Ω)

def birthSeedLaw (M : Model d) (K : ℕ) (ν : Measure Ω) : Measure (BirthSeed d K Ω) :=
  (Measure.infinitePi fun _ : ℕ => M.prior).prod (Measure.pi fun _ : Fin K => ν)

instance birthSeedLaw_probability (M : Model d) (K : ℕ) (ν : Measure Ω)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (birthSeedLaw M K ν) := by
  unfold birthSeedLaw
  infer_instance

/-- Both sides share the time and have independent seeds conditional on it.
The sampling law is independent of the calibration. -/
def birthLaw (M : Model d) (H : ℝ) (J K : ℕ) (ν : Measure Ω) :=
  Measure.pi fun _ : Fin J => pairLaw H (Kernel.const ℝ (birthSeedLaw M K ν))

theorem birthLaw_probability (M : Model d) {H : ℝ} (hH : 0 < H) (J K : ℕ)
    (ν : Measure Ω) [IsProbabilityMeasure ν] : IsProbabilityMeasure (birthLaw M H J K ν) := by
  have : IsProbabilityMeasure (cond (volume : Measure ℝ) (Ioo 0 H)) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ioo, hH])
      (by simp [Real.volume_Ioo])
  unfold birthLaw pairLaw
  infer_instance

def birthResponse (M : Model d) (X : Fin m → Point d) (K : ℕ)
    (W : (ℝ × Point d) × Ω → ℝ) (p : ℝ × BirthSeed d K Ω) : ℝ :=
  simulated K W (p.1, fittedPriorDraw M X (r p.1) p.2.1, p.2.2)

/-- C1 (54) using the actual fitted rejection rule. -/
def birthEstimate (M : Model d) (X : Fin m → Point d) (H : ℝ) (J K : ℕ)
    (W : (ℝ × Point d) × Ω → ℝ) := innovation H J (birthResponse M X K W)

def birthTarget (M : Model d) (X : Fin m → Point d) (H : ℝ) :=
  let a := fun s => fittedMass M X (r s)
  let F := fun s => curveEvidenceResponse M a s H
  ∫ s in Ioo 0 H, testCov (massCutMean M (a s)) (F s) (F s)

theorem measurable_birthResponse (M : Model d) (K : ℕ)
    {X : A → Fin m → Point d} {W : A → (ℝ × Point d) × Ω → ℝ}
    {p : A → ℝ × BirthSeed d K Ω} (hX : Measurable X) (hW : Measurable (Function.uncurry W))
    (hp : Measurable p) : Measurable (fun y => birthResponse M (X y) K (W y) (p y)) := by
  have hu := measurable_fittedPriorDraw M hX
    (a := fun y => r (p y).1) (Real.measurable_exp.comp hp.fst.neg) hp.snd.fst
  exact (Finset.measurable_sum _ (fun i _ => hW.comp (measurable_id.prodMk
    ((hp.fst.prodMk hu).prodMk (hp.snd.snd.eval (a := i)))))).div_const _

theorem measurable_birthEstimate (M : Model d) (H : ℝ) (J K : ℕ)
    {X : A → Fin m → Point d} {W : A → (ℝ × Point d) × Ω → ℝ}
    {p : A → Fin J → ℝ × BirthSeed d K Ω × BirthSeed d K Ω}
    (hX : Measurable X) (hW : Measurable (Function.uncurry W)) (hp : Measurable p) :
    Measurable (fun y => birthEstimate M (X y) H J K (W y) (p y)) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  have hi := hp.eval (a := i)
  exact ((measurable_birthResponse M K hX hW (hi.fst.prodMk hi.snd.fst)).sub
    (measurable_birthResponse M K hX hW (hi.fst.prodMk hi.snd.snd))).pow_const 2

private theorem response_bb (M : Model d) (X : Fin m → Point d) (hK : 0 < K)
    {W : (ℝ × Point d) × Ω → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ p, |W p| ≤ B) :
    Measurable (birthResponse M X K W) ∧ ∀ p, |birthResponse M X K W p| ≤ B :=
  ⟨measurable_birthResponse M K (X := fun _ => X) (W := fun _ => W)
    measurable_const (hW.comp measurable_snd) measurable_id,
    fun p => abs_average_le hK (f := fun z => W ((p.1,fittedPriorDraw M X (r p.1) p.2.1),z))
      (fun _ => hB _) p.2.2⟩

/-- C1 (69) under the fixed independent seed law, uniformly in the fit. -/
theorem birthEstimate_tail_le (M : Model d) (X : Fin m → Point d) {H : ℝ} (hH : 0 < H)
    (hJ : 0 < J) (hK : 0 < K) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {W : (ℝ × Point d) × Ω → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ p, |W p| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    (birthLaw M H J K ν) {p | ε ≤ |birthEstimate M X H J K W p -
      ∫ y, birthEstimate M X H J K W y ∂birthLaw M H J K ν|} ≤
      ENNReal.ofReal (H^2 * B^4 / J / ε^2) := by
  obtain ⟨hm,hb⟩ := response_bb M X hK hW hB
  let κ := Kernel.const ℝ (birthSeedLaw M K ν)
  have hr : BB (birthResponse M X K W) := ⟨hm,B,hb⟩
  unfold birthEstimate birthLaw
  rw [innovation_mean hH.le hJ κ hr]
  exact innovation_tail_le hH.le hJ κ hm hb hε

private theorem variance_envelope (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) : variance f μ ≤ B^2 := by
  convert variance_le_sq_of_bounded (μ := μ) (ae_of_all _ fun x => abs_le.mp (hB x))
    hf.aemeasurable using 1
  ring

/-- The prior sequence pushes forward to the fitted constrained prior.
Taking the product with the identity keeps all inner streams independent. -/
private theorem birthResponse_bias (M : Model d) (X : Fin m → Point d)
    (s : ℝ) (hp : 0 < fittedMass M X (r s)) (hK : 0 < K)
    (ν : Measure Ω) [IsProbabilityMeasure ν] {W : (ℝ × Point d) × Ω → ℝ}
    (hW : Measurable W) {B : ℝ} (hB : ∀ p, |W p| ≤ B)
    {F : Point d → ℝ} (hmean : ∀ x, (∫ z, W ((s,x),z) ∂ν) = F x) :
    |variance (fun p => birthResponse M X K W (s,p)) (birthSeedLaw M K ν) -
      testCov (massCutMean M (fittedMass M X (r s))) F F| ≤ B^2 / K := by
  let a := fittedMass M X (r s)
  let μ := massCutLaw M a
  let ξ := Measure.pi fun _ : Fin K => ν
  let U (p : Point d × Ω) := W ((s,p.1),p.2)
  have hu : BB U := ⟨hW.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd),
    B, fun _ => hB _⟩
  have ha := fittedMass_mem_Icc M X (r s)
  have : IsProbabilityMeasure μ := massCutLaw_probability M ⟨hp, ha.2⟩
  have hl := (fittedPriorDraw_law M X (r s) hp).2
  have hl' : MeasurePreserving (Prod.map (fittedPriorDraw M X (r s)) id)
      (birthSeedLaw M K ν) (μ.prod ξ) := by
    refine ⟨hl.measurable.prodMap measurable_id, ?_⟩
    unfold birthSeedLaw
    rw [← Measure.map_prod_map _ _ hl.measurable measurable_id, hl.map_eq, Measure.map_id]
  have he := hl'.variance_fun_comp (noisy_bb K hu).meas.aemeasurable
  have hμ : (fun g => ∫ x, g x ∂μ) = massCutMean M a :=
    funext (integral_massCutLaw M ha)
  have heq : (fun x => ∫ z, U (x,z) ∂ν) = F := funext hmean
  change |variance (fun p => noisy K U (Prod.map (fittedPriorDraw M X (r s)) id p))
    (birthSeedLaw M K ν) - testCov (massCutMean M a) F F| ≤ _
  rw [he, noisy_variance μ ν hK hu, heq, hμ, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => variance_nonneg _ _)),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm (x) : Measurable (fun z => U (x,z)) := hu.meas.comp (measurable_const.prodMk measurable_id)
  simpa using integral_mono_of_nonneg (μ := μ) (f := fun x => variance (fun z => U (x,z)) ν)
    (ae_of_all _ fun _ => variance_nonneg _ _) (integrable_const (B^2))
    (ae_of_all _ fun x => variance_envelope ν (hm x) (fun _ => hB _))

private theorem integrableOn_variance {H : ℝ} (μ : Measure A) [IsProbabilityMeasure μ]
    {R : ℝ × A → ℝ} (hr : Measurable R) {B : ℝ} (hb : ∀ p, |R p| ≤ B) :
    IntegrableOn (fun s => variance (fun p => R (s,p)) μ) (Ioo 0 H) := by
  have h : BB R := ⟨hr,B,hb⟩
  have hv : Measurable (fun s => variance (fun p => R (s,p)) μ) := by
    have he (s : ℝ) : variance (fun p => R (s,p)) μ =
        (∫ p, R (s,p) * R (s,p) ∂μ) - (∫ p, R (s,p) ∂μ) * ∫ p, R (s,p) ∂μ := by
      have hi : MemLp (fun p => R (s,p)) 2 μ :=
        .of_bound (hr.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
          (ae_of_all _ fun p => hb _)
      rw [variance_eq_sub hi]
      simp only [sq, Pi.mul_def]
    simp only [he]
    exact (((h.mul h).integral μ).sub ((h.integral μ).mul (h.integral μ))).meas
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hv.aestronglyMeasurable (B^2)
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (variance_nonneg _ _)]
  exact variance_envelope μ (hr.comp (measurable_const.prodMk measurable_id)) (fun _ => hb _)

/-- C1 (66–67). The fixed-fit innovation mean differs from the noiseless
birth target by at most the integrated finite-inner-sample bias. -/
theorem birthEstimate_bias_le (M : Model d) (X : Fin m → Point d)
    (hpos : ∀ a : ℝ, 0 < a → 0 < fittedMass M X a) {H : ℝ} (hH : 0 < H)
    (hJ : 0 < J) (hK : 0 < K) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {W : (ℝ × Point d) × Ω → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ p, |W p| ≤ B)
    (hmean : ∀ s ∈ Icc 0 H, ∀ x, (∫ z, W ((s,x),z) ∂ν) =
      curveEvidenceResponse M (fun u => fittedMass M X (r u)) s H x) :
    |(∫ p, birthEstimate M X H J K W p ∂birthLaw M H J K ν) - birthTarget M X H| ≤
      H*B^2/K := by
  let a := fun s => fittedMass M X (r s)
  let F := fun s => curveEvidenceResponse M a s H
  let V := fun s => testCov (massCutMean M (a s)) (F s) (F s)
  let R := birthResponse M X K W
  let U := fun s => variance (fun p => R (s,p)) (birthSeedLaw M K ν)
  obtain ⟨hm,hb⟩ := response_bb M X hK hW hB
  have ha : Measurable a := measurable_fittedMass M measurable_const (by unfold r; fun_prop)
  have hF : Measurable (Function.uncurry F) := measurable_curveEvidenceResponse_param M
    (a := fun _ => a) (ha.comp measurable_snd) measurable_fst measurable_const measurable_snd
  have hv : Measurable V := measurable_massCutVariance M ha hF
  have hi : IntegrableOn U (Ioo 0 H) := integrableOn_variance _ hm hb
  have he (s) (hs : s ∈ Ioo 0 H) : |U s - V s| ≤ B^2/K :=
    birthResponse_bias M X s (hpos _ (Real.exp_pos _)) hK ν hW hB (hmean s ⟨hs.1.le,hs.2.le⟩)
  have hj : IntegrableOn V (Ioo 0 H) := by
    have hdiff : IntegrableOn (fun s => U s - V s) (Ioo 0 H) := by
      refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
        (hi.aestronglyMeasurable.sub hv.aestronglyMeasurable) (B^2/K) ?_
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ he)
    simpa only [Pi.sub_def, sub_sub_cancel] using hi.sub hdiff
  unfold birthEstimate birthLaw
  rw [innovation_mean hH.le hJ _ ⟨hm,B,hb⟩]
  simp only [Kernel.const_apply]
  change |(∫ s in Ioo 0 H, U s) - ∫ s in Ioo 0 H, V s| ≤ _
  rw [← integral_sub hi hj]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 H)
    (f := fun s => U s - V s) (C := B^2/K)
    (by simp [Real.volume_Ioo]) he).trans_eq ?_
  rw [Real.volume_real_Ioo, sub_zero, max_eq_left hH.le]
  ring

end NestedSampling.EvidenceAuxiliary
