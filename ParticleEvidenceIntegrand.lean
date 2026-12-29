module

public import ParticleCovariance
public import ParticlePayoffScalar
public import RefreshLiveTrim
import all SimplexL2

/-! # Projecting one covariance slot onto the evidence integrand

In G5.55 the live term may be replaced under the time integral at almost
every fixed positive time. All cross moments use the physical product row
and a second coordinate from the same run. The shell trace comes from
the scheduled G4.52–56 comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling Set
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- The record field obtained by holding one report coordinate fixed. -/
def reportField (q : Report d H) (s : ℝ) (f : Point d → ℝ) : ℝ :=
  generalDrivingCov M q.time (reportCurve S q 0) (reportCurve S q)
    s (refreshBackward M S.moves 0 s f) (fun u => refreshBackward M S.moves u s f)

/-- The physical integrand in the cross moment from G5.55. -/
def evidenceCross (q : Report d H) (n : ℕ) (s : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  reportValue S q n ω * (r s * (S.centeredRecord n ω s M.likelihood -
    markedLiveFluctuation S n ω s M.likelihood))

theorem reportField_limit (hrev : S.Reversible) (q : Report d H)
    {s : ℝ} (hs : s ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ ω, reportValue S q n ω * S.centeredRecord n ω s f
      ∂runLaw M.toSamplerData n) atTop (𝓝 (reportField S q s f)) :=
  reportValue_second_moment S hrev q (.record ⟨s,hs⟩ f hf ⟨_,bf⟩)

theorem report_cross_zero (hrev : S.Reversible) (q : Report d H)
    {X : (n : ℕ) → Noise M.toSamplerData n → ℝ} (hx : RowL2 M X) :
    Tendsto (fun n => ∫ ω, reportValue S q n ω * X n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := reportValue_moments S hrev q 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hK
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hx.2.const_mul K)
  intro n
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_mul]
  apply (integral_mul_le_lpNorm_two (hK n).1.norm (hx.1 n).norm).trans
  rw [lpNorm_norm (hK n).1.aestronglyMeasurable,lpNorm_norm (hx.1 n).aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_right (hK n).2 lpNorm_nonneg

/-- The integrand at any fixed positive time where the shell derivative is
available. The limiting projection uses strict cuts in all three records. -/
theorem evidenceCross_limit (hrev : S.Reversible) (q : Report d H)
    {s : ℝ} (hs : s ∈ Ioo 0 H)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a M.likelihood x ∂M.prior)
      (tau M (r s) M.likelihood) (r s)) :
    Tendsto (fun n => ∫ ω, evidenceCross S q n s ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 (evidenceIntegrand M (reportField S q) s)) := by
  let L := M.likelihood
  let c := tau M (r s) L
  let A := cutTest M (r s) L
  let U := cutTest M (r s) (fun _ => 1)
  let μ := runLaw M.toSamplerData
  let Z (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
    reportValue S q n ω * S.centeredRecord n ω s f
  let E := fun n => S.liveTrimResidual n L s
  let V := fun n ω => reportValue S q n ω * E n ω
  have hf : Measurable L := M.toSamplerData.likelihood_measurable
  have bf : ∀ x, |L x| ≤ 1 := (PositivePayoff.likelihood M).bounded
  obtain ⟨ha,ba⟩ := movingCut_test_bound M hf bf (r s)
  obtain ⟨hu,bu⟩ := movingCut_test_bound M (measurable_const (a := (1:ℝ)))
    (fun _ => abs_one.le) (r s)
  have hs' : s ∈ Icc 0 H := Ioo_subset_Icc_self hs
  have hE : RowL2 M E := by
    refine ⟨?_,S.liveTrimResidual_tendsto_of_hasDerivAt hrev hs hf bf hd⟩
    intro n
    obtain ⟨hm,B,hB⟩ := S.liveTrimResidual_regular n H hf bf
    exact MemLp.of_bound (hm.comp ((measurable_const (a := (⟨s,hs⟩ : Ioo (0:ℝ) H))).prodMk
      measurable_id)).aestronglyMeasurable B (ae_of_all _ (hB s hs))
  have hi {f : Point d → ℝ} (h : Measurable f) (b : ∀ x, |f x| ≤ 1) (n : ℕ) :
      Integrable (Z f n) (μ n) :=
    (reportValue_memLp_two S hrev q n).integrable_mul
      (reportValue_memLp_two S hrev (.record ⟨s,hs'⟩ f h ⟨_,b⟩) n)
  have hv (n) : Integrable (V n) (μ n) :=
    (reportValue_memLp_two S hrev q n).integrable_mul (hE.1 n)
  have hlim := (((reportField_limit S hrev q hs' hf bf).sub
    (((reportField_limit S hrev q hs' ha ba).sub
      ((reportField_limit S hrev q hs' hu bu).const_mul c)).add
        (report_cross_zero S hrev q hE))).const_mul (r s))
  rw [add_zero] at hlim
  rw [evidenceIntegrand,liveProjection,ite_eq_right hs.1.ne']
  apply hlim.congr
  intro n
  change r s * ((∫ ω, Z L n ω ∂μ n) - ((∫ ω, Z A n ω ∂μ n) -
    c * (∫ ω, Z U n ω ∂μ n) + ∫ ω, V n ω ∂μ n)) = _
  rw [← integral_const_mul,← integral_sub' (hi ha ba n) ((hi hu bu n).const_mul c),
    ← integral_add' ((hi ha ba n).sub ((hi hu bu n).const_mul c)) (hv n),
    ← integral_sub' (hi hf bf n) (((hi ha ba n).sub ((hi hu bu n).const_mul c)).add (hv n)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Z,V,E,c,L,evidenceCross,markedLiveFluctuation,Pi.sub_apply,Pi.add_apply,
    S.liveTrimResidual_eq n ω hs.1 hf bf]
  ring

end ParticleReview
