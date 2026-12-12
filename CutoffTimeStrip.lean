module

public import AngularDisintegration
public import ShellChartGluing
public import HigherCutoffMoments

/-! # Integrated physical cutoff strips for one fixed Borel test (G4.26–27) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d : ℕ}

/-- G4.26. Compare two times in the strip directly, so the inverse clock is
only used on its actual range. This also works for endpoint mass values. -/
theorem volumeReal_cutoffTimeStrip_le (H a : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    volume.real ({s | |r s - a| ≤ η} ∩ Icc 0 H) ≤ 2 * exp H * η := by
  let S := {s | |r s - a| ≤ η} ∩ Icc 0 H
  have hsub {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : s - t ≤ 2 * exp H * η := by
    have hs' : |r s - a| ≤ η := hs.1
    have ht' : |r t - a| ≤ η := ht.1
    calc
      _ ≤ exp (s - t) - 1 := by linarith [Real.add_one_le_exp (s - t)]
      _ = exp s * (r t - r s) := by
        rw [mul_sub, r, r, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, sub_eq_add_neg s t]
      _ ≤ exp s * (2 * η) := mul_le_mul_of_nonneg_left (by
        linarith [(abs_le.mp hs').1,(abs_le.mp ht').2]) (exp_pos _).le
      _ ≤ exp H * (2 * η) := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs.2.2) (by positivity)
      _ = _ := by ring
  have h : volume S ≤ ENNReal.ofReal (2 * exp H * η) := by
    apply (Real.volume_le_diam S).trans
    refine Metric.ediam_le_of_forall_dist_le fun s hs t ht => ?_
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hsub ht hs], hsub hs ht⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Fubini for the deterministic strip envelope, before taking any supremum
over tests. The bound integrates against the original physical prior. -/
theorem integrated_prior_timeStrip_le (M : Model d) (H : ℝ) {η : ℝ} (hη : 0 ≤ η)
    {g : Point d → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    let F (s : ℝ) (x : Point d) := if |r s - M.mass x| ≤ η then |g x| else 0
    IntegrableOn (fun s => ∫ x, F s x ∂M.prior) (Icc 0 H) ∧
    (∫ s in Icc 0 H, ∫ x, F s x ∂M.prior) ≤ 2 * exp H * η * ∫ x, |g x| ∂M.prior := by
  intro F
  let μ := volume.restrict (Icc 0 H)
  have hB := (abs_nonneg _).trans (hb 0)
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F r
    have hmass := M.measurable_mass
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hi : Integrable (Function.uncurry F) (μ.prod M.prior) := by
    refine .of_bound hm.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, F, Real.norm_eq_abs]
    split <;> simp [hb,hB]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, ← integral_const_mul]
  have hg' : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
  refine integral_mono hi.integral_prod_right (hg'.abs.const_mul _) (fun x => ?_)
  let S := {s | |r s - M.mass x| ≤ η}
  have hS : MeasurableSet S := by
    unfold S r
    exact measurableSet_le (by fun_prop) measurable_const
  change (∫ s, S.indicator (fun _ => |g x|) s ∂μ) ≤ _
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, show μ = volume.restrict (Icc 0 H) from rfl,
    measureReal_restrict_apply hS]
  exact mul_le_mul_of_nonneg_right (volumeReal_cutoffTimeStrip_le H (M.mass x) hη) (abs_nonneg _)

/-- Restricting the physical prior to a mass interval and integrating its
interior shell traces agree. No endpoint value of the trace is required. -/
theorem setIntegral_prior_eq_tau (M : Model d) {s : Set ℝ} (hs : MeasurableSet s)
    {g : Point d → ℝ} (hg : Measurable g) (hi : Integrable g M.prior) :
    (∫ x in M.mass ⁻¹' s, g x ∂M.prior) =
      ∫ a in (Subtype.val ⁻¹' s : Set (Ioo (0 : ℝ) 1)), tau M a g ∂(volume.comap Subtype.val) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  rw [M.setIntegral_prior_eq_massAngularTrace hm hs hg hi.integrableOn]
  exact integral_congr_ae (ae_of_all _ fun a => (M.tau_eq_massAngularTrace hm a g).symm)

/-- Half-open mass strip swept between the two strict cuts at event k. -/
def cutoffMassStrip (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : Set ℝ :=
  let q := currentMass M n ω k
  let b := r ((k:ℝ) / population n)
  Ico (min q b) (max q b)

theorem cutoffMassStrip_subset_timeStrip (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) {a : ℝ} (ha : a ∈ cutoffMassStrip M n ω (completed n s)) :
    |r s - a| ≤ (scaledCurrentCutoffGrid M n H ω + 1 / sqrt (population n)) / sqrt (population n) := by
  let N := population n
  let Q := scaledCurrentCutoffGrid M n H ω
  let q := currentMass M n ω (completed n s)
  let b := r ((completed n s:ℝ) / N)
  let η := (Q + 1 / sqrt N) / sqrt N
  have hN : 0 < N := by unfold N population; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hq : |q - r s| ≤ η := (le_div_iff₀' hroot).mpr
    (scaledCurrentCutoff_le_grid_add M n ω hs)
  have hb : |b - r s| ≤ η := by
    have hw : remainingWeight n (completed n s) = b := by simp [remainingWeight,b,N,r,population,neg_div]
    have hh := remainingWeight_sub_r_bounds n hs.1
    rw [hw] at hh
    rw [abs_of_nonneg hh.1]
    refine hh.2.trans ?_
    calc
      1 / N = (1 / sqrt N) / sqrt N := by field_simp; exact Real.sq_sqrt hN.le
      _ ≤ η := div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (scaledCurrentCutoffGrid_nonneg M n H ω)) hroot.le
  change a ∈ Ico (min q b) (max q b) at ha
  have hlo : r s - η ≤ a :=
    (le_min (by linarith [(abs_le.mp hq).1]) (by linarith [(abs_le.mp hb).1])).trans ha.1
  have hhi : a ≤ r s + η := ha.2.le.trans
    (max_le (by linarith [(abs_le.mp hq).2]) (by linarith [(abs_le.mp hb).2]))
  change |r s - a| ≤ η
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The absolute prior contribution of one strict-cut strip at a grid point. -/
def cutoffStripMean (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (g : Point d → ℝ)
    (k : ℕ) : ℝ :=
  (r ((k:ℝ) / population n))⁻¹ *
    ∫ x in M.mass ⁻¹' cutoffMassStrip M n ω k, |g x| ∂M.prior

/-- G4.27 in prior coordinates, pathwise for every prefix and one fixed test. -/
theorem integrated_cutoffStripMean_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g) {B : ℝ}
    (hb : ∀ x, |g x| ≤ B) :
    IntegrableOn (fun s => cutoffStripMean M n ω g (completed n s)) (Icc 0 t) ∧
    sqrt (population n) * (∫ s in Icc 0 t, cutoffStripMean M n ω g (completed n s)) ≤
      2 * exp (2 * H) * (scaledCurrentCutoffGrid M n H ω + 1 / sqrt (population n)) *
        ∫ x, |g x| ∂M.prior := by
  let N := population n
  let Q := scaledCurrentCutoffGrid M n H ω
  let η := (Q + 1 / sqrt N) / sqrt N
  let F (s : ℝ) (x : Point d) := if |r s - M.mass x| ≤ η then |g x| else 0
  let Z := fun s => cutoffStripMean M n ω g (completed n s)
  have hN : 0 < N := by unfold N population; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hQ : 0 ≤ Q := scaledCurrentCutoffGrid_nonneg M n H ω
  have hη : 0 ≤ η := by unfold η; positivity
  obtain ⟨hi,hle⟩ := integrated_prior_timeStrip_le M t hη hg hb
  have hZ : Measurable Z := (measurable_of_countable (cutoffStripMean M n ω g)).comp
    (show Measurable (completed n) from (measurable_const.mul measurable_id).nat_floor)
  have hpos (s) : 0 ≤ Z s := mul_nonneg (inv_nonneg.mpr (exp_pos _).le)
    (integral_nonneg fun _ => abs_nonneg _)
  have hdom : ∀ᵐ s ∂volume.restrict (Icc 0 t), Z s ≤ exp H * ∫ x, F s x ∂M.prior := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    let S := M.mass ⁻¹' cutoffMassStrip M n ω (completed n s)
    have hS : MeasurableSet S := M.measurable_mass measurableSet_Ico
    have hs' : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans ht.2⟩
    have hw : (r ((completed n s:ℝ) / population n))⁻¹ ≤ exp H := by
      rw [r, Real.exp_neg, inv_inv, exp_le_exp]
      refine le_trans ((div_le_iff₀ hN).mpr ?_) hs'.2
      simpa [completed,N,mul_comm] using Nat.floor_le (mul_nonneg hN.le hs.1)
    have hg' : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
    have htime : MeasurableSet {x | |r s - M.mass x| ≤ η} := by
      have := M.measurable_mass
      exact measurableSet_le (by fun_prop) measurable_const
    have hF : Integrable (F s) M.prior := hg'.abs.indicator htime
    refine mul_le_mul hw ?_ (integral_nonneg fun _ => abs_nonneg _) (exp_pos _).le
    rw [← integral_indicator hS]
    apply integral_mono (hg'.abs.indicator hS) hF
    intro x
    by_cases hx : x ∈ S
    · have he : |r s - M.mass x| ≤ η := cutoffMassStrip_subset_timeStrip M n ω hs' hx
      rw [indicator_of_mem hx]
      exact (ite_eq_left he).symm.le
    · rw [indicator_of_notMem hx]
      unfold F
      split <;> positivity
  have hi' : Integrable (fun s => exp H * ∫ x, F s x ∂M.prior) (volume.restrict (Icc 0 t)) :=
    Integrable.const_mul hi _
  have hZi : IntegrableOn Z (Icc 0 t) :=
    hi'.mono' hZ.aestronglyMeasurable (by simpa only [Real.norm_of_nonneg (hpos _)] using hdom)
  refine ⟨hZi, (mul_le_mul_of_nonneg_left (integral_mono_ae hZi hi' hdom) hroot.le).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (exp_pos H).le) hroot.le).trans
  have hπ : 0 ≤ ∫ x, |g x| ∂M.prior := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ sqrt N * (exp H * (2 * exp H * η * ∫ x, |g x| ∂M.prior)) := by
      gcongr
      exact ht.2
    _ = _ := by
      change _ = 2 * exp (2 * H) * (Q + 1 / sqrt N) * _
      rw [two_mul H, exp_add]
      unfold η
      field_simp


/-- G4.27 in physical shell coordinates. The endpoint convention on the
half-open interval matches the difference of the strict cuts exactly. -/
theorem integrated_cutoffShellStrip_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {g : Point d → ℝ} (hg : Measurable g) {B : ℝ}
    (hb : ∀ x, |g x| ≤ B) :
    sqrt (population n) * (∫ s in Icc 0 t, (r ((completed n s:ℝ) / population n))⁻¹ *
      ∫ a in (Subtype.val ⁻¹' cutoffMassStrip M n ω (completed n s) : Set (Ioo (0:ℝ) 1)),
        tau M a (fun x => |g x|) ∂(volume.comap Subtype.val)) ≤
      2 * exp (2 * H) * (scaledCurrentCutoffGrid M n H ω + 1 / sqrt (population n)) *
        ∫ x, |g x| ∂M.prior := by
  have hi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
  have he (s : ℝ) := setIntegral_prior_eq_tau M (s := cutoffMassStrip M n ω (completed n s))
    measurableSet_Ico (g := fun x => |g x|) (by fun_prop) hi.abs
  simp_rw [← he]
  exact (integrated_cutoffStripMean_le M n ω ht hg hb).2

end NestedSampling
