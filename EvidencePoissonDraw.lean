module

public import EvidencePoissonPath
public import EvidencePoissonTimes
public import EvidenceFittedResponse

/-! # C1 (44)–(49). Conditional expectation of an evidence response draw

The law of ordered times is the rate-one Janossy law. Integrals are nested
in sampling order, allowing the dimension of the walk noise to depend on
the count. The fitting sample and initial position remain fixed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_poissonWord (M : Model d) {a : ℝ → ℝ} (ha : Measurable a)
    {f : Point d → ℝ} (hf : Measurable f) (x : Point d) :
    Measurable (fun u : PoissonTimes => curveWord M (a ∘ u.2) (List.finRange u.1) f x) := by
  apply measurable_poissonTimes_iff.mpr
  intro k
  have hm : Measurable (fun u : Fin k → ℝ =>
      curveWord M (a ∘ u) (List.finRange k) f x) :=
    (measurable_curveWord_param M (v := fun u : Fin k → ℝ => a ∘ u)
      (fun i => ha.comp (measurable_pi_apply i)) _ (f := fun _ => f)
      (hf.comp measurable_snd)).comp (measurable_id.prodMk measurable_const)
  exact hm

theorem integral_poissonWord (M : Model d) {s t : ℝ} (hst : s ≤ t)
    {a : ℝ → ℝ} (ha : Measurable a) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) (x : Point d) :
    (∫ u : PoissonTimes, curveWord M (a ∘ u.2) (List.finRange u.1) f x
        ∂poissonTimesLaw s t) =
      Real.exp (-(t-s)) * curveEvolution M a s t f x := by
  rw [integral_poissonTimesLaw hst (measurable_poissonWord M ha hf x)
    (fun u => abs_curveWord_le M _ _ hb x)]
  congr 1
  apply tsum_congr
  intro n
  cases n with
  | zero =>
    have he : timeSimplex 0 s t = univ := by ext; simp [timeSimplex, StrictMono]
    simp [he, curveEvolutionTerm, curveWord, measureReal_def, volume_pi]
  | succ n => rfl

private theorem measurable_fittedCurve (M : Model d) (X : Fin m → Point d) :
    Measurable (fittedMass M X ∘ r) :=
  measurable_fittedMass M measurable_const (Real.measurable_exp.comp measurable_id.neg)

/-- C1 (44)–(45). The Poisson count and ordered times are mixed jointly.
The exponential path weight exactly cancels the Janossy density. -/
theorem integral_poissonPath (M : Model d) (X : Fin m → Point d) {s t : ℝ} (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) (x : Point d) :
    (∫ u : PoissonTimes, ∫ w, Real.exp (t-s) * fittedPath M X u.2 f x w
        ∂fittedPathLaw M u.1 ∂poissonTimesLaw s t) =
      curveEvolution M (fittedMass M X ∘ r) s t f x := by
  simp only [integral_const_mul, integral_fittedPath M X _ hf hb]
  rw [integral_poissonWord M hst (measurable_fittedCurve M X) hf hb, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- C1 (47). The supplied forcing time is sampled uniformly in (s,H).
The factor exp(t-s) r t has been simplified to r s. -/
def fittedEvidenceDraw (M : Model d) (X : Fin m → Point d) (s H t : ℝ) (x : Point d)
    (u : Fin k → ℝ) (w : FittedForcingNoise M k) : ℝ :=
  r s * M.likelihood x + (H-s) * r s * fittedPathIncrement M X t x u w

theorem measurable_fittedEvidenceDraw (M : Model d) {X : Ω → Fin m → Point d} {s H t : Ω → ℝ}
    {x : Ω → Point d} {u : Ω → Fin k → ℝ} {w : Ω → FittedForcingNoise M k}
    (hX : Measurable X) (hs : Measurable s) (hH : Measurable H) (ht : Measurable t)
    (hx : Measurable x) (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun ω => fittedEvidenceDraw M (X ω) (s ω) (H ω) (t ω) (x ω) (u ω) (w ω)) :=
  ((Real.measurable_exp.comp hs.neg).mul (M.toSamplerData.likelihood_measurable.comp hx)).add
    (((hH.sub hs).mul (Real.measurable_exp.comp hs.neg)).mul
      (measurable_fittedPathIncrement M hX ht hx hu hw))

theorem abs_fittedEvidenceDraw_le (M : Model d) (X : Fin m → Point d) {s H : ℝ}
    (hs : 0 ≤ s) (hsH : s ≤ H) (t : ℝ) (x : Point d)
    (u : Fin k → ℝ) (w : FittedForcingNoise M k) :
    |fittedEvidenceDraw M X s H t x u w| ≤ 1 + H := by
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hp : 0 ≤ r s := (Real.exp_pos _).le
  unfold fittedEvidenceDraw
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (mul_nonneg hp (M.likelihood_pos _).le), abs_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hsH) hp)]
  have hi := abs_fittedPathIncrement_le M X t x u w
  have hL := M.likelihood_le_one x
  have hl := M.likelihood_pos x
  have ht := sub_le_self H hs
  have hH := hs.trans hsH
  calc
    _ ≤ 1 * 1 + H * 1 * 1 := by gcongr
    _ = _ := by ring

private theorem integral_walks (M : Model d) (X : Fin m → Point d)
    (s H t : ℝ) (x : Point d) (u : Fin k → ℝ) :
    (∫ w, fittedEvidenceDraw M X s H t x u w ∂fittedForcingLaw M k) =
      r s * M.likelihood x + (H-s) * r s *
        curveWord M ((fittedMass M X ∘ r) ∘ u) (List.finRange k)
          (evidenceForcingAtMass M (fittedMass M X (r t))) x := by
  have hi : Integrable (fittedPathIncrement M X t x u) (fittedForcingLaw M k) :=
    .of_bound (measurable_fittedPathIncrement M measurable_const measurable_const measurable_const
      measurable_const measurable_id).aestronglyMeasurable 1
        (ae_of_all _ (abs_fittedPathIncrement_le M X t x u))
  unfold fittedEvidenceDraw
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_fittedPathIncrement]

private theorem measurable_forcingAt (M : Model d) (a : ℝ) :
    Measurable (evidenceForcingAtMass M a) := by
  convert (measurable_evidenceForcingAtMass M).comp
    ((measurable_const (a := a)).prodMk (measurable_id (α := Point d))) using 1
  funext y
  rfl

/-- C1 (47), averaging the walks and the ordered times while fixing the
forcing time. The seed of the final replacement is the surviving endpoint. -/
theorem integral_fittedEvidenceDraw_at_time (M : Model d) (X : Fin m → Point d)
    {s t : ℝ} (hst : s ≤ t) (H : ℝ) (x : Point d) :
    (∫ u : PoissonTimes, ∫ w, fittedEvidenceDraw M X s H t x u.2 w
        ∂fittedForcingLaw M u.1 ∂poissonTimesLaw s t) =
      r s * M.likelihood x + (H-s) * weightedCurveForcing M (fittedMass M X ∘ r) s t x := by
  let a := fittedMass M X ∘ r
  let f := evidenceForcingAtMass M (a t)
  let G := fun u : PoissonTimes => curveWord M (a ∘ u.2) (List.finRange u.1) f x
  have hf := measurable_forcingAt M (a t)
  have hb : ∀ y, |f y| ≤ 1 := abs_evidenceForcingAtMass_le_one M (a t)
  have hμ := isProbabilityMeasure_poissonTimesLaw hst
  have hG : Integrable G (poissonTimesLaw s t) :=
    .of_bound (measurable_poissonWord M (measurable_fittedCurve M X) hf x).aestronglyMeasurable
      1 (ae_of_all _ fun _ => abs_curveWord_le M _ _ hb x)
  have he : (∫ u, G u ∂poissonTimesLaw s t) = Real.exp (-(t-s)) * curveEvolution M a s t f x :=
    integral_poissonWord M hst (measurable_fittedCurve M X) hf hb x
  simp only [integral_walks]
  change (∫ u, r s * M.likelihood x + (H-s) * r s * G u ∂poissonTimesLaw s t) = _
  rw [integral_add (integrable_const _) (hG.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, he]
  have hr : r s * Real.exp (-(t-s)) = r t := by
    rw [r, ← Real.exp_add, show -s + -(t-s) = -t by ring]
    rfl
  rw [mul_assoc (H-s), ← mul_assoc (r s), hr]
  rfl

private theorem uniform_affine_integral {s H : ℝ} (hsH : s ≤ H) (f : ℝ → ℝ) :
    (H-s) * (∫ v, f (s + (H-s)*v) ∂unitDraw) = ∫ t in Ioo s H, f t := by
  rw [unitDraw, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero,
    mul_one, add_sub_cancel, intervalIntegral.integral_of_le hsH, integral_Ioc_eq_integral_Ioo]

/-- C1 (48), for each fixed calibration and starting position. A single
uniform chooses the forcing time, followed by the ordered Poisson times and
independent walk noise. The identity includes s = H. -/
theorem integral_fittedEvidenceDraw (M : Model d) (X : Fin m → Point d) {s H : ℝ}
    (hsH : s ≤ H) (x : Point d) :
    (∫ v, ∫ u : PoissonTimes, ∫ w, fittedEvidenceDraw M X s H (s + (H-s)*v) x u.2 w
        ∂fittedForcingLaw M u.1 ∂poissonTimesLaw s (s + (H-s)*v) ∂unitDraw) =
      curveEvidenceResponse M (fittedMass M X ∘ r) s H x := by
  let a := fittedMass M X ∘ r
  let t := fun v : ℝ => s + (H-s)*v
  let F := fun u => weightedCurveForcing M a s u x
  have hm : Measurable F := measurable_weightedCurveForcing M (a := fun _ : ℝ => a)
    ((measurable_fittedCurve M X).comp measurable_snd) measurable_const measurable_id measurable_const
  have ht : Measurable t := measurable_const.add (measurable_const.mul measurable_id)
  have hs : ∀ᵐ v ∂unitDraw, s ≤ t v :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hv =>
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hsH) hv.1.le)
  have hi : Integrable (fun v => F (t v)) unitDraw :=
    .of_bound (hm.comp ht).aestronglyMeasurable (r s)
      (hs.mono fun _ h => abs_weightedCurveForcing_le M a h x)
  calc
    _ = ∫ v, r s * M.likelihood x + (H-s) * F (t v) ∂unitDraw :=
      integral_congr_ae (hs.mono fun _ h => integral_fittedEvidenceDraw_at_time M X h H x)
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
      exact congrArg (r s * M.likelihood x + ·) (uniform_affine_integral hsH F)

end NestedSampling
