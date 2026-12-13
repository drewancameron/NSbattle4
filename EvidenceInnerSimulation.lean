module

public import EvidenceWalkStream
public import EvidencePoissonWaiting

/-! # C1 (47)–(49). A single independent noise law for every response draw -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- One forcing uniform, exponential waits, the iid walk stream and a
separate final walk. No component depends on the calibration or the run. -/
abbrev EvidenceInnerNoise (M : Model d) := ℝ × (ℕ → ℝ) × EvidenceWalkStream M

abbrev evidenceInnerLaw (M : Model d) :=
  unitDraw.prod (poissonWaitLaw.prod (evidenceWalkStreamLaw M))

def evidenceInnerAtTime (M : Model d) (X : Fin m → Point d) (H s t : ℝ) (x : Point d)
    (w : (ℕ → ℝ) × EvidenceWalkStream M) : ℝ :=
  evidenceStreamDraw M X s H t x (poissonFromWaits s t w.1) w.2

private theorem measurable_evidenceInnerAtTime (M : Model d) {X : Ω → Fin m → Point d}
    {H s t : Ω → ℝ} {x : Ω → Point d} {w : Ω → (ℕ → ℝ) × EvidenceWalkStream M}
    (hX : Measurable X) (hH : Measurable H) (hs : Measurable s) (ht : Measurable t)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => evidenceInnerAtTime M (X ω) (H ω) (s ω) (t ω) (x ω) (w ω)) :=
  measurable_evidenceStreamDraw M hX hs hH ht hx (measurable_poissonFromWaits hs ht hw.fst) hw.snd

private theorem integral_evidenceInnerAtTime (M : Model d) (X : Fin m → Point d) {H s t : ℝ}
    (hs : s ∈ Icc 0 H) (hst : s ≤ t) (x : Point d) :
    (∫ w, evidenceInnerAtTime M X H s t x w ∂poissonWaitLaw.prod (evidenceWalkStreamLaw M)) =
      ∫ u : PoissonTimes, ∫ z, fittedEvidenceDraw M X s H t x u.2 z
        ∂fittedForcingLaw M u.1 ∂poissonTimesLaw s t := by
  have hp := poissonFromWaits_preserving hst
  have hi : Integrable (evidenceInnerAtTime M X H s t x)
      (poissonWaitLaw.prod (evidenceWalkStreamLaw M)) :=
    .of_bound (measurable_evidenceInnerAtTime M measurable_const measurable_const measurable_const
      measurable_const measurable_const measurable_id).aestronglyMeasurable (1+H)
        (ae_of_all _ fun _ => abs_fittedEvidenceDraw_le M X hs.1 hs.2 t x _ _)
  have hg : Measurable (fun p : PoissonTimes × EvidenceWalkStream M =>
      evidenceStreamDraw M X s H t x p.1 p.2) :=
    measurable_evidenceStreamDraw M measurable_const measurable_const measurable_const
      measurable_const measurable_const measurable_fst measurable_snd
  have hm : Measurable (fun u : PoissonTimes =>
      ∫ w, evidenceStreamDraw M X s H t x u w ∂evidenceWalkStreamLaw M) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := evidenceWalkStreamLaw M)).measurable
  rw [integral_prod _ hi]
  calc
    _ = ∫ u : PoissonTimes, ∫ w, evidenceStreamDraw M X s H t x u w
        ∂evidenceWalkStreamLaw M ∂poissonTimesLaw s t := by
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = _ := by simp only [integral_evidenceStreamDraw]

/-- C1 (47). Clamp the starting time outside [0,H] to obtain a globally
bounded Borel test for the product-space variance identities. -/
def evidenceInnerDraw (M : Model d) (X : Fin m → Point d) (H s : ℝ)
    (x : Point d) (w : EvidenceInnerNoise M) : ℝ :=
  let v := max 0 (min s H)
  evidenceInnerAtTime M X H v (v + (H-v)*w.1) x w.2

theorem measurable_evidenceInnerDraw (M : Model d) {X : Ω → Fin m → Point d}
    {H s : Ω → ℝ} {x : Ω → Point d} {w : Ω → EvidenceInnerNoise M}
    (hX : Measurable X) (hH : Measurable H) (hs : Measurable s)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => evidenceInnerDraw M (X ω) (H ω) (s ω) (x ω) (w ω)) := by
  have hv := (measurable_const (a := (0:ℝ))).max (hs.min hH)
  exact measurable_evidenceInnerAtTime M hX hH hv (hv.add ((hH.sub hv).mul hw.fst)) hx hw.snd

theorem abs_evidenceInnerDraw_le (M : Model d) (X : Fin m → Point d) {H : ℝ}
    (hH : 0 ≤ H) (s : ℝ) (x : Point d) (w : EvidenceInnerNoise M) :
    |evidenceInnerDraw M X H s x w| ≤ 1 + H :=
  abs_fittedEvidenceDraw_le M X (le_max_left _ _) (max_le hH (min_le_right s H)) _ x _ _

/-- Conditional unbiasedness on the same noise law for all starting times,
all starting points, and all calibrations, including ties. -/
theorem integral_evidenceInnerDraw (M : Model d) (X : Fin m → Point d) {s H : ℝ}
    (hs : s ∈ Icc 0 H) (x : Point d) :
    (∫ w, evidenceInnerDraw M X H s x w ∂evidenceInnerLaw M) =
      curveEvidenceResponse M (fittedMass M X ∘ r) s H x := by
  have hi : Integrable (evidenceInnerDraw M X H s x) (evidenceInnerLaw M) :=
    .of_bound (measurable_evidenceInnerDraw M measurable_const measurable_const measurable_const
      measurable_const measurable_id).aestronglyMeasurable (1+H)
        (ae_of_all _ (abs_evidenceInnerDraw_le M X (hs.1.trans hs.2) s x))
  rw [integral_prod _ hi, ← integral_fittedEvidenceDraw M X hs.2 x]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ v ∂unitDraw, v ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
    with v hv
  simp only [evidenceInnerDraw, min_eq_left hs.2, max_eq_right hs.1]
  exact integral_evidenceInnerAtTime M X hs (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hs.2) hv.1.le)) x

end NestedSampling
