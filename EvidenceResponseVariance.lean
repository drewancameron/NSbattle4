module

public import EvidenceResponse
public import EvidenceResponseCovariance
public import EvidenceLikelihoodVariance
public import EvidencePositiveEvolution

/-! # G5.61 and nondegeneracy of completed evidence -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d m n : ℕ}

/-- G5.61 for two completed evidence observations. The initial responses are
centered under the full prior, and each birth is centered under its live law.
The exact-width comparison identifies this same covariance for the challenge
statistic. -/
theorem limitCov_evidence_eq_response (M : Model d) (F : Tests M m n) {t v : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    limitCov M F t .evidence v .evidence =
      testCov (fun h => ∫ x, h x ∂M.prior) (evidenceResponse M 0 t) (evidenceResponse M 0 v) +
      ∫ s in Ioo 0 (min t v),
        testCov (fluidLiveMean M s) (evidenceResponse M s t) (evidenceResponse M s v) := by
  have he {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      projectedEvidenceResponse M a b = evidenceResponse M a b :=
    funext fun x => (evidenceResponse_eq_projected M ha hab x).symm
  rw [limitCov_evidence_projected, he le_rfl ht, he le_rfl hv]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change testCov _ (projectedEvidenceResponse M s t) (projectedEvidenceResponse M s v) = _
  rw [he hs.1.le (hs.2.le.trans (min_le_left _ _)), he hs.1.le (hs.2.le.trans (min_le_right _ _))]

/-- Absolute integrability of the cross-time birth covariance in G5.61. -/
theorem integrableOn_evidenceResponse_birthCov (M : Model d) {t v : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    IntegrableOn (fun s => testCov (fluidLiveMean M s) (evidenceResponse M s t)
      (evidenceResponse M s v)) (Ioo 0 (min t v)) := by
  let u (s : ℝ) := max 0 (min (min t v) s)
  have hu : Measurable u := measurable_const.max (measurable_const.min measurable_id)
  have ub (s) : u s ≤ min t v := max_le (le_min ht hv) (min_le_left _ s)
  have hu0 (s : ℝ) : 0 ≤ u s := le_max_left _ _
  have h₁ := boundedBorel_evidenceResponse M hu hu0 (fun s => (ub s).trans (min_le_left _ _))
  have h₂ := boundedBorel_evidenceResponse M hu hu0 (fun s => (ub s).trans (min_le_right _ _))
  have hcov := ((h₁.mul h₂).fluid M hu ub).sub ((h₁.fluid M hu ub).mul (h₂.fluid M hu ub))
  obtain ⟨C,hC⟩ := hcov.bound
  apply IntegrableOn.congr_fun (IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    hcov.meas.aestronglyMeasurable C (ae_of_all _ hC)) _ measurableSet_Ioo
  intro s hs
  have he : u s = s := by simp [u, min_eq_right hs.2.le, max_eq_right hs.1.le]
  simp only [testCov, he]

/-- C1 (77). For positive horizons the birth contribution alone has strictly
positive variance under the physical finite-walk model. -/
theorem evidenceResponse_birthVariance_pos (M : Model d) {t : ℝ} (ht : 0 < t) :
    0 < ∫ s in Ioo 0 t, testCov (fluidLiveMean M s) (evidenceResponse M s t) (evidenceResponse M s t) := by
  have h := boundedBorel_evidenceResponse M (s := fun s : ClockInterval t => (s : ℝ))
    measurable_subtype_coe (fun s => s.2.1) (fun s => s.2.2)
  have hm (s : ℝ) (hs : s ∈ Ioo 0 t) : Measurable (evidenceResponse M s t) :=
    h.meas.comp (measurable_const (a := (⟨s,hs.1.le,hs.2.le⟩ : ClockInterval t)) |>.prodMk measurable_id)
  obtain ⟨B,hB⟩ := h.bound
  apply birthVariance_integral_pos M ht hm
    ⟨B,fun s hs x => hB (⟨s,hs.1.le,hs.2.le⟩,x)⟩ _
    (fun x => (tendstoUniformly_evidenceResponse_terminal M ht).tendsto_at x)
  simpa using integrableOn_evidenceResponse_birthCov M ht.le ht.le

/-- The scalar variance in the evidence CLT is strictly positive at every
nonnegative deterministic horizon, including the initial sample mean. -/
theorem limitCov_evidence_pos (M : Model d) (F : Tests M m n) {t : ℝ} (ht : 0 ≤ t) :
    0 < limitCov M F t .evidence t .evidence := by
  rw [limitCov_evidence_eq_response M F ht ht, min_self]
  rcases ht.eq_or_lt with he | ht
  · subst t
    have he : evidenceResponse M 0 0 = M.likelihood := funext fun x => by simp [evidenceResponse, r]
    simpa [he] using likelihood_priorVariance_pos M
  have h := boundedBorel_evidenceResponse M (A := Unit) (s := fun _ => 0)
    measurable_const (fun _ => le_rfl) (fun _ => ht.le)
  have h0 := h.comp (g := fun x : Point d => ((),x)) (measurable_const.prodMk measurable_id)
  have h₂ : MemLp (evidenceResponse M 0 t) 2 M.prior :=
    MemLp.of_bound h0.meas.aestronglyMeasurable h0.bound.choose (ae_of_all _ h0.bound.choose_spec)
  have hprior := testCov_sum_nonneg M.prior (k := 1) (fun _ => evidenceResponse M 0 t)
    (fun _ => 1) (fun _ => h₂)
  exact add_pos_of_nonneg_of_pos (by simpa using hprior) (evidenceResponse_birthVariance_pos M ht)

end NestedSampling
