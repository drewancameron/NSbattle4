module

public import ParticleLatePosteriorScore
public import PosteriorStudentization

/-! # Studentized posterior contrasts at arbitrarily late indices

The limiting variance comes from the normalized influence mark. We
obtain the ratio CLT by Slutsky's theorem and replace both coefficients
in the G3 score by the values from the selected prefix. This uses no
independence or lower bound on the speed at which the tolerance vanishes.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {B V : ℝ} {k : EventRule M}

structure LatePosteriorLimits (f : Point d → ℝ) (k : EventRule M) (V : ℝ) : Prop where
  mark : LateMarkLimits (.gaussian M) (posteriorInfluence M f)
    (fun n ω => gridTotal (.gaussian M) (posteriorInfluence M f) n ω (k n ω)) k V
  clt : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
    (gridPosterior (.gaussian M) f n ω (k n ω) - posteriorMean M f))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal)
  fit : PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V
  pivot : 0 < V → TendstoInDistribution (fun n ω =>
    (gridPosterior (.gaussian M) f n ω (k n ω) - posteriorMean M f) /
      (Real.sqrt (gridPosteriorVariance M f n ω (k n ω)) / Real.sqrt (population n)))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

private theorem posterior_clt (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hz : PosteriorConsistent M
      (fun n ω => gridTotal (.gaussian M) M.likelihood n ω (k n ω)) M.evidence)
    (h : LateMarkLimits (.gaussian M) (posteriorInfluence M f)
      (fun n ω => gridTotal (.gaussian M) (posteriorInfluence M f) n ω (k n ω)) k V) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (gridPosterior (.gaussian M) f n ω (k n ω) - posteriorMean M f))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have ha := (PosteriorConsistent.const M M.evidence).mul (hz.inv hZ.ne')
  have hw := continuous_comp_slutsky_rows (g := fun y : ℝ × ℝ => y.1 * y.2)
    (by fun_prop) h.clt ha.meas ha.tends
  have he (n) (ω : Noise M.toSamplerData n) : Real.sqrt (population n) *
      (gridTotal (.gaussian M) (posteriorInfluence M f) n ω (k n ω) - 0) *
      (M.evidence * (gridTotal (.gaussian M) M.likelihood n ω (k n ω))⁻¹) =
      Real.sqrt (population n) *
        (gridPosterior (.gaussian M) f n ω (k n ω) - posteriorMean M f) := by
    rw [posteriorInfluence_total,sub_zero]
    have hz' := (gridTotal_likelihood_pos (.gaussian M) n ω (k n ω)).ne'
    field_simp
  simpa only [posteriorInfluence_integral M hf bf,he,mul_inv_cancel₀ hZ.ne',mul_one] using hw

/-- Both of the fitted coefficients are random. Polarization uses only
fixed marks, so consistency of the three diagonal fits suffices. -/
private theorem posterior_fit (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω)
    (hz : PosteriorConsistent M
      (fun n ω => gridTotal (.gaussian M) M.likelihood n ω (k n ω)) M.evidence)
    (hp : PosteriorConsistent M
      (fun n ω => gridPosterior (.gaussian M) f n ω (k n ω)) (posteriorMean M f))
    (h : LateMarkLimits (.gaussian M) (posteriorInfluence M f)
      (fun n ω => gridTotal (.gaussian M) (posteriorInfluence M f) n ω (k n ω)) k V) :
    PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have ha := (PosteriorConsistent.const M M.evidence).mul (hz.inv hZ.ne')
  have hb := ((PosteriorConsistent.const M (posteriorMean M f)).sub hp).mul (hz.inv hZ.ne')
  have hg := posteriorInfluence_bb M hf bf
  have hL := EvidenceBounds.likelihood M
  let U := fun g n ω => lateCov (.gaussian M) g g n ω (k n ω) (k n ω)
  have hU {g : Point d → ℝ} (bg : EvidenceBounds.BB g) : ∃ v, PosteriorConsistent M (U g) v := by
    obtain ⟨v,hw⟩ := (gaussian_uniformLate M bg.meas bg.bound.choose_spec).marked
      (RefreshSchedule.gaussian_reversible M) bg.meas bg.bound.choose_spec hm hl
    exact ⟨v,fun n => measurable_g3TotalCov_at_index (.gaussian M) bg.meas bg.meas n (hm n),
      hw.fit⟩
  have hx : PosteriorConsistent M (U (posteriorInfluence M f)) V :=
    ⟨fun n => measurable_g3TotalCov_at_index (.gaussian M) hg.meas hg.meas n (hm n),h.fit⟩
  obtain ⟨_,hy⟩ := hU hL
  obtain ⟨_,hs⟩ := hU (hg.add hL)
  have hw := (((ha.mul ha).mul hx).add ((hb.mul hb).mul hy)).add
    ((ha.mul hb).mul ((hs.sub hx).sub hy))
  simp only [gridPosteriorVariance_eq]
  simpa only [mul_inv_cancel₀ hZ.ne',sub_self,zero_mul,mul_zero,one_mul,add_zero] using hw

theorem measurable_gridPosterior_index (hf : Measurable f)
    (hm : ∀ n, Measurable (k n)) (n : ℕ) :
    Measurable (fun ω => gridPosterior (.gaussian M) f n ω (k n ω)) := by
  let F := fun z : Noise M.toSamplerData n × ℕ => gridPosterior (.gaussian M) f n z.1 z.2
  have hF : Measurable F :=
    measurable_from_prod_countable_left (f := F) (measurable_gridPosterior (.gaussian M) hf n)
  change Measurable (F ∘ fun ω => (ω, k n ω))
  exact hF.comp (measurable_id.prodMk (hm n))

/-- The event may inspect the entire row. It must eventually be beyond
each fixed integer horizon on every stream. -/
theorem gaussian_late_posterior (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    ∃ V, LatePosteriorLimits M f k V := by
  have hg := posteriorInfluence_bb M hf bf
  obtain ⟨V,h⟩ := (gaussian_uniformLate M hg.meas hg.bound.choose_spec).marked
    (RefreshSchedule.gaussian_reversible M) hg.meas hg.bound.choose_spec hm hl
  have hz : PosteriorConsistent M
      (fun n ω => gridTotal (.gaussian M) M.likelihood n ω (k n ω)) M.evidence := by
    have he : (fun n ω => gridTotal (.gaussian M) M.likelihood n ω (k n ω)) = evidenceAt M k := by
      funext n ω
      exact RefreshSchedule.gaussian_total M n ω (k n ω)
    rw [he]
    exact PosteriorConsistent.of_clt (gaussian_late_evidence M hm hl).1
      (gaussian_late_law M hm hl).clt
  have hw := posterior_clt M hf bf hz h
  have hp : PosteriorConsistent M
      (fun n ω => gridPosterior (.gaussian M) f n ω (k n ω)) (posteriorMean M f) :=
    PosteriorConsistent.of_clt (measurable_gridPosterior_index M hf hm) hw
  have hc := posterior_fit M hf bf hm hl hz hp h
  refine ⟨V,h,hw,hc,fun hv => ?_⟩
  simpa only [div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
    studentized_gaussian_rows hv hw hc.meas hc.tends

/-- The first strict uncapped likelihood hit at any shrinking rate. -/
theorem shrinking_posterior_all (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ V, LatePosteriorLimits M f (fun n ω => stopIndex M.toSamplerData n ω (δ n)) V :=
  gaussian_late_posterior M hf bf (fun _ => measurable_stopIndex ..)
    (gaussian_late_stop M hδ hd)

end ParticleReview.Shrinking
