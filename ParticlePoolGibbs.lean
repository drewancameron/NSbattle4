module

public import ParticlePoolExact
public import ParticlePoolEnvelope
public import ParticlePoolSection
public import ParticlePoolEndpoint

/-! # Exact and finite redraws of the same coordinate

The exact section law is a jointly measurable probability kernel in the
cut and the seed, including at null sections. The finite implementation
has an explicit pointwise error relative to this law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Pool

variable {W X : Type} [MeasurableSpace W] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {z f : W × X → ℝ}

/-- The new second coordinate at a specified cut. -/
def gibbs (hz : Measurable z) : Kernel (ℝ × W × X) X where
  toFun t := law μ z t.1 t.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    let u (q : W × X) := B.indicator (1 : X → ℝ) q.2
    have hp : Measurable (fun p : (ℝ × W × X) × X => ind z p.1.1 (p.1.2.1,p.2)) :=
      Measurable.ite (measurableSet_lt (hz.comp (measurable_fst.snd.fst.prodMk
        measurable_snd)) measurable_fst.fst) measurable_const measurable_const
    have hq : Measurable (fun t : ℝ × W × X => secMass μ z t.1 t.2.1) :=
      (hp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    have hu : Measurable u := (measurable_one.indicator hB).comp measurable_snd
    have hg : Measurable (fun t : ℝ × W × X => part μ z t.1 u t.2.1) :=
      ((hp.mul (hu.comp (measurable_fst.snd.fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'
        (ν := μ)).measurable
    have h : Measurable (fun t : ℝ × W × X => sec μ z t.1 u t.2) :=
      Measurable.ite (measurableSet_eq_fun hq measurable_const) (hu.comp measurable_snd) (hg.div hq)
    have he (t : ℝ × W × X) : law μ z t.1 t.2 B = ENNReal.ofReal (sec μ z t.1 u t.2) := by
      let := isProbabilityMeasure_law μ hz t.1 t.2
      rw [← show (law μ z t.1 t.2).real B = sec μ z t.1 u t.2 from law_real μ hz _ _ hB,
        ofReal_measureReal]
    simp_rw [he]
    exact h.ennreal_ofReal

instance (hz : Measurable z) : IsMarkovKernel (gibbs μ hz) :=
  ⟨fun t => isProbabilityMeasure_law μ hz t.1 t.2⟩

theorem redraw_mass (hz : Measurable z) (a : ℝ) (p : W × X) :
    mass (Menu.redrawSnd μ p) z a = secMass μ z a p.1 := by
  have hi : Measurable (fun y => if z y < a then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hz measurable_const) measurable_const measurable_const
  have hp : Measurable (replace p) := measurable_prodMk_left
  rw [← replace_law,mass,integral_map hp.aemeasurable hi.aestronglyMeasurable]
  rfl

theorem sec_eq_sectionMean (hz : Measurable z) (hf : Measurable f) (a : ℝ) (p : W × X) :
    sec μ z a f p = sectionMean (Menu.redrawSnd μ p) z a f p := by
  have h (g : W × X → ℝ) (hg : Measurable g) :
      (∫ y, if z y < a then g y else 0 ∂Menu.redrawSnd μ p) = part μ z a g p.1 := by
    have hi : Measurable (fun y => if z y < a then g y else 0) :=
      Measurable.ite (measurableSet_lt hz measurable_const) hg measurable_const
    have hp : Measurable (replace p) := measurable_prodMk_left
    rw [← replace_law,integral_map hp.aemeasurable hi.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hlt : z (p.1,y) < a <;> simp [ind,replace,hlt]
  rw [sectionMean,redraw_mass μ hz,h f hf,sec]

theorem sample_bias (m : ℕ) (hz : Measurable z) (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (a : ℝ) (p : W × X) :
    (∫ y, f y ∂(blockLaw μ m).map (sample m z replace a p)) -
      (∫ y, f (p.1,y) ∂gibbs μ hz (a,p)) =
        hold m (secMass μ z a p.1) * (f p - sec μ z a f p) := by
  have hh := implements_sample m hz (g := replace)
    (measurable_fst.fst.prodMk measurable_snd) (replace_law μ)
  rw [hh.law a p f hf hb,show gibbs μ hz (a,p) = law μ z a p from rfl,
    integral_law μ hz a hf,sec_eq_sectionMean μ hz hf,op_bias _ _ hz hf hb]
  rw [redraw_mass μ hz]

/-- Integrate the conditional total variation against the smaller
unnormalised strict prior. There is no minimum section width. -/
theorem gibbs_strip (ν : Measure W) [IsProbabilityMeasure ν] (hz : Measurable z)
    (hu : (ν.prod μ).map z = unitDraw) {a b : ℝ} (hab : a ≤ b) :
    (∫ w, secMass μ z a w * gap μ z a b w ∂ν) ≤ b - a := by
  apply integral_secMass_mul_gap_le_sub ν μ hz hab
  rw [mass_sub_mass _ hz hab]
  exact strip_uniform hz hu hab

end ParticleReview.Pool
