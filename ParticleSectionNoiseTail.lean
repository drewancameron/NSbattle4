module

public import ParticleSectionNoise

/-! # Two-sided exponential tails for centred direct innovations -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {u : ℝ}

private theorem bounded_exp_integrable {A : Type} [MeasurableSpace A]
    {η : Measure A} [IsFiniteMeasure η] {g : A → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) (u : ℝ) :
    Integrable (fun x => exp (u * g x)) η := by
  refine .of_bound (measurable_const.mul hg).exp.aestronglyMeasurable (exp (|u| * B))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)))

theorem source_exp_step (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n k : ℕ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : |u| ≤ 1) :
    (∫ ζ, exp (u * source ρ μ z F f (k+1) ζ) ∂directLaw ρ μ n) ≤
      (∫ ζ, exp (u * source ρ μ z F f k ζ) ∂directLaw ρ μ n) * exp (u^2) := by
  let P := Slice.past z F (n := n) k
  let L := pastSource (n := n) (k := k) ρ μ z F f
  let G (t : Slice.Past X n k × DirectEvent Ω n) :=
    L t.1 + (f (freshBirth z F t.1.2 t.2) - directPrediction μ z F f t.1.2)
  have hP : Measurable P := Slice.measurable_past hz hF n k
  have hmap : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 k)) :=
    hP.prodMk measurable_snd.eval
  let η := (directLaw ρ μ n).map P
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  have hl : Measurable L := measurable_pastSource ρ μ hz hF hf n k
  have hg : Measurable G := (hl.comp measurable_fst).add
    ((hf.comp ((measurable_freshBirth hz hF n).comp
      (measurable_fst.snd.prodMk measurable_snd))).sub
        ((measurable_directPrediction μ hz hF hf n).comp measurable_fst.snd))
  have hi : Integrable (fun t => exp (u * L t)) η :=
    bounded_exp_integrable hl (abs_pastSource_le ρ μ z F hb) u
  have hj : Integrable (fun t => exp (u * G t)) (η.prod (directEventLaw μ n)) := by
    refine bounded_exp_integrable hg (B := 2 * (population n+k) + (1+1)) (fun t => ?_) u
    exact (abs_add_le ..).trans (add_le_add (abs_pastSource_le ρ μ z F hb t.1)
      ((abs_sub ..).trans (add_le_add (hb _) (abs_directPrediction_le μ z F hb _))))
  simp_rw [source_succ,source_eq_pastSource]
  change (∫ ζ, exp (u * G (P ζ,ζ.2 k)) ∂directLaw ρ μ n) ≤
    (∫ ζ, exp (u * L (P ζ)) ∂directLaw ρ μ n) * _
  have hG : Measurable (fun t => exp (u * G t)) := (measurable_const.mul hg).exp
  have hL : Measurable (fun t => exp (u * L t)) := (measurable_const.mul hl).exp
  rw [← integral_map hmap.aemeasurable hG.aestronglyMeasurable,
    ← integral_map hP.aemeasurable hL.aestronglyMeasurable,
    Slice.past_fresh ρ μ hz hF n k,integral_prod _ hj,← integral_mul_const]
  refine integral_mono hj.integral_prod_left (hi.mul_const _) fun t => ?_
  have he := centered_exp_le (directEventLaw μ n)
    (f := fun e => f (freshBirth z F t.2 e))
    (hf.comp (measurable_freshBirth hz hF n).of_uncurry_left) (fun _ => hb _) hu
  simp only [G,mul_add,exp_add,integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem source_exp (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n j : ℕ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : |u| ≤ 1) :
    (∫ ζ, exp (u * source ρ μ z F f j ζ) ∂directLaw ρ μ n) ≤
      exp ((population n + j) * u^2) := by
  induction j with
  | zero => simpa using source_exp_zero ρ μ z F n hf hb hu
  | succ j ih =>
    refine (source_exp_step ρ μ hz hF n j hf hb hu).trans
      ((mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,Nat.cast_succ]
    congr 1
    ring

omit [IsProbabilityMeasure ρ] in
theorem measurable_source (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (n j : ℕ) :
    Measurable (source (n := n) ρ μ z F f j) := by
  unfold source
  exact (((recordSum_measurable hz hf n j).comp
    (Slice.measurable_past hz hF n j)).sub measurable_const).sub
      (Finset.measurable_fun_sum _ fun i _ =>
        (measurable_directPrediction μ hz hF hf n).comp (Slice.measurable_past hz hF n i).snd)

/-- One signed test at one deterministic horizon, with no rank regularity
or balance assumption on the direct sampler. -/
theorem source_tail (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n j : ℕ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) (b : ℝ) :
    (directLaw ρ μ n).real {ζ | b ≤ |source ρ μ z F f j ζ|} ≤
      2 * exp ((population n + j) * u^2 - u*b) := by
  let S := source (n := n) ρ μ z F f j
  have hs (ζ) : |S ζ| ≤ 2 * (population n + j) := by
    unfold S
    rw [source_eq_pastSource]
    exact abs_pastSource_le ρ μ z F hb _
  have hi (v : ℝ) : Integrable (fun ζ => exp (v * S ζ)) (directLaw ρ μ n) :=
    bounded_exp_integrable (measurable_source ρ μ hz hF hf n j) hs v
  let T (ζ) := exp (u * S ζ) + exp (-u * S ζ)
  have hsub : {ζ | b ≤ |S ζ|} ⊆ {ζ | exp (u*b) ≤ T ζ} := by
    intro ζ h
    have hv := mul_le_mul_of_nonneg_left (show b ≤ |S ζ| from h) hu.le
    change exp (u*b) ≤ exp (u * S ζ) + exp (-u * S ζ)
    rcases le_total 0 (S ζ) with ha|ha
    · rw [abs_of_nonneg ha] at hv
      exact (exp_le_exp.mpr hv).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [abs_of_nonpos ha,mul_neg,← neg_mul] at hv
      exact (exp_le_exp.mpr hv).trans (le_add_of_nonneg_left (exp_pos _).le)
  rw [exp_sub,← mul_div_assoc,le_div_iff₀' (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_pos _).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => add_nonneg
      (exp_pos _).le (exp_pos _).le) ((hi u).add (hi (-u))) (exp (u*b))).trans ?_)
  rw [integral_add (hi u) (hi (-u)),two_mul]
  have hp : |u| ≤ 1 := by rwa [abs_of_pos hu]
  have hn := source_exp ρ μ hz hF n j hf hb (u := -u) (by rwa [abs_neg])
  rw [neg_sq] at hn
  exact add_le_add (source_exp ρ μ hz hF n j hf hb hp) hn

end ParticleReview.Growing
