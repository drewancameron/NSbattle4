module

public import ParticleAdaptiveLiveGridExpansion
public import ParticleAdaptiveCutResidual
import SimplexL2

/-! # Time-integrated adaptive live comparison for bounded Borel marks

Combine the pathwise comparison in G5.38–39 with the almost-everywhere
shell derivative in G4.48–50. The comparison integrates absolute errors
before taking the row L² norm. The exceptional times may depend on the mark. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d}

/-- The shell coefficient is Borel even when the mark has jumps. -/
theorem measurable_liveTraceCoeff (M : Model d) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (liveTraceCoeff M f) := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  let u := fun t : ℝ => if 0 < t then t else 1
  have hu : Measurable u := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hp (t) : 0 < u t := by unfold u; split <;> first | assumption | exact zero_lt_one
  let a (t : ℝ) : Ioo (0 : ℝ) 1 :=
    ⟨r (u t), exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (hp t))⟩
  have ha : Measurable a := (Real.measurable_exp.comp hu.neg).subtype_mk
  have hc : Measurable (fun t => tau M (a t) f) := by
    simp_rw [M.tau_eq_massAngularTrace hm]
    exact M.measurable_massAngularTrace hm ha (f := fun _ => f) (hf.comp measurable_snd)
  have he : liveTraceCoeff M f = fun t => if 0 < t then tau M (a t) f else 0 := by
    funext t
    by_cases h : 0 < t <;> simp [liveTraceCoeff, a, u, h]
  rw [he]
  exact Measurable.ite measurableSet_Ioi hc measurable_const

namespace AdaptiveRule
variable (S : AdaptiveRule M) {f : Point d → ℝ} {B : ℝ}

theorem measurable_liveResidual (n : ℕ) (hf : Measurable f) :
    Measurable (fun p : ℝ × Noise M.toSamplerData n => S.liveResidual n f p.2 p.1) := by
  let Ω := Noise M.toSamplerData n
  have hr : Measurable (fun p : ℝ × Ω => r p.1) := measurable_exp.comp measurable_fst.neg
  have hcut {g : Point d → ℝ} (hg : Measurable g) :
      Measurable (fun q : (ℝ × Ω) × Point d => cutTest M (r q.1.1) g q.2) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
      (hg.comp measurable_snd) measurable_const
  have hfluid : Measurable (fun p : ℝ × Ω => fluidLiveMean M p.1 f) :=
    (hcut hf).stronglyMeasurable.integral_prod_right'.measurable.div hr
  have hΞ {g : Point d → ℝ} (hg : Measurable g) :
      Measurable (fun p : ℝ × Ω => S.centeredRecord n p.2 p.1 (cutTest M (r p.1) g)) :=
    S.measurable_centeredRecord_param n measurable_snd measurable_fst
      (f := fun p => cutTest M (r p.1) g) (hcut hg)
  have hj : Measurable (fun p : ℝ × Ω => completed n p.1) := (measurable_const.mul measurable_fst).nat_floor
  have hL : Measurable (fun q : Ω × ℕ => S.liveMean n q.1 q.2 f) :=
    measurable_from_prod_countable_left (fun k =>
      (Finset.measurable_fun_sum _ (fun i _ =>
        hf.comp ((measurable_pi_apply i).comp (S.measurable_live n k)))).div_const _)
  exact (((hL.comp (measurable_snd.prodMk hj)).sub hfluid).const_mul _).sub
    ((hΞ hf).sub (((measurable_liveTraceCoeff M hf).comp measurable_fst).mul
      (hΞ (g := fun _ => 1) measurable_const)))

private theorem section_integrable {Ω : Type*} [MeasurableSpace Ω]
    (R : Ω → ℝ → ℝ) (hm : Measurable (fun p : ℝ × Ω => R p.2 p.1))
    (ω : Ω) (H : ℝ) {C : ℝ} (hb : ∀ t : ClockInterval H, |R ω t| ≤ C) :
    IntegrableOn (R ω) (Ioc 0 H) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 H)) := isFiniteMeasure_restrict.mpr (by simp)
  have hs : Measurable (R ω) :=
    hm.comp (measurable_id.prodMk (measurable_const (a := ω)))
  refine Integrable.of_bound hs.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 H) measurableSet_Ioc] with s ht
  exact hb ⟨s,Ioc_subset_Icc_self ht⟩

private theorem measurable_abs_subtype {Ω : Type*} [MeasurableSpace Ω]
    (R : Ω → ℝ → ℝ) (hm : Measurable (fun p : ℝ × Ω => R p.2 p.1)) (H : ℝ) :
    Measurable (fun p : Ioo (0:ℝ) H × Ω => |R p.2 p.1|) := by
  have hs : Measurable (fun p : Ioo (0:ℝ) H × Ω => R p.2 p.1) :=
    hm.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  exact hs.norm

theorem integrableOn_liveResidual (n : ℕ) (ω : Noise M.toSamplerData n) (H : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    IntegrableOn (S.liveResidual n f ω) (Ioc 0 H) := by
  obtain ⟨C,hC⟩ := S.liveResidual_row_bound n H hf hb
  exact section_integrable (S.liveResidual n f) (S.measurable_liveResidual n hf) ω H (hC ω)

theorem intervalIntegrable_weighted_liveResidual (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    IntervalIntegrable (fun s => r s * S.liveResidual n f ω s) volume 0 t :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (S.integrableOn_liveResidual n ω t hf hb)).continuousOn_mul
      (show Continuous r from continuous_exp.comp continuous_neg).continuousOn

/-- A single absolute integral bounds all weighted primitive errors. -/
theorem abs_integral_weighted_liveResidual_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    |∫ s in (0:ℝ)..t, r s * S.liveResidual n f ω s| ≤ ∫ s in Ioc 0 H, |S.liveResidual n f ω s| := by
  have hi : IntegrableOn (fun s => |S.liveResidual n f ω s|) (Ioc 0 H) := (S.integrableOn_liveResidual n ω H hf hb).abs
  have hsub : Ioc 0 t ⊆ Ioc 0 H := Ioc_subset_Ioc_right ht.2
  rw [intervalIntegral.integral_of_le ht.1]
  apply (abs_integral_le_integral_abs ..).trans
  apply le_trans _ (setIntegral_mono_set hi (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallyLE)
  apply setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (S.intervalIntegrable_weighted_liveResidual n ω ht.1 hf hb)).abs) (hi.mono_set hsub) measurableSet_Ioc
  intro s hs
  rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))

variable {P : Type} (W : WalkFamily M P) {H : ℝ}

/-- G4.55–56. Domination uses the maximum grid cutoff in L². Only the
linearization of the shell term requires removing a mark-dependent null set. -/
theorem integral_lpNorm_liveResidual_tendsto (E : S.Envelope H) (hsel : S.Selects W H)
    (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => ∫ s in Ioo 0 H,
      lpNorm (fun ω => |S.liveResidual n f ω s|) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let μ := runLaw M.toSamplerData
  let F := fun n s ω => |S.liveResidual n f ω s|
  let G := fun n s (ω : Noise M.toSamplerData n) =>
    gridTraceResidual M n ((completed n s:ℝ)/population n)
      (S.currentMass n ω (completed n s)) (tau M (r s) f) f
  obtain ⟨A,_,hA,he⟩ := S.liveCompanion_shell_comparison E hsel hH hf hb
  have hcmp (n) (s) (hs : s ∈ Ioo 0 H) :
      lpNorm (F n s) 2 (μ n) ≤ lpNorm (A n) 2 (μ n) + lpNorm (G n s) 2 (μ n) := by
    have hg : MemLp (G n s) 2 (μ n) := S.memLp_gridTraceResidual W E hsel n hs hf hb
    have hm : MemLp (fun ω => |G n s ω|) 2 (μ n) := hg.norm
    apply le_trans (b := lpNorm (A n + fun ω => |G n s ω|) 2 (μ n))
    · apply lpNorm_mono_real ((hA.1 n).add hm)
      intro ω
      rw [Real.norm_eq_abs,show |F n s ω| = |S.liveResidual n f ω s| from abs_abs _]
      simpa only [sub_zero, Pi.add_apply] using (abs_sub_le (S.liveResidual n f ω s) (G n s ω) 0).trans
        (add_le_add (he n ω s ⟨hs.1,hs.2.le⟩) le_rfl)
    · exact (lpNorm_add_le (hA.1 n) (by norm_num)).trans_eq (by rw [lpNorm_fun_abs hg.aestronglyMeasurable])
  obtain ⟨K,hK⟩ := hA.2.bddAbove_range
  obtain ⟨C,_,hQ⟩ := S.scaledCurrentCutoff_moments_order W E hsel 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hQ
  have hB := (abs_nonneg _).trans (hb 0)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 H)) := isFiniteMeasure_restrict.mpr (by simp)
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 H))
    (F := fun n s => lpNorm (F n s) 2 (μ n)) (f := fun _ => (0:ℝ))
    (fun _ => K + exp H * (2*B) * C) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa [F,μ] using h
  · obtain ⟨D,hD⟩ := S.liveResidual_row_bound n H hf hb
    exact (integrableOn_lpNorm_two_section volume (μ n) measurableSet_Ioo (by simp) (F n)
      (measurable_abs_subtype (S.liveResidual n f) (S.measurable_liveResidual n hf) H)
      (fun s hs ω => (abs_abs _).trans_le (hD ω ⟨s,Ioo_subset_Icc_self hs⟩))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 H) measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg lpNorm_nonneg]
    apply (hcmp n s hs).trans
    apply add_le_add (hK (mem_range_self n))
    apply (lpNorm_mono_real ((hQ n).2.2.1.const_smul (exp H * (2*B)))
      (fun ω => S.abs_gridTraceResidual_global n ω hs hf hb)).trans
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (show 0 ≤ exp H * (2*B) by positivity)]
    exact mul_le_mul_of_nonneg_left (hQ n).2.2.2 (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      S.ae_tendsto_lpNorm_gridTraceResidual W E hsel hf hb] with s hs hG
    have hg : Tendsto (fun n => lpNorm (G n s) 2 (μ n)) atTop (𝓝 0) := by
      simpa only [Nat.cast_ofNat] using hG 2 (by decide)
    exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => hcmp n s hs) (by simpa using hA.2.add hg)

/-- On a bounded reference row the absolute live comparison integrates
to zero in row L², with the original partial terminal cell included. -/
theorem integrated_liveResidual_rowL2 (E : S.Envelope H) (hsel : S.Selects W H)
    (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    RowL2 M (fun n ω => ∫ s in Ioc 0 H, |S.liveResidual n f ω s|) := by
  simp_rw [integral_Ioc_eq_integral_Ioo]
  constructor
  · intro n
    obtain ⟨C,hC⟩ := S.liveResidual_row_bound n H hf hb
    have hm := (S.measurable_liveResidual n hf).norm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioo (0:ℝ) H))
    exact .of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun ω =>
      norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top (fun s hs =>
        (abs_abs _).trans_le (hC ω ⟨s,Ioo_subset_Icc_self hs⟩)))
  · apply squeeze_zero (fun _ => lpNorm_nonneg) _ (S.integral_lpNorm_liveResidual_tendsto W E hsel hH hf hb)
    intro n
    obtain ⟨C,hC⟩ := S.liveResidual_row_bound n H hf hb
    exact lpNorm_setIntegral_le_setIntegral_lpNorm volume (runLaw M.toSamplerData n)
      measurableSet_Ioo (by simp) (fun s ω => |S.liveResidual n f ω s|)
      (measurable_abs_subtype (S.liveResidual n f) (S.measurable_liveResidual n hf) H)
      (fun s hs ω => (abs_abs _).trans_le (hC ω ⟨s,Ioo_subset_Icc_self hs⟩))

end AdaptiveRule
end ParticleReview
