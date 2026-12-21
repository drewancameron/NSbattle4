module

public import ParticleTotalStep
public import ParticleResponse
public import ParticleTotalIntegral
import all RefreshComparison

/-! # Shell cancellation in the physical drift of the completed total

The G5.56 subtraction is made before integration. The same trace occurs
in both comparisons at every positive time. G4.56 and the almost-everywhere
drift limit suffice for the exponentially weighted residual. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {g : Point d → ℝ} {C : ℝ}

/-- G5.56 on a scheduled row, for each positive interior time. No derivative
assumption on the mark is needed for this algebraic identity. -/
theorem predictiveGap_shell_cancel (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t s : ℝ} (hs : s ∈ Ioo 0 t) :
    Real.sqrt (population n) * predictiveGap S g n ω (completed n s) =
      S.centeredRecord n ω s (totalForcing S g s) +
      (S.driftResidualIntegrand t n g s ω - S.liveTrimResidual n g s ω) := by
  let c := tau M (r s) g
  let A := refreshBackwardGenerator M S.moves s g
  let L := cutTest M (r s) (fun x => g x - c)
  have hI : MeasurableSet {x | M.mass x < r s} :=
    measurableSet_lt M.measurable_mass measurable_const
  have hA : Measurable A := by
    simp only [A, refreshBackwardGenerator, hs.1.ne', ite_false]
    exact ((measurable_refreshProduct M S.moves S.markov_moves (r s) hg).sub_const _).indicator hI
  have hL : Measurable L := (hg.sub_const c).indicator hI
  have hr : r s ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)⟩
  have hc : |c| ≤ C := abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb
  have bA := abs_refreshBackwardGenerator_le M S.moves S.markov_moves s hb hc
  have bL (x : Point d) : |L x| ≤ 2*C := by
    have hC := (abs_nonneg _).trans (hb x)
    by_cases h : M.mass x < r s
    · rw [show L x = g x - c from ite_eq_left h, two_mul]
      exact (abs_sub ..).trans (add_le_add (hb _) hc)
    · simp [L, cutTest, h, hC]
  have he : totalForcing S g s = fun x => A x - L x := by
    funext x
    by_cases h : M.mass x < r s <;>
      simp [totalForcing, A, L, refreshBackwardGenerator, hs.1.ne', cutTest, c, h]
  rw [he, S.centeredRecord_sub_bounded n ω hs.1.le hA hL bA bL]
  simp only [A, L, c, predictiveGap, RefreshSchedule.driftResidualIntegrand,
    RefreshSchedule.liveTrimResidual, RefreshSchedule.recordPredictiveDrift, hs.1.ne', hs.2.ne,
    false_and, ite_false]
  ring

/-- G4.60 in the stronger form that integrates the norms of the sections
before applying the triangle inequality. The terminal grid value is immaterial. -/
theorem integral_driftResidual_norm_tendsto (hrev : S.Reversible)
    {t : ℝ} (ht : 0 ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ s in Ioo 0 t,
      lpNorm (S.driftResidualIntegrand t n g s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let F (n : ℕ) (s : ℝ) := lpNorm (S.driftResidualIntegrand t n g s) 2 (runLaw M.toSamplerData n)
  obtain ⟨K,_,hK⟩ := S.driftGeneratorResidual_moment hrev ht
  have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := isFiniteMeasure_restrict.mpr (by simp)
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 t))
    (F := F) (f := fun _ => (0:ℝ)) (fun _ => K*C) (fun n => ?_) (integrable_const _)
    (fun n => ?_) (S.localDriftConvergence_of_borel hrev t hg hb)
  · simpa [F] using h
  · obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular n (t := t) ⟨ht, le_rfl⟩ hg hb
    exact (integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n) measurableSet_Ioo
      (by simp) _ hm hb').aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with s hs
    exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le (hK n ⟨hs.1.le,hs.2.le⟩ hg hb).2

private theorem weight_regular {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} (F : ℝ → Ω → ℝ)
    (hm : Measurable (fun p : Ioo (0:ℝ) t × Ω => F p.1 p.2))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 t, ∀ ω, |F s ω| ≤ B) :
    Measurable (fun p : Ioo (0:ℝ) t × Ω => r p.1 * F p.1 p.2) ∧
    (∀ s ∈ Ioo 0 t, ∀ ω, |r s * F s ω| ≤ B) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  refine ⟨(hr.comp (measurable_subtype_coe.comp measurable_fst)).mul hm, ?_⟩
  intro s hs ω
  rw [abs_mul, abs_of_pos (show 0 < r s from Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))).trans (hb _ hs _)

private theorem weighted_integrableOn {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} (F : ℝ → Ω → ℝ)
    (hF : Measurable (fun p : Ioo (0:ℝ) t × Ω => F p.1 p.2) ∧
      ∃ B : ℝ, ∀ s ∈ Ioo 0 t, ∀ ω, |F s ω| ≤ B) (ω : Ω) :
    IntegrableOn (fun s => r s * F s ω) (Ioo 0 t) := by
  obtain ⟨hm,b,hb⟩ := hF
  obtain ⟨hm',hb'⟩ := weight_regular F hm hb
  let U := Ioo (0:ℝ) t
  let ν := volume.comap (Subtype.val : U → ℝ)
  have : IsFiniteMeasure ν := ⟨by
    simp [ν, U, comap_subtype_coe_apply measurableSet_Ioo]
    exact measure_Ioo_lt_top⟩
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mpr
  exact Integrable.of_bound (hm'.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
    b (ae_of_all _ fun s => hb' s s.2 ω)

private theorem weighted_rowL2 {t : ℝ}
    (F : (n : ℕ) → ℝ → Noise M.toSamplerData n → ℝ)
    (hF : ∀ n, Measurable (fun p : Ioo (0:ℝ) t × Noise M.toSamplerData n => F n p.1 p.2) ∧
      ∃ B : ℝ, ∀ s ∈ Ioo 0 t, ∀ ω, |F n s ω| ≤ B)
    (hlim : Tendsto (fun n => ∫ s in Ioo 0 t, lpNorm (F n s) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0)) :
    RowL2 M (fun n ω => ∫ s in Ioo 0 t, r s * F n s ω) := by
  let U := Ioo (0:ℝ) t
  constructor
  · intro n
    obtain ⟨hm,b,hb⟩ := hF n
    obtain ⟨hm',hb'⟩ := weight_regular (F n) hm hb
    exact RefreshSchedule.integral_memLp _ (fun s ω => r s * F n s ω) hm' hb'
  · apply squeeze_zero (fun _ => lpNorm_nonneg) _ hlim
    intro n
    let μ := runLaw M.toSamplerData n
    obtain ⟨hm,b,hb⟩ := hF n
    obtain ⟨hm',hb'⟩ := weight_regular (F n) hm hb
    let G (s : ℝ) (ω) := r s * F n s ω
    apply (lpNorm_setIntegral_le_setIntegral_lpNorm volume μ measurableSet_Ioo
      (by simp) G hm' hb').trans
    apply integral_mono_ae
      (integrableOn_lpNorm_two_section volume μ measurableSet_Ioo (by simp) G hm' hb')
      (integrableOn_lpNorm_two_section volume μ measurableSet_Ioo (by simp) _ hm hb)
    filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
    change lpNorm (r s • F n s) 2 μ ≤ lpNorm (F n s) 2 μ
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (show 0 ≤ r s from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left lpNorm_nonneg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))

/-- Integrated G5.56 comparison on the actual run. The weighted left-hand
integral uses the exact prediction-minus-live gap on each cell. -/
theorem predictiveGap_rowL2 (hrev : S.Reversible)
    {t : ℝ} (ht : 0 ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    RowL2 M (fun n ω =>
      Real.sqrt (population n) * (∫ s in 0..t, r s * predictiveGap S g n ω (completed n s)) -
      ∫ s in Ioo 0 t, r s * S.centeredRecord n ω s (totalForcing S g s)) := by
  have hd := fun n => S.driftResidualIntegrand_regular n (t := t) ⟨ht,le_rfl⟩ hg hb
  have hl := fun n => S.liveTrimResidual_regular n t hg hb
  have h₁ := weighted_rowL2 (M := M) (fun n => S.driftResidualIntegrand t n g) hd
    (integral_driftResidual_norm_tendsto S hrev ht hg hb)
  have h₂ := weighted_rowL2 (M := M) (fun n => S.liveTrimResidual n g) hl
    (S.integrated_liveTrimResidual_tendsto hrev ht hg hb).1
  apply (h₁.sub h₂).congr
  intro n ω
  have hp := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (weighted_integral_completed_step n (predictiveGap S g n ω) ht).1
  have hc := (integrable_record_pair S (measurable_totalForcing S hg)
    (abs_totalForcing_le S hb) n ω t).1
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
    ← integral_sub (hp.const_mul _) hc, ← integral_sub (weighted_integrableOn _ (hd n) ω)
      (weighted_integrableOn _ (hl n) ω)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  linear_combination -r s * predictiveGap_shell_cancel S hg hb n ω hs

end ParticleReview
