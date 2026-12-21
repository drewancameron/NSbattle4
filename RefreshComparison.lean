module

public import RefreshNoiseEquation
public import RefreshDrivingCLT
public import RefreshLocalDrift
public import RecordVolterraLimit

/-! # Comparing a scheduled record with the backward field

Use the exact row equation and the scalar Volterra inequality. At a fixed
generator time s, the induction hypothesis applies to the deterministic
bounded Borel test A_s f. The exceptional set for the local drift limit
may depend on this test. Only the integral of row norms is iterated. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem generator_properties (s : ℝ) (hs : 0 < s)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (refreshBackwardGenerator M S.moves s f) ∧
    ∀ x, |refreshBackwardGenerator M S.moves s f x| ≤ 2*C := by
  have hr : r s ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
  refine ⟨?_, abs_refreshBackwardGenerator_le M S.moves S.markov_moves s hb
    (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)⟩
  simp only [refreshBackwardGenerator,hs.ne',ite_false]
  exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((measurable_refreshProduct M S.moves S.markov_moves (r s) hf).sub_const _) measurable_const

private theorem error_bound (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n t, t ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      lpNorm (fun ω => S.recordComparisonError n ω t f) 2 (runLaw M.toSamplerData n) ∈
        Icc 0 (K*C) := by
  obtain ⟨K,hK,hX⟩ := S.centeredRecord_sup_moment hrev 2 (by decide) hH
  refine ⟨K + Real.sqrt ((1+H)*Real.exp (4*H)), by positivity, ?_⟩
  intro n t ht f hf C hb
  let μ := runLaw M.toSamplerData n
  let X := fun ω => S.centeredRecord n ω t f
  let Y := S.backwardNoise t f n
  have hC := (abs_nonneg _).trans (hb 0)
  have hle (ω) : |X ω| ≤ supError H (fun ω v => S.centeredRecord n ω v f) ω := by
    refine le_ciSup (f := fun v : ClockInterval H => |S.centeredRecord n ω v f|) ?_ ⟨t,ht⟩
    refine ⟨2*Real.sqrt (population n)*(1+H)*C,forall_mem_range.mpr fun v => ?_⟩
    exact (S.abs_centeredRecord_le n ω v.2.1 hf hb).trans (by gcongr; exact v.2.2)
  obtain ⟨hm,hbX⟩ := hX n hf hb
  have hXm : MemLp X 2 μ := hm.mono'
    (S.measurable_centeredRecord_param n measurable_id (measurable_const (a := t))
      (f := fun _ => f) (hf.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ hle)
  have hYm : Measurable Y := S.measurable_backwardNoise_param n measurable_id measurable_const
    (f := fun _ => f) (hf.comp measurable_snd)
  have hY : lpNorm Y 2 μ ≤ Real.sqrt ((1+H)*Real.exp (4*H))*C := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [lpNorm_two_sq_eq_integral_sq μ hYm, mul_pow, Real.sq_sqrt (by positivity)]
    exact S.integral_backwardNoise_sq_le ht hf hb n
  refine ⟨lpNorm_nonneg, ?_⟩
  rw [add_mul]
  exact (lpNorm_sub_le (g := Y) hXm (by norm_num)).trans
    (add_le_add ((lpNorm_mono_real hm hle).trans hbX) hY)

/-- The difference between the residual using completed innovations and
the integrated residual is at most one fractional innovation. -/
private theorem residual_tendsto (hrev : S.Reversible) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => S.recordComparisonResidual n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have herr := (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (2*C)
  have hi := (S.integratedRecordResidual_tendsto_of_borel hrev ht hf hb).2
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa using herr.add hi)
  intro n
  let μ := runLaw M.toSamplerData n
  let R (ω) := S.recordComparisonResidual n ω t f
  let D (ω) := S.integratedRecordResidual H n ω t f
  let B := 2*C/Real.sqrt (population n)
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (hb 0); dsimp [B]; positivity
  have he : R-D = fun ω => (population n*t-completed n t) *
      S.birthInnovation n (completed n t) f ω / Real.sqrt (population n) := by
    funext ω
    exact (S.recordComparisonResidual_sub_integrated n ω ht hf hb).trans
      (S.scaled_birthNoiseAt_sub_completed n ω _ _)
  have hm : Measurable (R-D) := by
    rw [he]
    exact (((S.measurable_birthInnovation_completed n (completed n t) f hf ⟨C,hb⟩).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl).const_mul _).div_const _
  have hbd (ω) : |(R-D) ω| ≤ B := S.abs_recordComparisonResidual_sub_integrated_le n ω ht hf hb
  have hmem : MemLp (R-D) 2 μ := .of_bound hm.aestronglyMeasurable B (ae_of_all _ hbd)
  have hnorm : lpNorm (R-D) 2 μ ≤ B := (lpNorm_mono_real (memLp_const B) hbd).trans_eq
    (by simp [Real.norm_eq_abs,abs_of_nonneg hB])
  change lpNorm R 2 μ ≤ B + lpNorm D 2 μ
  calc
    _ = lpNorm ((R-D)+D) 2 μ := by rw [sub_add_cancel]
    _ ≤ _ := (lpNorm_add_le hmem (by norm_num)).trans (add_le_add hnorm le_rfl)

private theorem integral_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {t : ℝ} (F : ℝ → Ω → ℝ)
    (hm : Measurable (fun p : Ioo (0:ℝ) t × Ω => F p.1.val p.2))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 t, ∀ ω, |F s ω| ≤ B) :
    MemLp (fun ω => ∫ s in Ioo 0 t, F s ω) 2 μ := by
  let U := Ioo (0:ℝ) t
  let ν := volume.comap (Subtype.val : U → ℝ)
  have : IsFiniteMeasure ν := ⟨by
    simp [ν, U, comap_subtype_coe_apply measurableSet_Ioo]
    exact measure_Ioo_lt_top⟩
  have hmeas := (hm.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hid (ω : Ω) : (∫ s : U, F s.val ω ∂ν) = ∫ s in U, F s ω :=
    integral_subtype_comap (μ := volume) measurableSet_Ioo (fun s => F s ω)
  simp_rw [hid] at hmeas
  exact .of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ fun ω =>
    norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top (fun s hs => hb s hs ω))

/-- G2T.59 at every deterministic terminal time for every fixed bounded Borel test. -/
theorem recordComparisonError_tendsto_of_borel (hrev : S.Reversible)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => S.recordComparisonError n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hE⟩ := S.error_bound hrev (ht.1.trans ht.2)
  let E n v g := lpNorm (fun ω => S.recordComparisonError n ω v g) 2 (runLaw M.toSamplerData n)
  let A := refreshBackwardGenerator M S.moves
  refine recordVolterraLimit hK E A (fun s hs => S.generator_properties s hs.1) hE ?_ ht hf hb
  intro u hu g hg B bg
  let F n s ω := S.recordComparisonError n ω s (A s g)
  let U := Ioo (0:ℝ) u
  let μ := runLaw M.toSamplerData
  have hA : Measurable (fun p : U × Point d => A p.1 g p.2) :=
    measurable_refreshOrderedResponse_param M S.moves S.markov_moves
      (k := 1) (u := fun (s : U) (_ : Fin 1) => (s:ℝ)) (fun _ => measurable_subtype_coe)
      (fun s _ => s.2.1) (f := fun _ => g) (hg.comp measurable_snd)
  have hm n : Measurable (fun p : U × Noise M.toSamplerData n => F n p.1 p.2) := by
    let Ω := Noise M.toSamplerData n
    have hs : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
    have hG : Measurable (Function.uncurry (fun p : U × Ω => A p.1 g)) :=
      hA.comp (measurable_fst.fst.prodMk measurable_snd)
    exact (S.measurable_centeredRecord_param n measurable_snd hs hG).sub
      (S.measurable_backwardNoise_param n measurable_snd hs hG)
  have hB := (abs_nonneg _).trans (bg 0)
  let L n := 2*Real.sqrt (population n)*(1+H)
  have hbd n s (hs : s ∈ U) (ω) : |F n s ω| ≤ L n*(2*B) + L n*(2*B*Real.exp (2*H)) := by
    obtain ⟨hma,hba⟩ := S.generator_properties s hs.1 hg bg
    have hsH := hs.2.le.trans hu.2
    apply (abs_sub _ _).trans
    exact add_le_add ((S.abs_centeredRecord_le n ω hs.1.le hma hba).trans (by unfold L; gcongr))
      (S.abs_backwardNoise_le n ω ⟨hs.1.le,hsH⟩ hba)
  refine ⟨fun n => integrableOn_lpNorm_two_section volume (μ n) measurableSet_Ioo
    (by simp) (F n) (hm n) (hbd n), _, S.residual_tendsto hrev hu hg bg, ?_⟩
  intro n
  let R ω := S.recordComparisonResidual n ω u g
  let I ω := ∫ s in U, F n s ω
  have he : (fun ω => S.recordComparisonError n ω u g) = I + R := by
    funext ω
    rw [Pi.add_apply, add_comm]
    simpa only [intervalIntegral.integral_of_le hu.1,integral_Ioc_eq_integral_Ioo,recordComparisonError,R,I,F,U,A] using
      S.centeredRecord_sub_backwardNoise_eq_residual_add_integral n ω hu.1 hg bg
  change lpNorm (fun ω => S.recordComparisonError n ω u g) 2 (μ n) ≤ _
  rw [he, add_comm (lpNorm R 2 (μ n))]
  exact (lpNorm_add_le (integral_memLp (μ n) (F n) (hm n) (hbd n)) (by norm_num)).trans
    (add_le_add (lpNorm_setIntegral_le_setIntegral_lpNorm volume (μ n) measurableSet_Ioo
      (by simp) (F n) (hm n) (hbd n)) le_rfl)

end NestedSampling.RefreshSchedule
