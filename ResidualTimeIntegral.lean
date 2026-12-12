module

public import ResidualDomination
public import DriftCoordinateMoment
import Mathlib.Topology.Order.IsLUB

/-! # Time integration of the physical drift residual and its ordered majorant -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace NestedSampling
variable {d : ℕ}


/-- The integrand in G4.58, evaluated on the original row at the same time. -/
def driftResidualIntegrand (M : Model d) (H : ℝ) (n : ℕ) (f : Point d → ℝ)
    (s : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  recordPredictiveDrift M H n ω s f - centeredRecord M n ω s (backwardGenerator M s f)

/-- On the open integration interval the actual representatives are jointly Borel
and bounded at each fixed row, uniformly in both time and the physical run. -/
theorem driftResidualIntegrand_regular (M : Model d) (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : Ioo (0:ℝ) t × Noise M.toSamplerData n => driftResidualIntegrand M H n f p.1 p.2) ∧
    ∃ B : ℝ, ∀ s ∈ Ioo 0 t, ∀ ω, |driftResidualIntegrand M H n f s ω| ≤ B := by
  let U := Ioo (0:ℝ) t
  let Ω := Noise M.toSamplerData n
  obtain ⟨x,hx⟩ := M.minimum_zero
  have hA : Measurable (fun p : U × Point d => backwardGenerator M p.1 f p.2) :=
    measurable_orderedResponse_of_angular M hx (fun a g _ _ => M.tau_eq_massAngularTrace hx a g)
      (k := 1) (u := fun (s : U) (_ : Fin 1) => (s:ℝ)) (fun _ => measurable_subtype_coe)
      (fun s _ => s.2.1) hf hb
  have ht' : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hΞ := measurable_centeredRecord_param M n (ω := fun p : U × Ω => p.2) measurable_snd ht'
    (f := fun p => backwardGenerator M p.1 f) (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  let j (p : U × Ω) := completed n p.1
  have hj : Measurable j := (measurable_const.mul ht').nat_floor
  let P (k : ℕ) (ω : Ω) := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f
  have hP (k) : Measurable (P k) := measurable_survivorBirthMean_param M.toSamplerData
    (measurable_live M.toSamplerData n k) (((measurable_pi_apply k).comp measurable_snd).fst) (f := fun _ => f) (hf.comp measurable_snd)
  have hjoint : Measurable (fun q : Ω × ℕ => P q.2 q.1) :=
    measurable_from_prod_countable_left (f := fun q : Ω × ℕ => P q.2 q.1) hP
  have hjoint' : Measurable (fun p : U × Ω => (p.2,j p)) := (measurable_snd : Measurable (Prod.snd : U × Ω → Ω)).prodMk hj
  have hP' : Measurable (fun p : U × Ω => P (j p) p.2) :=
    hjoint.comp (f := fun p : U × Ω => (p.2,j p)) hjoint'
  have hr : Measurable (fun p : U × Ω => r (p.1:ℝ)) := Real.measurable_exp.comp ht'.neg
  have hcut : Measurable (fun q : (U × Ω) × Point d => cutTest M (r q.1.1) f q.2) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
      (hf.comp measurable_snd) measurable_const
  have hfluid : Measurable (fun p : U × Ω => fluidLiveMean M p.1 f) :=
    hcut.stronglyMeasurable.integral_prod_right'.measurable.div hr
  have hDr : Measurable (fun p : U × Ω => recordPredictiveDrift M H n p.2 p.1 f) := by
    have he (p : U × Ω) : (p.1:ℝ) ≠ H := (p.1.2.2.trans_le ht.2).ne
    simp only [recordPredictiveDrift,he,false_and,ite_false]
    exact (hP'.sub hfluid).const_mul _
  refine ⟨hDr.sub hΞ, Real.sqrt (population n) * (C+C) + 2*Real.sqrt (population n)*(1+t)*(2*C), ?_⟩
  intro s hs ω
  have hgen : ∀ x, |backwardGenerator M s f x| ≤ 2*C := abs_backwardGenerator_le M s hb (abs_tau_le_of_unit M
    (surface_unit_of_model M _ ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)⟩) hb)
  have hXi := abs_centeredRecord_le M n ω hs.1.le
    (hA.comp (measurable_const (a := (⟨s,hs⟩ : U)) |>.prodMk measurable_id)) hgen
  have hC := (abs_nonneg _).trans (hb 0)
  unfold driftResidualIntegrand
  apply (abs_sub _ _).trans (add_le_add ?_ (hXi.trans ?_))
  · simp only [recordPredictiveDrift,(hs.2.trans_le ht.2).ne,false_and,ite_false,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (abs_survivorBirthMean_le M.toSamplerData _ _ _ hb)
      (abs_fluidMean_borel_le M hs.1.le hb))) (Real.sqrt_nonneg _)
  · gcongr
    exact hs.2.le

/-- Integral Minkowski for the maximum of the primitive over all upper limits
of integration v in the deterministic interval [0,t]. -/
theorem lpNorm_supError_primitive_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (F : ℝ → Ω → ℝ)
    (hm : Measurable (fun p : Ioo (0:ℝ) t × Ω => F p.1 p.2))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 t, ∀ ω, |F s ω| ≤ B) :
    let X := supError t (fun ω v => ∫ s in 0..v, F s ω)
    MemLp X 2 μ ∧ lpNorm X 2 μ ≤ ∫ s in Ioo 0 t, lpNorm (F s) 2 μ := by
  intro X
  let : Nonempty (ClockInterval t) := ⟨⟨0,le_rfl,ht⟩⟩
  let U := Ioo (0:ℝ) t
  let ρ := volume.comap (Subtype.val : U → ℝ)
  have hfin : volume U < ⊤ := by simp [U]
  have : IsFiniteMeasure ρ := ⟨by rw [show ρ univ = volume U by unfold ρ; rw [comap_subtype_coe_apply measurableSet_Ioo]; simp; rfl]; exact hfin⟩
  let Y (ω) := ∫ s in U, |F s ω|
  have hY (ω) : (∫ s : U, |F s ω| ∂ρ) = Y ω := integral_subtype_comap (μ := volume) (s := U) measurableSet_Ioo (fun s => |F s ω|)
  have hmY : Measurable Y := by
    change Measurable (fun ω => Y ω)
    simp_rw [← hY]
    exact (hm.norm.stronglyMeasurable.integral_prod_left (μ := ρ)).measurable
  have hboundY (ω) : |Y ω| ≤ B * ρ.real univ := by
    rw [← hY]
    exact norm_integral_le_of_norm_le_const (μ := ρ) (f := fun s : U => |F s ω|) (ae_of_all _ fun s => (abs_abs _).trans_le (hb s s.2 ω))
  have hmY₂ : MemLp Y 2 μ := .of_bound hmY.aestronglyMeasurable _ (ae_of_all _ hboundY)
  have hi (ω) : IntegrableOn (fun s => F s ω) U := by
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mpr
    exact Integrable.of_bound (hm.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
      B (ae_of_all _ fun s => hb s s.2 ω)
  have hpoint (ω) (v : ClockInterval t) : |∫ s in 0..(v:ℝ), F s ω| ≤ Y ω := by
    rw [intervalIntegral.integral_of_le v.2.1,integral_Ioc_eq_integral_Ioo]
    change ‖∫ s in Ioo 0 (v:ℝ), F s ω‖ ≤ _
    apply (norm_integral_le_integral_norm _).trans
    exact setIntegral_mono_set (hi ω).norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _
      (Ioo_subset_Ioo_right v.2.2))
  have hn (ω) : 0 ≤ X ω := (abs_nonneg _).trans (le_ciSup (f := fun v : ClockInterval t =>
    |∫ s in 0..(v:ℝ), F s ω|) ⟨Y ω,forall_mem_range.mpr (hpoint ω)⟩ (⟨0,le_rfl,ht⟩ : ClockInterval t))
  have hx (ω) : ‖X ω‖ ≤ Y ω := (Real.norm_of_nonneg (hn ω)).trans_le (ciSup_le (hpoint ω))
  have hmX : Measurable X := by
    obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (ClockInterval t)
    have : Countable (range q) := Set.countable_range q
    have he (ω) : X ω = ⨆ v : range q, |∫ s in 0..((v.val:ClockInterval t):ℝ), F s ω| := by
      have hc := intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr (hi ω)) left_mem_uIcc
      rw [uIcc_of_le ht] at hc
      exact (hq.ciSup (continuousOn_iff_continuous_domRestrict.mp hc).abs ⟨Y ω,forall_mem_range.mpr (hpoint ω)⟩).symm
    change Measurable (fun ω => X ω)
    simp_rw [he]
    apply Measurable.iSup
    intro v
    let z : ClockInterval t := v.1
    have heq (ω) : (∫ s in 0..(z:ℝ), F s ω) =
        ∫ s : U, if (s:ℝ) < z then F s ω else 0 ∂ρ := by
      rw [intervalIntegral.integral_of_le z.2.1, integral_Ioc_eq_integral_Ioo]
      have h := integral_subtype_comap (μ := volume) (s := U) measurableSet_Ioo
        (fun s => (Iio (z:ℝ)).indicator (fun s => F s ω) s)
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio] at h
      simpa only [U, ρ, Iio_inter_Ioo,min_eq_left z.2.2, Set.indicator,Set.mem_Iio] using h.symm
    change Measurable (fun ω => |∫ s in 0..(z:ℝ), F s ω|)
    simp_rw [heq]
    let G (s : U) (ω : Ω) := if (s:ℝ) < z then F s ω else 0
    have hG : Measurable (uncurry G) := Measurable.ite (measurableSet_lt
      (measurable_subtype_coe.comp measurable_fst) measurable_const) hm measurable_const
    exact (hG.stronglyMeasurable.integral_prod_left (μ := ρ)).measurable.norm
  refine ⟨hmY₂.mono' hmX.aestronglyMeasurable (ae_of_all _ hx), (lpNorm_mono_real hmY₂ hx).trans ?_⟩
  have h := lpNorm_setIntegral_le_setIntegral_lpNorm volume μ measurableSet_Ioo hfin
    (fun s ω => |F s ω|) hm.norm (fun s hs ω => (abs_abs _).trans_le (hb s hs ω))
  exact h.trans_eq (setIntegral_congr_fun measurableSet_Ioo fun s hs => lpNorm_fun_abs
    (hm.comp (measurable_const (a := (⟨s,hs⟩ : U)) |>.prodMk measurable_id)).aestronglyMeasurable 2)

/-- Minkowski bounds both the full primitive and its terminal coordinate by the
time integral of the actual row norms. Fixed-terminal square integrability is
`memLp_integratedRecordResidual`. -/
theorem integratedRecordResidual_minkowski (M : Model d) (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let μ := runLaw M.toSamplerData n
    let X := supError t (fun ω v => integratedRecordResidual M H n ω v f)
    let B := ∫ s in Ioo 0 t, lpNorm (driftResidualIntegrand M H n f s) 2 μ
    MemLp X 2 μ ∧ lpNorm X 2 μ ≤ B ∧ lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2 μ ≤ B := by
  intro μ X B
  obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular M n ht hf hb
  have h := lpNorm_supError_primitive_le μ ht.1 (driftResidualIntegrand M H n f) hm hb'
  refine ⟨h.1,h.2,?_⟩
  simp only [integratedRecordResidual, intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
  exact lpNorm_setIntegral_le_setIntegral_lpNorm volume μ measurableSet_Ioo (by simp)
    (driftResidualIntegrand M H n f) hm hb'

/-- The integrable uniform majorant from G4.58 on an original-row time interval. -/
theorem driftResidualIntegrand_integral_norm_le (M : Model d) (n : ℕ) {H ε : ℝ} (hε : ε ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ s in Ioo 0 ε, lpNorm (driftResidualIntegrand M H n f s) 2 (runLaw M.toSamplerData n)) ≤
      ε * ((driftCoordinateMomentBound M H + 2*wordRecordMomentBound M H 2 0)*C) := by
  let S := Ioo (0:ℝ) ε
  let μ := runLaw M.toSamplerData n
  let B := (driftCoordinateMomentBound M H + 2*wordRecordMomentBound M H 2 0)*C
  obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular M n hε hf hb
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (by simp [S])
  calc
    _ ≤ ∫ _ in S, B := integral_mono_ae
      (integrableOn_lpNorm_two_section volume μ measurableSet_Ioo (by simp) _ hm hb')
      (integrable_const _) (by
        filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo] with s hs
        exact (driftGeneratorResidual_moment M n ⟨hs.1.le,hs.2.le.trans hε.2⟩ hf hb).2)
    _ = _ := by simp [S,B,Real.volume_real_Ioo,hε.1]

/-- G4.59, first estimate. The residual uses the original incoming cloud.
The bound tends to zero linearly as the initial window shrinks, uniformly in the row. -/
theorem integratedRecordResidual_initial_layer (M : Model d) (n : ℕ) {H ε : ℝ} (hε : ε ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    lpNorm (supError ε (fun ω v => integratedRecordResidual M H n ω v f)) 2 (runLaw M.toSamplerData n) ≤
      ε * ((driftCoordinateMomentBound M H + 2*wordRecordMomentBound M H 2 0)*C) := by
  exact (integratedRecordResidual_minkowski M n hε hf hb).2.1.trans
    (driftResidualIntegrand_integral_norm_le M n hε hf hb)

/-- G4.61 at each deterministic ordered tuple. The original horizon H fixes the
predictive drift convention even when the upper integration limit is the first tuple entry. -/
theorem ordered_integratedRecordResidual_earliest_le (M : Model d) (n k : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {u : Fin (k+1) → ℝ} (hu : u ∈ timeSimplex (k+1) 0 t) :
    lpNorm (fun ω => integratedRecordResidual M H n ω (u 0) (orderedResponse M u f)) 2
      (runLaw M.toSamplerData n) ≤
      u 0 * ((driftCoordinateMomentBound M H + 2*wordRecordMomentBound M H 2 0)*(2^(k+1)*C)) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  have h := measurable_orderedResponse_of_angular M hx (fun a g _ _ => M.tau_eq_massAngularTrace hx a g)
    (u := fun _ : Unit => u) (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hf hb
  have hg : Measurable (orderedResponse M u f) :=
    h.comp ((measurable_const (a := ())).prodMk measurable_id)
  have bg := abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu hb
  have ht' : u 0 ∈ Icc 0 H := ⟨(hu.2 0).1.le, (hu.2 0).2.le.trans ht.2⟩
  exact (integratedRecordResidual_minkowski M n ht' hg bg).2.2.trans
    (driftResidualIntegrand_integral_norm_le M n ht' hg bg)

/-- The local input for G4.60. A fixed physical test may have its own exceptional
null set of times, including the times of its inherited strict cuts. -/
def LocalDriftConvergence (M : Model d) (H : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n =>
    lpNorm (driftResidualIntegrand M H n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

/-- G4.60 using the local limit only on the integration interval. The predictive
endpoint convention still uses H. For an ordered tuple, t can be its earliest entry. -/
theorem integratedRecordResidual_tendsto_of_local_on (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : ∀ᵐ s ∂volume.restrict (Ioo 0 t), Tendsto (fun n =>
      lpNorm (driftResidualIntegrand M H n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => integratedRecordResidual M H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let S := Ioo (0:ℝ) t
  let F (n : ℕ) (s : ℝ) := lpNorm (driftResidualIntegrand M H n f s) 2 (runLaw M.toSamplerData n)
  let B := (driftCoordinateMomentBound M H + 2*wordRecordMomentBound M H 2 0)*C
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (by simp [S])
  have hi : Tendsto (fun n => ∫ s in S, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict S)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => B) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · simpa using h
    · obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular M n ht hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le
        (driftGeneratorResidual_moment M n ⟨hs.1.le,hs.2.le.trans ht.2⟩ hf hb).2
    · exact hlocal
  have h (n : ℕ) := (integratedRecordResidual_minkowski M n ht hf hb).2
  exact ⟨squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).1) hi,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).2) hi⟩

/-- G4.60 on each subinterval of the physical horizon for a fixed test. -/
theorem integratedRecordResidual_tendsto_of_local (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence M H f) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => integratedRecordResidual M H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  integratedRecordResidual_tendsto_of_local_on M ht hf hb
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hlocal)

end NestedSampling
