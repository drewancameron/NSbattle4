module

public import RefreshSourceBound
public import ResidualTimeIntegral

/-! # Time integration of the scheduled drift residual (G4.58–60) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The integrand in G4.58, evaluated on the actual scheduled row at the same time. -/
def driftResidualIntegrand (H : ℝ) (n : ℕ) (f : Point d → ℝ)
    (s : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  S.recordPredictiveDrift H n ω s f - S.centeredRecord n ω s (refreshBackwardGenerator M S.moves s f)

/-- On the open integration interval the actual representatives are jointly Borel
and bounded at each fixed row, uniformly in both time and the physical run. -/
theorem driftResidualIntegrand_regular (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : Ioo (0:ℝ) t × Noise M.toSamplerData n => S.driftResidualIntegrand H n f p.1 p.2) ∧
    ∃ B : ℝ, ∀ s ∈ Ioo 0 t, ∀ ω, |S.driftResidualIntegrand H n f s ω| ≤ B := by
  let U := Ioo (0:ℝ) t
  let Ω := Noise M.toSamplerData n
  have hA : Measurable (fun p : U × Point d => refreshBackwardGenerator M S.moves p.1 f p.2) :=
    measurable_refreshOrderedResponse_param M S.moves S.markov_moves
      (k := 1) (u := fun (s : U) (_ : Fin 1) => (s:ℝ)) (fun _ => measurable_subtype_coe)
      (fun s _ => s.2.1) (f := fun _ => f) (hf.comp measurable_snd)
  have ht' : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hΞ := S.measurable_centeredRecord_param n (ω := fun p : U × Ω => p.2) measurable_snd ht'
    (f := fun p => refreshBackwardGenerator M S.moves p.1 f) (hA.comp (measurable_fst.fst.prodMk measurable_snd))
  let j (p : U × Ω) := completed n p.1
  have hj : Measurable j := (measurable_const.mul ht').nat_floor
  let P (k : ℕ) (ω : Ω) := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  have hP (k) : Measurable (P k) := measurable_survivorRefreshMean_param M S.moves S.markov_moves
    (S.measurable_live n k) (((measurable_pi_apply k).comp measurable_snd).fst) (f := fun _ => f) (hf.comp measurable_snd)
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
  have hDr : Measurable (fun p : U × Ω => S.recordPredictiveDrift H n p.2 p.1 f) := by
    have he (p : U × Ω) : (p.1:ℝ) ≠ H := (p.1.2.2.trans_le ht.2).ne
    simp only [recordPredictiveDrift,he,false_and,ite_false]
    exact (hP'.sub hfluid).const_mul _
  refine ⟨hDr.sub hΞ, Real.sqrt (population n) * (C+C) + 2*Real.sqrt (population n)*(1+t)*(2*C), ?_⟩
  intro s hs ω
  have hgen : ∀ x, |refreshBackwardGenerator M S.moves s f x| ≤ 2*C := abs_refreshBackwardGenerator_le M S.moves S.markov_moves s hb (abs_tau_le_of_unit M
    (surface_unit_of_model M _ ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs.1)⟩) hb)
  have hXi := S.abs_centeredRecord_le n ω hs.1.le
    (hA.comp (measurable_const (a := (⟨s,hs⟩ : U)) |>.prodMk measurable_id)) hgen
  have hC := (abs_nonneg _).trans (hb 0)
  unfold driftResidualIntegrand
  apply (abs_sub _ _).trans (add_le_add ?_ (hXi.trans ?_))
  · simp only [recordPredictiveDrift,(hs.2.trans_le ht.2).ne,false_and,ite_false,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (S.abs_survivorRefreshMean_le _ _ hb)
      (abs_fluidMean_borel_le M hs.1.le hb))) (Real.sqrt_nonneg _)
  · gcongr
    exact hs.2.le

/-- Minkowski bounds both the full primitive and its terminal coordinate by the
time integral of the actual row norms. The supremum includes both endpoints. -/
theorem integratedRecordResidual_minkowski (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let μ := runLaw M.toSamplerData n
    let X := supError t (fun ω v => S.integratedRecordResidual H n ω v f)
    let B := ∫ s in Ioo 0 t, lpNorm (S.driftResidualIntegrand H n f s) 2 μ
    MemLp X 2 μ ∧ lpNorm X 2 μ ≤ B ∧ lpNorm (fun ω => S.integratedRecordResidual H n ω t f) 2 μ ≤ B := by
  intro μ X B
  obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular n ht hf hb
  have h := lpNorm_supError_primitive_le μ ht.1 (S.driftResidualIntegrand H n f) hm hb'
  refine ⟨h.1,h.2,?_⟩
  simp only [integratedRecordResidual, intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
  exact lpNorm_setIntegral_le_setIntegral_lpNorm volume μ measurableSet_Ioo (by simp)
    (S.driftResidualIntegrand H n f) hm hb'

/-- The local input for G4.60. A fixed physical test may have its own exceptional
null set of times, including the times of its inherited strict cuts. -/
def LocalDriftConvergence (H : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n =>
    lpNorm (S.driftResidualIntegrand H n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

/-- Finite-row integrability of the physical residual at every interior time.
The same jointly Borel representative is used in the time integral. -/
theorem memLp_driftResidualIntegrand (n : ℕ) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (p : ENNReal) :
    MemLp (S.driftResidualIntegrand H n f s) p (runLaw M.toSamplerData n) := by
  obtain ⟨hm,C,hC⟩ := S.driftResidualIntegrand_regular n (t := H) ⟨hs.1.le.trans hs.2.le,le_rfl⟩ hf hb
  have hsec := hm.comp ((measurable_const (a := (⟨s,hs⟩ : Ioo (0:ℝ) H))).prodMk
    (measurable_id (α := Noise M.toSamplerData n)))
  exact .of_bound hsec.aestronglyMeasurable C (ae_of_all _ (hC s hs))

/-- G4.58. The same constant works for every fixed deterministic bounded Borel test,
including the assigned values at zero and the horizon. -/
theorem driftGeneratorResidual_moment (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      MemLp (S.driftResidualIntegrand H n f t) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (S.driftResidualIntegrand H n f t) 2 (runLaw M.toSamplerData n) ≤ K*C := by
  obtain ⟨D,hD⟩ := S.driftBound hrev hH
  obtain ⟨K,hK,hX⟩ := S.centeredRecord_sup_moment hrev 2 (by decide) hH
  refine ⟨|D| + 2*K,by positivity,?_⟩
  intro n t ht f hf C hC
  have hC₀ := (abs_nonneg _).trans (hC 0)
  let g := refreshBackwardGenerator M S.moves t f
  let μ := runLaw M.toSamplerData n
  have hg : Measurable g := by
    by_cases h : t = 0
    · simp [g,refreshBackwardGenerator,h,measurable_const]
    · simp only [g,refreshBackwardGenerator,h,ite_false]
      exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        ((measurable_refreshProduct M S.moves S.markov_moves (r t) hf).sub_const _) measurable_const
  have bg (x : Point d) : |g x| ≤ 2*C := by
    rcases ht.1.eq_or_lt with h | h
    · have hc := (abs_nonneg _).trans (hC x)
      simp [g,refreshBackwardGenerator,h.symm,hc]
    · have hr : r t ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)⟩
      exact abs_refreshBackwardGenerator_le M S.moves S.markov_moves t hC (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hC) x
  obtain ⟨hdm,hd⟩ := hD n ht hf hC
  have hXi : MemLp (fun ω => S.centeredRecord n ω t g) 2 μ := .of_bound
    (S.measurable_centeredRecord_param n measurable_id (measurable_const (a := t))
      (f := fun _ => g) (hg.comp measurable_snd)).aestronglyMeasurable _
    (ae_of_all _ fun ω => S.abs_centeredRecord_le n ω ht.1 hg bg)
  obtain ⟨hm,hb⟩ := hX n hg bg
  have hle (ω : Noise M.toSamplerData n) :
      |S.centeredRecord n ω t g| ≤ supError H (fun ω v => S.centeredRecord n ω v g) ω := by
    refine le_ciSup (f := fun v : ClockInterval H => |S.centeredRecord n ω v g|) ?_ ⟨t,ht⟩
    refine ⟨2 * Real.sqrt (population n) * (1+H) * (2*C),forall_mem_range.mpr fun v => ?_⟩
    exact (S.abs_centeredRecord_le n ω v.2.1 hg bg).trans (by gcongr; exact v.2.2)
  have hbound : lpNorm (fun ω => S.centeredRecord n ω t g) 2 μ ≤ K*(2*C) := by
    exact (lpNorm_mono_real hm hle).trans hb
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hC₀)
  exact ⟨hdm.sub hXi,(lpNorm_sub_le hdm (by norm_num)).trans ((add_le_add hd' hbound).trans_eq (by ring))⟩

/-- G4.59. The integrated error on every initial window is O(ε) in row L².
The original initialization and the drift convention of H are kept. -/
theorem integratedRecordResidual_initial_layer (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {ε : ℝ}, ε ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      lpNorm (supError ε (fun ω v => S.integratedRecordResidual H n ω v f)) 2
        (runLaw M.toSamplerData n) ≤ ε*(K*C) := by
  obtain ⟨K,hK,hbound⟩ := S.driftGeneratorResidual_moment hrev hH
  refine ⟨K,hK,?_⟩
  intro n ε hε f hf C hb
  apply (S.integratedRecordResidual_minkowski n hε hf hb).2.1.trans
  let U := Ioo (0:ℝ) ε
  let μ := runLaw M.toSamplerData n
  obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular n hε hf hb
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
  calc
    _ ≤ ∫ _ in U, K*C := integral_mono_ae
      (integrableOn_lpNorm_two_section volume μ measurableSet_Ioo (by simp) _ hm hb')
      (integrable_const _) (by
        filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
        exact (hbound n ⟨hs.1.le,hs.2.le.trans hε.2⟩ hf hb).2)
    _ = _ := by simp [U,Real.volume_real_Ioo,hε.1]

/-- G4.60 using the local limit only on the integration interval. The predictive
endpoint convention still uses H. For an ordered tuple, t can be its earliest entry. -/
theorem integratedRecordResidual_tendsto_of_local_on (hrev : S.Reversible) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : ∀ᵐ s ∂volume.restrict (Ioo 0 t), Tendsto (fun n =>
      lpNorm (S.driftResidualIntegrand H n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => S.integratedRecordResidual H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => S.integratedRecordResidual H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let U := Ioo (0:ℝ) t
  let F (n : ℕ) (s : ℝ) := lpNorm (S.driftResidualIntegrand H n f s) 2 (runLaw M.toSamplerData n)
  obtain ⟨K,_,hK⟩ := S.driftGeneratorResidual_moment hrev (ht.1.trans ht.2)
  let B := K*C
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
  have hi : Tendsto (fun n => ∫ s in U, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => B) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · simpa using h
    · obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular n ht hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le
        (hK n ⟨hs.1.le,hs.2.le.trans ht.2⟩ hf hb).2
    · exact hlocal
  have h (n : ℕ) := (S.integratedRecordResidual_minkowski n ht hf hb).2
  exact ⟨squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).1) hi,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).2) hi⟩

/-- G4.60 on each subinterval of the physical horizon for a fixed test. -/
theorem integratedRecordResidual_tendsto_of_local (hrev : S.Reversible) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : S.LocalDriftConvergence H f) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => S.integratedRecordResidual H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => S.integratedRecordResidual H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  S.integratedRecordResidual_tendsto_of_local_on hrev ht hf hb
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hlocal)

end NestedSampling.RefreshSchedule
