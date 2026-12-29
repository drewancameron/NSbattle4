module

public import ParticleAdaptiveDrift
public import ParticleAdaptiveGenerator
public import ResidualTimeIntegral

/-! # Integrated comparison with the oracle generator

G2T.54 and G2T.60–61 use the actual predictable drift of the row.
The generator in the linear term is deterministic and uses the oracle
at the integration time. G4.58–60 need a time exceptional set only
after fixing the test. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) (c₀ c₁ κ : ℝ)

/-- The integrand in G4.58, evaluated on the actual adaptive row at the same time. -/
def driftResidualIntegrand (H : ℝ) (n : ℕ) (f : Point d → ℝ)
    (s : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  S.recordPredictiveDrift H n ω s f - S.centeredRecord n ω s (oracleGenerator M c₀ c₁ κ s f)

/-- The local input for G4.60. A fixed physical test may have its own exceptional
null set of times, including the times of its inherited strict cuts. -/
def LocalDriftConvergence (H : ℝ) (f : Point d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioo 0 H), Tendsto (fun n =>
    lpNorm (S.driftResidualIntegrand c₀ c₁ κ H n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

/-- The generator evaluated on the physical record at the same time is
integrable through each deterministic terminal time on every run. -/
theorem intervalIntegrable_centeredRecord_generator (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun s => S.centeredRecord n ω s (oracleGenerator M c₀ c₁ κ s f))
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  let U := Ioo (0:ℝ) t
  have hA : Measurable (fun p : U × Point d => oracleGenerator M c₀ c₁ κ p.1 f p.2) :=
    measurable_oracleGenerator_param M c₀ c₁ κ (u := fun s : U => (s : ℝ))
      measurable_subtype_coe (fun s => s.2.1) (f := fun _ => f) (hf.comp measurable_snd)
  have hmXi := S.measurable_centeredRecord_param n (ω := fun _ : U => ω)
    measurable_const measurable_subtype_coe (f := fun s => oracleGenerator M c₀ c₁ κ s f) hA
  refine Integrable.of_bound
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hmXi).aestronglyMeasurable
    (2 * Real.sqrt (population n) * (1+t) * (2*C)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  obtain ⟨ha,ba⟩ := oracleGenerator_properties M c₀ c₁ κ s hs.1 hf hb
  refine (S.abs_centeredRecord_le n ω hs.1.le ha ba).trans ?_
  have hC := (abs_nonneg _).trans (hb 0)
  gcongr
  exact hs.2.le

/-- The nonlinear comparison residual of G2T.54 uses completed innovations. -/
def recordComparisonResidual (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  S.centeredRecord n ω t f - Real.sqrt (population n) *
    (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) -
    S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) -
    ∫ s in 0..t, S.centeredRecord n ω s (oracleGenerator M c₀ c₁ κ s f)

/-- The integrated drift residual in G2T.61. -/
def integratedRecordResidual (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  ∫ s in 0..t, S.recordPredictiveDrift H n ω s f -
    S.centeredRecord n ω s (oracleGenerator M c₀ c₁ κ s f)

/-- Exact comparison of the two residuals with the last partially observed event. -/
theorem recordComparisonResidual_sub_integrated (n : ℕ)
    (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    S.recordComparisonResidual c₀ c₁ κ n ω t f - S.integratedRecordResidual c₀ c₁ κ H n ω t f =
      Real.sqrt (population n) * S.birthNoiseAt n f t ω -
        S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) := by
  rw [recordComparisonResidual, integratedRecordResidual,
    S.centeredRecord_eq_initial_add_noise_add_drift ht n ω hf hb,
    intervalIntegral.integral_sub (S.intervalIntegrable_recordPredictiveDrift n ω ht hf hb)
      (S.intervalIntegrable_centeredRecord_generator c₀ c₁ κ n ω ht.1 hf hb)]
  ring

/-- G2T.61 uniformly in observation time and path, for every bounded Borel test. -/
theorem abs_recordComparisonResidual_sub_integrated_le (n : ℕ)
    (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.recordComparisonResidual c₀ c₁ κ n ω t f - S.integratedRecordResidual c₀ c₁ κ H n ω t f| ≤
      2*C/Real.sqrt (population n) := by
  rw [S.recordComparisonResidual_sub_integrated c₀ c₁ κ n ω ht hf hb]
  exact S.abs_scaled_birthNoiseAt_sub_completed_le n ω ht.1 hb

private theorem measurable_interior_drift (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : Ioo (0:ℝ) t × Noise M.toSamplerData n =>
      S.recordPredictiveDrift H n p.2 p.1 f) := by
  let U := Ioo (0:ℝ) t
  let Ω := Noise M.toSamplerData n
  have ht' : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  let j (p : U × Ω) := completed n p.1
  have hj : Measurable j := (measurable_const.mul ht').nat_floor
  let P (k : ℕ) := S.predict n k f
  have hP (k) : Measurable (P k) := S.measurable_predict n k hf hb
  have hjoint : Measurable (fun q : Ω × ℕ => P q.2 q.1) :=
    measurable_from_prod_countable_left (f := fun q : Ω × ℕ => P q.2 q.1) hP
  have hjoint' : Measurable (fun p : U × Ω => (p.2,j p)) := (measurable_snd : Measurable (Prod.snd : U × Ω → Ω)).prodMk hj
  have hP' : Measurable (fun p : U × Ω => P (j p) p.2) :=
    hjoint.comp (f := fun p : U × Ω => (p.2,j p)) hjoint'
  have hfluid := (continuous_fluidLiveMean_borel M hf hb).measurable.comp ht'
  have he (p : U × Ω) : (p.1:ℝ) ≠ H := (p.1.2.2.trans_le ht.2).ne
  simp only [recordPredictiveDrift,he,false_and,ite_false]
  exact (hP'.sub hfluid).const_mul _

private theorem abs_interior_drift (n : ℕ) {H s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) (ω : Noise M.toSamplerData n) :
    |S.recordPredictiveDrift H n ω s f| ≤ Real.sqrt (population n) * (C+C) := by
  have hC := (abs_nonneg _).trans (hb 0)
  unfold recordPredictiveDrift
  split_ifs
  · rw [abs_zero]
    positivity
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (S.abs_predict_le n (completed n s) hb ω) (abs_fluidMean_borel_le M hs hb)))
    (Real.sqrt_nonneg _)

private theorem measurable_interior_record (n : ℕ) {t : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun p : Ioo (0:ℝ) t × Noise M.toSamplerData n =>
      S.centeredRecord n p.2 p.1 (oracleGenerator M c₀ c₁ κ p.1 f)) := by
  let U := Ioo (0:ℝ) t
  let Ω := Noise M.toSamplerData n
  let u (p : U × Ω) := (p.1 : ℝ)
  have hu : Measurable u := measurable_subtype_coe.comp measurable_fst
  refine S.measurable_centeredRecord_param n (ω := Prod.snd) measurable_snd hu
    (f := fun p => oracleGenerator M c₀ c₁ κ (u p) f) ?_
  exact measurable_oracleGenerator_param M c₀ c₁ κ hu (fun p => p.1.2.1)
    (f := fun _ => f) (hf.comp measurable_snd)

/-- On the open integration interval the actual representatives are jointly Borel
and bounded at each fixed row, uniformly in both time and the physical run. -/
theorem driftResidualIntegrand_regular (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (fun p : Ioo (0:ℝ) t × Noise M.toSamplerData n => S.driftResidualIntegrand c₀ c₁ κ H n f p.1 p.2) ∧
    ∃ B : ℝ, ∀ s ∈ Ioo 0 t, ∀ ω, |S.driftResidualIntegrand c₀ c₁ κ H n f s ω| ≤ B := by
  unfold driftResidualIntegrand
  refine ⟨(S.measurable_interior_drift n ht hf hb).sub
    (S.measurable_interior_record c₀ c₁ κ n (t := t) hf), ?_⟩
  refine ⟨Real.sqrt (population n) * (C+C) + 2*Real.sqrt (population n)*(1+t)*(2*C), ?_⟩
  intro s hs ω
  obtain ⟨ha,ba⟩ := oracleGenerator_properties M c₀ c₁ κ s hs.1 hf hb
  have hXi := S.abs_centeredRecord_le n ω hs.1.le ha ba
  have hC := (abs_nonneg _).trans (hb 0)
  have hdr := S.abs_interior_drift n (H := H) hs.1.le hb ω
  refine (abs_sub (S.recordPredictiveDrift H n ω s f)
    (S.centeredRecord n ω s (oracleGenerator M c₀ c₁ κ s f))).trans (add_le_add hdr (hXi.trans ?_))
  gcongr
  exact hs.2.le

/-- Minkowski bounds both the full primitive and its terminal coordinate by the
time integral of the actual row norms. The supremum includes both endpoints. -/
theorem integratedRecordResidual_minkowski (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let μ := runLaw M.toSamplerData n
    let X := supError t (fun ω v => S.integratedRecordResidual c₀ c₁ κ H n ω v f)
    let B := ∫ s in Ioo 0 t, lpNorm (S.driftResidualIntegrand c₀ c₁ κ H n f s) 2 μ
    MemLp X 2 μ ∧ lpNorm X 2 μ ≤ B ∧ lpNorm (fun ω => S.integratedRecordResidual c₀ c₁ κ H n ω t f) 2 μ ≤ B := by
  intro μ X B
  obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular c₀ c₁ κ n ht hf hb
  have h := lpNorm_supError_primitive_le μ ht.1 (S.driftResidualIntegrand c₀ c₁ κ H n f) hm hb'
  refine ⟨h.1,h.2,?_⟩
  simp only [integratedRecordResidual, intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
  exact lpNorm_setIntegral_le_setIntegral_lpNorm volume μ measurableSet_Ioo (by simp)
    (S.driftResidualIntegrand c₀ c₁ κ H n f) hm hb'

/-- Finite-row integrability of the physical residual at every interior time.
The same jointly Borel representative is used in the time integral. -/
theorem memLp_driftResidualIntegrand (n : ℕ) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (p : ENNReal) :
    MemLp (S.driftResidualIntegrand c₀ c₁ κ H n f s) p (runLaw M.toSamplerData n) := by
  obtain ⟨hm,C,hC⟩ := S.driftResidualIntegrand_regular c₀ c₁ κ n (t := H) ⟨hs.1.le.trans hs.2.le,le_rfl⟩ hf hb
  have hsec := hm.comp ((measurable_const (a := (⟨s,hs⟩ : Ioo (0:ℝ) H))).prodMk
    (measurable_id (α := Noise M.toSamplerData n)))
  exact .of_bound hsec.aestronglyMeasurable C (ae_of_all _ (hC s hs))

variable {P : Type} (W : WalkFamily M P) {H : ℝ} (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- G4.58. The same constant works for every fixed deterministic bounded Borel test,
including the assigned values at zero and the horizon. -/
theorem driftGeneratorResidual_moment (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      MemLp (S.driftResidualIntegrand c₀ c₁ κ H n f t) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (S.driftResidualIntegrand c₀ c₁ κ H n f t) 2 (runLaw M.toSamplerData n) ≤ K*C := by
  obtain ⟨D,hD⟩ := S.driftBound W E hsel hH
  obtain ⟨K,hK,hX⟩ := S.centeredRecord_sup_moment W E hsel 2 (by decide) hH
  refine ⟨|D| + 2*K,by positivity,?_⟩
  intro n t ht f hf C hC
  have hC₀ := (abs_nonneg _).trans (hC 0)
  let g := oracleGenerator M c₀ c₁ κ t f
  let μ := runLaw M.toSamplerData n
  obtain ⟨hg,bg⟩ : Measurable g ∧ ∀ x, |g x| ≤ 2*C := by
    rcases ht.1.eq_or_lt with h | h
    · simp [g,oracleGenerator,refreshBackwardGenerator,h.symm,hC₀,measurable_const]
    · exact oracleGenerator_properties M c₀ c₁ κ t h hf hC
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
theorem integratedRecordResidual_initial_layer (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {ε : ℝ}, ε ∈ Icc 0 H →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      lpNorm (supError ε (fun ω v => S.integratedRecordResidual c₀ c₁ κ H n ω v f)) 2
        (runLaw M.toSamplerData n) ≤ ε*(K*C) := by
  obtain ⟨K,hK,hbound⟩ := S.driftGeneratorResidual_moment c₀ c₁ κ W E hsel hH
  refine ⟨K,hK,?_⟩
  intro n ε hε f hf C hb
  apply (S.integratedRecordResidual_minkowski c₀ c₁ κ n hε hf hb).2.1.trans
  let U := Ioo (0:ℝ) ε
  let μ := runLaw M.toSamplerData n
  obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular c₀ c₁ κ n hε hf hb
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
theorem integratedRecordResidual_tendsto_of_local_on {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : ∀ᵐ s ∂volume.restrict (Ioo 0 t), Tendsto (fun n =>
      lpNorm (S.driftResidualIntegrand c₀ c₁ κ H n f s) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => S.integratedRecordResidual c₀ c₁ κ H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => S.integratedRecordResidual c₀ c₁ κ H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let U := Ioo (0:ℝ) t
  let F (n : ℕ) (s : ℝ) := lpNorm (S.driftResidualIntegrand c₀ c₁ κ H n f s) 2 (runLaw M.toSamplerData n)
  obtain ⟨K,_,hK⟩ := S.driftGeneratorResidual_moment c₀ c₁ κ W E hsel (ht.1.trans ht.2)
  let B := K*C
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
  have hi : Tendsto (fun n => ∫ s in U, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => B) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · simpa using h
    · obtain ⟨hm,b,hb'⟩ := S.driftResidualIntegrand_regular c₀ c₁ κ n ht hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le
        (hK n ⟨hs.1.le,hs.2.le.trans ht.2⟩ hf hb).2
    · exact hlocal
  have h (n : ℕ) := (S.integratedRecordResidual_minkowski c₀ c₁ κ n ht hf hb).2
  exact ⟨squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).1) hi,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (h n).2) hi⟩

/-- G4.60 on each subinterval of the physical horizon for a fixed test. -/
theorem integratedRecordResidual_tendsto_of_local {t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : S.LocalDriftConvergence c₀ c₁ κ H f) :
    Tendsto (fun n => lpNorm (supError t (fun ω v => S.integratedRecordResidual c₀ c₁ κ H n ω v f)) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (fun ω => S.integratedRecordResidual c₀ c₁ κ H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  S.integratedRecordResidual_tendsto_of_local_on c₀ c₁ κ W E hsel ht hf hb
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hlocal)

end ParticleReview.AdaptiveRule
