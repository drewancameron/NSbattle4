module
public import EvidenceEmpiricalReplacementLimit
public import EvidenceCurveEvolution
public import EvidenceGridCutStrip
public import RecordTies
public import AngularTrace
/-! # Integrated empirical transition error on the observed sites

The finite maximum uses every initial point and every birth through the horizon.
The empirical kernel fits the prescribed grid mass to the initial-cloud quantile.
For a positive time the true strict cut confines all contributing seeds to a
deterministic compact set. No independence of the recorded sites is required. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

def kernelSite (D : SamplerData d) (n k : ℕ) (ω : Noise D n) :
    Label n ⊕ Fin k → Point d :=
  Sum.elim ω.1 (fun j => birth D n ω (j.val+1))

def siteError (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (F : ℝ → Point d → ℝ) (x : Point d) : ℝ :=
  if M.mass x < r s then
    |empiricalReplacementTest M ω.1 (r ((completed n s : ℝ)/population n)) (F s) x -
      replacementTest M (r s) (F s) x| else 0

def recordedKernelError (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (F : ℝ → Point d → ℝ) : ℝ :=
  ⨆ i, siteError M n ω s F (kernelSite M.toSamplerData n (completed n H) ω i)

theorem recordedKernelError_nonneg (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (F : ℝ → Point d → ℝ) : 0 ≤ recordedKernelError M H n ω s F := by
  apply Real.iSup_nonneg
  intro i
  unfold siteError
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem le_recordedKernelError (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (F : ℝ → Point d → ℝ) {x : Point d}
    (hx : x ∈ recordedSites M.toSamplerData n ω (completed n H)) :
    (if M.mass x < r s then
      |empiricalReplacementTest M ω.1 (r ((completed n s : ℝ)/population n)) (F s) x -
        replacementTest M (r s) (F s) x| else 0) ≤ recordedKernelError M H n ω s F := by
  have hi (i) := le_ciSup (f := fun i =>
    siteError M n ω s F (kernelSite M.toSamplerData n (completed n H) ω i))
    (finite_range _).bddAbove i
  rcases hx with ⟨j,rfl⟩ | ⟨j,hj,rfl⟩
  · exact hi (.inl j)
  · exact hi (.inr ⟨j,hj⟩)

theorem recordedKernelError_le (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) {F : ℝ → Point d → ℝ} {B : ℝ} (hb : ∀ x, |F s x| ≤ B) :
    recordedKernelError M H n ω s F ≤ B+B := by
  apply ciSup_le
  intro i
  unfold siteError
  split
  · exact (abs_sub _ _).trans (add_le_add (abs_empiricalReplacementTest_le M _ _ hb _)
      (abs_iterate_attemptTest_le M _ M.T hb _))
  · have := (abs_nonneg _).trans (hb 0)
    exact add_nonneg this this

theorem measurable_recordedKernelError (M : Model d) (H : ℝ) (n : ℕ)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × Noise M.toSamplerData n => recordedKernelError M H n p.2 p.1 F) := by
  unfold recordedKernelError
  apply Measurable.iSup
  intro i
  have hx : Measurable (fun p : ℝ × Noise M.toSamplerData n =>
      kernelSite M.toSamplerData n (completed n H) p.2 i) := by
    cases i with
    | inl l => exact (measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)
    | inr j => exact (measurable_birth _ n (j.val+1)).comp measurable_snd
  have hk : Measurable (fun p : ℝ × Noise M.toSamplerData n => completed n p.1) :=
    (measurable_const.mul measurable_fst).nat_floor
  have ha := (measurable_of_countable (fun i : ℕ => r ((i:ℝ)/population n))).comp hk
  have hf : Measurable (Function.uncurry (fun p : ℝ × Noise M.toSamplerData n => F p.1)) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he := measurable_empiricalReplacementTest M (measurable_fst.comp measurable_snd) ha hf hx
  have ht := (measurable_curve_replacement M (a := r)
    (Real.measurable_exp.comp measurable_id.neg) hF).comp (measurable_fst.prodMk hx)
  exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hx)
    (Real.measurable_exp.comp measurable_fst.neg))
    (continuous_abs.measurable.comp (he.sub ht)) measurable_const

theorem integrableOn_recordedKernelError (M : Model d) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) :
    IntegrableOn (fun s => recordedKernelError M H n ω s F) (Ioo 0 H) := by
  apply Integrable.of_bound ((measurable_recordedKernelError M H n hF).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (B+B)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp only [Function.comp_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (recordedKernelError_nonneg M H n ω s F)]
  exact recordedKernelError_le M H n ω s (hb s hs)

private theorem recordedKernelError_pointwise (M : Model d) (H : ℝ) {s : ℝ} (hs : 0 < s)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ x, |F s x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ recordedKernelError M H n ω s F})
      atTop (𝓝 0) := by
  have h : r s ∈ Ioo 0 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
  let v := M.energyMassIso.symm ⟨r s,h⟩
  have he : M.sublevelCDF v = r s :=
    (M.energyMassIso_apply v).symm.trans (congrArg Subtype.val (M.energyMassIso.apply_symm_apply _))
  obtain ⟨K,hK,hsub⟩ := Filter.mem_cocompact.mp
    (M.tendsto_potential_cocompact (Ici_mem_atTop (v:ℝ)))
  have hin (x) (hx : M.mass x < r s) : x ∈ K := by
    by_contra hn
    exact hx.not_ge (he.symm.le.trans
      (M.monotone_sublevelCDF (show (v:ℝ) ≤ M.V x from hsub hn)))
  let b n := r ((completed n s : ℝ)/population n)
  have hbmem (n) : b n ∈ Icc 0 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    unfold population
    positivity
  have hlim : Tendsto b atTop (𝓝 (r s)) := by
    have hsmall : Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop
        (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop) _
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hsmall.eventually (Iio_mem_nhds hδ)] with n hn
    rw [Real.dist_eq]
    exact (evidence_grid_mass_bounds n hs.le).trans_lt hn
  have hf : Measurable (F s) := hF.comp (measurable_const.prodMk measurable_id)
  have hl := empiricalReplacementTest_compact_consistent_varying M
    ⟨h.1.le,h.2.le⟩ hbmem hlim hK hf hb _ (half_pos hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra hbad
  have hle : recordedKernelError M H n ω s F ≤ ε/2 := by
    apply ciSup_le
    intro i
    unfold siteError
    split
    · rename_i hx
      exact le_of_not_ge fun hh => hbad ⟨_,hin _ hx,hh⟩
    · exact (half_pos hε).le
  exact (half_lt_self hε).not_ge (le_trans hω hle)

private theorem bounded_integral_small {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) (hn : ∀ ω, 0 ≤ g ω) {C : ℝ} (hc : ∀ ω, g ω ≤ C)
    {b : ℝ} (hp : 0 < b) (hm : μ.real {ω | b/2 ≤ g ω} * C < b/2) :
    ∫ ω, g ω ∂μ < b := by
  let A := {ω | b/2 ≤ g ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hg
  have hmaj : ∀ ω, g ω ≤ b/2 + A.indicator (fun _ => C) ω := by
    intro ω
    by_cases hmem : ω ∈ A
    · rw [indicator_of_mem hmem]
      exact (hc ω).trans (le_add_of_nonneg_left (half_pos hp).le)
    · rw [indicator_of_notMem hmem, add_zero]
      exact le_of_lt (lt_of_not_ge hmem)
  have hi := (integrable_const (μ := μ) C).indicator hA
  have hbd := integral_mono_of_nonneg (ae_of_all μ hn)
    ((integrable_const (b/2)).add hi) (ae_of_all μ hmaj)
  simp only [Pi.add_apply] at hbd
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator hA, setIntegral_const] at hbd
  simp [smul_eq_mul] at hbd
  exact hbd.trans_lt ((add_lt_add_right hm (b/2)).trans_eq (add_halves b))

/-- Uniform boundedness and convergence in row probability give convergence of expectations. -/
theorem bounded_row_integral_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (g : (n : ℕ) → Ω n → ℝ) (hg : ∀ n, Measurable (g n))
    (hn : ∀ n ω, 0 ≤ g n ω) {C : ℝ} (hc : ∀ n ω, g n ω ≤ C)
    (hp : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ g n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, g n ω ∂μ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg (hn n)), ?_⟩
  intro b hpos
  have hprob : Tendsto (fun n => (μ n).real {ω | b/2 ≤ g n ω}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr (hp _ (half_pos hpos))
  have hsmall := hprob.mul_const C
  rw [zero_mul] at hsmall
  filter_upwards [hsmall.eventually (Iio_mem_nhds (half_pos hpos))] with n h
  exact bounded_integral_small (μ n) (hg n) (hn n) (hc n) hpos h

private theorem recordedKernelError_pointwise_L1 (M : Model d) (H : ℝ) {s : ℝ} (hs : 0 < s)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ x, |F s x| ≤ B) :
    Tendsto (fun n => ∫ ω, recordedKernelError M H n ω s F ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  refine bounded_row_integral_tendsto_zero (Ω := Noise M.toSamplerData) (runLaw M.toSamplerData)
    (fun n ω => recordedKernelError M H n ω s F) ?_
    (fun n ω => recordedKernelError_nonneg M H n ω s F)
    (fun n ω => recordedKernelError_le M H n ω s hb)
    (recordedKernelError_pointwise M H hs hF hb)
  intro n
  exact (measurable_recordedKernelError M H n hF).comp
    (f := Prod.mk s) measurable_prodMk_left

private theorem recordedKernelError_integrable_prod (M : Model d) (H : ℝ) (n : ℕ)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) :
    Integrable (fun p : ℝ × Noise M.toSamplerData n => recordedKernelError M H n p.2 p.1 F)
      ((volume.restrict (Ioo 0 H)).prod (runLaw M.toSamplerData n)) := by
  apply Integrable.of_bound (measurable_recordedKernelError M H n hF).aestronglyMeasurable (B+B)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ s ∂(volume.restrict (Ioo 0 H)), s ∈ Ioo 0 H from
      ae_restrict_mem measurableSet_Ioo)] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (recordedKernelError_nonneg M H n p.2 p.1 F)]
  exact recordedKernelError_le M H n p.2 p.1 (hb p.1 hp)

/-- For a bounded deterministic test family, the expected time integral of the
maximum error over recorded seeds inside the true strict cut tends to zero. -/
theorem recordedKernelError_integral_L1 (M : Model d) {H : ℝ} (_hH : 0 ≤ H)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) :
    Tendsto (fun n => ∫ ω, (∫ s in Ioo 0 H, recordedKernelError M H n ω s F)
      ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hi n := recordedKernelError_integrable_prod M H n hF hb
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 H))
    (F := fun n s => ∫ ω, recordedKernelError M H n ω s F ∂runLaw M.toSamplerData n)
    (f := fun _ => (0 : ℝ)) (fun _ => B+B)
    (fun n => (hi n).integral_prod_left.aestronglyMeasurable) (integrable_const _)
    (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa using norm_integral_le_of_norm_le_const (μ := runLaw M.toSamplerData n)
        (f := fun ω => recordedKernelError M H n ω s F) (C := B+B)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (recordedKernelError_nonneg M H n ω s F)]
          exact recordedKernelError_le M H n ω s (hb s hs)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact recordedKernelError_pointwise_L1 M H hs.1 hF (hb s hs))
  rw [integral_zero] at h
  exact h.congr' (Eventually.of_forall fun n => integral_integral_swap (hi n))

theorem recordedKernelError_integral_consistent (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ ∫ s in Ioo 0 H, recordedKernelError M H n ω s F}) atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  have h := (recordedKernelError_integral_L1 M hH hF hb).div_const ε
  rw [zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => ENNReal.toReal_nonneg)
  intro n
  exact (le_div_iff₀' hε).mpr (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => integral_nonneg fun s => recordedKernelError_nonneg M H n ω s F)
    (recordedKernelError_integrable_prod M H n hF hb).integral_prod_right ε)

end NestedSampling
