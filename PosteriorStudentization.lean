module

public import MarkedPathCovariance
public import EvidenceInitialVarianceEstimator
public import EvidenceAnchorVariance

/-! # Random ratio derivatives and standard errors for posterior contrasts

All random quantities are computed on the same physical row. No independence
is imposed between the fitted covariance and the observations used to center it.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace NestedSampling
variable {d p : ℕ} {M : Model d} {H : ℝ}

/-- Scalar consistency on the changing physical rows, including measurability. -/
structure PosteriorConsistent (M : Model d)
    (X : (n : ℕ) → Noise M.toSamplerData n → ℝ) (x : ℝ) : Prop where
  meas : ∀ n, Measurable (X n)
  tends : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
    {ω | ε ≤ |X n ω - x|}) atTop (𝓝 0)

namespace PosteriorConsistent
variable {X Y : (n : ℕ) → Noise M.toSamplerData n → ℝ} {x y : ℝ}

theorem const (M : Model d) (c : ℝ) : PosteriorConsistent M (fun _ _ => c) c := by
  refine ⟨fun _ => measurable_const,fun ε hε => ?_⟩
  simp [hε.not_ge]

theorem map₂ (hx : PosteriorConsistent M X x) (hy : PosteriorConsistent M Y y)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hc : ContinuousAt g (x,y)) :
    PosteriorConsistent M (fun n ω => g (X n ω,Y n ω)) (g (x,y)) := by
  exact ⟨fun n => hg.comp ((hx.meas n).prodMk (hy.meas n)),
    continuous_pair_row _ hc hx.tends hy.tends⟩

theorem mul (hx : PosteriorConsistent M X x) (hy : PosteriorConsistent M Y y) :
    PosteriorConsistent M (fun n ω => X n ω * Y n ω) (x*y) :=
  hx.map₂ hy (g := fun z => z.1*z.2) (by fun_prop) (by fun_prop)

theorem add (hx : PosteriorConsistent M X x) (hy : PosteriorConsistent M Y y) :
    PosteriorConsistent M (fun n ω => X n ω + Y n ω) (x+y) :=
  hx.map₂ hy (g := fun z => z.1+z.2) (by fun_prop) (by fun_prop)

theorem sub (hx : PosteriorConsistent M X x) (hy : PosteriorConsistent M Y y) :
    PosteriorConsistent M (fun n ω => X n ω - Y n ω) (x-y) :=
  hx.map₂ hy (g := fun z => z.1-z.2) (by fun_prop) (by fun_prop)

theorem inv (hx : PosteriorConsistent M X x) (hn : x ≠ 0) :
    PosteriorConsistent M (fun n ω => (X n ω)⁻¹) x⁻¹ :=
  hx.map₂ hx (g := fun z => z.1⁻¹) (by fun_prop) (continuousAt_fst.inv₀ hn)

theorem sum {ι : Type*} (s : Finset ι)
    {Z : ι → (n : ℕ) → Noise M.toSamplerData n → ℝ} {z : ι → ℝ}
    (hz : ∀ i, PosteriorConsistent M (Z i) (z i)) :
    PosteriorConsistent M (fun n ω => ∑ i ∈ s, Z i n ω) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const M 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hz i).add ih

/-- A root-population weak limit implies consistency on the unscaled rows. -/
theorem of_clt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ℝ} (hm : ∀ n, Measurable (X n))
    (hw : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (X n ω - x))
      atTop W (runLaw M.toSamplerData) μ) : PosteriorConsistent M X x := by
  refine ⟨hm,fun ε hε => ?_⟩
  let b (n : ℕ) := 1 / Real.sqrt (population n)
  have hb : ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | η ≤ |(fun (_ : Noise M.toSamplerData n) => b n) ω - 0|}) atTop (𝓝 0) := by
    intro η hη
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_quadrature_error_bound.eventually_lt_const hη] with n hn
    have hsmall : ¬ η ≤ |b n| := by
      rw [abs_of_nonneg (show 0 ≤ b n by dsimp [b]; positivity)]
      exact hn.not_ge
    simp [hsmall]
  have h := continuous_comp_slutsky_rows (g := fun z : ℝ × ℝ => z.2 * |z.1|)
    (by fun_prop) hw (fun n => measurable_const (a := b n)) hb
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (isClosed_Ici (a := ε))
  simp only [ProbabilityMeasure.coe_mk, zero_mul, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_notMem (show (0 : ℝ) ∉ Ici ε from not_le.mpr hε)] at hi
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  convert hi using 2
  funext n
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ici]
  have hN : 0 < population n := by unfold population; positivity
  congr 1
  ext ω
  simp only [mem_preimage,mem_Ici,mem_ofPred_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),b,
    one_div,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']

end PosteriorConsistent

def posteriorContrastVariance (a : Fin p → ℝ) (C : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, a i * (a j * C i j)

def posteriorContrast (a : Fin p → ℝ) : ℝ × (Fin p → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)))

theorem posteriorContrast_apply (a : Fin p → ℝ) (y : ℝ × (Fin p → ℝ)) :
    posteriorContrast a y = ∑ i, a i * y.2 i := by
  simp [posteriorContrast]

theorem posteriorContrastVariance_consistent (a : Fin p → ℝ)
    {C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    {V : Matrix (Fin p) (Fin p) ℝ}
    (hc : ∀ i j, PosteriorConsistent M (fun n ω => C n ω i j) (V i j)) :
    PosteriorConsistent M (fun n ω => posteriorContrastVariance a (C n ω))
      (posteriorContrastVariance a V) :=
  PosteriorConsistent.sum _ fun i => PosteriorConsistent.sum _ fun j =>
    (PosteriorConsistent.const M (a i)).mul ((PosteriorConsistent.const M (a j)).mul (hc i j))

variable {f : Fin p → Point d →ᵇ ℝ} {ν : ProbabilityMeasure (PosteriorPath p H)} {hH : 0 ≤ H}
  {t : ClockInterval H} {K : (n : ℕ) → Noise M.toSamplerData n → ℕ}

theorem variance_posteriorContrast (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (hH : 0 ≤ H) (t : ClockInterval H) (a : Fin p → ℝ) :
    variance (posteriorContrast a ∘ posteriorLimit M f hH t) ν.toMeasure =
      posteriorContrastVariance a (posteriorCov M f t) := by
  let X (i : Fin p) (w : PosteriorPath p H) := (posteriorLimit M f hH t w).2 i
  have hx (i : Fin p) : MemLp (X i) 2 ν.toMeasure :=
    (posteriorPath_memLp hm).continuousLinearMap_comp
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)).comp
        (posteriorLimit M f hH t)))
  have hy (i) : MemLp (fun w => a i * X i w) 2 ν.toMeasure := (hx i).const_mul _
  rw [← covariance_self (by fun_prop : AEMeasurable (posteriorContrast a ∘
    posteriorLimit M f hH t) ν.toMeasure)]
  simp only [Function.comp_def,posteriorContrast_apply]
  rw [covariance_fun_sum_fun_sum hy hy]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_const_mul_left,covariance_const_mul_right]
  exact congrArg (fun x => a i * (a j * x)) (covariance_posteriorLimit M f hH hg hm t i j)

/-- Substitute the estimates from the same prefix in both factors of the
ratio derivative. The matrix estimates the covariance at root-population scale. -/
def fittedPosteriorCov (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (C : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  posteriorRatioCov (total M.toSamplerData n ω k) (completedPosterior M f n ω k) C

private theorem measurable_indexedPosteriorTerm {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ℕ → ℝ) (K : Ω → ℕ) (hK : Measurable K) (hg : ∀ k, Measurable (fun ω => g ω k)) :
    Measurable (fun ω => g ω (K ω)) :=
  (measurable_from_prod_countable_left (f := fun q : Ω × ℕ => g q.1 q.2) hg).comp
    (measurable_id.prodMk hK)

set_option maxHeartbeats 400000 in
theorem fittedPosteriorCov_consistent
    (hK : ∀ n, Measurable (K n))
    (hw : TendstoInDistribution (fun n ω => posteriorErrors M f n ω (K n ω)) atTop
      (posteriorLimit M f hH t) (runLaw M.toSamplerData) ν.toMeasure)
    {C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin (p+1)) (Fin (p+1)) ℝ}
    (hc : ∀ i j, PosteriorConsistent M (fun n ω => C n ω i j) (posteriorMarkCov M f t i j))
    (i j : Fin p) :
    PosteriorConsistent M (fun n ω => fittedPosteriorCov M f n ω (K n ω) (C n ω) i j)
      (posteriorCov M f t i j) := by
  have hZ (n : ℕ) : Measurable (fun ω : Noise M.toSamplerData n => total M.toSamplerData n ω (K n ω)) :=
    measurable_indexedPosteriorTerm (total M.toSamplerData n) (K n) (hK n) (measurable_total _ n)
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hz' : PosteriorConsistent M (fun n ω => total M.toSamplerData n ω (K n ω)) M.evidence :=
    PosteriorConsistent.of_clt hZ (hw.continuous_comp continuous_fst)
  have hi := hz'.inv hz.ne'
  have hθ (a : Fin p) : PosteriorConsistent M (fun n ω => completedPosterior M f n ω (K n ω) a)
      (posteriorExpectation M f a) := by
    refine PosteriorConsistent.of_clt ?_ (hw.continuous_comp ((continuous_apply a).comp continuous_snd))
    intro n
    exact (measurable_indexedPosteriorTerm (fun ω k => markedTotal M n ω k (posteriorMark M f a.succ))
      (K n) (hK n) (fun k => measurable_markedTotal M n k
        (continuous_posteriorMark M f a.succ).measurable)).div (hZ n)
  exact hi.mul (hi.mul ((((hc i.succ j.succ).sub ((hθ j).mul (hc i.succ 0))).sub
    ((hθ i).mul (hc 0 j.succ))).add ((hθ i).mul ((hθ j).mul (hc 0 0)))))

/-- Studentization allows singular joint laws and only requires the chosen
scalar contrast to have positive asymptotic variance. -/
theorem posteriorContrast_standardNormal
    (hg : GaussianPathLaw M (posteriorTests M f) H ν)
    (hm : PathMoments M (posteriorTests M f) H (fluctuation M (posteriorTests M f)) ν)
    (hw : TendstoInDistribution (fun n ω => posteriorErrors M f n ω (K n ω)) atTop
      (posteriorLimit M f hH t) (runLaw M.toSamplerData) ν.toMeasure)
    {C : (n : ℕ) → Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    (hc : ∀ i j, PosteriorConsistent M (fun n ω => C n ω i j) (posteriorCov M f t i j))
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (posteriorCov M f t)) :
    TendstoInDistribution (fun n ω => posteriorContrast a (posteriorErrors M f n ω (K n ω)) /
      Real.sqrt (posteriorContrastVariance a (C n ω))) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 1) := by
  have hv := posteriorContrastVariance_consistent a hc
  have hl := centeredLinearGaussian_of_paths hg hm (posteriorLimit M f hH t) (posteriorContrast a)
  rw [variance_posteriorContrast hg hm hH t a] at hl
  have hh := hw.continuous_comp (posteriorContrast a).continuous
  apply studentized_gaussian_rows ha _ hv.meas hv.tends
  refine ⟨hh.forall_aemeasurable,aemeasurable_id,?_⟩
  convert! hh.tendsto using 2
  simp [hl]

end NestedSampling
