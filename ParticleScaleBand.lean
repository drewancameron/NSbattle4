module

public import ParticleScaleCovariance
public import ParticleScaleVariance
public import ParticleScaleComparison
public import ParticleScalePowers

/-! # Covariance bounds for the time-dependent strict-cut response

Center by the exact unit mean before applying the quadratic inequalities.
In the upper bound the factors can differ and need not commute. The lower
bound uses a power of a single reversible move at the specified time. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling EvidenceBounds Set
namespace ParticleReview
variable {d : ℕ} {M : Model d} {s b ε δ : ℝ}

private theorem product_shift (Q : RefreshSchedule M) (s : ℝ) {f : Point d → ℝ} (hf : BB f) :
    refreshProduct M Q.moves (r s) (fun x => f x - 1) =
      (fun x => refreshProduct M Q.moves (r s) f x - 1) := by
  funext x
  have hg := hf.sub (.const 1)
  let μ := Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw
  have hi : Integrable (fun w => f (Q.walk (r s) x w)) μ :=
    .of_bound (hf.meas.comp (Q.measurable_walk measurable_const measurable_const
      measurable_id)).aestronglyMeasurable _ (ae_of_all _ fun _ => hf.bound.choose_spec _)
  rw [← Q.integral_walk _ _ _ hg.meas hg.bound.choose_spec,
    ← Q.integral_walk _ _ _ hf.meas hf.bound.choose_spec,integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul]

private theorem cross_shift {f g : Point d → ℝ} (hs : 0 ≤ s) (hf : BB f) (hg : BB g)
    (h₁ : fluidLiveMean M s f = 1) (h₂ : fluidLiveMean M s g = 1) :
    fluidLiveMean M s (fun x => (f x - 1) * (g x - 1)) =
      fluidLiveMean M s (fun x => f x * g x) - 1 := by
  let := scaleLaw_probability M hs
  have hi : Integrable (fun x => f x * g x - f x) (scaleLaw M s) :=
    scaleIntegrable ((hf.mul hg).sub hf)
  have hj : Integrable (fun x => f x * g x - f x - g x) (scaleLaw M s) :=
    hi.sub (scaleIntegrable hg)
  simp_rw [show ∀ x, (f x - 1) * (g x - 1) = f x * g x - f x - g x + 1 from fun x => by ring]
  rw [← integral_scaleLaw, integral_add hj (integrable_const _),
    integral_sub hi (scaleIntegrable hg),integral_sub (scaleIntegrable (hf.mul hg))
    (scaleIntegrable hf),integral_const,probReal_univ,one_smul,integral_scaleLaw,
    integral_scaleLaw,integral_scaleLaw,h₁,h₂]
  ring

variable (S : ℝ → RefreshSchedule M) (hm : ScaleMeasurable S)
  (hrev : ∀ u, (S u).Reversible)

def scaleCentered (b s : ℝ) (x : Point d) : ℝ := scaleResponse S s b x - 1

/-- The deterministic covariance assigned to the strict cut of one. -/
def scaleClockVariance (b : ℝ) := scaleVariance b (scaleVar S b)

include hm hrev

theorem scaleCentered_moments (hs : 0 ≤ s) (hsb : s ≤ b) :
    let f := scaleCentered S b s
    BB f ∧ fluidLiveMean M s f = 0 ∧
    fluidLiveMean M s (fun x => f x * f x) = scaleVar S b s ∧
    fluidLiveMean M s (fun x => f x * refreshProduct M (S s).moves (r s) f x) =
      scalePair S b s := by
  let := scaleLaw_probability M hs
  intro f
  have hw := scaleResponse_bb S hm hsb
  have h₁ := fluidLiveMean_scaleResponse S hm hrev hs hsb
  have hg := scaleProduct_bb M s (S s).moves (S s).markov_moves hw
  have h₂ := (fluidLiveMean_refreshProduct M _ (S s).markov_moves
    ((S s).reversible_moves (hrev s)) s hw.meas hw.bound.choose_spec).trans h₁
  refine ⟨hw.sub (.const 1),?_,cross_shift hs hw hw h₁ h₁,?_⟩
  · unfold f scaleCentered
    rw [← integral_scaleLaw,integral_sub (scaleIntegrable hw) (integrable_const _),
      integral_const,probReal_univ,one_smul,integral_scaleLaw,h₁,sub_self]
  · unfold f scaleCentered
    rw [product_shift (S s) s hw]
    exact cross_shift hs hw hg h₁ h₂

theorem scalePair_bound (hs : 0 ≤ s) (hsb : s ≤ b) (he : ε < 1)
    (h : ∀ R ∈ (S s).moves, ScaleMinorizes M s R ε) :
    |scalePair S b s| ≤ (1-ε)^M.T * scaleVar S b s := by
  obtain ⟨hf,hz,hv,ha⟩ := scaleCentered_moments S hm hrev hs hsb
  have hi := scaleProduct_covariance hs he (S s).moves (S s).markov_moves
    ((S s).reversible_moves (hrev s)) h hf hz
  rwa [hv,ha,(S s).length_moves] at hi

theorem scalePair_lower (hs : 0 ≤ s) (hsb : s ≤ b)
    (R : Kernel (Point d) (Point d)) [IsMarkovKernel R] (hr : R.IsReversible M.prior)
    (he : (S s).moves = List.replicate M.T R) (hδ : 0 ≤ δ)
    (h : ∀ f : Point d → ℝ, BB f →
      δ * fluidLiveMean M s (fun x => f x * f x) ≤
        fluidLiveMean M s (fun x => f x * refreshStep M R (r s) f x)) :
    δ^M.T * scaleVar S b s ≤ scalePair S b s := by
  obtain ⟨hf,_,hv,ha⟩ := scaleCentered_moments S hm hrev hs hsb
  rw [← hv,← ha,he]
  exact scalePower_lower M s R hr hδ h M.T _ hf

theorem scaleClock_equation (hb : 0 ≤ b) : ScaleEquation b (scaleVar S b) (scalePair S b) := by
  obtain ⟨hv,ha,he⟩ := scaleVar_integrals S hm hrev hb
  have hi (s) (hs : s ∈ Icc 0 b) : |scalePair S b s| ≤ scaleVar S b s := by
    simpa using scalePair_bound S hm hrev hs.1 hs.2 zero_lt_one
      (fun R _ => scaleMinorizes_zero M s R)
  exact ⟨hv,ha,fun s hs => (abs_nonneg _).trans (hi s hs),hi,he⟩

/-- The deterministic strict-cut covariance includes the initial prior term. -/
theorem scaleClock_covariance (hb : 0 ≤ b) :
    let w u := scaleResponse S u b
    scaleClockVariance S b =
      testCov (fun f => ∫ x, f x ∂M.prior) (w 0) (w 0) +
      ∫ u in Ioo 0 b, testCov (fluidLiveMean M u) (w u) (w u) := by
  intro w
  have h u (hu : u ∈ Icc 0 b) :
      scaleVar S b u = testCov (fluidLiveMean M u) (w u) (w u) := by
    unfold scaleVar testCov w
    rw [fluidLiveMean_scaleResponse S hm hrev hu.1 hu.2,one_mul]
  have he : fluidLiveMean M 0 = fun f => ∫ x, f x ∂M.prior := by
    funext f
    simp [fluidLiveMean,r,cutTest,M.mass_lt_one]
  rw [scaleClockVariance,scaleVariance,h 0 ⟨le_rfl,hb⟩,he]
  exact congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Ioo
    (fun u hu => h u (Ioo_subset_Icc_self hu)))

theorem scaleClock_excess (hb : 0 ≤ b) :
    scaleClockVariance S b = b + 2 * ∫ u in Ioo 0 b, scalePair S b u := by
  obtain ⟨hv,ha,_,_,he⟩ := scaleClock_equation S hm hrev hb
  have hc : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 b) := integrableOn_const (by simp)
  have hi : IntegrableOn (fun u => 1 + 2 * scalePair S b u) (Ioo 0 b) := hc.add (ha.const_mul _)
  rw [scaleClockVariance,scaleVariance,he 0 ⟨le_rfl,hb⟩,integral_sub hi hv,
    integral_add hc (ha.const_mul _),setIntegral_const,Real.volume_real_Ioo_of_le hb,
    integral_const_mul,smul_eq_mul]
  ring

end ParticleReview
