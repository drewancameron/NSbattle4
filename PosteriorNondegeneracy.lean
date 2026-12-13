module

public import PosteriorStudentization
public import MarkedNondegeneracy

/-! # Posterior contrast variance and nonconstant observables

The same linear combination is used for the initial and each innovation term
of G5.61. The centered terminal test has prior mean zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

namespace NestedSampling
open EvidenceBounds
variable {d p : ℕ} {H : ℝ}

private theorem forcing_sub_mul (M : Model d) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) (c : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    markedForcing M (fun x => f x - c*g x) u =
      fun x => markedForcing M f u x - c * markedForcing M g u x := by
  let a : Icc (0:ℝ) 1 := ⟨r u,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  have h := wordOp_sub M (.inflow a) hf.meas (g := c • g) (hg.meas.const_mul c)
    hf.bound.choose_spec ((BB.const c).mul hg).bound.choose_spec
  rw [wordOp_smul] at h
  funext x
  by_cases hx : M.mass x < r u
  · have hh := congrFun h x
    simp only [wordTest, cutTest, a, ite_eq_left hx, Pi.smul_apply, smul_eq_mul] at hh
    simp only [markedForcing, cutTest, ite_eq_left hx, hh]
    ring
  · simp [markedForcing, cutTest, hx]

private theorem responseIntegrand_sub_mul (M : Model d) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) (c : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (x : Point d) :
    r u * backward M s u (markedForcing M (fun x => f x - c*g x) u) x =
      r u * backward M s u (markedForcing M f u) x - c *
        (r u * backward M s u (markedForcing M g u) x) := by
  have hb {φ : Point d → ℝ} (hφ : BB φ) : BB (markedForcing M φ u) :=
    (boundedBorel_markedForcing M hφ).comp (g := fun x : Point d => (u,x)) ((measurable_const (a := u)).prodMk measurable_id)
  rw [forcing_sub_mul M hf hg c (hs.trans hsu),
    backward_sub_mul M hs hsu (hb hf).meas (hb hg).meas (hb hf).bound.choose_spec
      (hb hg).bound.choose_spec]
  ring

private theorem response_sum_sub_mul {s t a b d c : ℝ} {f g h : ℝ → ℝ}
    (hst : s ≤ t) (hf : IntervalIntegrable f volume s t)
    (hg : IntervalIntegrable g volume s t)
    (he : ∀ u, s ≤ u → h u = f u - c*g u) :
    d * (a - c*b) + (∫ u in s..t, h u) =
      d*a + (∫ u in s..t, f u) - c * (d*b + (∫ u in s..t, g u)) := by
  have hi : (∫ u in s..t, h u) = ∫ u in s..t, (f u - c * g u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hst] at hu
    exact he u hu.1
  rw [hi, intervalIntegral.integral_sub hf (hg.const_mul c),intervalIntegral.integral_const_mul c]
  ring

theorem markedResponse_sub_mul (M : Model d) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ H) :
    markedResponse M (fun x => f x - c*g x) s H =
      fun x => markedResponse M f s H x - c * markedResponse M g s H x := by
  funext x
  exact response_sum_sub_mul (a := f x) (b := g x) (d := r s) (c := c)
    (h := fun u => r u * backward M s u (markedForcing M (fun x => f x - c*g x) u) x)
    hst (intervalIntegrable_markedForcing_response M hf hs hst x)
    (intervalIntegrable_markedForcing_response M hg hs hst x)
    (fun _ hu => responseIntegrand_sub_mul M hf hg c hs hu x)

private theorem responseBB (M : Model d) {f : Point d → ℝ} (hf : BB f) {s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ H) : BB (markedResponse M f s H) :=
  (boundedBorel_markedResponse M hf (s := fun _ : Unit => s) measurable_const
    (fun _ => hs) (fun _ => hst)).comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem bbInt {f : Point d → ℝ} (hf : BB f) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Integrable f μ :=
  .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)

private theorem cov_sub_mul (A : (Point d → ℝ) → ℝ)
    (ha : ∀ {f g : Point d → ℝ}, BB f → BB g → ∀ c : ℝ,
      A (fun x => f x - c * g x) = A f - c * A g)
    {f g h : Point d → ℝ} (hf : BB f) (hg : BB g) (hh : BB h) (c : ℝ) :
    testCov A (fun x => f x - c*g x) h = testCov A f h - c * testCov A g h := by
  have he : (fun x => (f x - c*g x)*h x) = (fun x => f x*h x - c*(g x*h x)) := by
    funext x; ring
  unfold testCov
  rw [he,ha (hf.mul hh) (hg.mul hh),ha hf hg]
  ring

theorem markedLimitCov_sub_mul_left (M : Model d) {f g h : Point d → ℝ}
    (hf : BB f) (hg : BB g) (hh : BB h) (c : ℝ) (hH : 0 ≤ H) :
    markedLimitCov M H (fun x => f x - c*g x) H h =
      markedLimitCov M H f H h - c * markedLimitCov M H g H h := by
  rw [markedLimitCov_eq_response M (hf.sub ((BB.const c).mul hg)) hh hH hH,
    markedLimitCov_eq_response M hf hh hH hH,markedLimitCov_eq_response M hg hh hH hH,
    markedResponse_sub_mul M hf hg c le_rfl hH,
    cov_sub_mul _ _ (responseBB M hf le_rfl hH) (responseBB M hg le_rfl hH)
      (responseBB M hh le_rfl hH)]
  · rw [mul_add, ← sub_add_sub_comm, ← integral_const_mul, ← integral_sub
      (integrableOn_markedResponse_birthCov M hf hh hH hH)
      ((integrableOn_markedResponse_birthCov M hg hh hH hH).const_mul c)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have hst : s ≤ H := hs.2.le.trans (min_le_left _ _)
    dsimp only
    rw [markedResponse_sub_mul M hf hg c hs.1.le hst]
    apply cov_sub_mul _ _ (responseBB M hf hs.1.le hst) (responseBB M hg hs.1.le hst)
      (responseBB M hh hs.1.le hst)
    intro a b ha hb z
    simp only [fluidLiveMean_eq_setIntegral]
    rw [integral_sub (bbInt ha _) ((bbInt hb _).const_mul z), integral_const_mul]
    ring
  · intro a b ha hb z
    rw [integral_sub (bbInt ha _) ((bbInt hb _).const_mul z), integral_const_mul]

theorem markedLimitCov_swap (M : Model d) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) (hH : 0 ≤ H) :
    markedLimitCov M H f H g = markedLimitCov M H g H f := by
  have hc (A : (Point d → ℝ) → ℝ) (a b : Point d → ℝ) : testCov A a b = testCov A b a := by
    simp only [testCov, mul_comm]
  rw [markedLimitCov_eq_response M hf hg hH hH,markedLimitCov_eq_response M hg hf hH hH]
  exact congrArg₂ (· + ·) (hc _ _ _) (setIntegral_congr_fun measurableSet_Ioo fun _ _ => hc _ _ _)

private theorem sumBB {f : Fin p → Point d → ℝ}
    (hf : ∀ i, BB (f i)) (a : Fin p → ℝ) (s : Finset (Fin p)) :
    BB (fun x => ∑ i ∈ s, a i * f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (BB.const (A := Point d) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((BB.const _).mul (hf i)).add ih

private theorem sumCov (M : Model d) {f : Fin p → Point d → ℝ} {g : Point d → ℝ}
    (hf : ∀ i, BB (f i)) (hg : BB g) (a : Fin p → ℝ) (hH : 0 ≤ H) (s : Finset (Fin p)) :
    markedLimitCov M H (fun x => ∑ i ∈ s, a i * f i x) H g =
      ∑ i ∈ s, a i * markedLimitCov M H (f i) H g := by
  induction s using Finset.induction_on with
  | empty => simpa using markedLimitCov_sub_mul_left M hg hg hg 1 hH
  | @insert i s hi ih =>
    have he := markedLimitCov_sub_mul_left M (sumBB hf a s) (hf i) hg (-a i) hH
    rw [ih] at he
    simpa only [Finset.sum_insert hi,neg_mul,sub_neg_eq_add,add_comm] using he

/-- Centered test for a single coordinate. -/
def posteriorCenteredMark (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (i : Fin p) (x : Point d) : ℝ :=
  posteriorMark M f i.succ x - posteriorExpectation M f i * M.likelihood x

private theorem centeredBB (M : Model d) (f : Fin p → Point d →ᵇ ℝ) (i : Fin p) :
    BB (posteriorCenteredMark M f i) :=
  (posteriorMark_bb M f i.succ).sub ((BB.const _).mul (likelihood M))

/-- Signed test of the centered contrast, before division by the evidence. -/
def posteriorContrastMark (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (x : Point d) : ℝ :=
  ∑ i, a i * posteriorCenteredMark M f i x

theorem posteriorContrastMark_bb (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) : BB (posteriorContrastMark M f a) :=
  sumBB (centeredBB M f) a _

private theorem centeredCov (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (hH : 0 ≤ H) (i j : Fin p) :
    posteriorCov M f H i j = M.evidence⁻¹ * (M.evidence⁻¹ *
      markedLimitCov M H (posteriorCenteredMark M f i) H (posteriorCenteredMark M f j)) := by
  have he {g : Point d → ℝ} (hg : BB g) (k : Fin p) :
      markedLimitCov M H g H (posteriorCenteredMark M f k) =
        markedLimitCov M H g H (posteriorMark M f k.succ) -
          posteriorExpectation M f k * markedLimitCov M H g H M.likelihood := by
    rw [markedLimitCov_swap M hg (centeredBB M f k) hH,
      show posteriorCenteredMark M f k = (fun x => posteriorMark M f k.succ x - posteriorExpectation M f k * M.likelihood x) from rfl, markedLimitCov_sub_mul_left M (posteriorMark_bb M f k.succ)
        (likelihood M) hg _ hH, markedLimitCov_swap M (posteriorMark_bb M f k.succ) hg hH,
      markedLimitCov_swap M (likelihood M) hg hH]
  have hl := markedLimitCov_sub_mul_left M (posteriorMark_bb M f i.succ)
    (likelihood M) (centeredBB M f j) (posteriorExpectation M f i) hH
  change markedLimitCov M H (posteriorCenteredMark M f i) H _ = _ at hl
  rw [hl,he (posteriorMark_bb M f i.succ), he (likelihood M)]
  simp only [posteriorCov, posteriorRatioCov, posteriorMarkCov,
    show posteriorMark M f 0 = M.likelihood from rfl]
  ring

theorem posteriorContrastVariance_eq_marked (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (hH : 0 ≤ H) :
    posteriorContrastVariance a (posteriorCov M f H) = M.evidence⁻¹ * (M.evidence⁻¹ *
      markedLimitCov M H (posteriorContrastMark M f a) H (posteriorContrastMark M f a)) := by
  have he {g : Point d → ℝ} (hg : BB g) :
      markedLimitCov M H (posteriorContrastMark M f a) H g =
      ∑ i, a i * markedLimitCov M H (posteriorCenteredMark M f i) H g :=
    sumCov M (centeredBB M f) hg a hH _
  rw [he (posteriorContrastMark_bb M f a)]
  simp only [posteriorContrastVariance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [markedLimitCov_swap M (centeredBB M f i) (posteriorContrastMark_bb M f a) hH,
    he (centeredBB M f i)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [centeredCov M f hH,markedLimitCov_swap M (centeredBB M f j) (centeredBB M f i) hH]
  ring


theorem integral_posteriorContrastMark (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) : ∫ x, posteriorContrastMark M f a x ∂M.prior = 0 := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  unfold posteriorContrastMark
  rw [integral_finsetSum _ (fun i _ => (bbInt (centeredBB M f i) M.prior).const_mul (a i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul]
  unfold posteriorCenteredMark
  rw [integral_sub (bbInt (posteriorMark_bb M f i.succ) M.prior)
    (M.integrable_likelihood.const_mul _),integral_const_mul]
  let A := ∫ x, M.likelihood x * f i x ∂M.prior
  change a i * (A - A / M.evidence * M.evidence) = 0
  rw [div_mul_cancel₀ _ hz.ne', sub_self, mul_zero]

/-- At zero the variance is the initial self-normalized importance variance. -/
theorem posteriorContrastVariance_zero (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) :
    posteriorContrastVariance a (posteriorCov M f 0) =
      (∫ x, posteriorContrastMark M f a x ^ 2 ∂M.prior) / M.evidence ^ 2 := by
  have hb := posteriorContrastMark_bb M f a
  rw [posteriorContrastVariance_eq_marked M f a le_rfl, markedLimitCov_zero M hb hb,
    testCov, integral_posteriorContrastMark]
  simp only [pow_two]
  ring

theorem posteriorContrastMark_eq (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (x : Point d) :
    posteriorContrastMark M f a x = M.likelihood x *
      ((∑ i, a i * f i x) - ∑ i, a i * posteriorExpectation M f i) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a i * (M.likelihood x * f i x - posteriorExpectation M f i * M.likelihood x) = _
  ring

theorem posteriorContrastMark_not_ae_const (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    ¬ ∃ c : ℝ, posteriorContrastMark M f a =ᵐ[M.prior] fun _ => c := by
  rintro ⟨c,hc⟩
  have h0 : c = 0 := by simpa [integral_posteriorContrastMark] using (integral_congr_ae hc).symm
  apply hn
  refine ⟨∑ i, a i * posteriorExpectation M f i, ?_⟩
  filter_upwards [hc] with x hx
  change posteriorContrastMark M f a x = c at hx
  rw [h0, posteriorContrastMark_eq] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (M.likelihood_pos x).ne')

/-- Positive asymptotic variance for every prior-nonconstant posterior contrast. -/
theorem posteriorContrastVariance_pos (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (hH : 0 ≤ H)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    0 < posteriorContrastVariance a (posteriorCov M f H) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  rw [posteriorContrastVariance_eq_marked M f a hH]
  exact mul_pos (inv_pos.mpr hz) (mul_pos (inv_pos.mpr hz)
    (markedLimitCov_pos_of_not_ae_const M (posteriorContrastMark_bb M f a) hH
      (posteriorContrastMark_not_ae_const M f a hn)))


/-- Full prior support and continuity extend the identity even to positions
selected adaptively by the sampler. Centering removes the constant exactly. -/
theorem posteriorContrastMark_eq_zero_of_ae_const (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (hc : ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    posteriorContrastMark M f a = fun _ => 0 := by
  obtain ⟨c,hc⟩ := hc
  have hf : Continuous (fun x => ∑ i, a i * f i x) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (f i).continuous
  have he := (hf.ae_eq_iff_eq M.prior continuous_const).mp hc
  let b := c - ∑ i, a i * posteriorExpectation M f i
  have hb : posteriorContrastMark M f a = fun x => M.likelihood x * b := by
    funext x
    have hx : (∑ i, a i * f i x) = c := congrFun he x
    rw [posteriorContrastMark_eq, hx]
  have hi := integral_posteriorContrastMark M f a
  rw [hb, integral_mul_const] at hi
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have h0 : b = 0 := (mul_eq_zero.mp hi).resolve_left hz.ne'
  simp [hb,h0]

/-- The contrast covariance can be singular exactly in the directions that
are constant under the prior. This includes all duplicate-mark differences. -/
theorem posteriorContrastVariance_eq_zero_iff (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (hH : 0 ≤ H) :
    posteriorContrastVariance a (posteriorCov M f H) = 0 ↔
      ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c := by
  constructor
  · exact fun he => by_contra fun hn => (posteriorContrastVariance_pos M f a hH hn).ne' he
  · intro hc
    rw [posteriorContrastVariance_eq_marked M f a hH, posteriorContrastMark_eq_zero_of_ae_const M f a hc]
    have hz : markedLimitCov M H (fun _ => 0) H (fun _ => 0) = 0 := by
      simpa using markedLimitCov_sub_mul_left M (BB.const 0) (BB.const 0) (BB.const 0) 1 hH
    rw [hz,mul_zero,mul_zero]

theorem posteriorContrastVariance_pos_iff (M : Model d) (f : Fin p → Point d →ᵇ ℝ)
    (a : Fin p → ℝ) (hH : 0 ≤ H) :
    0 < posteriorContrastVariance a (posteriorCov M f H) ↔
      ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c :=
  ⟨fun h hc => h.ne' ((posteriorContrastVariance_eq_zero_iff M f a hH).mpr hc),
    posteriorContrastVariance_pos M f a hH⟩

end NestedSampling
