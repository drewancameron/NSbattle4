module

public import ParticleTimeFreeDefs
import all ParticleTimeWideStep
import all ParticleTimeWideKernel
import RefreshGaussianRows
import KernelComparison

/-! # Birth probabilities from a growing set of eligible survivors

The set of eligible labels is determined before the fresh order.
The count in the conditional bound is taken after deleting its selected
victim. The final agreement bound uses all remaining labels.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem free_target {α : Type*} [MeasurableSpace α] (ε : ℝ)
    (n : ℕ) (i : Label n) (j k : ℕ) (W : α → Noise M.toSamplerData n)
    (hX : Measurable (fun a => live M.toSamplerData n (W a) j))
    {Y : α → Point d} (hY : Measurable Y) :
    MeasurableSet {a | Y a ∈ freeTarget M ε n i (W a) j k} := by
  classical
  let X := fun a => live M.toSamplerData n (W a) j i
  have hx : Measurable X := (measurable_pi_apply i).comp hX
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hc {Z : α → Point d} (hZ : Measurable Z) :
      Measurable (fun a => holdCDF M (X a) (M.likelihood (Z a))) := by
    have ht := (holdCDF_measurable M).comp (hx.prodMk (hL.comp hZ))
    exact ht
  let R := {a | wideReady M ε n i (W a) j}
  have hR : MeasurableSet R := by
    unfold R wideReady
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    have hk : Measurable (fun a => live M.toSamplerData n (W a) j k) :=
      (measurable_pi_apply k).comp hX
    exact measurableSet_le measurable_const (hc hk)

  by_cases hk : k < n+2
  · let H := {a | M.likelihood (Y a) ≤ M.likelihood (X a)}
    let G := {a | Y a ∈ freeZone M ε (X a)}
    have hH : MeasurableSet H := measurableSet_le (hL.comp hY) (hL.comp hx)
    have hG : MeasurableSet G := (measurableSet_le (hY.sub hx).norm measurable_const).inter
      (hH.inter (measurableSet_le measurable_const (hc hY)))
    have he : {a | Y a ∈ freeTarget M ε n i (W a) j k} = (R ∩ H) ∪ (Rᶜ ∩ G) := by
      ext a
      by_cases h : wideReady M ε n i (W a) j <;> simp [freeTarget,hk,h,R,H,G,X]
    rw [he]
    exact (hR.inter hH).union (hR.compl.inter hG)
  · let T := {a | freeTied M n i (W a) j}
    have hT : MeasurableSet T := by
      unfold T freeTied
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro b
      exact measurableSet_eq_fun (hL.comp ((measurable_pi_apply b).comp hX)) (hL.comp hx)
    let H := {a | M.likelihood (Y a) = M.likelihood (X a)}
    let G := {a | Y a = X a}
    have hH : MeasurableSet H := measurableSet_eq_fun (hL.comp hY) (hL.comp hx)
    have hG : MeasurableSet G := measurableSet_eq_fun hY hx
    have he : {a | Y a ∈ freeTarget M ε n i (W a) j k} = (T ∩ H) ∪ (Tᶜ ∩ G) := by
      ext a
      by_cases h : freeTied M n i (W a) j <;> simp [freeTarget,hk,h,T,H,G,X]
    rw [he]
    exact (hT.inter hH).union (hT.compl.inter hG)

theorem measurable_freeBirth (ε : ℝ) (n : ℕ) (i : Label n) (j k : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+k+1)]
      {ω | freeBirth M ε n i ω j k} :=
  @free_target d M (Noise M.toSamplerData n) (completedFiltration M.toSamplerData n (j+k+1))
    ε n i (j+k) k id ((wide_live M n (j+k)).mono ((completedFiltration M.toSamplerData n).mono
      (Nat.le_succ (j+k))) le_rfl) _ (measurable_birth_at_completion M.toSamplerData n (j+k))

variable {ε b : ℝ}

private theorem free_test_bound (ε : ℝ) (n : ℕ) (i : Label n) (j k : ℕ)
    (ω : Noise M.toSamplerData n) (x : Point d) :
    |(freeTarget M ε n i ω j k).indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ freeTarget M ε n i ω j k <;> simp [hx]

private theorem free_step_of_mean {c : ℝ}
    (n j k : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n (j+k)] A)
    (hm : ∀ ω ∈ A, let X := live M.toSamplerData n ω (j+k)
      let v := victim M.toSamplerData X (ω.2 (j+k)).1
      let f := (freeTarget M ε n i ω (j+k) k).indicator (fun _ => (1:ℝ))
      c ≤ (∑ a : Fin (n+1), replacementTest M (M.mass (X v)) f (X (v.succAbove a))) / (n+1:ℝ)) :
    c * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | freeBirth M ε n i ω j k}) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let E := {ω | freeBirth M ε n i ω j k}
  have hG := (deletionSigma_le_completed_succ D n (j+k)).trans ((completedFiltration D n).le _)
  have hA' : MeasurableSet[deletionSigma D n (j+k)] A := completed_le_deletionSigma D n (j+k) _ hA
  have hE : MeasurableSet E := (completedFiltration D n).le _ _ (measurable_freeBirth M ε n i j k)
  have hI : Integrable (E.indicator (1 : Noise D n → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have ht : MeasurableSet[(deletionSigma D n (j+k)).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ freeTarget M ε n i p.1 (j+k) k} :=
    @free_target d M (Noise D n × Point d) ((deletionSigma D n (j+k)).prod inferInstance)
      ε n i (j+k) k Prod.fst ((measurable_live_deletionHistory D n (j+k)).comp measurable_fst)
      Prod.snd measurable_snd
  have hc := condExp_seedBirth (RefreshSchedule.gaussian M) n (j+k)
    (fun w _ => (freeTarget M ε n i w (j+k) k).indicator (fun _ => 1))
    (fun _ => measurable_const.indicator ht)
    (fun w _ => free_test_bound M ε n i (j+k) k w)
  simp only [RefreshSchedule.gaussian_birth] at hc
  rw [← integral_indicator_one ((hG _ hA').inter hE),← Set.indicator_indicator,
    integral_indicator (hG _ hA'),← setIntegral_condExp hG hI hA',
    mul_comm,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem (hG _ hA')] with ω hω hw
  have hf : Measurable ((freeTarget M ε n i ω (j+k) k).indicator (fun _ => (1:ℝ))) :=
    measurable_const.indicator (free_target M ε n i (j+k) k (fun _ => ω) measurable_const measurable_id)
  refine le_trans ?_ hω.ge
  simp only [seedBirthMean,RefreshSchedule.gaussian_live,RefreshSchedule.gaussian_moves,
    refreshProduct_gaussian_eq_replacementTest M _ _ hf (free_test_bound M ε n i (j+k) k ω)]
  exact hm ω hw

private theorem free_tie_reject (x z : Point d) (he : M.likelihood z = M.likelihood x) :
    (1/2:ℝ)^M.T ≤ replacementTest M (M.mass z)
      ({y | M.likelihood y = M.likelihood x}.indicator (fun _ => 1)) x := by
  have hA : MeasurableSet {y | M.likelihood y = M.likelihood x} :=
    measurableSet_eq_fun M.toSamplerData.likelihood_measurable measurable_const
  refine wide_guide M x z hA (fun _ => {x}) ?_ (mem_singleton x) (by norm_num) ?_
  · rintro y rfl
    rfl
  rintro j y (rfl : y = x)
  rw [he]
  exact ⟨mem_singleton _,(holdCDF_half M _).trans (measureReal_mono fun _ h => Or.inr h)⟩

private theorem free_le_target (x z y : Point d) (h : M.likelihood x ≤ M.likelihood y) :
    replacementTest M (M.mass z) ({u | M.likelihood u ≤ M.likelihood x}.indicator (fun _ => 1)) x ≤
    replacementTest M (M.mass z) ({u | M.likelihood u ≤ M.likelihood y}.indicator (fun _ => 1)) x := by
  let f (t : Point d) := {u | M.likelihood u ≤ M.likelihood t}.indicator (fun _ => (1:ℝ))
  have hf (t) : Measurable (f t) := measurable_const.indicator
    (measurableSet_le M.toSamplerData.likelihood_measurable measurable_const)
  have hb (t u) : |f t u| ≤ 1 := by
    unfold f
    by_cases hu : M.likelihood u ≤ M.likelihood t <;> simp [hu]
  suffices ∀ k : ℕ, (attemptTest M (M.mass z))^[k] (f x) ≤
      (attemptTest M (M.mass z))^[k] (f y) from this M.T x
  intro k
  induction k with
  | zero =>
    intro u
    simp only [Function.iterate_zero_apply,f]
    by_cases hu : M.likelihood u ≤ M.likelihood x
    · simp [hu,hu.trans h]
    simp only [Set.indicator_of_notMem (show u ∉ {u | M.likelihood u ≤ M.likelihood x} from hu)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact attemptTest_mono M _ (measurable_iterate_attemptTest M _ k (hf x))
      (measurable_iterate_attemptTest M _ k (hf y)) (abs_iterate_attemptTest_le M _ k (hb x))
      (abs_iterate_attemptTest_le M _ k (hb y)) ih

private theorem free_survivor (hk : FreeKernel M ε b) (hb : b ≤ (1/2:ℝ)^M.T)
    (n l k : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) (v a : Label n)
    (hi : wideBest M n i ω l) (hr : n+2 ≤ k → wideReady M ε n i ω l)
    (ha : freeEligible M ε n i ω l k a) :
    let X := live M.toSamplerData n ω l
    b ≤ replacementTest M (M.mass (X v))
      ((freeTarget M ε n i ω l k).indicator (fun _ => 1)) (X a) := by
  intro X
  unfold freeTarget freeEligible at *
  dsimp only
  by_cases ht : k < n+2
  · rw [ite_eq_left ht] at ha ⊢
    by_cases h : wideReady M ε n i ω l
    · rw [ite_eq_left h]
      have hx : M.likelihood (X a) ≤ M.likelihood (X i) :=
        (Finset.le_sup' (fun u => M.likelihood (X u)) (Finset.mem_univ a)).trans_eq (Eq.symm hi)
      exact (hk _ _).2.2.trans (free_le_target M _ _ _ hx)
    rw [ite_eq_right h]
    exact (hk _ _).1 _ (ha.resolve_left h)
  rw [ite_eq_right ht] at ha ⊢
  by_cases h : freeTied M n i ω l
  · rw [ite_eq_left h,← h a]
    exact hb.trans (free_tie_reject M _ _ ((h v).trans (h a).symm))
  rw [ite_eq_right h]
  have hx : X a = X i := ha.resolve_left h
  rw [hx]
  exact (hk _ _).2.1 (hr (le_of_not_gt ht) v)

/-- Count the eligible labels among the actual survivors. -/
theorem free_step (hk : FreeKernel M ε b) (hb : b ∈ Ioc (0:ℝ) ((1/2:ℝ)^M.T))
    (n j k r : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n (j+k)] A)
    (hi : ∀ ω ∈ A, wideBest M n i ω (j+k) ∧ (n+2 ≤ k → wideReady M ε n i ω (j+k)))
    (he : ∀ ω ∈ A, let v := victim M.toSamplerData (live M.toSamplerData n ω (j+k)) (ω.2 (j+k)).1
      open scoped Classical in
      r+1 ≤ 2 * (Finset.univ.filter fun a : Fin (n+1) =>
        freeEligible M ε n i ω (j+k) k (v.succAbove a)).card) :
    ((r:ℝ)+1) * (b / (2 * population n)) * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | freeBirth M ε n i ω j k}) := by
  classical
  apply free_step_of_mean M n j k i A hA
  intro ω hw X v f
  let q := M.mass (X v)
  let F (a : Fin (n+1)) := replacementTest M q f (X (v.succAbove a))
  let B := Finset.univ.filter fun a : Fin (n+1) => freeEligible M ε n i ω (j+k) k (v.succAbove a)
  have hn (m : ℕ) : 0 ≤ (attemptTest M q)^[m] f := by
    induction m with
    | zero => exact fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M q ih
  have hcount : (r:ℝ) + 1 ≤ 2 * (B.card:ℝ) := by exact_mod_cast he ω hw
  have hb' := hb.1
  have hs : (B.card:ℝ) * b ≤ ∑ a, F a := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum (s := B) (g := F) fun a ha => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => hn M.T _))
    exact free_survivor M hk hb.2 n (j+k) k i ω v (v.succAbove a)
      (hi ω hw).1 (hi ω hw).2 (Finset.mem_filter.mp ha).2
  have hp : 0 < population n := by unfold population; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)+1))
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (show (n:ℝ)+1 ≤ population n by unfold population; linarith))
  field_simp
  linarith only [hcount]

/-- With all live likelihoods tied, every survivor has a chance at least
one half of failing each attempt against the victim. -/
theorem free_tie_step (n j k : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hk : n+2 ≤ k)
    (hA : MeasurableSet[completedFiltration M.toSamplerData n (j+k)] A)
    (hi : ∀ ω ∈ A, freeTied M n i ω (j+k)) :
    (1/2:ℝ)^M.T * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | freeBirth M ε n i ω j k}) := by
  apply free_step_of_mean M n j k i A hA
  intro ω hw X v f
  have he := hi ω hw
  apply (le_div_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
  have hs : (1/2:ℝ)^M.T * (n+1:ℝ) = ∑ _ : Fin (n+1), (1/2:ℝ)^M.T := by simp [mul_comm]
  rw [hs]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold f freeTarget
  dsimp only
  rw [ite_eq_right (not_lt.mpr hk),ite_eq_left he,← he (v.succAbove a)]
  exact free_tie_reject M _ _ ((he v).trans (he _).symm)

end ParticleReview.Shrinking
