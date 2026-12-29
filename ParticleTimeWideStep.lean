module

public import ParticleTimeWideDefs
public import ParticleSeed
import CopyMultiplicity
import RefreshGaussianRows
import KernelComparison

/-! # Conditional probability of a birth in the selected band

The target is determined by the cloud before the fresh order. The
tracked label can be deleted only on a complete tie. In that case
every survivor can produce a birth at the required likelihood.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Lower bounds on the chance of a band move and of an exact copy. -/
def WideKernel (ε b : ℝ) : Prop :=
  ∀ x z : Point d,
    (b ≤ replacementTest M (M.mass z)
      ({y | M.likelihood y ≤ M.likelihood x ∧ ε ≤ holdCDF M x (M.likelihood y)}.indicator
        (fun _ => 1)) x) ∧
    (ε ≤ holdCDF M x (M.likelihood z) → b ≤ replacementTest M (M.mass z)
      ({y | M.likelihood y = M.likelihood x}.indicator (fun _ => 1)) x)

private theorem wide_live (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => live M.toSamplerData n ω j) := by
  let D := M.toSamplerData
  cases j with
  | zero => exact (comap_measurable (completedHistory D n 0)).fst
  | succ j =>
    have hX := (measurable_live_deletionHistory D n j).mono (deletionSigma_le_completed_succ D n j) le_rfl
    have he : Measurable[completedFiltration D n (j+1)] (fun ω : Noise D n => ω.2 j) :=
      ((measurable_pi_apply (Fin.last j)).comp measurable_snd).comp
        (comap_measurable (completedHistory D n (j+1)))
    have hv := (measurable_victim D n).comp (hX.prodMk he.fst)
    let : MeasurableSpace (Noise D n) := completedFiltration D n (j+1)
    apply Measurable.of_eval
    intro a
    simp only [live,Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hv)
      (measurable_birth_at_completion D n j) hX.eval

theorem measurable_wideBest (n : ℕ) (i : Label n) (j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n j] {ω | wideBest M n i ω j} := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have hm (a : Label n) : Measurable (fun ω => M.likelihood (live M.toSamplerData n ω j a)) :=
    M.toSamplerData.likelihood_measurable.comp ((measurable_pi_apply a).comp (wide_live M n j))
  exact measurableSet_eq_fun (hm i)
    ((Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
      (fun (a : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) a)).measurable.comp
      (Measurable.of_eval hm))

private theorem wide_target {α : Type*} [MeasurableSpace α] (ε : ℝ)
    (n : ℕ) (i : Label n) (j : ℕ) (W : α → Noise M.toSamplerData n)
    (hX : Measurable (fun a => live M.toSamplerData n (W a) j))
    {Y : α → Point d} (hY : Measurable Y) :
    MeasurableSet {a | Y a ∈ wideTarget M ε n i (W a) j} := by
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
  let H := {a | M.likelihood (Y a) = M.likelihood (X a)}
  let G := {a | M.likelihood (Y a) ≤ M.likelihood (X a) ∧
    ε ≤ holdCDF M (X a) (M.likelihood (Y a))}
  have hH : MeasurableSet H := measurableSet_eq_fun (hL.comp hY) (hL.comp hx)
  have hG : MeasurableSet G := (measurableSet_le (hL.comp hY) (hL.comp hx)).inter
    (measurableSet_le measurable_const (hc hY))
  have he : {a | Y a ∈ wideTarget M ε n i (W a) j} = (R ∩ H) ∪ (Rᶜ ∩ G) := by
    ext a
    by_cases h : wideReady M ε n i (W a) j <;> simp [wideTarget,h,R,H,G,X]
  rw [he]
  exact (hR.inter hH).union (hR.compl.inter hG)

theorem measurable_wideBirth (ε : ℝ) (n : ℕ) (i : Label n) (j : ℕ) :
    MeasurableSet[completedFiltration M.toSamplerData n (j+1)]
      {ω | wideBirth M ε n i ω j} :=
  @wide_target d M (Noise M.toSamplerData n) (completedFiltration M.toSamplerData n (j+1))
    ε n i j id ((wide_live M n j).mono ((completedFiltration M.toSamplerData n).mono
      (Nat.le_succ j)) le_rfl) _ (measurable_birth_at_completion M.toSamplerData n j)

variable {ε b : ℝ}

private theorem wide_tied_survivor (hε : ε ≤ 1/2) (hk : WideKernel M ε b)
    (n j : ℕ) (i : Label n) (ω : Noise M.toSamplerData n)
    (he : ∀ a, M.likelihood (live M.toSamplerData n ω j a) =
      M.likelihood (live M.toSamplerData n ω j i)) (v a : Label n) :
    b ≤ replacementTest M (M.mass (live M.toSamplerData n ω j v))
      ((wideTarget M ε n i ω j).indicator (fun _ => 1)) (live M.toSamplerData n ω j a) := by
  let X := live M.toSamplerData n ω j
  have hR : wideReady M ε n i ω j := by
    intro k
    rw [he k]
    exact hε.trans (holdCDF_half M _)
  have hq : ε ≤ holdCDF M (X a) (M.likelihood (X v)) := by
    rw [(he v).trans (he a).symm]
    exact hε.trans (holdCDF_half M _)
  rw [wideTarget,ite_eq_left hR,← he a]
  exact (hk _ _).2 hq

private theorem wide_survivor (hε : ε ≤ 1/2) (hk : WideKernel M ε b)
    (n j : ℕ) (i : Label n) (ω : Noise M.toSamplerData n) (hi : wideBest M n i ω j) :
    let X := live M.toSamplerData n ω j
    let v := victim M.toSamplerData X (ω.2 j).1
    ∃ a : Fin (n+1), b ≤ replacementTest M (M.mass (X v))
      ((wideTarget M ε n i ω j).indicator (fun _ => 1)) (X (v.succAbove a)) := by
  intro X v
  by_cases hv : i = v
  · have he (a : Label n) : M.likelihood (X a) = M.likelihood (X i) :=
      le_antisymm ((Finset.le_sup' (fun k => M.likelihood (X k)) (Finset.mem_univ a)).trans_eq
        (show highest M n ω j = M.likelihood (X i) from Eq.symm hi))
        (by rw [hv]; exact victim_min M.toSamplerData X (ω.2 j).1 a)
    exact ⟨0,wide_tied_survivor M hε hk n j i ω he v _⟩
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hv
  refine ⟨a,?_⟩
  rw [ha,wideTarget]
  split
  · rename_i hr
    exact (hk _ _).2 (hr v)
  · exact (hk _ _).1

private theorem wide_test_bound (ε : ℝ) (n : ℕ) (i : Label n) (j : ℕ)
    (ω : Noise M.toSamplerData n) (x : Point d) :
    |(wideTarget M ε n i ω j).indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ wideTarget M ε n i ω j <;> simp [hx]

private theorem wide_step_of_mean {c : ℝ}
    (n j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hm : ∀ ω ∈ A, let X := live M.toSamplerData n ω j
      let v := victim M.toSamplerData X (ω.2 j).1
      let f := (wideTarget M ε n i ω j).indicator (fun _ => (1:ℝ))
      c ≤ (∑ a : Fin (n+1), replacementTest M (M.mass (X v)) f (X (v.succAbove a))) / (n+1:ℝ)) :
    c * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | wideBirth M ε n i ω j}) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let E := {ω | wideBirth M ε n i ω j}
  have hG := (deletionSigma_le_completed_succ D n j).trans ((completedFiltration D n).le _)
  have hA' : MeasurableSet[deletionSigma D n j] A := completed_le_deletionSigma D n j _ hA
  have hE : MeasurableSet E := (completedFiltration D n).le _ _ (measurable_wideBirth M ε n i j)
  have hI : Integrable (E.indicator (1 : Noise D n → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have ht : MeasurableSet[(deletionSigma D n j).prod inferInstance]
      {p : Noise D n × Point d | p.2 ∈ wideTarget M ε n i p.1 j} :=
    @wide_target d M (Noise D n × Point d) ((deletionSigma D n j).prod inferInstance)
      ε n i j Prod.fst ((measurable_live_deletionHistory D n j).comp measurable_fst)
      Prod.snd measurable_snd
  have hc := condExp_seedBirth (RefreshSchedule.gaussian M) n j
    (fun w _ => (wideTarget M ε n i w j).indicator (fun _ => 1))
    (fun _ => measurable_const.indicator ht)
    (fun w _ => wide_test_bound M ε n i j w)
  simp only [RefreshSchedule.gaussian_birth] at hc
  rw [← integral_indicator_one ((hG _ hA').inter hE),← Set.indicator_indicator,
    integral_indicator (hG _ hA'),← setIntegral_condExp hG hI hA',
    mul_comm,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem (hG _ hA')] with ω hω hw
  have hf : Measurable ((wideTarget M ε n i ω j).indicator (fun _ => (1:ℝ))) :=
    measurable_const.indicator (wide_target M ε n i j (fun _ => ω) measurable_const measurable_id)
  refine le_trans ?_ hω.ge
  simp only [seedBirthMean,RefreshSchedule.gaussian_live,RefreshSchedule.gaussian_moves,
    refreshProduct_gaussian_eq_replacementTest M _ _ hf (wide_test_bound M ε n i j ω)]
  exact hm ω hw

/-- On any completed history with a highest tracked label, the next
birth reaches the history-dependent target with probability at least b/N. -/
theorem wide_step (hε : ε ≤ 1/2) (hb : 0 < b) (hk : WideKernel M ε b)
    (n j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hi : ∀ ω ∈ A, wideBest M n i ω j) :
    b / population n * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | wideBirth M ε n i ω j}) := by
  apply wide_step_of_mean M n j i A hA
  intro ω hw X v f
  let q := M.mass (X v)
  have hn (k : ℕ) : 0 ≤ (attemptTest M q)^[k] f := by
    induction k with
    | zero => exact fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M q ih
  obtain ⟨a,ha⟩ := wide_survivor M hε hk n j i ω (hi ω hw)
  refine (div_le_div_of_nonneg_left hb.le (by positivity : 0 < (n+1:ℝ))
    (show (n+1:ℝ) ≤ population n by unfold population; linarith)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact ha.trans (Finset.single_le_sum (fun a _ => hn M.T (X (v.succAbove a))) (Finset.mem_univ a))

/-- On a complete tie, every survivor has the same lower bound on the
probability of copying the highest likelihood. -/
theorem wide_step_tie (hε : ε ≤ 1/2) (_hb : 0 < b) (hk : WideKernel M ε b)
    (n j : ℕ) (i : Label n) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hi : ∀ ω ∈ A, ∀ a : Label n, wideBest M n a ω j) :
    b * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | wideBirth M ε n i ω j}) := by
  apply wide_step_of_mean M n j i A hA
  intro ω hw X v f
  have he (a) : M.likelihood (X a) = M.likelihood (X i) :=
    Eq.trans (hi ω hw a) (Eq.symm (hi ω hw i))
  apply (le_div_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
  have hs : b * (n+1:ℝ) = ∑ _ : Fin (n+1), b := by simp [mul_comm]
  rw [hs]
  exact Finset.sum_le_sum fun a _ => wide_tied_survivor M hε hk n j i ω he v (v.succAbove a)

end ParticleReview.Shrinking
