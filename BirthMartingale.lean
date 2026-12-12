module

public import ConditionalBirth
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Centred birth innovations on the sampler row -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace NestedSampling
variable {d : ℕ}

/-- Observations through the first k completed replacements. -/
def completedHistory (D : SamplerData d) (n k : ℕ) (ω : Noise D n) :
    (Label n → Point d) × (Fin k → EventNoise D n) :=
  (ω.1, fun j => ω.2 j.val)

def completedFiltration (D : SamplerData d) (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Noise D n)) where
  seq k := MeasurableSpace.comap (completedHistory D n k) inferInstance
  mono' i j hij := MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : (Label n → Point d) × (Fin j → EventNoise D n) =>
      (p.1, fun a : Fin i => p.2 (a.castLE hij))) (by fun_prop) rfl
  le' k := (show Measurable (completedHistory D n k) from
    measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd.eval)).comap_le

/-- After k replacements the next deletion order has been revealed, while the
survivor index and attempt draws for event k+1 are still unobserved. -/
abbrev deletionSigma (D : SamplerData d) (n k : ℕ) :=
  MeasurableSpace.comap (ProofPlan.deletionHistory D n k) inferInstance

theorem completed_le_deletionSigma (D : SamplerData d) (n k : ℕ) :
    completedFiltration D n k ≤ deletionSigma D n k :=
  MeasurableSpace.comap_le_comap_of_eq_comp
    (fun h : ProofPlan.DeletionHistory D n k => (h.1, h.2.1))
    (measurable_fst.prodMk measurable_snd.fst) rfl

theorem deletionSigma_le_completed_succ (D : SamplerData d) (n k : ℕ) :
    deletionSigma D n k ≤ completedFiltration D n (k+1) :=
  MeasurableSpace.comap_le_comap_of_eq_comp
    (fun h : (Label n → Point d) × (Fin (k+1) → EventNoise D n) =>
      (h.1, (fun j : Fin k => h.2 j.castSucc), (h.2 (Fin.last k)).1))
    (by fun_prop) rfl

/-- The innovation indexed by k uses the newborn at event k+1 and its survivor-average
prediction conditional on that event's deletion history. -/
def birthInnovation (D : SamplerData d) (n k : ℕ) (f : Point d → ℝ) (ω : Noise D n) : ℝ :=
  f (birth D n ω (k+1)) - survivorBirthMean D (live D n ω k) (ω.2 k).1 f

theorem measurable_birthInnovation_completed (D : SamplerData d) (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Measurable[completedFiltration D n (k+1)] (birthInnovation D n k f) := by
  have hsub := deletionSigma_le_completed_succ D n k
  have hX := (measurable_live_deletionHistory D n k).mono hsub le_rfl
  have he : Measurable[completedFiltration D n (k+1)] (fun ω : Noise D n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory D n (k+1)))
  have hbirth := @measurable_eventBirth d n (Noise D n) (completedFiltration D n (k+1))
    D _ _ _ hX he ((measurable_victim D n).comp (hX.prodMk he.fst))
  exact (hf.comp hbirth).sub ((borelBirthLaw D n k f hf hb).1.mono hsub le_rfl)

theorem integrable_birthInnovation (D : SamplerData d) (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable (birthInnovation D n k f) (runLaw D n) := by
  obtain ⟨_, hpay, hpred, _⟩ := borelBirthLaw D n k f hf hb
  exact hpay.sub hpred

/-- The innovation at event k+1 has zero conditional expectation given its deletion history. -/
theorem condExp_birthInnovation_deletion (D : SamplerData d) (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (runLaw D n)[birthInnovation D n k f | deletionSigma D n k] =ᵐ[runLaw D n] 0 := by
  have hm := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  obtain ⟨hmp, hpay, hpred, _⟩ := borelBirthLaw D n k f hf hb
  refine (condExp_sub hpay hpred (deletionSigma D n k)).trans ?_
  rw [condExp_of_stronglyMeasurable hm hmp.stronglyMeasurable hpred]
  filter_upwards [condExp_birth D n k f hf hb] with ω hω
  exact sub_eq_zero.mpr hω

/-- Conditional centering also holds given the completed events through k. -/
theorem condExp_birthInnovation_completed (D : SamplerData d) (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (runLaw D n)[birthInnovation D n k f | completedFiltration D n k] =ᵐ[runLaw D n] 0 := by
  have hm := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  refine (condExp_condExp_of_le (completed_le_deletionSigma D n k) hm).symm.trans ?_
  exact (condExp_congr_ae (condExp_birthInnovation_deletion D n k f hf hb)).trans
    (Filter.EventuallyEq.of_eq condExp_zero)

/-- The average over surviving seeds preserves the test bound. -/
theorem abs_survivorBirthMean_le (D : SamplerData d) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) (f : Point d → ℝ) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |survivorBirthMean D X o f| ≤ C := by
  have hwalk (level : ℝ) (x : Point d) : |walkTest D level f x| ≤ C := by
    let W (e : Fin D.T → Point d × ℝ) :=
      (List.finRange D.T).foldl (fun z j => attempt D level z (e j)) x
    simpa [walkTest, W, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin D.T => D.proposal.prod unitDraw)
        (f := fun e => f (W e)) (ae_of_all _ fun e => hb (W e)))
  unfold survivorBirthMean
  rw [abs_div, abs_of_pos (by positivity : 0 < (n+1 : ℝ)), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin (n+1), C := Finset.sum_le_sum fun _ _ => hwalk _ _
    _ = _ := by simp [mul_comm]

/-- A bounded test gives a uniformly bounded birth innovation on every run. -/
theorem abs_birthInnovation_le (D : SamplerData d) (n k : ℕ) (f : Point d → ℝ)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) (ω : Noise D n) : |birthInnovation D n k f ω| ≤ 2 * C := by
  have hp := abs_survivorBirthMean_le D (live D n ω k) (ω.2 k).1 f hb
  exact (abs_sub _ _).trans (by linarith [hb (birth D n ω (k+1))])

/-- Innovations at distinct ordered events are orthogonal, for different tests as well
as for repeated use of the same test. -/
theorem integral_birthInnovation_mul_eq_zero (D : SamplerData d) (n : ℕ)
    {r s : ℕ} (hrs : r < s) (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (∫ ω, birthInnovation D n r f ω * birthInnovation D n s g ω ∂runLaw D n) = 0 := by
  let μ := runLaw D n
  let F := completedFiltration D n
  let X := birthInnovation D n r f
  let Y := birthInnovation D n s g
  have hX : Measurable[F s] X :=
    (measurable_birthInnovation_completed D n r f hf hbf).mono (F.mono hrs) le_rfl
  have hY : Integrable Y μ := integrable_birthInnovation D n s g hg hbg
  obtain ⟨C, hC⟩ := hbf
  have hXY : Integrable (X * Y) μ := hY.bdd_mul
    ((hX.mono (F.le s) le_rfl).aestronglyMeasurable)
    (ae_of_all _ (abs_birthInnovation_le D n r f hC))
  have hzero : μ[X * Y | F s] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hXY hY).trans ?_
    filter_upwards [condExp_birthInnovation_completed D n s g hg hbg] with ω hω
    exact mul_eq_zero_of_right _ hω
  calc
    _ = ∫ ω, μ[X * Y | F s] ω ∂μ := (integral_condExp (F.le s)).symm
    _ = 0 := (integral_congr_ae hzero).trans (by simp)

end NestedSampling
