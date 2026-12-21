module

public import ParticleReports
import all ConditionalBirth
import all RefreshBirth
import all MetropolisBirth
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Conditional law with the sampled seed retained

G1 uses the seed of event k+1 before updating the victim's label. The
test may depend on everything through the deletion order of that event.
Each surviving label contributes once, including all ties. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling NestedSampling.ProofPlan
namespace ParticleReview
variable {d : ℕ} {M : Model d}

private def pastSection (D : SamplerData d) (n k : ℕ)
    (h : DeletionHistory D n k) : Noise D n :=
  (h.1, fun j => if hj : j < k then h.2.1 ⟨j, hj⟩ else (h.2.2, 0, fun _ => (0, 0)))

private theorem pastSection_eq (D : SamplerData d) (n k : ℕ)
    (h : DeletionHistory D n k) :
    deletionHistory D n k (pastSection D n k h) = h := by
  simp [deletionHistory, pastSection]

private theorem measurable_pastSection (D : SamplerData d) (n k : ℕ) :
    Measurable[inferInstance, deletionSigma D n k] (pastSection D n k) := by
  apply measurable_comap_iff.mpr
  simp only [Function.comp_def, pastSection_eq]
  exact measurable_id

private theorem condExp_fresh (D : SamplerData d) (n k : ℕ)
    (F : DeletionHistory D n k × Fresh D n → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    (runLaw D n)[fun ω => F (deletionHistory D n k ω, (ω.2 k).2) | deletionSigma D n k]
      =ᵐ[runLaw D n] fun ω => ∫ v, F (deletionHistory D n k ω, v) ∂freshLaw D n := by
  classical
  let past := deletionHistory D n k
  let split := fun ω : Noise D n => (past ω, (ω.2 k).2)
  let avg := fun h : DeletionHistory D n k => ∫ v, F (h,v) ∂freshLaw D n
  have hp := history_fresh_preserving D n k
  have hh := (measurePreserving_fst (μ := pastLaw D n k) (ν := freshLaw D n)).comp hp
  have hm : Measurable past := hp.measurable.fst
  have ha : Measurable avg := hF.stronglyMeasurable.integral_prod_right'.measurable
  have bound (h) : |avg h| ≤ C := by
    simpa [avg, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := freshLaw D n) (f := fun v => F (h,v))
        (ae_of_all _ fun _ => hC _))
  have hi : Integrable (F ∘ split) (runLaw D n) :=
    .of_bound (hF.comp hp.measurable).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  have hj : Integrable (avg ∘ past) (runLaw D n) :=
    .of_bound (ha.comp hm).aestronglyMeasurable C (ae_of_all _ fun _ => bound _)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le hi
    (fun s _ _ => hj.integrableOn) _ (ha.comp (comap_measurable past)).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let g := A.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have restrict_eq (u : Noise D n → ℝ) :
      (∫ ω, g (past ω) * u ω ∂runLaw D n) = ∫ ω in past ⁻¹' A, u ω ∂runLaw D n := by
    rw [← integral_indicator (hm hA)]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by by_cases h : past ω ∈ A <;> simp [g, h, Set.indicator, past]
  let U := fun z : DeletionHistory D n k × Fresh D n => g z.1 * F z
  have hu : Measurable U := (hg.comp measurable_fst).mul hF
  have hui : Integrable U ((pastLaw D n k).prod (freshLaw D n)) := by
    apply Integrable.of_bound hu.aestronglyMeasurable C
    apply ae_of_all
    intro z
    have hc := (abs_nonneg _).trans (hC z)
    by_cases h : z.1 ∈ A <;> simp [U,g,h,hC,hc]
  symm
  refine (restrict_eq (F ∘ split)).symm.trans ?_
  refine (integral_pullback hp hu).trans ?_
  rw [integral_prod _ hui]
  simp only [U, integral_const_mul]
  exact (integral_pullback hh (hg.mul ha)).symm.trans (restrict_eq (avg ∘ past))

/-- Average a history-dependent score of the actual survivor code, under
the sigma-algebra that already contains the permutation at event k+1. -/
theorem condExp_seedCode (M : Model d) (n k : ℕ)
    (f : Noise M.toSamplerData n → Fin (n+1) → ℝ)
    (hf : Measurable[deletionSigma M.toSamplerData n k] f)
    {C : ℝ} (bf : ∀ ω i, |f ω i| ≤ C) :
    (runLaw M.toSamplerData n)[fun ω => f ω (ω.2 k).2.1 | deletionSigma M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] fun ω => (∑ i, f ω i) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let g := f ∘ pastSection D n k
  have hg : Measurable g := hf.comp (measurable_pastSection D n k)
  have he (ω) : g (deletionHistory D n k ω) = f ω :=
    hf.factorsThrough (pastSection_eq D n k _)
  let F (z : DeletionHistory D n k × Fresh D n) := g z.1 z.2.1
  have hm : Measurable F :=
    (measurable_from_prod_countable_left (f := fun p : (Fin (n+1) → ℝ) × Fin (n+1) =>
      p.1 p.2) measurable_pi_apply).comp ((hg.comp measurable_fst).prodMk measurable_snd.fst)
  have h := condExp_fresh D n k F hm (C := C) (fun _ => bf _ _)
  have havg (ω) :
      (∫ v, F (deletionHistory D n k ω, v) ∂freshLaw D n) = (∑ i, f ω i) / (n+1:ℝ) := by
    have hvm : Measurable (fun v => F (deletionHistory D n k ω, v)) :=
      hm.comp measurable_prodMk_left
    rw [integral_prod _ (Integrable.of_bound hvm.aestronglyMeasurable C
      (ae_of_all _ fun _ => bf _ _))]
    simp only [F, he, integral_const, probReal_univ, one_smul]
    exact integral_uniform_seed n (f ω)
  simp_rw [havg, F, he] at h
  exact h


variable (S : RefreshSchedule M)

/-- Uniform survivor average keeping the candidate seed code inside the
test of the newborn. The proposal product is in the scheduled order. -/
def seedBirthMean (n k : ℕ) (f : Noise M.toSamplerData n → Fin (n+1) → Point d → ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  (∑ j : Fin (n+1), refreshProduct M S.moves (M.mass (X i)) (f ω j) (X (i.succAbove j))) /
    (n+1:ℝ)

/-- G1, Step 4. A different bounded Borel test may be selected at each
surviving label, using any information available at the deletion sigma-algebra.
The realised pair includes the sampled seed even when a proposal succeeds. -/
theorem condExp_seedBirth (n k : ℕ) (f : Noise M.toSamplerData n → Fin (n+1) → Point d → ℝ)
    (hf : ∀ j, Measurable[(deletionSigma M.toSamplerData n k).prod inferInstance]
      (fun p : Noise M.toSamplerData n × Point d => f p.1 j p.2))
    {C : ℝ} (bf : ∀ ω j x, |f ω j x| ≤ C) :
    (runLaw M.toSamplerData n)[fun ω => f ω (ω.2 k).2.1 (S.birth n ω (k+1))
      | deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] seedBirthMean S n k f := by
  let D := M.toSamplerData
  let g := f ∘ pastSection D n k
  have hω (j x) : Measurable[deletionSigma D n k] (fun ω => f ω j x) :=
    (hf j).comp measurable_prodMk_right
  have hx (ω j) : Measurable (f ω j) := (hf j).comp measurable_prodMk_left
  have he (ω) : g (deletionHistory D n k ω) = f ω := by
    funext j x
    exact (hω j x).factorsThrough (pastSection_eq D n k _)
  let F (z : DeletionHistory D n k × Fresh D n) := g z.1 z.2.1 (S.birthFromHistory n k z)
  have hm : Measurable F := by
    have h (j : Fin (n+1)) : Measurable (fun z : DeletionHistory D n k × Fresh D n =>
        g z.1 j (S.birthFromHistory n k z)) :=
      (hf j).comp (((measurable_pastSection D n k).comp measurable_fst).prodMk
        (S.measurable_birthFromHistory n k))
    exact (measurable_from_prod_countable_left
      (f := fun p : (DeletionHistory D n k × Fresh D n) × Fin (n+1) =>
        g p.1.1 p.2 (S.birthFromHistory n k p.1)) h).comp
      (measurable_id.prodMk measurable_snd.fst)
  have h := condExp_fresh D n k F hm (C := C) (fun _ => bf _ _ _)
  have havg (ω) :
      (∫ v, F (deletionHistory D n k ω, v) ∂freshLaw D n) = seedBirthMean S n k f ω := by
    have hvm : Measurable (fun v => F (deletionHistory D n k ω, v)) :=
      hm.comp measurable_prodMk_left
    rw [integral_prod _ (Integrable.of_bound hvm.aestronglyMeasurable C
      (ae_of_all _ fun _ => bf _ _ _)), integral_uniform_seed]
    simp only [F, he, RefreshSchedule.birthFromHistory, D, S.historyLive_eq, seedBirthMean]
    let X := S.live n ω k
    let i := victim M.toSamplerData X (ω.2 k).1
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      S.integral_walk (M.mass (X i)) (X (i.succAbove j)) (f ω j) (hx ω j) (bf ω j)
  have hpay (ω : Noise D n) : F (deletionHistory D n k ω, (ω.2 k).2) =
      f ω (ω.2 k).2.1 (S.birth n ω (k+1)) := by
    simp only [F, he, RefreshSchedule.birthFromHistory, D, S.historyLive_eq]
    rfl
  simp_rw [havg, hpay] at h
  exact h

/-- In particular a predictable family coefficient stays inside the sum
over survivors. This is the cross term in the family-pair recursion. -/
theorem condExp_seedBirth_mul (n k : ℕ) (a : Noise M.toSamplerData n → Fin (n+1) → ℝ)
    (ha : Measurable[deletionSigma M.toSamplerData n k] a)
    {A : ℝ} (ba : ∀ ω j, |a ω j| ≤ A) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) :
    (runLaw M.toSamplerData n)[fun ω => a ω (ω.2 k).2.1 * f (S.birth n ω (k+1))
      | deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] fun ω =>
      let X := S.live n ω k
      let i := victim M.toSamplerData X (ω.2 k).1
      (∑ j : Fin (n+1), a ω j * refreshProduct M S.moves (M.mass (X i)) f (X (i.succAbove j))) /
        (n+1:ℝ) := by
  have h := condExp_seedBirth S n k (fun ω j x => a ω j * f x)
    (fun j => (((measurable_pi_apply j).comp ha).comp measurable_fst).mul (hf.comp measurable_snd))
    (C := A*C) (fun ω j x => (abs_mul ..).trans_le (mul_le_mul (ba ω j) (bf x) (abs_nonneg _)
      ((abs_nonneg _).trans (ba ω j))))
  filter_upwards [h] with ω hω
  simpa only [seedBirthMean, refreshProduct_const_mul] using hω


open ProbabilityTheory

/-- Law of the seed code and the newborn at a fixed cloud and revealed order. -/
def seedBirthLaw (n : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    Measure (Fin (n+1) × Point d) :=
  ((uniformFinite (Fin (n+1))).prod
    (Measure.pi fun _ : Fin M.toSamplerData.T => M.toSamplerData.proposal.prod unitDraw)).map
      (fun v => (v.1, S.eventBirth X (o,v) (victim M.toSamplerData X o)))

/-- One exceptional null set per event for equality of the full joint laws.
The first coordinate is the code in the survivor list after removing the victim. -/
theorem condDistrib_seedBirth (n k : ℕ) :
    let D := M.toSamplerData
    let Y := fun ω : Noise D n => ((ω.2 k).2.1, S.birth n ω (k+1))
    (fun ω => condDistrib Y (deletionHistory D n k) (runLaw D n) (deletionHistory D n k ω))
      =ᵐ[runLaw D n] fun ω => seedBirthLaw S n (S.live n ω k) (ω.2 k).1 := by
  intro D Y
  classical
  have hp : Measurable (deletionHistory D n k) := (history_fresh_preserving D n k).measurable.fst
  have hy : Measurable Y :=
    (((measurable_pi_apply k).comp measurable_snd).snd.fst).prodMk (S.measurable_birth n (k+1))
  let Z (z : DeletionHistory D n k × Fresh D n) := (z.2.1, S.birthFromHistory n k z)
  have hz : Measurable Z := measurable_snd.fst.prodMk (S.measurable_birthFromHistory n k)
  have he (ω : Noise D n) : Z (deletionHistory D n k ω, (ω.2 k).2) = Y ω := by
    simp only [Z, D, RefreshSchedule.birthFromHistory, S.historyLive_eq]
    rfl
  apply ae_eq_measures_of_forall_set
  intro A hA
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have bf (x) : |f x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [f, hx]
  have h := condExp_fresh D n k (f ∘ Z) (hf.comp hz) (C := 1) (fun _ => bf _)
  have hcond := condDistrib_ae_eq_condExp (μ := runLaw D n) hp hy hA
  have hind : (Y ⁻¹' A).indicator (1 : Noise D n → ℝ) = fun ω => f (Y ω) := by
    funext ω
    by_cases hω : Y ω ∈ A <;> simp [Set.indicator, f, hω]
  change (fun ω => _) =ᵐ[runLaw D n]
    (runLaw D n)[(Y ⁻¹' A).indicator (1 : Noise D n → ℝ) | deletionSigma D n k] at hcond
  rw [hind] at hcond
  simp only [Function.comp_apply, he] at h
  filter_upwards [hcond.trans h] with ω hω
  have hm : Measurable (fun v => Z (deletionHistory D n k ω, v)) :=
    hz.comp measurable_prodMk_left
  have hlaw : seedBirthLaw S n (S.live n ω k) (ω.2 k).1 =
      (freshLaw D n).map (fun v => Z (deletionHistory D n k ω, v)) := by
    simp only [Z, D, RefreshSchedule.birthFromHistory, S.historyLive_eq]
    rfl
  have hprob : IsProbabilityMeasure (seedBirthLaw S n (S.live n ω k) (ω.2 k).1) := by
    rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [← measureReal_eq_measureReal_iff]
  apply hω.trans
  rw [hlaw, ← integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simp [f, integral_indicator_const _ hA]

end ParticleReview
