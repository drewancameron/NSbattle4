module

public import ParticleGrowingMoment
public import ParticleGrowingMesh
public import BorelBirthBracket

/-! # Conditional covariance at a batch's right endpoint

The pre-child filtration of G2T.19 includes the order and all earlier
blocks in the batch. Every child uses the same frozen prediction. Its
drift uses the right endpoint, so no time interpolation error enters
the event bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem integrable_birthPredictableCov (k : Width n) (j : ℕ) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) : Integrable (birthPredictableCov S k j f g) (runLaw M k) :=
  integrable_condExp.congr (condExp_innovation_cov S k j 0 hf hg)

private theorem fluid_scale (M : Model d) (s : ℝ) (f : Point d → ℝ) (a : ℝ) :
    fluidLiveMean M s (fun x => a * f x) = a * fluidLiveMean M s f := by
  have he : cutTest M (r s) (fun x => a * f x) = fun x => a * cutTest M (r s) f x := by
    funext x
    simp [cutTest,mul_ite]
  rw [fluidLiveMean,he,integral_const_mul,fluidLiveMean,mul_div_assoc]

private theorem event_prediction_error (k : Width n) (j : ℕ) {C : ℝ}
    (hd : ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ ω, |predictiveDrift S k ω j f| ∂runLaw M k) ≤ C)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (bf : ∀ x, |f x| ≤ B) :
    let E := fun ω : Noise M k => |prediction S k (live S k ω j) (ω.2 j).1 f -
      fluidLiveMean M (time k (j+1)) f|
    Integrable E (runLaw M k) ∧
      (∫ ω, E ω ∂runLaw M k) ≤ C * B / Real.sqrt (population n) := by
  intro E
  have hi : Integrable (fun ω => prediction S k (live S k ω j) (ω.2 j).1 f) (runLaw M k) :=
    .of_bound ((measurable_prediction_history S k j hf).mono
      ((historyFiltration M k).le j) le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun _ => abs_prediction_le S k _ _ bf)
  refine ⟨(hi.sub (integrable_const _)).abs,?_⟩
  have hB := (abs_nonneg _).trans (bf 0)
  let u (x : Point d) := f x / B
  have hu : Measurable u := hf.div_const _
  have bu (x) : |u x| ≤ 1 := by
    rcases hB.eq_or_lt with h|h
    · simp [u,← h]
    rw [show u x = f x / B from rfl,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
    exact bf x
  have he : f = fun x => B * u x := by
    funext x
    rcases hB.eq_or_lt with h|h
    · simpa [← h] using (abs_nonpos_iff.mp ((bf x).trans_eq h.symm))
    exact (mul_div_cancel₀ _ h.ne').symm
  have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
  have hmul (X : Label n → Point d) (o : OrderCode n) :
      prediction S k X o (fun x => B * u x) = B * prediction S k X o u :=
    integral_const_mul _ _
  have hscale (ω : Noise M k) :
      E ω * Real.sqrt (population n) = B * |predictiveDrift S k ω j u| := by
    unfold E
    rw [he,hmul,fluid_scale,← mul_sub,
      abs_mul,abs_of_nonneg hB,predictiveDrift,abs_mul,abs_of_pos hs]
    ring
  rw [le_div_iff₀ hs,← integral_mul_const]
  simp_rw [hscale]
  rw [integral_const_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hd hu bu) hB

private theorem event_covariance_error_of_drift (k : Width n) (j : ℕ) {C : ℝ}
    (hd : ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ ω, |predictiveDrift S k ω j f| ∂runLaw M k) ≤ C)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    (∫ ω, |birthPredictableCov S k j f g ω -
      testCov (fluidLiveMean M (time k (j+1))) f g| ∂runLaw M k) ≤
      (3*C)*B*B / Real.sqrt (population n) := by
  let A := fluidLiveMean M (time k (j+1))
  let V := testCov A f g
  have hB := (abs_nonneg _).trans (bf 0)
  have bfg (x : Point d) : |(f*g) x| ≤ B*B :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  have hi := integrable_birthPredictableCov S k j (show BB f from ⟨hf,B,bf⟩)
    (show BB g from ⟨hg,B,bg⟩)
  obtain ⟨ifg,hfg⟩ := event_prediction_error S k j hd (hf.mul hg) bfg
  obtain ⟨if',hf'⟩ := event_prediction_error S k j hd hf bf
  obtain ⟨ig,hg'⟩ := event_prediction_error S k j hd hg bg
  refine (integral_mono (hi.sub (integrable_const V)).abs
    (ifg.add ((ig.const_mul B).add (if'.const_mul B))) ?_).trans ?_
  · intro ω
    let p := prediction S k (live S k ω j) (ω.2 j).1
    change |(p (f*g)-p f*p g)-(A (f*g)-A f*A g)| ≤
      |p (f*g)-A (f*g)| + (B*|p g-A g| + B*|p f-A f|)
    rw [show (p (f*g)-p f*p g)-(A (f*g)-A f*A g) =
      (p (f*g)-A (f*g))-(p f*(p g-A g)+A g*(p f-A f)) by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_prediction_le S k _ _ bf) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_fluidMean_borel_le M (time_nonneg k _) bg) (abs_nonneg _))
  · simp only [Pi.add_apply]
    erw [integral_add ifg ((ig.const_mul B).add (if'.const_mul B)),
      integral_add (ig.const_mul B) (if'.const_mul B),integral_const_mul,integral_const_mul]
    exact (add_le_add hfg (add_le_add
      (mul_le_mul_of_nonneg_left hg' hB) (mul_le_mul_of_nonneg_left hf' hB))).trans_eq (by ring)

/-- The constant is common to all widths up to half the population, completed
batches and pairs of deterministic bounded Borel tests. The conditioning
includes the fresh order. -/
theorem event_covariance_error (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (k : Width n), fraction k ≤ 1/2 →
      ∀ j, time k (j+1) ≤ H → ∀ {f g : Point d → ℝ},
      Measurable f → Measurable g → ∀ {B : ℝ}, (∀ x, |f x| ≤ B) → (∀ x, |g x| ≤ B) →
      (∫ ω, |birthPredictableCov S k j f g ω -
        testCov (fluidLiveMean M (time k (j+1))) f g| ∂runLaw M k) ≤
        C*B*B / Real.sqrt (population n) := by
  obtain ⟨C,hC,hd⟩ := predictiveDrift_bound S hrev hH
  refine ⟨3*C,by positivity,?_⟩
  intro n k hk j hj f g hf hg B bf bg
  have ht := (time_mono k (Nat.le_succ j)).trans hj
  exact event_covariance_error_of_drift S k j (hd k hk j ht) hf hg bf bg

/-- Summing absolute errors permits arbitrary deterministic bounded curves.
Only the spatial sections need to be measurable. -/
theorem event_covariance_L1 (hrev : S.Reversible) (K : ∀ n, Width n)
    (hk : ∀ᶠ n in atTop, fraction (K n) ≤ 1/2) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B) :
    Tendsto (fun n => fraction (K n) * ∑ j ∈ Finset.range (completed (K n) H),
      let s := time (K n) (j+1)
      ∫ ω, |birthPredictableCov S (K n) j (f s) (g s) ω -
        testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw M (K n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,he⟩ := event_covariance_error S hrev hH
  have hB := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (fraction_pos _).le
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)) ?_
    (show Tendsto (fun n => H * (C*B*B / Real.sqrt (population n))) atTop (𝓝 0) by
      simpa using ((Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop
        (C*B*B)).const_mul H)
  filter_upwards [hk] with n hn
  let k := K n
  have ht (j : ℕ) (hj : j ∈ Finset.range (completed k H)) :
      time k (j+1) ∈ Icc 0 H :=
    ⟨time_nonneg k _,time_succ_le_of_lt_completed k (Finset.mem_range.mp hj)⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range (completed k H)) fun j hj =>
    he k hn j (ht j hj).2 (hf _ (ht j hj)) (hg _ (ht j hj))
      (bf _ (ht j hj)) (bg _ (ht j hj))) (fraction_pos k).le).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_comm (fraction k)]
  exact mul_le_mul_of_nonneg_right
    ((sequential_le_time k _).trans (time_completed_le k hH)) (by unfold population; positivity)

end ParticleReview.Growing
