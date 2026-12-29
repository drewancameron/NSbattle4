module

public import ParticleBatchMoment
public import ParticleBatchMesh
public import BorelBirthBracket

/-! # Conditional covariance at a batch's right endpoint

The history includes the order but neither seed. The independent children
give twice the one-child covariance. The drift already uses the right
endpoint, so no time interpolation error enters the event bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem integrable_birthPredictableCov (n k : ℕ) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) : Integrable (birthPredictableCov S n k f g) (runLaw M n) :=
  integrable_condExp.congr (condExp_innovation_cov S n k hf hg)

private theorem prediction_scale {n : ℕ} (X : Label (n+1) → Point d)
    (o : OrderCode (n+1)) {f : Point d → ℝ} (hf : BB f) (a : ℝ) :
    prediction S X o (fun x => a * f x) = a * prediction S X o f := by
  rw [← integral_childLaw S X o ((BB.const a).mul hf),← integral_childLaw S X o hf,
    integral_const_mul]

private theorem fluid_scale (M : Model d) (s : ℝ) (f : Point d → ℝ) (a : ℝ) :
    fluidLiveMean M s (fun x => a * f x) = a * fluidLiveMean M s f := by
  have he : cutTest M (r s) (fun x => a * f x) = fun x => a * cutTest M (r s) f x := by
    funext x
    simp [cutTest,mul_ite]
  rw [fluidLiveMean,he,integral_const_mul,fluidLiveMean,mul_div_assoc]

private theorem event_prediction_error (n k : ℕ) {C : ℝ}
    (hd : ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ ω, |predictiveDrift S n ω k f| ∂runLaw M n) ≤ C)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (bf : ∀ x, |f x| ≤ B) :
    let E := fun ω : Noise M n => |prediction S (live S n ω k) (ω.2 k).1 f -
      fluidLiveMean M (time n (k+1)) f|
    Integrable E (runLaw M n) ∧
      (∫ ω, E ω ∂runLaw M n) ≤ C * B / Real.sqrt (population (n+1)) := by
  intro E
  refine ⟨((integrable_condExp.congr (condExp_birth_fst S n k ⟨hf,B,bf⟩)).sub
    (integrable_const _)).abs,?_⟩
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
  have hs : 0 < Real.sqrt (population (n+1)) := by unfold population; positivity
  have hscale (ω : Noise M n) :
      E ω * Real.sqrt (population (n+1)) = B * |predictiveDrift S n ω k u| := by
    unfold E
    rw [he,prediction_scale S _ _ (show BB u from ⟨hu,1,bu⟩),fluid_scale,← mul_sub,
      abs_mul,abs_of_nonneg hB,predictiveDrift,abs_mul,abs_of_pos hs]
    ring
  rw [le_div_iff₀ hs,← integral_mul_const]
  simp_rw [hscale]
  rw [integral_const_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hd hu bu) hB

private theorem event_covariance_error_of_drift (n k : ℕ) {C : ℝ}
    (hd : ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ ω, |predictiveDrift S n ω k f| ∂runLaw M n) ≤ C)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    (∫ ω, |birthPredictableCov S n k f g ω -
      2 * testCov (fluidLiveMean M (time n (k+1))) f g| ∂runLaw M n) ≤
      (6*C)*B*B / Real.sqrt (population (n+1)) := by
  let A := fluidLiveMean M (time n (k+1))
  let V := 2 * testCov A f g
  have hB := (abs_nonneg _).trans (bf 0)
  have bfg (x : Point d) : |(f*g) x| ≤ B*B :=
    (abs_mul _ _).trans_le (mul_le_mul (bf x) (bg x) (abs_nonneg _) hB)
  have hi := integrable_birthPredictableCov S n k (show BB f from ⟨hf,B,bf⟩)
    (show BB g from ⟨hg,B,bg⟩)
  obtain ⟨ifg,hfg⟩ := event_prediction_error S n k hd (hf.mul hg) bfg
  obtain ⟨if',hf'⟩ := event_prediction_error S n k hd hf bf
  obtain ⟨ig,hg'⟩ := event_prediction_error S n k hd hg bg
  refine (integral_mono (hi.sub (integrable_const V)).abs
    ((ifg.add ((ig.const_mul B).add (if'.const_mul B))).const_mul 2) ?_).trans ?_
  · intro ω
    let p := prediction S (live S n ω k) (ω.2 k).1
    change |2*(p (f*g)-p f*p g)-2*(A (f*g)-A f*A g)| ≤
      2*(|p (f*g)-A (f*g)| + (B*|p g-A g| + B*|p f-A f|))
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show (p (f*g)-p f*p g)-(A (f*g)-A f*A g) =
      (p (f*g)-A (f*g))-(p f*(p g-A g)+A g*(p f-A f)) by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_prediction_le S _ _ bf) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_fluidMean_borel_le M (time_nonneg n _) bg) (abs_nonneg _))
  · simp only [Pi.add_apply]
    erw [integral_const_mul,integral_add ifg ((ig.const_mul B).add (if'.const_mul B)),
      integral_add (ig.const_mul B) (if'.const_mul B),integral_const_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hfg (add_le_add
      (mul_le_mul_of_nonneg_left hg' hB) (mul_le_mul_of_nonneg_left hf' hB)))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The constant is common to every row, completed batch and pair of
deterministic bounded Borel tests. Conditioning includes the fresh order. -/
theorem event_covariance_error (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k, time n (k+1) ≤ H → ∀ {f g : Point d → ℝ},
      Measurable f → Measurable g → ∀ {B : ℝ}, (∀ x, |f x| ≤ B) → (∀ x, |g x| ≤ B) →
      (∫ ω, |birthPredictableCov S n k f g ω -
        2 * testCov (fluidLiveMean M (time n (k+1))) f g| ∂runLaw M n) ≤
        C*B*B / Real.sqrt (population (n+1)) := by
  obtain ⟨C,hC,hd⟩ := predictiveDrift_bound S hrev hH
  refine ⟨6*C,by positivity,?_⟩
  intro n k hk f g hf hg B bf bg
  have ht : time n k ≤ H := by
    rw [time_succ] at hk
    exact (le_add_of_nonneg_right (step_pos n).le).trans hk
  exact event_covariance_error_of_drift S n k (hd n k ht) hf hg bf bg

/-- Summing absolute errors permits arbitrary deterministic bounded curves.
Only the spatial sections need to be measurable. -/
theorem event_covariance_L1 (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B) :
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n H),
      let s := time n (k+1)
      ∫ ω, |birthPredictableCov S n k (f s) (g s) ω -
        2 * testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw M n)
      / population (n+1)) atTop (𝓝 0) := by
  obtain ⟨C,hC,he⟩ := event_covariance_error S hrev hH
  have hB := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun n => population (n+1)) atTop atTop :=
    hN.comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => H * (C*B*B / Real.sqrt (population (n+1)))) atTop (𝓝 0) by
      simpa using ((Real.tendsto_sqrt_atTop.comp hN').const_div_atTop (C*B*B)).const_mul H)
  · exact fun n => div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (by unfold population; positivity)
  intro n
  have hn : 0 < population (n+1) := by unfold population; positivity
  have ht (k : ℕ) (hk : k ∈ Finset.range (completed n H)) :
      time n (k+1) ∈ Icc 0 H :=
    ⟨time_nonneg n _,time_succ_le_of_lt_completed n (Finset.mem_range.mp hk)⟩
  rw [div_le_iff₀ hn]
  apply (Finset.sum_le_sum (s := Finset.range (completed n H)) fun k hk =>
    he n k (ht k hk).2 (hf _ (ht k hk)) (hg _ (ht k hk))
      (bf _ (ht k hk)) (bg _ (ht k hk))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (completed_le_mul n hH)
    (show 0 ≤ C*B*B / Real.sqrt (population (n+1)) by positivity)).trans_eq (by ring)

end ParticleReview.Batch
