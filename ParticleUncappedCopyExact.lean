module

public import ParticleUncappedCopy
import RefreshPredictionDrift

/-! # A3. Exact probability of missing forever under pure copying

Whenever some but not all labels lie in the strict cut, the next victim
lies outside and the conditional expected increase in the inside count
is at least 1/(N−1). The bounded count rules out permanent coexistence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- Given the deletion order at event k+1, a pure copy averages over all
surviving labels. This expected increment follows after integrating out
the order, without any assumption about ties. -/
private theorem pureCopy_gain (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    let S := pureCopy M
    let μ := runLaw M.toSamplerData n
    ((n+1:ℝ)*population n) *
        ((∫ ω, S.liveMean n ω (k+1) f ∂μ) - ∫ ω, S.liveMean n ω k f ∂μ) =
      ∫ ω, population n * (S.liveMean n ω k f - f (S.deleted n ω (k+1))) ∂μ := by
  intro S μ
  have hc (a) : refreshProduct M S.moves a f = f := by
    funext x
    rw [← S.integral_walk _ _ _ hf bf]
    simp [S,pureCopy_walk]
  obtain ⟨_,hB,hP,h⟩ := S.borelBirthLaw n k f hf ⟨1,bf⟩
  have he : (∫ ω, f (S.birth n ω (k+1)) ∂μ) =
      ∫ ω, survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f ∂μ := by
    simpa only [one_mul] using h (fun _ => 1) measurable_const ⟨1,fun _ => by simp⟩
  have hd : Integrable (fun ω => f (S.deleted n ω (k+1))) μ :=
    .of_bound (hf.comp (S.measurable_deleted n _)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => bf _)
  have hl (j) : Integrable (fun ω => S.liveMean n ω j f) μ :=
    .of_bound (measurable_scheduled_liveMean S hf n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω => abs_liveMean S bf n ω j)
  rw [mul_assoc,← integral_sub (hl _) (hl _),← integral_const_mul]
  simp_rw [S.population_mul_liveMean_succ_sub]
  rw [integral_sub hB hd,he,← integral_sub hP hd,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [S.survivorRefreshMean_eq_liveMean_sub_deleted]
  rw [hc,mul_sub,mul_div_cancel₀ _ (by positivity)]
  unfold population
  ring

/-- A strict cut is eventually cleared almost surely on the event
that at least one original label lies inside. The converse is pathwise. -/
theorem pureCopy_ae_miss_iff (n : ℕ) (a : ℝ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      (¬ ∃ j, (pureCopy M).currentMass n ω j < a) ↔ ∀ i, a ≤ M.mass (ω.1 i) := by
  let S := pureCopy M
  let μ := runLaw M.toSamplerData n
  let A := {ω : Noise M.toSamplerData n |
    (¬ ∃ j, S.currentMass n ω j < a) ∧ ¬ ∀ i, a ≤ M.mass (ω.1 i)}
  let f := fun x => if M.mass x < a then (1 : ℝ) else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_lt M.measurable_mass measurable_const) measurable_const measurable_const
  have bf (x) : |f x| ≤ 1 := by unfold f; split <;> simp
  have hp (x) : 0 ≤ f x := by unfold f; split <;> simp
  let L := fun k (ω : Noise M.toSamplerData n) => S.liveMean n ω k f
  let Y := fun k ω => population n * (L k ω - f (S.deleted n ω (k+1)))
  have hN : 0 < population n := by unfold population; positivity
  have he (k ω) : population n * L k ω = ∑ i, f (S.live n ω k i) :=
    mul_div_cancel₀ _ hN.ne'
  have hy (k ω) : 0 ≤ Y k ω := by
    rw [show Y k ω = population n * L k ω - population n * f (S.deleted n ω (k+1)) by
      unfold Y; ring,he]
    apply sub_nonneg.mpr
    calc
      _ = ∑ _i : Label n, f (S.deleted n ω (k+1)) := by
        simp [Label,population]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        unfold f
        rw [S.mass_deleted_succ]
        split
        · next h => rw [ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt h)]
        · exact hp _
  have ha (k ω) (hω : ω ∈ A) : 1 ≤ Y k ω := by
    have hd (j : ℕ) : f (S.deleted n ω (j+1)) = 0 :=
      ite_eq_right (fun h => hω.1 ⟨j,by rwa [← S.mass_deleted_succ n ω j]⟩)
    have hcount (j) : 1 ≤ ∑ i, f (S.live n ω j i) := by
      induction j with
      | zero =>
        obtain ⟨i,hi⟩ := not_forall.mp hω.2
        exact (show 1 = f (ω.1 i) from (ite_eq_left (lt_of_not_ge hi)).symm).trans_le
          (Finset.single_le_sum (fun _ _ => hp _) (Finset.mem_univ i))
      | succ j ih =>
        apply ih.trans
        rw [← sub_nonneg,S.liveSum_succ_sub,hd,sub_zero]
        exact hp _
    unfold Y
    rw [hd,sub_zero,he]
    exact hcount k
  let c := (n+1:ℝ) * population n
  let Z (k) := c * ∫ ω, L k ω ∂μ
  have hstep (k) : μ.real A ≤ Z (k+1) - Z k := by
    have hL : Integrable (L k) μ :=
      .of_bound (measurable_scheduled_liveMean S hf n k).aestronglyMeasurable 1
        (ae_of_all _ fun ω => abs_liveMean S bf n ω k)
    have hd : Integrable (fun ω => f (S.deleted n ω (k+1))) μ :=
      .of_bound (hf.comp (S.measurable_deleted n _)).aestronglyMeasurable 1
        (ae_of_all _ fun _ => bf _)
    have hY : Integrable (Y k) μ := (hL.sub hd).const_mul _
    have hbound := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hy k)) hY 1
    rw [one_mul] at hbound
    unfold Z
    rw [← mul_sub]
    exact (measureReal_mono (fun ω hω => ha k ω hω)).trans
      (hbound.trans_eq (pureCopy_gain M n k hf bf).symm)
  have hsum (k : ℕ) : k * μ.real A ≤ Z k - Z 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [hstep k]
  have hzero : μ.real A = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! h
    obtain ⟨k,hk⟩ := exists_nat_gt ((c - Z 0) / μ.real A)
    have hz : Z k ≤ c := by
      apply mul_le_of_le_one_right (by unfold c; positivity)
      apply (le_abs_self _).trans
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := L k) (C := 1)
        (ae_of_all _ fun ω => abs_liveMean S bf n ω k)
    exact ((div_lt_iff₀ h).mp hk).not_ge ((hsum k).trans (sub_le_sub hz le_rfl))
  have hne : ∀ᵐ ω ∂μ, ω ∉ A := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using ((measureReal_eq_zero_iff).mp hzero)
  filter_upwards [hne] with ω hω
  exact ⟨fun h => of_not_not fun h' => hω ⟨h,h'⟩,pureCopy_noHit M n ω⟩

/-- Exact probability that the first strict clearance time is infinite,
including the endpoint b = 0. The population is N = n+2. -/
theorem pureCopy_miss_exact (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (runLaw M.toSamplerData n).real {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r b} =
      (1-r b)^(n+2) := by
  have hr : r b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  rw [← no_initial_point_prob M n (a := r b) ⟨(Real.exp_pos _).le,hr⟩]
  exact measureReal_congr ((pureCopy_ae_miss_iff M n (r b)).mono fun _ h => propext h)

end ParticleReview
