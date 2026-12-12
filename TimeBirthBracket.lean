module

public import CompletedBirthBracket

/-! # Deterministic time blocks in the predictable birth bracket -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- On a deterministic clock block the two prefixes use the same test pair.
Taking their difference selects the completed events in that block. -/
theorem timeBlockBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {m : ℕ} (a b : Fin m → ClockInterval H) (f g : Fin m → Point d →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∑ j, ((∫ s in 0..((min t (b j) : ClockInterval H) : ℝ), testCov (fluidLiveMean M s) (f j) (g j)) -
        (∫ s in 0..((min t (a j) : ClockInterval H) : ℝ), testCov (fluidLiveMean M s) (f j) (g j)))) -
      ∑ j, ((∑ k ∈ Finset.range (completed n (min t (b j))), birthPredictableCov D n k (f j) (g j) ω) /
        population n - (∑ k ∈ Finset.range (completed n (min t (a j))), birthPredictableCov D n k (f j) (g j) ω) /
        population n)|}) atTop (𝓝 0) := by
  apply record_concentration_transfer M (fluidRecordPath M hH) (fluidRecordPath_concentration M hH)
  intro row hr ω hp hinj
  let P (j : Fin m) (i : ℕ) (t : ClockInterval H) :=
    (∑ k ∈ Finset.range (completed (row i) t), birthPredictableCov M.toSamplerData
      (row i) k (f j) (g j) (ω i)) / population (row i)
  let V (j : Fin m) (t : ClockInterval H) := ∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f j) (g j)
  have hc (j : Fin m) : TendstoUniformly (P j) (V j) atTop :=
    tendstoUniformly_birthBracket_of_fluidRecordPath M hH row hr ω hp hinj (f j) (g j)
  have hsum (S : Finset (Fin m)) : TendstoUniformly
      (fun i t => ∑ j ∈ S, (P j i (min t (b j)) - P j i (min t (a j))))
      (fun t => ∑ j ∈ S, (V j (min t (b j)) - V j (min t (a j)))) atTop := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ))).tendstoUniformly_const (α := ClockInterval H)
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (((hc j).comp (fun t => min t (b j))).sub ((hc j).comp (fun t => min t (a j)))).add ih
  filter_upwards [Metric.tendstoUniformly_iff.mp (hsum Finset.univ) ε hε] with i hi
  rintro ⟨t, ht⟩
  exact (not_lt_of_ge ht) (hi t)

/-- The same deterministic block sums under the completed-event filtration. -/
theorem completedTimeBlockBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {m : ℕ} (a b : Fin m → ClockInterval H) (f g : Fin m → Point d →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∑ j, ((∫ s in 0..((min t (b j) : ClockInterval H) : ℝ), testCov (fluidLiveMean M s) (f j) (g j)) -
        (∫ s in 0..((min t (a j) : ClockInterval H) : ℝ), testCov (fluidLiveMean M s) (f j) (g j)))) -
      ∑ j, ((∑ k ∈ Finset.range (completed n (min t (b j))), (runLaw D n)[birthInnovation D n k (f j) * birthInnovation D n k (g j) | completedFiltration D n k] ω) /
        population n - (∑ k ∈ Finset.range (completed n (min t (a j))), (runLaw D n)[birthInnovation D n k (f j) * birthInnovation D n k (g j) | completedFiltration D n k] ω) /
        population n)|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (timeBlockBirthBracketLLN M hH a b f g hε) (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr (fun j : Fin m => ae_sum_birthPredictableCov_completed
    M n (fun _ => f j) (fun _ => g j) (fun _ => (f j).continuous.measurable)
    (fun _ => (g j).continuous.measurable) (fun _ => ⟨_, (f j).norm_coe_le_norm⟩)
    (fun _ => ⟨_, (g j).norm_coe_le_norm⟩))] with ω heq
  rintro ⟨t, ht⟩
  exact ⟨t, by simpa only [heq] using ht⟩

/-- The survivor prediction is a contraction for the uniform distance between
bounded Borel tests, for each realized cloud and each deletion order. -/
theorem abs_survivorBirthMean_sub_le (D : SamplerData d) {n : ℕ}
    (X : Label n → Point d) (o : OrderCode n) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C η : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) (he : ∀ x, |f x - g x| ≤ η) :
    |survivorBirthMean D X o f - survivorBirthMean D X o g| ≤ η := by
  have hw (a : ℝ) (x : Point d) : walkTest D a (f-g) x = walkTest D a f x - walkTest D a g x := by
    let W (e : Fin D.T → Point d × ℝ) :=
      (List.finRange D.T).foldl (fun z j => attempt D a z (e j)) x
    have hW : Measurable W := measurable_walk D measurable_const measurable_id _ measurable_const
    apply integral_sub
    · exact Integrable.of_bound (hf.comp hW).aestronglyMeasurable B (ae_of_all _ fun e => hB (W e))
    · exact Integrable.of_bound (hg.comp hW).aestronglyMeasurable C (ae_of_all _ fun e => hC (W e))
  have hlin : survivorBirthMean D X o (f-g) =
      survivorBirthMean D X o f - survivorBirthMean D X o g := by
    simp only [survivorBirthMean, hw, Finset.sum_sub_distrib, sub_div]
  exact hlin ▸ abs_survivorBirthMean_le D X o (f-g) he

/-- Perturbing both bounded Borel tests by at most η changes any realized
conditional cross covariance by at most 4 B η if all tests are bounded by B. -/
theorem abs_birthPredictableCov_sub_le (D : SamplerData d) (n k : ℕ) (ω : Noise D n)
    {f g u v : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) (bu : ∀ x, |u x| ≤ B)
    (bv : ∀ x, |v x| ≤ B) (ef : ∀ x, |f x-u x| ≤ η) (eg : ∀ x, |g x-v x| ≤ η) :
    |birthPredictableCov D n k f g ω - birthPredictableCov D n k u v ω| ≤ 4*B*η := by
  let P := survivorBirthMean D (live D n ω k) (ω.2 k).1
  have prodErr {a b c e : ℝ} (ha : |a| ≤ B) (he : |e| ≤ B)
      (hac : |a-c| ≤ η) (hbe : |b-e| ≤ η) : |a*b-c*e| ≤ 2*B*η := by
    rw [show a*b-c*e = a*(b-e)+(a-c)*e by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul ha hbe (abs_nonneg _) hB, mul_le_mul hac he (abs_nonneg _) hη]
  have bp {w z : Point d → ℝ} (bw : ∀ x, |w x| ≤ B) (bz : ∀ x, |z x| ≤ B) :
      ∀ x, |(w*z) x| ≤ B*B := fun x => (abs_mul _ _).trans_le
        (mul_le_mul (bw x) (bz x) (abs_nonneg _) hB)
  have h₁ : |P (f*g)-P (u*v)| ≤ 2*B*η := abs_survivorBirthMean_sub_le D _ _ (hf.mul hg) (hu.mul hv) (bp bf bg) (bp bu bv)
    (fun x => prodErr (bf x) (bv x) (ef x) (eg x))
  have h₂ : |P f * P g - P u * P v| ≤ 2*B*η :=
    prodErr (abs_survivorBirthMean_le D _ _ f bf) (abs_survivorBirthMean_le D _ _ v bv)
      (abs_survivorBirthMean_sub_le D _ _ hf hu bf bu ef) (abs_survivorBirthMean_sub_le D _ _ hg hv bg bv eg)
  change |(P (f*g)-P f*P g)-(P (u*v)-P u*P v)| ≤ _
  rw [show (P (f*g)-P f*P g)-(P (u*v)-P u*P v) = (P (f*g)-P (u*v))-(P f*P g-P u*P v) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Uniform deterministic error for approximating a row of event-dependent
bounded Borel tests on a fixed horizon. The estimate includes every prefix. -/
theorem abs_birthBracket_sub_le (D : SamplerData d) (n : ℕ) (ω : Noise D n)
    {H : ℝ} (t : ClockInterval H) {f g u v : ℕ → Point d → ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k))
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (bf : ∀ k x, |f k x| ≤ B) (bg : ∀ k x, |g k x| ≤ B)
    (bu : ∀ k x, |u k x| ≤ B) (bv : ∀ k x, |v k x| ≤ B)
    (ef : ∀ k x, |f k x-u k x| ≤ η) (eg : ∀ k x, |g k x-v k x| ≤ η) :
    |(∑ k ∈ Finset.range (completed n t), birthPredictableCov D n k (f k) (g k) ω) / population n -
      (∑ k ∈ Finset.range (completed n t), birthPredictableCov D n k (u k) (v k) ω) / population n|
      ≤ H*(4*B*η) := by
  let C := 4*B*η
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hN : 0 < population n := by unfold population; positivity
  rw [← sub_div, abs_div, abs_of_pos hN, ← Finset.sum_sub_distrib, div_le_iff₀ hN]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hk : (completed n t : ℝ) ≤ population n*H :=
    (Nat.floor_le (mul_nonneg hN.le t.2.1)).trans (mul_le_mul_of_nonneg_left t.2.2 hN.le)
  calc
    _ ≤ ∑ _k ∈ Finset.range (completed n t), C := Finset.sum_le_sum fun k _ =>
      abs_birthPredictableCov_sub_le D n k ω (hf k) (hg k) (hu k) (hv k) hB hη
        (bf k) (bg k) (bu k) (bv k) (ef k) (eg k)
    _ = (completed n t : ℝ)*C := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hk hC).trans_eq (by dsimp [C]; ring)

/-- Moving each birth test across its own grid cell changes the scaled
innovation sum by at most 2 K t / √N, uniformly over the runs. -/
theorem abs_birthInnovation_sum_grid_shift_le (D : SamplerData d) (n : ℕ) (ω : Noise D n)
    {H : ℝ} (t : ClockInterval H) (f : ℝ → Point d → ℝ)
    (hf : ∀ s ∈ Icc 0 H, Measurable (f s)) {B K : ℝ}
    (hb : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B)
    (hLip : ∀ s ∈ Icc 0 H, ∀ u ∈ Icc 0 H, ∀ x, |f s x - f u x| ≤ K * |s-u|) (hK : 0 ≤ K) :
    |(∑ k ∈ Finset.range (completed n t),
      (birthInnovation D n k (f (((k : ℝ)+1) / population n)) ω -
       birthInnovation D n k (f (k / population n)) ω)) / Real.sqrt (population n)| ≤
      2*K*(t : ℝ) / Real.sqrt (population n) := by
  let N := population n
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hcount : (completed n t : ℝ) ≤ N * (t : ℝ) := Nat.floor_le (mul_nonneg hN.le t.2.1)
  have hcell (k : ℕ) (hk : k < completed n t) :
      |birthInnovation D n k (f (((k : ℝ)+1)/N)) ω - birthInnovation D n k (f (k/N)) ω| ≤ 2*K/N := by
    have hgrid : (k : ℝ)+1 ≤ N*(t : ℝ) := (show (k : ℝ)+1 ≤ completed n t by exact_mod_cast hk).trans hcount
    have hright : ((k : ℝ)+1)/N ∈ Icc 0 H := ⟨by positivity, ((div_le_iff₀ hN).mpr
      ((mul_comm N (t:ℝ)) ▸ hgrid)).trans t.2.2⟩
    have hleft : (k : ℝ)/N ∈ Icc 0 H := ⟨by positivity,
      (div_le_div_of_nonneg_right (by linarith : (k:ℝ) ≤ k+1) hN.le).trans hright.2⟩
    have herr (x) : |f (((k : ℝ)+1)/N) x - f (k/N) x| ≤ K/N := by
      have h := hLip _ hright _ hleft x
      simpa only [add_div, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ 1/N), mul_one_div] using h
    have hp := abs_survivorBirthMean_sub_le D (live D n ω k) (ω.2 k).1
      (hf _ hright) (hf _ hleft) (hb _ hright) (hb _ hleft) herr
    unfold birthInnovation
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (herr _) hp).trans_eq (by ring))
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (completed n t), 2*K/N :=
      Finset.sum_le_sum fun k hk => hcell k (Finset.mem_range.mp hk)
    _ = (completed n t : ℝ) * (2*K/N) := by simp [nsmul_eq_mul]
    _ ≤ N*(t : ℝ)*(2*K/N) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp

end NestedSampling
