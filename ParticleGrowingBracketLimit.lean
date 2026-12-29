module

public import ParticleGrowingBracket
public import ParticleGrowingChildInnovation
import all DirectBirthBracket

/-! # Uniform predictable bracket limits at vanishing batch fraction

The G2T.19–20 bracket uses the history just before each child. Within
a batch the one-child covariance is repeated once per slot. A bound on
the sum of absolute errors controls every completed prefix through H. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling EvidenceBounds
open scoped ENNReal
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem prefix_bracket (M : Model d) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) {H : ℝ} (hH : 0 ≤ H)
    (Q : ∀ n : ℕ, ℕ → Noise M (K n) → ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 H))
    (hi : ∀ n j, j < completed (K n) H → Integrable (Q n j) (runLaw M (K n)))
    (hL : Tendsto (fun n => fraction (K n) * ∑ j ∈ Finset.range (completed (K n) H),
      ∫ ω, |Q n j ω - v (time (K n) (j+1))| ∂runLaw M (K n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M (K n) {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), v s) -
        fraction (K n) * ∑ j ∈ Finset.range (completed (K n) t), Q n j ω|}) atTop (𝓝 0) := by
  let μ n := runLaw M (K n)
  let E n j ω := |Q n j ω - v (time (K n) (j+1))|
  let X n ω := fraction (K n) * ∑ j ∈ Finset.range (completed (K n) H), E n j ω
  have hE n j (hj : j ∈ Finset.range (completed (K n) H)) : Integrable (E n j) (μ n) :=
    ((hi n j (Finset.mem_range.mp hj)).sub (integrable_const _)).abs
  have hX : Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) := by
    simp only [X,integral_const_mul,integral_finsetSum _ (hE _)]
    exact hL
  have ht : Tendsto (fun n => ENNReal.ofReal ((∫ ω, X n ω ∂μ n)/(ε/2))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hX.div_const (ε/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [mesh_uniform K hp hH hv (half_pos hε)] with n hn
  let k := K n
  refine le_trans (b := μ n {ω | ε/2 ≤ X n ω}) (measure_mono ?_) ?_
  · rintro ω ⟨t,ht⟩
    let I := ∫ s in 0..(t:ℝ), v s
    let L := fraction k * ∑ j ∈ Finset.range (completed k t), v (time k (j+1))
    let R := fraction k * ∑ j ∈ Finset.range (completed k t), Q n j ω
    change ε ≤ |I-R| at ht
    have hsub : completed k t ≤ completed k H := completed_mono k t.2.2
    have hd : |R-L| ≤ X n ω := by
      unfold R L X
      rw [← mul_sub,abs_mul,abs_of_pos (fraction_pos k),← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ (fraction_pos k).le
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
        fun _ _ _ => abs_nonneg _
    have hmesh : |L-I| ≤ ε/2 := (hn t t.2).le
    change ε/2 ≤ X n ω
    linarith only [ht,hmesh,hd,abs_sub_le R L I,abs_sub_comm R I]
  · rw [← ofReal_measureReal (μ := μ n)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (half_pos hε),mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
      mul_nonneg (fraction_pos k).le (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      ((integrable_finsetSum _ (hE n)).const_mul _) _

/-- Each completed batch contributes the fraction removed times the
single-child covariance. Only sections on the horizon are tested. -/
theorem timePredictableCovLLN (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M (K n) {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        fraction (K n) * ∑ j ∈ Finset.range (completed (K n) t), birthPredictableCov S (K n) j
          (f (time (K n) (j+1))) (g (time (K n) (j+1))) ω|}) atTop (𝓝 0) := by
  have hk := hp.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  refine prefix_bracket M K hp hH (fun n j => birthPredictableCov S (K n) j
    (f (time (K n) (j+1))) (g (time (K n) (j+1))))
    (continuousOn_event_covariance M hH f g hf hg bf bg uf ug) ?_
    (event_covariance_L1 S hrev K hk hH f g hf hg bf bg) hε
  intro n j hj
  have ht : time (K n) (j+1) ∈ Icc 0 H :=
    ⟨time_nonneg _ _, time_succ_le_of_lt_completed _ hj⟩
  exact integrable_birthPredictableCov S (K n) j ⟨hf _ ht,B,bf _ ht⟩ ⟨hg _ ht,B,bg _ ht⟩

/-- Conditional products of innovations on the individual-child filtration.
Time runs through all completed batches up to each t in the horizon. -/
theorem timeBirthBracketLLN (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M (K n) {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ q ∈ Finset.range (completed (K n) t * width (K n)),
          (runLaw M (K n))[childInnovation S (K n) q (f (time (K n) (batchIndex (K n) q + 1))) *
            childInnovation S (K n) q (g (time (K n) (batchIndex (K n) q + 1)))
            | childFiltration M (K n) q] ω) / population n|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (timePredictableCovLLN S hrev K hp hH f g hf hg bf bg uf ug hε) (fun _ => bot_le)
  intro n
  let k := K n
  let F j := f (time k (j+1))
  let G j := g (time k (j+1))
  let Q q := (runLaw M k)[childInnovation S k q (F (batchIndex k q)) *
    childInnovation S k q (G (batchIndex k q)) | childFiltration M k q]
  have hrow (q : ℕ) : ∀ᵐ ω ∂runLaw M k, time k (batchIndex k q+1) ∈ Icc 0 H →
      Q q ω = birthPredictableCov S k (batchIndex k q) (F (batchIndex k q)) (G (batchIndex k q)) ω := by
    by_cases h : time k (batchIndex k q+1) ∈ Icc 0 H
    · filter_upwards [condExp_childInnovation_cov S k q (f := F (batchIndex k q))
        (g := G (batchIndex k q)) ⟨hf _ h,B,bf _ h⟩ ⟨hg _ h,B,bg _ h⟩] with ω heq
      exact fun _ => heq
    · exact ae_of_all _ fun _ hj => (h hj).elim
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr hrow] with ω heq
  rintro ⟨t, ht⟩
  have hs : (∑ q ∈ Finset.range (completed k t * width k), Q q ω) / population n =
      fraction k * ∑ j ∈ Finset.range (completed k t), birthPredictableCov S k j (F j) (G j) ω := by
    rw [sum_childIndex k, fraction, div_mul_eq_mul_div, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he (i : Slot k) : Q (childIndex k j i) ω = birthPredictableCov S k j (F j) (G j) ω := by
      have h := heq (childIndex k j i)
      rw [batchIndex_childIndex] at h
      exact h ⟨time_nonneg k _, (time_succ_le_of_lt_completed k (Finset.mem_range.mp hj)).trans t.2.2⟩
    simp [he,Slot,width]
  exact ⟨t,hs ▸ ht⟩

theorem birthBracketLLN (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) {H : ℝ} (hH : 0 ≤ H)
    {f g : Point d → ℝ} (hf : BB f) (hg : BB g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M (K n) {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
        (∑ q ∈ Finset.range (completed (K n) t * width (K n)),
          (runLaw M (K n))[childInnovation S (K n) q f * childInnovation S (K n) q g
            | childFiltration M (K n) q] ω) / population n|}) atTop (𝓝 0) := by
  have hc (u : Point d → ℝ) : UniformTimeTest H (fun _ => u) := by
    intro δ hδ
    exact ⟨1,one_pos,fun _ _ _ _ _ _ => by simpa using hδ.le⟩
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  exact timeBirthBracketLLN S hrev K hp hH (fun _ => f) (fun _ => g) (fun _ _ => hf.meas)
    (fun _ _ => hg.meas) (B := max A B)
    (fun _ _ x => (hA x).trans (le_max_left _ _)) (fun _ _ x => (hB x).trans (le_max_right _ _))
    (hc f) (hc g) hε

end ParticleReview.Growing
