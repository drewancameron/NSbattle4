module

public import ParticleBatchBracket
public import ParticleBatchMesh
public import BorelBirthBracket
import all DirectBirthBracket

/-! # Uniform predictable bracket limits on the two-death row

At the right endpoint of batch k+1 the two innovations share one order.
Their sum has twice the one-child covariance, making its deterministic
weight after division by N exactly the fraction 2/N. The sum of absolute
covariance errors through H controls every prefix on the same path. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling EvidenceBounds
open scoped ENNReal
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem prefix_bracket (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (Q : ∀ n : ℕ, ℕ → Noise M n → ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 H))
    (hi : ∀ n k, k < completed n H → Integrable (Q n k) (runLaw M n))
    (hL : Tendsto (fun n => (∑ k ∈ Finset.range (completed n H),
      ∫ ω, |Q n k ω - 2 * v (time n (k+1))| ∂runLaw M n) / population (n+1)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), v s) -
        (∑ k ∈ Finset.range (completed n t), Q n k ω) / population (n+1)|}) atTop (𝓝 0) := by
  let μ := runLaw M
  let E n k ω := |Q n k ω - 2 * v (time n (k+1))|
  let X n ω := (∑ k ∈ Finset.range (completed n H), E n k ω) / population (n+1)
  have hE n k (hk : k ∈ Finset.range (completed n H)) : Integrable (E n k) (μ n) :=
    ((hi n k (Finset.mem_range.mp hk)).sub (integrable_const _)).abs
  have hX : Tendsto (fun n => ∫ ω, X n ω ∂μ n) atTop (𝓝 0) := by
    simp only [X,integral_div,integral_finsetSum _ (hE _)]
    exact hL
  have ht : Tendsto (fun n => ENNReal.ofReal ((∫ ω, X n ω ∂μ n)/(ε/2))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hX.div_const (ε/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [mesh_uniform hH hv (half_pos hε)] with n hn
  have hN : 0 < population (n+1) := by unfold population; positivity
  refine le_trans (b := μ n {ω | ε/2 ≤ X n ω}) (measure_mono ?_) ?_
  · rintro ω ⟨t,ht⟩
    let I := ∫ s in 0..(t:ℝ), v s
    let L := (∑ k ∈ Finset.range (completed n t), 2 * v (time n (k+1))) / population (n+1)
    let R := (∑ k ∈ Finset.range (completed n t), Q n k ω) / population (n+1)
    change ε ≤ |I-R| at ht
    have hsub : completed n t ≤ completed n H :=
      completed_mono n t.2.2
    have hd : |R-L| ≤ X n ω := by
      unfold R L X
      rw [← sub_div,abs_div,abs_of_pos hN,← Finset.sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ hN.le
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
        fun _ _ _ => abs_nonneg _
    have hmesh : |L-I| ≤ ε/2 := by
      unfold L
      rw [← Finset.mul_sum, ← div_mul_eq_mul_div]
      exact (hn t t.2).le
    change ε/2 ≤ X n ω
    linarith only [ht,hmesh,hd,abs_sub_le R L I,abs_sub_comm R I]
  · rw [← ofReal_measureReal (μ := μ n)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (half_pos hε),mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hN.le)
      ((integrable_finsetSum _ (hE n)).div_const _) _

/-- Predictable cross bracket in terms of the two-child kernel. The tests
need a common bound and time modulus only on the chosen horizon. -/
theorem timePredictableCovLLN (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), birthPredictableCov S n k
          (f (time n (k+1))) (g (time n (k+1))) ω) / population (n+1)|}) atTop (𝓝 0) := by
  refine prefix_bracket M hH (fun n k => birthPredictableCov S n k
    (f (time n (k+1))) (g (time n (k+1))))
    (continuousOn_event_covariance M hH f g hf hg bf bg uf ug) ?_
    (event_covariance_L1 S hrev hH f g hf hg bf bg) hε
  intro n k hk
  have ht : time n (k+1) ∈ Icc 0 H :=
    ⟨time_nonneg n _, time_succ_le_of_lt_completed n hk⟩
  exact integrable_birthPredictableCov S n k ⟨hf _ ht,B,bf _ ht⟩ ⟨hg _ ht,B,bg _ ht⟩

/-- Conditional cross moments of the paired innovations, given all prior
blocks and the order of the current batch. The same exceptional event
controls all real prefixes through H, including zero. -/
theorem timeBirthBracketLLN (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw M n)[innovation S n k
          (f (time n (k+1))) * innovation S n k (g (time n (k+1)))
          | MeasurableSpace.comap (history M n k) inferInstance] ω) /
            population (n+1)|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (timePredictableCovLLN S hrev hH f g hf hg bf bg uf ug hε) (fun _ => bot_le)
  intro n
  let F k := f (time n (k+1))
  let G k := g (time n (k+1))
  let Q k := (runLaw M n)[innovation S n k (F k) * innovation S n k (G k)
    | MeasurableSpace.comap (history M n k) inferInstance]
  have hrow (k : ℕ) : ∀ᵐ ω ∂runLaw M n, time n (k+1) ∈ Icc 0 H →
      Q k ω = birthPredictableCov S n k (F k) (G k) ω := by
    by_cases h : time n (k+1) ∈ Icc 0 H
    · filter_upwards [condExp_innovation_cov S n k (f := F k) (g := G k)
        ⟨hf _ h,B,bf _ h⟩ ⟨hg _ h,B,bg _ h⟩] with ω heq
      exact fun _ => heq
    · exact ae_of_all _ fun _ hk => (h hk).elim
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr hrow] with ω heq
  rintro ⟨t, ht⟩
  have hs : (∑ k ∈ Finset.range (completed n t), Q k ω) =
      ∑ k ∈ Finset.range (completed n t), birthPredictableCov S n k (F k) (G k) ω := by
    apply Finset.sum_congr rfl
    intro k hk
    exact heq k ⟨time_nonneg n _, (time_succ_le_of_lt_completed n
      (Finset.mem_range.mp hk)).trans t.2.2⟩
  exact ⟨t, hs ▸ ht⟩

theorem birthBracketLLN (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f g : Point d → ℝ} (hf : BB f) (hg : BB g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
        (∑ k ∈ Finset.range (completed n t), (runLaw M n)[innovation S n k f * innovation S n k g
          | MeasurableSpace.comap (history M n k) inferInstance] ω) /
            population (n+1)|}) atTop (𝓝 0) := by
  have hc (u : Point d → ℝ) : UniformTimeTest H (fun _ => u) := by
    intro δ hδ
    exact ⟨1,one_pos,fun _ _ _ _ _ _ => by simpa using hδ.le⟩
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  exact timeBirthBracketLLN S hrev hH (fun _ => f) (fun _ => g) (fun _ _ => hf.meas)
    (fun _ _ => hg.meas) (B := max A B)
    (fun _ _ x => (hA x).trans (le_max_left _ _)) (fun _ _ x => (hB x).trans (le_max_right _ _))
    (hc f) (hc g) hε

end ParticleReview.Batch
