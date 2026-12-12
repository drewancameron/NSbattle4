module

public import BorelBirthBracket
import EvidenceProjection

/-! # Event-time conditional covariances in mean absolute error -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace NestedSampling
variable {d : ℕ}

private theorem event_grid_mem {H : ℝ} (u : ClockInterval H) (n : ℕ) {j : ℕ}
    (hj : j ≤ completed n u) : (j : ℝ)/population n ∈ Icc 0 H := by
  have hN : 0 < population n := by unfold population; positivity
  have hk : (completed n u : ℝ) ≤ population n*(u:ℝ) := Nat.floor_le (mul_nonneg hN.le u.2.1)
  exact ⟨by positivity, ((div_le_iff₀ hN).mpr (by
    rw [mul_comm]; exact (Nat.cast_le.mpr hj).trans hk)).trans u.2.2⟩

/-- Uniformly over all completed births, both the test functions and the
deterministic live covariance may be evaluated at the event time (k+1)/N. -/
theorem borelTimeCovariance_eventLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) (u : ClockInterval H)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ k < completed n u,
      let s := ((k:ℝ)+1)/population n
      ε ≤ |birthPredictableCov M.toSamplerData n k (f s) (g s) ω -
        testCov (fluidLiveMean M s) (f s) (g s)|}) atTop (𝓝 0) := by
  let D := M.toSamplerData
  let V (s : ℝ) := testCov (fluidLiveMean M s) (f s) (g s)
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  obtain ⟨hv,hcell⟩ := borelTimeCovariance_cellLLN M hH f g hf hg bf bg uf ug
  let η := ε/(16*B+4)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨a, ha, fa⟩ := uf η hη
  obtain ⟨b, hb, gb⟩ := ug η hη
  obtain ⟨c, hc, cv⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) (ε/4) (by positivity)
  have hmesh : Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcell (ε/2) (half_pos hε))
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hmesh.eventually_lt_const (lt_min (lt_min ha hb) hc)] with n hn
  apply measure_mono
  rintro ω ⟨k,hk,he⟩
  let s := (k:ℝ)/population n
  let t := ((k:ℝ)+1)/population n
  have hs : s ∈ Icc 0 H := event_grid_mem u n hk.le
  have ht : t ∈ Icc 0 H := by simpa [t] using event_grid_mem u n (Nat.succ_le_of_lt hk)
  have hst : dist s t = 1/population n := by
    rw [dist_comm, Real.dist_eq]
    simp only [t,s,add_div,add_sub_cancel_left,abs_of_nonneg (by unfold population; positivity : 0 ≤ 1/population n)]
  have hd := hst.trans_lt hn
  let P (z : ℝ) := birthPredictableCov D n k (f z) (g z) ω
  have hP : |P s-P t| ≤ 4*B*η :=
    abs_birthPredictableCov_sub_le D n k ω (hf _ hs) (hg _ hs) (hf _ ht) (hg _ ht)
      hB hη.le (bf _ hs) (bg _ hs) (bf _ ht) (bg _ ht)
      (fa _ hs _ ht ((lt_min_iff.mp hd).1.trans_le (min_le_left ..)))
      (gb _ hs _ ht ((lt_min_iff.mp hd).1.trans_le (min_le_right ..)))
  have hV : |V s - V t| < ε/4 := cv _ hs _ ht (lt_min_iff.mp hd).2
  refine ⟨⟨s,hs⟩, ?_⟩
  simp only [completed_grid, s]
  change ε/2 ≤ |V s-P s|
  change ε ≤ |P t-V t| at he
  have hηeq : η*(16*B+4) = ε := div_mul_cancel₀ _ (by linarith)
  have h₁ := abs_sub_le (P t) (P s) (V t)
  have h₂ := abs_sub_le (P s) (V s) (V t)
  rw [abs_sub_comm (P t) (P s)] at h₁
  rw [abs_sub_comm (P s) (V s)] at h₂
  linarith

private theorem integral_le_of_uniform_bad_set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {C η : ℝ} (hη : 0 ≤ η)
    (hX : ∀ ω, 0 ≤ X ω ∧ X ω ≤ C) (A : Set Ω) (hA : ∀ ω ∉ A, X ω ≤ η) :
    (∫ ω, X ω ∂μ) ≤ η + μ.real A * C := by
  let S := toMeasurable μ A
  have hm : MeasurableSet S := measurableSet_toMeasurable ..
  have hi := (integrable_const (μ := μ) C).indicator hm
  have hb : ∀ ω, X ω ≤ η + S.indicator (fun _ => C) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]; linarith [(hX ω).2]
    · rw [indicator_of_notMem hω,add_zero]
      exact hA ω fun h => hω (subset_toMeasurable μ A h)
  have h := integral_mono_of_nonneg (ae_of_all μ fun ω => (hX ω).1)
    ((integrable_const η).add hi) (ae_of_all μ hb)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator hm, setIntegral_const] at h
  simpa [S, measureReal_def, smul_eq_mul] using h

/-- Summed absolute discrepancies of the completed conditional cross moments
from their deterministic event-time live covariances vanish after division by
the population. The diagonal specialization gives the variance discrepancy. -/
theorem completed_event_covariance_L1 (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    (hg : ∀ s ∈ Icc 0 H, Measurable (g s)) {B : ℝ}
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) (u : ClockInterval H) :
    let D := M.toSamplerData
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n u),
      let s := ((k:ℝ)+1)/population n
      ∫ ω, |(runLaw D n)[birthInnovation D n k (f s) * birthInnovation D n k (g s)
        | completedFiltration D n k] ω - testCov (fluidLiveMean M s) (f s) (g s)| ∂runLaw D n)
      / population n) atTop (𝓝 0) := by
  let D := M.toSamplerData
  let V (s : ℝ) := testCov (fluidLiveMean M s) (f s) (g s)
  let T (n k : ℕ) := ((k:ℝ)+1)/population n
  let P n k := birthPredictableCov D n k (f (T n k)) (g (T n k))
  let μ := runLaw D
  have hB : 0 ≤ B := (abs_nonneg _).trans (bf 0 ⟨le_rfl,hH⟩ 0)
  let C := 4*B*B
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
    (div_nonneg (Finset.sum_nonneg (fun k _ => integral_nonneg (fun ω => abs_nonneg _)))
      (by unfold population; positivity)), ?_⟩
  intro b hb
  let η := b/(2*(H+1))
  have hη : 0 < η := div_pos hb (by positivity)
  let bad n := {ω | ∃ k < completed n u, η ≤ |P n k ω - V (T n k)|}
  have hprob : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (borelTimeCovariance_eventLLN M hH f g hf hg bf bg uf ug u hη)
  have hsmall : Tendsto (fun n => (μ n).real (bad n)*C) atTop (𝓝 0) := by
    simpa using hprob.mul_const C
  filter_upwards [hsmall.eventually_lt_const hη] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hk (k) (hk : k < completed n u) : T n k ∈ Icc 0 H := by
    simpa [T] using event_grid_mem u n (Nat.succ_le_of_lt hk)
  have hmean (k) (hk' : k ∈ Finset.range (completed n u)) :
      let s := T n k
      (∫ ω, |(μ n)[birthInnovation D n k (f s) * birthInnovation D n k (g s)
        | completedFiltration D n k] ω - V s| ∂μ n) ≤ 2*η := by
    let s := T n k
    have hs := hk k (Finset.mem_range.mp hk')
    have hp (ω) : |P n k ω| ≤ B*B+B*B := abs_cov_borel_le D n k ω _ _ (bf _ hs) (bg _ hs)
    have hv : |V s| ≤ B*B+B*B := by
      apply (abs_sub ..).trans
      rw [abs_mul]
      exact add_le_add (abs_fluidMean_borel_le M hs.1 (f := f s * g s)
        (fun x => (abs_mul ..).trans_le (mul_le_mul (bf _ hs x) (bg _ hs x) (abs_nonneg _) hB)))
        (mul_le_mul (abs_fluidMean_borel_le M hs.1 (bf _ hs))
          (abs_fluidMean_borel_le M hs.1 (bg _ hs)) (abs_nonneg _) hB)
    have hEq : (∫ ω, |(μ n)[birthInnovation D n k (f s) * birthInnovation D n k (g s)
        | completedFiltration D n k] ω - V s| ∂μ n) =
        ∫ ω, |P n k ω - V s| ∂μ n := by
      apply integral_congr_ae
      filter_upwards [condExp_birthInnovation_mul_completed_of_model M n k _ _
        (hf _ hs) (hg _ hs) ⟨_,bf _ hs⟩ ⟨_,bg _ hs⟩] with ω heq
      rw [show (μ n)[birthInnovation D n k (f s) * birthInnovation D n k (g s)
        | completedFiltration D n k] ω = P n k ω from heq]
    refine hEq.trans_le ((integral_le_of_uniform_bad_set (μ n) (C := C) hη.le (fun ω => ⟨abs_nonneg _, ?_⟩)
      (bad n) (fun ω hω => le_of_not_ge fun h => hω ⟨k,Finset.mem_range.mp hk',h⟩)).trans ?_)
    · exact (abs_sub _ _).trans ((add_le_add (hp ω) hv).trans_eq (by dsimp [C]; ring))
    · linarith
  have hcount : (completed n u : ℝ) ≤ population n*H :=
    (Nat.floor_le (mul_nonneg hN.le u.2.1)).trans (mul_le_mul_of_nonneg_left u.2.2 hN.le)
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hmean) hN.le).trans_lt
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_lt_iff₀ hN]
  have he : η*(2*(H+1)) = b := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ 2*η),
    mul_pos hN hη, congrArg (fun z => z * population n) he]

end NestedSampling
