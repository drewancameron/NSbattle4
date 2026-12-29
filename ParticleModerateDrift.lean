module

public import ParticleModerateDriftSimplex
import all RecordComparisonLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Exponential equivalence of physical records and backward noise

At each fixed deterministic time, the bounded Borel comparison holds for all
intermediate scales h → ∞ with h / √N → 0. It uses the original row,
including the realized strict rank cuts and ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ}

theorem tilt_comparison (M : Model d) {h : ℕ → ℝ} (hh : Scale h)
    {ν : ∀ n, Measure (Noise M.toSamplerData n)} [∀ n, IsProbabilityMeasure (ν n)]
    (hv : Tilt (runLaw M.toSamplerData) h ν)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t f) 2 (ν n) / h n)
      atTop (𝓝 0) := by
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  obtain ⟨hlim,A,_,hdom⟩ := tilt_depth M hh hv ht hf hb
  let R := depthResidual M t f
  let S n k := lpNorm (R n k) 2 (ν n) / h n
  have hsum := (Real.summable_pow_div_factorial (2*t)).mul_left A
  have htot : Tendsto (fun n => ∑' k, S n k) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (f := S) (g := fun _ => 0)
      hsum hlim hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot ?_ ?_
  · filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le
  filter_upwards [hh.pos,hdom] with n hn hd
  let E k := fun ω => comparisonSimplexIntegral M (recordComparisonError M n ω) t f k
  have hR (k : ℕ) : MemLp (R n k) 2 (ν n) := simplexIntegral_memLp (ν n)
    (ordered_recordComparisonResidual_regular M n k ht' hf hb)
  have hs : Summable (S n) := .of_norm_bounded hsum hd
  have he := ((depth_tail M ht hf hb n (ν n)).div_const (h n))
  have hend := hs.hasSum.tendsto_sum_nat.add he
  rw [zero_div,add_zero] at hend
  apply ge_of_tendsto' hend
  intro k
  have hsplit : (fun ω => recordComparisonError M n ω t f) =
      (∑ j ∈ Finset.range k, R n j) + E k := by
    funext ω
    simpa [R,E,depthResidual] using recordComparisonError_finite_expansion M n ω ht hf hb k
  rw [hsplit]
  have hle := (lpNorm_add_le (g := E k) (memLp_finsetSum' (Finset.range k)
    (fun j _ => hR j)) (by norm_num)).trans
      (add_le_add (lpNorm_sum_le (fun j _ => hR j) (by norm_num)) le_rfl)
  simpa only [S,E,add_div,Finset.sum_div] using div_le_div_of_nonneg_right hle hn.le

/-- Exponential equivalence on the physical Gaussian row for any fixed bounded Borel mark. -/
theorem record_equivalent (M : Model d) {h : ℕ → ℝ} (hh : Scale h) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Equivalent (runLaw M.toSamplerData) h
      (fun n ω => centeredRecord M n ω t f) (backwardNoise M t f) := by
  apply small_of_tilt hh _ (fun ν _ hv => tilt_comparison M hh hv ht hf hb)
  intro n
  obtain ⟨hm,B,hbound⟩ := ordered_recordComparisonError_regular M n 0
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) hf hb
  let u : Fin 0 → ℝ := 0
  have hu : u ∈ timeSimplex 0 0 t := by simp [timeSimplex,StrictMono]
  have hmR := hm.comp ((measurable_const (a := (⟨u,hu⟩ : timeSimplex 0 0 t))).prodMk measurable_id)
  exact MemLp.of_bound hmR.aestronglyMeasurable B (ae_of_all _ (hbound u hu))

end ParticleReview.Moderate
