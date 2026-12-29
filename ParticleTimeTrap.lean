module

public import ParticleTimeHoldMesh
public import ParticleTimeTrapRare
public import ParticleTimeTrapReal
public import ParticleTimeTrapSubmesh
public import ParticleTimeTrapTail

/-! # Finite time moments on each row, divergent moments below the mesh

For any positive integer k the two-dimensional example has b = 1/k.
It spans d < 4b, d = 4b and d > 4b as k varies. The same model has a
Gaussian limit below the mesh with divergent actual variance, and for
k ≥ 2 has convergent scaled time variance at every positive mesh ratio.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {k : ℕ} (hk : 0 < k)

theorem trapFamily_memLp {δ : ℝ} (hδ : 0 < δ) (n p : ℕ) :
    MemLp (firstHitTime (trapFamily hk) δ n) p (runLaw (trapFamily hk).toSamplerData n) :=
  firstHitTime_memLp _ hδ n p

/-- A single sequence of positive tolerances works throughout the
family. All deterministic centers are allowed in the moment conclusion.
The unscaled variance about the actual row expectation also diverges. -/
theorem trapFamily_law :
    let M := trapFamily hk
    let P := runLaw M.toSamplerData
    let X := fun n => firstHitTime M (trapTolerance n) n
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = trapTolerance n * deadCentre M (t n)) ∧
      TendstoInDistribution (fun n ω => sqrt (population n) * (t n - X n ω))
        atTop id P (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) ∧
      0 < lateVariance M / M.evidence^2 ∧
      (∀ n p : ℕ, MemLp (X n) p (P n)) ∧
      Tendsto (fun n => variance (X n) (P n)) atTop atTop ∧
      ∀ q : ℝ, 0 < q → ∀ a : ℕ → ℝ,
        (∀ n, Integrable (fun ω => |X n ω - a n| ^ q) (P n)) ∧
        Tendsto (fun n => ∫ ω, |X n ω - a n| ^ q ∂P n) atTop atTop := by
  intro M P X
  obtain ⟨t,ht,hd,_⟩ := gaussian_stopping M trapTolerance_pos
    (mesh_tolerance_zero trapTolerance_submesh)
  have hlate : ∀ᶠ n in atTop, t n + 1 ≤ 3*(trapWait (population n):ℝ) + population n := by
    filter_upwards [hd.eventually_le_const (lt_add_one (-log M.evidence)),
      trap_population_atTop.eventually_ge_atTop (-log M.evidence + 2)] with n hn hN
    rw [trapTolerance,log_exp] at hn
    linarith only [hn,hN]
  obtain ⟨hw,hq⟩ := time_trap_submesh_law_of_rare M ht (trapFamily_delay hk hlate)
  have hX (n p : ℕ) : MemLp (X n) p (P n) := trapFamily_memLp hk (trapTolerance_pos n) n p
  have h₂ (n : ℕ) : MemLp (X n) 2 (P n) := by simpa using hX n 2
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  refine ⟨t,ht,hw,div_pos (lateVariance_pos M) (sq_pos_of_pos hZ),hX,time_trap_variance P h₂ (hq 2 two_pos),fun q hp a => ⟨?_,?_⟩⟩
  · exact fun n => firstHitTime_abs_integrable M
      (trapTolerance_pos n) n (a n) hp
  exact time_trap_real_moment M trapTolerance_pos hp (hq q hp) a

variable {ρ : ℝ} {δ t : ℕ → ℝ} (hk₂ : 2 ≤ k) (hδ : ∀ n, 0 < δ n)
  (hr : 0 < ρ) (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre (trapFamily hk) (t n) =
    δ n * deadCentre (trapFamily hk) (t n))

include hk₂ in
theorem trapFamily_dim : 4*(trapFamily hk).b ≤ ((2:ℕ):ℝ) := by
  change 4*(k:ℝ)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hk)]
  norm_num
  linarith [show (2:ℝ) ≤ k by exact_mod_cast hk₂]

include hk₂ hδ hr hρ ht

/-- At every positive mesh ratio the first two moments converge on
the original row even though every positive prior log moment fails. -/
theorem trapFamily_mesh :
    let M := trapFamily hk
    ¬PriorLogTail M ∧
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M 0 hr : Measure ℝ) id :=
  ⟨trapFamily_not_priorLogTail hk,
    mesh_time_moments_of_log_sqrt_tail _ (trapFamily_zero hk) hδ hr hρ ht (trapFamily_dim hk hk₂)
      (trapFamily_log_tail hk)⟩

theorem trapFamily_mesh_variance :
    let M := trapFamily hk
    let V := variance id (meshEndpointLaw M 0 hr : Measure ℝ)
    0 < V ∧ Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n)) atTop (𝓝 V) :=
  mesh_time_variance_of_log_sqrt_tail _ (trapFamily_zero hk) hδ hr hρ ht (trapFamily_dim hk hk₂)
    (trapFamily_log_tail hk)

omit ht in
/-- The positive-ratio distribution and moments at a common exact crossing. -/
theorem trapFamily_mesh_endpoint :
    let M := trapFamily hk
    let Q := (meshEndpointLaw M 0 hr : Measure ℝ)
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      TendstoInDistribution (fun n ω => (population n)^peakExponent M *
        (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData) Q ∧
      TimeMoments (runLaw M.toSamplerData)
        (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω)) Q id := by
  obtain ⟨t,he,hw⟩ := mesh_endpoint _ (trapFamily_zero hk) hδ hr hρ (trapFamily_dim hk hk₂)
  exact ⟨t,he,hw,(trapFamily_mesh hk hk₂ hδ hr hρ he).2⟩

omit hk₂ ht in
/-- The same prior at b = 1 has the Gaussian time law in dimension two. -/
theorem trapFamily_one_mesh :
    let M := trapFamily Nat.one_pos
    ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      TimeMoments (runLaw M.toSamplerData)
        (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
        (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) id := by
  let M := trapFamily Nat.one_pos
  have hd := mesh_tolerance_zero hρ
  obtain ⟨t,he,_⟩ := gaussian_stopping M hδ hd
  have hdim : ((2:ℕ):ℝ) < 4*M.b := by
    change ((2:ℕ):ℝ) < 4 * ((1:ℕ):ℝ)⁻¹
    norm_num
  exact ⟨t,he,time_gaussian_moments_of_log_sqrt_tail M hδ hd he (mesh_hold_scale hδ hr hρ)
    hdim (trapFamily_log_tail _)⟩

end ParticleReview.Shrinking
