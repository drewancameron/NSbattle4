module

public import J1UniformTransfer
public import PolygonTimeModulus
public import InitialObservationCLT
import SimplexL2
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Transferring a continuous approximation to the challenge polygon (G5.62) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {H : ℝ} {ι : Type*} [Fintype ι]

/-- If the raw observations have a vanishing uniform error from continuous paths
with a weak limit, interpolation through the physical knots has the same limit.
Tightness supplies a common time modulus on compact sets of approximating paths. -/
theorem tendstoInDistribution_polygon_of_uniform_L2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : (n : ℕ) → Ω n → LimitPaths H ι} {Z : Ω' → LimitPaths H ι}
    {Y : (n : ℕ) → Ω n → ℝ → ι → ℝ} {E : (n : ℕ) → Ω n → ℝ}
    (hX : TendstoInDistribution X atTop Z μ ν) (hmX : ∀ n, Measurable (X n))
    (hY : ∀ n t, t ∈ Icc 0 H → ∀ i, Measurable (fun ω => Y n ω t i))
    (hE : ∀ n, Measurable (E n)) (hi : ∀ n, MemLp (E n) 2 (μ n))
    (he : Tendsto (fun n => lpNorm (E n) 2 (μ n)) atTop (𝓝 0))
    (hb : ∀ n ω (t : ClockInterval H), ‖Y n ω t - X n ω t‖ ≤ E n ω) :
    TendstoInDistribution (fun n ω => polygonPath (by omega : 0 < n+2) H (Y n ω)) atTop Z μ ν := by
  apply tendstoInDistribution_of_row_perturbation hX (fun n => measurable_polygonPath (by omega : 0 < n+2)
    (Y n) (hY n)) hmX
  intro ε hε
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro b hpos
  let a := ε/3
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := isTightMeasureSet_of_isCompact_closure
    (hX.tendsto.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  obtain ⟨K,hK,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (b/2)) (by positivity)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun x : K × ClockInterval H => x.1.val x.2) := by fun_prop
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) a ha
  have hmesh : Tendsto (fun n : ℕ => 1/((n+2:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hsmall : Tendsto (fun n => (lpNorm (E n) 2 (μ n))^2/a^2) atTop (𝓝 0) := by
    simpa using (he.pow 2).div_const (a^2)
  filter_upwards [hmesh.eventually_lt_const hδ, hsmall.eventually_lt_const (half_pos hpos)] with n hn hsmalln
  let S := {ω | a^2 ≤ E n ω ^ 2}
  let B := (X n) ⁻¹' Kᶜ
  have hμB : (μ n).real B ≤ b/2 := by
    rw [Measure.real, show μ n B = ((μ n).map (X n)) Kᶜ from
      (Measure.map_apply (hmX n) hK.measurableSet.compl).symm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp _ ⟨_,⟨n,rfl⟩,rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal (half_pos hpos).le)
  have hμS : (μ n).real S ≤ lpNorm (E n) 2 (μ n) ^ 2 / a^2 := by
    rw [lpNorm_two_sq_eq_integral_sq _ (hE n),le_div_iff₀ (sq_pos_of_pos ha)]
    simpa only [S, measureReal_def, mul_comm] using mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (μ n) fun ω => sq_nonneg (E n ω)) (hi n).integrable_sq (a^2)
  refine (measureReal_mono (μ := μ n) (s₂ := S ∪ B) ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    (by linarith [hμS,hμB]))
  intro ω hω
  by_contra! herr
  have hk : X n ω ∈ K := by simpa [B] using (not_or.mp herr).2
  have hEω : E n ω ≤ a := by
    have hnot : ¬ a^2 ≤ E n ω ^ 2 := (not_or.mp herr).1
    have hlt := lt_of_not_ge hnot
    nlinarith [sq_nonneg (E n ω - a)]
  have hdist : dist (polygonPath (by omega : 0 < n+2) H (Y n ω)) (X n ω) ≤ a+a := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    apply (dist_pi_le_iff (by positivity : 0 ≤ a+a)).mpr
    intro i
    apply dist_polygon_le_of_nearby (by omega : 0 < n+2)
    intro u hut
    have hctx : dist ((⟨X n ω,hk⟩,u) : K × ClockInterval H) (⟨X n ω,hk⟩,t) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hδ) (hut.trans_lt hn)
    apply (dist_triangle _ (X n ω u i) _).trans (add_le_add ?_ ?_)
    · rw [dist_eq_norm]
      exact (norm_le_pi_norm (Y n ω u - X n ω u) i).trans ((hb n ω u).trans hEω)
    · exact (dist_le_pi_dist (X n ω u) (X n ω t) i).trans (hu hctx).le
  rw [dist_eq_norm] at hdist
  change ε ≤ ‖_ - _‖ at hω
  dsimp [a] at hdist
  linarith

end NestedSampling
