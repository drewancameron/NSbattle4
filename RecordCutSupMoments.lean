module

public import RecordCutSupBounds
public import RecordCutPolygonCLT
import WeakMomentConvergence
import InitialObservationCLT

/-! # Convergence of all supremum moments for records and moving cuts (G5.65–68) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling

/-- Portmanteau applied to the nonnegative square supplies the missing limit
integrability in the truncation argument, even for different row spaces. -/
theorem integral_tendsto_of_dist_and_row_sq_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {X : (n : ℕ) → Ω n → ℝ} {Z : A → ℝ}
    (h : TendstoInDistribution X atTop Z P Q)
    {B : ℝ} (hb : ∀ n, Integrable (fun a => X n a ^ 2) (P n) ∧
      (∫ a, X n a ^ 2 ∂P n) ≤ B) :
    Integrable Z Q ∧ Tendsto (fun n => ∫ a, X n a ∂P n) atTop (𝓝 (∫ a, Z a ∂Q)) := by
  have ht : Integrable (fun a => Z a ^ 2) Q := by
    refine ⟨(h.aemeasurable_limit.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))).mpr ?_⟩
    have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μ := Q.map Z) (μs := fun n => (P n).map (X n))
      (f := fun x : ℝ => x ^ 2) (continuous_id.pow 2) (fun _ => sq_nonneg _)
      (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto ho)
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) := by fun_prop
    rw [lintegral_map' hm.aemeasurable h.aemeasurable_limit] at hlim
    apply lt_of_le_of_lt hlim
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := B))
    apply liminf_le_of_le
    · exact ⟨0,Eventually.of_forall fun _ => bot_le⟩
    intro x hx
    obtain ⟨n,hn⟩ := hx.exists
    apply hn.trans
    rw [lintegral_map' hm.aemeasurable (h.forall_aemeasurable n),
      ← ofReal_integral_eq_lintegral_ofReal (hb n).1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n).2
  have hz := ((memLp_two_iff_integrable_sq h.aemeasurable_limit.aestronglyMeasurable).mpr
    ht).integrable (by norm_num)
  exact ⟨hz,tendsto_integral_of_dist_and_sq_bound h (fun n =>
    ((memLp_two_iff_integrable_sq (h.forall_aemeasurable n).aestronglyMeasurable).mpr
      (hb n).1).integrable (by norm_num)) hz (fun n => (hb n).1) ht (fun n => (hb n).2)⟩

variable {d m l : ℕ} {H : ℝ} {ι : Type*} [Fintype ι]

private theorem recordCut_sup_error_le (M : Model d) (F : Tests M m l)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) :
    let W := fun t j => fluctuation M F n ω t (recordCutCoord (i j))
    let P := fun t j => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j))
    ‖pathSup H W - pathSup H P‖ ≤ pathSup H (fun t j => W t j - P t j) := by
  intro W P
  have he : P = polygon H (n+2) W := by
    funext t j
    unfold P polygon
    split_ifs <;> rfl
  have hle : pathSup H P ≤ pathSup H W := by
    rw [he]
    exact pathSup_polygon_le (by omega) W (recordCut_raw_bddAbove M F H i n ω)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hle), sub_le_iff_le_add]
  let V := ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω)
  have hV : pathSup H P = ‖V‖ := (ContinuousMap.norm_eq_iSup_norm V).symm
  rw [hV]
  refine Real.iSup_le (fun t => ?_) (add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
  have hu := le_ciSup (recordCut_projected_error_bddAbove M F H i n ω) t
  exact (norm_le_norm_sub_add (W t) (P t)).trans (add_le_add hu (V.norm_coe_le_norm t))

/-- A real L² bound on the norm of a perturbation suffices on varying row laws. -/
theorem perturbation_of_row_L2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] {X Y : (n : ℕ) → Ω n → V} {Z : A → V}
    {E : (n : ℕ) → Ω n → ℝ}
    (hY : TendstoInDistribution Y atTop Z P Q)
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hm : ∀ n, Measurable (E n)) (hi : ∀ n, MemLp (E n) 2 (P n))
    (ht : Tendsto (fun n => lpNorm (E n) 2 (P n)) atTop (𝓝 0))
    (hb : ∀ n ω, ‖X n ω - Y n ω‖ ≤ E n ω) :
    TendstoInDistribution X atTop Z P Q := by
  apply tendstoInDistribution_of_row_perturbation hY hx hy
  intro ε hε
  have hlim : Tendsto (fun n => ENNReal.ofReal ((lpNorm (E n) 2 (P n))^2 / ε^2))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.pow 2).div_const (ε^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro n
  apply le_trans (measure_mono (show {ω | ε ≤ ‖X n ω - Y n ω‖} ⊆ {ω | ε^2 ≤ (E n ω)^2}
    from fun ω hω => pow_le_pow_left₀ hε.le (le_trans hω (hb n ω)) 2))
  dsimp only
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _),lpNorm_two_sq_eq_integral_sq _ (hm n)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  simpa only [measureReal_def,mul_comm] using mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (P n) fun ω => sq_nonneg (E n ω)) (hi n).integrable_sq (ε^2)

/-- G5.68 for the supremum. Use the very same path law as in the polygon
CLT. Both observations retain the endpoint H, including on shortened cells. -/
theorem recordCut_pathSup_moments (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (Q : ProbabilityMeasure (LimitPaths H ι))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun j =>
        recordCutPolygonPath M F n H (i j) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (p : ℕ) :
    let X := fun n ω => pathSup H (fun t j => fluctuation M F n ω t (recordCutCoord (i j)))
    let Y := fun n ω => pathSup H (fun t j =>
      polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))
    let Z := fun w : LimitPaths H ι => pathSup H (pathValue w)
    Integrable (fun w => Z w ^ p) Q.toMeasure ∧
      Tendsto (fun n => ∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ w, Z w ^ p ∂Q.toMeasure)) ∧
      Tendsto (fun n => ∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) atTop
        (𝓝 (∫ w, Z w ^ p ∂Q.toMeasure)) := by
  intro X Y Z
  have hY : TendstoInDistribution Y atTop Z (runLaw M.toSamplerData) Q.toMeasure := by
    apply (hQ.continuous_comp continuous_norm).congr
    · exact fun n => ae_of_all _ fun ω => ContinuousMap.norm_eq_iSup_norm
        (ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω))
    · refine ae_of_all _ fun w => ?_
      change ‖w‖ = pathSup H (pathValue w)
      rw [ContinuousMap.norm_eq_iSup_norm,pathSup]
      exact iSup_congr fun t => by simp [pathValue,t.2]
  obtain ⟨hm,hi,ht⟩ := recordCut_pathSup_projected_polygon_error M F hH i
  have hX : TendstoInDistribution X atTop Z (runLaw M.toSamplerData) Q.toMeasure :=
    perturbation_of_row_L2 hY (measurable_recordCut_raw_pathSup M F hH i)
      (measurable_recordCut_projected_polygon_pathSup M F H i) hm hi ht
      (recordCut_sup_error_le M F i)
  obtain ⟨B,hB⟩ := recordCut_pathSup_integral_pow M F hH i (p*2)
  have hp : Continuous (fun x : ℝ => x ^ p) := continuous_id.pow p
  have hr := integral_tendsto_of_dist_and_row_sq_bound (hX.continuous_comp hp)
    (B := B) (fun n => by simpa only [Function.comp_apply, ← pow_mul] using (hB n).1)
  have hs := integral_tendsto_of_dist_and_row_sq_bound (hY.continuous_comp hp)
    (B := B) (fun n => by simpa only [Function.comp_apply, ← pow_mul] using (hB n).2)
  exact ⟨hr.1,hr.2,hs.2⟩

end NestedSampling
