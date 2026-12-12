module

public import LiveCompanionRegularity
public import RecordCutSupBounds

/-! # The live projection on continuous record and moving-cut paths (G5.42) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ} {ι : Type*}

/-- Anchoring the constant cut at zero extends the challenge correction to every
continuous input. On the physical paths that coordinate starts at zero. -/
def liveProjectionPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (idx : Fin l → ι) (w : LimitPaths H ι) : LimitPaths H (Fin l) where
  toFun t i := w t (idx i) - liveTraceCoeff M (F.base i) t *
    (w t (idx F.oneIndex) - w ⟨0,le_rfl,hH⟩ (idx F.oneIndex))
  continuous_toFun := by
    apply continuous_pi
    intro i
    let t₀ : ClockInterval H := ⟨0,le_rfl,hH⟩
    let c (t : ClockInterval H) := liveTraceCoeff M (F.base i) t
    let g (t : ClockInterval H) := w t (idx F.oneIndex)
    have hg : Continuous g := (continuous_apply _).comp w.continuous
    apply Continuous.sub ((continuous_apply _).comp w.continuous)
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto (fun s => c s * (g s - g t₀)) (𝓝 t) (𝓝 (c t * (g t - g t₀)))
    obtain ⟨B,hB⟩ := F.bounded_base i
    rcases t.2.1.eq_or_lt with ht | ht
    · have he : t = t₀ := Subtype.ext ht.symm
      subst t
      rw [sub_self,mul_zero]
      exact bdd_le_mul_tendsto_zero' B (Eventually.of_forall fun s => abs_liveTraceCoeff_le M hB s)
        (by simpa only [sub_self] using (hg.continuousAt (x := t₀)).tendsto.sub_const (g t₀))
    · exact ((continuousAt_liveTraceCoeff M (F.continuous_base i) hB ht).comp
        continuous_subtype_val.continuousAt).tendsto.mul (hg.continuousAt.tendsto.sub_const _)

/-- On the zero-initial constant-cut subspace this is G5.42, including its value at zero. -/
theorem liveProjectionPath_apply (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (idx : Fin l → ι) (w : LimitPaths H ι)
    (h₀ : w ⟨0,le_rfl,hH⟩ (idx F.oneIndex) = 0) (t : ClockInterval H) (i : Fin l) :
    liveProjectionPath M F hH idx w t i =
      w t (idx i) - liveTraceCoeff M (F.base i) t * w t (idx F.oneIndex) := by
  simp [liveProjectionPath,h₀]

private theorem abs_traceCorrection_sub_le {z w c u v B D E : ℝ}
    (hc : |c| ≤ B) (hz : |z-w| ≤ D) (hu : |u-v| ≤ E) :
    |(z-c*u)-(w-c*v)| ≤ D+B*E := by
  rw [show z-c*u-(w-c*v) = (z-w) - c*(u-v) by ring]
  exact (abs_sub ..).trans (add_le_add hz (by
    rw [abs_mul]; exact mul_le_mul hc hu (abs_nonneg _) ((abs_nonneg _).trans hc)))

/-- The unanchored G5.42 bound on the closed input subspace. -/
theorem liveProjectionPath_dist_le_of_initial [Fintype ι] (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (idx : Fin l → ι) (w v : LimitPaths H ι) (i : Fin l)
    {B : ℝ} (hb : ∀ x, |F.base i x| ≤ B)
    (hz : w ⟨0,le_rfl,hH⟩ (idx F.oneIndex) = v ⟨0,le_rfl,hH⟩ (idx F.oneIndex))
    (t : ClockInterval H) :
    dist (liveProjectionPath M F hH idx w t i) (liveProjectionPath M F hH idx v t i) ≤
      dist w v + B * dist w v := by
  have he (j : Fin l) : |w t (idx j) - v t (idx j)| ≤ dist w v :=
    (dist_le_pi_dist (w t) (v t) _).trans (ContinuousMap.dist_apply_le_dist _)
  rw [Real.dist_eq]
  apply abs_traceCorrection_sub_le (abs_liveTraceCoeff_le M hb t) (he i)
  simpa only [hz,sub_sub_sub_cancel_right] using he F.oneIndex

/-- Global Lipschitz control for each output coordinate, including arbitrary
initial values of the input constant cut. -/
theorem liveProjectionPath_dist_le [Fintype ι] (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (idx : Fin l → ι) (w v : LimitPaths H ι) (i : Fin l)
    {B : ℝ} (hb : ∀ x, |F.base i x| ≤ B) (t : ClockInterval H) :
    dist (liveProjectionPath M F hH idx w t i) (liveProjectionPath M F hH idx v t i) ≤
      (1+2*B) * dist w v := by
  have he (s : ClockInterval H) (j : Fin l) : |w s (idx j) - v s (idx j)| ≤ dist w v :=
    (dist_le_pi_dist (w s) (v s) _).trans (ContinuousMap.dist_apply_le_dist _)
  let t₀ : ClockInterval H := ⟨0,le_rfl,hH⟩
  let c := liveTraceCoeff M (F.base i) t
  change |(w t (idx i) - c * (w t (idx F.oneIndex) - w t₀ (idx F.oneIndex))) -
    (v t (idx i) - c * (v t (idx F.oneIndex) - v t₀ (idx F.oneIndex)))| ≤ _
  rw [show (w t (idx i) - c * (w t (idx F.oneIndex) - w t₀ (idx F.oneIndex))) -
    (v t (idx i) - c * (v t (idx F.oneIndex) - v t₀ (idx F.oneIndex))) =
    (w t (idx i) - v t (idx i)) - c * ((w t (idx F.oneIndex) - v t (idx F.oneIndex)) -
      (w t₀ (idx F.oneIndex) - v t₀ (idx F.oneIndex))) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  apply (add_le_add (he t i) (mul_le_mul (abs_liveTraceCoeff_le M hb t)
    ((abs_sub ..).trans (add_le_add (he t F.oneIndex) (he t₀ F.oneIndex))) (abs_nonneg _)
      ((abs_nonneg _).trans (hb 0)))).trans_eq
  ring

/-- The vector projection is Lipschitz in the uniform path metric. -/
theorem lipschitz_liveProjectionPath [Fintype ι] (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (idx : Fin l → ι) : ∃ K, LipschitzWith K (liveProjectionPath M F hH idx) := by
  choose B hB using F.bounded_base
  have hp (i) : 0 ≤ B i := (abs_nonneg _).trans (hB i 0)
  let K := 1 + 2 * ∑ i, B i
  have hK : 0 ≤ K := add_nonneg zero_le_one (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hp i))
  refine ⟨⟨K,hK⟩, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
  apply (ContinuousMap.dist_le (mul_nonneg hK dist_nonneg)).mpr
  intro t
  apply (dist_pi_le_iff (mul_nonneg hK dist_nonneg)).mpr
  intro i
  have hi := Finset.single_le_sum (f := B) (fun j _ => hp j) (Finset.mem_univ i)
  exact (liveProjectionPath_dist_le M F hH idx w v i (hB i) t).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) dist_nonneg)

/-- Continuous mapping theorem input for all selected live coordinates on the
same record and cut path. -/
theorem continuous_liveProjectionPath [Fintype ι] (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (idx : Fin l → ι) : Continuous (liveProjectionPath M F hH idx) :=
  (lipschitz_liveProjectionPath M F hH idx).choose_spec.continuous

/-- The G5.42 projection of the challenge cut polygons, on the original particle row. -/
def projectedLivePolygonPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) : LimitPaths H (Fin l) :=
  liveProjectionPath M F hH id (ContinuousMap.pi fun j => recordCutPolygonPath M F n H (.inr j) ω)

private theorem projectedLivePolygonPath_apply (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) (i : Fin l) :
    projectedLivePolygonPath M F hH n ω t i =
      polygon H (n+2) (fluctuation M F n ω) t (.cut i) - liveTraceCoeff M (F.base i) t *
        polygon H (n+2) (fluctuation M F n ω) t (.cut F.oneIndex) := by
  apply liveProjectionPath_apply
  change polygon H (n+2) (fluctuation M F n ω) 0 (.cut F.oneIndex) = 0
  by_cases h : H = 0 <;> simp [polygon,h,Ne.symm,fluctuation_cut_one_zero]

/-- Original-row comparison of each raw live coordinate with the continuous
projection of the cut polygons. The envelope holds also at the assigned terminal value. -/
theorem liveProjection_raw_error_of_companion (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin l) (hlive : VanishesInL2 M H (fun n ω t =>
      fluctuation M F n ω t (.live i) - correctedCut M F n ω t i)) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H), |fluctuation M F n ω t (.live i) -
        projectedLivePolygonPath M F hH n ω t i| ≤ E n ω := by
  obtain ⟨B,hB⟩ := F.bounded_base i
  have hb := (abs_nonneg _).trans (hB 0)
  let K := 1+B
  have hk : 0 ≤ K := add_nonneg zero_le_one hb
  let μ := runLaw M.toSamplerData
  let A (n : ℕ) := supError H (fun ω t => fluctuation M F n ω t (.live i) - correctedCut M F n ω t i)
  let U n := fun ω => pathSup H (fun t (j : Fin l) => fluctuation M F n ω t (.cut j) -
    polygon H (n+2) (fluctuation M F n ω) t (.cut j))
  obtain ⟨hUm,hU,hUl⟩ := recordCut_pathSup_projected_polygon_error M F hH (fun j : Fin l => .inr j)
  have hAm n := measurable_sup_live_companion M F n hH i
  have hAi n : MemLp (A n) 2 (μ n) :=
    (memLp_two_iff_integrable_sq (hAm n).aestronglyMeasurable).mpr (hlive.1 n)
  have he n : errorNorm (μ n) H 2 (fun ω t =>
      fluctuation M F n ω t (.live i) - correctedCut M F n ω t i) = lpNorm (A n) 2 (μ n) := by
    rw [errorNorm, ← lpNorm_two_sq_eq_integral_sq _ (hAm n),pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  have hAl : Tendsto (fun n => lpNorm (A n) 2 (μ n)) atTop (𝓝 0) := by
    simpa only [← he] using hlive.2
  have hUl' : Tendsto (fun n => lpNorm (U n) 2 (μ n)) atTop (𝓝 0) := hUl
  refine ⟨fun n => A n + K • U n,fun n => (hAm n).add ((hUm n).const_mul K),
    fun n => (hAi n).add ((hU n).const_smul K),?_,?_⟩
  · have h := hAl.add (hUl'.const_mul K)
    simp only [mul_zero,add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => lpNorm_nonneg)
    intro n
    apply (lpNorm_add_le (hAi n) (by norm_num)).trans_eq
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hk]
  · intro n ω t
    have hA : |fluctuation M F n ω t (.live i) - correctedCut M F n ω t i| ≤ A n ω := by
      obtain ⟨C,hC⟩ := live_companion_row_bound M F n H i
      exact le_ciSup (f := fun s : ClockInterval H =>
        |fluctuation M F n ω s (.live i) - correctedCut M F n ω s i|)
        ⟨C,forall_mem_range.mpr (hC ω)⟩ t
    have hcut (j : Fin l) : |fluctuation M F n ω t (.cut j) -
        polygon H (n+2) (fluctuation M F n ω) t (.cut j)| ≤ U n ω :=
      (norm_le_pi_norm (fun k : Fin l => fluctuation M F n ω t (.cut k) -
        polygon H (n+2) (fluctuation M F n ω) t (.cut k)) j).trans
        (le_ciSup (recordCut_projected_error_bddAbove M F H (fun k : Fin l => .inr k) n ω) t)
    apply (abs_sub_le _ (correctedCut M F n ω t i) _).trans (add_le_add hA ?_)
    rw [correctedCut_eq_liveTraceCoeff M F n ω t.2.1,projectedLivePolygonPath_apply]
    exact (abs_traceCorrection_sub_le (abs_liveTraceCoeff_le M hB t) (hcut i) (hcut F.oneIndex)).trans_eq
      (show _ = K * U n ω by dsimp [K]; ring)

/-- A common measurable envelope for the entire live vector, jointly with
any finite input list containing its cuts. The list may also carry repeated
record and cut slots for the joint path theorem. -/
theorem liveProjection_raw_vector_error_of_companion [Fintype ι] (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (i : ι → Fin m ⊕ Fin l) (idx : Fin l → ι) (hidx : ∀ j, i (idx j) = .inr j)
    (hlive : ∀ j, VanishesInL2 M H (fun n ω t =>
      fluctuation M F n ω t (.live j) - correctedCut M F n ω t j)) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H), ‖(fun j => fluctuation M F n ω t (.live j)) -
        liveProjectionPath M F hH idx (ContinuousMap.pi
          (fun k => recordCutPolygonPath M F n H (i k) ω)) t‖ ≤ E n ω := by
  choose E hm hi hl he using fun j => liveProjection_raw_error_of_companion M F hH j (hlive j)
  let μ := runLaw M.toSamplerData
  have ht : Tendsto (fun n => ∑ j, lpNorm (E j n) 2 (μ n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hl j)
  refine ⟨fun n => ∑ j, E j n, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [← Finset.sum_apply] using Finset.measurable_sum Finset.univ (fun j _ => hm j n)
  · intro n
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := fun j => E j n)
      (fun j _ => hi j n)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_sum_le (fun j _ => hi j n) (by norm_num))
  · intro n ω t
    have hnon j : 0 ≤ E j n ω := (abs_nonneg _).trans (he j n ω t)
    change _ ≤ (∑ j, E j n) ω
    rw [Finset.sum_apply]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => hnon j)).mpr
    intro j
    have hx : liveProjectionPath M F hH idx (ContinuousMap.pi
          (fun k => recordCutPolygonPath M F n H (i k) ω)) t j =
        projectedLivePolygonPath M F hH n ω t j := by
      simp only [projectedLivePolygonPath,liveProjectionPath,ContinuousMap.pi,
        ContinuousMap.coe_mk, id_eq,hidx]
    rw [Pi.sub_apply,hx]
    exact (he j n ω t).trans (Finset.single_le_sum (f := fun j => E j n ω)
      (fun j _ => hnon j) (Finset.mem_univ j))

end NestedSampling
