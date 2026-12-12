module

public import RecordCutPolygonError
public import HigherCoordinateMoments

/-! # Path supremum bounds for the finite record and moving-cut vector in G5.19 and G5.65 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ} {ι : Type*} [Fintype ι]

theorem recordCut_raw_bddAbove (M : Model d) (F : Tests M m l) (H : ℝ)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H =>
      ‖fun j => fluctuation M F n ω t (recordCutCoord (i j))‖) := by
  choose B hB using fun j => recordCut_raw_bound M F n H (i j)
  have h0 : 0 ≤ ∑ j, |B j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_,forall_mem_range.mpr fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_⟩
  exact ((hB j ω t).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem recordCut_projected_error_bddAbove (M : Model d) (F : Tests M m l) (H : ℝ)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H =>
      ‖(fun j => fluctuation M F n ω t (recordCutCoord (i j))) -
        (fun j => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))‖) := by
  let P := ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω)
  obtain ⟨B,hB⟩ := recordCut_raw_bddAbove M F H i n ω
  refine ⟨B + ‖P‖,forall_mem_range.mpr fun t => (norm_sub_le _ _).trans ?_⟩
  exact add_le_add (hB (mem_range_self t)) (P.norm_coe_le_norm t)

theorem measurable_recordCut_raw_pathSup (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (n : ℕ) :
    Measurable (fun ω => pathSup H (fun t j => fluctuation M F n ω t (recordCutCoord (i j)))) := by
  let e := fun ω t => ‖fun j => fluctuation M F n ω t (recordCutCoord (i j))‖
  have he : (fun ω => pathSup H (fun t j => fluctuation M F n ω t (recordCutCoord (i j)))) =
      supError H e := by
    funext ω
    simp only [supError,e,abs_norm,pathSup]
  rw [he]
  apply measurable_supError_of_right hH
  · exact fun t _ => (Measurable.of_eval (fun j => measurable_recordCutValue M F n t (i j))).norm
  · exact fun ω t ht => (continuousWithinAt_pi.mpr
      (fun j => continuousWithinAt_recordCutValue M F n ω (i j) t ht.1)).norm
  · intro ω
    obtain ⟨B,hB⟩ := recordCut_raw_bddAbove M F H i n ω
    exact ⟨B,fun t ht => (abs_norm _).le.trans (hB (mem_range_self (⟨t,ht⟩ : ClockInterval H)))⟩

theorem measurable_recordCut_projected_polygon_pathSup (M : Model d) (F : Tests M m l)
    (H : ℝ) (i : ι → Fin m ⊕ Fin l) (n : ℕ) :
    Measurable (fun ω => pathSup H (fun t j =>
      polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))) := by
  let P := fun ω => ContinuousMap.pi (fun j => recordCutPolygonPath M F n H (i j) ω)
  have hm : Measurable P := ContinuousMap.measurable_iff_eval.mpr fun t =>
    Measurable.of_eval fun j => ContinuousMap.measurable_iff_eval.mp
      (measurable_recordCutPolygonPath M F n H (i j)) t
  have h (ω) : pathSup H (fun t j => polygon H (n+2) (fluctuation M F n ω) t
      (recordCutCoord (i j))) = ‖P ω‖ := (ContinuousMap.norm_eq_iSup_norm (P ω)).symm
  simp_rw [h]
  exact hm.norm

/-- G5.19. The moving leaf is tested at a member of the entire depth-one
orbit, so a single envelope works at every time on the same run. -/
theorem recordCut_sup_moment_order (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin m ⊕ Fin l) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => fluctuation M F n ω t (recordCutCoord i))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  have hm (n) : Measurable (supError H (fun ω t => fluctuation M F n ω t (recordCutCoord i))) :=
    measurable_supError_of_right hH (fun t _ => measurable_recordCutValue M F n t i)
      (fun ω t ht => continuousWithinAt_recordCutValue M F n ω i t ht.1)
      (fun ω => ⟨_,fun t ht => (recordCut_raw_bound M F n H i).choose_spec ω ⟨t,ht⟩⟩)
  cases i with
  | inl j =>
    obtain ⟨hf,B,hb⟩ := physicalWordSpan_measurable_bound M
      (fun i => (F.continuous_base i).measurable) F.bounded_base (F.record_span j)
    obtain ⟨C,_,hc⟩ := centeredRecord_sup_moment_order M p hp hH
    simp_rw [fluctuation_recordCut_eq_centeredRecord]
    exact ⟨C*B,fun n => hc n _ hf B hb⟩
  | inr j =>
    obtain ⟨B,hb⟩ := F.bounded_base j
    let K := B+1
    have hK : 0 < K := by dsimp [K]; linarith [(abs_nonneg _).trans (hb 0)]
    let g := fun x => F.base j x / K
    have hg : Measurable g := (F.continuous_base j).measurable.div_const K
    have bg (x) : |g x| ≤ 1 := by
      rw [show g x = F.base j x / K from rfl,abs_div,abs_of_pos hK,div_le_iff₀ hK]
      dsimp [K]
      linarith [hb x]
    let G := fun _ : Fin 1 => g
    have hG (a) : Measurable (G a) := hg
    have bG (a x) : |G a x| ≤ 1 := bg x
    obtain ⟨C,_,hc⟩ := wordOrbitRecord_uniform_order_all (m := 1) M p hp hH
    refine ⟨K * (C * ((1:ℕ)+1:ℝ)^2), ?_⟩
    intro n X
    let Y := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M G 1 n ω t
    have hdom (ω) : ‖X ω‖ ≤ (K • Y) ω := by
      have h0 : 0 ≤ X ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
      rw [Real.norm_of_nonneg h0]
      let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
      apply ciSup_le
      intro t
      obtain ⟨hg',bg'⟩ := movingCut_test_bound M hg bg (r t)
      have he : cutTest M (r t) (F.base j) = fun x => K*cutTest M (r t) g x := by
        funext x
        by_cases h : M.mass x < r t
        · simp [cutTest,h,g,mul_div_cancel₀ _ hK.ne']
        · simp [cutTest,h]
      change |fluctuation M F n ω t (recordCutCoord (.inr j))| ≤ K * Y ω
      rw [fluctuation_recordCut_eq_centeredRecord,recordCutTest,he,
        centeredRecord_mul M n ω t.2.1 hg' bg',abs_mul,abs_of_pos hK]
      apply mul_le_mul_of_nonneg_left _ hK.le
      let a : Icc (0:ℝ) 1 := ⟨r t, (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩
      exact (le_wordOrbitRecord M hG bG ω t.2.1 (⟨0,[.cut a],le_rfl⟩ : WordOrbitIndex 1 1)).trans
        (le_ciSup (f := fun s : ClockInterval H => wordOrbitRecord M G 1 n ω s)
          ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hG bG 1 n ω s.2).2⟩ t)
    obtain ⟨hY,hn⟩ := hc G hG bG 1 n
    refine ⟨(hY.const_smul K).mono' (hm n).aestronglyMeasurable (ae_of_all _ hdom),
      (lpNorm_mono_real (hY.const_smul K) hdom).trans ?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hK]
    exact mul_le_mul_of_nonneg_left hn hK.le

/-- G5.65 in Lᵖ, allowing repeated coordinates and the empty vector.
The projection of the full polygon contracts the same supremum. -/
theorem recordCut_pathSup_moment_order (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (fun t j => fluctuation M F n ω t (recordCutCoord (i j)))
    let Y := fun n ω => pathSup H (fun t j =>
      polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C := by
  intro X Y
  choose B hB using fun j => recordCut_sup_moment_order M F hH (i j) p hp
  refine ⟨∑ j, B j, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun j => supError H (fun ω t => fluctuation M F n ω t (recordCutCoord (i j)))
  have hm (j) : MemLp (U j) p μ := (hB j n).1
  have hs : MemLp (∑ j, U j) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun j _ => hm j)
  have hx (ω) : ‖X n ω‖ ≤ (∑ j, U j) ω := by
    have hu (j) : 0 ≤ U j ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    have h0 : 0 ≤ ∑ j, U j ω := Finset.sum_nonneg fun j _ => hu j
    have hn : 0 ≤ X n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn, Finset.sum_apply]
    refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_) h0
    apply le_trans _ (Finset.single_le_sum (f := fun j => U j ω) (fun j _ => hu j) (Finset.mem_univ j))
    exact le_ciSup (f := fun s : ClockInterval H => |fluctuation M F n ω s (recordCutCoord (i j))|)
      ⟨_,forall_mem_range.mpr ((recordCut_raw_bound M F n H (i j)).choose_spec ω)⟩ t
  have hy (ω) : ‖Y n ω‖ ≤ (∑ j, U j) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    apply le_trans _ ((le_abs_self _).trans (hx ω))
    let W := fun t j => fluctuation M F n ω t (recordCutCoord (i j))
    have he : (fun t j => polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j))) =
        polygon H (n+2) W := by
      funext t j
      unfold polygon
      split_ifs <;> rfl
    unfold Y
    rw [he]
    exact pathSup_polygon_le (by omega) W (recordCut_raw_bddAbove M F H i n ω)
  have hb : lpNorm (∑ j, U j) p μ ≤ ∑ j, B j :=
    (lpNorm_sum_le (fun j _ => hm j) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun j _ => (hB j n).2)
  exact ⟨hs.mono' (measurable_recordCut_raw_pathSup M F hH i n).aestronglyMeasurable
      (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hb,
    hs.mono' (measurable_recordCut_projected_polygon_pathSup M F H i n).aestronglyMeasurable
      (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hb⟩

/-- Convert a nonnegative scalar's Lᵖ bound into its ordinary integral moment. -/
theorem integral_nonneg_pow_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 0 < p) (h0 : ∀ ω, 0 ≤ f ω)
    (hm : MemLp f p μ) {B : ℝ} (hn : lpNorm f p μ ≤ B) :
    Integrable (fun ω => f ω ^ p) μ ∧ (∫ ω, f ω ^ p ∂μ) ≤ B ^ p := by
  have he (ω) : ‖f ω‖ = f ω := Real.norm_of_nonneg (h0 ω)
  refine ⟨by simpa only [he] using hm.integrable_norm_pow hp.ne', ?_⟩
  have h := pow_le_pow_left₀ lpNorm_nonneg hn p
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hm.aestronglyMeasurable] at h
  simp only [he, ENNReal.toReal_natCast, Real.rpow_natCast] at h
  rwa [Real.rpow_inv_natCast_pow (integral_nonneg fun ω => pow_nonneg (h0 ω) p) hp.ne'] at h

/-- The finite-row and even-bound clauses of the challenge for the restricted
list, with the same constant for both paths and all integer powers allowed. -/
theorem recordCut_pathSup_integral_pow (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Fin m ⊕ Fin l) (p : ℕ) :
    let X := fun n ω => pathSup H (fun t j => fluctuation M F n ω t (recordCutCoord (i j)))
    let Y := fun n ω => pathSup H (fun t j =>
      polygon H (n+2) (fluctuation M F n ω) t (recordCutCoord (i j)))
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨C,hC⟩ := recordCut_pathSup_moment_order M F hH i p hp
  refine ⟨C ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hC n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

end NestedSampling
