module

public import HigherCoordinateMoments
public import FixedRecordPathTightness
public import PolygonTimeModulus

/-! # Strict time modulus on a finite fixed grid (G5.25, G5.28–29) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace NestedSampling
variable {H : ℝ} {d : ℕ}

theorem continuousPath_bounded (f : C(ClockInterval H, ℝ)) : ∃ B : ℝ, ∀ t, |f t| ≤ B :=
  ⟨‖f‖, fun t => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t⟩

/-- The supremum over the strict time pairs is Borel on continuous paths. -/
theorem continuous_timeModulus (δ : ℝ) :
    Continuous (fun f : C(ClockInterval H, ℝ) => timeModulus f δ) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_le_add_mul
  intro f g
  have hn := timeModulus_nonneg (continuousPath_bounded g) δ
  refine timeModulus_le (by positivity) ?_
  intro s t hst
  norm_num only [NNReal.coe_ofNat]
  exact (dist_triangle4_right _ _ (g s) (g t)).trans (by
    linarith [ContinuousMap.dist_apply_le_dist (f := f) (g := g) s,
      ContinuousMap.dist_apply_le_dist (f := f) (g := g) t,
      dist_le_timeModulus (continuousPath_bounded g) hst])

theorem compact_timeModulus {K : Set C(ClockInterval H, ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ f ∈ K, timeModulus f δ ≤ ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun x : K × ClockInterval H => x.1.val x.2) := by fun_prop
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with δ hδ
  intro f hf
  refine timeModulus_le hε.le fun s t hst =>
    (hu (a := (⟨f,hf⟩,s)) (b := (⟨f,hf⟩,t)) ?_).le
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hr) (hst.trans hδ)

private theorem lpNorm_indicator_two_le_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {S : Set Ω} (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    (hμ : μ S ≤ ENNReal.ofReal (r^4)) :
    lpNorm (S.indicator Y) 2 μ ≤ lpNorm Y 4 μ * r := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 4)
    (hY.aestronglyMeasurable.restrict (s := S))
  rw [Measure.restrict_apply_univ, show 1 / (2:ℝ≥0∞).toReal - 1 / (4:ℝ≥0∞).toReal =
      ((4:ℕ):ℝ)⁻¹ by norm_num] at h
  have hh := h.trans (mul_le_mul_left (eLpNorm_restrict_le Y 4 μ S) _)
  rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hY.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ S))) hh).trans ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm]
  apply mul_le_mul_of_nonneg_left _ lpNorm_nonneg
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hm (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hr (by decide))


/-- G5.29 in norm form. Tightness gives a common radius on a compact set.
On its complement Hölder costs the fourth root of the exceptional probability. -/
theorem timeModulus_lpNorm_of_tight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → C(ClockInterval H, ℝ)) (hm : ∀ n, Measurable (X n))
    (ht : IsTightMeasureSet (range fun n => (μ n).map (X n)))
    {B : ℝ} (hB : 0 ≤ B)
    (h4 : ∀ n, MemLp (fun ω => ‖X n ω‖) 4 (μ n) ∧ lpNorm (fun ω => ‖X n ω‖) 4 (μ n) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      MemLp (fun ω => timeModulus (X n ω) δ) 2 (μ n) ∧
      lpNorm (fun ω => timeModulus (X n ω) δ) 2 (μ n) ≤ ε := by
  let r := (ε/2)/(2*B+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (r^4)) (by positivity)
  filter_upwards [compact_timeModulus hK (half_pos hε)] with δ hδ
  intro n
  let Y := fun ω => ‖X n ω‖
  let S := X n ⁻¹' Kᶜ
  have hs : MeasurableSet S := (hm n) hK.isClosed.measurableSet.compl
  have hμ : μ n S ≤ ENNReal.ofReal (r^4) := by
    rw [show μ n S = ((μ n).map (X n)) Kᶜ from
      (Measure.map_apply (hm n) hK.isClosed.measurableSet.compl).symm]
    exact hp _ (mem_range_self n)
  let C := fun _ : Ω n => ε/2
  have hC : MemLp C 2 (μ n) := memLp_const _
  have hI : MemLp (S.indicator Y) 2 (μ n) :=
    ((h4 n).1.indicator hs.nullMeasurableSet).mono_exponent (by norm_num)
  have hD := hC.add (hI.const_smul (2:ℝ))
  have hd (ω : Ω n) : ‖timeModulus (X n ω) δ‖ ≤ (C + (2:ℝ) • S.indicator Y) ω := by
    rw [Real.norm_of_nonneg (timeModulus_nonneg (continuousPath_bounded _) _),
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : X n ω ∈ K
    · rw [indicator_of_notMem (show ω ∉ S from not_not.mpr hk), mul_zero, add_zero]
      exact hδ _ hk
    rw [indicator_of_mem (show ω ∈ S from hk)]
    apply timeModulus_le (add_nonneg (half_pos hε).le (mul_nonneg (by norm_num) (norm_nonneg _)))
    intro s t _
    rw [Real.dist_eq]
    have hb (u) : |X n ω u| ≤ Y ω := (X n ω).norm_coe_le_norm u
    exact (abs_sub _ _).trans (by unfold Y at hb; linarith [hb s,hb t])
  refine ⟨hD.mono' ((continuous_timeModulus δ).measurable.comp (hm n)).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real hD hd).trans ((lpNorm_add_le hC (by norm_num)).trans ?_)⟩
  have hi := (lpNorm_indicator_two_le_four (h4 n).1 hs hr.le hμ).trans
    (mul_le_mul_of_nonneg_right (h4 n).2 hr.le)
  have hc : lpNorm C 2 (μ n) = ε/2 := by
    simp [C,hε.le]
  rw [hc, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have he : r * (2*B+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  change lpNorm (S.indicator Y) 2 (μ n) ≤ B*r at hi
  linarith


set_option maxHeartbeats 600000 in
/-- Fixed-test modulus for the actual interpolated record. Only a deterministic
bounded Borel test is needed, so this includes each fixed strict mass cut. -/
theorem fixedRecord_timeModulus_lpNorm (M : Model d) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      let Y := fun ω => timeModulus (fixedRecordPath M n hH hf bf ω) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨B,hB,h4⟩ := centeredRecord_sup_moment_order M 4 (by decide) hH
  have hb : 0 ≤ bf.choose := (abs_nonneg _).trans (bf.choose_spec 0)
  refine timeModulus_lpNorm_of_tight (runLaw M.toSamplerData) (fun n => fixedRecordPath M n hH hf bf) (fun n => measurable_fixedRecordPath M n hH hf bf)
    ?_ (mul_nonneg hB hb) ?_ hε
  · have ht := isTightMeasureSet_map_continuous_comp (runLaw M.toSamplerData) (fun n => measurable_fixedRecordSourceTuple M n hH hf bf)
      (isTightMeasureSet_fixedRecordSourceTuple M hH hf bf)
      (continuous_fst.comp continuous_snd : Continuous (fun x : FixedRecordSourceTuple H => x.2.1))
    exact ht
  intro n
  have he : (fun ω => ‖fixedRecordPath M n hH hf bf ω‖) =
      supError H (fun ω s => centeredRecord M n ω s f) := by
    funext ω
    simp only [ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs]
    rfl
  rw [he]
  simpa using h4 n f hf _ bf.choose_spec

/-- The last summand in G5.28 tends to zero in L² uniformly over rows.
The finite grid is fixed before taking the time radius to zero. -/
theorem fixedGrid_timeModulus_lpNorm (M : Model d) (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      let Y := fun ω => ⨆ i, timeModulus (fixedRecordPath M n hH (hf i) (bf i) ω) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [eventually_all.mpr (fun i =>
    fixedRecord_timeModulus_lpNorm M hH (hf i) (bf i) (div_pos hε hc))] with δ hδ
  intro n Y
  let Z (i : ι) := fun ω => timeModulus (fixedRecordPath M n hH (hf i) (bf i) ω) δ
  have hm : Measurable Y := Measurable.iSup fun i =>
    (continuous_timeModulus δ).measurable.comp (measurable_fixedRecordPath M n hH (hf i) (bf i))
  have hn (i ω) : 0 ≤ Z i ω := timeModulus_nonneg (continuousPath_bounded _) _
  have hd (ω) : ‖Y ω‖ ≤ (∑ i, Z i) ω := by
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun i => hn i ω),Finset.sum_apply]
    exact ciSup_le fun i => Finset.single_le_sum (f := fun i => Z i ω)
      (fun j _ => hn j ω) (Finset.mem_univ i)
  have hsum : MemLp (∑ i, Z i) 2 (runLaw M.toSamplerData n) := by
    simpa only [← Finset.sum_apply] using
      memLp_finsetSum Finset.univ (f := Z) (fun i _ => (hδ i n).1)
  refine ⟨hsum.mono' hm.aestronglyMeasurable (ae_of_all _ hd), (lpNorm_mono_real hsum hd).trans ?_⟩
  refine (lpNorm_sum_le (f := Z) (fun i _ => (hδ i n).1) (by norm_num)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => (hδ i n).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

end NestedSampling


