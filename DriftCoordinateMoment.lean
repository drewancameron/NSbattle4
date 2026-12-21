module

public import RecordCoordinateMoment
public import BorelBirthBracket

/-! # G3.44 drift supremum and G4.58 residual integrand on the physical rows -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

private theorem measurable_prediction_at_event (M : Model d) (n j : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω : Noise M.toSamplerData n => survivorBirthMean M.toSamplerData
      (live M.toSamplerData n ω j) (ω.2 j).1 f) :=
  measurable_survivorBirthMean_param _ (measurable_live _ n j)
    (((measurable_pi_apply j).comp measurable_snd).fst) (f := fun _ => f) (hf.comp measurable_snd)

/-- The time supremum of the drift uses only a finite vector of actual survivor
predictions. In that vector each fixed-time absolute drift is continuous, so their
bounded supremum is lower semicontinuous. This includes the assigned grid endpoint. -/
theorem measurable_sup_recordPredictiveDrift (M : Model d) (n : ℕ) {H : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Measurable (supError H (fun ω s => recordPredictiveDrift M H n ω s f)) := by
  let D := M.toSamplerData
  let N := population n
  let J := ⌈N*H⌉₊
  let i (s : ClockInterval H) : Fin (J+1) := ⟨completed n s,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left s.2.2
      (show 0 ≤ N by dsimp [N,population]; positivity))))⟩
  let p (ω : Noise D n) (k : Fin (J+1)) := survivorBirthMean D (live D n ω k) (ω.2 k).1 f
  let d (s : ClockInterval H) (y : Fin (J+1) → ℝ) := if (s:ℝ) = H ∧ N*H = completed n H then 0
    else |Real.sqrt N * (y (i s) - fluidLiveMean M s f)|
  have hcont (s : ClockInterval H) : Continuous (d s) := by
    dsimp only [d]
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul ((continuous_apply _).sub continuous_const)).abs
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f := fun s => |fluidLiveMean M s f|)
    ((continuous_fluidLiveMean_borel M hf hC).abs.continuousOn (s := Icc 0 H))
  have hbound (y : Fin (J+1) → ℝ) : BddAbove (range fun s : ClockInterval H => d s y) := by
    refine ⟨Real.sqrt N*(‖y‖+|B|),forall_mem_range.mpr fun s => ?_⟩
    dsimp only [d]
    split_ifs
    · positivity
    · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (norm_le_pi_norm y _) ((hB (mem_image_of_mem _ s.2)).trans (le_abs_self B)))
  have hsup := (lowerSemicontinuous_ciSup hbound (fun s => (hcont s).lowerSemicontinuous)).measurable
  have hp : Measurable p := Measurable.of_eval (fun k => measurable_prediction_at_event M n k hf)
  have he (ω : Noise D n) (s : ClockInterval H) : |recordPredictiveDrift M H n ω s f| = d s (p ω) := by
    simp only [d,p,i,recordPredictiveDrift,N,D]; split_ifs <;> simp
  change Measurable (fun ω => ⨆ s : ClockInterval H, |recordPredictiveDrift M H n ω s f|)
  simp_rw [he]
  exact hsup.comp hp

theorem recordPredictiveDrift_const_mul (M : Model d) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) (c : ℝ) :
    recordPredictiveDrift M H n ω t (fun x => c*f x) = c*recordPredictiveDrift M H n ω t f := by
  simp only [recordPredictiveDrift]
  split_ifs
  · simp
  · simp only [survivorBirthMean,walkTest,integral_const_mul,← Finset.mul_sum,
      fluidLiveMean_eq_setIntegral]
    ring

/-- A row-uniform G3.44 constant from the actual depth-one mixed word estimate. -/
def driftCoordinateMomentBound (M : Model d) (H : ℝ) : ℝ :=
  wordOrbitDriftCoefficient H * wordRecordMomentBound M H 2 1 +
  (historicalBinMomentBound M H 2 + 3/Real.sqrt 2)

private theorem unit_drift_sup_moment (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ 1) :
    let X := supError H (fun ω s => recordPredictiveDrift M H n ω s f)
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ driftCoordinateMomentBound M H := by
  intro X
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hm (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have hb (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hB]
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ s : ClockInterval H, wordOrbitRecord M F 1 n ω s
  let A := fun ω => Real.sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
  let c := 3/Real.sqrt N
  let b := wordOrbitDriftCoefficient H
  let P := b • U + (A + fun _ => c)
  have hU := wordOrbitRecord_uniform M hm hb 0 (by simp [F]) 1 n hH
  have hA : MemLp A 2 μ := by
    simpa using (lpNorm_scaled_historicalAtomMaximum_le_bins M n 2 (by decide) hH).1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : (2:ℝ) ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : c ≤ 3/Real.sqrt 2 := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hN)
  have hbn : 0 ≤ b := by dsimp [b,wordOrbitDriftCoefficient]; positivity
  have hsum : MemLp P 2 μ := (hU.1.const_smul b).add (hA.add (memLp_const c))
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hx (ω) : |X ω| ≤ P ω := by
    have hX0 : 0 ≤ X ω := Real.iSup_nonneg (fun _ : ClockInterval H => abs_nonneg _)
    rw [abs_of_nonneg hX0]
    apply ciSup_le
    intro s
    let z : WordOrbitIndex 2 0 := ⟨1,[],le_rfl⟩
    have hD := abs_recordPredictiveDrift_wordOrbit_le M hm hb 0 (by simp [F]) z ω s.2
    have he : wordOrbitTest M F z = f := by simp [wordOrbitTest,wordTest,z,F]
    rw [he] at hD
    have hu : wordOrbitRecord M F 1 n ω s ≤ U ω := le_ciSup (f := fun s : ClockInterval H => wordOrbitRecord M F 1 n ω s)
      ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hm hb 1 n ω s.2).2⟩ s
    exact hD.trans (add_le_add (mul_le_mul_of_nonneg_left hu hbn) le_rfl)
  refine ⟨hsum.mono' (measurable_sup_recordPredictiveDrift M n hf hB).aestronglyMeasurable (ae_of_all _ hx),
    (lpNorm_mono_real hsum hx).trans ?_⟩
  have hrest := (lpNorm_add_le (g := fun _ => c) hA (by norm_num)).trans (add_le_add
    (lpNorm_scaled_historicalAtomMaximum_uniform_bins M n 2 (by decide) hH) (by simpa [Real.norm_eq_abs,abs_of_nonneg hc] using hsmall))
  have hmain : lpNorm (b • U) 2 μ ≤ b*wordRecordMomentBound M H 2 1 := by
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hbn]
    exact mul_le_mul_of_nonneg_left hU.2 hbn
  exact (lpNorm_add_le (hU.1.const_smul b) (by norm_num)).trans (add_le_add hmain hrest)

/-- G3.44 for a single deterministic bounded Borel test. The supremum includes
the prescribed drift at the final time and every partial event cell. -/
theorem recordPredictiveDrift_sup_moment (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    let X := supError H (fun ω s => recordPredictiveDrift M H n ω s f)
    MemLp X 2 (runLaw M.toSamplerData n) ∧
      lpNorm X 2 (runLaw M.toSamplerData n) ≤ driftCoordinateMomentBound M H*C := by
  intro X
  let g := fun x => f x / C
  have hc := (abs_nonneg _).trans (hC 0)
  have bg (x) : |g x| ≤ 1 := by
    rcases hc.eq_or_lt with rfl | hc
    · simp [g]
    · simp [g,abs_div,abs_of_pos hc,(div_le_one hc).2 (hC x)]
  have he (x) : C*g x = f x := by
    rcases hc.eq_or_lt with rfl | hc
    · simpa using (abs_nonpos_iff.mp (hC x)).symm
    · change C*(f x / C) = f x
      field_simp [hc.ne']
  let Y := supError H (fun ω s => recordPredictiveDrift M H n ω s g)
  have hXY : X = C • Y := by
    funext ω
    change (⨆ s : ClockInterval H, |recordPredictiveDrift M H n ω s f|) =
      C*(⨆ s : ClockInterval H, |recordPredictiveDrift M H n ω s g|)
    rw [Real.mul_iSup_of_nonneg hc]
    apply iSup_congr
    intro s
    have h := recordPredictiveDrift_const_mul M H n ω s g C
    simp_rw [he] at h
    rw [h,abs_mul,abs_of_nonneg hc]
  obtain ⟨hm,hb⟩ := unit_drift_sup_moment M n hH (hf.div_const C) bg
  rw [hXY]
  refine ⟨hm.const_smul C,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left hb hc

/-- Every physical-time drift value is bounded by the actual time supremum, with
the same endpoint convention. -/
theorem le_sup_recordPredictiveDrift (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    |recordPredictiveDrift M H n ω t f| ≤ supError H (fun ω s => recordPredictiveDrift M H n ω s f) ω := by
  apply le_ciSup (f := fun s : ClockInterval H => |recordPredictiveDrift M H n ω s f|) _ (⟨t,ht⟩ : ClockInterval H)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f := fun s => |fluidLiveMean M s f|)
    ((continuous_fluidLiveMean_borel M hf hC).abs.continuousOn (s := Icc 0 H))
  have hc := (abs_nonneg _).trans (hC 0)
  refine ⟨Real.sqrt (population n)*(C+|B|),forall_mem_range.mpr fun s => ?_⟩
  rw [recordPredictiveDrift]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (abs_survivorBirthMean_le M.toSamplerData _ _ _ hC) ((hB (mem_image_of_mem _ s.2)).trans (le_abs_self B)))) (Real.sqrt_nonneg _)

theorem measurable_recordPredictiveDrift (M : Model d) (n : ℕ) (H t : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) : Measurable (fun ω => recordPredictiveDrift M H n ω t f) := by
  unfold recordPredictiveDrift
  split_ifs
  · exact measurable_const
  · exact ((measurable_prediction_at_event M n _ hf).sub_const _).const_mul _

/-- The G3.44 estimate specializes to every fixed time, even a grid endpoint. -/
theorem recordPredictiveDrift_moment (M : Model d) (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => recordPredictiveDrift M H n ω t f) 2 (runLaw M.toSamplerData n) ∧
    lpNorm (fun ω => recordPredictiveDrift M H n ω t f) 2 (runLaw M.toSamplerData n) ≤
      driftCoordinateMomentBound M H*C := by
  obtain ⟨hm,hbound⟩ := recordPredictiveDrift_sup_moment M n (ht.1.trans ht.2) hf hC
  have h := fun ω => le_sup_recordPredictiveDrift M n ω ht hf hC
  exact ⟨hm.mono' (measurable_recordPredictiveDrift M n H t hf).aestronglyMeasurable (ae_of_all _ h),
    (lpNorm_mono_real hm h).trans hbound⟩

/-- G4.58 for the actual drift residual integrand on all of [0,H]. At zero the
physical generator vanishes and requires no trace evaluation on the unit shell. -/
theorem driftGeneratorResidual_moment (M : Model d) (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    let X := fun ω => recordPredictiveDrift M H n ω t f - centeredRecord M n ω t (backwardGenerator M t f)
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
      (driftCoordinateMomentBound M H + 2*wordRecordMomentBound M H 2 0)*C := by
  intro X
  let g := backwardGenerator M t f
  let μ := runLaw M.toSamplerData n
  have hg : Measurable g := by
    by_cases h : t = 0
    · simp [g,backwardGenerator,h,measurable_const]
    · simp only [g,backwardGenerator,h,ite_false]
      exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        ((measurable_iterate_attemptTest M (r t) M.T hf).sub_const _) measurable_const
  have bg (x : Point d) : |g x| ≤ 2*C := by
    rcases ht.1.eq_or_lt with h | h
    · have hc := (abs_nonneg _).trans (hC x)
      simp [g,backwardGenerator,h.symm,hc]
    · have hr : r t ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)⟩
      exact abs_backwardGenerator_le M t hC (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hC) x
  obtain ⟨hdm,hd⟩ := recordPredictiveDrift_moment M n ht hf hC
  have hXi : MemLp (fun ω => centeredRecord M n ω t g) 2 μ := .of_bound
    (((measurable_recordAt M n t hg).sub_const _).const_mul _).aestronglyMeasurable _
    (ae_of_all _ fun ω => abs_centeredRecord_le M n ω ht.1 hg bg)
  have hbound := recordCoordinateBound_of_model M (ht.1.trans ht.2) n t ht g hg _ bg
  exact ⟨hdm.sub hXi,(lpNorm_sub_le hdm (by norm_num)).trans ((add_le_add hd hbound).trans_eq (by ring))⟩

end NestedSampling
