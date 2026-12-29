module

public import ParticleAdaptiveMoment
public import RefreshDrift
import FluidTrim

/-! # G3.44 and G4.22 for the adaptive predictive drift

For any fixed deterministic bounded Borel test the time supremum is
measurable on the row law. The moment constants can be chosen uniformly
over these tests. The drift at a final grid endpoint is zero by convention. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

theorem measurable_predict (n j : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Measurable (S.predict n j f) :=
  (S.borelBirthLaw n j f hf ⟨_,hb⟩).1.mono
    ((deletionSigma_le_completed_succ M.toSamplerData n j).trans
      ((completedFiltration M.toSamplerData n).le _)) le_rfl

/-- The time supremum of the drift uses only a finite vector of actual survivor
predictions. In that vector each fixed-time absolute drift is continuous, so their
bounded supremum is lower semicontinuous. This includes the assigned grid endpoint. -/
theorem measurable_sup_recordPredictiveDrift (n : ℕ) {H : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Measurable (supError H (fun ω s => S.recordPredictiveDrift H n ω s f)) := by
  let D := M.toSamplerData
  let N := population n
  let J := ⌈N*H⌉₊
  let i (s : ClockInterval H) : Fin (J+1) := ⟨completed n s,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left s.2.2
      (show 0 ≤ N by dsimp [N,population]; positivity))))⟩
  let p (ω : Noise D n) (k : Fin (J+1)) := S.predict n k f ω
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
  have hp : Measurable p := Measurable.of_eval (fun k => S.measurable_predict n k hf hC)
  have he (ω : Noise D n) (s : ClockInterval H) : |S.recordPredictiveDrift H n ω s f| = d s (p ω) := by
    simp only [d,p,i,recordPredictiveDrift,N,D]; split_ifs <;> simp
  change Measurable (fun ω => ⨆ s : ClockInterval H, |S.recordPredictiveDrift H n ω s f|)
  simp_rw [he]
  exact hsup.comp hp

theorem recordPredictiveDrift_const_mul (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) (c : ℝ) :
    S.recordPredictiveDrift H n ω t (fun x => c*f x) = c*S.recordPredictiveDrift H n ω t f := by
  simp only [recordPredictiveDrift]
  split_ifs
  · simp
  · simp only [predict,survivorRefreshMean,refreshProduct_const_mul,integral_const_mul,← Finset.mul_sum,
      fluidLiveMean_eq_setIntegral]
    ring

/-- Every physical-time drift value is bounded by the actual time supremum, with
the same endpoint convention. -/
theorem le_sup_recordPredictiveDrift (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    |S.recordPredictiveDrift H n ω t f| ≤ supError H (fun ω s => S.recordPredictiveDrift H n ω s f) ω := by
  apply le_ciSup (f := fun s : ClockInterval H => |S.recordPredictiveDrift H n ω s f|) _ (⟨t,ht⟩ : ClockInterval H)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f := fun s => |fluidLiveMean M s f|)
    ((continuous_fluidLiveMean_borel M hf hC).abs.continuousOn (s := Icc 0 H))
  have hc := (abs_nonneg _).trans (hC 0)
  refine ⟨Real.sqrt (population n)*(C+|B|),forall_mem_range.mpr fun s => ?_⟩
  rw [recordPredictiveDrift]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (S.abs_predict_le _ _ hC ω) ((hB (mem_image_of_mem _ s.2)).trans (le_abs_self B)))) (Real.sqrt_nonneg _)

theorem measurable_recordPredictiveDrift (n : ℕ) (H t : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (fun ω => S.recordPredictiveDrift H n ω t f) := by
  unfold recordPredictiveDrift
  split_ifs
  · exact measurable_const
  · exact ((S.measurable_predict n _ hf hb).sub_const _).const_mul _


/-- The fixed-time consequence of G3.44 used here. The same C must work
for all rows, times and deterministic bounded Borel tests. -/
def DriftBound (H C : ℝ) : Prop :=
  ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 H → ∀ {f : Point d → ℝ}, Measurable f →
    ∀ {B : ℝ}, (∀ x, |f x| ≤ B) →
      MemLp (fun ω => S.recordPredictiveDrift H n ω t f) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => S.recordPredictiveDrift H n ω t f) 2 (runLaw M.toSamplerData n) ≤ C*B

variable {H : ℝ} (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

private theorem unit_drift_sup_moment (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      let X := supError H (fun ω s => S.recordPredictiveDrift H n ω s f)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K := by
  obtain ⟨D,hD,hw⟩ := S.wordOrbitRecord_uniform_order W E hsel (m := 2) p hp hH
  refine ⟨wordOrbitDriftCoefficient H * (D*((1:ℝ)+1)^2) + (E.binMomentBound p + 3/Real.sqrt 2),
    by unfold wordOrbitDriftCoefficient Envelope.binMomentBound Envelope.constant; positivity, ?_⟩
  intro n f hf hB X
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hm (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have hb (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hB]
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ s : ClockInterval H, S.wordOrbitRecord W F 1 n ω s
  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  let c := 3/Real.sqrt N
  let b := wordOrbitDriftCoefficient H
  let Z := b • U + (A + fun _ => c)
  have hU := hw F hm hb 0 (by simp [F]) 1 n
  simp only [Nat.cast_one] at hU
  have hA : MemLp A p μ := by
    simpa using (S.lpNorm_scaled_historicalAtomMaximum_le_bins E n p hp hH).1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : (2:ℝ) ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : c ≤ 3/Real.sqrt 2 := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hN)
  have hbn : 0 ≤ b := by dsimp [b,wordOrbitDriftCoefficient]; positivity
  have hsum : MemLp Z p μ := (hU.1.const_smul b).add (hA.add (memLp_const c))
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hx (ω) : |X ω| ≤ Z ω := by
    have hX0 : 0 ≤ X ω := Real.iSup_nonneg (fun _ : ClockInterval H => abs_nonneg _)
    rw [abs_of_nonneg hX0]
    apply ciSup_le
    intro s
    let z : WalkOrbitIndex P 2 0 := ⟨1,[],le_rfl⟩
    have hD := S.abs_recordPredictiveDrift_wordOrbit_le W hsel hm hb 0 (by simp [F]) z ω s.2
    have he : W.wordOrbitTest F z = f := by simp [WalkFamily.wordOrbitTest,WalkFamily.wordTest,z,F]
    rw [he] at hD
    have hu : S.wordOrbitRecord W F 1 n ω s ≤ U ω := le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord W F 1 n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds W hm hb 1 n ω s.2).2⟩ s
    exact hD.trans (add_le_add (mul_le_mul_of_nonneg_left hu hbn) le_rfl)
  refine ⟨hsum.mono' (S.measurable_sup_recordPredictiveDrift n hf hB).aestronglyMeasurable (ae_of_all _ hx),
    (lpNorm_mono_real hsum hx).trans ?_⟩
  have hrest := (lpNorm_add_le (g := fun _ => c) hA (by exact_mod_cast hp)).trans (add_le_add
    (S.lpNorm_scaled_historicalAtomMaximum_uniform_bins E n p hp hH) (by simpa [hp.ne',Real.norm_eq_abs,abs_of_nonneg hc] using hsmall))
  have hmain : lpNorm (b • U) p μ ≤ b*(D*((1:ℝ)+1)^2) := by
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hbn]
    exact mul_le_mul_of_nonneg_left hU.2 hbn
  exact (lpNorm_add_le (hU.1.const_smul b) (by exact_mod_cast hp)).trans (add_le_add hmain hrest)

/-- G4.22 for every positive integer moment order. The supremum includes
the prescribed drift at the final time and every partial event cell. -/
theorem recordPredictiveDrift_sup_moment (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ},
      (∀ x, |f x| ≤ C) →
      let X := supError H (fun ω s => S.recordPredictiveDrift H n ω s f)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K*C := by
  obtain ⟨K,hK,h⟩ := S.unit_drift_sup_moment W E hsel p hp hH
  refine ⟨K,hK,?_⟩
  intro n f hf C hC X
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
  let Y := supError H (fun ω s => S.recordPredictiveDrift H n ω s g)
  have hXY : X = C • Y := by
    funext ω
    change (⨆ s : ClockInterval H, |S.recordPredictiveDrift H n ω s f|) =
      C*(⨆ s : ClockInterval H, |S.recordPredictiveDrift H n ω s g|)
    rw [Real.mul_iSup_of_nonneg hc]
    apply iSup_congr
    intro s
    have h := S.recordPredictiveDrift_const_mul H n ω s g C
    simp_rw [he] at h
    rw [h,abs_mul,abs_of_nonneg hc]
  obtain ⟨hm,hb⟩ := h n (hf.div_const C) bg
  rw [hXY]
  refine ⟨hm.const_smul C,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left hb hc

/-- Fixed-time second moments with one constant for all deterministic tests. -/
theorem driftBound (hH : 0 ≤ H) : ∃ C, S.DriftBound H C := by
  obtain ⟨K,_,h⟩ := S.recordPredictiveDrift_sup_moment W E hsel 2 (by decide) hH
  refine ⟨K,?_⟩
  intro n t ht f hf C hC
  have hm : MemLp (supError H (fun ω s => S.recordPredictiveDrift H n ω s f))
      2 (runLaw M.toSamplerData n) := by simpa using (h n hf hC).1
  have hd := fun ω => S.le_sup_recordPredictiveDrift n ω ht hf hC
  exact ⟨hm.mono' (S.measurable_recordPredictiveDrift n H t hf hC).aestronglyMeasurable (ae_of_all _ hd),
    (lpNorm_mono_real hm hd).trans (by simpa using (h n hf hC).2)⟩

end ParticleReview.AdaptiveRule
