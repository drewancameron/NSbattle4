module

public import ParticleMenuRecordMoments

/-! # G5.25–30 for moving cuts under general walk selection

A finite cut grid is fixed at a chosen prior-distance scale. The envelope
controls the modulus of the fixed tests on this grid and the local word
maximum controls the change of test between a cut and its grid point. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H : ℝ} {P : Type} (S : AdaptiveRule M)
    (W : WalkFamily M P) (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

set_option maxHeartbeats 600000 in
/-- Fixed-test modulus for the actual interpolated record. Only a deterministic
bounded Borel test is needed, so this includes each fixed strict mass cut. -/
theorem menu_fixedRecord_modulus (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      let Y := fun ω => timeModulus (S.fixedRecordPath n hH hf bf ω) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨B,hB,h4⟩ := S.centeredRecord_sup_moment _ E hsel 4 (by decide) hH
  have hb : 0 ≤ bf.choose := (abs_nonneg _).trans (bf.choose_spec 0)
  refine timeModulus_lpNorm_of_tight (runLaw M.toSamplerData)
    (fun n => S.fixedRecordPath n hH hf bf) (fun n => S.measurable_fixedRecordPath n hH hf bf)
    ?_ (mul_nonneg hB hb) ?_ hε
  · exact S.isTightMeasureSet_fixedRecordPath _ E hsel hH hf bf
  intro n
  have he : (fun ω => ‖S.fixedRecordPath n hH hf bf ω‖) =
      supError H (fun ω s => S.centeredRecord n ω s f) := by
    funext ω
    simp only [ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs]
    rfl
  rw [he]
  simpa using h4 n hf bf.choose_spec

/-- The last summand in G5.28 tends to zero in L² uniformly over rows.
The finite grid is fixed before taking the time radius to zero. -/
theorem menu_fixedGrid_modulus (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      let Y := fun ω => ⨆ i, timeModulus (S.fixedRecordPath n hH (hf i) (bf i) ω) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [eventually_all.mpr (fun i =>
    S.menu_fixedRecord_modulus W E hsel hH (hf i) (bf i) (div_pos hε hcard))] with δ hδ
  intro n Y
  let Z (i : ι) := fun ω => timeModulus (S.fixedRecordPath n hH (hf i) (bf i) ω) δ
  have hm : Measurable Y := Measurable.iSup fun i =>
    (continuous_timeModulus δ).measurable.comp (S.measurable_fixedRecordPath n hH (hf i) (bf i))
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
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
/-- First fix a parameter radius and its finite grid, then send the row to
infinity for sufficiently small time radii. No fixed small row needs a continuous path. -/
theorem menu_unit_movingCut_modulus (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Z := fun ω => timeModulus (S.movingCutRecord (H := H) n f ω) δ
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ ε := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨η,hη,hx⟩ := (eventually_mem_nhdsWithin.and
    (S.movingCut_parameter_lpNorm W E hsel hH hf hb ht)).exists
  obtain ⟨A,hA,hne,_,hgrid⟩ := S.movingCut_timeModulus_grid W H hf hb hη
  let : Fintype A := hA.fintype
  let : Nonempty A := hne.to_subtype
  let g (a : A) := cutTest M a f
  have hg (a : A) : Measurable (g a) := (movingCut_test_bound M hf hb a).1
  have bg (a : A) : ∃ B : ℝ, ∀ x, |g a x| ≤ B := ⟨1,(movingCut_test_bound M hf hb a).2⟩
  filter_upwards [hgrid,S.menu_fixedGrid_modulus W E hsel hH g hg bg ht] with δ hδ hy
  filter_upwards [hx] with n hn
  intro Z
  let X := S.localMaximum W (fun _ : Fin 1 => f) 0 η n H
  let Y := fun ω => ⨆ a, timeModulus (S.fixedRecordPath n hH (hg a) (bg a) ω) δ
  let μ := runLaw M.toSamplerData n
  have hx' : MemLp X 2 μ := hn.1
  have hy' : MemLp Y 2 μ := (hy n).1
  have hs := (hx'.const_smul (2:ℝ)).add hy'
  have hd (ω) : |Z ω| ≤ ((2:ℝ) • X + Y) ω := by
    have hnon : 0 ≤ Z ω := timeModulus_nonneg
      ⟨_,fun t => S.movingCutRecord_bound n hf hb ω t (r t)⟩ δ
    rw [abs_of_nonneg hnon]
    exact hδ n ω
  refine ⟨hs.mono' (S.measurable_movingCut_timeModulus n hH hf hb δ).aestronglyMeasurable
      (ae_of_all _ hd), (lpNorm_mono_real hs hd).trans ?_⟩
  apply (lpNorm_add_le (g := Y) (hx'.const_smul (2:ℝ)) (by norm_num)).trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hn.2 (by norm_num)) (hy n).2).trans (by linarith)

/-- G5.30 in iterated filter form for every bounded Borel leaf. First choose
the tolerance, then take the modulus radius small and the row large. -/
theorem menu_movingCut_modulus (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Z := fun ω => timeModulus (S.movingCutRecord (H := H) n f ω) δ
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ ε := by
  let K := B+1
  have hK : 0 < K := by dsimp [K]; linarith [(abs_nonneg _).trans (hb 0)]
  let g := fun x => f x/K
  have hg : Measurable g := hf.div_const K
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = f x/K from rfl,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    dsimp [K]
    linarith [hb x]
  filter_upwards [S.menu_unit_movingCut_modulus W E hsel hH hg bg (div_pos hε hK)] with δ hδ
  filter_upwards [hδ] with n hn
  intro Z
  let Y := fun ω => timeModulus (S.movingCutRecord (H := H) n g ω) δ
  have he (ω) (t : ClockInterval H) : S.movingCutRecord n f ω t = K*S.movingCutRecord n g ω t := by
    rw [movingCutRecord,movingCutRecord,← S.centeredRecord_mul n ω t (cutTest M (r t) g) K]
    have he' : cutTest M (r t) f = fun x => K*cutTest M (r t) g x := by
      funext x
      by_cases h : M.mass x < r t
      · simp [cutTest,h,g,mul_div_cancel₀ _ hK.ne']
      · simp [cutTest,h]
    rw [he']
  have heq : Z = K • Y := by
    funext ω
    change timeModulus (S.movingCutRecord (H := H) n f ω) δ =
      K * timeModulus (S.movingCutRecord (H := H) n g ω) δ
    rw [timeModulus,timeModulus,Real.mul_iSup_of_nonneg hK.le]
    apply iSup_congr
    intro p
    rw [Real.dist_eq,Real.dist_eq,he,he,← mul_sub,abs_mul,abs_of_pos hK]
  rw [heq]
  refine ⟨hn.1.const_smul K,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hK,mul_comm K]
  exact (le_div_iff₀ hK).mp hn.2

theorem menu_recordCut_modulus (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (i : Fin a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval H => S.recordCutValue F n ω t i) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  by_cases h : (F i).moving
  · simp only [recordCutValue,RecordCutTest.test,h,ite_true]
    exact S.menu_movingCut_modulus W E hsel hH (F i).measurable (F i).bounded.choose_spec hε
  · simp only [recordCutValue,RecordCutTest.test,ite_eq_right h]
    filter_upwards [S.menu_fixedRecord_modulus W E hsel hH (F i).measurable
      (F i).bounded hε] with δ hδ
    exact Eventually.of_forall (hδ ·)

end ParticleReview.AdaptiveRule
