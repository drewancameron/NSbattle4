module

public import MovingCutTimeModulus
public import FixedGridTimeModulus
public import RightPathModulus
public import MovingCutMeasurability
public import FluidTrim

/-! # G5.25 and G5.30 on the physical rows -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ} {H : ℝ}

/-- G5.25 for the raw moving record. Strict cuts make the path continuous from
the right, and the assigned value at H is retained separately. -/
theorem measurable_movingCut_timeModulus (M : Model d) (n : ℕ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (δ : ℝ) :
    Measurable (fun ω => timeModulus (movingCutRecord (H := H) M n f ω) δ) := by
  apply measurable_timeModulus_of_right hH
    (e := fun ω t => centeredRecord M n ω t (cutTest M (r t) f))
  · intro t _
    exact measurable_centeredRecord_param M n measurable_id measurable_const
      (f := fun _ => cutTest M (r t) f) ((movingCut_test_bound M hf hb _).1.comp measurable_snd)
  · intro ω t _
    simp only [centeredRecord,fluidRecordMean_cutTest]
    exact continuousWithinAt_const.mul ((continuousWithinAt_movingCut_recordAt M n ω f t).sub
      (continuous_fluidLiveMean_borel M hf hb).continuousWithinAt)
  · exact fun ω => ⟨_,fun t ht => movingCutRecord_bound M n hf hb ω
      (⟨t,ht⟩ : ClockInterval H) (r t)⟩

/-- First fix a parameter radius and its finite grid, then send the row to
infinity for sufficiently small time radii. No fixed small row needs a continuous path. -/
theorem unit_movingCut_timeModulus_lpNorm (M : Model d) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Z := fun ω => timeModulus (movingCutRecord (H := H) M n f ω) δ
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ ε := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨η,hη,hx⟩ := (eventually_mem_nhdsWithin.and
    (movingCut_parameter_lpNorm M hH hf hb ht)).exists
  obtain ⟨A,hA,hne,_,hgrid⟩ := movingCut_timeModulus_grid M H hf hb hη
  let : Fintype A := hA.fintype
  let : Nonempty A := hne.to_subtype
  let g (a : A) := cutTest M a f
  have hg (a : A) : Measurable (g a) := (movingCut_test_bound M hf hb a).1
  have bg (a : A) : ∃ B : ℝ, ∀ x, |g a x| ≤ B := ⟨1,(movingCut_test_bound M hf hb a).2⟩
  filter_upwards [hgrid,fixedGrid_timeModulus_lpNorm M hH g hg bg ht] with δ hδ hy
  filter_upwards [hx] with n hn
  intro Z
  let X := wordRecordModulus M (fun _ : Fin 1 => f) 1 n H η
  let Y := fun ω => ⨆ a, timeModulus (fixedRecordPath M n hH (hg a) (bg a) ω) δ
  let μ := runLaw M.toSamplerData n
  have hx' : MemLp X 2 μ := hn.1
  have hy' : MemLp Y 2 μ := (hy n).1
  have hs := (hx'.const_smul (2:ℝ)).add hy'
  have hd (ω) : |Z ω| ≤ ((2:ℝ) • X + Y) ω := by
    have hnon : 0 ≤ Z ω := timeModulus_nonneg
      ⟨_,fun t => movingCutRecord_bound M n hf hb ω t (r t)⟩ δ
    rw [abs_of_nonneg hnon]
    exact hδ n ω
  refine ⟨hs.mono' (measurable_movingCut_timeModulus M n hH hf hb δ).aestronglyMeasurable
      (ae_of_all _ hd), (lpNorm_mono_real hs hd).trans ?_⟩
  apply (lpNorm_add_le (g := Y) (hx'.const_smul (2:ℝ)) (by norm_num)).trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hn.2 (by norm_num)) (hy n).2).trans (by linarith)

/-- G5.30 in iterated filter form for every bounded Borel leaf. For each
sufficiently small strict radius, the row threshold may depend on the radius. -/
theorem movingCut_timeModulus_lpNorm (M : Model d) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Z := fun ω => timeModulus (movingCutRecord (H := H) M n f ω) δ
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ ε := by
  let K := B+1
  have hK : 0 < K := by dsimp [K]; linarith [(abs_nonneg _).trans (hb 0)]
  let g := fun x => f x/K
  have hg : Measurable g := hf.div_const K
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = f x/K from rfl,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    dsimp [K]
    linarith [hb x]
  filter_upwards [unit_movingCut_timeModulus_lpNorm M hH hg bg (div_pos hε hK)] with δ hδ
  filter_upwards [hδ] with n hn
  intro Z
  let Y := fun ω => timeModulus (movingCutRecord (H := H) M n g ω) δ
  have he (ω) (t : ClockInterval H) : movingCutRecord M n f ω t = K*movingCutRecord M n g ω t := by
    obtain ⟨hm,hb'⟩ := movingCut_test_bound M hg bg (r t)
    rw [movingCutRecord,movingCutRecord,← centeredRecord_mul M n ω t.2.1 hm hb']
    have he' : cutTest M (r t) f = fun x => K*cutTest M (r t) g x := by
      funext x
      by_cases h : M.mass x < r t
      · simp [cutTest,h,g,mul_div_cancel₀ _ hK.ne']
      · simp [cutTest,h]
    rw [he']
  have heq : Z = K • Y := by
    funext ω
    change timeModulus (movingCutRecord (H := H) M n f ω) δ =
      K * timeModulus (movingCutRecord (H := H) M n g ω) δ
    rw [timeModulus,timeModulus,Real.mul_iSup_of_nonneg hK.le]
    apply iSup_congr
    intro p
    rw [Real.dist_eq,Real.dist_eq,he,he,← mul_sub,abs_mul,abs_of_pos hK]
  rw [heq]
  refine ⟨hn.1.const_smul K,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hK,mul_comm K]
  exact (le_div_iff₀ hK).mp hn.2

end NestedSampling
