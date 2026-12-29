module

public import ParticleAdaptiveMovingModulus
public import ParticleAdaptiveCut

/-! # G5.19 and G5.30 for one coordinate of the adaptive record and cut vector -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} (S : AdaptiveRule M) {H c C : ℝ}

theorem continuousWithinAt_recordCutValue (F : Fin a → RecordCutTest d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (i : Fin a) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s => S.recordCutValue F n ω s i) (Ici t) t := by
  by_cases h : (F i).moving
  · simp only [recordCutValue,RecordCutTest.test,h,ite_true,centeredRecord,fluidRecordMean_cutTest]
    exact continuousWithinAt_const.mul ((S.continuousWithinAt_movingCut_recordAt n ω (F i).mark t).sub
      (continuous_fluidLiveMean_borel M (F i).measurable (F i).bounded.choose_spec).continuousWithinAt)
  · simp only [recordCutValue,RecordCutTest.test,ite_eq_right h]
    have hu : t < t + 1 := by linarith
    have hc : ContinuousOn (fun s => S.centeredRecord n ω s (F i).mark) (Icc 0 (t+1)) :=
      continuousOn_iff_continuous_domRestrict.mpr (S.continuous_centeredRecord_bounded n ω
        (ht.trans hu.le) (F i).measurable (F i).bounded.choose_spec)
    exact (hc t ⟨ht,hu.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hu)
      (Icc_subset_Icc_left ht))

variable (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hc hcC hS

theorem recordCut_raw_modulus_lpNorm (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (i : Fin a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval H => S.recordCutValue F n ω t i) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  by_cases h : (F i).moving
  · simp only [recordCutValue,RecordCutTest.test,h,ite_true]
    exact S.movingCut_timeModulus_lpNorm κ hc hcC hS hH (F i).measurable (F i).bounded.choose_spec hε
  · simp only [recordCutValue,RecordCutTest.test,ite_eq_right h]
    filter_upwards [S.fixedRecord_timeModulus_lpNorm κ hc hcC hS hH (F i).measurable
      (F i).bounded hε] with δ hδ
    exact Eventually.of_forall (hδ ·)

/-- G5.19 and G5.65. The constant leaf accompanies the normalized mark in the adaptive
word bound. The entire orbit supremum is taken on one physical run. -/
theorem recordCut_sup_moment_order (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (i : Fin a) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => S.recordCutValue F n ω t i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  let W := clippedFamily M hc hcC hH
  have hm (n) : Measurable (supError H (fun ω t => S.recordCutValue F n ω t i)) :=
    measurable_supError_of_right hH (fun t _ => S.measurable_recordCutValue F n t i)
      (fun ω t ht => S.continuousWithinAt_recordCutValue F n ω i t ht.1)
      (fun ω => ⟨_,fun t ht => (S.recordCut_raw_bound F n H i).choose_spec ω ⟨t,ht⟩⟩)
  obtain ⟨B,hb⟩ := (F i).bounded
  by_cases h : (F i).moving
  · let K := B+1
    have hK : 0 < K := by dsimp [K]; linarith [(abs_nonneg _).trans (hb 0)]
    let g := fun x => (F i).mark x / K
    have hg : Measurable g := (F i).measurable.div_const K
    have bg (x) : |g x| ≤ 1 := by
      rw [show g x = (F i).mark x / K from rfl,abs_div,abs_of_pos hK,div_le_iff₀ hK]
      dsimp [K]
      linarith [hb x]
    let G := fun j : Fin 2 => if j = 0 then g else fun _ => (1:ℝ)
    have hG (j) : Measurable (G j) := by
      unfold G
      split
      · exact hg
      · exact measurable_const
    have bG (j x) : |G j x| ≤ 1 := by
      unfold G
      split
      · exact bg x
      · simp
    obtain ⟨C,_,hc⟩ := S.wordOrbitRecord_uniform_order W E hsel (m := 2) p hp hH
    refine ⟨K * (C * ((1:ℕ)+1:ℝ)^2), ?_⟩
    intro n X
    let Y := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord W G 1 n ω t
    have hdom (ω) : ‖X ω‖ ≤ (K • Y) ω := by
      have h0 : 0 ≤ X ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
      rw [Real.norm_of_nonneg h0]
      let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
      apply ciSup_le
      intro t
      have he : cutTest M (r t) ((F i).mark) = fun x => K*cutTest M (r t) g x := by
        funext x
        by_cases h : M.mass x < r t
        · simp [cutTest,h,g,mul_div_cancel₀ _ hK.ne']
        · simp [cutTest,h]
      change |S.recordCutValue F n ω t i| ≤ K * Y ω
      rw [recordCutValue,RecordCutTest.test,ite_eq_left h,he,
        S.centeredRecord_mul,abs_mul,abs_of_pos hK]
      apply mul_le_mul_of_nonneg_left _ hK.le
      let a : Icc (0:ℝ) 1 := ⟨r t, (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩
      exact (S.le_wordOrbitRecord W hG bG ω t.2.1
        (⟨0,[(W.net 0 (fun _ => 0),.cut a)],le_rfl⟩ : WalkOrbitIndex _ 2 1)).trans
        (le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord W G 1 n ω s)
          ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds W hG bG 1 n ω s.2).2⟩ t)
    obtain ⟨hY,hn⟩ := hc G hG bG 1 rfl 1 n
    refine ⟨(hY.const_smul K).mono' (hm n).aestronglyMeasurable (ae_of_all _ hdom),
      (lpNorm_mono_real (hY.const_smul K) hdom).trans ?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hK]
    exact mul_le_mul_of_nonneg_left hn hK.le
  · obtain ⟨D,_,hd⟩ := S.centeredRecord_sup_moment W E hsel p hp hH
    simp only [recordCutValue,RecordCutTest.test,ite_eq_right h]
    exact ⟨D*B,fun n => hd n (F i).measurable hb⟩

end ParticleReview.AdaptiveRule
