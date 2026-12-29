module

public import ParticleFloorOrbitMoment
public import ParticleAdaptiveCutBound

/-! # Fixed records and moving strict cuts under a covariance floor

Use the two-leaf source estimate with the mark and the constant one.
A single cut letter at mass exp(-t) suffices for a moving test. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type}
    (W : FloorWalkFamily M P) {H : ℝ} (hsel : S.FloorSelects W H)
include hsel

theorem floorRecordCut_sup_moment_order (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (i : Fin a) (p : ℕ) (hp : 0 < p) {D : ℝ}
    (hAtom : ∀ n, let N := population n
                  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
                  MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ (F : Fin 2 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        MemLp (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => S.recordCutValue F n ω t i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  have hm (n) : Measurable (supError H (fun ω t => S.recordCutValue F n ω t i)) :=
    measurable_supError_of_right hH (fun t _ => S.measurable_recordCutValue F n t i)
      (fun ω t ht => S.continuousWithinAt_recordCutValue F n ω i t ht.1)
      (fun ω => ⟨_,fun t ht => (S.recordCut_raw_bound F n H i).choose_spec ω ⟨t,ht⟩⟩)
  obtain ⟨b,hb⟩ := (F i).bounded
  by_cases h : (F i).moving
  · let K := b+1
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
    obtain ⟨C,_,hc⟩ := S.floorWordOrbitRecord_uniform_order_of_source W hsel (m := 2) p hp hH hAtom hB hsrc
    refine ⟨K * (C * ((1:ℕ)+1:ℝ)^2), ?_⟩
    intro n X
    let Y := fun ω => ⨆ t : ClockInterval H, S.floorWordOrbitRecord W G 1 n ω t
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
      exact (S.le_floorWordOrbitRecord W hG bG ω t.2.1
        (⟨0,[(W.net 0 (fun _ => 0),.cut a)],le_rfl⟩ : WalkOrbitIndex _ 2 1)).trans
        (le_ciSup (f := fun s : ClockInterval H => S.floorWordOrbitRecord W G 1 n ω s)
          ⟨_,forall_mem_range.mpr fun s => (S.floorWordOrbitRecord_bounds W hG bG 1 n ω s.2).2⟩ t)
    obtain ⟨hY,hn⟩ := hc G hG bG 1 rfl 1 n
    refine ⟨(hY.const_smul K).mono' (hm n).aestronglyMeasurable (ae_of_all _ hdom),
      (lpNorm_mono_real (hY.const_smul K) hdom).trans ?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hK]
    exact mul_le_mul_of_nonneg_left hn hK.le
  · simp only [recordCutValue,RecordCutTest.test,ite_eq_right h]
    exact ⟨_,fun n => S.floorCenteredRecord_sup_moment_of_source W hsel p hp hH hAtom hB hsrc
      n (F i).measurable hb⟩

end ParticleReview.AdaptiveRule
