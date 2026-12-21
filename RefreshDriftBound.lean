module

public import RefreshDrift
public import RefreshOrbitMoment

/-! # G3.44 and the bracket input from the two-leaf source estimate

The moment hypothesis concerns the initial empirical fluctuation plus the
interpolated birth innovations. It involves no interacting record supremum.
Only two bounded Borel leaves are needed to control the predictive drift. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The two-leaf, second-moment instance of G4.18. The constant is uniform
over the choice of leaves, and the depth cost is quadratic. -/
def SourceBound (H B : ℝ) : Prop :=
  ∀ (F : Fin 2 → Point d → ℝ), (∀ i, Measurable (F i)) →
    (∀ i x, |F i x| ≤ 1) → ∀ k n,
      MemLp (S.wordOrbitSource F k n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (S.wordOrbitSource F k n H) 2 (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2

/-- Only depth one is used after closing the recursion at all depths. -/
def DepthOneBound (H D : ℝ) : Prop :=
  ∀ (F : Fin 2 → Point d → ℝ), (∀ i, Measurable (F i)) →
    (∀ i x, |F i x| ≤ 1) → F 0 = (fun _ => 1) → ∀ n,
      let U := fun ω => ⨆ s : ClockInterval H, S.wordOrbitRecord F 1 n ω s
      MemLp U 2 (runLaw M.toSamplerData n) ∧ lpNorm U 2 (runLaw M.toSamplerData n) ≤ D

theorem depthOneBound_of_source (hrev : S.Reversible) {H B : ℝ} (hH : 0 ≤ H)
    (hB : 0 ≤ B) (hsrc : S.SourceBound H B) : ∃ D, 0 ≤ D ∧ S.DepthOneBound H D := by
  obtain ⟨K, hK, h⟩ := S.wordOrbitRecord_uniform_order_of_source hrev
    (m := 2) 2 (by decide) hH hB (by intro F hF hb k n; simpa using hsrc F hF hb k n)
  refine ⟨K*((1:ℝ)+1)^2, by positivity, ?_⟩
  intro F hF hb ho n
  simpa using h F hF hb 0 ho 1 n

def driftBoundConstant (M : Model d) (H D : ℝ) : ℝ :=
  wordOrbitDriftCoefficient H * D + (historicalBinMomentBound M H 2 + 3/Real.sqrt 2)

variable (hrev : S.Reversible) {H D : ℝ} (hU₁ : S.DepthOneBound H D)
include hrev hU₁

private theorem unit_drift_sup_moment (n : ℕ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ 1) :
    let X := supError H (fun ω s => S.recordPredictiveDrift H n ω s f)
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ driftBoundConstant M H D := by
  intro X
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hm (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have hb (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hB]
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ s : ClockInterval H, S.wordOrbitRecord F 1 n ω s
  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  let c := 3/Real.sqrt N
  let b := wordOrbitDriftCoefficient H
  let P := b • U + (A + fun _ => c)
  have hU := hU₁ F hm hb (by simp [F]) n
  have hA : MemLp A 2 μ := by
    simpa using (S.lpNorm_scaled_historicalAtomMaximum_le_bins (S.invariant_moves hrev) n 2 (by decide) hH).1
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
    have hD := S.abs_recordPredictiveDrift_wordOrbit_le hrev hm hb 0 (by simp [F]) z ω s.2
    have he : S.wordOrbitTest F z = f := by simp [wordOrbitTest,refreshWordTest,z,F]
    rw [he] at hD
    have hu : S.wordOrbitRecord F 1 n ω s ≤ U ω := le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord F 1 n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds hm hb 1 n ω s.2).2⟩ s
    exact hD.trans (add_le_add (mul_le_mul_of_nonneg_left hu hbn) le_rfl)
  refine ⟨hsum.mono' (S.measurable_sup_recordPredictiveDrift n hf hB).aestronglyMeasurable (ae_of_all _ hx),
    (lpNorm_mono_real hsum hx).trans ?_⟩
  have hrest := (lpNorm_add_le (g := fun _ => c) hA (by norm_num)).trans (add_le_add
    (S.lpNorm_scaled_historicalAtomMaximum_uniform_bins (S.invariant_moves hrev) n 2 (by decide) hH) (by simpa [Real.norm_eq_abs,abs_of_nonneg hc] using hsmall))
  have hmain : lpNorm (b • U) 2 μ ≤ b*D := by
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hbn]
    exact mul_le_mul_of_nonneg_left hU.2 hbn
  exact (lpNorm_add_le (hU.1.const_smul b) (by norm_num)).trans (add_le_add hmain hrest)

/-- G3.44 for a single deterministic bounded Borel test. The supremum includes
the prescribed drift at the final time and every partial event cell. -/
theorem recordPredictiveDrift_sup_moment_of_depthOne (n : ℕ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    let X := supError H (fun ω s => S.recordPredictiveDrift H n ω s f)
    MemLp X 2 (runLaw M.toSamplerData n) ∧
      lpNorm X 2 (runLaw M.toSamplerData n) ≤ driftBoundConstant M H D*C := by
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
  obtain ⟨hm,hb⟩ := S.unit_drift_sup_moment hrev hU₁ n hH (hf.div_const C) bg
  rw [hXY]
  refine ⟨hm.const_smul C,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left hb hc

theorem driftBound_of_depthOne (hH : 0 ≤ H) : S.DriftBound H (driftBoundConstant M H D) := by
  intro n t ht f hf C hC
  obtain ⟨hm,hbound⟩ := S.recordPredictiveDrift_sup_moment_of_depthOne hrev hU₁ n hH hf hC
  have h := fun ω => S.le_sup_recordPredictiveDrift n ω ht hf hC
  exact ⟨hm.mono' (S.measurable_recordPredictiveDrift n H t hf).aestronglyMeasurable (ae_of_all _ h),
    (lpNorm_mono_real hm h).trans hbound⟩

omit hU₁ in
/-- A single quadratic source bound suffices for all three completed
birth bracket theorems, including the right-endpoint uniform limit. -/
theorem driftBound_of_source {B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hsrc : S.SourceBound H B) :
    ∃ C, S.DriftBound H C := by
  obtain ⟨D, _, hD⟩ := S.depthOneBound_of_source hrev hH hB hsrc
  exact ⟨_, S.driftBound_of_depthOne hrev hD hH⟩

end NestedSampling.RefreshSchedule
