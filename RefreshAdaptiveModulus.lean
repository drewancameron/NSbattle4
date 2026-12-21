module

public import RefreshAdaptiveRadius
public import RefreshDifferenceModulus

/-! # G4.33–34 for strict-radius differences of scheduled words

At a fixed localization threshold, apply the deterministic-radius modulus
on the event of bounded grid cutoff error. On its complement use the joint
fourth moments of the word supremum and the grid cutoff on the same row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M) (hrev : S.Reversible)
variable [NeZero m]
include hrev

/-- G4.34 with a fixed localization threshold. On its complement Hölder
bounds the product of the word maximum and the grid cutoff in L². -/
theorem adaptive_wordRecordModulus_le {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n (R : ℝ), 1 ≤ R →
      lpNorm (fun ω => S.wordRecordModulus F k n H (S.cutoffLocalizationRadius n H ω) ω) 2
        (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2*
          (sourcePsi (wordDifferenceRadius M k (2*R/sqrt (population n))) + sourceRho n + 1/R) := by
  obtain ⟨B,hB,hdet⟩ := S.wordDifferenceRecord_modulus (m := m) hrev hH
  obtain ⟨W,hW,hX⟩ := S.wordOrbitRecord_uniform_order_all (m := m) hrev 4 (by decide) hH
  obtain ⟨P,hP,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev 4 (by decide) hH
  let C := B+2*W*P
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro F hf hb k n R hR
  let N := population n
  let μ := runLaw M.toSamplerData n
  let δ := 2*R/sqrt N
  let Q := S.scaledCurrentCutoffGrid n H
  let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t
  let Y := fun ω => S.wordRecordModulus F k n H (S.cutoffLocalizationRadius n H ω) ω
  let Z := S.wordRecordModulus F k n H δ
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hZ := hdet F hf hb k n δ hδ
  obtain ⟨hx,hxn⟩ := hX F hf hb k n
  have hq : MemLp Q 4 μ := (hQ n).2.2.1
  have hp := lpNorm_mul_four_four_le hx hq
  have hpos (ω) : 0 ≤ X ω := Real.iSup_nonneg fun t => (S.wordOrbitRecord_bounds hf hb k n ω t.2).1
  have hxy (ω) : ‖Y ω‖ ≤ (Z + (2/R) • (X*Q)) ω := by
    rw [Real.norm_of_nonneg (S.wordRecordModulus_bounds hf hb k n hH _ ω).1]
    change Y ω ≤ Z ω + (2/R)*(X ω*Q ω)
    by_cases h : Q ω ≤ R
    · apply (S.wordRecordModulus_mono hf hb k n hH (η := δ) (δ := S.cutoffLocalizationRadius n H ω) ?_ ω).trans
      · exact le_add_of_nonneg_right (by positivity [hpos ω, S.scaledCurrentCutoffGrid_nonneg n H ω])
      · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        change Q ω + 1 ≤ 2*R
        linarith
    · have hy : Y ω ≤ 2*X ω := by
        apply ciSup_le
        intro t
        exact (S.wordDifferenceRecord_le_twice_orbit hf hb k _ n ω t.2.1).trans
          (mul_le_mul_of_nonneg_left (le_ciSup
            (f := fun s : ClockInterval H => S.wordOrbitRecord F k n ω s)
            ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds hf hb k n ω s.2).2⟩ t) (by norm_num))
      apply hy.trans (le_add_of_nonneg_of_le (S.wordRecordModulus_bounds hf hb k n hH _ ω).1 ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hR']
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (hpos ω)]
  have hn := (lpNorm_mono_real (hZ.1.add (hp.1.const_smul (2/R))) hxy).trans
    (lpNorm_add_le (g := (2/R) • (X*Q)) hZ.1 (by norm_num))
  have hPQ : lpNorm (X*Q) 2 μ ≤ W*((k:ℝ)+1)^2*P := hp.2.trans
    (mul_le_mul_of_nonneg hxn (hQ n).2.2.2 lpNorm_nonneg (by positivity))
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity : 0 ≤ 2/R)] at hn
  have hbound := hn.trans (add_le_add hZ.2 (mul_le_mul_of_nonneg_left hPQ (by positivity : 0 ≤ 2/R)))
  let D := ((k:ℝ)+1)^2
  let a := sourcePsi (wordDifferenceRadius M k δ) + sourceRho n
  have ha : 0 ≤ a := add_nonneg (sourcePsi_nonneg (le_min zero_le_one (sqrt_nonneg _))) (sourceRho_nonneg _)
  change lpNorm Y 2 μ ≤ C*D*(a+1/R)
  apply hbound.trans
  change B*D*a + (2/R)*(W*D*P) ≤ C*D*(a+1/R)
  have hD : 0 ≤ D := sq_nonneg _
  have hb := mul_nonneg (mul_nonneg hB hD) (one_div_nonneg.mpr hR'.le)
  have hw := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hW) hP) hD) ha
  dsimp only [C]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb,hw]

/-- At fixed depth, first take the row limit for a fixed localization threshold
and then let the threshold increase. The adaptive modulus covers all real pairs. -/
theorem adaptive_wordRecordModulus_tendsto {F : Fin m → Point d → ℝ}
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω =>
      S.wordRecordModulus F k n H (S.cutoffLocalizationRadius n H ω) ω) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := S.adaptive_wordRecordModulus_le (m := m) hrev hH
  let A := C*((k:ℝ)+1)^2
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro b hb'
  have htail : Tendsto (fun R : ℝ => A*(1/R)) atTop (𝓝 0) := by
    simpa using (Tendsto.const_div_atTop (𝕜 := ℝ) tendsto_id (1:ℝ)).const_mul A
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and (htail.eventually_lt_const hb')).exists
  have hδ : Tendsto (fun n => 2*R/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hε : Tendsto (fun n => wordDifferenceRadius M k (2*R/sqrt (population n))) atTop (𝓝 0) := by
    simpa [wordDifferenceRadius] using (tendsto_const_nhds (x := (1:ℝ))).min
      ((hδ.const_mul ((2^(M.T+1)-1)*(k:ℝ))).sqrt)
  have hψ : Tendsto (fun n => sourcePsi (wordDifferenceRadius M k (2*R/sqrt (population n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul] using continuousAt_sourcePsi_zero.tendsto.comp hε
  have hlim : Tendsto (fun n => A*(sourcePsi (wordDifferenceRadius M k (2*R/sqrt (population n))) +
      sourceRho n + 1/R)) atTop (𝓝 (A*(1/R))) := by
    simpa only [zero_add] using ((hψ.add tendsto_sourceRho).add_const (1/R)).const_mul A
  exact (hlim.eventually_lt_const hr).mono fun n hn => (hbound F hf hb k n R hR).trans_lt hn

end NestedSampling.RefreshSchedule
