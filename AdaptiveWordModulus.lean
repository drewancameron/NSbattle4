module

public import WordDifferenceModulus

/-! # Localization at the realized grid cutoff radius (G4.33–35) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

/-- The time and word supremum at a possibly run-dependent strict radius. -/
def wordRecordModulus (M : Model d) (F : Fin m → Point d → ℝ) (k n : ℕ) (H : ℝ)
    (δ : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, wordDifferenceRecord M F k 0 δ n ω t

/-- G4.33 uses the maximum over completed grid events of the current cutoff. -/
def cutoffLocalizationRadius (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  (scaledCurrentCutoffGrid M n H ω + 1)/sqrt (population n)

private theorem exists_rat_subradius {α : Type*} (w : List α) (f : α → ℝ) {δ : ℝ}
    (h : ∀ a ∈ w, f a < δ) : ∃ q : ℚ, (q:ℝ) < δ ∧ ∀ a ∈ w, f a < q := by
  induction w with
  | nil =>
    obtain ⟨q,hq⟩ := exists_rat_lt δ
    exact ⟨q,hq,by simp⟩
  | cons a w ih =>
    obtain ⟨q,hq,hw⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨r,ha,hr⟩ := exists_rat_btwn (max_lt (h a List.mem_cons_self) hq)
    refine ⟨r,hr,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (le_max_left _ _).trans_lt ha
    · exact (hw _ hb).trans ((le_max_right _ _).trans_lt ha)

variable [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
  (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
include hf hb

private theorem wordRecordModulus_bounds (k n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (δ : ℝ) (ω : Noise M.toSamplerData n) :
    wordRecordModulus M F k n H δ ω ∈ Icc 0 (2*sqrt (population n)*(1+H)*2) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ⟨Real.iSup_nonneg fun t => (wordDifferenceRecord_bounds M hf hb k 0 δ n ω t.2).1,
    ciSup_le fun t => (wordDifferenceRecord_bounds M hf hb k 0 δ n ω t.2).2⟩

theorem wordRecordModulus_mono (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) {δ η : ℝ} (hle : δ ≤ η)
    (ω : Noise M.toSamplerData n) : wordRecordModulus M F k n H δ ω ≤ wordRecordModulus M F k n H η ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  apply ciSup_le
  intro t
  exact (wordDifferenceRecord_mono_radius M hf hb k 0 hle n ω t.2.1).trans
    (le_ciSup (f := fun s : ClockInterval H => wordDifferenceRecord M F k 0 η n ω s)
      ⟨_,forall_mem_range.mpr fun s => (wordDifferenceRecord_bounds M hf hb k 0 η n ω s.2).2⟩ t)

/-- Every finite pair strictly inside a realized radius fits inside a rational
subradius. This equality holds separately on each realized run for every radius. -/
theorem wordRecordModulus_eq_rat (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) (δ : ℝ)
    (ω : Noise M.toSamplerData n) :
    wordRecordModulus M F k n H δ ω =
      ⨆ q : ℚ, if (q:ℝ) < δ then wordRecordModulus M F k n H q ω else 0 := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let f (q : ℚ) := if (q:ℝ) < δ then wordRecordModulus M F k n H q ω else 0
  have hq (q : ℚ) : f q ≤ wordRecordModulus M F k n H δ ω := by
    dsimp only [f]
    split_ifs with h
    · exact wordRecordModulus_mono M hf hb k n hH h.le ω
    · exact (wordRecordModulus_bounds M hf hb k n hH _ ω).1
  refine le_antisymm (ciSup_le fun t => ciSup_le fun z => ?_) (ciSup_le hq)
  obtain ⟨q,hδ,hw⟩ := exists_rat_subradius z.body _ z.close
  let z' : WordDifferenceIndex m k 0 q := ⟨z.leaf,z.prefix,z.body,z.hp,z.hk,hw⟩
  have ht := le_wordDifferenceRecord M hf hb ω t.2.1 z'
  have hle := le_ciSup (f := fun s : ClockInterval H => wordDifferenceRecord M F k 0 q n ω s)
    ⟨_,forall_mem_range.mpr fun s => (wordDifferenceRecord_bounds M hf hb k 0 q n ω s.2).2⟩ t
  apply (ht.trans hle).trans
  have hh := le_ciSup (f := f) ⟨_,forall_mem_range.mpr hq⟩ q
  change wordRecordModulus M F k n H q ω ≤ _
  simpa only [f, ite_eq_left hδ] using hh

theorem measurable_wordRecordModulus_of_radius (k n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {radius : Noise M.toSamplerData n → ℝ} (hr : Measurable radius) :
    Measurable (fun ω => wordRecordModulus M F k n H (radius ω) ω) := by
  rw [show (fun ω => wordRecordModulus M F k n H (radius ω) ω) =
    (fun ω => ⨆ q : ℚ, if (q:ℝ) < radius ω then wordRecordModulus M F k n H q ω else 0) from
      funext fun ω => wordRecordModulus_eq_rat M hf hb k n hH _ ω]
  exact Measurable.iSup fun q : ℚ => Measurable.ite (measurableSet_lt measurable_const hr)
    (measurable_wordDifferenceRecord_time_sup M hf hb k 0 q n hH) measurable_const

theorem le_wordRecordModulus {k n : ℕ} {δ H t : ℝ} {ω : Noise M.toSamplerData n}
    (ht : t ∈ Icc 0 H) (z : WordDifferenceIndex m k 0 δ) :
    |centeredRecord M n ω t (wordDifferenceTest M F z)| ≤ wordRecordModulus M F k n H δ ω :=
  (le_wordDifferenceRecord M hf hb ω ht.1 z).trans (le_ciSup
    (f := fun s : ClockInterval H => wordDifferenceRecord M F k 0 δ n ω s)
    ⟨_,forall_mem_range.mpr fun s => (wordDifferenceRecord_bounds M hf hb k 0 δ n ω s.2).2⟩ ⟨t,ht⟩)

omit [NeZero m] hf hb in
theorem abs_currentMass_sub_r_lt_cutoffLocalizationRadius (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) :
    |currentMass M n ω (completed n s) - r s| < cutoffLocalizationRadius M n H ω := by
  have hN : 1 < population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hroot : 1 < sqrt (population n) := by simpa using sqrt_lt_sqrt zero_le_one hN
  apply (lt_div_iff₀ (zero_lt_one.trans hroot)).mpr
  rw [mul_comm]
  exact (scaledCurrentCutoff_le_grid_add M n ω hs).trans_lt
    (add_lt_add_right ((div_lt_one (zero_lt_one.trans hroot)).mpr hroot) _)

theorem adaptive_wordRecordModulus_memLp (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (fun ω => wordRecordModulus M F k n H (cutoffLocalizationRadius M n H ω) ω) 2
      (runLaw M.toSamplerData n) := by
  apply MemLp.of_bound (C := 2*sqrt (population n)*(1+H)*2)
  · exact (measurable_wordRecordModulus_of_radius M hf hb k n hH
      (((measurable_scaledCurrentCutoffGrid M n H).add_const 1).div_const _)).aestronglyMeasurable
  · exact ae_of_all _ fun ω => (Real.norm_of_nonneg (wordRecordModulus_bounds M hf hb k n hH _ ω).1).trans_le
      (wordRecordModulus_bounds M hf hb k n hH _ ω).2

omit hf hb in
/-- G4.34 with a fixed localization threshold. On its complement Hölder
bounds the product of the word maximum and the grid cutoff in L². -/
theorem adaptive_wordRecordModulus_le {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n (R : ℝ), 1 ≤ R →
      lpNorm (fun ω => wordRecordModulus M F k n H (cutoffLocalizationRadius M n H ω) ω) 2
        (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2*
          (sourcePsi (wordDifferenceRadius M k (2*R/sqrt (population n))) + sourceRho n + 1/R) := by
  obtain ⟨B,hB,hdet⟩ := wordDifferenceRecord_modulus (m := m) M hH
  obtain ⟨W,hW,hX⟩ := wordOrbitRecord_uniform_order_all (m := m) M 4 (by decide) hH
  obtain ⟨P,hP,hQ⟩ := scaledCurrentCutoff_moments_order M 4 (by decide) hH
  let C := B+2*W*P
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro F hf hb k n R hR
  let N := population n
  let μ := runLaw M.toSamplerData n
  let δ := 2*R/sqrt N
  let Q := scaledCurrentCutoffGrid M n H
  let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
  let Y := fun ω => wordRecordModulus M F k n H (cutoffLocalizationRadius M n H ω) ω
  let Z := wordRecordModulus M F k n H δ
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hZ := hdet F hf hb k n δ hδ
  obtain ⟨hx,hxn⟩ := hX F hf hb k n
  have hq : MemLp Q 4 μ := (hQ n).2.2.1
  have hp := lpNorm_mul_four_four_le hx hq
  have hpos (ω) : 0 ≤ X ω := Real.iSup_nonneg fun t => (wordOrbitRecord_bounds M hf hb k n ω t.2).1
  have hxy (ω) : ‖Y ω‖ ≤ (Z + (2/R) • (X*Q)) ω := by
    rw [Real.norm_of_nonneg (wordRecordModulus_bounds M hf hb k n hH _ ω).1]
    change Y ω ≤ Z ω + (2/R)*(X ω*Q ω)
    by_cases h : Q ω ≤ R
    · apply (wordRecordModulus_mono M hf hb k n hH (η := δ) (δ := cutoffLocalizationRadius M n H ω) ?_ ω).trans
      · exact le_add_of_nonneg_right (by positivity [hpos ω, scaledCurrentCutoffGrid_nonneg M n H ω])
      · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        change Q ω + 1 ≤ 2*R
        linarith
    · have hy : Y ω ≤ 2*X ω := by
        apply ciSup_le
        intro t
        exact (wordDifferenceRecord_le_twice_orbit M hf hb k _ n ω t.2.1).trans
          (mul_le_mul_of_nonneg_left (le_ciSup
            (f := fun s : ClockInterval H => wordOrbitRecord M F k n ω s)
            ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hf hb k n ω s.2).2⟩ t) (by norm_num))
      apply hy.trans (le_add_of_nonneg_of_le (wordRecordModulus_bounds M hf hb k n hH _ ω).1 ?_)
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
theorem adaptive_wordRecordModulus_tendsto (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω =>
      wordRecordModulus M F k n H (cutoffLocalizationRadius M n H ω) ω) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := adaptive_wordRecordModulus_le (m := m) M hH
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

end NestedSampling
