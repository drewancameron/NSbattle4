module

public import CenteredWordDifferenceRecursion
public import OrbitDepthClosure

/-! # Centered record modulus for strictly close mixed words (G4.32) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d m : ℕ}

theorem sq_le_sourcePsi {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ε^2 ≤ sourcePsi ε := by
  have hs : 1 ≤ sqrt (1-log ε) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1-log ε by linarith [Real.log_nonpos hε hε'])
  rw [sq, sourcePsi]
  exact mul_le_mul_of_nonneg_left (hε'.trans hs) hε

private theorem log_cost_le (n : ℕ) :
    (1+log (population n))/sqrt (population n) ≤ sourceRho n := by
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg (population n))
  change 1+log (population n) ≤ (1+log (population n))^2
  nlinarith [Real.log_nonneg hN]

private theorem prefix_cost (k j : ℕ) {x y B C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    B*(((k:ℝ)+j+1)*x+((k:ℝ)+j+1)^2*y)+C*(x+y) ≤
      (B+C)*((k:ℝ)+1)^2*(x+y)*((j:ℝ)+1)^2 := by
  let z := ((k:ℝ)+1)*((j:ℝ)+1)
  have hz : (k:ℝ)+j+1 ≤ z := by
    unfold z
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) j)]
  have h1 : 1 ≤ z := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have h2 : z ≤ z^2 := by nlinarith
  calc
    _ ≤ B*(z^2*x+z^2*y) + C*(z^2*(x+y)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (hz.trans h2) hx)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 2) hy)) hB)
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (add_nonneg hx hy) (h1.trans h2)) hC)
    _ = _ := by unfold z; ring

/-- Fix the underlying row before expanding the recursion. The depth limit
only needs a finite row envelope U, with no uniform bound over rows. -/
private theorem centered_depth_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H U B : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (D : ℕ → Ω → ℝ → ℝ) (A : ℕ → Ω → ℝ)
    (hX : Measurable (fun ω => ⨆ t : ClockInterval H, D 0 ω t))
    (hD : ∀ j ω t, t ∈ Icc 0 H → 0 ≤ D j ω t ∧ D j ω t ≤ U)
    (hI : ∀ j ω t, t ∈ Icc 0 H → IntervalIntegrable (D j ω) volume 0 t)
    (hrec : ∀ j ω t, t ∈ Icc 0 H → D j ω t ≤ A j ω + ∫ s in 0..t, D (j+1) ω s)
    (hA : ∀ j, MemLp (A j) 2 μ ∧ lpNorm (A j) 2 μ ≤ B*((j:ℝ)+1)^2) :
    let X := fun ω => ⨆ t : ClockInterval H, D 0 ω t
    MemLp X 2 μ ∧ lpNorm X 2 μ ≤ exp H*(B*(1+2*H+H^2+H)) := by
  intro X
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have h : ∀ j ω t, t ∈ Icc 0 H → D j ω t ≤ |A j ω| + 1 * ∫ s in 0..t, D (j+1) ω s := by
    intro j ω t ht
    rw [one_mul]
    exact (hrec j ω t ht).trans (add_le_add_left (le_abs_self _) _)
  have hh := lpNorm_le_of_orbit_depth_expansion μ hH hU hB (le_refl (0:ℝ)) 0 X
    hX.aestronglyMeasurable (fun j ω => |A j ω|) (fun j => (hA j).1.abs)
  have hb (j) : lpNorm (fun ω => |A j ω|) 2 μ ≤ B*((j:ℝ)+1)^2+0 := by
    rw [lpNorm_fun_abs (hA j).1.aestronglyMeasurable, add_zero]
    exact (hA j).2
  refine (show _ → _ from fun hex => by simpa using hh hb hex) ?_
  intro k ω
  have hx : 0 ≤ X ω := Real.iSup_nonneg fun t : ClockInterval H => (hD 0 ω t t.2).1
  rw [abs_of_nonneg hx]
  apply ciSup_le
  intro t
  have hw (i : ℕ) : orbitDepthWeight 1 t i ≤ orbitDepthWeight H 1 i := by
    unfold orbitDepthWeight
    rw [one_mul,mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ t.2.1 t.2.2 i) (by positivity)
  refine (orbit_depth_expansion zero_le_one (fun j => D j ω) (fun j => |A j ω|)
    (fun j s hs => (hD j ω s hs).2) (fun j => hI j ω) (fun j => h j ω) 0 k t.2).trans ?_
  exact add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hw k) hU)


theorem wordDifferenceRecord_time_sup_eq [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) (δ : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H : ℝ} (hH : 0 ≤ H)
    (s : ℕ → ClockInterval H) (hs : DenseRange s) :
    (⨆ t : ClockInterval H, wordDifferenceRecord M F k j δ n ω t) =
      ⨆ i, wordDifferenceRecord M F k j δ n ω (s i) := by
  let L := fun t : ClockInterval H => wordDifferenceRecord M F k j δ n ω t
  let b := ⨆ i, L (s i)
  have h (t : ClockInterval H) := (wordDifferenceRecord_bounds M hF hb k j δ n ω t.2).2
  have hs' : BddAbove (range (fun i => L (s i))) := ⟨_,forall_mem_range.mpr (fun i => h (s i))⟩
  let : Nonempty (ClockInterval H) := ⟨s 0⟩
  change (⨆ t, L t) = b
  apply le_antisymm
  · apply ciSup_le
    intro t
    exact hs.induction_on (p := fun t => L t ≤ b) t
      ((lowerSemicontinuous_wordDifferenceRecord M hF hb k j δ n ω hH).isClosed_preimage b)
      (fun i => le_ciSup (f := fun i => L (s i)) hs' i)
  · exact ciSup_le fun i => le_ciSup (f := L) ⟨_,forall_mem_range.mpr h⟩ (s i)

theorem measurable_wordDifferenceRecord_time_sup [NeZero m] (M : Model d)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (k j : ℕ) (δ : ℝ) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun ω => ⨆ t : ClockInterval H, wordDifferenceRecord M F k j δ n ω t) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (ClockInterval H)
  simp_rw [fun ω => wordDifferenceRecord_time_sup_eq M hF hb k j δ n ω hH s hs]
  exact Measurable.iSup fun i =>
    (measurable_wordDifferenceRecord M hF hb k j δ n H).comp (f := Prod.mk (s i)) measurable_prodMk_left

/-- G4.32 on the original row, uniformly over the depth, radius, row and
nonempty family of Borel leaves in the unit envelope. -/
theorem wordDifferenceRecord_modulus [NeZero m] (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k n : ℕ) (δ : ℝ), 0 ≤ δ →
        let X := fun ω => ⨆ t : ClockInterval H, wordDifferenceRecord M F k 0 δ n ω t
        MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
          C*((k:ℝ)+1)^2*(sourcePsi (wordDifferenceRadius M k δ)+sourceRho n) := by
  obtain ⟨B,hB,hsrc⟩ := wordDifferenceSource_moment (m := m) M hH
  obtain ⟨C,hC,herr⟩ := centeredClassError_moment M hH
  refine ⟨exp H*(B+C)*(1+2*H+H^2+H), by positivity, ?_⟩
  intro F hf hb k n δ hδ X
  let ε := wordDifferenceRadius M k δ
  let e := centeredClassError M n H (2*ε^2) 2
  let μ := runLaw M.toSamplerData n
  let A (j : ℕ) := wordDifferenceSource M F k j δ n H + e
  let R := (B+C)*((k:ℝ)+1)^2*(sourcePsi ε+sourceRho n)
  have hε : 0 ≤ ε := wordDifferenceRadius_nonneg M k δ
  have hx := sourcePsi_nonneg hε
  have hy := sourceRho_nonneg n
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨he,he'⟩ := herr n ε
  have he'' : lpNorm e 2 μ ≤ C*(sourcePsi ε + sourceRho n) :=
    he'.trans (mul_le_mul_of_nonneg_left
      (add_le_add (sq_le_sourcePsi hε (min_le_left ..)) (log_cost_le n)) hC)
  have hA (j) : MemLp (A j) 2 μ ∧ lpNorm (A j) 2 μ ≤ R*((j:ℝ)+1)^2 := by
    obtain ⟨hm,hn⟩ := hsrc F hf hb k j n δ hδ
    exact ⟨hm.add he, (lpNorm_add_le hm (by norm_num)).trans
      ((add_le_add hn he'').trans (prefix_cost k j hx hy hB hC))⟩
  obtain ⟨hm,hn⟩ := centered_depth_limit μ hH
    (show 0 ≤ 2*sqrt (population n)*(1+H)*2 by positivity) hR
    (fun j => wordDifferenceRecord M F k j δ n) A
    (measurable_wordDifferenceRecord_time_sup M hf hb k 0 δ n hH)
    (fun j ω _ ht => wordDifferenceRecord_bounds M hf hb k j δ n ω ht)
    (fun j ω _ ht => intervalIntegrable_wordDifferenceRecord M hf hb k j δ n ω ht.1)
    (fun j ω _ ht => wordDifferenceRecord_drift_recursion M hf hb k j hδ n ω ht) hA
  refine ⟨hm, hn.trans_eq ?_⟩
  unfold R ε
  ring

/-- Inclusion of the strict-radius classes is pointwise, including at a realized random radius. -/
theorem wordDifferenceRecord_mono_radius [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k j : ℕ) {δ δ' : ℝ}
    (hδ : δ ≤ δ') (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    wordDifferenceRecord M F k j δ n ω t ≤ wordDifferenceRecord M F k j δ' n ω t := by
  apply ciSup_le
  intro z
  exact le_wordDifferenceRecord M hF hb ω ht
    (⟨z.leaf,z.prefix,z.body,z.hp,z.hk,fun q hq => (z.close q hq).trans_le hδ⟩ :
      WordDifferenceIndex m k j δ')

theorem wordDifferenceRecord_zero_depth [NeZero m] (M : Model d) (F : Fin m → Point d → ℝ)
    (j : ℕ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    wordDifferenceRecord M F 0 j δ n ω t = 0 := by
  have he (z : WordDifferenceIndex m 0 j δ) : wordDifferenceTest M F z = fun _ => 0 := by
    have h : z.body = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z.hk)
    funext x
    simp [wordDifferenceTest,WordDifferenceIndex.leftWord,WordDifferenceIndex.rightWord,h]
  simp [wordDifferenceRecord,he,centeredRecord,recordAt,recordMean,liveMean,fluidRecordMean]


/-- Exact linearity of the physical centered record for bounded measurable tests. -/
theorem centeredRecord_sub_bounded (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    centeredRecord M n ω t (fun x => f x - g x) =
      centeredRecord M n ω t f - centeredRecord M n ω t g := by
  have hsub (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
    integral_sub (.of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf))
      (.of_bound hg.aestronglyMeasurable _ (ae_of_all _ bg))
  have b (x) : |f x - g x| ≤ B+C := (abs_sub ..).trans (add_le_add (bf x) (bg x))
  unfold centeredRecord
  rw [← integral_recordMeasureAt_bounded M n ω ht (f := fun x => f x - g x) (hf.sub hg) b,
    ← integral_recordMeasureAt_bounded M n ω ht hf bf,
    ← integral_recordMeasureAt_bounded M n ω ht hg bg,
    ← integral_fluidRecordLaw, ← integral_fluidRecordLaw M t f, ← integral_fluidRecordLaw M t g,
    hsub, hsub]
  ring

/-- The complement estimate in G4.33 uses the original depth k when no prefix was added. -/
theorem wordDifferenceRecord_le_twice_orbit [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (k : ℕ) (δ : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    wordDifferenceRecord M F k 0 δ n ω t ≤ 2*wordOrbitRecord M F k n ω t := by
  apply ciSup_le
  intro z
  have hp : z.prefix = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z.hp)
  let l : WordOrbitIndex m k := ⟨z.leaf,z.leftWord,by simpa [WordDifferenceIndex.leftWord,hp] using z.hk⟩
  let r : WordOrbitIndex m k := ⟨z.leaf,z.rightWord,by simpa [WordDifferenceIndex.rightWord,hp] using z.hk⟩
  obtain ⟨hl,bl⟩ := wordOrbitTest_properties M hF hb l
  obtain ⟨hr,br⟩ := wordOrbitTest_properties M hF hb r
  change |centeredRecord M n ω t (fun x => wordOrbitTest M F l x - wordOrbitTest M F r x)| ≤ _
  rw [centeredRecord_sub_bounded M n ω ht hl hr bl br, two_mul]
  exact (abs_sub ..).trans (add_le_add (le_wordOrbitRecord M hF hb ω ht l)
    (le_wordOrbitRecord M hF hb ω ht r))

end NestedSampling
