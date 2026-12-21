module

public import RefreshDifferenceRecord
public import RefreshCutoffMoments
import all AdaptiveWordModulus

/-! # The realized cutoff radius for scheduled rows (G4.33–35)

The strict constraint is a union of rational subradius constraints on each
run. This gives measurability even for a radius chosen from the full row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Adjoining the constant leaf leaves all the old mixed words available.
Thus the recursion can be applied without requiring any of the original
leaves to be constant. -/
theorem wordOrbitRecord_moment_of_adjoin_one [NeZero m]
    {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) {p : ENNReal} {C : ℝ}
    (h : ∀ (G : Fin (m+1) → Point d → ℝ), (∀ i, Measurable (G i)) →
      (∀ i x, |G i x| ≤ 1) → G 0 = (fun _ => 1) →
        let Y := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord G k n ω t
        MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤ C) :
    let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  intro X
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let G : Fin (m+1) → Point d → ℝ := Fin.cons (fun _ => 1) F
  have hg (i) : Measurable (G i) := by
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => simpa [G] using hf i
  have hbg (i x) : |G i x| ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact abs_one.le
    | succ i => simpa [G] using hb i x
  obtain ⟨hm,hn⟩ := h G hg hbg rfl
  have hdom (ω) : ‖X ω‖ ≤ ⨆ t : ClockInterval H, S.wordOrbitRecord G k n ω t := by
    have hx : 0 ≤ X ω := Real.iSup_nonneg fun t : ClockInterval H =>
      (S.wordOrbitRecord_bounds hf hb k n ω t.2).1
    rw [Real.norm_of_nonneg hx]
    apply ciSup_le
    intro t
    apply le_trans _ (le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord G k n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds hg hbg k n ω s.2).2⟩ t)
    apply ciSup_le
    rintro ⟨i,w⟩
    simpa only [wordOrbitTest,G,Fin.cons_succ] using
      S.le_wordOrbitRecord hg hbg ω t.2.1 (⟨i.succ,w⟩ : WordOrbitIndex (m+1) k)
  exact ⟨hm.mono' (S.measurable_wordOrbitRecord_time_sup hf hb k n hH).aestronglyMeasurable
    (ae_of_all _ hdom), (lpNorm_mono_real hm hdom).trans hn⟩

/-- G4.21 for arbitrary nonempty families of bounded Borel leaves in the
unit envelope. The same constant works for every row, depth, and family. -/
theorem wordOrbitRecord_uniform_order_all [NeZero m] (hrev : S.Reversible)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  obtain ⟨C,hC,hword⟩ := S.wordOrbitRecord_uniform_order (m := m+1) hrev p hp hH
  exact ⟨C,hC,fun _ hf hb k n => S.wordOrbitRecord_moment_of_adjoin_one hf hb k n hH
    (fun G hg hbg h₀ => hword G hg hbg 0 h₀ k n)⟩

/-- The time and word supremum at a possibly run-dependent strict radius. -/
def wordRecordModulus (F : Fin m → Point d → ℝ) (k n : ℕ) (H : ℝ)
    (δ : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, S.wordDifferenceRecord F k 0 δ n ω t

/-- G4.33 uses the maximum over completed grid events of the current cutoff. -/
def cutoffLocalizationRadius (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  (S.scaledCurrentCutoffGrid n H ω + 1)/sqrt (population n)

variable [NeZero m] {F : Fin m → Point d → ℝ}
  (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
include hf hb

theorem wordRecordModulus_bounds (k n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (δ : ℝ) (ω : Noise M.toSamplerData n) :
    S.wordRecordModulus F k n H δ ω ∈ Icc 0 (2*sqrt (population n)*(1+H)*2) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ⟨Real.iSup_nonneg fun t => (S.wordDifferenceRecord_bounds hf hb k 0 δ n ω t.2).1,
    ciSup_le fun t => (S.wordDifferenceRecord_bounds hf hb k 0 δ n ω t.2).2⟩

theorem wordRecordModulus_mono (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) {δ η : ℝ} (hle : δ ≤ η)
    (ω : Noise M.toSamplerData n) : S.wordRecordModulus F k n H δ ω ≤ S.wordRecordModulus F k n H η ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  apply ciSup_le
  intro t
  exact (S.wordDifferenceRecord_mono_radius hf hb k 0 hle n ω t.2.1).trans
    (le_ciSup (f := fun s : ClockInterval H => S.wordDifferenceRecord F k 0 η n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.wordDifferenceRecord_bounds hf hb k 0 η n ω s.2).2⟩ t)

/-- Every finite pair strictly inside a realized radius fits inside a rational
subradius. This equality holds separately on each realized run for every radius. -/
theorem wordRecordModulus_eq_rat (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) (δ : ℝ)
    (ω : Noise M.toSamplerData n) :
    S.wordRecordModulus F k n H δ ω =
      ⨆ q : ℚ, if (q:ℝ) < δ then S.wordRecordModulus F k n H q ω else 0 := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let f (q : ℚ) := if (q:ℝ) < δ then S.wordRecordModulus F k n H q ω else 0
  have hq (q : ℚ) : f q ≤ S.wordRecordModulus F k n H δ ω := by
    dsimp only [f]
    split_ifs with h
    · exact S.wordRecordModulus_mono hf hb k n hH h.le ω
    · exact (S.wordRecordModulus_bounds hf hb k n hH _ ω).1
  refine le_antisymm (ciSup_le fun t => ciSup_le fun z => ?_) (ciSup_le hq)
  obtain ⟨q,hδ,hw⟩ := exists_rat_subradius z.body _ z.close
  let z' : WordDifferenceIndex m k 0 q := ⟨z.leaf,z.prefix,z.body,z.hp,z.hk,hw⟩
  have ht := S.le_wordDifferenceRecord hf hb ω t.2.1 z'
  have hle := le_ciSup (f := fun s : ClockInterval H => S.wordDifferenceRecord F k 0 q n ω s)
    ⟨_,forall_mem_range.mpr fun s => (S.wordDifferenceRecord_bounds hf hb k 0 q n ω s.2).2⟩ t
  apply (ht.trans hle).trans
  have hh := le_ciSup (f := f) ⟨_,forall_mem_range.mpr hq⟩ q
  change S.wordRecordModulus F k n H q ω ≤ _
  simpa only [f, ite_eq_left hδ] using hh

theorem measurable_wordRecordModulus_of_radius (k n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {radius : Noise M.toSamplerData n → ℝ} (hr : Measurable radius) :
    Measurable (fun ω => S.wordRecordModulus F k n H (radius ω) ω) := by
  rw [show (fun ω => S.wordRecordModulus F k n H (radius ω) ω) =
    (fun ω => ⨆ q : ℚ, if (q:ℝ) < radius ω then S.wordRecordModulus F k n H q ω else 0) from
      funext fun ω => S.wordRecordModulus_eq_rat hf hb k n hH _ ω]
  exact Measurable.iSup fun q : ℚ => Measurable.ite (measurableSet_lt measurable_const hr)
    (S.measurable_wordDifferenceRecord_time_sup hf hb k 0 q n hH) measurable_const

theorem le_wordRecordModulus {k n : ℕ} {δ H t : ℝ} {ω : Noise M.toSamplerData n}
    (ht : t ∈ Icc 0 H) (z : WordDifferenceIndex m k 0 δ) :
    |S.centeredRecord n ω t (S.wordDifferenceTest F z)| ≤ S.wordRecordModulus F k n H δ ω :=
  (S.le_wordDifferenceRecord hf hb ω ht.1 z).trans (le_ciSup
    (f := fun s : ClockInterval H => S.wordDifferenceRecord F k 0 δ n ω s)
    ⟨_,forall_mem_range.mpr fun s => (S.wordDifferenceRecord_bounds hf hb k 0 δ n ω s.2).2⟩ ⟨t,ht⟩)

omit [NeZero m] hf hb in
theorem abs_currentMass_sub_r_lt_cutoffLocalizationRadius (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) :
    |S.currentMass n ω (completed n s) - r s| < S.cutoffLocalizationRadius n H ω := by
  have hN : 1 < population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hroot : 1 < sqrt (population n) := by simpa using sqrt_lt_sqrt zero_le_one hN
  apply (lt_div_iff₀ (zero_lt_one.trans hroot)).mpr
  rw [mul_comm]
  exact (S.scaledCurrentCutoff_le_grid_add n ω hs).trans_lt
    (add_lt_add_right ((div_lt_one (zero_lt_one.trans hroot)).mpr hroot) _)

theorem adaptive_wordRecordModulus_memLp (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (fun ω => S.wordRecordModulus F k n H (S.cutoffLocalizationRadius n H ω) ω) 2
      (runLaw M.toSamplerData n) := by
  apply MemLp.of_bound (C := 2*sqrt (population n)*(1+H)*2)
  · exact (S.measurable_wordRecordModulus_of_radius hf hb k n hH
      (((S.measurable_scaledCurrentCutoffGrid n H).add_const 1).div_const _)).aestronglyMeasurable
  · exact ae_of_all _ fun ω => (Real.norm_of_nonneg (S.wordRecordModulus_bounds hf hb k n hH _ ω).1).trans_le
      (S.wordRecordModulus_bounds hf hb k n hH _ ω).2

end NestedSampling.RefreshSchedule
