module

public import CutoffFluctuationMoment
public import HigherWordRecordMoments
public import EvidenceProjection

/-! # Higher current-cutoff moments on the grid and on the entire horizon (G4.23) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- G4.23's Q_N takes the current live mass after each completed replacement,
including the initial cloud and the last grid time at or below H. -/
def scaledCurrentCutoffGrid (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ j : Fin (completed n H + 1),
    Real.sqrt (population n) * |currentMass M n ω j - r ((j.val:ℝ) / population n)|

theorem measurable_scaledCurrentCutoffGrid (M : Model d) (n : ℕ) (H : ℝ) :
    Measurable (scaledCurrentCutoffGrid M n H) := by
  unfold scaledCurrentCutoffGrid
  simp_rw [← Real.norm_eq_abs]
  exact Measurable.iSup fun j => (((measurable_currentMass M n j).sub_const _).norm).const_mul _

theorem scaledCurrentCutoffGrid_nonneg (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ scaledCurrentCutoffGrid M n H ω :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- G4.35 at the beginning of the actual completed cell. -/
theorem currentMass_sub_remainingWeight_le_grid (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    |currentMass M n ω (completed n t) - remainingWeight n (completed n t)| ≤
      scaledCurrentCutoffGrid M n H ω / Real.sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hj : completed n t ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)
  let j : Fin (completed n H + 1) := ⟨_, Nat.lt_succ_of_le hj⟩
  have he : remainingWeight n (completed n t) = r ((completed n t:ℝ) / population n) := by
    simp [remainingWeight, r, population, neg_div]
  rw [he, le_div_iff₀ (Real.sqrt_pos.mpr hN), mul_comm]
  exact le_ciSup (f := fun i : Fin (completed n H + 1) =>
    Real.sqrt (population n) * |currentMass M n ω i - r ((i.val:ℝ) / population n)|)
    (finite_range _).bddAbove j

/-- The partial cell changes only the reference mass, by at most 1/N. -/
theorem scaledCurrentCutoff_le_grid_add (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    Real.sqrt (population n) * |currentMass M n ω (completed n t) - r t| ≤
      scaledCurrentCutoffGrid M n H ω + 1 / Real.sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hgrid := (le_div_iff₀ (Real.sqrt_pos.mpr hN)).mp
    (currentMass_sub_remainingWeight_le_grid M n ω ht)
  rw [mul_comm] at hgrid
  have hr := remainingWeight_sub_r_bounds n ht.1
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (remainingWeight n (completed n t)) _)
    (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add, abs_of_nonneg hr.1]
  refine add_le_add hgrid ((mul_le_mul_of_nonneg_left hr.2 (Real.sqrt_nonneg _)).trans_eq ?_)
  have hs := Real.sqrt_pos.mpr hN
  field_simp
  exact Real.sq_sqrt hN.le

theorem le_scaledCurrentCutoffSup (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    Real.sqrt (population n) * |currentMass M n ω (completed n t) - r t| ≤
      scaledCurrentCutoffSup M n H ω :=
  le_ciSup (f := fun s : ClockInterval H =>
    Real.sqrt (population n) * |currentMass M n ω (completed n s) - r s|)
    ⟨_,forall_mem_range.mpr fun s => scaledCurrentCutoff_le_grid_add M n ω s.2⟩ ⟨t,ht⟩

theorem scaledCurrentCutoffGrid_le_sup (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    scaledCurrentCutoffGrid M n H ω ≤ scaledCurrentCutoffSup M n H ω := by
  have hN : 0 < population n := by unfold population; positivity
  apply ciSup_le
  intro j
  have hj : (j.val:ℝ) ≤ population n * H :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)).trans (Nat.floor_le (mul_nonneg hN.le hH))
  have ht : (j.val:ℝ) / population n ∈ Icc 0 H :=
    ⟨by positivity, (div_le_iff₀ hN).mpr (by rwa [mul_comm])⟩
  simpa only [completed_grid] using le_scaledCurrentCutoffSup M n ω ht

theorem scaledCurrentCutoffSup_le_grid_add (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    scaledCurrentCutoffSup M n H ω ≤
      scaledCurrentCutoffGrid M n H ω + 1 / Real.sqrt (population n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun s : ClockInterval H => scaledCurrentCutoff_le_grid_add M n ω s.2

/-- The time supremum itself is bounded by the depth-one word maximum,
since the strict-cut rank estimate holds even within a cell. -/
theorem scaledCurrentCutoffSup_le_wordOrbitRecord (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    scaledCurrentCutoffSup M n H ω ≤
      ⨆ t : ClockInterval H, wordOrbitRecord M (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let F (_ : Fin 1) (_ : Point d) := (1:ℝ)
  have hf (i) : Measurable (F i) := measurable_const
  have hb (i x) : |F i x| ≤ 1 := le_of_eq abs_one
  let X (ω : Noise M.toSamplerData n) := ⨆ t : ClockInterval H, wordOrbitRecord M F 1 n ω t
  have hbdd (ω) : BddAbove (range fun t : ClockInterval H => wordOrbitRecord M F 1 n ω t) :=
    ⟨_,forall_mem_range.mpr fun t => (wordOrbitRecord_bounds M hf hb 1 n ω t.2).2⟩
  have hle (ω) (t : ClockInterval H) :
      Real.sqrt (population n) * |currentMass M n ω (completed n t) - r t| ≤ X ω := by
    apply (scaled_currentMass_sub_r_le_strictCutError M n ω t.2.1).trans
    apply le_trans _ (le_ciSup (hbdd ω) t)
    apply ciSup_le
    intro a
    let z : WordOrbitIndex 1 1 := ⟨0,[.cut a],le_rfl⟩
    exact le_wordOrbitRecord M hf hb ω t.2.1 z
  exact ciSup_le (hle ω)

/-- Transfer one moment estimate to both cutoff maxima on the original row. -/
theorem scaledCurrentCutoff_moments_of_word (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {p : ENNReal} {C : ℝ}
    (hword : let X := fun ω => ⨆ t : ClockInterval H,
        wordOrbitRecord M (fun _ : Fin 1 => fun _ => 1) 1 n ω t
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C) :
    MemLp (scaledCurrentCutoffSup M n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (scaledCurrentCutoffSup M n H) p (runLaw M.toSamplerData n) ≤ C ∧
    MemLp (scaledCurrentCutoffGrid M n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (scaledCurrentCutoffGrid M n H) p (runLaw M.toSamplerData n) ≤ C := by
  have hgrid (ω) : ‖scaledCurrentCutoffGrid M n H ω‖ ≤ scaledCurrentCutoffSup M n H ω := by
    rw [Real.norm_of_nonneg (scaledCurrentCutoffGrid_nonneg M n H ω)]
    exact scaledCurrentCutoffGrid_le_sup M n hH ω
  have hsup (ω) : ‖scaledCurrentCutoffSup M n H ω‖ ≤
      ⨆ t : ClockInterval H, wordOrbitRecord M (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hgrid ω))]
    exact scaledCurrentCutoffSup_le_wordOrbitRecord M n hH ω
  have hm := hword.1.mono' (measurable_scaledCurrentCutoffSup M n hH).aestronglyMeasurable
    (ae_of_all _ hsup)
  have hb := (lpNorm_mono_real hword.1 hsup).trans hword.2
  exact ⟨hm,hb,hm.mono' (measurable_scaledCurrentCutoffGrid M n H).aestronglyMeasurable
    (ae_of_all _ hgrid), (lpNorm_mono_real hm hgrid).trans hb⟩

/-- G4.23 at every positive integer order, for both the time supremum
and the completed grid maximum under the original product law. -/
theorem scaledCurrentCutoff_moments_order (M : Model d) (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (scaledCurrentCutoffSup M n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (scaledCurrentCutoffSup M n H) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (scaledCurrentCutoffGrid M n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (scaledCurrentCutoffGrid M n H) p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨C,hC,hword⟩ := wordOrbitRecord_uniform_order (m := 1) M p hp hH
  refine ⟨C*((1:ℝ)+1)^2, by positivity, fun n => scaledCurrentCutoff_moments_of_word M n hH ?_⟩
  simpa only [Nat.cast_one] using hword (fun _ => fun _ => 1)
    (fun _ => measurable_const) (fun _ _ => abs_one.le) 0 rfl 1 n

end NestedSampling
