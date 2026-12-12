module

public import RecordCoordinateMoment

/-! # Root-scale current cutoff on the full physical horizon (G3.46) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- The current live maximum is Borel in the row noise after every completed event. -/
theorem measurable_currentMass (M : Model d) (n k : ℕ) :
    Measurable (fun ω => currentMass M n ω k) := by
  let f (i : Label n) (ω : Noise M.toSamplerData n) := M.mass (live M.toSamplerData n ω k i)
  have hf (i : Label n) : Measurable (f i) :=
    M.measurable_mass.comp ((measurable_pi_apply i).comp (measurable_live M.toSamplerData n k))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty f ω).symm

/-- The current cutoff stays at its last completed value on a partial cell,
while the deterministic reference continues to evolve. -/
def scaledCurrentCutoffSup (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, Real.sqrt (population n) * |currentMass M n ω (completed n t) - r t|

theorem measurable_scaledCurrentCutoffSup (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (scaledCurrentCutoffSup M n H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let J := ⌈population n * H⌉₊
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t, Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity))))⟩
  let F (v : Fin (J+1) → ℝ) := ⨆ t : ClockInterval H, Real.sqrt (population n) * |v (i t) - r t|
  have hm : LowerSemicontinuous F := by
    apply lowerSemicontinuous_ciSup
    · intro v
      let B := Finset.univ.sup' Finset.univ_nonempty fun k => |v k|
      refine ⟨Real.sqrt (population n) * (B+1), forall_mem_range.mpr fun t => ?_⟩
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply (abs_sub _ _).trans (add_le_add (Finset.le_sup' (fun k => |v k|) (Finset.mem_univ (i t))) ?_)
      rw [r,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr t.2.1
    · intro t
      exact Continuous.lowerSemicontinuous (by fun_prop)
  let V (ω : Noise M.toSamplerData n) (k : Fin (J+1)) := currentMass M n ω k
  have hV : Measurable V := Measurable.of_eval fun (k : Fin (J+1)) => measurable_currentMass M n k
  exact hm.measurable.comp (f := V) hV

/-- G3.46 under the actual row law. The strict-cut rank inequality applies also
inside a partial cell, so the same depth-one constant works over the full horizon. -/
theorem scaledCurrentCutoffSup_moment (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (scaledCurrentCutoffSup M n H) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (scaledCurrentCutoffSup M n H) 2 (runLaw M.toSamplerData n) ≤
        wordRecordMomentBound M H 1 1 := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let F (_ : Fin 1) (_ : Point d) := (1:ℝ)
  have hf (i) : Measurable (F i) := measurable_const
  have hb (i x) : |F i x| ≤ 1 := le_of_eq abs_one
  let X (ω : Noise M.toSamplerData n) := ⨆ t : ClockInterval H, wordOrbitRecord M F 1 n ω t
  obtain ⟨hm,hL⟩ := wordOrbitRecord_uniform M hf hb 0 rfl 1 n hH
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
  have hnorm (ω) : ‖scaledCurrentCutoffSup M n H ω‖ ≤ X ω := by
    have h₀ : 0 ≤ scaledCurrentCutoffSup M n H ω :=
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans
        (le_ciSup (f := fun t : ClockInterval H => Real.sqrt (population n) * |currentMass M n ω (completed n t) - r t|)
          ⟨X ω,forall_mem_range.mpr (hle ω)⟩ (⟨0,le_rfl,hH⟩ : ClockInterval H))
    rw [Real.norm_eq_abs,abs_of_nonneg h₀]
    exact ciSup_le (hle ω)
  exact ⟨hm.mono' (measurable_scaledCurrentCutoffSup M n hH).aestronglyMeasurable (ae_of_all _ hnorm),
    (lpNorm_mono_real hm hnorm).trans hL⟩

end NestedSampling
