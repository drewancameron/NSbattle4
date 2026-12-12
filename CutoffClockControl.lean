module

public import CutoffMassCompanion
public import RecordCutPolygonTightness
public import PositiveCutoffs

/-! # Physical cutoff and clock control for G5.47–51 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H t : ℝ}

/-- The physical mass coordinate at the last completed event. -/
def cutoffAt (M : Model d) (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) : ℝ :=
  match h with
  | .current => currentMass M n ω (completed n t)
  | .revealed => revealedMass M n ω (completed n t)

theorem fluctuation_clockCoord (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    fluctuation M F n ω t (clockCoord h) = sqrt (population n) * (-log (cutoffAt M h n ω t) - t) := by
  cases h <;> rfl

theorem fluctuation_massCoord (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    fluctuation M F n ω t (massCoord h) = sqrt (population n) * (cutoffAt M h n ω t - r t) := by
  cases h <;> rfl

theorem clockError_eq_cutoffAt (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    clockError M F h n ω t = sqrt (population n) * (-log (cutoffAt M h n ω t) - t) +
      sqrt (population n) * (cutoffAt M h n ω t - r t) / r t := by
  cases h <;> rfl

/-- The terminal current mass is a lower bound for both paths. -/
theorem cutoffAt_bounds (M : Model d) (h : CutoffKind) (n : ℕ)
    (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H) :
    cutoffAt M h n ω t ∈ Icc (currentMass M n ω (completed n H)) 1 := by
  have hle := antitone_currentMass M n ω (show completed n t ≤ completed n H from
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity)))
  cases h with
  | current => exact ⟨hle,(currentMass_bounds M n ω _).2⟩
  | revealed =>
    exact ⟨hle.trans (sub_nonneg.mp (revealed_sub_current_le_initialSpacing M n ω _).1),
      (antitone_revealedMass M n ω (Nat.zero_le _)).trans (by simp [revealedMass])⟩

theorem neg_log_cutoffAt_bounds (M : Model d) (h : CutoffKind) (n : ℕ)
    (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H)
    (hp : 0 < currentMass M n ω (completed n H)) :
    -log (cutoffAt M h n ω t) ∈ Icc 0 (-log (currentMass M n ω (completed n H))) := by
  obtain ⟨hl,hu⟩ := cutoffAt_bounds M h n ω ht
  exact ⟨neg_nonneg.mpr (log_nonpos (hp.le.trans hl) hu), neg_le_neg (log_le_log hp hl)⟩

theorem ae_neg_log_cutoffAt_bounds (M : Model d) (n : ℕ) (H : ℝ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ h (t : ClockInterval H),
      -log (cutoffAt M h n ω t) ∈ Icc 0 (-log (currentMass M n ω (completed n H))) := by
  filter_upwards [positiveCutoffs M n] with ω hω h t
  exact neg_log_cutoffAt_bounds M h n ω t.2 (hω _).1

/-- The revealed path agrees with the current path one mesh earlier,
except on the initial cell where the revealed mass is exactly one. -/
theorem scaled_cutoffAt_sub_r_le (M : Model d) (h : CutoffKind) (n : ℕ)
    (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H) :
    sqrt (population n) * |cutoffAt M h n ω t - r t| ≤ scaledCurrentCutoffSup M n H ω + 2 := by
  have hc := le_scaledCurrentCutoffSup M n ω ht
  have h0 : 0 ≤ scaledCurrentCutoffSup M n H ω :=
    (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)).trans hc
  have hn : 1 ≤ population n := by unfold population; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hp : 0 < population n := by linarith
  have hs : sqrt (population n) * (1 / population n) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
    exact sqrt_le_self_iff.mpr (Or.inr hn)
  cases h with
  | current => exact hc.trans (le_add_of_nonneg_right (by norm_num))
  | revealed =>
    rw [cutoffAt,revealedMass_completed_shift]
    split_ifs with he
    · have hr : |1 - r t| ≤ 1 / population n := by
        rw [abs_of_nonneg (a := 1 - r t) (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)))]
        unfold r
        linarith [add_one_le_exp (-t)]
      exact (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)).trans (by linarith)
    · let s := t - 1 / population n
      have hst : s ≤ t := sub_le_self _ (by positivity)
      have hs0 : 0 ≤ s := sub_nonneg.mpr (le_of_not_gt he)
      have hr : |r s - r t| ≤ 1 / population n := by
        rw [abs_of_nonneg (a := r s - r t) (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hst)))]
        have ht' : r t = r s * exp (-(1 / population n)) := by
          unfold r s
          rw [← exp_add]
          congr 1
          ring
        rw [ht',← mul_one_sub]
        exact (mul_le_mul_of_nonneg_left
          (show 1 - exp (-(1 / population n)) ≤ 1 / population n by
            linarith [add_one_le_exp (-(1 / population n))]) (exp_pos _).le).trans
          (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr hs0)))
      apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (r s) _) (sqrt_nonneg _)).trans
      rw [mul_add]
      exact add_le_add (le_scaledCurrentCutoffSup M n ω (show s ∈ Icc 0 H from
        ⟨hs0,hst.trans ht.2⟩)) ((mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)).trans (by linarith))

theorem measurable_cutoffAt (M : Model d) (h : CutoffKind) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => cutoffAt M h n ω t) := by
  cases h with
  | current => exact measurable_currentMass M n _
  | revealed =>
    simp only [cutoffAt,revealedMass_completed_shift]
    split_ifs
    · exact measurable_const
    · exact measurable_currentMass M n _

theorem eventually_cutoffAt_eq_right (M : Model d) (h : CutoffKind) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, cutoffAt M h n ω s = cutoffAt M h n ω t := by
  filter_upwards [eventually_completed_eq_right n t] with s hs
  cases h <;> simp only [cutoffAt,hs]

theorem continuousWithinAt_clockCoord_right (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    ContinuousWithinAt (fun s => fluctuation M F n ω s (clockCoord h)) (Ici t) t := by
  have he : Tendsto (fun s => -log (cutoffAt M h n ω s)) (𝓝[≥] t)
      (𝓝 (-log (cutoffAt M h n ω t))) :=
    tendsto_const_nhds.congr' ((eventually_cutoffAt_eq_right M h n ω t).mono fun _ hs =>
      congrArg (fun x => -log x) hs.symm)
  simp only [fluctuation_clockCoord]
  exact (he.sub continuousWithinAt_id.tendsto).const_mul _

/-- The range of completed events is finite even on exceptional configurations
where a mass can vanish. This bound is used only for Borel measurability. -/
theorem bddAbove_clockCoord (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H => |fluctuation M F n ω t (clockCoord h)|) := by
  let Q := match h with
    | .current => currentMass M n ω
    | .revealed => revealedMass M n ω
  let L (k : Fin (completed n H + 1)) := |-log (Q k)|
  obtain ⟨B,hB⟩ := (finite_range L).bddAbove
  refine ⟨sqrt (population n) * (B+H),forall_mem_range.mpr fun t => ?_⟩
  have hk : completed n t ≤ completed n H :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity))
  have he : cutoffAt M h n ω t = Q (completed n t) := by cases h <;> rfl
  rw [fluctuation_clockCoord,he,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (abs_sub _ _).trans (add_le_add
    (hB (mem_range_self (⟨_,Nat.lt_succ_of_le hk⟩ : Fin (completed n H+1))))
    ((abs_of_nonneg t.2.1).le.trans t.2.2))

theorem bddAbove_clockError (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H => |clockError M F h n ω t|) := by
  obtain ⟨B,hB⟩ := bddAbove_clockCoord M F h n H ω
  refine ⟨B + (scaledCurrentCutoffSup M n H ω + 2) / r H,forall_mem_range.mpr fun t => ?_⟩
  apply (abs_add_le ..).trans
  apply add_le_add (hB (mem_range_self t))
  rw [abs_div,fluctuation_massCoord,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_pos (show 0 < r t from exp_pos _)]
  exact (div_le_div_of_nonneg_left (mul_nonneg (sqrt_nonneg _) (abs_nonneg _))
    (show 0 < r H from exp_pos _) (exp_le_exp.mpr (neg_le_neg t.2.2))).trans
    (div_le_div_of_nonneg_right (scaled_cutoffAt_sub_r_le M h n ω t.2) (exp_pos _).le)

theorem measurable_sup_clockError (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (hH : 0 ≤ H) : Measurable (supError H (clockError M F h n)) := by
  apply measurable_supError_of_right hH
  · intro t _
    have hm := measurable_cutoffAt M h n t
    simp only [clockError_eq_cutoffAt]
    exact (((Real.measurable_log.comp hm).neg.sub_const _).const_mul _).add
      (((hm.sub_const _).const_mul _).div_const _)
  · intro ω t _
    have ht : Tendsto (cutoffAt M h n ω) (𝓝[≥] t) (𝓝 (cutoffAt M h n ω t)) :=
      tendsto_const_nhds.congr' ((eventually_cutoffAt_eq_right M h n ω t).mono fun _ hs => hs.symm)
    have hr : Tendsto r (𝓝[≥] t) (𝓝 (r t)) :=
      (show Continuous r by unfold r; fun_prop).continuousWithinAt
    have hm : Tendsto (fun s => fluctuation M F n ω s (massCoord h)) (𝓝[≥] t)
        (𝓝 (fluctuation M F n ω t (massCoord h))) := by
      simp only [fluctuation_massCoord]
      exact (ht.sub hr).const_mul _
    exact (continuousWithinAt_clockCoord_right M F h n ω t).tendsto.add
      (hm.div hr (exp_pos _).ne')
  · intro ω
    obtain ⟨B,hB⟩ := bddAbove_clockError M F h n H ω
    exact ⟨B,fun t ht => hB (mem_range_self (⟨t,ht⟩ : ClockInterval H))⟩

theorem measurable_sup_clock_sub_cut (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (hH : 0 ≤ H) :
    Measurable (supError H (fun ω t => fluctuation M F n ω t (clockCoord h) -
      fluctuation M F n ω t (.cut F.oneIndex))) := by
  apply measurable_supError_of_right hH
  · intro t _
    simp only [fluctuation_clockCoord]
    exact ((((Real.measurable_log.comp (measurable_cutoffAt M h n t)).neg.sub_const _).const_mul _).sub
      (measurable_recordCutValue M F n t (.inr F.oneIndex)))
  · intro ω t ht
    exact (continuousWithinAt_clockCoord_right M F h n ω t).sub
      (continuousWithinAt_recordCutValue M F n ω (.inr F.oneIndex) t ht.1)
  · intro ω
    obtain ⟨B,hB⟩ := bddAbove_clockCoord M F h n H ω
    obtain ⟨C,hC⟩ := recordCut_raw_bound M F n H (.inr F.oneIndex)
    exact ⟨B+C,fun t ht => (abs_sub _ _).trans (add_le_add
      (hB (mem_range_self (⟨t,ht⟩ : ClockInterval H))) (hC ω ⟨t,ht⟩))⟩

end NestedSampling
