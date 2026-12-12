module

public import ClockCompanion

/-! # Uniform path moments of both masses and logarithmic clocks (G5.44, G5.51, G5.65) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

private theorem abs_mass_bound (M : Model d) (F : Tests M m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    |fluctuation M F n ω t (massCoord h)| ≤ scaledCurrentCutoffSup M n H ω + 2 := by
  rw [fluctuation_massCoord,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact scaled_cutoffAt_sub_r_le M h n ω t.2

/-- G5.44 for the original-row current and revealed mass paths, from row zero. -/
theorem mass_sup_moment_order (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => fluctuation M F n ω t (massCoord h))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨C,_,hC⟩ := scaledCurrentCutoff_moments_order M p hp hH
  refine ⟨C+2,fun n => ?_⟩
  let Q := scaledCurrentCutoffSup M n H
  let X := supError H (fun ω t => fluctuation M F n ω t (massCoord h))
  have hm : Measurable X := by
    apply measurable_supError_of_right hH
    · intro t _
      simp only [fluctuation_massCoord]
      exact ((measurable_cutoffAt M h n t).sub_const _).const_mul _
    · intro ω t _
      have hq : Tendsto (cutoffAt M h n ω) (𝓝[≥] t) (𝓝 (cutoffAt M h n ω t)) :=
        tendsto_const_nhds.congr' ((eventually_cutoffAt_eq_right M h n ω t).mono fun _ hs => hs.symm)
      simp only [fluctuation_massCoord]
      exact (hq.sub (continuous_exp.comp continuous_id.neg).continuousWithinAt.tendsto).const_mul _
    · exact fun ω => ⟨_,fun t ht => abs_mass_bound M F h n ω ⟨t,ht⟩⟩
  let K := fun _ : Noise M.toSamplerData n => (2:ℝ)
  have hdom (ω) : ‖X ω‖ ≤ (Q+K) ω := by
    have hn : 0 ≤ X ω := Real.iSup_nonneg (fun _ : ClockInterval H => abs_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact ciSup_le (abs_mass_bound M F h n ω)
  have hmem := (hC n).1.add (memLp_const (2:ℝ))
  refine ⟨hmem.mono' hm.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hmem hdom).trans ((lpNorm_add_le (hC n).1 (by exact_mod_cast hp)).trans ?_)⟩
  apply add_le_add (hC n).2.1
  change lpNorm (fun _ : Noise M.toSamplerData n => (2:ℝ)) p (runLaw M.toSamplerData n) ≤ 2
  simp [hp.ne']

/-- The unlocalized Taylor remainder and the mass supremum bound both clocks
in every positive integer moment on the original coupling. -/
theorem clock_sup_moment_order (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => fluctuation M F n ω t (clockCoord h))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨C,hC⟩ := mass_sup_moment_order M F hH h p hp
  obtain ⟨D,hD,hT⟩ := clockTaylor_moment M F hH h p hp
  refine ⟨D + exp H * C, fun n => ?_⟩
  let A := supError H (fun ω t => fluctuation M F n ω t (massCoord h))
  let T := supError H (clockError M F h n)
  let X := supError H (fun ω t => fluctuation M F n ω t (clockCoord h))
  have hm : Measurable X := by
    apply measurable_supError_of_right hH
    · intro t _
      simp only [fluctuation_clockCoord]
      exact (((measurable_cutoffAt M h n t).log.neg.sub_const _).const_mul _)
    · exact fun ω t _ => continuousWithinAt_clockCoord_right M F h n ω t
    · intro ω
      obtain ⟨K,hK⟩ := bddAbove_clockCoord M F h n H ω
      exact ⟨K,fun t ht => hK (mem_range_self (⟨t,ht⟩ : ClockInterval H))⟩
  have hdom (ω) : ‖X ω‖ ≤ (T + exp H • A) ω := by
    have hn : 0 ≤ X ω := Real.iSup_nonneg (fun _ : ClockInterval H => abs_nonneg _)
    rw [Real.norm_of_nonneg hn]
    apply ciSup_le
    intro t
    have ha : |fluctuation M F n ω t (massCoord h)| ≤ A ω :=
      le_ciSup (f := fun s : ClockInterval H => |fluctuation M F n ω s (massCoord h)|)
        ⟨_,forall_mem_range.mpr (abs_mass_bound M F h n ω)⟩ t
    have heq : fluctuation M F n ω t (clockCoord h) = clockError M F h n ω t -
        fluctuation M F n ω t (massCoord h) * exp t := by simp [clockError,r,div_eq_mul_inv,exp_neg]
    change |fluctuation M F n ω t (clockCoord h)| ≤ T ω + exp H * A ω
    rw [heq]
    apply (abs_sub ..).trans (add_le_add (le_ciSup (bddAbove_clockError M F h n H ω) t) ?_)
    rw [abs_mul,abs_of_pos (exp_pos _),mul_comm]
    exact mul_le_mul (exp_le_exp.mpr t.2.2) ha (abs_nonneg _) (exp_pos _).le
  have hmem := (hT n).1.add ((hC n).1.const_smul (exp H))
  refine ⟨hmem.mono' hm.aestronglyMeasurable (ae_of_all _ hdom), (lpNorm_mono_real hmem hdom).trans
    ((lpNorm_add_le (hT n).1 (by exact_mod_cast hp)).trans (add_le_add ?_ ?_))⟩
  · apply (hT n).2.trans (div_le_self hD _)
    exact (Real.one_le_sqrt).mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hC n).2 (exp_pos _).le

end NestedSampling
