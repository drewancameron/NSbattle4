module

public import ParticleLateUniform
public import ParticleLateIndex

/-! # Exponential decay of late fluctuations for bounded Borel marks

The starting event is N times the integer horizon l. The bound is
uniform in the row, deterministic test and end of the window. Only the
supremum over the events of that window is inside the norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}

private theorem grid_div (S : RefreshSchedule M) (f : Point d → ℝ) (c : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal S (fun x => f x / c) n ω k = gridTotal S f n ω k / c := by
  simp only [gridTotal,RefreshSchedule.liveMean,← mul_div_assoc,← Finset.sum_div,add_div]
  ring

private theorem gap_rescale (S : RefreshSchedule M) (bf : ∀ x, |f x| ≤ B)
    {c : ℝ} (hc : 0 < c) (n j k : ℕ) (ω : Noise M.toSamplerData n) :
    lateGap S f n j k ω ≤ c * lateGap S (fun x => f x / c) n j k ω := by
  have bg x : |f x / c| ≤ B / c := by
    rw [abs_div,abs_of_pos hc]
    exact div_le_div_of_nonneg_right (bf x) hc.le
  apply ciSup_le
  intro i
  split
  · next hi =>
      have ht := le_lateGap S bg ω hi.1 hi.2
      rw [grid_div,grid_div,← sub_div,← mul_div_assoc,abs_div,abs_of_pos hc,div_le_iff₀' hc] at ht
      exact ht
  · apply mul_nonneg hc.le
    exact Real.iSup_nonneg fun _ => by split <;> first | exact abs_nonneg _ | exact le_rfl

private theorem exp_half : Tendsto (fun l : ℕ => Real.exp (-(l:ℝ)/2)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_div'] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))

variable {S : RefreshSchedule M}

/-- No restriction on the upper endpoint of the window or on population. -/
theorem ScheduleBound.late_rate (h : ScheduleBound S C) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ l : ℕ in atTop, ∀ n k : ℕ, ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ B) →
      L2Cap (runLaw M.toSamplerData n) (lateGap S f n (completed n l) k)
        (D * Real.exp (-(l:ℝ)/2)) := by
  obtain ⟨K,hK,hk⟩ := h.total_control
  have hC := h.pos
  let c := |B|+1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c*2*(10+10*C)*(1+K),by positivity,?_⟩
  filter_upwards [exp_half.eventually_lt_const (half_pos (show 0 < r 1 from Real.exp_pos _))]
    with l hl
  intro n k f hf bf
  let η := 2 * Real.exp (-(l:ℝ)/2)
  have he : η ∈ Icc (0:ℝ) (r 1) := ⟨by unfold η; positivity,by unfold η; linarith⟩
  have hv : 2 * remainingWeight n (completed n l) ≤ η^2 := by
    rw [remainingWeight_integer]
    unfold η
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
    linarith [Real.exp_pos (-(l:ℝ))]
  have bg x : |f x / c| ≤ 1 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    exact (bf x).trans (by unfold c; linarith [le_abs_self B])
  have hr : 0 < Real.sqrt (population n) := by unfold population; positivity
  have ht := TotalControl.scheduled_variation (hk n) (by positivity) h (hf.div_const c) bg he (completed n l) k hv
  rw [mul_div_cancel₀ _ hr.ne'] at ht
  apply ((ht.mul hc.le).upper (gap_rescale _ bf hc n _ k)).weaken
  exact le_of_eq (by unfold η; ring)

theorem ScheduleBound.uniformLate (h : ScheduleBound S C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    UniformLate S f := by
  obtain ⟨D,_,hd⟩ := h.late_rate B
  intro ε hε
  have ht := exp_half.const_mul D
  rw [mul_zero] at ht
  filter_upwards [hd,ht.eventually_lt_const hε] with l hl he
  exact Eventually.of_forall fun n k _ => (hl n k hf bf).weaken he.le

theorem gaussian_late_rate (M : Model d) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ l : ℕ in atTop, ∀ n k : ℕ, ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ B) →
      L2Cap (runLaw M.toSamplerData n) (lateGap (.gaussian M) f n (completed n l) k)
        (D * Real.exp (-(l:ℝ)/2)) := by
  obtain ⟨_,h⟩ := walkBound_exists M
  exact h.schedule.late_rate B

theorem gaussian_uniformLate (M : Model d) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    UniformLate (.gaussian M) f := by
  obtain ⟨_,h⟩ := walkBound_exists M
  exact h.schedule.uniformLate hf bf

end ParticleReview.Shrinking
