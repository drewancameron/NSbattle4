module

public import ParticleShrinkingTotal

/-! # The infinite sum of exact-width deletions

For each fixed population the deletion widths sum to one. A bounded
signed mark gives an absolutely convergent series on every stream.
Its consistency follows by taking the event limit of completed totals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B ε : ℝ}

def infiniteTotal (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  ∑' j : ℕ, eventWeight n (j+1) * f (S.deleted n ω (j+1))

theorem measurable_infiniteTotal (hf : Measurable f) (n : ℕ) :
    Measurable (infiniteTotal S f n) :=
  Measurable.tsum fun j => (hf.comp (S.measurable_deleted n (j+1))).const_mul _

theorem remainingWeight_tendsto (n : ℕ) : Tendsto (remainingWeight n) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ) / (n+2:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  unfold remainingWeight
  simpa only [Function.comp_def, neg_div] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h

theorem hasSum_eventWeight (n : ℕ) : HasSum (fun j => eventWeight n (j+1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (eventWeight_succ_pos n i).le)]
  simp_rw [sum_eventWeight]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (remainingWeight_tendsto n)

theorem summable_abs_deletions (bf : ∀ x, |f x| ≤ B) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Summable (fun j => |eventWeight n (j+1) * f (S.deleted n ω (j+1))|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((hasSum_eventWeight n).summable.mul_right B)
  intro j
  rw [abs_mul,abs_of_pos (eventWeight_succ_pos n j)]
  exact mul_le_mul_of_nonneg_left (bf _) (eventWeight_succ_pos n j).le

theorem gridTotal_tendsto_infiniteTotal (bf : ∀ x, |f x| ≤ B) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    Tendsto (gridTotal S f n ω) atTop (𝓝 (infiniteTotal S f n ω)) := by
  have hd := (summable_abs_iff.mp (summable_abs_deletions S bf n ω)).tendsto_sum_tsum_nat
  have hl : Tendsto (fun k => remainingWeight n k * S.liveMean n ω k f) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k => remainingWeight n k * B)
    · intro k
      have hw : 0 ≤ remainingWeight n k := (Real.exp_pos _).le
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_liveMean S bf n ω k) hw
    simpa only [zero_mul] using (remainingWeight_tendsto n).mul_const B
  simpa only [add_zero] using! hd.add hl

theorem abs_infiniteTotal (bf : ∀ x, |f x| ≤ B) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |infiniteTotal S f n ω| ≤ B :=
  le_of_tendsto' (gridTotal_tendsto_infiniteTotal S bf n ω).abs (abs_gridTotal S bf n ω)

theorem infiniteTotal_gridTotal_le (bf : ∀ x, |f x| ≤ B) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) :
    |infiniteTotal S f n ω - gridTotal S f n ω k| ≤ 2 * B * remainingWeight n k := by
  apply le_of_tendsto ((gridTotal_tendsto_infiniteTotal S bf n ω).sub_const _).abs
  filter_upwards [eventually_ge_atTop k] with j hj
  exact gridTotal_tail S bf n ω hj

theorem infiniteTotal_uniform_bound (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ε ≤ |infiniteTotal S f n ω - ∫ x, f x ∂M.prior|} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := gridTotal_uniform_bound S hrev hf bf (half_pos hε) p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (h n)⟩
  intro ω hω
  have ht := ((gridTotal_tendsto_infiniteTotal S bf n ω).sub_const (∫ x, f x ∂M.prior)).abs
  obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds ((half_lt_self hε).trans_le hω))).exists
  exact ⟨k,hk.le⟩

theorem infiniteTotal_lln (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ε ≤ |infiniteTotal S f n ω - ∫ x, f x ∂M.prior|}) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := infiniteTotal_uniform_bound S hrev hf bf hε 1 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simp only [pow_one] at hC
  exact squeeze_zero (fun _ => measureReal_nonneg) hC
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)

end ParticleReview.Shrinking
