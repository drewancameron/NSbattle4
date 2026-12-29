module

public import ParticleOccupancyAccumClear
import all ParticleOccupancyAccum
import all ParticleMeshCutoff

/-! # A quantitative clearance estimate from two strict labels

The logarithmic cutoff envelope at eighth order controls the accumulated
rank with failure probability O(N⁻²). The reciprocal drift bound then
leaves an exponentially small term in the excess log time R.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem time_mesh_sum :
    ∃ D B : ℝ, 0 < D ∧ 0 ≤ B ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω |
        D < ∑ i ∈ Finset.range (meshEnd n), currentMass M n ω i / population n} ≤
          B / population n ^ 2 := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨A,hA,h⟩ := relative_cutoff_bound S (RefreshSchedule.gaussian_reversible M) 8
    (by decide)
  have hB : 1 ≤ recordExponent M := by
    unfold recordExponent
    linarith only [sourceExponent_pos M]
  have hpos := zero_lt_one.trans_le hB
  let c := 1 / (8 * recordExponent M)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hB])
  refine ⟨2*(1+1/c), A^8,by positivity,by positivity,?_⟩
  intro n
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn := zero_lt_one.trans_le hN
  have hl := log_nonneg hN
  have ht := h (show 0 ≤ 2*c*log (population n) by positivity) n one_pos
  have he : exp (recordExponent M * (2*c*log (population n))) ^ 8 = population n ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8:ℝ) * (recordExponent M * (2*c*log (population n))) =
      2*log (population n) by unfold c; field_simp]
    rw [two_mul,exp_add,exp_log hn,sq]
  rw [min_self,mul_one,div_pow,mul_pow,he,
    show sqrt (population n)^8 = (population n)^4 by
      rw [show 8=2*4 by decide,pow_mul,sq_sqrt hn.le]] at ht
  refine (measureReal_mono ?_).trans (ht.trans_eq (by field_simp))
  intro ω hω
  by_contra hb
  apply (show 2 * (1 + 1 / c) < _ from hω).not_ge
  have hu := sum_exp_mesh hc n 0 (meshEnd n) (Nat.zero_le _)
  simp only [Nat.Ico_zero_eq_range,Nat.cast_zero,zero_div,mul_zero,neg_zero,exp_zero,mul_one] at hu
  apply le_trans _ (mul_le_mul_of_nonneg_left hu two_pos.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let t := c * (i / population n)
  have hi' : i ≤ completed n (2 * log (population n)) :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hi'' : i / population n ≤ 2 * log (population n) :=
    (div_le_iff₀' hn).mpr ((Nat.cast_le.mpr hi').trans (Nat.floor_le (by positivity)))
  have ht' : t ∈ Icc 0 (2*c * log (population n)) :=
    ⟨by unfold t; positivity,(mul_le_mul_of_nonneg_left hi'' hc.le).trans_eq (by ring)⟩
  have hj : completed n t ≤ i := by
    conv_rhs => rw [← completed_grid n i]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) hc') hn.le)
  have hs : |S.currentMass n ω (completed n t) / r t - 1| < 1 :=
    lt_of_not_ge fun hh => hb ⟨t,ht',Or.inl hh⟩
  have he' : S.currentMass n ω (completed n t) ≤ 2 * r t :=
    (div_le_iff₀ (show 0 < r t from exp_pos _)).mp (by linarith [(abs_lt.mp hs).2])
  rw [← mul_div_assoc,← RefreshSchedule.gaussian_currentMass]
  exact div_le_div_of_nonneg_right ((S.antitone_currentMass n ω hj).trans he') hn.le


/-- Once two labels lie in the strict cut at the end of the entry
window, only an exponential cost and an exceptional O(N⁻²) set remain. -/
theorem time_clear_bound (U : ℝ) :
    ∃ W B : ℝ, 0 < W ∧ 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ {ρ : ℝ}, 0 < ρ → population n * ρ ≤ U →
      let R := occupancyScale n ρ
      let j := occupancyStart n R
      ∀ {a : ℝ} {E : Set (Noise M.toSamplerData n)},
        MeasurableSet[deletionSigma M.toSamplerData n j] E →
        (∀ ω ∈ E, 2 ≤ strictCount M a n ω j) →
        (runLaw M.toSamplerData n).real {ω | ω ∈ E ∧ a ≤ currentMass M n ω
          (stopIndex M.toSamplerData n ω ρ)} ≤
            W * exp (-(R/8)) + B / population n ^ 2 := by
  obtain ⟨C,hC,h⟩ := gaussian_reciprocal_bound M
  obtain ⟨A,B,hA,hB,hbound⟩ := time_mesh_sum M
  obtain ⟨b,hb,ht⟩ := occupancy_before_stop M U
  refine ⟨exp (3+b+C*A),B,exp_pos _,hB,?_⟩
  filter_upwards [occupancy_clearance_window b A hC,ht,
    log_pop_top.eventually_ge_atTop (2*C*A)] with n hw hk hn
  intro ρ hρ hU R j a E hE hm
  have hR : 1 ≤ R := one_le_occupancyScale n ρ
  let k := occupancyEnd n R b
  have hjk : j ≤ k := (hw R hR).1
  have he := h (D := A+R/(8*C)) hjk (le_refl 2) hE hm
  have hf := occupancy_factor n b A hC hR
  dsimp only at hf
  rw [sub_eq_add_neg (3+b+C*A),exp_add (3+b+C*A)] at hf
  rw [show (2:ℝ)-1 = 1 by norm_num,div_one,mul_assoc] at he
  have hp := he.trans ((mul_le_of_le_one_left (by unfold population; positivity)
    measureReal_le_one).trans hf)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add hp (hbound n)))
  rintro ω ⟨hω,hq⟩
  apply or_iff_not_imp_right.mpr
  intro he'
  refine ⟨hω,hq.trans (antitone_currentMass M n ω (hk hρ hU ω)),?_⟩
  have hs : ∑ i ∈ Finset.range (meshEnd n),
      (RefreshSchedule.gaussian M).currentMass n ω i / population n ≤ A := by
    simp only [RefreshSchedule.gaussian_currentMass]
    exact not_lt.mp he'
  simpa only [RefreshSchedule.gaussian_currentMass] using
    accumulated_bound (.gaussian M) ω hC hA hn hs hR hb j

end ParticleReview.Shrinking
