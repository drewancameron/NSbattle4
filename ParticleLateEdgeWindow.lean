module

public import ParticleLateEntryStop

/-! # The population-scale window for the physical stop

For p = 2b/d a mean likelihood within e/N^p of one forces half the cloud
inside a strict cut of mass exp(-2l)/N for a suitable e. At tolerance
exp(-4l)/N the fluid deficit gains another factor exp(-2pl). The critical
case p = 1/2 gives the corresponding root-population bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem edge_log_top (B : ℝ) :
    Tendsto (fun n => log (population n) + B) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop))

theorem edge_volume (n : ℕ) (B : ℝ) :
    population n * r (log (population n) + B) = exp (-B) := by
  rw [r,neg_add,exp_add,exp_neg,exp_log (by unfold population; positivity),
    ← mul_assoc,mul_inv_cancel₀ (by unfold population; positivity),one_mul]

theorem edge_growth (B : ℝ) :
    ∀ᶠ n in atTop, let k := completed n (log (population n) + B)
      exp ((k:ℝ)/(n+1:ℝ)) * remainingWeight n k ≤ 2 ∧
      r (log (population n) + B) ≤ remainingWeight n k := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n => log (population n) / population n) atTop (𝓝 0) := by
    apply (peak_mass_small (show (1:ℝ) < 2 by norm_num)).congr
    intro n
    rw [r,exp_neg,two_mul,exp_add,exp_log (by unfold population; positivity)]
    have hp : 0 < population n := by unfold population; positivity
    field_simp
  have hy := (hx.add (tendsto_const_nhds (x := B) |>.div_atTop hN)).const_mul 2
  rw [add_zero,mul_zero] at hy
  filter_upwards [hy.eventually_le_const (log_pos one_lt_two),
    (edge_log_top B).eventually (eventually_ge_atTop 0)] with n hn ht
  let k := completed n (log (population n) + B)
  have hp : 0 < population n := by unfold population; positivity
  have hk : (k:ℝ) ≤ population n * (log (population n) + B) := Nat.floor_le (by positivity)
  have hs : k / population n ≤ log (population n) + B := (div_le_iff₀' hp).mpr hk
  have hu : (log (population n) + B) / (n+1:ℝ) ≤ log 2 := by
    rw [← add_div,mul_div_assoc'] at hn
    apply le_trans _ hn
    rw [div_le_div_iff₀ (by positivity) hp]
    unfold population at *
    nlinarith only [ht,mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)]
  constructor
  · change exp ((k:ℝ)/(n+1:ℝ)) * exp (-(k:ℝ)/population n) ≤ 2
    rw [← exp_add,← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    apply le_trans _ hu
    apply le_trans _ (div_le_div_of_nonneg_right hs (by positivity))
    unfold population at *
    field_simp
    linarith
  · exact exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hs)

private theorem edge_average (n k : ℕ) (ω : Noise M.toSamplerData n) (a e : ℝ) {R : ℝ} (hr : 0 < R)
    (he : 0 < e)
    (h : ∀ x, a ≤ M.mass x → 2*e ≤ R * (1 - M.likelihood x))
    (hu : R * (1 - liveMean M.toSamplerData n ω k M.likelihood) < e) :
    1/2 ≤ liveMean M.toSamplerData n ω k (rankMark M a) := by
  have hh (x) : 2*e * (1 - rankMark M a x) ≤ R * (1-M.likelihood x) := by
    unfold rankMark cutTest
    split
    · simpa using mul_nonneg hr.le (sub_nonneg.mpr (M.likelihood_le_one x))
    · simpa using h x (le_of_not_gt (by assumption))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh (live M.toSamplerData n ω k i))
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_ofNat,mul_one] at hs
  unfold liveMean at *
  rw [le_div_iff₀ (by positivity)]
  rw [← mul_lt_mul_iff_left₀ (show 0 < (n:ℝ)+2 by positivity)] at hu
  field_simp at hu
  apply le_of_mul_le_mul_left _ he
  linarith only [hs,hu]

theorem edge_power_deficits :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ l : ℕ,
      let δ := fun n => r (log (population n) + 4*l)
      (∀ᶠ n in atTop, ∀ ω,
        (population n)^(peakExponent M) * (1 - stopMean M δ n ω) < a * exp (-(2 * peakExponent M * l)) →
        1/2 ≤ liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
          (rankMark M (r (log (population n) + 2*l)))) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
        ∀ᶠ n in atTop, (population n)^(peakExponent M) * (1 - fluidLiveMean M (t n) M.likelihood) ≤
          A * exp (-(2 * peakExponent M * l)) * exp (-(2 * peakExponent M * l)) := by
  obtain ⟨a,_,ha,_,hh⟩ := peak_deficit_bounds M
  obtain ⟨A,hA,hf⟩ := fluid_deficit_bound M
  let B := -log M.evidence - 1
  have hpos (n) : 0 < (population n)^(peakExponent M) :=
    Real.rpow_pos_of_pos (by unfold population; positivity) _
  have hs (n : ℕ) : (population n)^(peakExponent M) =
      exp (log (population n) * peakExponent M) := Real.rpow_def_of_pos
        (by unfold population; positivity) _
  refine ⟨a/2,A * exp (-(peakExponent M * B)),by positivity,by positivity,?_⟩
  intro l δ
  constructor
  · filter_upwards [(edge_log_top (2*l)).eventually hh] with n hn ω hω
    refine edge_average M n _ ω _ _ (by unfold population; positivity) (by positivity) ?_ hω
    intro x hx
    have h := mul_le_mul_of_nonneg_left (le_sub_comm.mp (hn.1 x hx)) (hpos n).le
    apply le_trans _ h
    rw [hs,mul_left_comm (exp _) a,← exp_add]
    ring_nf
    exact le_rfl
  · intro t ht
    have hp (n) : 0 < δ n := exp_pos _
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (edge_log_top (4*l))
    have hc := centre_log M hp hδ (fun n => (ht n).1) (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
    have ht' := centre_atTop M hp hδ (fun n => (ht n).1) (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
    filter_upwards [hc.eventually_const_lt (show B < -log M.evidence by unfold B; linarith),
      ht'.eventually hf] with n hn hf'
    simp only [δ,r,log_exp] at hn
    apply (mul_le_mul_of_nonneg_left hf'.2 (hpos n).le).trans
    rw [hs,mul_left_comm (exp _) A,← exp_add,mul_assoc A,mul_assoc A,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hA.le
    linarith only [mul_lt_mul_of_pos_left hn (peakExponent_pos M)]

theorem edge_deficits (hdim : (d:ℝ) = 4*M.b) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ l : ℕ,
      let δ := fun n => r (log (population n) + 4*l)
      (∀ᶠ n in atTop, ∀ ω, sqrt (population n) * (1 - stopMean M δ n ω) < a * exp (-l:ℝ) →
        1/2 ≤ liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
          (rankMark M (r (log (population n) + 2*l)))) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
        ∀ᶠ n in atTop, sqrt (population n) * (1 - fluidLiveMean M (t n) M.likelihood) ≤
          A * exp (-l:ℝ) * exp (-l:ℝ) := by
  have hd : peakExponent M = 1/2 := by
    rw [peakExponent,hdim,div_eq_iff (by have := M.b_pos; positivity)]
    ring
  simpa only [hd,show 2 * ((1:ℝ)/2) = 1 by norm_num,one_mul,Real.sqrt_eq_rpow] using
    edge_power_deficits M

end ParticleReview.Shrinking
