module

public import ParticleOccupancyStopTimeRate
import all ParticleLateEdgeWindow

/-! # The size of the likelihood deficit below the mesh

A small deficit requires half the live labels to lie in a strict cut.
The rare-visit estimate gives a lower-tail bound with a constant
independent of the tolerance sequence. On the same scale the fluid
deficit tends to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private theorem submesh_half_log (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    1 + max 0 (log (1 / (population n * ρ * (1/2)))) ≤ 2 * occupancyScale n ρ := by
  have hp : 0 < population n := by unfold population; positivity
  have hl : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos two_pos]
  rw [← div_div,Real.log_div (by positivity) (by norm_num : (1:ℝ)/2 ≠ 0),
    one_div (2:ℝ),log_inv]
  have hr := one_le_occupancyScale n ρ
  have hu : log (1 / (population n * ρ)) ≤ occupancyScale n ρ - 1 := by
    rw [occupancyScale,add_sub_cancel_left]
    exact le_max_right ..
  rw [← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [hr,hu,hl]

private theorem submesh_half_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ : ℕ → ℝ}, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
        (rareVisits M n (a / (population n * occupancyScale n (δ n))) (1/2) (δ n)) ≤ D * a := by
  obtain ⟨D,η,hD,hη,h⟩ := gaussian_rare_stopped_bound M
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  refine ⟨2 * D + 1,by positivity,?_⟩
  intro δ hδ hd a ha
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hU := tendsto_atTop_mono (fun n => population_le_occupancyNorm n (δ n)) hN
  filter_upwards [hc,hd.eventually_lt_const hη,(hU.const_div_atTop a).eventually_le_const
    (show 0 < r 1 from exp_pos _),((tendsto_sqrt_atTop.comp hN).const_div_atTop C).eventually_le_const ha]
    with n hn hl hb hsmall
  have hp : 0 < population n := by unfold population; positivity
  have hr := occupancyScale_pos n (δ n)
  have hh := hn ⟨by positivity,hb⟩ (show (1:ℝ)/2 ∈ Set.Ioc (0:ℝ) 1 by constructor <;> norm_num)
    ⟨hδ n,hl⟩
  rw [pow_one] at hh
  refine hh.trans ((add_le_add hsmall (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (submesh_half_log n (hδ n)) (by positivity)) hD)).trans_eq ?_)
  field_simp
  ring

private theorem submesh_deficit_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ x, A ≤ M.mass x →
      2 * c * A^(peakExponent M) ≤ 1 - M.likelihood x := by
  obtain ⟨c,_,hc,_,h⟩ := peak_deficit_bounds M
  have hl : Tendsto (fun A : ℝ => -log A) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hl.eventually h,self_mem_nhdsWithin] with A hA hpos
  intro x hx
  have ha : 0 < A := hpos
  rw [r,neg_neg,Real.exp_log ha] at hA
  have hu := le_sub_comm.mp (hA.1 x hx)
  rw [mul_neg,neg_neg,mul_comm (peakExponent M),← Real.rpow_def_of_pos ha] at hu
  rwa [mul_div_cancel₀ _ two_ne_zero]

/-- The peak power of the scaled cut controls how close the entire
live mean can get to one. This bound retains all tied labels. -/
theorem submesh_live_deficit :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ {δ : ℕ → ℝ}, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
        (population n * occupancyScale n (δ n))^(peakExponent M) * (1 - stopMean M δ n ω) <
          c * a^(peakExponent M)} ≤ D * a := by
  obtain ⟨c,hc,hl⟩ := submesh_deficit_floor M
  obtain ⟨D,hD,hb⟩ := submesh_half_bound M
  refine ⟨c,D,hc,hD,?_⟩
  intro δ hδ hd a ha
  let U := fun n => population n * occupancyScale n (δ n)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hU : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun n => population_le_occupancyNorm n (δ n)) hN
  have hA : Tendsto (fun n => a / U n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hU.const_div_atTop a,Eventually.of_forall
      fun n => div_pos ha (occupancyNorm_pos n (δ n))⟩
  filter_upwards [hA.eventually hl,hb hδ hd a ha] with n hn hprob
  have hp : 0 < U n := occupancyNorm_pos ..
  have hs : 0 < (U n)^(peakExponent M) := by positivity
  refine (measureReal_mono ?_).trans hprob
  intro ω hω
  let K := stopIndex M.toSamplerData n ω (δ n)
  have hav := edge_average M n K ω (a / U n) (c * a^(peakExponent M)) hs (by positivity)
    (by
      intro x hx
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn x hx) hs.le)
      rw [Real.div_rpow ha.le hp.le]
      exact le_of_eq (by field_simp)) hω
  refine ⟨K,le_rfl,hav.trans ?_⟩
  rw [← RefreshSchedule.gaussian_liveMean M,← RefreshSchedule.gaussian_recordMean M,
    RefreshSchedule.recordMean_eq_liveMean_add_deleted]
  exact le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by unfold population; positivity))

theorem submesh_fluid_deficit (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => (population n * occupancyScale n (δ n))^(peakExponent M) *
      (1 - fluidLiveMean M (t n) M.likelihood)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := fluid_deficit_bound M
  have ht' := centre_atTop M hδ (mesh_tolerance_zero hρ) (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)
  have hu := (stop_rpow_zero (submesh_crossing_mass M hδ hρ ht) (peakExponent_pos M)).const_mul A
  rw [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [ht'.eventually hb] with n hn
    exact mul_nonneg (Real.rpow_pos_of_pos (occupancyNorm_pos ..) _).le hn.1
  filter_upwards [ht'.eventually hb] with n hn
  refine (mul_le_mul_of_nonneg_left hn.2
    (Real.rpow_pos_of_pos (occupancyNorm_pos ..) _).le).trans_eq ?_
  rw [r,Real.mul_rpow (occupancyNorm_pos n (δ n)).le (exp_pos _).le,mul_left_comm _ A,
    ← Real.exp_mul,neg_mul,mul_comm (t n)]

end ParticleReview.Shrinking
