module

public import ParticleBandDriftLive
import RefreshGaussian
import RefreshGaussianRows
import RefreshPredictionDrift

/-! # Integrated prediction error from freezing the cutoff

The live fraction is bounded by the cut mass times a square-integrable
envelope. This yields a smaller error than a direct estimate at the
square-root mass scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
open Peak
variable {d : ℕ} {M : Model d} {J n : ℕ} {a : ℕ → ℝ}

private theorem prediction_path (M : Model d) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {ω : Noise M.toSamplerData n} {u b : ℝ},
      b ∈ Icc (0:ℝ) 1 → b ≤ exp (-(J:ℝ)) → 1 ≤ u →
      (RefreshSchedule.gaussian M).scaledCurrentCutoffGrid n J ω ≤ u →
      (RefreshSchedule.gaussian M).liveMean n ω (completed n J) (rankMark M b) ≤ b*u →
      (u < sqrt (population n) → b ≤ (RefreshSchedule.gaussian M).currentMass n ω (completed n J)) →
      (∑ i ∈ Finset.range (completed n J), |bandPrediction M b n ω i - bandFrozen M b n ω i|) ≤
        C*(1+sqrt (population n)*b)*u^2 := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨B,hB,hb⟩ := cutoff_cost_bound S (show 0 ≤ (J:ℝ) by positivity)
  let D := 3*exp J*B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2*J+D,by positivity,?_⟩
  intro n ω u b h hv hu hg hl hq
  let N := population n
  let R := sqrt N
  let j := completed n J
  let f := rankMark M b
  have hp : 0 < N := by unfold N population; positivity
  have hr : 0 < R := by unfold R; positivity
  have hj : (j:ℝ) ≤ N*J := Nat.floor_le (by positivity)
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have hu2 : 1 ≤ u^2 := by nlinarith
  have hb' := h.1
  let X := fun i => |bandPrediction M b n ω i - bandFrozen M b n ω i|
  have hbudget : 2*J*u^2 + D*R*b*u^2 ≤ (2*J+D)*(1+R*b)*u^2 := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [hD,show 0 ≤ (J:ℝ)*R*b by positivity]
  apply le_trans _ hbudget
  rcases lt_or_ge u R with hgood|hbad
  · have hs (x) (hx : b ≤ M.mass x) : f x = 0 := ite_eq_right hx.not_gt
    have hcost := hb (le_refl j) h (le_mul_of_one_le_right hb' hu)
      (by unfold j; rwa [remainingWeight_integer]) (hq hgood) hl
      (rankMark_measurable M b) (rankMark_bound M b) hs
    let A := fun i => |S.liveMean n ω i (fun x => replacementTest M
      (S.currentMass n ω i) f x - replacementTest M (remainingWeight n i) f x)|
    have he (i) (hi : i ∈ Finset.range j) :
        X i ≤ 2/N + exp J*N*(eventWeight n (i+1)*A i) := by
      let q := S.currentMass n ω i
      have ht := S.abs_survivorRefreshMean_sub_liveProduct n ω i (rankMark_bound M b)
      rw [mul_one,show refreshProduct M S.moves q f = replacementTest M q f by
        rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
          refreshProduct_gaussian_eq_replacementTest M _ _ (rankMark_measurable M b)
            (rankMark_bound M b)]] at ht
      apply (abs_sub_le _ (S.liveMean n ω i (replacementTest M q f)) _).trans
      apply add_le_add ht
      have hw : exp (-(J:ℝ)) ≤ N * eventWeight n (i+1) :=
        (prefix_volume n (Finset.mem_range.mp hi)).trans (remainingWeight_succ_le_width n i)
      have hw' : 1 ≤ exp J*N*eventWeight n (i+1) := by
        rw [mul_assoc,← inv_mul_le_iff₀ (exp_pos _),mul_one,← exp_neg]
        exact hw
      rw [← mul_assoc]
      simp only [A,bandFrozen,RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
      exact le_mul_of_one_le_left (abs_nonneg _) hw'
    apply (Finset.sum_le_sum he).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2/N)).trans
      rw [show N*J*(2/N) = 2*J by field_simp]
      exact le_mul_of_one_le_right (by positivity) hu2
    · change exp J*N*cutoffCost S f n j ω ≤ _
      have hR : R*R = N := mul_self_sqrt hp.le
      rw [← hR,mul_assoc,mul_assoc]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost hr.le)
        (exp_pos (J:ℝ)).le).trans
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (show 2*S.scaledCurrentCutoffGrid n J ω+1 ≤ 3*u by
          linarith only [hg,hu]) (by positivity : 0 ≤ B*(b*u))) hr.le)
        (exp_pos (J:ℝ)).le).trans_eq
      unfold D
      ring
  · have he (i) (_ : i ∈ Finset.range j) : X i ≤ 2 :=
      (abs_sub ..).trans ((add_le_add (S.abs_survivorRefreshMean_le _ _ (rankMark_bound M b))
        (abs_liveMean S (abs_iterate_attemptTest_le M _ M.T (rankMark_bound M b)) n ω i)).trans
          (by norm_num))
    apply (Finset.sum_le_sum he).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hle : N ≤ u^2 := (sq_sqrt hp.le).ge.trans (pow_le_pow_left₀ hr.le hbad 2)
    linarith only [hj,mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) J)]

theorem band_freeze_error (M : Model d) (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range (completed n J), ∫ ω, |bandPrediction M (a n) n ω i -
        bandFrozen M (a n) n ω i| ∂runLaw M.toSamplerData n) ≤
        B*(1+sqrt (population n)*a n) := by
  obtain ⟨B,hB,hb⟩ := envelope M J ha hs
  obtain ⟨C,hC,hc⟩ := prediction_path M J
  refine ⟨C*B^2,by positivity,?_⟩
  filter_upwards [hb,large_cut hs,ha.eventually_lt_const zero_lt_one,
    ha.eventually_lt_const (exp_pos (-(J:ℝ)))] with n h hn ht he
  obtain ⟨U,hU,hU',hE,hu⟩ := h
  have ha' := hn.1
  have hi (i : ℕ) (_ : i ∈ Finset.range (completed n J)) :=
    ((bandPrediction_integrable M (a n) n i).sub (bandFrozen_integrable M (a n) n i)).abs
  simp only [Pi.sub_apply] at hi
  rw [← integral_finsetSum _ hi]
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (hU.integrable_sq.const_mul (C*(1+sqrt (population n)*a n))) (ae_of_all _ fun ω =>
      hc ⟨hn.1.le,ht.le⟩ he.le (hu ω).1 (hu ω).2.1 ((hu ω).2.2 _ le_rfl)
        (fun hω => (hE ω hω _ le_rfl).1))).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_sq_bound hU hU') (by positivity)).trans_eq (by ring)

end ParticleReview.Shrinking
