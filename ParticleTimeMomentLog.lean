module

public import ParticleLateStopClock
public import ParticleLatePosteriorInverse
public import ParticleBandHighTail
import RecordDomination

/-! # Logarithm tails at the physical hit

Separate very small completed totals from the fixed-accuracy regime.
The relative one-event bracket transfers a bound over all finite indices
to the actual hit. A fourth prior moment of |log L| gives a simple
bound on every row. A weaker condition suffices on late rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

theorem time_abs_log_sub {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |log a - log b| ≤ |a-b| / m := by
  have h {x y : ℝ} (hx : m ≤ x) (hy : m ≤ y) : log x - log y ≤ |x-y| / m := by
    have hx' := hm.trans_le hx
    have hy' := hm.trans_le hy
    rw [← log_div hx'.ne' hy'.ne']
    refine (log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [show x/y-1 = (x-y)/y by rw [sub_div, div_self hy'.ne']]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hy)
  exact abs_sub_le_iff.mpr ⟨h ha hb,by rw [abs_sub_comm a b]; exact h hb ha⟩

/-- When the live mean drops below one half, use the normalized
remainder itself as a lower bound, on the same stream. -/
theorem time_log_mean_le (hδ : ∀ n, 0 < δ n) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |log (stopMean M δ n ω)| ≤ |log (normalizedRemainder M δ n ω) - log M.evidence| +
      (2 + 2 * |log M.evidence|) * |stopMean M δ n ω - 1| := by
  let m := stopMean M δ n ω
  have hm : 0 < m := stopMean_pos ..
  have hu : m ≤ 1 := by
    unfold m stopMean
    rw [← RefreshSchedule.gaussian_liveMean]
    exact liveMean_le_one ..
  rcases le_or_gt (1/2) m with h|h
  · have hl := time_abs_log_sub (by norm_num : (0:ℝ) < 1/2) h (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [log_one,sub_zero] at hl
    refine le_add_of_nonneg_of_le (abs_nonneg _) (hl.trans ?_)
    rw [div_div_eq_mul_div,div_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  let k := stopIndex M.toSamplerData n ω (δ n)
  have hd := hδ n
  have hw : remainingWeight n k < δ n / (1+δ n) := by
    simpa only [index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
      using weight_lt (.gaussian M) hd n ω
  have hw' : 0 < remainingWeight n k := exp_pos _
  have hr : 0 < normalizedRemainder M δ n ω := by
    change 0 < (1+δ n) * (remainingWeight n k * m) / δ n
    positivity
  have hle : normalizedRemainder M δ n ω ≤ m := by
    change (1+δ n) * (remainingWeight n k * m) / δ n ≤ m
    rw [div_le_iff₀ hd,← mul_assoc,mul_comm (1 + δ n),mul_comm _ m]
    exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ (by positivity)).mp hw).le hm.le
  have hl := Real.log_le_log hr hle
  rw [abs_of_nonpos (log_nonpos hm.le hu)]
  have hb : 1/2 ≤ |m-1| := by rw [abs_of_nonpos (sub_nonpos.mpr hu)]; linarith
  have hx := neg_le_abs (log (normalizedRemainder M δ n ω) - log M.evidence)
  change -log m ≤ _ + (2+2*|log M.evidence|) * |m-1|
  linarith only [hl,hx,neg_le_abs (log M.evidence),mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2+2*|log M.evidence| by positivity)]

private theorem initial_log_four (hi : Integrable (fun x => |log (M.likelihood x)| ^ 4) M.prior)
    (n : ℕ) :
    ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) =
        population n * (∫ x, |log (M.likelihood x)|^4 ∂M.prior) ∧
      ∀ ω k, |log (gridTotal (.gaussian M) M.likelihood n ω k)|^4 ≤ X ω := by
  let D := M.toSamplerData
  let F x := |log (M.likelihood x)|^4
  let X := fun ω : Noise D n => ∑ i, F (ω.1 i)
  have hp (i : Label n) := measurePreserving_initial_label D n i
  have hI (i : Label n) : Integrable (fun ω : Noise D n => F (ω.1 i)) (runLaw D n) :=
    (hp i).integrable_comp_of_integrable hi
  have hF (x) : 0 ≤ F x := by unfold F; positivity
  refine ⟨X,integrable_finsetSum Finset.univ fun i _ => hI i,
    fun ω => Finset.sum_nonneg fun _ _ => hF _,?_,?_⟩
  · have he (i : Label n) :
        (∫ ω : Noise D n, F (ω.1 i) ∂runLaw D n) = ∫ x, F x ∂D.prior := by
      have hm : Measurable F := (continuous_abs.measurable.comp (PositivePayoff.likelihood M).measurable.log).pow_const 4
      rw [← (hp i).map_eq, integral_map (hp i).measurable.aemeasurable hm.aestronglyMeasurable]
    unfold X
    rw [integral_finsetSum _ (fun i _ => hI i)]
    change (∑ i : Label n, (∫ ω : Noise D n, F (ω.1 i) ∂runLaw D n)) =
      population n * ∫ x, F x ∂D.prior
    simp only [he,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      show (Fintype.card (Label n) : ℝ) = population n by simp [Label,population]]
  intro ω k
  let S := RefreshSchedule.gaussian M
  let z := gridTotal S M.likelihood n ω k
  let a := victim D ω.1 (ω.2 0).1
  have hl : M.likelihood (ω.1 a) ≤ z := first_likelihood_le S n ω k
  have hz : 0 < z := gridTotal_likelihood_pos S n ω k
  have hu : z ≤ 1 := (le_abs_self _).trans
    (abs_gridTotal S (PositivePayoff.likelihood M).bounded n ω k)
  have hb : |log z| ≤ |log (M.likelihood (ω.1 a))| := by
    rw [abs_of_nonpos (log_nonpos hz.le hu)]
    exact (neg_le_neg (Real.log_le_log (M.likelihood_pos _) hl)).trans (neg_le_abs _)
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 4).trans (Finset.single_le_sum
    (f := fun i => F (ω.1 i)) (fun i _ => hF _) (Finset.mem_univ a))

/-- A lower tail on a downward closed range gives a log tail over
all finite completed indices on the same range. -/
theorem time_log_total_tail_of_lower_upto (R : ℕ → ℝ → Prop)
    (hR : ∀ n {u v : ℝ}, u ≤ v → R n v → R n u) {l : Filter ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ᶠ n in l, ∀ z : ℝ, population n ^ 3 ≤ z → R n z →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ population n * L / z^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ y : ℝ, 1 ≤ y → R n y →
      (runLaw M.toSamplerData n).real {ω | ∃ k, y ≤ sqrt (population n) *
        |log (gridTotal (.gaussian M) M.likelihood n ω k) - log M.evidence|} ≤ C / y ^ 3 := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hh := half_pos hz
  let D := 6 + 2 * |log M.evidence|
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨C,hC,hcut⟩ := gaussian_band_mark_tail M
  obtain ⟨K,hK,hbad⟩ := gridTotal_uniform_bound _ (RefreshSchedule.gaussian_reversible M)
    (EvidenceBounds.likelihood M).meas (PositivePayoff.likelihood M).bounded hh 21 (by decide)
  refine ⟨(C / (M.evidence / 2)^6 + K * D^3) + 6^4 * L,by positivity,?_⟩
  filter_upwards [hl] with n hlow
  intro y hy hyR
  let R := sqrt (population n)
  let T := gridTotal (.gaussian M) M.likelihood n
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' := zero_lt_one.trans_le hN
  have hr : 1 ≤ R := one_le_sqrt.mpr hN
  have hs : R^2 = population n := sq_sqrt hN'.le
  have hr' := zero_lt_one.trans_le hr
  have hy' := zero_lt_one.trans_le hy
  rcases le_or_gt y (D * R^7) with hsmall | hlarge
  · have hg := hcut n 1 (y * (M.evidence/2)) ((div_le_one hN').mpr hN) le_rfl
      (by positivity) (EvidenceBounds.likelihood M).meas (PositivePayoff.likelihood M).bounded
      (fun x hx => ((M.mass_lt_one x).not_ge hx).elim)
    rw [sqrt_one,mul_one] at hg
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      ((add_le_add hg (hbad n)).trans ?_))
    · rintro ω ⟨k,hk⟩
      rcases le_or_gt (M.evidence/2) (T ω k) with ht|ht
      · left
        refine ⟨k,?_⟩
        have h := hk.trans (mul_le_mul_of_nonneg_left
          (time_abs_log_sub hh ht (half_le_self hz.le)) hr'.le)
        rw [← mul_div_assoc,le_div_iff₀ hh] at h
        exact h
      · right
        refine ⟨k,?_⟩
        change M.evidence / 2 ≤ |T ω k - M.evidence|
        exact (show M.evidence / 2 ≤ -(T ω k - M.evidence) by linarith only [ht]).trans
          (neg_le_abs _)
    · rw [add_div,add_div]
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)
      · rw [mul_pow,mul_comm (y^6),← div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hy (by decide))
      · rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,
          show sqrt (population n)^21 = (R^7)^3 by rw [← pow_mul],← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy'.le hsmall _) hK
  · have hzR := hR n (show y/6/R ≤ y from
      (div_le_self (by positivity) hr).trans (div_le_self hy'.le (by norm_num))) hyR
    have hR : 6 * R^7 ≤ y := (mul_le_mul_of_nonneg_right
      (show 6 ≤ D by unfold D; linarith [abs_nonneg (log M.evidence)]) (by positivity)).trans hlarge.le
    have hz' : population n ^ 3 ≤ y/6/R := by
      rw [le_div_iff₀ hr',le_div_iff₀ (by norm_num : (0:ℝ)<6),← hs]
      exact le_trans (by ring_nf; exact le_rfl : _ ≤ 6 * R^7) hR
    have hbig : R * |log M.evidence| ≤ y/2 := by
      have ht := mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 7 ≠ 0)) hD.le
      unfold D at ht hlarge
      linarith only [ht,hlarge,hr]
    refine (measureReal_mono ?_).trans ((hlow _ hz' hzR).trans ?_)
    · rintro ω ⟨k,hk⟩
      refine ⟨k,?_⟩
      have hu : T ω k ≤ 1 := (le_abs_self _).trans
        (abs_gridTotal _ (PositivePayoff.likelihood M).bounded n ω k)
      have hp : 0 < T ω k := gridTotal_likelihood_pos _ n ω k
      have h := hk.trans (mul_le_mul_of_nonneg_left
        (abs_sub (log (T ω k)) (log M.evidence)) hr'.le)
      rw [abs_of_nonpos (log_nonpos hp.le hu)] at h
      rw [← mul_div_assoc,div_le_iff₀' hr']
      change 3 * (y / 6) ≤ R * -log (T ω k)
      linarith only [h,hbig]
    · rw [add_div]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      have hh : R^6 ≤ y := (pow_le_pow_right₀ hr (by decide : 6 ≤ 7)).trans
        ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 6)).trans hR)
      rw [← hs]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh hL]

/-- A single tail estimate applies to all finite completed indices. -/
theorem time_log_total_tail_of_lower {l : Filter ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ᶠ n in l, ∀ z : ℝ, population n ^ 3 ≤ z →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ population n * L / z^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | ∃ k, y ≤ sqrt (population n) *
        |log (gridTotal (.gaussian M) M.likelihood n ω k) - log M.evidence|} ≤ C / y ^ 3 := by
  simpa only [true_implies] using time_log_total_tail_of_lower_upto M (fun _ _ => True)
    (fun _ _ _ _ _ => trivial) (l := l) hL (by simpa only [true_implies] using hl)

/-- The first deleted likelihood controls the logarithm on every row. -/
theorem time_log_total_tail (hi : Integrable (fun x => |log (M.likelihood x)| ^ 4) M.prior) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | ∃ k, y ≤ sqrt (population n) *
        |log (gridTotal (.gaussian M) M.likelihood n ω k) - log M.evidence|} ≤ C / y ^ 3 := by
  let L := ∫ x, |log (M.likelihood x)|^4 ∂M.prior
  have hL : 0 ≤ L := integral_nonneg fun _ => by positivity
  have h : ∀ᶠ n in (⊤ : Filter ℕ), ∀ z : ℝ, population n ^ 3 ≤ z →
      (runLaw M.toSamplerData n).real {ω | ∃ k, 3*z ≤
        -log (gridTotal (.gaussian M) M.likelihood n ω k)} ≤ population n * L / z^4 := by
    refine Eventually.of_forall fun n z hz => ?_
    have hp : 0 < z := lt_of_lt_of_le (by unfold population; positivity) hz
    obtain ⟨X,hI,hP,hE,hX⟩ := initial_log_four M hi n
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hP) hI (z^4)
    rw [hE] at hmark
    refine (measureReal_mono ?_).trans ((le_div_iff₀' (by positivity : 0 < z^4)).mpr hmark)
    rintro ω ⟨k,hk⟩
    refine le_trans (pow_le_pow_left₀ hp.le ?_ 4) (hX ω k)
    exact ((show z ≤ 3*z by linarith only [hp]).trans hk).trans (neg_le_abs _)
  simpa only [eventually_top] using time_log_total_tail_of_lower M hL h

/-- The relative bracket preserves a downward closed range of tail bounds. -/
theorem time_log_tail_of_total_upto (R : ℕ → ℝ → Prop)
    (hR : ∀ n {u v : ℝ}, u ≤ v → R n v → R n u) (hδ : ∀ n, 0 < δ n) {l : Filter ℕ}
    (hlog : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ y : ℝ, 1 ≤ y → R n y →
      (runLaw M.toSamplerData n).real {ω | ∃ k, y ≤ sqrt (population n) *
        |log (gridTotal (.gaussian M) M.likelihood n ω k) - log M.evidence|} ≤ C / y ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ y : ℝ, 1 ≤ y → R n y →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,hT⟩ := hlog
  refine ⟨(C+1)*2^3,by positivity,?_⟩
  filter_upwards [hT] with n hn
  intro y hy hyR
  have hy' := zero_lt_one.trans_le hy
  rcases le_or_gt 2 y with h|h
  · have hyR' := hR n (half_le_self hy'.le) hyR
    refine (measureReal_mono ?_).trans ((hn (y/2) (by linarith) hyR').trans ?_)
    · intro ω hω
      let S := RefreshSchedule.gaussian M
      let k := S.stopIndex n ω (δ n)
      let T := gridTotal S M.likelihood n ω k
      let X := normalizedRemainder M δ n ω
      let R := sqrt (population n)
      have hR : 1 ≤ R := one_le_sqrt.mpr (by
        unfold population
        linarith [Nat.cast_nonneg (α := ℝ) n])
      have hR' := zero_lt_one.trans_le hR
      have hN : 0 < population n := by unfold population; positivity
      have hs : R^2 = population n := sq_sqrt hN.le
      have ht : 0 < T := gridTotal_likelihood_pos S n ω k
      have hw : 0 < remainingWeight n 1 := exp_pos _
      have hb : remainingWeight n 1 * T ≤ X ∧ X < T := by
        have he : X = (1+δ n) * S.liveRemainder n ω k / δ n := by
          unfold X k S normalizedRemainder
          rw [RefreshSchedule.gaussian_stopIndex,RefreshSchedule.gaussian_liveRemainder]
        rw [he]
        exact stop_relative_bracket S (hδ n) n ω
      have hlog := Real.log_le_log (mul_pos hw ht) hb.1
      rw [log_mul hw.ne' ht.ne', remainingWeight, log_exp,Nat.cast_one] at hlog
      have hg : R * |log X - log T| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log
          ((mul_pos hw ht).trans_le hb.1) hb.2.le))]
        have he : -(log X - log T) ≤ 1 / population n := by
          rw [population]
          rw [neg_div] at hlog
          linarith only [hlog]
        refine (mul_le_mul_of_nonneg_left he hR'.le).trans ?_
        rw [← mul_div_assoc,mul_one,div_le_one hN,← hs]
        exact le_self_pow₀ hR (by decide)
      refine ⟨k,?_⟩
      have ht' := mul_le_mul_of_nonneg_left (abs_sub_le (log X) (log T) (log M.evidence)) hR'.le
      change y ≤ R * |log X - log M.evidence| at hω
      change y / 2 ≤ R * |log T - log M.evidence|
      linarith only [hω,ht',hg,h]
    · rw [div_pow,div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
        (by positivity)
  · exact measureReal_le_one.trans ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hy'.le h.le 3).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left hC.le))))

/-- The relative bracket costs only one grid step after taking logs. -/
theorem time_log_tail_of_total (hδ : ∀ n, 0 < δ n) {l : Filter ℕ}
    (hlog : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | ∃ k, y ≤ sqrt (population n) *
        |log (gridTotal (.gaussian M) M.likelihood n ω k) - log M.evidence|} ≤ C / y ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 := by
  simpa only [true_implies] using time_log_tail_of_total_upto M (fun _ _ => True)
    (fun _ _ _ _ _ => trivial) hδ (l := l) (by simpa only [true_implies] using hlog)

theorem time_log_tail (hδ : ∀ n, 0 < δ n)
    (hlog : Integrable (fun x => |log (M.likelihood x)| ^ 4) M.prior) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 := by
  simpa only [eventually_top] using time_log_tail_of_total M hδ (l := ⊤)
    (by simpa only [eventually_top] using time_log_total_tail M hlog)

end ParticleReview.Shrinking
