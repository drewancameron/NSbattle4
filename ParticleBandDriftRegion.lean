module

public import ParticleBandDriftPrefix
import all ParticleLateSmallNoiseRank
import ParticleLateTransferChar

/-! # A common envelope for a strict cut through a fixed prefix

The count estimate retains the centered initial and noise terms.
The same square-integrable variable controls the live fraction, the
scaled cutoff error and the cost of leaving the prefix region. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking.Peak
variable {d : ℕ} {M : Model d} {n J : ℕ} {t : ℕ → ℝ}

theorem large_cut (ht : Tendsto (fun n => population n * t n) atTop atTop) :
    ∀ᶠ n in atTop, 0 < t n ∧ 1 / population n ≤ t n := by
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have h := (div_le_iff₀' hp).mpr (show 1 ≤ population n * t n from hn)
  exact ⟨lt_of_lt_of_le (by positivity) h,h⟩

theorem prefix_volume (n : ℕ) {i : ℕ} (hi : i ≤ completed n J) :
    exp (-(J:ℝ)) ≤ remainingWeight n i := by
  rw [← remainingWeight_integer n J]
  exact Small.weight_anti n hi

theorem envelope (M : Model d) (J : ℕ) (ha : Tendsto t atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * t n) atTop atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
        lpNorm U 2 (runLaw M.toSamplerData n) ≤ B ∧
        PrefixRegion M n J (t n) (sqrt (t n)) {ω | U ω < sqrt (population n)} ∧
        ∀ ω, 1 ≤ U ω ∧ (RefreshSchedule.gaussian M).scaledCurrentCutoffGrid n J ω ≤ U ω ∧
          ∀ i ≤ completed n J, (RefreshSchedule.gaussian M).liveMean n ω i (rankMark M (t n)) ≤
            t n * U ω := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨C,hC,hc⟩ := gaussian_rank_kernel M
  obtain ⟨D,hD,hd⟩ := gaussian_small_noise M
  obtain ⟨G,hG,hg⟩ := S.scaledCurrentCutoff_moments_order (RefreshSchedule.gaussian_reversible M)
    2 (by decide) (show 0 ≤ (J:ℝ) by positivity)
  let K := 5 + C
  let L := 2 * exp (J:ℝ)
  have hK : 0 < K := by unfold K; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨1+G+L*(K+(1+D*2)),by positivity,?_⟩
  have he : Tendsto (fun n => K * sqrt (t n)) atTop (𝓝 0) := by
    simpa using ha.sqrt.const_mul K
  filter_upwards [large_cut hs,ha.eventually_lt_const zero_lt_one,
    he.eventually_lt_const (half_pos (exp_pos (-(J:ℝ))))] with n hn ht he'
  let N := population n
  let R := sqrt N
  let a := t n
  let u := sqrt a
  let μ := runLaw M.toSamplerData n
  let f := rankMark M a
  have hp : 0 < N := by unfold N population; positivity
  have hr : 0 < R := by unfold R; positivity
  have ha' : 0 < a := hn.1
  have hu : 0 < u := sqrt_pos.mpr ha'
  have hv : a ∈ Icc (0:ℝ) 1 := ⟨ha'.le,ht.le⟩
  have hui : u < 1 := by nlinarith only [sq_sqrt ha'.le,show a < 1 from ht, show u^2 = a from sq_sqrt ha'.le]
  have huu : u*u = a := mul_self_sqrt ha'.le
  have hm : 1/N ≤ a := hn.2
  have hN : 1/R ≤ u := by
    apply (sq_le_sq₀ (by positivity) hu.le).mp
    rw [div_pow,one_pow,show R^2 = N from sq_sqrt hp.le,show u^2 = a from sq_sqrt ha'.le]
    exact hm
  have hf := rankMark_measurable M a
  have bf := rankMark_bound M a
  have sf (x) (hx : a ≤ M.mass x) : f x = 0 := ite_eq_right hx.not_gt
  have hi := initial n hv hf bf sf
  rw [integral_rankMark M hv] at hi
  have hw := (hd n 0 hv).2 hf bf sf
  have hw' : sqrt (a+1/N) ≤ 2*u :=
    sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hm,huu,ha']⟩
  have hz := ((hi.add (hw.weaken (mul_le_mul_of_nonneg_left hw' hD))).mul
    (inv_nonneg.mpr hu.le)).weaken (le_of_eq (show u⁻¹*(u+D*(2*u)) = 1+D*2 by field_simp))
  have hgrid : L2Cap μ (S.scaledCurrentCutoffGrid n J) G := by
    have h := (hg n).2.2
    norm_num only [Nat.cast_ofNat] at h
    exact ⟨_,h.1,h.2,fun _ => le_rfl⟩
  obtain ⟨U,hU,hB,hbound⟩ := ((L2Cap.const μ zero_le_one).add hgrid).add
    (((L2Cap.const μ hK.le).add hz).mul hL.le)
  let Z := fun ω => u⁻¹*(R*|gridTotal S f n ω 0 - a| + lateNoiseSup S f n 0 ω)
  have hz0 (ω) : 0 ≤ Z ω :=
    mul_nonneg (by positivity) (add_nonneg (by positivity)
      ((abs_nonneg _).trans (le_lateNoiseSup S bf n 0 0 ω)))
  have hb (ω) : 1 ≤ U ω ∧ S.scaledCurrentCutoffGrid n J ω ≤ U ω ∧ L*(K+Z ω) ≤ U ω := by
    have h : 1 + S.scaledCurrentCutoffGrid n J ω + L*(K+Z ω) ≤ U ω := hbound ω
    have := S.scaledCurrentCutoffGrid_nonneg n J ω
    have := mul_nonneg hL.le (add_nonneg hK.le (hz0 ω))
    constructor
    · linarith
    constructor <;> linarith
  have hl (ω) (i) (hi : i ≤ completed n J) :
      exp (-(J:ℝ)) * S.liveMean n ω i f ≤ K*a + u*(Z ω/R) := by
    have hx := rank_grid_le hv hC (hc a hv) n i ω
    have hb' := le_lateNoiseSup S bf n 0 i ω
    have hZ : u*(Z ω/R) = |gridTotal S f n ω 0 - a| + lateNoiseSup S f n 0 ω / R := by
      unfold Z
      field_simp
    have hv' : remainingWeight n i * S.liveMean n ω i f ≤ gridTotal S f n ω i :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
        mul_nonneg (eventWeight_succ_pos ..).le (rankMark_nonneg ..))
    apply (mul_le_mul_of_nonneg_right (prefix_volume n hi)
      (div_nonneg (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) hp.le)).trans
    apply (hv'.trans hx).trans
    rw [hZ]
    change gridTotal S f n ω 0 + lateNoise S f n 0 i ω / R + (4/N + C*a) ≤ _
    unfold K
    rw [show (4:ℝ)/N = 4*(1/N) by ring]
    linarith only [hm,le_abs_self (gridTotal S f n ω 0 - a),
      div_le_div_of_nonneg_right ((le_abs_self _).trans hb') hr.le]
  refine ⟨U,hU,hB,?_,fun ω => ⟨(hb ω).1,(hb ω).2.1,?_⟩⟩
  · intro ω hω i hi
    have h : 2 * exp (J:ℝ) * (K+Z ω) < R := (hb ω).2.2.trans_lt hω
    have hu' : Z ω/R ≤ exp (-(J:ℝ))/2 := by
      rw [exp_neg,div_le_iff₀ hr]
      field_simp
      nlinarith only [h,mul_pos (exp_pos (J:ℝ)) hK]
    have hl' : S.liveMean n ω i f ≤ u := by
      apply le_of_mul_le_mul_left _ (exp_pos (-(J:ℝ)))
      apply (hl ω i hi).trans
      have hku : K*u ≤ exp (-(J:ℝ))/2 := he'.le
      rw [← huu]
      linarith only [mul_le_mul_of_nonneg_left hu' hu.le,mul_le_mul_of_nonneg_right hku hu.le]
    refine ⟨le_of_not_gt fun hq => ?_,hl'⟩
    have ho (l) : f (S.live n ω i l) = 1 :=
      ite_eq_left ((S.mass_live_le_currentMass n ω i l).trans_lt hq)
    have hone : S.liveMean n ω i f = 1 := by
      simp [RefreshSchedule.liveMean,ho,Label,show (n:ℝ)+2 ≠ 0 by positivity]
    exact hui.not_ge (hone ▸ hl' : 1 ≤ u)
  · intro i hi
    apply le_of_mul_le_mul_left _ (exp_pos (-(J:ℝ)))
    apply (hl ω i hi).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb ω).2.2 ha'.le) (exp_pos (-(J:ℝ))).le)
    have hz' : Z ω/R ≤ Z ω*u := by
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hN (hz0 ω)
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' hu.le)).trans
    rw [show u*(Z ω*u) = Z ω*a by rw [mul_left_comm,huu],exp_neg]
    unfold L
    field_simp
    linarith only [hK,hz0 ω]

end ParticleReview.Shrinking.Peak
