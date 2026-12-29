module

public import ParticleLateRareSurvival
public import ParticleShrinkingLaw
public import ParticleLateEdgeVisitGrowth
import RefreshGaussianRows
import ParticlePayoffScalar
import StoppedPathDelta

/-! # Sharp entry criterion for a shrinking strict Gaussian rank cut

A visit means the presence of at least one live label at some event
from initialization through the first strict stop. The strict cut remains occupied after the first visit,
even when the first label to enter it is later replaced. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {a δ : ℕ → ℝ}

private theorem bounded_visit_scale {C : ℝ} (hC : 0 < C) (D : ℝ) :
    ∀ᶠ n in atTop, ∀ {a L : ℝ}, 0 < a → 1 ≤ L → population n * a * L ≤ D →
      a ≤ r 1 ∧ a ≤ 1/2 ∧ C*a ≤ 1/2 ∧
      (population n + C * completed n (2*L)) * a ≤ (1+2*C)*D := by
  have hp : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hv := hp.const_div_atTop D
  have hw := hv.const_mul C
  rw [mul_zero] at hw
  filter_upwards [hv.eventually_lt_const (show (0:ℝ) < r 1 from exp_pos _),
    hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hw.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn hu hx
  intro a L ha hL hl
  have hN : 0 < population n := by unfold population; positivity
  have h₀ : population n * a ≤ D := (le_mul_of_one_le_right (by positivity) hL).trans hl
  have hb := (le_div_iff₀' hN).mpr h₀
  refine ⟨hb.trans hn.le,hb.trans hu.le,(mul_le_mul_of_nonneg_left hb hC.le).trans hx.le,?_⟩
  have hk : (completed n (2*L):ℝ) ≤ population n * (2*L) :=
    Nat.floor_le (by have := zero_lt_one.trans_le hL; positivity)
  linarith only [h₀,mul_le_mul_of_nonneg_left hk (mul_pos hC ha).le,
    mul_le_mul_of_nonneg_left hl hC.le]

theorem gaussian_rare_hit_iff (ha : ∀ n, 0 < a n) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ l ≤ stopIndex M.toSamplerData n ω (δ n),
        ∀ i, a n ≤ M.mass (live M.toSamplerData n ω l i)}) atTop (𝓝 0) ↔
    Tendsto (fun n => population n * a n * log (1 / δ n)) atTop atTop := by
  refine ⟨fun ht => ?_,gaussian_rare_hit M ha hδ hd⟩
  obtain ⟨C,hC,h⟩ := gaussian_visit_survival M
  choose t hpos he _ using fun n => exists_unique_evidenceCrossing M (hδ n)
  have hg (n) := (likelihood_gap_eq M _ _).mpr (he n)
  have hu := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hδ hd hpos hg
    zero_lt_one
  simp only [RefreshSchedule.gaussian_stopIndex] at hu
  have hc := centre_log M hδ hd hpos hg
  have hlog : Tendsto (fun n => log (1 / δ n)) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [hd.eventually_lt_const (exp_pos (-b))] with n hn
      rw [one_div,log_inv]
      have hx := log_le_log (hδ n) hn.le
      rw [log_exp] at hx
      linarith only [hx]
  have hm := ht.add hu
  rw [zero_add] at hm
  apply tendsto_atTop.2
  intro B
  let D := max B 1
  filter_upwards [bounded_visit_scale hC D,hlog.eventually (eventually_ge_atTop 1),
    hc.eventually_lt_const (lt_add_one _),hlog.eventually (eventually_ge_atTop (-log M.evidence+2)),
    hm.eventually_lt_const (exp_pos (-2*((1+2*C)*D)))] with n hn hl hs hv hm'
  apply le_of_not_gt
  intro hbad
  obtain ⟨hr,h1,h2,hk⟩ := hn (ha n) hl (hbad.le.trans (le_max_left ..))
  let L := log (1 / δ n)
  let k := completed n (2*L)
  have hw := h n k (ha n) hr h1 h2
  apply hm'.not_ge
  refine le_trans (exp_le_exp.mpr ?_) (hw.trans ((measureReal_mono ?_).trans
    (measureReal_union_le ..)))
  · unfold k L
    linarith only [hk]
  intro ω hω
  apply or_iff_not_imp_right.mpr
  intro hnot
  have hx : |firstHitTime M (δ n) n ω - t n| < 1 :=
    lt_of_not_ge fun hi => hnot (Or.inl hi)
  have hu' : stopIndex M.toSamplerData n ω (δ n) ≤ k := by
    apply Nat.le_floor
    rw [← div_le_iff₀' (show 0 < population n by unfold population; positivity)]
    change firstHitTime M (δ n) n ω ≤ 2 * log (1 / δ n)
    rw [one_div,log_inv] at hv ⊢
    linarith only [hv,hs,(abs_lt.mp hx).2]
  exact fun l hl => hω l (hl.trans hu')

/-- Absence at event k is equivalent to absence throughout the prefix. -/
theorem rank_absent_iff (S : RefreshSchedule M) (a : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (∀ i, a ≤ M.mass (S.live n ω k i)) ↔
    ∀ j ≤ k, ∀ i, a ≤ M.mass (S.live n ω j i) := by
  refine ⟨fun hk j hj i => ?_,fun h => h k le_rfl⟩
  have he (u) : rankMark M a (S.live n ω k u) = 0 := ite_eq_right (hk u).not_gt
  have hz : S.liveMean n ω k (rankMark M a) = 0 := by simp [RefreshSchedule.liveMean,he]
  have hu := (rank_live_monotone S a n ω hj).trans_eq hz
  by_contra! hi
  have hp : 0 < S.liveMean n ω j (rankMark M a) := by
    apply div_pos _ (by positivity)
    exact Finset.sum_pos' (fun _ _ => rankMark_nonneg ..)
      ⟨i,Finset.mem_univ _,by simp [rankMark,cutTest,hi]⟩
  exact hp.not_ge hu

/-- The sharp first-visit criterion also gives occupancy at the stop. -/
theorem gaussian_rare_present_iff (ha : ∀ n, 0 < a n) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ i, a n ≤ M.mass (live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i)})
        atTop (𝓝 0) ↔
      Tendsto (fun n => population n * a n * log (1 / δ n)) atTop atTop := by
  have he (n) (ω : Noise M.toSamplerData n) (k : ℕ) :=
    rank_absent_iff M (.gaussian M) (a n) n ω k
  simp only [RefreshSchedule.gaussian_live] at he
  rw [← gaussian_rare_hit_iff M ha hδ hd]
  simp_rw [← he]

end ParticleReview.Shrinking
