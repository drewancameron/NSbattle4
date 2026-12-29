module

public import ParticleLateTransferLaw
public import WeakMomentConvergence
import all ParticleBandMomentTransfer

/-! # Moments of unbounded observations under varying row laws

A cubic tail on the late rows gives a uniform bound for the increase in
the clipped second moment when the clipping level is raised arbitrarily.
Fatou's lemma gives square integrability on those rows and on the weak
limit. The first finitely many rows need no integrability hypothesis.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking

variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
  {Y : A → ℝ}

/-- The upper clipping radius can be arbitrarily large. -/
private theorem time_clip_gain (hm : AEMeasurable Y Q) {C : ℝ}
    (ht : ∀ y : ℝ, 1 ≤ y → Q.real {ω | y ≤ |Y ω|} ≤ C / y ^ 3)
    {R : ℝ} (hr : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S) :
    (∫ ω, bandClipSq S (Y ω) ∂Q) ≤ 8*C/R + ∫ ω, bandClipSq R (Y ω) ∂Q := by
  have hC : 0 ≤ C := by simpa using measureReal_nonneg.trans (ht 1 le_rfl)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt S (one_lt_two : (1:ℝ) < 2)
  have hb : S ≤ 2^k * R := hk.le.trans (le_mul_of_one_le_right (by positivity) hr)
  clear hk
  induction k generalizing R with
  | zero =>
    rw [pow_zero,one_mul] at hb
    refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg (by positivity) (zero_le_one.trans hr)))
    exact integral_mono (bandClipSq_integrable hm S) (bandClipSq_integrable hm R)
      (fun _ => min_le_min le_rfl (pow_le_pow_left₀ hs hb 2))
  | succ k ih =>
    have hr' : 1 ≤ 2 * R := by linarith
    have h := ih hr' (by rwa [← mul_assoc,← pow_succ])
    have hu := (bandClipSq_gain hm R (2*R)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (ht R hr) (sq_nonneg _)) _)
    refine h.trans ((add_le_add le_rfl hu).trans_eq ?_)
    have hp : 0 < R := zero_lt_one.trans_le hr
    field_simp
    ring

private theorem time_clip_memLp (hm : AEMeasurable Y Q) {B : ℝ}
    (hb : ∀ l : ℕ, (∫ ω, bandClipSq l (Y ω) ∂Q) ≤ B) :
    MemLp Y 2 Q := by
  have hu (l : ℕ) : (∫⁻ ω, ENNReal.ofReal (bandClipSq l (Y ω)) ∂Q) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (bandClipSq_integrable hm l)
      (ae_of_all _ fun _ => le_min (sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hb l)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω => sq_nonneg (Y ω))).mpr ?_⟩
  calc
    _ ≤ ∫⁻ ω, liminf (fun l : ℕ => ENNReal.ofReal (bandClipSq l (Y ω))) atTop ∂Q := by
      refine lintegral_mono fun ω => le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |Y ω|] with l hl
      exact ENNReal.ofReal_le_ofReal (le_min le_rfl (sq_le_sq.mpr (hl.trans (le_abs_self _))))
    _ ≤ ENNReal.ofReal B := (lintegral_liminf_le'
      (f := fun l ω => ENNReal.ofReal (bandClipSq (l : ℕ) (Y ω)))
      (fun l => (bandClipSq_integrable hm l).aemeasurable.ennreal_ofReal)).trans
        (liminf_le_of_frequently_le' (.of_forall hu))
    _ < ⊤ := ENNReal.ofReal_lt_top

private theorem time_clip_limit (hi : MemLp Y 2 Q) :
    Tendsto (fun l : ℕ => ∫ ω, bandClipSq l (Y ω) ∂Q) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => Y ω ^ 2)
    (fun l => (bandClipSq_integrable hi.aemeasurable l).aestronglyMeasurable)
    hi.integrable_sq ?_ ?_
  · intro l
    refine ae_of_all _ fun ω => ?_
    change ‖min (Y ω ^ 2) ((l:ℝ)^2)‖ ≤ Y ω ^ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left ..
  · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |Y ω|] with l hl
    exact (min_eq_left (sq_le_sq.mpr (hl.trans (le_abs_self _)))).symm

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ}

/-- The row variables may be unbounded. Neither the rows nor the limit
are assumed to have finite moments in advance. -/
theorem time_moments_of_tail (h : TendstoInDistribution X atTop Y P Q) {C : ℝ}
    (ht : ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → (P n).real {ω | y ≤ |X n ω|} ≤ C / y ^ 3) :
    (∀ᶠ n in atTop, MemLp (X n) 2 (P n)) ∧ MemLp Y 2 Q ∧
    Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 (∫ ω, Y ω ∂Q)) ∧
    Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q)) ∧
    Tendsto (fun n => variance (X n) (P n)) atTop (𝓝 (variance Y Q)) := by
  have hw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h
  have hb : ∀ᶠ n in atTop, ∀ l : ℕ, (∫ ω, bandClipSq l (X n ω) ∂P n) ≤ 8*C/1 + 1 := by
    filter_upwards [ht] with n hn
    intro l
    refine (time_clip_gain (h.forall_aemeasurable n) hn le_rfl l (Nat.cast_nonneg _)).trans
      (add_le_add le_rfl ?_)
    simpa using integral_mono (bandClipSq_integrable (h.forall_aemeasurable n) 1)
      (integrable_const (μ := P n) ((1:ℝ)^2)) (fun _ => min_le_right ..)
  have hi := hb.mono fun n hn => time_clip_memLp (h.forall_aemeasurable n) hn
  have hz := time_clip_memLp h.aemeasurable_limit (B := 8*C/1 + 1)
    (fun l => le_of_tendsto (hw (bandClipSq l)) (hb.mono fun _ hn => hn l))
  have hs : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q)) := by
    refine late_limit (fun l : ℕ => hw (bandClipSq l)) (time_clip_limit hz) ?_
    intro ε hε
    have hc : Tendsto (fun l : ℕ => 8*C/(l:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hc.eventually_le_const hε,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)]
      with l hl hr
    filter_upwards [ht,hi] with n hn hin
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (integral_mono
      (bandClipSq_integrable (h.forall_aemeasurable n) l) hin.integrable_sq
      (fun _ => min_le_left ..))),sub_le_iff_le_add]
    refine (le_of_tendsto (time_clip_limit hin) (Eventually.of_forall fun k =>
      time_clip_gain (h.forall_aemeasurable n) hn hr k (Nat.cast_nonneg _))).trans
      (add_le_add hl le_rfl)
  have hm : Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 (∫ ω, Y ω ∂Q)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hi
    have hi' n := hN (n + N) (Nat.le_add_left _ _)
    obtain ⟨B,hB⟩ := hs.bddAbove_range
    have h' : TendstoInDistribution (fun n => X (n+N)) atTop Y (fun n => P (n+N)) Q :=
      ⟨fun _ => h.forall_aemeasurable _,h.aemeasurable_limit,
        h.tendsto.comp (tendsto_add_atTop_nat N)⟩
    rw [← tendsto_add_atTop_iff_nat N]
    exact tendsto_integral_of_dist_and_sq_bound h' (fun n => (hi' n).integrable one_le_two)
      (hz.integrable one_le_two) (fun n => (hi' n).integrable_sq) hz.integrable_sq
      (B := B) (fun n => hB (mem_range_self (n+N)))
  refine ⟨hi,hz,hm,hs,?_⟩
  rw [variance_eq_sub hz]
  refine (hs.sub (hm.pow 2)).congr' ?_
  filter_upwards [hi] with n hn
  exact (variance_eq_sub hn).symm

end ParticleReview.Shrinking
