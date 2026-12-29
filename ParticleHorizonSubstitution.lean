module

public import ParticleHorizonIndex
public import ParticleShrinkingTotal

/-! # Substitution of a varying event index on the original rows

The event is located using one positive payoff. The completed signed
total may use a different mark. On the exceptional set the square of
the control absorbs the full root-population error.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking.LocalIndex
variable {d : ℕ} {M : Model d} {g : PositivePayoff d} {S : RefreshSchedule M}
  {k : ∀ n, Noise M.toSamplerData n → ℕ} {D t : ℝ}
  (h : LocalIndex g S t D k) (hrev : S.Reversible) (ht : 0 ≤ t) (hd : 0 < D)
include h hrev ht hd

theorem clock {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(k n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,hl⟩ := h ε hε
  obtain ⟨K,_,hK⟩ := g.control_moments S hrev hd (by linarith : 0 ≤ t+1) 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hK
  let X n := (Real.sqrt (population n))⁻¹ • g.control S D (t+1) n
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hx : RowL2 M X := by
    refine ⟨fun n => (hK n).1.const_smul _, squeeze_zero (fun _ => lpNorm_nonneg)
      ?_ ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop K)⟩
    intro n
    unfold X
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hK n).2 (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
      (div_eq_inv_mul K _).symm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx.prob η hη)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hl] with n hn
  apply measure_mono
  intro ω he
  have hb : Real.sqrt (population n) * η ≤ g.control S D (t+1) n ω :=
    le_of_not_gt fun ha => (not_lt_of_ge he) (hn ω ha).2
  exact ((le_inv_mul_iff₀ (by unfold population; positivity :
    0 < Real.sqrt (population n))).mpr hb).trans (le_abs_self _)

variable (hm : ∀ n, Measurable (k n)) {f : Point d → ℝ} {C : ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C)
include hm hf bf

/-- The time modulus is needed only on the fixed compact interval [0,t+1]. -/
theorem substitution :
    RowL2 M (fun n ω => totalFluctuation S n ω ((k n ω:ℝ)/population n) f -
      totalFluctuation S n ω t f) := by
  let H := t+1
  have hH : 0 ≤ H := by unfold H; positivity
  let X := fun n ω => totalFluctuation S n ω ((k n ω:ℝ)/population n) f -
    totalFluctuation S n ω t f
  let Y := g.control S D H
  have hm' (n) : Measurable (X n) := by
    have he : Measurable (fun ω => gridTotal S f n ω (k n ω)) :=
      (measurable_from_prod_countable_left
        (f := fun p : Noise M.toSamplerData n × ℕ => gridTotal S f n p.1 p.2)
        (measurable_gridTotal S hf n)).comp (measurable_id.prodMk (hm n))
    simp only [X,totalFluctuation,totalAt,completed_grid]
    exact ((he.sub_const _).const_mul _).sub (((measurable_totalAt S t hf n).sub_const _).const_mul _)
  have hbound (n ω) : ‖X n ω‖ ≤ Real.sqrt (population n)*(C+C) := by
    simp only [X,totalFluctuation,totalAt,completed_grid]
    rw [Real.norm_eq_abs,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_gridTotal S bf n ω (k n ω)) (abs_gridTotal S bf n ω (completed n t)))) (Real.sqrt_nonneg _)
  refine ⟨fun n => MemLp.of_bound (hm' n).aestronglyMeasurable _
    (ae_of_all _ (hbound n)),tendsto_order.mpr ⟨fun _ ha =>
      Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg,?_⟩⟩
  intro ε hε
  obtain ⟨ρ,hρ,hmod⟩ := (eventually_mem_nhdsWithin.and
    (total_oscillation S hrev hH hf bf _ (half_pos hε))).exists
  obtain ⟨η,hη,hlocal⟩ := h ρ (show 0 < ρ from hρ)
  obtain ⟨K,hK,hY⟩ := g.control_moments S hrev hd hH 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hY
  let a n := ((C+C)/η^2)/Real.sqrt (population n)
  have ha : Tendsto (fun n => a n * (K*K)) atTop (𝓝 0) := by
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    simpa using ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop ((C+C)/η^2)).mul_const (K*K)
  filter_upwards [hlocal,hmod,ha.eventually_lt_const (half_pos hε)] with n hn hmod ha
  obtain ⟨Z,hZ,hz,hb⟩ := hmod
  have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
  have hC := (abs_nonneg _).trans (bf 0)
  have ha0 : 0 ≤ a n := by dsimp [a]; positivity
  let u : ClockInterval H := ⟨t,ht,(lt_add_one t).le⟩
  have hdom (ω) : ‖X n ω‖ ≤ (Z + a n • (Y n * Y n)) ω := by
    change ‖X n ω‖ ≤ Z ω + a n * (Y n ω * Y n ω)
    by_cases hy : Y n ω < Real.sqrt (population n)*η
    · apply le_add_of_le_of_nonneg _ (mul_nonneg ha0 (mul_self_nonneg _))
      let s : ClockInterval H := ⟨(k n ω : ℝ)/population n,
        by unfold population; positivity,(hn ω hy).1⟩
      have he : dist s u < ρ := by rw [Subtype.dist_eq,Real.dist_eq]; exact (hn ω hy).2
      exact (dist_eq_norm ..).symm.le.trans (hb ω s u he)
    · apply le_add_of_nonneg_of_le (dist_nonneg.trans
        (hb ω u u (by rw [dist_self]; exact hρ)))
      have hq := le_of_not_gt hy
      have hp := mul_nonneg hs.le hη.le
      apply (hbound n ω).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hq hq hp (hp.trans hq)) ha0)
      exact le_of_eq (by unfold a; field_simp)
  have h2 := lpNorm_mul_four_four_le (hY n).1 (hY n).1
  apply lt_of_le_of_lt (lpNorm_mono_real (hZ.add (h2.1.const_smul (a n))) hdom)
  apply lt_of_le_of_lt (lpNorm_add_le hZ (by norm_num))
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg ha0]
  have hlast := (mul_le_mul_of_nonneg_left
    (h2.2.trans (mul_le_mul (hY n).2 (hY n).2 lpNorm_nonneg hK)) ha0).trans_lt ha
  exact (add_lt_add_of_le_of_lt hz hlast).trans_eq (add_halves _)

end ParticleReview.Shrinking.LocalIndex
