module

public import ParticlePayoffGap

/-! # T2. Substituting the first strict stopping index in a signed total

Keep the same payoff for the stopping decision, allowing any bounded Borel
mark in the reported completed sum. A late hit has no deterministic time
bound. The absolute bound on the reported total and the high moments of
the finite-horizon gap control that case on the original run.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.PositivePayoff
variable {d : ℕ} {M : Model d} (g : PositivePayoff d) (S : RefreshSchedule M)
    {δ t C : ℝ} {f : Point d → ℝ}

def observed (hδ : 0 < δ) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  gridTotal S f n ω (g.index S hδ n ω)

def scaled (hδ : 0 < δ) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (g.observed S hδ f n ω - ∫ x, f x ∂M.prior)

theorem measurable_observed (hδ : 0 < δ) (hf : Measurable f) (n : ℕ) :
    Measurable (g.observed S hδ f n) := by
  apply (measurable_from_prod_countable_left
    (f := fun p : Noise M.toSamplerData n × ℕ => gridTotal S f n p.1 p.2) ?_).comp
      (measurable_id.prodMk (g.measurable_index S hδ n))
  intro k
  have h := measurable_totalAt S (k / population n) hf n
  unfold totalAt at h
  rw [completed_grid] at h
  exact h

theorem measurable_scaled (hδ : 0 < δ) (hf : Measurable f) (n : ℕ) :
    Measurable (g.scaled S hδ f n) :=
  ((g.measurable_observed S hδ hf n).sub_const _).const_mul _

theorem scaled_eq (hδ : 0 < δ) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    g.scaled S hδ f n ω =
      totalFluctuation S n ω ((g.index S hδ n ω : ℝ) / population n) f := by
  simp only [totalFluctuation,totalAt,completed_grid]
  rfl

/-- All positive integer orders on the uncapped rows, including early populations. -/
theorem scaled_moments (hrev : S.Reversible) (hδ : 0 < δ) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ C) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n, MemLp (g.scaled S hδ f n) p (runLaw M.toSamplerData n) ∧
      lpNorm (g.scaled S hδ f n) p (runLaw M.toSamplerData n) ≤ K := by
  obtain ⟨t,ht,heq,_⟩ := g.crossing M hδ
  let H := t+1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let A := C + |∫ x, f x ∂M.prior|
  have hA : 0 ≤ A := add_nonneg ((abs_nonneg _).trans (bf 0)) (abs_nonneg _)
  obtain ⟨η,hη,hlocal⟩ := g.localize S hδ ht (lt_add_one t) heq zero_lt_one
  obtain ⟨m,hm⟩ := eventually_atTop.1 hlocal
  obtain ⟨D,hD⟩ := total_sup_moments S hrev hH hf bf p hp
  obtain ⟨K,hK,hY⟩ := g.control_moments S hrev hδ hH p hp
  let Z n := supError H (fun ω u => totalFluctuation S n ω u f)
  let Y := g.control S δ H
  let B := Real.sqrt (population m)*A
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hA
  let c := A/η
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨B+(D+c*K),fun n => ?_⟩
  let W := (fun _ : Noise M.toSamplerData n => B) + (Z n + c • Y n)
  have hdom (ω) : ‖g.scaled S hδ f n ω‖ ≤ W ω := by
    have hz : 0 ≤ Z n ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    have hy : 0 ≤ Y n ω := (abs_nonneg _).trans
      (g.total_le_control S hδ n ω (⟨0,le_rfl,hH⟩ : ClockInterval H))
    have hs : |g.scaled S hδ f n ω| ≤ Real.sqrt (population n)*A := by
      rw [g.scaled_eq]
      exact totalFluctuation_bound S bf n ω _
    change |g.scaled S hδ f n ω| ≤ B + (Z n ω + c * Y n ω)
    by_cases hn : m ≤ n
    · apply le_add_of_nonneg_of_le hB
      by_cases hx : Y n ω < Real.sqrt (population n)*η
      · apply le_add_of_le_of_nonneg _ (mul_nonneg hc hy)
        let u : ClockInterval H := ⟨(g.index S hδ n ω : ℝ)/population n,
          by unfold population; positivity,(hm n hn ω hx).1⟩
        rw [g.scaled_eq]
        exact le_ciSup (f := fun v : ClockInterval H => |totalFluctuation S n ω v f|)
          ⟨_,forall_mem_range.mpr fun s => totalFluctuation_bound S bf n ω s⟩ u
      · apply le_add_of_nonneg_of_le hz
        apply hs.trans
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_not_gt hx) hc)
        exact le_of_eq (by dsimp [c]; field_simp)
    · refine le_add_of_le_of_nonneg (hs.trans ?_) (add_nonneg hz (mul_nonneg hc hy))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by
        unfold population
        exact add_le_add (Nat.cast_le.mpr (Nat.le_of_not_ge hn)) le_rfl)) hA
  have hW : MemLp W p (runLaw M.toSamplerData n) :=
    (memLp_const B).add ((hD n).1.add ((hY n).1.const_smul c))
  refine ⟨hW.mono' (g.measurable_scaled S hδ hf n).aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hW hdom).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  apply (lpNorm_add_le (memLp_const B) hp').trans
  apply add_le_add (by simp [hp.ne',Real.norm_of_nonneg hB])
  apply (lpNorm_add_le (hD n).1 hp').trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact add_le_add (hD n).2 (mul_le_mul_of_nonneg_left (hY n).2 hc)

set_option maxHeartbeats 500000 in
/-- Comparison on the same physical row. On the exceptional event the
square of the gap control absorbs the full root-population error. -/
theorem substitution (hrev : S.Reversible) (hδ : 0 < δ) (ht : 0 < t)
    (heq : g.gapCentre M δ t = 0) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    RowL2 M (fun n ω => g.scaled S hδ f n ω - totalFluctuation S n ω t f) := by
  let H := t+1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let X := fun n ω => g.scaled S hδ f n ω - totalFluctuation S n ω t f
  let Y := g.control S δ H
  have hm (n) : Measurable (X n) :=
    (g.measurable_scaled S hδ hf n).sub (((measurable_totalAt S t hf n).sub_const _).const_mul _)
  have hbound (n ω) : ‖X n ω‖ ≤ Real.sqrt (population n)*(C+C) := by
    dsimp only [X,scaled,observed,totalFluctuation]
    rw [Real.norm_eq_abs,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_gridTotal S bf n ω _) (abs_gridTotal S bf n ω (completed n t)))) (Real.sqrt_nonneg _)
  refine ⟨fun n => MemLp.of_bound (hm n).aestronglyMeasurable _
    (ae_of_all _ (hbound n)),tendsto_order.mpr ⟨fun _ ha =>
      Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg,?_⟩⟩
  intro ε hε
  obtain ⟨ρ,hρ,hmod⟩ := (eventually_mem_nhdsWithin.and
    (total_modulus_lpNorm S hrev hH hf bf (half_pos hε))).exists
  obtain ⟨η,hη,hlocal⟩ := g.localize S hδ ht (lt_add_one t) heq (show 0 < ρ from hρ)
  obtain ⟨K,hK,hY⟩ := g.control_moments S hrev hδ hH 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hY
  let a n := ((C+C)/η^2)/Real.sqrt (population n)
  have ha : Tendsto (fun n => a n * (K*K)) atTop (𝓝 0) := by
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    simpa using ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop ((C+C)/η^2)).mul_const (K*K)
  filter_upwards [hlocal,hmod,ha.eventually_lt_const (half_pos hε)] with n hn hmod ha
  have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
  have hC := (abs_nonneg _).trans (bf 0)
  have ha0 : 0 ≤ a n := by dsimp [a]; positivity
  let D := fun ω => timeModulus (fun s : ClockInterval H => totalFluctuation S n ω s f) ρ
  have hdom (ω) : ‖X n ω‖ ≤ (D + a n • (Y n * Y n)) ω := by
    have hb : ∃ B, ∀ s : ClockInterval H, |totalFluctuation S n ω s f| ≤ B :=
      ⟨_,fun s => totalFluctuation_bound S bf n ω s⟩
    change ‖X n ω‖ ≤ D ω + a n * (Y n ω * Y n ω)
    by_cases hy : Y n ω < Real.sqrt (population n)*η
    · apply le_add_of_le_of_nonneg _ (mul_nonneg ha0 (mul_self_nonneg _))
      let s : ClockInterval H := ⟨(g.index S hδ n ω : ℝ)/population n,
        by unfold population; positivity,(hn ω hy).1⟩
      let u : ClockInterval H := ⟨t,ht.le,(lt_add_one t).le⟩
      have hd : dist s u < ρ := by rw [Subtype.dist_eq,Real.dist_eq]; exact (hn ω hy).2
      unfold X
      rw [g.scaled_eq,← dist_eq_norm]
      exact dist_le_timeModulus (f := fun v : ClockInterval H => totalFluctuation S n ω v f)
        (s := s) (t := u) hb hd
    · apply le_add_of_nonneg_of_le (timeModulus_nonneg (f := fun v : ClockInterval H => totalFluctuation S n ω v f) hb ρ)
      have hq := le_of_not_gt hy
      have hp := mul_nonneg hs.le hη.le
      apply (hbound n ω).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hq hq hp (hp.trans hq)) ha0)
      exact le_of_eq (by unfold a; field_simp)
  have h2 := lpNorm_mul_four_four_le (hY n).1 (hY n).1
  apply lt_of_le_of_lt (lpNorm_mono_real (hmod.1.add (h2.1.const_smul (a n))) hdom)
  apply lt_of_le_of_lt (lpNorm_add_le hmod.1 (by norm_num))
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg ha0]
  have hlast := (mul_le_mul_of_nonneg_left
    (h2.2.trans (mul_le_mul (hY n).2 (hY n).2 lpNorm_nonneg hK)) ha0).trans_lt ha
  exact (add_lt_add_of_le_of_lt hmod.2 hlast).trans_eq (add_halves _)

end ParticleReview.PositivePayoff
