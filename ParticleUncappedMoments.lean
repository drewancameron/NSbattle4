module

public import ParticleUncapped
public import ParticleHitBound

/-! # A3. Removing the event cap from the bounded outputs

On a missed level, the terminal cutoff supplies a fixed positive mass
gap. Its square absorbs the entire scaled discrepancy at cost O(N⁻¹ᐟ²)
in any fixed integer Lᵖ. This does not require the infinite search to
succeed almost surely.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

private theorem uncapped_bound (q : Report d H) (hb : q.kind ≠ .threshold 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ω,
      |uncappedValue S q n ω - reportValue S q n ω| ≤
        K / Real.sqrt (population n) * (S.scaledCurrentCutoffSup n H ω)^2 := by
  by_cases h : ∃ i, q.kind = .threshold i
  · obtain ⟨i,hi⟩ := h
    have hi0 : i ≠ 0 := fun he => hb (he ▸ hi)
    obtain ⟨C,hC⟩ := q.bounded
    have hc := (abs_nonneg _).trans (hC 0)
    have ht := q.interior i hi
    have hr : 0 < r q.time - r H := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg ht))
    refine ⟨2*(1+C)/(r q.time-r H)^2,by positivity,fun n ω => ?_⟩
    have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
    by_cases hm : r q.time ≤ S.currentMass n ω (completed n H)
    · have hgap := miss_le_cutoffSup S q.time.2.1 ht n ω hm
      let L := fun j => S.liveMean n ω j q.mark
      have hl : ∀ j, |L j| ≤ C := abs_liveMean S hC n ω
      have hu : |uncappedStatistic S q n ω| ≤ 1+C := by
        rw [uncappedStatistic,hi]
        exact abs_firstStrictValue_le n _ _ L hl hi0
      have hv : |statistic S q n ω| ≤ 1+C := by
        rw [statistic,hi]
        exact abs_clearanceValue_le n L hl hi0 (hit S H q.time n ω)
      rw [uncappedValue,reportValue_eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hs]
      calc
        _ ≤ Real.sqrt (population n) * (2*(1+C)) := by
          rw [two_mul]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu hv)) hs.le
        _ = 2*(1+C)/(r q.time-r H)^2 / Real.sqrt (population n) *
            (Real.sqrt (population n) * (r q.time-r H))^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgap 2) (by positivity)
    · rw [uncappedValue_agrees S q n ω (fun _ _ => lt_of_not_ge hm),sub_self,abs_zero]
      positivity
  refine ⟨0,le_rfl,fun n ω => ?_⟩
  rw [uncappedValue_agrees S q n ω (fun i hi => False.elim (h ⟨i,hi⟩))]
  simp

/-- Quantitative comparison of capped and uncapped reports, excluding
the event time. The estimate is uniform in the population. -/
theorem uncapped_gap (hrev : S.Reversible) (q : Report d H) (hb : q.kind ≠ .threshold 0)
    (k : ℕ) (hk : 0 < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      let X := fun ω => uncappedValue S q n ω - reportValue S q n ω
      MemLp X k (runLaw M.toSamplerData n) ∧
        lpNorm X k (runLaw M.toSamplerData n) ≤ D / Real.sqrt (population n) := by
  obtain ⟨K,hK,hbnd⟩ := uncapped_bound S q hb
  obtain ⟨B,hB,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev (2*k) (by omega)
    (q.time.2.1.trans q.time.2.2)
  let : ENNReal.HolderTriple (↑(2*k:ℕ)) (↑(2*k:ℕ)) (↑k) := by
    constructor
    rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  refine ⟨K * B^2, by positivity, ?_⟩
  intro n X
  let Q := S.scaledCurrentCutoffSup n H
  let μ := runLaw M.toSamplerData n
  let c := K / Real.sqrt (population n)
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨hm,hu,_⟩ := hQ n
  have hQQ : MemLp (Q • Q) k μ := hm.smul hm
  have hQQ' : lpNorm (Q • Q) k μ ≤ B^2 := by
    have he := eLpNorm_smul_le_mul_eLpNorm (p := ↑(2*k:ℕ)) (q := ↑(2*k:ℕ)) (r := ↑k)
      hm.aestronglyMeasurable hm.aestronglyMeasurable
    rw [← toReal_eLpNorm]
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top hm.eLpNorm_ne_top) he).trans
    rw [ENNReal.toReal_mul, toReal_eLpNorm, sq]
    exact mul_self_le_mul_self lpNorm_nonneg hu
  have hdom (ω) : ‖X ω‖ ≤ (c • (Q • Q)) ω := by
    simpa only [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sq] using hbnd n ω
  have hmX : Measurable X := (measurable_uncappedValue S q n).sub (measurable_reportValue S q n)
  refine ⟨(hQQ.const_smul c).mono' hmX.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real (hQQ.const_smul c) hdom).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hQQ' hc).trans_eq (div_mul_eq_mul_div _ _ _)

theorem uncapped_rowL2 (hrev : S.Reversible) (q : Report d H) (hb : q.kind ≠ .threshold 0) :
    RowL2 M (fun n ω => uncappedValue S q n ω - reportValue S q n ω) := by
  obtain ⟨D,_,hu⟩ := uncapped_gap S hrev q hb 2 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  refine ⟨fun n => (hu n).1, ?_⟩
  exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hu n).2)
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop D)

theorem uncappedValue_moments (hrev : S.Reversible) (q : Report d H)
    (hb : q.kind ≠ .threshold 0) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ n, MemLp (uncappedValue S q n) k (runLaw M.toSamplerData n) ∧
      lpNorm (uncappedValue S q n) k (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨D,hD,hu⟩ := uncapped_gap S hrev q hb k hk
  obtain ⟨B,hv⟩ := reportValue_moments S hrev q k hk
  refine ⟨D+B,fun n => ?_⟩
  have hN : 1 ≤ Real.sqrt (population n) := Real.one_le_sqrt.mpr (by
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have he : uncappedValue S q n =
      (fun ω => uncappedValue S q n ω - reportValue S q n ω) + reportValue S q n :=
    funext fun _ => (sub_add_cancel _ _).symm
  rw [he]
  exact ⟨(hu n).1.add (hv n).1, (lpNorm_add_le (hu n).1 (by exact_mod_cast hk)).trans
    (add_le_add ((hu n).2.trans (div_le_self hD hN)) (hv n).2)⟩

end ParticleReview
