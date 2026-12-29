module

public import ParticleShrinkingInfinite
public import ParticleShrinkingIndex

/-! # Infinite deletion sums and shrinking likelihood stops

Only consistency uses reversibility. The comparison at the actual strict
likelihood stop is deterministic and uniform over all input streams, even
when the reported mark is signed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B δ : ℝ}

/-- The infinite total converges to the prior integral in each positive
integer Lᵖ. The finite horizon here depends on the accuracy alone once
the envelope of the mark is fixed. -/
theorem infiniteTotal_lp (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => infiniteTotal S f n ω - ∫ x, f x ∂M.prior
    (∀ n, MemLp (X n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (X n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro X
  refine ⟨fun n => MemLp.of_bound
    ((measurable_infiniteTotal S hf n).sub_const _).aestronglyMeasurable
    (B + |∫ x, f x ∂M.prior|) (ae_of_all _ fun ω => ?_),?_⟩
  · rw [Real.norm_eq_abs]
    exact (abs_sub ..).trans (add_le_add (abs_infiniteTotal S bf n ω) le_rfl)
  refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ => he.trans_le lpNorm_nonneg,?_⟩
  intro ε hε
  obtain ⟨H,hH,ht⟩ := remainingWeight_horizon B (half_pos hε)
  obtain ⟨K,hm⟩ := total_sup_moments S hrev hH hf bf p hp
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlim := (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop K
  filter_upwards [hlim.eventually_lt_const (half_pos hε)] with n hn
  let Y := supError H (fun ω t => totalFluctuation S n ω t f)
  let s := Real.sqrt (population n)
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hy : MemLp Y p (runLaw M.toSamplerData n) := (hm n).1
  let Z := (fun _ : Noise M.toSamplerData n => ε/2) + s⁻¹ • Y
  have hz : MemLp Z p (runLaw M.toSamplerData n) :=
    (memLp_const _).add (hy.const_smul _)
  have hb (ω) : ‖X n ω‖ ≤ Z ω := by
    rw [Real.norm_eq_abs]
    apply (abs_sub_le _ (gridTotal S f n ω (completed n H)) _).trans
    refine add_le_add ((infiniteTotal_gridTotal_le S bf n ω _).trans (ht n)) ?_
    change _ ≤ s⁻¹ * Y ω
    rw [le_inv_mul_iff₀ hs]
    have hb : BddAbove (range fun t : ClockInterval H => |totalFluctuation S n ω t f|) :=
      ⟨_,forall_mem_range.mpr fun u => totalFluctuation_bound S bf n ω u⟩
    apply le_trans _ (le_ciSup hb ⟨H,hH,le_rfl⟩)
    rw [totalFluctuation,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_rfl
  apply (lpNorm_mono_real hz hb).trans_lt
  apply (lpNorm_add_le (f := fun _ => ε/2) (g := s⁻¹ • Y)
    (memLp_const _) (by exact_mod_cast hp : (1:ENNReal) ≤ p)).trans_lt
  rw [lpNorm_const (by positivity) (NeZero.ne _), probReal_univ, Real.one_rpow,
    mul_one, Real.norm_of_nonneg (half_pos hε).le, lpNorm_const_smul, coe_nnnorm,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hsmall := (mul_le_mul_of_nonneg_left (hm n).2 (inv_nonneg.mpr hs.le)).trans_lt
    ((div_eq_inv_mul K s).symm.trans_lt hn)
  exact (add_lt_add_right hsmall _).trans_eq (add_halves ε)

/-- At the strict likelihood stop, any bounded signed total is within
twice its envelope times the tolerance of the infinite deletion sum. -/
theorem infiniteTotal_stopped_le (bf : ∀ x, |f x| ≤ B) (hδ : 0 < δ) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    |infiniteTotal S f n ω - gridTotal S f n ω (index S hδ n ω)| ≤ 2 * B * δ := by
  have hb := (abs_nonneg _).trans (bf 0)
  exact (infiniteTotal_gridTotal_le S bf n ω _).trans
    (mul_le_mul_of_nonneg_left (weight_le S hδ n ω) (by positivity))

theorem infiniteTotal_evidence_le (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |infiniteTotal S M.likelihood n ω - S.stoppedTotal hδ n ω| ≤ 2 * δ := by
  have h := infiniteTotal_stopped_le S (f := M.likelihood) (B := 1)
    (PositivePayoff.likelihood M).bounded hδ n ω
  rw [index,PositivePayoff.likelihood_index,mul_one] at h
  exact h

variable {δs : ℕ → ℝ}

/-- Root-population equivalence, uniformly in the choice of input stream. -/
theorem infiniteTotal_stopped_root (bf : ∀ x, |f x| ≤ B) (hδ : ∀ n, 0 < δs n)
    (hd : Tendsto (fun n => Real.sqrt (population n) * δs n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ω,
      |Real.sqrt (population n) *
        (infiniteTotal S f n ω - gridTotal S f n ω (index S (hδ n) n ω))| < ε := by
  intro ε hε
  have ht := hd.const_mul (2 * B)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro ω
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (infiniteTotal_stopped_le S bf (hδ n) n ω)
    (Real.sqrt_nonneg _)).trans_lt
  rwa [mul_left_comm]

theorem infiniteTotal_evidence_root (hδ : ∀ n, 0 < δs n)
    (hd : Tendsto (fun n => Real.sqrt (population n) * δs n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ω,
      |Real.sqrt (population n) *
        (infiniteTotal S M.likelihood n ω - S.stoppedTotal (hδ n) n ω)| < ε := by
  simpa only [index,PositivePayoff.likelihood_index] using!
    infiniteTotal_stopped_root S (f := M.likelihood) (PositivePayoff.likelihood M).bounded hδ hd

end ParticleReview.Shrinking
