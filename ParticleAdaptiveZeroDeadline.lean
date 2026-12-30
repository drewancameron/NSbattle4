module

public import ParticleAdaptiveZeroLLN
import RecordCutSupBounds

/-! # A finite deadline for a nonnegative adaptive payoff

Search completed events through a fixed horizon and return zero if none
passes. For a horizon strictly beyond the crossing the probability of a
miss, including a hit only after the deadline, decays faster than any
inverse population power. The same bounds hold for fixed deviations of
the reported index in population units. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (A : AdaptiveRule M)

/-- Return the first strict hit in the completed grid, or zero on a miss. -/
def zeroDeadline (f : Point d → ℝ) (δ H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ :=
  if A.zeroIndex f δ n ω ≤ completed n H then A.zeroIndex f δ n ω else 0

theorem measurable_zeroDeadline {f : Point d → ℝ} (hf : Measurable f) (δ H : ℝ) (n : ℕ) :
    Measurable (A.zeroDeadline f δ H n) :=
  Measurable.ite (measurableSet_le (A.measurable_zeroIndex hf δ n) measurable_const)
    (A.measurable_zeroIndex hf δ n) measurable_const

variable (f : Point d → ℝ) (δ H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)

theorem zeroDeadline_le : A.zeroDeadline f δ H n ω ≤ completed n H := by
  unfold zeroDeadline
  split <;> simp_all

/-- A missed deadline is detected using the finite grid alone. Equality
at a grid point does not count as a hit. -/
theorem zeroDeadline_eq_zero_iff :
    A.zeroDeadline f δ H n ω = 0 ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ completed n H → 0 ≤ A.zeroGap f δ n ω j := by
  constructor
  · intro h j hj hjH
    by_contra! hneg
    have hle := (A.zeroIndex_le_of_hit hj hneg).trans hjH
    rw [zeroDeadline, ite_eq_left hle] at h
    exact A.zeroIndex_eq_zero_iff.mp h ⟨j,hj,hneg⟩
  · intro h
    unfold zeroDeadline
    split
    · rename_i hle
      apply A.zeroIndex_eq_zero_iff.mpr
      intro hhit
      obtain ⟨hk,hg⟩ := A.zeroIndex_spec hhit
      exact hg.not_ge (h _ hk hle)
    · rfl

theorem zeroDeadline_eq_iff {k : ℕ} (hk : 1 ≤ k) :
    A.zeroDeadline f δ H n ω = k ↔
      k ≤ completed n H ∧ A.zeroGap f δ n ω k < 0 ∧
        ∀ j : ℕ, 1 ≤ j → j < k → 0 ≤ A.zeroGap f δ n ω j := by
  constructor
  · intro he
    unfold zeroDeadline at he
    split at he
    · subst k
      exact ⟨by assumption,(A.zeroIndex_spec (A.zeroIndex_pos_iff.mp hk)).2,
        fun _ hj hjk => A.zeroGap_nonneg_of_lt_zeroIndex hj hjk⟩
    · omega
  · rintro ⟨hkH,hgap,hbefore⟩
    have hle := A.zeroIndex_le_of_hit hk hgap
    have hhit : A.zeroHit f δ n ω := ⟨k,hk,hgap⟩
    obtain ⟨hj,hjgap⟩ := A.zeroIndex_spec hhit
    rw [zeroDeadline, ite_eq_left (hle.trans hkH)]
    exact le_antisymm hle (le_of_not_gt fun h => hjgap.not_ge (hbefore _ hj h))

/-- A finite search formula, independent of any test after the deadline. -/
theorem zeroDeadline_search :
    let J := (Finset.Icc 1 (completed n H)).filter (fun j => A.zeroGap f δ n ω j < 0)
    A.zeroDeadline f δ H n ω = if h : J.Nonempty then J.min' h else 0 := by
  intro J
  split
  · rename_i h
    have hm := J.min'_mem h
    obtain ⟨hk,hgap⟩ := Finset.mem_filter.mp hm
    obtain ⟨hk1,hkH⟩ := Finset.mem_Icc.mp hk
    refine (A.zeroDeadline_eq_iff f δ H n ω hk1).mpr ⟨hkH,hgap,?_⟩
    intro j hj hjk
    exact le_of_not_gt fun hneg => hjk.not_ge (J.min'_le _ <|
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hjk.le.trans hkH⟩,hneg⟩)
  · rename_i h
    exact (A.zeroDeadline_eq_zero_iff f δ H n ω).mpr fun j hj hjH =>
      le_of_not_gt fun hneg => h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hjH⟩,hneg⟩⟩

section Rates
variable {f δ H} {κ B t : ℝ}
    (hκ : 0 < κ) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hb : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : zeroGapCentre M f δ t = 0)
    (hl : ∀ s, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s)
    (hr : ∀ s, t < s → zeroGapCentre M f δ s < 0) (htH : t < H)

include hκ hA hf hb in
private theorem control_rate (hH : 0 ≤ H) {a : ℝ} (ha : 0 < a)
    (F : ∀ n, Set (Noise M.toSamplerData n))
    (hF : ∀ᶠ n in atTop, ∀ ω ∈ F n, Real.sqrt (population n)*a ≤ A.markedControl f H n ω)
    (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real (F n))
      atTop (𝓝 0) := by
  let q := 2*(p+1)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨K,_,hK⟩ := raw_markedControl_moments M hκ hH hA hf hb q hq
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hN.const_div_atTop (K^q / a^q))
  · exact Eventually.of_forall fun n => mul_nonneg
      (pow_nonneg (by unfold population; positivity) _) measureReal_nonneg
  filter_upwards [hF] with n hn
  have hpop : 0 < population n := by unfold population; positivity
  obtain ⟨hi,hi'⟩ := integral_nonneg_pow_bound hq
    (A.markedControl_nonneg f H n) (hK n).1 (hK n).2
  let b := Real.sqrt (population n)*a
  have htail := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    pow_nonneg (A.markedControl_nonneg f H n ω) q) hi (b^q)
  have hb' : 0 ≤ b := by unfold b; positivity
  have ht : b^q * (runLaw M.toSamplerData n).real (F n) ≤ K^q :=
    (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω =>
      pow_le_pow_left₀ hb' (hn ω hω) q) (pow_nonneg hb' q)).trans (htail.trans hi')
  have he : b^q = (population n)^p * population n * a^q := by
    unfold b
    rw [mul_pow]
    congr 1
    rw [show q = 2*(p+1) from rfl, pow_mul, Real.sq_sqrt hpop.le, pow_succ]
  rw [le_div_iff₀ hpop, le_div_iff₀ (pow_pos ha q)]
  rw [he] at ht
  exact le_trans (le_of_eq (by ring)) ht

include hκ hA hf h0 hb hδ ht hl hr htH in
private theorem deadline_rate (_heq : zeroGapCentre M f δ t = 0) {ε : ℝ} (hε : 0 < ε)
    (F : ∀ n, Set (Noise M.toSamplerData n))
    (hF : ∀ n ω, 1 ≤ A.zeroDeadline f δ H n ω →
      A.zeroDeadline f δ H n ω = A.zeroIndex f δ n ω →
      |(A.zeroDeadline f δ H n ω : ℝ) / population n - t| < ε → ω ∉ F n) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real (F n))
      atTop (𝓝 0) := by
  obtain ⟨η,hη,hlocal⟩ := A.zero_localize_control hf h0 hb hδ ht htH hl hr hε
  have hp : 0 < 1+δ := by positivity
  apply A.control_rate hκ hA hf hb (ht.trans htH).le (div_pos hη hp) F _ p
  filter_upwards [hlocal] with n hn
  intro ω hω
  rw [← mul_div_assoc, div_le_iff₀' hp]
  by_contra! hsmall
  obtain ⟨hhit,hH,hnear⟩ := hn ω hsmall
  have hle : A.zeroIndex f δ n ω ≤ completed n H := by
    calc
      _ = completed n ((A.zeroIndex f δ n ω : ℝ) / population n) := (completed_grid _ _).symm
      _ ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hH
        (by unfold population; positivity))
  have he : A.zeroDeadline f δ H n ω = A.zeroIndex f δ n ω := ite_eq_left hle
  exact hF n ω (he.symm ▸ (A.zeroIndex_spec hhit).1) he (by rw [he]; exact hnear) hω

include hκ hA hf h0 hb hδ ht heq hl hr htH

theorem zeroDeadline_miss_rate (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | A.zeroDeadline f δ H n ω = 0}) atTop (𝓝 0) :=
  A.deadline_rate hκ hA hf h0 hb hδ ht hl hr htH heq zero_lt_one _
    (fun _ _ h _ _ => Nat.ne_of_gt h) p

theorem zeroDeadline_ne_rate (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | A.zeroDeadline f δ H n ω ≠ A.zeroIndex f δ n ω}) atTop (𝓝 0) :=
  A.deadline_rate hκ hA hf h0 hb hδ ht hl hr htH heq zero_lt_one _
    (fun _ _ _ h _ => not_ne_iff.mpr h) p

theorem zeroDeadline_deviation_rate (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | ε ≤ |(A.zeroDeadline f δ H n ω : ℝ) / population n - t|}) atTop (𝓝 0) :=
  A.deadline_rate hκ hA hf h0 hb hδ ht hl hr htH heq hε _
    (fun _ _ _ _ h => h.not_ge) p

theorem zeroDeadline_miss_prob :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | A.zeroDeadline f δ H n ω = 0})
      atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.zeroDeadline_miss_rate hκ hA hf h0 hb hδ ht heq hl hr htH 0)

theorem zeroDeadline_ne_prob :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | A.zeroDeadline f δ H n ω ≠ A.zeroIndex f δ n ω}) atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.zeroDeadline_ne_rate hκ hA hf h0 hb hδ ht heq hl hr htH 0)

theorem zeroDeadline_lln (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.zeroDeadline f δ H n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
  simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
    (A.zeroDeadline_deviation_rate hκ hA hf h0 hb hδ ht heq hl hr htH ε hε 0)

end Rates
end ParticleReview.AdaptiveRule
