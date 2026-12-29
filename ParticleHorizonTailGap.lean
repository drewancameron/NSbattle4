module

public import ParticleHorizonTailLimit

/-! # A fixed-time approximation for totals of marks constant near the peak

After strict clearance all later completed totals of such a mark coincide
with the current total. The failure probability absorbs any fixed power
of the population, including after centring and root-population scaling.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ}
  {b c B H : ℝ}

private theorem clearance_lp (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    {Y : ∀ n, Noise M.toSamplerData n → ℝ} (hm : ∀ n, Measurable (Y n))
    (hB : 0 ≤ B) (hY : ∀ n ω, ‖Y n ω‖ ≤ Real.sqrt (population n) * B)
    (he : ∀ᶠ n in atTop, ∀ ω, S.currentMass n ω (completed n H) < r b → Y n ω = 0)
    (p : ℕ) (hp : 0 < p) :
    (∀ n, MemLp (Y n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Y n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  refine ⟨fun n => MemLp.of_bound (hm n).aestronglyMeasurable _
    (ae_of_all _ (hY n)),?_⟩
  obtain ⟨C,hC,hc⟩ := hit_failure_bound S hrev hb hH (2*p) (by positivity)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) ?_
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop (B * C ^ (p:ℝ)⁻¹))
  filter_upwards [he] with n hn
  let A := {ω | r b ≤ S.currentMass n ω (completed n H)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (S.measurable_currentMass n _)
  let s := Real.sqrt (population n)
  have hs : 0 < s := by unfold s population; positivity
  let μ := runLaw M.toSamplerData n
  let Z := A.indicator (fun _ => s * B)
  have hZ : MemLp Z p μ := (memLp_const _).indicator hA.nullMeasurableSet
  have hd (ω) : ‖Y n ω‖ ≤ Z ω := by
    by_cases h : ω ∈ A
    · simpa only [Z,indicator_of_mem h] using hY n ω
    · rw [hn ω (lt_of_not_ge h),norm_zero,show Z ω = 0 from indicator_of_notMem h _]
  refine (lpNorm_mono_real hZ hd).trans ?_
  have hz : lpNorm Z p μ = s * B * μ.real A ^ (p:ℝ)⁻¹ := by
    rw [← toReal_eLpNorm]
    unfold Z
    rw [eLpNorm_indicator_const hA.nullMeasurableSet (by positivity) (by simp)]
    simp [Measure.real, ENNReal.toReal_rpow,abs_of_nonneg hB,abs_of_pos hs]
  rw [hz]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (hc n)
    (by positivity : 0 ≤ (p:ℝ)⁻¹)) (mul_nonneg hs.le hB)).trans_eq ?_
  change s * B * (C / s ^ (2*p)) ^ (p:ℝ)⁻¹ = B * C ^ (p:ℝ)⁻¹ / s
  rw [Real.div_rpow hC (by positivity),pow_mul,
    Real.pow_rpow_inv_natCast (by positivity) hp.ne']
  field_simp

/-- A single observation may be at a deterministic horizon, a random
index, or the limit of all completed totals. -/
structure LateTotal (H : ℝ) (f : Point d → ℝ)
    (Y : ∀ n, Noise M.toSamplerData n → ℝ) : Prop where
  measurable : ∀ n, Measurable (Y n)
  bounded : ∃ C : ℝ, ∀ n ω, |Y n ω| ≤ C
  agree : ∀ᶠ n in atTop, ∀ ω, (∀ j, completed n H ≤ j →
    gridTotal S f n ω j = gridTotal S f n ω (completed n H)) →
    Y n ω = gridTotal S f n ω (completed n H)

theorem lateTotal_index (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    {J : ∀ n, Noise M.toSamplerData n → ℕ} (hm : ∀ n, Measurable (J n))
    (hJ : ∀ᶠ n in atTop, ∀ ω, completed n H ≤ J n ω) :
    LateTotal S H f (fun n ω => gridTotal S f n ω (J n ω)) := by
  refine ⟨fun n => ?_,⟨B,fun n ω => abs_gridTotal S bf n ω _⟩,?_⟩
  · exact (measurable_from_prod_countable_left
      (f := fun z : Noise M.toSamplerData n × ℕ => gridTotal S f n z.1 z.2)
      (measurable_gridTotal S hf n)).comp (measurable_id.prodMk (hm n))
  · filter_upwards [hJ] with n hn
    exact fun ω he => he _ (hn ω)

theorem lateTotal_horizon (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    LateTotal S H f (fun n ω => totalAt S (T n) f n ω) := by
  apply lateTotal_index S hf bf (J := fun n _ => completed n (T n)) (fun _ => measurable_const)
  filter_upwards [ht.eventually (eventually_ge_atTop H)] with n hn
  exact fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity))

theorem lateTotal_stopped (hH : 0 ≤ H) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    LateTotal S H f (fun n ω => gridTotal S f n ω (S.stopIndex n ω (δ n))) := by
  apply lateTotal_index S hf bf (fun n => S.measurable_stopIndex n (hδ n))
  filter_upwards [eventually_completed_lt_index S hδ hd hH] with n hn
  simpa only [index,PositivePayoff.likelihood_index] using fun ω => (hn ω).le

theorem lateTotal_infinite (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    LateTotal S H f (infiniteTotal S f) := by
  refine ⟨measurable_infiniteTotal S hf,⟨B,abs_infiniteTotal S bf⟩,
    Eventually.of_forall fun n ω he => ?_⟩
  exact tendsto_nhds_unique (gridTotal_tendsto_infiniteTotal S bf n ω)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (completed n H)).mono fun j hj =>
      (he j hj).symm))

/-- The centring cancels in the comparison. Any fixed comparison horizon
strictly beyond the constant region's boundary is valid. -/
theorem lateTotal_gap (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (hcut : ∀ x, M.mass x < r b → f x = c)
    {Y : ∀ n, Noise M.toSamplerData n → ℝ} (hy : LateTotal S H f Y)
    (p : ℕ) (hp : 0 < p) :
    let Z := fun n ω => Real.sqrt (population n) * (Y n ω - totalAt S H f n ω)
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro Z
  obtain ⟨C,hC⟩ := hy.bounded
  have hB := (abs_nonneg _).trans (bf 0)
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 (Classical.arbitrary _))
  have hm (n) : Measurable (Z n) := by
    exact ((hy.measurable n).sub (measurable_gridTotal S hf n _)).const_mul _
  refine clearance_lp S hrev hb hH hm (add_nonneg hc hB) ?_ ?_ p hp
  · intro n ω
    unfold Z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (hC n ω) (abs_gridTotal S bf n ω _))) (Real.sqrt_nonneg _)
  · filter_upwards [hy.agree] with n hn
    intro ω hω
    unfold Z
    rw [hn ω (fun _ hj => gridTotal_eq_of_cut S hcut hω hj)]
    exact mul_eq_zero_of_right _ (sub_self _)

end ParticleReview.Shrinking
