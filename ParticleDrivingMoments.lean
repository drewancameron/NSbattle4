module

public import ParticleDrivingSplit
import BirthVarianceSum

/-! # Mixed second moments for the scheduled driving vector

G2T.37–39 with different deterministic observation times. Orthogonality
leaves a completed-history cross bracket through the earlier time. Its
expected value converges by the eventwise L¹ comparison and bracket LLN.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H : ℝ} {U V : ℝ → Point d → ℝ}

private def crossCell (U V : ℝ → Point d → ℝ) (n k : ℕ) : Noise M.toSamplerData n → ℝ :=
  let s := ((k+1 : ℕ) : ℝ) / population n
  (runLaw M.toSamplerData n)[S.birthInnovation n k (U s) * S.birthInnovation n k (V s)
    | completedFiltration M.toSamplerData n k]

private theorem sum_diagonal (k l : ℕ) (q : ℕ → ℕ → ℝ)
    (hoff : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range l, i ≠ j → q i j = 0) :
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l, q i j) =
      ∑ i ∈ Finset.range (min k l), q i i := by
  have hsub : Finset.range (min k l) ⊆ Finset.range k := Finset.range_mono (min_le_left ..)
  rw [← Finset.sum_subset hsub (f := fun i => ∑ j ∈ Finset.range l, q i j) ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hl := (lt_min_iff.mp (Finset.mem_range.mp hi)).2
    exact Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hl)
      (fun j hj hn => hoff i (hsub hi) j hj hn.symm)
  · intro i hi h
    apply Finset.sum_eq_zero
    intro j hj
    apply hoff i hi j hj
    intro he
    apply h
    exact Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hi)
      (he.symm ▸ Finset.mem_range.mp hj))

private theorem birthSum_product (t v : ClockInterval H)
    (hU : RegularCurve H U) (hV : RegularCurve H V) (n : ℕ) :
    (∫ ω, birthSum S t U n ω * birthSum S v V n ω ∂runLaw M.toSamplerData n) =
      (∑ i ∈ Finset.range (completed n (min t v : ClockInterval H)),
        ∫ ω, crossCell S U V n i ω ∂runLaw M.toSamplerData n) / population n := by
  let μ := runLaw M.toSamplerData n
  let s (k : ℕ) := ((k+1 : ℕ) : ℝ) / population n
  let X (k : ℕ) := S.birthInnovation n k (U (s k))
  let Y (k : ℕ) := S.birthInnovation n k (V (s k))
  let K := completed n t
  let L := completed n v
  have hN : 0 < population n := by unfold population; positivity
  have hu := curve_on_event t.2 hU n
  have hv := curve_on_event v.2 hV n
  have hi (i) (hi : i ∈ Finset.range K) (j) (hj : j ∈ Finset.range L) :
      Integrable (fun ω => X i ω * Y j ω) μ :=
    S.integrable_birthInnovation_mul n i j _ _ (hu i hi).1 (hv j hj).1 (hu i hi).2 (hv j hj).2
  have ho (i) (hi : i ∈ Finset.range K) (j) (hj : j ∈ Finset.range L) (hne : i ≠ j) :
      (∫ ω, X i ω * Y j ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact S.integral_birthInnovation_mul_eq_zero n h _ _
        (hu i hi).1 (hv j hj).1 (hu i hi).2 (hv j hj).2
    · simp_rw [mul_comm (X i _)]
      exact S.integral_birthInnovation_mul_eq_zero n h _ _
        (hv j hj).1 (hu i hi).1 (hv j hj).2 (hu i hi).2
  have hm : Monotone (completed n) :=
    fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hN.le)
  have hmin : completed n (min t v : ClockInterval H) = min K L := hm.map_min
  change (∫ ω, ((∑ i ∈ Finset.range K, X i ω) / Real.sqrt (population n)) *
    ((∑ j ∈ Finset.range L, Y j ω) / Real.sqrt (population n)) ∂μ) = _
  simp_rw [div_mul_div_comm, Real.mul_self_sqrt hN.le, Finset.sum_mul, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ fun i h => integrable_finsetSum _ (hi i h), hmin]
  congr 1
  refine (Finset.sum_congr rfl fun i h => integral_finsetSum _ (hi i h)).trans ?_
  rw [sum_diagonal K L (fun i j => ∫ ω, X i ω * Y j ω ∂μ) ho]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_condExp ((completedFiltration M.toSamplerData n).le i)
      (f := X i * Y i)).symm

private theorem crossCell_tendsto (hrev : S.Reversible) (u : ClockInterval H)
    (hU : RegularCurve H U) (hV : RegularCurve H V) :
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n u),
      ∫ ω, crossCell S U V n k ω ∂runLaw M.toSamplerData n) / population n) atTop
      (𝓝 (∫ s in Ioo 0 (u:ℝ), testCov (fluidLiveMean M s) (U s) (V s))) := by
  let D := M.toSamplerData
  let A := crossCell S U V
  let c (n k : ℕ) :=
    let s := ((k+1 : ℕ) : ℝ) / population n
    testCov (fluidLiveMean M s) (U s) (V s)
  let K n := completed n u
  let L := ∫ s in 0..(u:ℝ), testCov (fluidLiveMean M s) (U s) (V s)
  have hH := u.2.1.trans u.2.2
  obtain ⟨hu,⟨B,hb⟩,tu⟩ := hU
  obtain ⟨hv,⟨C,hc⟩,tv⟩ := hV
  have bu s hs x := (hb s hs x).trans (le_max_left B C)
  have bv s hs x := (hc s hs x).trans (le_max_right B C)
  have hL : Tendsto (fun n => (∑ k ∈ Finset.range (K n),
      ∫ ω, |A n k ω - c n k| ∂runLaw D n) / population n) atTop (𝓝 0) := by
    simpa only [A,c,K,D,crossCell, ← Nat.cast_add_one] using S.completed_event_covariance_L1 hrev hH U V hu hv bu bv u
  have hV : Tendsto (fun n => (∑ k ∈ Finset.range (K n), c n k) / population n)
      atTop (𝓝 L) := by
    apply varianceSum_tendsto_of_bracket D _ A (fun _ _ => integrable_condExp) _ _ hL
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (S.completedBorelTimeBirthBracketLLN_right hrev hH U V hu hv bu bv tu tv hε)
      (fun _ => bot_le)
    exact fun _ => measure_mono fun _ h => ⟨u,h⟩
  have he : Tendsto (fun n => (∑ k ∈ Finset.range (K n), ∫ ω, A n k ω ∂runLaw D n) /
      population n - (∑ k ∈ Finset.range (K n), c n k) / population n) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hL
    intro n
    have hN : 0 < population n := by unfold population; positivity
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hN, ← Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ hN.le
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    have hi : Integrable (A n k) (runLaw D n) := integrable_condExp
    have h := norm_integral_le_integral_norm (μ := runLaw D n) (fun ω => A n k ω - c n k)
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
    exact h
  simpa only [sub_add_cancel,zero_add,L,intervalIntegral.integral_of_le u.2.1,
    integral_Ioc_eq_integral_Ioo] using he.add hV

theorem birthSum_second_moment (hrev : S.Reversible) (t v : ClockInterval H)
    (hU : RegularCurve H U) (hV : RegularCurve H V) :
    Tendsto (fun n => ∫ ω, birthSum S t U n ω * birthSum S v V n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 (∫ s in Ioo 0 (min (t:ℝ) (v:ℝ)), testCov (fluidLiveMean M s) (U s) (V s))) := by
  simp_rw [birthSum_product S t v hU hV]
  exact crossCell_tendsto S hrev (min t v) hU hV

/-- Mixed second moments converge with both initialization and completed
births included, on each pair of coordinates of the same run. -/
theorem driving_second_moment (hrev : S.Reversible) (t v : ClockInterval H)
    (hU : RegularCurve H U) (hV : RegularCurve H V) :
    Tendsto (fun n => ∫ ω,
      S.generalDrivingNoise t (U 0) U n ω * S.generalDrivingNoise v (V 0) V n ω
        ∂runLaw M.toSamplerData n) atTop (𝓝 (generalDrivingCov M t (U 0) U v (V 0) V)) := by
  simp_rw [driving_split S t.2 v.2 hU hV]
  exact (birthSum_second_moment S hrev t v hU hV).const_add _

theorem driving_lpNorm_tendsto (hrev : S.Reversible) (t : ClockInterval H)
    (hU : RegularCurve H U) :
    Tendsto (fun n => lpNorm (S.generalDrivingNoise t (U 0) U n) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 (Real.sqrt (generalDrivingCov M t (U 0) U t (U 0) U))) := by
  apply (driving_second_moment S hrev t t hU hU).sqrt.congr
  intro n
  have hm := S.measurable_generalDrivingNoise t _ _ n
    (hU.1 0 ⟨le_rfl,t.2.1.trans t.2.2⟩) hU.1 hU.2.1
  simp_rw [← sq, ← lpNorm_two_sq_eq_integral_sq _ hm, Real.sqrt_sq lpNorm_nonneg]

end ParticleReview
