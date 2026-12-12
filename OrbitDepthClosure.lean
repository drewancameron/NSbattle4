module

public import SimplexL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Factorial depth closure at fixed population (G3.39–41) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace NestedSampling

/-- The time-simplex coefficient of a frozen source term after k substitutions. -/
def orbitDepthWeight (b t : ℝ) (k : ℕ) : ℝ := (b*t)^k/k.factorial

private theorem orbitDepthWeight_nonneg {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ orbitDepthWeight b t k := by unfold orbitDepthWeight; positivity

private theorem integral_orbitDepthWeight (b t c : ℝ) (k : ℕ) :
    b * (∫ s in 0..t, orbitDepthWeight b s k * c) = orbitDepthWeight b t (k+1)*c := by
  simp only [orbitDepthWeight,mul_pow,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,integral_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,
    pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring

/-- G3.40 on one realized run. The last coefficient multiplies the fixed-row
envelope, which is allowed to depend on the population. -/
theorem orbit_depth_expansion {H b U : ℝ} (hb : 0 ≤ b)
    (D : ℕ → ℝ → ℝ) (A : ℕ → ℝ)
    (hU : ∀ j t, t ∈ Icc 0 H → D j t ≤ U)
    (hI : ∀ j t, t ∈ Icc 0 H → IntervalIntegrable (D j) volume 0 t)
    (hrec : ∀ j t, t ∈ Icc 0 H → D j t ≤ A j + b * ∫ s in 0..t, D (j+1) s)
    (j k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    D j t ≤ (∑ i ∈ Finset.range k, orbitDepthWeight b t i * A (j+i)) +
      orbitDepthWeight b t k * U := by
  induction k generalizing j t with
  | zero => simpa [orbitDepthWeight] using hU j t ht
  | succ k ih =>
    let F (i : ℕ) (s : ℝ) := orbitDepthWeight b s i * A (j+1+i)
    let G (s : ℝ) := orbitDepthWeight b s k * U
    have hF (i : ℕ) : Continuous (F i) := by dsimp [F,orbitDepthWeight]; fun_prop
    have hG : Continuous G := by dsimp [G,orbitDepthWeight]; fun_prop
    have hsum : Continuous (fun s => ∑ i ∈ Finset.range k, F i s) :=
      continuous_finsetSum _ fun i _ => hF i
    have hi := intervalIntegral.integral_mono_on ht.1 (hI (j+1) t ht)
      ((hsum.add hG).intervalIntegrable 0 t) (fun s hs =>
        ih (j+1) (t := s) ⟨hs.1,hs.2.trans ht.2⟩)
    apply (hrec j t ht).trans ((add_le_add_right (mul_le_mul_of_nonneg_left hi hb) _).trans_eq ?_)
    change A j + b*(∫ s in 0..t, (∑ i ∈ Finset.range k, F i s) + G s) = _
    rw [intervalIntegral.integral_add (hsum.intervalIntegrable ..) (hG.intervalIntegrable ..),
      intervalIntegral.integral_finsetSum (fun i _ => (hF i).intervalIntegrable 0 t),mul_add,Finset.mul_sum]
    simp only [F,G,integral_orbitDepthWeight]
    rw [Finset.sum_range_succ']
    simp only [orbitDepthWeight, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul, Nat.add_zero]
    simp only [Nat.add_right_comm j 1, Nat.add_assoc]
    ring

private theorem weight_succ_mul (a : ℝ) (i : ℕ) :
    orbitDepthWeight a 1 (i+1) * ((i:ℝ)+1) = a * orbitDepthWeight a 1 i := by
  simp only [orbitDepthWeight,mul_one,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  field_simp

/-- Finite factorial-weighted quadratic sum, bounded by the exact exponential
moments used in G3.41. All quantities in the upper bound are independent of depth. -/
theorem sum_orbitDepthWeight_quadratic_le {a B E : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (j k : ℕ) :
    ∑ i ∈ Finset.range k, orbitDepthWeight a 1 i * (B*((j+i:ℕ)+1:ℝ)^2 + E) ≤
      Real.exp a * (B*(((j:ℝ)+1)^2 + 2*((j:ℝ)+1)*a + a^2 + a) + E) := by
  let c := orbitDepthWeight a 1
  let b := (j:ℝ)+1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h0 (m : ℕ) : ∑ i ∈ Finset.range m, c i ≤ Real.exp a := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    simpa [c,orbitDepthWeight] using
      (Real.summable_pow_div_factorial a).sum_le_tsum (Finset.range m) (fun i _ => by positivity)
  have h1 (m : ℕ) : ∑ i ∈ Finset.range m, c i * (i:ℝ) ≤ a*Real.exp a := by
    cases m with
    | zero => simpa using mul_nonneg ha (Real.exp_pos a).le
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_add_one,Nat.cast_zero,mul_zero,add_zero,c,weight_succ_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h0 m) ha
  have h2 (m : ℕ) : ∑ i ∈ Finset.range m, c i * (i:ℝ) * ((i:ℝ)-1) ≤ a*(a*Real.exp a) := by
    cases m with
    | zero => simpa using mul_nonneg ha (mul_nonneg ha (Real.exp_pos a).le)
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_add_one,add_sub_cancel_right,Nat.cast_zero,mul_zero,zero_mul,add_zero,
        c,weight_succ_mul,mul_assoc,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h1 m) ha
  have he (i : ℕ) : c i*(B*((j+i:ℕ)+1:ℝ)^2+E) =
      (B*b^2+E)*c i + (B*(2*b+1))*(c i*(i:ℝ)) + B*(c i*(i:ℝ)*((i:ℝ)-1)) := by
    dsimp [b]; push_cast; ring
  change ∑ i ∈ Finset.range k, c i*_ ≤ _
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h0 k)
    (show 0 ≤ B*b^2+E by positivity)) (mul_le_mul_of_nonneg_left (h1 k)
    (show 0 ≤ B*(2*b+1) by positivity))) (mul_le_mul_of_nonneg_left (h2 k) hB)
  exact h.trans_eq (by dsimp [b]; ring)

/-- The fixed-population Lᵖ depth closure of G4.21. The finite-row
envelope U disappears at fixed row before taking any uniform bound in N. -/
theorem lpNorm_le_of_orbit_depth_expansion_order {p : ENNReal} (hp : 1 ≤ p)
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a U B E : ℝ} (ha : 0 ≤ a) (hU : 0 ≤ U)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (j : ℕ) (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ)
    (A : ℕ → Ω → ℝ) (hm : ∀ i, MemLp (A i) p μ)
    (hbound : ∀ i, lpNorm (A i) p μ ≤ B*((i:ℝ)+1)^2+E)
    (hexpand : ∀ k ω, |X ω| ≤ (∑ i ∈ Finset.range k, orbitDepthWeight a 1 i * A (j+i) ω) +
      orbitDepthWeight a 1 k * U) :
    MemLp X p μ ∧ lpNorm X p μ ≤ Real.exp a * (B*(((j:ℝ)+1)^2 + 2*((j:ℝ)+1)*a + a^2 + a) + E) := by
  let c := fun i => orbitDepthWeight a 1 i
  let K := Real.exp a * (B*(((j:ℝ)+1)^2 + 2*((j:ℝ)+1)*a + a^2 + a) + E)
  have bc (i : ℕ) : 0 ≤ c i := orbitDepthWeight_nonneg ha zero_le_one i
  refine ⟨.of_bound hX U (ae_of_all _ fun ω => by simpa [orbitDepthWeight] using hexpand 0 ω), ?_⟩
  have sumBound (k : ℕ) : (∑ i ∈ Finset.range k, c i*lpNorm (A (j+i)) p μ) ≤ K :=
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound (j+i)) (bc i))).trans
      (sum_orbitDepthWeight_quadratic_le ha hB hE j k)
  have hlim : Tendsto (fun k => K + c k*U) atTop (𝓝 K) := by
    simpa [c,orbitDepthWeight] using tendsto_const_nhds.add
      ((Real.summable_pow_div_factorial a).tendsto_atTop_zero.mul_const U)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro k
  let Y (i : ℕ) := c i • A (j+i)
  let u := c k*U
  have hY i : MemLp (Y i) p μ := (hm _).const_smul _
  have hu : 0 ≤ u := mul_nonneg (bc _) hU
  have hs : MemLp (∑ i ∈ Finset.range k, Y i) p μ := memLp_finsetSum' _ (fun i _ => hY i)
  have hmaj (ω : Ω) : |X ω| ≤ ((∑ i ∈ Finset.range k, Y i) : Ω → ℝ) ω + u := by
    simpa [Y,u,c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hexpand k ω
  apply (lpNorm_mono_real (hs.add (memLp_const u)) hmaj).trans
  apply (lpNorm_add_le hs hp).trans
  have hsum := lpNorm_sum_le (s := Finset.range k) (fun i _ => hY i) hp
  have he i : lpNorm (Y i) p μ = c i * lpNorm (A (j+i)) p μ := by
    simp [Y,lpNorm_const_smul,Real.norm_eq_abs,abs_of_nonneg (bc i)]
  simp_rw [he] at hsum
  change lpNorm (∑ i ∈ Finset.range k, Y i) p μ + lpNorm (fun _ : Ω => u) p μ ≤ K + u
  rw [lpNorm_const (zero_lt_one.trans_le hp).ne' (NeZero.ne μ)]
  simpa [Real.norm_of_nonneg hu] using add_le_add_left (hsum.trans (sumBound k)) u

/-- The fixed-population L² depth closure of G3.40–41. The finite-row
envelope U disappears at fixed row before taking any uniform bound in N. -/
theorem lpNorm_le_of_orbit_depth_expansion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a U B E : ℝ} (ha : 0 ≤ a) (hU : 0 ≤ U)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (j : ℕ) (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ)
    (A : ℕ → Ω → ℝ) (hm : ∀ i, MemLp (A i) 2 μ)
    (hbound : ∀ i, lpNorm (A i) 2 μ ≤ B*((i:ℝ)+1)^2+E)
    (hexpand : ∀ k ω, |X ω| ≤ (∑ i ∈ Finset.range k, orbitDepthWeight a 1 i * A (j+i) ω) +
      orbitDepthWeight a 1 k * U) :
    MemLp X 2 μ ∧ lpNorm X 2 μ ≤ Real.exp a * (B*(((j:ℝ)+1)^2 + 2*((j:ℝ)+1)*a + a^2 + a) + E) :=
  lpNorm_le_of_orbit_depth_expansion_order (by norm_num : (1 : ENNReal) ≤ 2)
    μ ha hU hB hE j X hX A hm hbound hexpand

end NestedSampling
