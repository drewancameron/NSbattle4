module

public import ParticleWideObstructionRank
public import ParticleGrowingDrift

/-! # A one-sided prior strip on a subsequence of wide batches

The signed prior term in G4.44 uses the original mark at the observed
cut and at the deterministic reference mass of batch j+1. If the width
divided by √N is unbounded, one fixed Borel indicator of arbitrarily
small prior mass makes this term approximate the positive part of
the displacement. The error is uniform over the completed batches
and over every bounded window in scaled mass. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} (M : Model d)

/-- A deterministic mark taking values in {0,1} based on prior rank. -/
def rankMark (A : Set ℝ) : Point d → ℝ := (M.mass ⁻¹' A).indicator 1

theorem measurable_rankMark {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (rankMark M A) :=
  measurable_one.indicator (M.measurable_mass hA)

theorem rankMark_nonneg (A : Set ℝ) (x : Point d) : 0 ≤ rankMark M A x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem rankMark_le_one (A : Set ℝ) (x : Point d) : rankMark M A x ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) _

theorem integral_rankMark {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ Ioo 0 1) :
    (∫ x, rankMark M A x ∂M.prior) = volume.real A := by
  rw [rankMark,integral_indicator_one (M.measurable_mass hA),
    ← map_measureReal_apply M.measurable_mass hA,M.map_mass,measureReal_restrict_apply hA,
    inter_eq_self_of_subset_left ha]

theorem integral_cut_rankMark {A : Set ℝ} (hA : MeasurableSet A) (q : ℝ) :
    (∫ x, cutTest M q (rankMark M A) x ∂M.prior) = cumulative A q := by
  change (∫ x, (M.mass ⁻¹' Iio q).indicator ((M.mass ⁻¹' A).indicator (1 : Point d → ℝ)) x
    ∂M.prior) = _
  rw [indicator_indicator, ← preimage_inter,integral_indicator_one
    (M.measurable_mass (measurableSet_Iio.inter hA)), ← map_measureReal_apply M.measurable_mass
    (measurableSet_Iio.inter hA), M.map_mass]
  rfl

/-- The signed prior shift for the selected mark at any admissible cut q.
The residual is nonpositive, since a unit indicator can pick up at most
the entire positive displacement. The absolute estimate allows one
exceptional set of ranks common to all completed batches of the row. -/
theorem rankMark_priorShift_bound (k : Width n) {H : ℝ} {j : ℕ}
    (hj : j < completed k H) {A B : Set ℝ} (hA : MeasurableSet A) {q w : ℝ}
    (hq : q ∈ Icc 0 1) (hw : |q-r (time k (j+1))| ≤ w)
    (h : ∀ x ∈ Ico (r (time k (j+1))-w) (r (time k (j+1))+w), x ∉ B →
      (x ∈ A ↔ r (time k (j+1)) ≤ x)) :
    |sqrt (population n) * priorShift M k j q (rankMark M A) -
      exp (time k j) * max (sqrt (population n) * (q - r (time k (j+1)))) 0| ≤
      exp H * (sqrt (population n) * ranks.real B) := by
  have he := cumulative_sub_posPart hA (r_time_mem k (j+1)) hq hw h
  have ht := (time_mono k (Nat.le_succ j)).trans (time_succ_le_of_lt_completed k hj)
  rw [priorShift, integral_cut_rankMark M hA, integral_cut_rankMark M hA,
    show (r (time k j))⁻¹ = exp (time k j) by simp [r,exp_neg]]
  let b := r (time k (j+1))
  let u := sqrt (population n)
  have hu : 0 ≤ u := sqrt_nonneg _
  have hmax : max (u * (q-b)) 0 = u * max (q-b) 0 := by
    rw [mul_max_of_nonneg _ _ hu,mul_zero]
  rw [hmax, mul_left_comm, ← mul_sub, ← mul_sub,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_nonneg hu]
  exact mul_le_mul (exp_le_exp.mpr ht) (mul_le_mul_of_nonneg_left he hu)
    (mul_nonneg hu (abs_nonneg _)) (exp_pos _).le

/-- The same mark and subsequence work for every fixed scaled radius C.
For a given horizon, width sequence and mass budget, `exists_asymmetric_set`
chooses a set of ranks. The mark pulls this set back by the model mass. -/
theorem exists_asymmetric_mark (K : ∀ n, Width n) (hw : ¬ RootBound K)
    {H : ℝ} (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Point d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∫ x, f x ∂M.prior) ≤ δ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j < completed (K (φ i)) H,
      ∀ q ∈ Icc (0:ℝ) 1, sqrt (population (φ i)) * |q - r (time (K (φ i)) (j+1))| ≤ C →
        |sqrt (population (φ i)) * priorShift M (K (φ i)) j q f -
          exp (time (K (φ i)) j) * max
            (sqrt (population (φ i)) * (q - r (time (K (φ i)) (j+1)))) 0| ≤ ε := by
  obtain ⟨A,hA,ha,hvol,φ,hφ,h⟩ := exists_asymmetric_set K hw hH hδ
  refine ⟨rankMark M A,measurable_rankMark M hA,rankMark_nonneg M A,rankMark_le_one M A,
    (integral_rankMark M hA ha).trans_le hvol,φ,hφ,?_⟩
  intro C ε hε
  have hlim : Tendsto (fun i : ℕ => exp H * (δ / 2^(i+1))) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
    simpa using (hpow.const_div_atTop δ).const_mul (exp H)
  filter_upwards [hlim.eventually_le_const hε,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)] with i hi hc
  intro j hj q hq hgap
  obtain ⟨B,_,hB,hstep⟩ := h i
  have hu : 0 < sqrt (population (φ i)) := by unfold population; positivity
  exact (rankMark_priorShift_bound M _ hj hA hq ((le_div_iff₀' hu).mpr (hgap.trans hc))
    (hstep j hj)).trans ((mul_le_mul_of_nonneg_left hB (exp_pos _).le).trans hi)

end ParticleReview.Growing.Wide
