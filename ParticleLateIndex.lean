module

public import ParticleLateTransfer
public import ParticleLateBound
public import ParticleShrinkingInfinite

/-! # Uncapped observations from uniform finite-interval bounds

For each fixed row the deterministic remaining weight permits truncation
arbitrarily far out on the same stream. No relation between the upper
truncation and population is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {f : Point d → ℝ} {B : ℝ}

/-- Root-population control uniform in the terminal event of a finite
window. The comparison horizon tends to infinity after the population. -/
def UniformLate (S : RefreshSchedule M) (f : Point d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop,
    ∀ k : ℕ, completed n (l:ℝ) ≤ k →
      L2Cap (runLaw M.toSamplerData n)
        (fun ω => ⨆ i : ℕ, if completed n (l:ℝ) ≤ i ∧ i ≤ k then
          |Real.sqrt (population n) * (gridTotal S f n ω i - totalAt S l f n ω)| else 0) ε

private theorem UniformLate.approx (h : UniformLate S f) (bf : ∀ x, |f x| ≤ B)
    {Y : ∀ n, Noise M.toSamplerData n → ℝ} (hm : ∀ n, Measurable (Y n))
    (hb : ∀ n ω, |Y n ω| ≤ B)
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ K, completed n l ≤ K → ∀ ω,
      ∃ i, (completed n l ≤ i ∧ i ≤ K) ∧
        |Y n ω - gridTotal S f n ω i| ≤ 2*B*remainingWeight n K) :
    LateApprox S f Y := by
  refine ⟨hm,fun n => MemLp.of_bound (hm n).aestronglyMeasurable B (ae_of_all _ (hb n)),?_⟩
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with l hh
  filter_upwards [hh,hl l] with n hn hY
  let q := Real.sqrt (population n)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hB := (abs_nonneg _).trans (bf 0)
  have hlim : Tendsto (fun K => q * (2*B*remainingWeight n K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*B)).const_mul q
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop (completed n l)).and
    (hlim.eventually_lt_const (half_pos hε))).exists
  apply (((L2Cap.const _ (half_pos hε).le).add (hn K hK)).weaken (add_halves ε).le).lp
  intro ω
  obtain ⟨i,hi,he⟩ := hY K hK ω
  let T := totalAt S l f n ω
  let F (j : ℕ) := if completed n l ≤ j ∧ j ≤ K then
    |q * (gridTotal S f n ω j - T)| else 0
  have hbound : BddAbove (range F) := by
    refine ⟨q * (B + |T|),forall_mem_range.mpr fun j => ?_⟩
    unfold F
    split
    · rw [abs_mul,abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
        (add_le_add (abs_gridTotal S bf n ω j) le_rfl)) hq
    · positivity
  have hs : |q * (gridTotal S f n ω i - T)| ≤ ⨆ j, F j :=
    (ite_eq_left hi : F i = _).symm.trans_le (le_ciSup hbound i)
  have hd : |q * (Y n ω - gridTotal S f n ω i)| ≤ ε/2 := by
    rw [abs_mul,abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left he hq).trans hsmall.le
  rw [show q * (Y n ω - T) = q * (Y n ω - gridTotal S f n ω i) +
    q * (gridTotal S f n ω i - T) by ring]
  exact (abs_add_le ..).trans (add_le_add hd hs)

/-- A measurable event index may use the whole stream. Its only
localization condition is a lower bound through each fixed horizon. -/
theorem UniformLate.index (h : UniformLate S f) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) {k : ∀ n, Noise M.toSamplerData n → ℕ}
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n (l:ℝ) ≤ k n ω) :
    LateApprox S f (fun n ω => gridTotal S f n ω (k n ω)) := by
  refine h.approx bf (fun n => ?_) (fun n ω => abs_gridTotal S bf n ω _) ?_
  · exact (measurable_from_prod_countable_left
      (f := fun z : Noise M.toSamplerData n × ℕ => gridTotal S f n z.1 z.2)
      (measurable_gridTotal S hf n)).comp (measurable_id.prodMk (hm n))
  intro l
  filter_upwards [hl l] with n hn
  intro K hK ω
  refine ⟨min (k n ω) K,⟨le_min (hn ω) hK,min_le_right ..⟩,?_⟩
  rcases le_total (k n ω) K with hle | hle
  · rw [min_eq_left hle,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two ((abs_nonneg _).trans (bf 0))) (Real.exp_nonneg _)
  · rw [min_eq_right hle]
    exact gridTotal_tail S bf n ω hle

/-- The infinite deletion sum admits the same root-population approximation. -/
theorem UniformLate.infinite (h : UniformLate S f) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) : LateApprox S f (infiniteTotal S f) :=
  h.approx bf (measurable_infiniteTotal S hf) (abs_infiniteTotal S bf)
    (fun _ => Eventually.of_forall fun n K hK ω =>
      ⟨K,⟨hK,le_rfl⟩,infiniteTotal_gridTotal_le S bf n ω K⟩)

end ParticleReview.Shrinking
