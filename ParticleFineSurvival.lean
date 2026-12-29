module

public import ParticleFineIterate
public import ParticleFineGeometric
public import ParticleFinePrefix

/-! # First entrance after a fixed prefix

Strict counts are nondecreasing. Hence emptiness at the indicated index
is equivalent to no entrance, including initialization. The approximation
is uniform over all events measurable at a fixed number of sweeps. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {a u c : ℝ}

def FineHazard (c : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) b →
    ∀ (n k : ℕ) (ω : Noise M.toSamplerData n), currentMass M n ω k ≤ b →
    strictCount M t n ω k = 0 →
    |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k)
      (ω.2 k).1 (rankMark M t) - c*t| ≤ ε*t

def fineEmpty (δ : ℕ → ℝ) (a u : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | strictCount M (a / (population n * occupancyScale n (δ n))) n ω
    ⌊population n * occupancyScale n (δ n) * u⌋₊ = 0}

theorem fine_survival (hc : 0 < c) (hh : FineHazard M c)
    (hδ : ∀ n, 0 < δ n) (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ha : 0 < a) (hu : 0 < u) (J₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ E : Set (Noise M.toSamplerData n),
      MeasurableSet[deletionSigma M.toSamplerData n (completed n J₀)] E →
      |(runLaw M.toSamplerData n).real (E ∩ fineEmpty M δ a u n) -
        exp (-(c*a*u)) * (runLaw M.toSamplerData n).real E| < η := by
  let ε := η / 4 / (a*u)
  have he : 0 < ε := by unfold ε; positivity
  have he' : 0 < η / 4 := by positivity
  obtain ⟨b,hb,h⟩ := hh he
  obtain ⟨J,hJ,hq⟩ := fine_prefix_compact M hb J₀
  let L n := population n * occupancyScale n (δ n)
  have hL : Tendsto L atTop atTop := fine_geometric_scale hδ hr
  have hg := fine_geometric_completed hδ hr hu (mul_pos hc ha) (Nat.cast_nonneg (α := ℝ) J)
  filter_upwards [hq.eventually_lt_const he',
    (fine_prefix_zero M hδ hr ha J).eventually_lt_const he',
    (hL.const_div_atTop a).eventually_lt_const hb, hL.eventually_ge_atTop (c*a),
    fine_completed_le hδ hr J hu, Metric.tendsto_nhds.mp hg _ he'] with n hn hz ht hn' hj hg'
  intro E hE
  let μ := runLaw M.toSamplerData n
  have hE' := deletionSigma_mono_index M n
    (show completed n J₀ ≤ completed n J from Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ)
        (by unfold population; positivity : 0 ≤ population n))) _ hE
  have hl : 0 < L n := occupancyNorm_pos ..
  have ht' := div_pos ha hl
  have hs : 1 - c * (a/L n) ∈ Icc (0:ℝ) 1 := by
    rw [← mul_div_assoc]
    exact ⟨sub_nonneg.mpr ((div_le_one hl).mpr hn'),sub_le_self _ (by positivity)⟩
  have hi := fine_iterate M hj hE' ht' he hs (h ⟨ht', ht⟩ n)
  rw [← mul_div_assoc c a] at hi
  have hf : (⌊L n * u⌋₊ : ℝ) * (ε * (a / L n)) ≤ η/4 := by
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hl hu).le)
      (mul_pos he ht').le).trans_eq ?_
    unfold ε
    field_simp
  rw [Real.dist_eq] at hg'
  have hm : μ.real E ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine (abs_sub_le _ ((1-c*a/L n)^(⌊L n*u⌋₊-completed n J) * μ.real E) _).trans_lt ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (measureReal_nonneg (μ := μ) (s := E))]
  refine lt_of_le_of_lt (add_le_add hi (mul_le_of_le_one_right (abs_nonneg _) hm)) ?_
  exact (add_lt_add (add_lt_add (add_lt_add_of_le_of_lt hf hn) hz) hg').trans_eq (by ring)

end ParticleReview.Shrinking
