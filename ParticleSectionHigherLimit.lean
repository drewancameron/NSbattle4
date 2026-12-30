module

public import ParticleSectionResponse
import RecordCutSupMoments
import InitialObservationCLT

/-! # Absolute moments of vanishing errors on the direct rows

Choose an integer above twice the desired order. Its moment controls
the square of the desired power, so the weak limit at zero suffices. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform integer moment bounds upgrade convergence in probability to
convergence of absolute moments of every positive real order. -/
theorem section_error_moments {Y : ∀ n, DirectNoise X Ω n → ℝ}
    (hm : ∀ n, Measurable (Y n))
    (hb : ∀ p : ℕ, 0 < p → ∃ C : ℝ, ∀ n,
      MemLp (Y n) p (directLaw π μ n) ∧ lpNorm (Y n) p (directLaw π μ n) ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (directLaw π μ n).real {ζ | ε ≤ |Y n ζ|}) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    (∀ n, Integrable (fun ζ => |Y n ζ| ^ r) (directLaw π μ n)) ∧
    Tendsto (fun n => ∫ ζ, |Y n ζ| ^ r ∂directLaw π μ n) atTop (𝓝 0) := by
  have hz : TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun _ _ => (0:ℝ)) atTop (fun _ => (0:ℝ)) (directLaw π μ) (directLaw π μ 0) := by
    refine ⟨fun _ => aemeasurable_const,aemeasurable_const,?_⟩
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => Subtype.ext ?_
    simp [Measure.map_const]
  have hd := tendstoInDistribution_of_row_perturbation (Ω := DirectNoise X Ω)
    hz hm (fun _ => measurable_const) (fun ε hε => by
      simpa [Real.norm_eq_abs,ofReal_measureReal] using ENNReal.tendsto_ofReal (he ε hε))
  have hc : Continuous (fun x : ℝ => |x| ^ r) :=
    continuous_id'.abs.rpow_const fun _ => Or.inr hr.le
  obtain ⟨p,hp⟩ := exists_nat_gt (r * (↑(2:ℕ) : ℝ))
  have hp0 : 0 < p := by exact_mod_cast (lt_trans (by positivity) hp : (0:ℝ) < p)
  obtain ⟨C,hC⟩ := hb p hp0
  have hs (n) : Integrable (fun ζ => (|Y n ζ| ^ r)^2) (directLaw π μ n) ∧
      (∫ ζ, (|Y n ζ| ^ r)^2 ∂directLaw π μ n) ≤ 1 + C^p := by
    obtain ⟨hi,hle⟩ := integral_nonneg_pow_bound hp0 (fun ζ => norm_nonneg (Y n ζ))
      (hC n).1.norm (by rw [lpNorm_norm (hC n).1.aestronglyMeasurable]; exact (hC n).2 :
        lpNorm (fun ζ => ‖Y n ζ‖) p (directLaw π μ n) ≤ C)
    have hdom (ζ) : ‖(|Y n ζ| ^ r)^2‖ ≤ 1 + ‖Y n ζ‖^p := by
      rw [Real.norm_of_nonneg (sq_nonneg _),← Real.rpow_mul_natCast (abs_nonneg _)]
      rcases le_total |Y n ζ| 1 with h|h
      · exact (Real.rpow_le_one (abs_nonneg _) h (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [Real.norm_eq_abs,← Real.rpow_natCast]
        exact (Real.rpow_le_rpow_of_exponent_le h hp.le).trans (le_add_of_nonneg_left zero_le_one)
    have hI := (integrable_const (1:ℝ)).add hi
    have hJ := hI.mono' (((hc.measurable.comp (hm n)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ hdom)
    refine ⟨hJ,(integral_mono hJ hI fun ζ => (le_abs_self _).trans (hdom ζ)).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hle
  have h := hd.continuous_comp hc
  refine ⟨fun n => ((memLp_two_iff_integrable_sq
    (h.forall_aemeasurable n).aestronglyMeasurable).mpr (hs n).1).integrable (by norm_num),?_⟩
  simpa [Real.zero_rpow hr.ne'] using
    (integral_tendsto_of_dist_and_row_sq_bound h (B := 1 + C^p) hs).2

/-- Apply the error criterion to a pair of reports on the same labelled row. -/
theorem section_difference_moments {U V : ∀ n, DirectNoise X Ω n → ℝ}
    (hmU : ∀ n, Measurable (U n)) (hmV : ∀ n, Measurable (V n))
    (hbU : ∀ p : ℕ, 0 < p → ∃ C : ℝ, ∀ n,
      MemLp (U n) p (directLaw π μ n) ∧ lpNorm (U n) p (directLaw π μ n) ≤ C)
    (hbV : ∀ p : ℕ, 0 < p → ∃ C : ℝ, ∀ n,
      MemLp (V n) p (directLaw π μ n) ∧ lpNorm (V n) p (directLaw π μ n) ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (directLaw π μ n).real {ζ | ε ≤ |U n ζ - V n ζ|}) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    (∀ n, Integrable (fun ζ => |U n ζ - V n ζ| ^ r) (directLaw π μ n)) ∧
    Tendsto (fun n => ∫ ζ, |U n ζ - V n ζ| ^ r ∂directLaw π μ n) atTop (𝓝 0) := by
  refine section_error_moments (Y := fun n ζ => U n ζ - V n ζ)
    (fun n => (hmU n).sub (hmV n)) ?_ he hr
  intro p hp
  obtain ⟨A,hA⟩ := hbU p hp
  obtain ⟨B,hB⟩ := hbV p hp
  exact ⟨A+B,fun n => ⟨(hA n).1.sub (hB n).1,
    (lpNorm_sub_le (g := V n) (hA n).1 (by exact_mod_cast hp : (1:ENNReal) ≤ ↑p)).trans
      (add_le_add (hA n).2 (hB n).2)⟩⟩

end ParticleReview.Growing
