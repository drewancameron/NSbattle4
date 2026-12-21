module

public import ParticleG3Covariance
public import ParticleReportMatrix
public import ParticleCovariance

/-! # G3. Matching the deterministic two-time target to the joint sampling law

At a specified time the moving-cut observable is the record evaluated on
the deterministic strict-cut test. A completed total keeps its exact widths
and post-replacement live remainder. Both kinds may be observed at H.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped Matrix.Norms.Elementwise
namespace ParticleReview
variable {d p : ℕ} {M : Model d} {H : ℝ}

/-- Turn a deterministic G3 observation into a coordinate of the joint CLT. -/
def g3Observation (M : Model d) (i : G3Kind) (t : ClockInterval H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Report d H :=
  match i with
  | .cut =>
    let h := movingCut_test_bound M hf bf.choose_spec (r t)
    Report.record t _ h.1 ⟨_,h.2⟩
  | .total => Report.total t f hf bf

variable (S : RefreshSchedule M)

theorem g3Observation_eq (i : G3Kind) (t : ClockInterval H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (g3Observation M i t f hf bf).time = t ∧
    reportCurve S (g3Observation M i t f hf bf) = g3Response S i f t := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem g3Observation_target (i j : G3Kind) (t u : ClockInterval H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (bg : ∃ D : ℝ, ∀ x, |g x| ≤ D) :
    reportEntry S (g3Observation M i t f hf bf) (g3Observation M j u g hg bg) =
      g3Target S i f j g t u := by
  obtain ⟨ht,h₁⟩ := g3Observation_eq S i t f hf bf
  obtain ⟨hu,h₂⟩ := g3Observation_eq S j u g hg bg
  rw [reportEntry,ht,hu,h₁,h₂]
  rfl

/-- The finite-dimensional limit and both covariance comparisons at
deterministic observation times, with no cap condition on the cuts. -/
theorem g3Covariance_matrix (hrev : S.Reversible) (hH : 0 ≤ H)
    (I : Fin p → G3Kind) (F : Fin p → Point d → ℝ) (T : Fin p → ClockInterval H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    let Q := fun i => g3Observation M (I i) (T i) (F i) (hf i) (bf i)
    let C := g3Covariance S I F (fun i => T i)
    (∀ n ω, (C n ω).PosSemidef) ∧
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) ∧
    RowL2 M (fun n ω => ‖C n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖C n ω - population n • actualReportCov S Q n‖) := by
  intro Q C
  obtain ⟨hs,hc,_⟩ := jointCLT S hrev hH Q
  have hm (n i j) : Measurable (fun ω => C n ω i j) :=
    (Finset.measurable_fun_sum _ fun a _ => (measurable_g3Score S (I i) (hf i) n _ a).mul
      (measurable_g3Score S (I j) (hf j) n _ a)).div_const _
  refine ⟨g3Covariance_posSemidef S I F _,hs,hc,reportCov_matrix_limit S hrev Q hm ?_⟩
  intro i j
  have h := g3Covariance_pair S hrev hH (I i) (I j) (hf i) (hf j)
    (bf i).choose_spec (bf j).choose_spec
  rw [reportCov_apply,g3Observation_target S (I i) (I j) (T i) (T j) (F i) (F j)
    (hf i) (hf j) (bf i) (bf j)]
  exact h.rowL2.of_dom (fun n => ((hm n i j).sub_const _).aestronglyMeasurable)
    (fun n ω => le_ciSup (h.1 n ω) (T i,T j))

end ParticleReview
