module

public import ParticleFamilyTransfer
public import ParticleJointLaw
public import Mathlib.Analysis.Matrix.Normed

/-! # G2. Matrix consistency on the physical rows

The norm is the maximum absolute entry. The same approximation estimates
the limiting covariance and the population times the actual row covariance,
including when some entries or whole contrasts have zero limiting variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped Matrix.Norms.Elementwise
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem RowL2.sum {ι : Type*} (s : Finset ι) {X : ι → ∀ n, Noise M.toSamplerData n → ℝ}
    (h : ∀ i, RowL2 M (X i)) :
    RowL2 M (fun n ω => ∑ i ∈ s, X i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => memLp_const _, by simp⟩
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem RowL2.matrix_norm {X : ∀ n, Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    (hm : ∀ n i j, Measurable fun ω => X n ω i j)
    (h : ∀ i j, RowL2 M (fun n ω => X n ω i j)) :
    RowL2 M (fun n ω => ‖X n ω‖) := by
  have hs := RowL2.sum Finset.univ (fun i => RowL2.sum Finset.univ fun j => (h i j).abs)
  apply hs.of_dom
  · intro n
    simp_rw [Matrix.norm_def]
    have hx : Measurable (fun ω i j => X n ω i j) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => hm n i j
    exact hx.norm.aestronglyMeasurable
  · intro n ω
    rw [abs_of_nonneg (norm_nonneg _)]
    apply (Matrix.norm_le_iff (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _)).mpr
    intro i j
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun k => |X n ω i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (X n ω k l)) (Finset.mem_univ i))

/-- Covariance under the product law of this row, before multiplying by N. -/
def actualReportCov (Q : Fin p → Report d H) (n : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => covariance (statistic S (Q i) n) (statistic S (Q j) n) (runLaw M.toSamplerData n)

theorem reportCov_matrix_limit (hrev : S.Reversible) (Q : Fin p → Report d H)
    {C : ∀ n, Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ}
    (hm : ∀ n i j, Measurable fun ω => C n ω i j)
    (h : ∀ i j, RowL2 M (fun n ω => C n ω i j - reportCov S Q i j)) :
    RowL2 M (fun n ω => ‖C n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖C n ω - population n • actualReportCov S Q n‖) := by
  refine ⟨RowL2.matrix_norm (fun n i j => (hm n i j).sub_const _) h,
    RowL2.matrix_norm (fun n i j => (hm n i j).sub_const _) (fun i j => ?_)⟩
  let v := reportCov S Q i j
  let z n := population n * actualReportCov S Q n i j
  have hz : Tendsto z atTop (𝓝 v) := statistic_covariance S hrev (Q i) (Q j)
  have hd : RowL2 M (fun n _ => z n - v) := by
    refine ⟨fun n => memLp_const _,?_⟩
    simpa using (hz.sub_const v).norm
  apply ((h i j).sub hd).congr
  intro n ω
  exact sub_sub_sub_cancel_right ..

end ParticleReview
