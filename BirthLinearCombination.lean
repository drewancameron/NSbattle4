module

public import BirthBracket
public import BirthVarianceSum

/-! # Finite linear combinations of event tests and their conditional covariances -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace NestedSampling
variable {d m : ℕ}

/-- Every individual realized birth innovation is linear on a finite family of
bounded Borel tests, including arbitrary deterministic zero coefficients. -/
theorem birthInnovation_linearCombination (D : SamplerData d) (n k : ℕ) (a : Fin m → ℝ)
    (f : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (ω : Noise D n) :
    birthInnovation D n k (fun x => ∑ i, a i * f i x) ω =
      ∑ i, a i * birthInnovation D n k (f i) ω := by
  have hwalk (l : ℝ) (x : Point d) : walkTest D l (fun y => ∑ i, a i * f i y) x =
      ∑ i, a i * walkTest D l (f i) x := by
    let W (e : Fin D.T → Point d × ℝ) := (List.finRange D.T).foldl (fun z j => attempt D l z (e j)) x
    have hW : Measurable W := measurable_walk D measurable_const measurable_id _ measurable_const
    unfold walkTest
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i _
      obtain ⟨B,hB⟩ := hb i
      exact (show Integrable (fun e => f i (W e)) _ from .of_bound
        ((hf i).comp hW).aestronglyMeasurable B (ae_of_all _ fun e => hB (W e))).const_mul _
  simp only [birthInnovation, survivorBirthMean, hwalk, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  ring

/-- Conditional variance of a finite linear combination, expanded in the actual
completed-filtration conditional cross moments. -/
theorem condExp_birthInnovation_linearCombination_sq (D : SamplerData d) (n k : ℕ)
    (a : Fin m → ℝ) (f : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    let X := birthInnovation D n k (fun x => ∑ i, a i * f i x)
    let Y i := birthInnovation D n k (f i)
    let μ := runLaw D n
    let F := completedFiltration D n k
    μ[X*X | F] =ᵐ[μ] fun ω => ∑ i, ∑ j, a i * a j * μ[Y i * Y j | F] ω := by
  intro X Y μ F
  let G i j := (a i * a j) • (Y i * Y j)
  have hlin : X*X = ∑ i, ∑ j, G i j := by
    ext ω
    simp only [Pi.mul_apply, X, birthInnovation_linearCombination D n k a f hf hb,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_apply, G, Pi.smul_apply, smul_eq_mul, Y]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have iG i j : Integrable (G i j) μ :=
    (integrable_birthInnovation_mul D n k k _ _ (hf i) (hf j) (hb i) (hb j)).const_mul _
  have hc i j : μ[G i j | F] =ᵐ[μ] (a i * a j) • μ[Y i * Y j | F] :=
    condExp_smul _ _ _
  have hr i := condExp_finsetSum (fun j (_ : j ∈ Finset.univ) => iG i j) F
  rw [hlin]
  filter_upwards [condExp_finsetSum (fun i (_ : i ∈ Finset.univ) =>
    integrable_finsetSum' _ fun j _ => iG i j) F,
    ae_all_iff.mpr hr, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hc i))] with ω h₁ h₂ h₃
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    h₁.trans (by simp only [Finset.sum_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul])

/-- The same finite expansion for the fluid live covariance at any mass-clock time. -/
theorem fluidLiveVariance_linearCombination (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (s : ClockInterval H) (a : Fin m → ℝ) (f : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    testCov (fluidLiveMean M s) (fun x => ∑ i, a i * f i x) (fun x => ∑ i, a i * f i x) =
      ∑ i, ∑ j, a i * a j * testCov (fluidLiveMean M s) (f i) (f j) := by
  let μ := strictTrimProbability M (fluidRecordPath M hH s) (fluidCutoffPath H s)
    (fluidRecordPath_cut_mass M hH s)
  have he (u : Point d → ℝ) : fluidLiveMean M s u = ∫ x, u x ∂(μ : Measure _) :=
    (fluidRecordPath_integral_cut M hH s u).symm
  have hL i : MemLp (f i) 2 (μ : Measure _) := MemLp.of_bound
    (hf i).aestronglyMeasurable (hb i).choose (ae_of_all _ (hb i).choose_spec)
  let g i := fun x => a i * f i x
  have hg i : MemLp (g i) 2 (μ : Measure _) := (hL i).const_mul _
  have hsum := memLp_finsetSum Finset.univ fun i _ => hg i
  have hcov (u v : Point d → ℝ) (hu : MemLp u 2 (μ : Measure _)) (hv : MemLp v 2 (μ : Measure _)) :
      testCov (fluidLiveMean M s) u v = ProbabilityTheory.covariance u v (μ : Measure _) := by
    rw [ProbabilityTheory.covariance_eq_sub hu hv]
    simp only [testCov, he]
    rfl
  change testCov _ (fun x => ∑ i, g i x) (fun x => ∑ i, g i x) = _
  rw [hcov _ _ hsum hsum, ProbabilityTheory.covariance_fun_sum_fun_sum hg hg]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hcov _ _ (hL i) (hL j)]
  simp only [g, ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
  ring

end NestedSampling
