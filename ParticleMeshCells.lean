module

public import ParticleMeshDisjoint
public import ParticleMeshCubeLaw
public import ParticleMeshMonomial

/-! # The law of finitely many exponentiated rank increments at the strict hit

The cells are pairwise disjoint half-open intervals in rescaled rank.
Their joint law is specified by its mixed moments, with factorization
against the Gaussian evidence phase on the same row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {x : Point d} {L A : Fin m → ℝ} {δ : ℕ → ℝ}

/-- One coordinate per rank interval, read after the first strict hit. -/
def meshCells (L A : Fin m → ℝ) (ha : ∀ i, L i ≤ A i) (δ : ℕ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin m) : Set.Icc (0:ℝ) 1 :=
  let k := stopIndex M.toSamplerData n ω (δ n)
  ⟨Real.exp (-(meshTotal M (A i) n ω k - meshTotal M (L i) n ω k)),
    Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (sub_nonneg.mpr (meshTotal_mono M (ha i) n ω k)))⟩

theorem meshCells_measurable (L A : Fin m → ℝ) (ha : ∀ i, L i ≤ A i)
    (δ : ℕ → ℝ) (n : ℕ) : Measurable (meshCells M L A ha δ n) := by
  have hm (a : ℝ) :=
    (measurable_from_prod_countable_left
      (f := fun z : Noise M.toSamplerData n × ℕ => meshTotal M a n z.1 z.2)
      (measurable_meshTotal M a n)).comp
        (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))
  exact Measurable.of_eval fun i => (((hm (A i)).sub (hm (L i))).neg.exp).subtype_mk

theorem meshCells_product (ha : ∀ i, L i ≤ A i) (δ : ℕ → ℝ)
    (k : Fin m → ℕ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (∏ i, (((meshCells M L A ha δ n ω i).val : ℂ) ^ k i)) =
      ∏ i, meshIntervalLaplace M (L i) (A i) (k i) n ω (stopIndex M.toSamplerData n ω (δ n)) := by
  simp only [meshCells,meshIntervalLaplace,← Complex.ofReal_pow,← Real.exp_nat_mul,mul_neg,neg_mul]

theorem meshCells_joint (hx : M.V x = 0) (hl : ∀ i, 0 ≤ L i) (ha : ∀ i, L i ≤ A i)
    (hd : ∀ i j, i ≠ j → A i ≤ L j ∨ A j ≤ L i)
    (hδ : ∀ n, 0 < δ n) (h0 : Tendsto δ atTop (𝓝 0)) (k : Fin m → ℕ) (s : ℝ) :
    Tendsto (fun n => ∫ ω, (∏ i, (((meshCells M L A ha δ n ω i).val : ℂ) ^ k i)) *
        meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
      (𝓝 ((∏ i, (Real.exp (-(A i - L i)*meshExponent M x (k i)) : ℂ)) *
        (Real.exp (-(s^2/2)*lateVariance M) : ℂ))) := by
  simp_rw [meshCells_product]
  exact mesh_disjoint_joint M hx Finset.univ hl ha (fun i => Nat.cast_nonneg (k i)) hd
    (K := fun n ω => stopIndex M.toSamplerData n ω (δ n))
    (fun _ => measurable_stopIndex ..) (gaussian_late_stop M hδ h0) hδ h0 s

/-- One probability law with the analytical cell moments works for all
continuous observables and all Fourier parameters at the strict hit. -/
theorem meshCells_law (hx : M.V x = 0) (hl : ∀ i, 0 ≤ L i) (ha : ∀ i, L i ≤ A i)
    (hd : ∀ i j, i ≠ j → A i ≤ L j ∨ A j ≤ L i)
    (hδ : ∀ n, 0 < δ n) (h0 : Tendsto δ atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1),
      (∀ k : Fin m → ℕ,
        (∫ y : Fin m → Set.Icc (0:ℝ) 1, ∏ i, (((y i).val : ℂ)^k i) ∂(ν : Measure _)) =
          ∏ i, (Real.exp (-(A i - L i)*meshExponent M x (k i)) : ℂ)) ∧
      (∀ f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ, Continuous f → ∀ s : ℝ,
        Tendsto (fun n => ∫ ω, f (meshCells M L A ha δ n ω) *
          meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
          (𝓝 ((∫ y, f y ∂(ν : Measure _)) * (Real.exp (-(s^2/2)*lateVariance M) : ℂ)))) := by
  let X := meshCells M L A ha δ
  let c (k : Fin m → ℕ) := ∏ i, (Real.exp (-(A i - L i)*meshExponent M x (k i)) : ℂ)
  have hm := meshCells_measurable M L A ha δ
  have h (k : Fin m → ℕ) :
      Tendsto (fun n => ∫ ω, ∏ i, (((X n ω i).val : ℂ)^k i) ∂runLaw M.toSamplerData n)
        atTop (𝓝 (c k)) := by
    simpa [meshEvidencePhase,meshPhase,X,c] using meshCells_joint M hx hl ha hd hδ h0 k 0
  obtain ⟨ν,hν,hf⟩ := mesh_cube_law M.toSamplerData X hm c h
  refine ⟨ν,hν,fun f hfc s => ?_⟩
  have hv : ‖(Real.exp (-(s^2/2)*lateVariance M) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (lateVariance_pos M).le
  obtain ⟨b,hb,hb'⟩ := mesh_compact M.toSamplerData X hm (meshEvidencePhase M δ s)
    (meshEvidencePhase_measurable M δ s) (fun _ _ => (meshPhase_norm ..).le) _ hv
    (fun k => ⟨c k,h k,meshCells_joint M hx hl ha hd hδ h0 k s⟩) f hfc
  rwa [tendsto_nhds_unique hb (hf f hfc)] at hb'

end ParticleReview.Shrinking
