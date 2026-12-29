module

public import ParticleMeshFractions
public import ParticleMeshLevels
public import ParticleMeshCompactTransfer

/-! # Finite-dimensional laws of the live strict rank fractions at the physical hit

Level i uses the strict upper cut A(i+1)/N. The jth increment occupies
[A(j), A(j+1)) in rescaled rank. Both zero-width intervals and repeated
observations of a cut are allowed. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {A δ : ℕ → ℝ} {ρ : ℝ}

/-- All continuous tests of a finite fraction vector factor against the
evidence phase. Its limiting law is the image under meshCDF of a cube
law specified by its monomials. -/
theorem mesh_fractions_joint (hx : M.V x = 0) (m : ℕ) (hz : A 0 = 0) (hm : Monotone A)
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    ∃ ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1),
      (∀ k : Fin m → ℕ,
        (∫ y : Fin m → Set.Icc (0:ℝ) 1, ∏ i, (((y i).val : ℂ)^k i) ∂(ν : Measure _)) =
          ∏ i : Fin m, (Real.exp (-(A (i.val+1)-A i.val)*meshExponent M x (k i)) : ℂ)) ∧
      ∀ f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ, Continuous f → ∀ s : ℝ,
        Tendsto (fun n => ∫ ω, f (meshFractions M (fun i => A (i.val+1)) δ n ω) *
          meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
          (𝓝 ((∫ y, f (meshCDF (ρ*M.evidence) (meshMass_pos M hr) y) ∂(ν : Measure _)) *
            (Real.exp (-(s^2/2)*lateVariance M) : ℂ))) := by
  let L := fun i : Fin m => A i.val
  let B := fun i : Fin m => A (i.val+1)
  have hl (i : Fin m) : 0 ≤ L i := hz ▸ hm (Nat.zero_le i.val)
  have ha (i : Fin m) : L i ≤ B i := hm (Nat.le_succ _)
  have hu := meshMass_pos M hr
  obtain ⟨ν,hν,ht⟩ := meshCells_law M hx hl ha (meshLevels_disjoint hm) hδ (mesh_tolerance_zero hρ)
  refine ⟨ν,hν,fun f hf s => ?_⟩
  have hc := continuous_meshCDF (m := m) (ρ*M.evidence) hu
  exact mesh_compact_transfer M.toSamplerData (meshFractions M B δ)
    (fun n ω => meshCDF (ρ*M.evidence) hu (meshCells M L B ha δ n ω))
    (measurable_meshFractions M B δ)
    (fun n => hc.measurable.comp (meshCells_measurable M L B ha δ n))
    (fun _ he => meshFractions_close M L B ha (meshLevels_sum hz) hδ hr hρ he)
    (meshEvidencePhase M δ s) (meshEvidencePhase_measurable M δ s)
    (fun _ _ => (meshPhase_norm ..).le) f hf (ht _ (hf.comp hc) s)

end ParticleReview.Shrinking
