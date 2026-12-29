module

public import ParticleMeshHitResult
public import ParticleMeshGridTransfer

/-! # Reduction of the physical stopping time to a finite earlier observation

For each accuracy and failure probability, one deterministic grid suffices
at every sufficiently late fixed prefix and then every sufficiently large
population. Both the grid and the normalized remainder use the original
Gaussian row. No independence hypothesis is imposed. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ} {ρ ε η : ℝ}

/-- The two small-energy calculations give the same coefficient. -/
theorem meshPolarMass_eq (hx : M.V x = 0) :
    meshPolarMass M x = meshEllipsoidMass M x :=
  tendsto_nhds_unique (meshPolar_tendsto M hx (meshRadius_limit M hx))
    (mesh_sublevel_ellipsoid M hx)

theorem mesh_time_prefix (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) (he : 0 < ε) (hη : 0 < η) :
    let p := peakExponent M
    let u := ρ * M.evidence
    ∃ h : ℝ, 0 < h ∧ ∃ m : ℕ, ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω |
        ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
          (population n)^(p-1/2) * (sqrt (population n) *
            (normalizedRemainder M δ n ω - M.evidence)) / M.evidence -
          meshPeakCoefficient M x * (meshGrid p h m u
            (fun a => meshTotal M a n ω (completed n J)) - u^p / (p+1))|} ≤ η := by
  intro p u
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hu : 0 < u := mul_pos hr hz
  have hc := meshPeakCoefficient_pos M x
  have h₁ := mesh_time_expansion M hx hδ hr hρ ht hdim _ (half_pos he)
  have h₂ := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp h₁
  rw [ENNReal.toReal_zero] at h₂
  obtain ⟨h,hh,m,hg⟩ := meshMoment_prefix M hu (peakExponent_pos M)
    (div_pos (half_pos he) hc) (half_pos hη)
  refine ⟨h,hh,m,?_⟩
  filter_upwards [hg] with J hJ
  filter_upwards [hJ,h₂.eventually_le_const (half_pos hη)] with n hn ha
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ha hn).trans_eq (add_halves η)))
  intro ω hω
  by_contra hb
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hb
  have ⟨ht', hg'⟩ := hb
  simp only [Set.mem_ofPred_eq] at hω
  have hs := (lt_div_iff₀' hc).mp hg'
  rw [← abs_of_pos hc,← abs_mul] at hs
  apply hω.not_gt
  apply abs_lt.mpr
  constructor <;> linarith only [abs_lt.mp ht', abs_lt.mp hs]

end ParticleReview.Shrinking
