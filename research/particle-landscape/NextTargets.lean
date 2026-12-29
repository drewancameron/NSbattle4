import ParticleExtensions

/-! Public checks for the nine goal 8 statements. The original definitions are followed by proofs.
Run `lake env lean research/particle-landscape/NextTargets.lean` from the project root.
Keep this file outside the library. See next-proofs.md for the proof plan. -/

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.NextTargets
variable {d : ℕ} (M : Model d) (x : Point d) (δ t : ℕ → ℝ)

def Crossing : Prop :=
  ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)

def Above : Prop :=
  M.V x = 0 ∧ (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun n => population n * δ n) atTop atTop ∧ Crossing M δ t

def LayerMoments : Prop :=
  Above M x δ t → ∀ D : ℝ,
    TimeMoments (runLaw M.toSamplerData) (fun n ω => bandLayer M δ t n ω D)
      (gaussianReal 0 (rareCoefficient M x).toNNReal) (fun z => max 0 (z - D))

def EdgeMoments : Prop :=
  Above M x δ t → ∀ D : ℝ,
    Tendsto (fun n => ∫ ω, (bandLayer M δ t n ω (bandMax M δ t n ω + D) -
      max 0 (-D)) ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0)

def Presence : Prop :=
  Above M x δ t → ∀ A : ℕ → Set (Point d), (∀ n, MeasurableSet (A n)) →
    (ModePresent M δ A ↔ ∀ D : ℝ,
      ModeLarge M δ (bandSet M A (fun n => r (t n) + D * bandWidth n (t n))))

def Absence : Prop :=
  Above M x δ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ A : Set (Point d), MeasurableSet A →
      |bandAbsent M δ n A - ∫ D : ℝ, Real.exp (-(fineRate M x *
        bandBudget M δ n (A ∩ {y | M.mass y < r (t n) + D * bandWidth n (t n)})))
        ∂gaussianReal 0 (rareCoefficient M x).toNNReal| < ε

/-- Scalar projections allow repeated or unordered levels and zero variance. -/
def ProjectedCuts : Prop :=
  Above M x δ t → ∀ (m : ℕ) (u w : Fin m → ℝ) (b : ℝ), (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
    let V := rareCoefficient M x * (∑ i, ∑ j, w i * w j * min (u i) (u j)) +
      b ^ 2 * lateVariance M
    0 ≤ V ∧ TendstoInDistribution (fun n ω =>
      (∑ i, w i * bandDeficit M δ t n ω (u i * r (t n))) +
      b * Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal)

def CriticalTime : Prop :=
  Above M x δ t → (d : ℝ) = 4 * M.b →
    let V := lateVariance M / M.evidence ^ 2 +
      (meshPeakCoefficient M x) ^ 2 * rareCoefficient M x / 6
    let X := fun n ω => Real.sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id

/-- The moment proof transfers the law directly on the finer scale. -/
def HigherTime : Prop :=
  Above M x δ t → 4 * M.b < (d : ℝ) →
    let p := peakExponent M
    let V := (meshPeakCoefficient M x) ^ 2 * rareCoefficient M x *
      (2 * p ^ 2 / ((1 + p) * (1 + 2 * p)))
    let X := fun n ω => Real.sqrt (population n) * (r (t n)) ^ ((1 : ℝ)/2 - p) *
      (t n - firstHitTime M (δ n) n ω)
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TimeMoments (runLaw M.toSamplerData) X (gaussianReal 0 V.toNNReal) id

/-- The pilot uses only the live likelihoods and index at the earlier tolerance. -/
def pilot (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let j := stopIndex M.toSamplerData n ω (max (δ n) (1 / Real.sqrt (population n)))
  let l := Finset.univ.inf' Finset.univ_nonempty
    (fun i => M.likelihood (live M.toSamplerData n ω j i))
  (1 - l) / (remainingWeight n j) ^ (peakExponent M)

def CorrectedPivot : Prop :=
  (∀ n, 0 < δ n) → Crossing M δ t → (d : ℝ) = 4 * M.b →
    ∀ ρ : ℝ, 0 < ρ → Tendsto (fun n => population n * δ n) atTop (𝓝 ρ) →
    TendstoInDistribution (fun n ω =>
      let k := stopIndex M.toSamplerData n ω (δ n)
      let D := t n - firstHitTime M (δ n) n ω + Real.log (stopMean M δ n ω) +
        pilot M δ n ω * (remainingWeight n k) ^ (peakExponent M) / (1 + peakExponent M)
      normalizedRemainder M δ n ω * D / g3EvidenceSE M n k ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

/-- Keep the row fixed while taking the tail threshold to infinity. -/
def Clearance : Prop :=
  ∀ (k : ℕ) (hk : 0 < k) (n : ℕ) (b q : ℝ), 0 < b → 0 < q →
    ¬ Integrable (fun ω => ((Moderate.firstStrictCount (trapFamily hk) b n ω : ℝ) /
      (population n) ^ 2) ^ q) (runLaw (trapFamily hk).toSamplerData n)

/- These proofs deliberately import only the public entry point. -/

theorem layerMoments : LayerMoments M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ D
  exact gaussian_band_layer_moments M hx hδ hd hbig ht D

theorem edgeMoments : EdgeMoments M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ D
  exact gaussian_band_edge_moments M hx hδ hd hbig ht D

theorem presence : Presence M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ A hA
  exact gaussian_band_presence M hx hδ hd hbig ht hA

theorem absence : Absence M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ ε he
  exact gaussian_band_absence M hx hδ hd hbig ht he

theorem projectedCuts : ProjectedCuts M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ m u w b hu
  exact gaussian_band_projected_cuts M hx hδ hd hbig ht u w b hu

theorem criticalTime : CriticalTime M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ hdim
  exact above_time_critical_model M hx hδ hd hbig ht hdim

theorem higherTime : HigherTime M x δ t := by
  rintro ⟨hx, hδ, hd, hbig, ht⟩ hdim
  exact above_time_higher_model M hx hδ hd hbig ht hdim

theorem correctedPivot : CorrectedPivot M δ t := by
  intro hδ ht hdim ρ hr hρ
  exact mesh_time_corrected_pivot M hδ hr hρ ht hdim

theorem clearance : Clearance := by
  intro k hk n b q hb hq
  exact trapFamily_clearance hk n hb hq

#print axioms layerMoments
#print axioms edgeMoments
#print axioms presence
#print axioms absence
#print axioms projectedCuts
#print axioms criticalTime
#print axioms higherTime
#print axioms correctedPivot
#print axioms clearance

end ParticleReview.Shrinking.NextTargets
