module

public import ParticleWideBias
public import ParticleWidePathLaw
public import ParticleWideExample

/-! # Sharp width criterion for bounded Borel record paths

Fix a positive horizon, a model and a prior-reversible schedule.
Among vanishing batch fractions, the discrete-centered record law
holds for every finite bounded Borel list exactly when the batch
width is O(√N). Necessity already follows from the scalar means. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- The original Gaussian record law, using the interpolated discrete
center on each batch row and testing all finite lists of fixed marks. -/
def RecordLimit (K : ∀ n, Width n) (H : ℝ) : Prop :=
  ∀ (a : ℕ) (f : Fin a → Point d → ℝ), (∀ i, Measurable (f i)) →
    (∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) →
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S (K n) (H := H) (f i) ω)) atTop id (fun n => runLaw M (K n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i))

theorem recordPathCLT_iff (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hH : 0 < H) :
    RecordLimit S K H ↔ RootBound K := by
  let : ∀ n : ℕ, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  refine ⟨?_,fun hw _ f hf bf => fixedRecordPath_clt S hrev K hw hH.le f hf bf⟩
  intro h
  by_contra hw
  obtain ⟨η,hη,hf⟩ := fixed_bias S K hp hrev hw hH
  obtain ⟨f,mf,hf₀,hf₁,_,t,ht,hbias⟩ := hf 1 zero_lt_one
  let F (_ : Fin 1) := f
  have mF i : Measurable (F i) := mf
  have bF (i) : ∃ B : ℝ, ∀ x, |F i x| ≤ B :=
    ⟨1,fun x => (abs_of_nonneg (hf₀ x)).trans_le (hf₁ x)⟩
  obtain ⟨Q,hQ,hL⟩ := h 1 F mF bF
  have hm := (recordPathMoments S hrev K hp hH.le F mF bF Q hQ hL).uniformMean η hη
  exact hbias (hm.mono fun _ hi => not_le.mpr (hi ⟨t,ht.1.le,ht.2⟩ 0))

theorem critical_recordLimit (hrev : S.Reversible) (hH : 0 ≤ H) :
    RecordLimit S critical H :=
  fun _ f hf bf => fixedRecordPath_clt S hrev critical critical_rootBound hH f hf bf

theorem supercritical_failure (hrev : S.Reversible) (hH : 0 < H) :
    ¬ RecordLimit S supercritical H :=
  mt (recordPathCLT_iff S hrev supercritical supercritical_fraction hH).mp supercritical_unbounded

end ParticleReview.Growing.Wide
