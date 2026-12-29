module

public import ParticleTimeTravelExceptionalScale
import ParticleTimeHoldPathSurvival

/-! # Survival over an exceptional epoch at positive mesh

The lower bound on the probability of the strict hit applies to every
exceptional starting history, including histories with likelihood ties.
No additional restriction is imposed on the starting locations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

/-- Uniform exceptional-epoch bound for the actual uncapped stopping
index. Here the accepted mass threshold is exp(-N). -/
theorem time_travel_exceptional (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n in atTop,
      ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      A ⊆ timeTravelExceptional M (1/log (population n)) (exp (-(population n))) n j →
      (runLaw M.toSamplerData n).real (A ∩ {ω |
        j+2*timeTravelHalf M.T n < stopIndex M.toSamplerData n ω (δ n)}) ≤
      (1-exp (-(D*population n)))*(runLaw M.toSamplerData n).real A := by
  obtain ⟨C,hC,hforce⟩ := time_travel_kernel_force M
  obtain ⟨D,hD,hreset⟩ := time_energy_reset M
  obtain ⟨K,hK,hscale⟩ := time_travel_exceptional_scale hδ hr hρ M.T hC hD
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨K,hK,?_⟩
  filter_upwards [hscale,ht.eventually hforce] with n hn hf
  intro j A hA hex
  obtain ⟨he,hp,hα,hl,hq⟩ := hn
  let N := population n
  let P := runLaw M.toSamplerData n
  let t := j+2*timeTravelHalf M.T n
  let G := A ∩ {ω | stopIndex M.toSamplerData n ω (δ n) ≤ t}
  let S := A ∩ {ω | t < stopIndex M.toSamplerData n ω (δ n)}
  have hG : exp (-(K*N)) * P.real A ≤ P.real G := by
    refine (mul_le_mul_of_nonneg_right hq measureReal_nonneg).trans
      ((time_travel_exceptional_steps M hreset hf he hp hα (hδ n) A hA hex).trans
        (measureReal_mono ?_))
    exact fun _ hw => ⟨hw.1,Nat.le_trans hw.2 (by unfold t; omega)⟩
  have hsub : G ∪ S ⊆ A := union_subset inter_subset_left inter_subset_left
  have hdis : Disjoint G S := disjoint_left.mpr fun _ hg hs => Nat.not_lt_of_ge hg.2 hs.2
  have hm : MeasurableSet S := ((completedFiltration M.toSamplerData n).le _ _ hA).inter
    ((completedFiltration M.toSamplerData n).le _ _ (time_hold_survival_measurable M n t (hδ n)))
  have hsum := measureReal_mono (μ := P) hsub
  rw [measureReal_union hdis hm] at hsum
  change P.real S ≤ (1-exp (-(K*N))) * P.real A
  linarith only [hG,hsum]

end ParticleReview.Shrinking
