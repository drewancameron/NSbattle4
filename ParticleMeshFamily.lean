module

public import ParticleMeshProductTest
public import ParticleMeshProductBounds
public import ParticleMeshJointCount

/-! # Joint approximation for a finite family of rare observations

The number of cells stays fixed as both limits are taken. A cell may have
zero Laplace parameter. Disjointness is used at initialization and in the
sum of cross variations. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {ι : Type} [DecidableEq ι]

theorem mesh_family_approx (s : Finset ι) (T : ι → ∀ j : ℕ, MeshTest M.toSamplerData j)
    (A : ι → ∀ n, Noise M.toSamplerData n → ℂ) (c : ι → ℕ → ℂ) (z : ι → ℂ)
    (hm : ∀ i n, Measurable (A i n)) (hb : ∀ i n ω, ‖A i n ω‖ ≤ 1)
    (hc : ∀ i j, Tendsto (T i j).centre atTop (𝓝 (c i j)))
    (hz : ∀ i, Tendsto (c i) atTop (𝓝 (z i)))
    (hp : ∀ j i k, i ≠ k → (T i j).SmallCross (T k j))
    (hd : ∀ j i k, i ≠ k → ∀ n x, (T i j).factor n x = 1 ∨ (T k j).factor n x = 1)
    (he : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
      (∫ ω, ‖A i n ω - (T i j).value n (completed n j) ω‖ ∂runLaw M.toSamplerData n) ≤ ε) :
    ∃ B : ∀ j : ℕ, MeshTest M.toSamplerData j,
      MeshApprox M B (fun n ω => ∏ i ∈ s, A i n ω) (∏ i ∈ s, z i) := by
  choose B hv _ hc' using fun j => MeshTest.product (fun i => T i j) (fun i => c i j)
    (fun i => hc i j) (hp j) (hd j) s
  refine ⟨B, fun ε hε => ?_⟩
  have h3 : 0 < ε/3 := by positivity
  have hz' : Tendsto (fun j => ∏ i ∈ s, c i j) atTop (𝓝 (∏ i ∈ s, z i)) :=
    tendsto_finsetProd s fun i _ => hz i
  have hL := mesh_prod_tendsto (runLaw M.toSamplerData) s A
    (fun i j n => (T i j).value n (completed n j))
    (fun i _ => hm i) (fun i _ j n => ((T i j).adapted n _).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl)
    (fun i _ => hb i) (fun i _ j n => (T i j).bound n _) (fun i _ => he i) h3
  filter_upwards [hL,Metric.tendsto_nhds.mp hz' _ h3] with j hj hj'
  filter_upwards [hj,Metric.tendsto_nhds.mp (hc' j) _ h3] with n hn hn'
  simp only [hv]
  rw [dist_comm, dist_eq_norm] at hj' hn'
  refine (add_le_add hn ((norm_sub_le_norm_sub_add_norm_sub _ (∏ i ∈ s, c i j) _).trans
    (add_le_add hj'.le hn'.le))).trans_eq ?_
  ring

end ParticleReview.Shrinking
