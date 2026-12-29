module

public import ParticleMeshFlowDriftBound

/-! # Drift and variation limits for one mesh transform

The first moment of the absolute conditional drift vanishes after
summation. The unscaled expected variation is bounded, so its product
with a root-population phase increment tends to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {x : Point d} {l a t : ℝ} {J : ℕ}

theorem meshFlow_drift (hx : M.V x = 0) (hlower : 0 ≤ l) (hla : l ≤ a)
    (hl : ∀ s, 0 ≤ meshLog M x J t s) (hi : ∀ s ≤ (J:ℝ), 0 ≤ meshImm M x (a-l) J t s)
    (hs : MeshFlowStep M x (a-l) J t) :
    Tendsto (fun n => meshDrift M.toSamplerData n (completed n J)
      (meshIntervalFlow M x l a J t n)) atTop (𝓝 0) ∧
    Tendsto (fun n => meshVariation M.toSamplerData n (completed n J)
      (meshIntervalFlow M x l a J t n) / sqrt (population n)) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,_,h⟩ := meshFlow_prefix (hlower.trans hla) hl hi hs
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  constructor
  · refine tendsto_order.mpr ⟨fun _ hu => Eventually.of_forall fun _ =>
      hu.trans_le (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _),?_⟩
    intro η hη
    let ε := (η/2)/(J*A+1)
    have he : 0 < ε := by unfold ε; positivity
    have he' : (J:ℝ)*ε*A < η := by
      have ht : (J*A+1)*ε = η/2 := mul_div_cancel₀ _ (by positivity)
      linarith only [ht,he,hη]
    have ht := ((((hN.const_div_atTop (B^2)).add_const ε).const_mul (J:ℝ)).mul_const A).add
      (mesh_history_birth_error hx hlower hla J)
    rw [zero_add,add_zero] at ht
    filter_upwards [h ε he,ht.eventually_lt_const he'] with n hn hu
    exact hn.1.trans_lt hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_sqrt_atTop.comp hN).const_div_atTop (((J:ℝ)*B+1)*A))
    (Eventually.of_forall fun _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) (sqrt_nonneg _)) ?_
  filter_upwards [h 1 zero_lt_one] with n hn
  exact div_le_div_of_nonneg_right hn.2 (sqrt_nonneg _)

end ParticleReview.Shrinking
