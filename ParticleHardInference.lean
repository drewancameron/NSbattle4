module

public import ParticleHardMean
public import ParticleGateInference
public import ParticleGateSingular

/-! # Adaptive inference under integrated regularity

A pointwise projection of the base schedule transports integrated
variation to the lifted walk, uniformly in the starting point. The
same simulation works before any choice of screen or fitting features.
A constant independent redraw supplies such a projection for every
standard Borel probability, including augmented score laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
open Gate Mix.Covariance Menu

variable {d m r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L x y : E → ℝ}
    {K : Unit → Fin M.T → Kernel E E} {τ B : ℝ}

namespace Menu.Lift

structure MeanInference (D : Lift M π z K) (L : E → ℝ) : Prop where
  projects : D.Projects
  inference : ∀ {r : ℕ} (G : Screen E r) {B : ℝ}, 0 < B →
    (∀ j, Hard.Averaged G (K () j) B) → (D.screened G).VectorInference L

variable [MeasurableEq E] {D : Lift M π z K}

theorem Projects.meanInference (hd : D.Projects) (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hz : ∀ᵐ a ∂π, 0 < L a ↔ z a < u) : D.MeanInference L := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨hd,fun {_} G {_} hB hg => ?_⟩
  let := D.averagedFamily G hd hB hg
  intro i hi href δ hδ
  exact (D.screened G).vectorInference hL h0 hC hu hu1 hz hi href hδ

variable (h : D.MeanInference L) (G : Screen E r) (hB : 0 < B)
    (hg : ∀ j, Hard.Averaged G (K () j) B)

include h hB hg in
theorem MeanInference.compare_integrable {f : Fin m → E → ℝ} {g : (Fin m → ℝ) → Fin r → Mix.Weight}
    (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π) (hc : Continuous g) :
    (D.screened G).VectorComparison L (Gate.fit z D.base_rank f hf g hc) (Gate.value π z f g) := by
  let := D.averagedFamily G h.projects hB hg
  exact VectorInference.compare_integrable (h.inference G hB hg) hf bf hc

include h in
theorem MeanInference.compare_matrix (F : Screen E 3) (hb : 0 < B)
    (ha : ∀ j, Hard.Averaged F (K () j) B)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π) (hτ : 0 < τ) :
    (D.screened F).VectorComparison L (matrixFit z D.base_rank hx hy hτ)
      (matrixClock π z x y hτ) :=
  h.compare_integrable F hb ha (measurable_features hx hy) (integrable_features bx by')
    (continuous_shape hτ)

include h in
theorem MeanInference.compare_raw (F : Screen E 3) (hb : 0 < B)
    (ha : ∀ j, Hard.Averaged F (K () j) B)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π) :
    (D.screened F).BorelVectorComparison L (Gate.rawFit z D.base_rank hx hy)
      (Gate.value π z (features x y) rawShape) := by
  let := D.averagedFamily F h.projects hb ha
  exact VectorInference.compare_raw_shape (h.inference F hb ha) hx hy bx by'

end Menu.Lift

namespace Hard
variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π]

theorem atomlessCLT (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) (ht : 0 < m) :
    ∃ D : Lift (Plateau.witness m ht) π (RandomRank.scoreRank π L)
        (Gate.base ht (fun _ => Kernel.const E π)), D.MeanInference L := by
  obtain ⟨D,hd⟩ := Hard.atomlessLift π hL ht
  have hp : D.Projects := fun j x => (hd j x).trans (Kernel.const_apply _ _).symm
  have hz : ∀ᵐ a ∂π, 0 < L a := by
    have hn : ∀ᵐ v ∂π.map L, v ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with x hx
    exact lt_of_le_of_ne (h0 x) (Ne.symm hx)
  have ha : 0 < (π {a | 0 < L a}).toReal := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz,ENNReal.toReal_one]
    exact zero_lt_one
  exact ⟨D,hp.meanInference hL h0 hb ha measureReal_le_one (positive_scoreRank_iff π hL h0)⟩

theorem scoreCLT (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) (ha : 0 < (π {a | 0 < L a}).toReal) (ht : 0 < m) :
    ∃ D : Lift (Plateau.witness m ht) (π.prod unitDraw) (RandomRank.rank π L)
        (Gate.base ht (fun _ => Kernel.const (E × ℝ) (π.prod unitDraw))),
      D.MeanInference (fun p => L p.1) := by
  obtain ⟨D,hd⟩ := Hard.scoreLift π hL ht
  have hp : D.Projects := fun j x => (hd j x).trans (Kernel.const_apply _ _).symm
  obtain ⟨C,hC⟩ := hb
  exact ⟨D,hp.meanInference (hL.comp measurable_fst) (fun x => h0 x.1) ⟨C,fun x => hC x.1⟩
    ha measureReal_le_one (positive_rank_iff π hL h0)⟩

end Hard
end ParticleReview
