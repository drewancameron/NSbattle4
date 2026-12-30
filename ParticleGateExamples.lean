module

public import ParticleGateInference
public import ParticleGateBridge
public import ParticleGateRidge
public import ParticleMenuPeaksCrossing

/-! # Matrix fits at physical crossings

The two-peak example uses position and score. The curved example
uses the two physical coordinates for both fitting and displacement.
The same representation works for every fixed positive regularization parameter. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview
open Menu Gate
variable {m : ℕ} {τ : ℝ}

namespace TwinPeaks

def halfSteps (m : ℕ) (_ : Fin m) : Kernel ℝ ℝ := intervalWalk (1/2)

def shapeFit (hτ : 0 < τ) : Selector ℝ Shape :=
  matrixFit _ (RandomRank.measurable_scoreRank unitDraw measurable_score)
    measurable_feature measurable_score hτ

def shapeClock (hτ : 0 < τ) : ℝ → Shape :=
  matrixClock unitDraw (RandomRank.scoreRank unitDraw score) feature score hτ

theorem position_L2 : MemLp feature 2 unitDraw :=
  .of_bound measurable_feature.aestronglyMeasurable 1 (ae_of_all _ abs_feature_le)

/-- One simulator, then either displacement filter, any positive ridge,
and any level from below the saddle through the loss of the lower peak. -/
theorem physical_matrix (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw score)
        (Gate.base hm (halfSteps m)),
      ∀ (G : FilterFamily ℝ 3) {τ : ℝ} (hτ : 0 < τ),
        (D.gated G).VectorComparison score (shapeFit hτ) (shapeClock hτ) ∧
        ∀ c : ℝ, 3 < c → c < 6 → ∃ δ : ℝ, 0 < δ ∧
          (D.gated G).VectorStopped score (shapeClock hτ) δ
            (-Real.log (RandomRank.above unitDraw score c)) := by
  obtain ⟨D,h⟩ := Gate.atomlessCLT unitDraw measurable_score (fun x => (score_pos x).le)
    score_bound hm (halfSteps m) (fun _ => by unfold halfSteps; infer_instance)
    (fun _ => intervalWalk_reversible _)
  refine ⟨D,fun G {_} hτ => ?_⟩
  have hc := h.compare_matrix G measurable_feature measurable_score position_L2 (score_memLp 2) hτ
  refine ⟨hc,fun c hl hu => ?_⟩
  obtain ⟨δ,hδ,he⟩ := native_crossing D hl hu
  obtain ⟨_,hs⟩ := hc.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hl hu).le he⟩

/-- Compare the two filtered attempts on the same actual cloud and order.
The set being tested is a component of the fixed score-four cut. -/
theorem matrix_bridge (hτ : 0 < τ) {n : ℕ} (k : ℕ) (X : Label n → ℝ) (o : OrderCode n)
    {a : ℝ} (ha : a ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    let p := (shapeFit hτ).c n k X o
    let P := fun G : FilterFamily ℝ 3 => Gate.kernel (intervalWalk (1/2))
      (G.prob p) (G.section_measurable p) a
      ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a)
    P (ball measurable_feature measurable_score) = 0 ∧
    P (quadratic measurable_feature measurable_score) ∈
      Icc (ENNReal.ofReal (7/36)) (ENNReal.ofReal (19/72)) := by
  intro p P
  have hv := valid_physical (RandomRank.scoreRank unitDraw score) feature score X o
  refine ⟨ball_bridge_zero hv hτ ha,?_⟩
  unfold P
  rw [quadratic_bridge_exact p ha]
  have hs : (-(1/2:ℝ))^2 + 1^2 ≤ form p (-(1/2)) 1 ∧
      form p (-(1/2)) 1 ≤ 2 * ((-(1/2:ℝ))^2 + 1^2) := hv.spectral hτ _ _
  constructor <;> apply ENNReal.ofReal_le_ofReal <;>
    simp only [chance] <;> linarith only [hs.1,hs.2]

/-- After the actual hit, the next attempted bridge probability converges
in outer probability uniformly over both cores. -/
theorem matrix_bridge_stopped {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw score)
      (Gate.base hm (halfSteps m))) (hτ : 0 < τ) {δ t : ℝ}
    (stop : (D.gated (quadratic measurable_feature measurable_score)).VectorStopped
      score (shapeClock hτ) δ t) (ε : ℝ) (he : 0 < ε) :
    let G := quadratic measurable_feature measurable_score
    let H := D.gated G
    let C := shapeFit hτ
    Tendsto (fun n => targetLaw (Plateau.witness m hm) unitDraw n {ζ | ∃ (j : Fin m) (a : ℝ),
      a ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8) ∧
      ε ≤ |(D.gateKernel G (H.nextVector C n ζ (H.targetIndex C score δ n ζ)) j a
        ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a)).toReal -
          (chance (shapeClock hτ t) (-(1/2)) 1 : ℝ)/2|}) atTop (𝓝 0) := by
  intro G H C
  have h := H.fit_vector_stopped (Mix.Covariance.measurable_features measurable_feature measurable_score)
    (Mix.Covariance.integrable_features position_L2 (score_memLp 2)) (continuous_shape hτ)
    stop ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨j,a,ha,hte⟩
  let p := H.nextVector C n ζ (H.targetIndex C score δ n ζ)
  have heq : D.gateKernel G p j a
      ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a) =
      ENNReal.ofReal ((chance p (-(1/2)) 1 : ℝ)/2) := quadratic_bridge_exact p ha
  rw [heq,ENNReal.toReal_ofReal (div_nonneg (chance _ _ _).2.1 (by norm_num)),
    ← sub_div,abs_div,abs_two] at hte
  change ε ≤ dist p (shapeClock hτ t)
  linarith only [hte,chance_lip p (shapeClock hτ t) (-(1/2)) 1,he]

end TwinPeaks

namespace CurvedRidge

theorem physical_coordinates_L2 :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 prior ∧ MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 prior := by
  have hu : MemLp id 2 unitDraw := by
    refine .of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [show ∀ᵐ x ∂unitDraw, x ∈ Ioo (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with x hx
    exact (abs_of_pos hx.1).trans_le hx.2.le
  exact ⟨hu.comp_measurePreserving measurePreserving_fst,
    hu.comp_measurePreserving measurePreserving_snd⟩

def physicalBallFit (hτ : 0 < τ) : Selector (ℝ × ℝ) Shape :=
  matrixFit _ (RandomRank.measurable_scoreRank prior measurable_score)
    measurable_fst measurable_snd hτ

def physicalBallClock (hτ : 0 < τ) : ℝ → Shape :=
  matrixClock prior (RandomRank.scoreRank prior score) Prod.fst Prod.snd hτ

/-- Both matrix coordinates and the proposed displacements use the square
itself. The support of the prior can truncate the allowed ellipsoid. -/
theorem physical_ball (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
        (Gate.base hm (ballBase m)),
      ∀ {τ : ℝ} (hτ : 0 < τ),
        (D.gated ballGate).VectorComparison score (physicalBallFit hτ) (physicalBallClock hτ) ∧
        ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ : ℝ, 0 < δ ∧
          (D.gated ballGate).VectorStopped score (physicalBallClock hτ) δ (bandTime w) := by
  have hr (j : Fin m) : (ballBase m j).IsReversible prior := by
    intro A B hA hB
    simp only [ballBase,Kernel.const_apply,setLIntegral_const,mul_comm]
  obtain ⟨D,h⟩ := Gate.atomlessCLT prior measurable_score (fun p => (score_pos p).le)
    score_bound hm (ballBase m) (fun _ => by unfold ballBase; infer_instance) hr
  refine ⟨D,fun {_} hτ => ?_⟩
  have hc := h.compare_ball measurable_fst measurable_snd physical_coordinates_L2.1
    physical_coordinates_L2.2 hτ
  refine ⟨hc,fun w hl hu => ?_⟩
  obtain ⟨δ,hδ,he⟩ := native_crossing D hl hu
  obtain ⟨_,hs⟩ := hc.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hl hu).le he⟩

end CurvedRidge
end ParticleReview
