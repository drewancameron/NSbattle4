module

public import ParticlePoolFibres
public import ParticlePoolVector
public import ParticlePoolReports
public import ParticlePoolWalk

/-! # From a finite conditional pool to a stopped report

The direct event needs only a measurable sampler of the pooled law.
It never evaluates a section mass. The auxiliary walk represents this
law at every cut and seed. Its parameter is chosen before the parent
draw, and compared with the same parameter at the deterministic mass. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Pool
open Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {r m d : ℕ}
    {R : Kernel X X} [IsMarkovKernel R] {z L : X → ℝ} {π : Measure X}
    {μ : Measure Ω} {F : ℝ → X → Ω → X}

structure Implements (R : Kernel X X) (m : ℕ) (z : X → ℝ) (μ : Measure Ω)
    (F : ℝ → X → Ω → X) : Prop where
  measurable : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)
  law : ∀ (a : ℝ) (x : X) (f : X → ℝ), Measurable f → ∀ {B : ℝ}, (∀ y, |f y| ≤ B) →
    (∫ y, f y ∂μ.map (F a x)) = op (R x) m z a f x

/-- A sufficient condition for representing the entire pool by m strict
attempts. The coin may vary between sections of the prior. -/
structure Representation (R : Kernel X X) [IsMarkovKernel R] (m : ℕ) (z : X → ℝ) (r : ℕ) where
  gate : Gate.FilterFamily X r
  vector : ℝ → Fin r → Mix.Weight
  continuous : Continuous vector
  stable : ∀ x, ∀ᵐ y ∂R x, R y = R x
  match_law : ∀ a x, ∃ p : Mix.Weight,
    (1 - p.val * mass (R x) z a)^m = hold m (mass (R x) z a) ∧
    ∀ y, R y = R x →
      Gate.kernel R (gate.prob (vector a)) (gate.section_measurable (vector a)) y =
        Mix.kernel p (branches R) y

def Fibres.representation (S : Fibres R z r) (hm : 0 < m) : Representation R m z r where
  gate := S.gate
  vector := S.coins m
  continuous := S.continuous_coins hm
  stable := S.stable
  match_law a x := by
    refine ⟨S.coins m a (S.index x),S.coin_pow hm a x,fun y hy => ?_⟩
    rw [S.gate_law,S.same x y hy]

namespace Representation
variable {M : Model d} (S : Representation R M.T z r)
    (D : Lift M π z (fun (_ : Unit) _ => R))

abbrev fitted : Selector X (Fin r → Mix.Weight) :=
  vectorFit z D.base_rank S.vector S.continuous

abbrev reference : Selector X (Fin r → Mix.Weight) :=
  clock X (vectorValue S.vector)

theorem walk_law [IsProbabilityMeasure μ] (h : Implements R M.T z μ F) :
    WalkLaw (D.gated S.gate) (S.fitted D) μ F := by
  intro n k X₀ o x
  let a := cut z X₀ o
  obtain ⟨p,hp,hy⟩ := S.match_law a x
  ext B hB
  let f := B.indicator (fun _ : X => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hb (y) : |f y| ≤ 1 := by by_cases he : y ∈ B <;> simp [f,he]
  have he := (walk_eq_op_of_law (D.gated S.gate) (S.vector a) S.stable p a x
    (fun _ y ey => hy y ey) hf hb hp).trans (h.law a x f hf hb).symm
  change (∫ y, B.indicator (1 : X → ℝ) y ∂_) = ∫ y, B.indicator (1 : X → ℝ) y ∂_ at he
  rw [integral_indicator_one hB,integral_indicator_one hB] at he
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp he

variable [IsProbabilityMeasure π] [IsProbabilityMeasure μ]

theorem history (h : Implements R M.T z μ F) (n : ℕ) :
    IdentDistrib (Location.nativeHistory (D.gated S.gate) (S.fitted D) n)
      (directHistory z F n) (targetLaw M π n) (directLaw π μ n) :=
  history_law _ _ h.measurable (S.walk_law D h) n

/-- The same lift and the same comparison work at every fixed positive
tolerance, and the crossing is chosen before the bounded reporting mark. -/
def Laws (L : X → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℝ → X → Ω → X) : Prop :=
  (∀ n, IdentDistrib (Location.nativeHistory (D.gated S.gate) (S.fitted D) n)
      (directHistory z F n) (targetLaw M π n) (directLaw π μ n)) ∧
  (D.gated S.gate).VectorComparison L (S.fitted D) (vectorValue S.vector) ∧
  ∀ {δ : ℝ}, 0 < δ → ∃ t, DirectStop π μ z F L δ t ∧
    ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
      ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
        DirectReports π μ z F L u δ t (∫ x, u x ∂π)
          ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
        NativeReports (D.gated S.gate) S.reference L u δ t (∫ x, u x ∂π)
          ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W

theorem laws [MeasurableEq X] (h : Implements R M.T z μ F)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a) :
    S.Laws D L μ F := by
  obtain ⟨B,b⟩ := hb
  have hi : (D.gated S.gate).VectorInference L :=
    (D.gated S.gate).vectorInference hL h0 b ha ha1 hs
  have hc := Lift.VectorInference.compare_cut hi S.continuous
  have hl := S.walk_law D h
  refine ⟨S.history D h,hc,fun {δ} hδ => ?_⟩
  obtain ⟨t,ht⟩ := hc.stopped hδ
  exact ⟨t,direct_stop _ _ h.measurable hl hL ht,fun {_} hu bu =>
    direct_reports _ _ h.measurable hl hL h0 ⟨B,b⟩ hδ ht hc.fitted hc.reference hu bu⟩

end Representation
end ParticleReview.Pool
