module

public import ParticleSliceClean

/-! # Changing the cut coordinate without changing the walk

The acceptance tests need agree only almost surely under the prior.
For a proposal retaining its seed, both possible outcomes coincide
even if the tests disagree at that seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {π : Measure X} {l : List (Stage π)}

def Stage.warp (s : Stage π) {q : ℝ → ℝ} (hq : Continuous q) : Stage π :=
  { s with prob := s.prob ∘ q, continuous := s.continuous.comp hq }

theorem Clean.warp {z : X → ℝ} (h : Clean l) (hz : Measurable z) {q : ℝ → ℝ}
    (hq : Continuous q) {a : ℝ} (ha : ∀ᵐ y ∂π, z y < a ↔ q (z y) < q a)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    applyList z a (l.map fun s => s.warp hq) f = applyList (q ∘ z) (q a) l f := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hl : Clean l := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := properties (hq.measurable.comp hz) (q a) l hf hb
    change (s.warp hq).op z a (applyList z a (l.map fun t => t.warp hq) f) =
      s.op (q ∘ z) (q a) (applyList (q ∘ z) (q a) l f)
    rw [ih hl]
    funext x
    rw [Stage.op_eq _ hz a ht.1 ht.2, Stage.op_eq _ (hq.measurable.comp hz) (q a) ht.1 ht.2]
    simp only [Stage.warp,Function.comp_apply]
    congr 2
    apply integral_congr_ae
    filter_upwards [h s (by simp) x _ ha] with y hy
    rcases hy with rfl | he
    · simp
    · simp only [he]

end ParticleReview.Slice
