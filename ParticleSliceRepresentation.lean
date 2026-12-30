module

public import ParticleSliceLocal
public import ParticleSlicePatch
public import ParticleSliceThree

/-! # Local representation of measurable updates

The list of reversible stages may depend on the lower mass floor. The
simulator used for the comparison agrees through the horizon whenever
its own cuts stay in the band. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Slice
open Pool Menu Location

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {G : ℝ → X → ℝ → X} {H c : ℝ}

theorem represent_exact (hz : Measurable z) (hu : π.map z = unitDraw)
    (hd : ∀ a x, unitDraw.map (G a x) = Slice.exact π z a x) : Representable π z G := by
  intro b hb
  obtain ⟨l,hl,hr⟩ := finite_cover π hz hu hb
  refine ⟨l,hl,fun a ha ha1 x hx f B hf hb' => ?_⟩
  rw [hd]
  exact Resets.value (hr a ha ha1) hz hu (hb.trans_le ha) ha1 hf hb' hx

abbrev Space (l : List (Stage π)) (hl : 0 < l.length) (z : X → ℝ) :=
  Lift (Plateau.witness l.length hl) π z (base l)

abbrev selector (l : List (Stage π)) (hz : Measurable z) :=
  vectorFit z hz (probs l) (continuous_probs l)

abbrev reference (l : List (Stage π)) := clock X (vectorValue (probs l))

section Staged
variable {d : ℕ} {M : Model d} {K : Unit → Fin M.T → Kernel X X}
    (D : Lift M π z K) (C : Selector X (Fin M.T → Mix.Weight))

theorem staged_escape [MeasurableEq X] (hG : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2))
    (he : WalkLaw D.staged C unitDraw G) (hH : 0 ≤ H) (hcH : c < r H) :
    Small π unitDraw z G (Slice.escape z c H) := by
  have hist := Pool.history_law D.staged C hG he
  exact escape_rate_of_history D.staged C hH hcH hist
end Staged

variable [StandardBorelSpace X]

theorem Representable.localize (h : Representable π z G) (hz : Measurable z)
    (hu : π.map z = unitDraw)
    (hm : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2)) (hc : 0 < c) :
    ∃ (l : List (Stage π)) (hl : 0 < l.length) (D : Space l hl z) (F : ℝ → X → ℝ → X),
      Measurable (fun t : ℝ × X × ℝ => F t.1 t.2.1 t.2.2) ∧
      WalkLaw D.staged (selector l hz) unitDraw F ∧ Match z F G c := by
  obtain ⟨l,hl,hw⟩ := h c hc
  obtain ⟨D⟩ := exists_lift _ (Conull.plane_uniform hl) π z hz hu (base l)
    (fun _ j => (l.get j).markov) (fun _ j => (l.get j).rev)
  obtain ⟨F,hF,he,hg⟩ := patched D hz hw hm
  exact ⟨l,hl,D,F,hF,he,hg⟩

theorem Representable.escape (h : Representable π z G) (hz : Measurable z)
    (hu : π.map z = unitDraw)
    (hm : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2))
    (hH : 0 ≤ H) (hc : 0 < c) (hcH : c < r H) :
    Small π unitDraw z G (Slice.escape z c H) := by
  obtain ⟨l,hl,D,F,hF,he,hg⟩ := h.localize hz hu hm hc
  exact hg.escape_small (staged_escape D (selector l hz) hF he hH hcH)

end ParticleReview.Slice
