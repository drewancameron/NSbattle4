module

public import ParticleHardScreen
public import ParticleGateKernel

/-! # A common draw for all physical filters

Split one original attempt into an independent uniform and a full base
attempt. Agreement on that base proposal gives agreement simultaneously
for every parameter, even when the proposal equals the current state. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Gate

variable {d r : ℕ} (M : Model d) {E : Type*} [MeasurableSpace E] (G : Screen E r)

def draw (p : Fin r → Mix.Weight) (x : E) (g : Point d × ℝ → E) (w : Point d × ℝ) : E :=
  let y := g (Mix.split M w).2
  if (Mix.split M w).1 < (G.prob p x y : ℝ) then y else x

theorem measurable_draw {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Fin r → Mix.Weight}
    {x : Ω → E} {g : E → Point d × ℝ → E} {w : Ω → Point d × ℝ}
    (hp : Measurable p) (hx : Measurable x) (hg : Measurable (Function.uncurry g))
    (hw : Measurable w) :
    Measurable (fun v => draw M G (p v) (x v) (g (x v)) (w v)) := by
  have hs := (Mix.measurable_split M).comp hw
  have hy := hg.comp (hx.prodMk hs.snd)
  exact Measurable.ite (measurableSet_lt hs.fst
    (measurable_subtype_coe.comp (G.measurable.comp (hp.prodMk (hx.prodMk hy))))) hy hx

theorem draw_law (p : Fin r → Mix.Weight) (K : Kernel E E) [IsMarkovKernel K]
    (x : E) (g : Point d × ℝ → E) (hg : Measurable g)
    (hl : (M.toSamplerData.proposal.prod unitDraw).map g = K x) :
    (M.toSamplerData.proposal.prod unitDraw).map (draw M G p x g) =
      kernel K (G.prob p) (G.section_measurable p) x := by
  have hm : MeasurePreserving g (M.toSamplerData.proposal.prod unitDraw) (K x) := ⟨hg,hl⟩
  have h := ((MeasurePreserving.id unitDraw).prod hm).comp (Mix.split_law M)
  rw [kernel_apply,← h.map_eq,Measure.map_map
    (measurable_trial _ (G.section_measurable p) x) h.measurable]
  rfl

theorem draw_coupling {F : Type*} [MeasurableSpace F] {f : F → E} (hf : Measurable f)
    (x : F) (g : Point d × ℝ → F) (a : Point d × ℝ → E)
    {A : Set F} (hx : x ∈ A)
    (h : ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), g w ∈ A ∧ a w = f (g w)) :
    ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), ∀ p : Fin r → Mix.Weight,
      draw M (G.pull f hf) p x g w ∈ A ∧
      draw M G p (f x) a w = f (draw M (G.pull f hf) p x g w) := by
  filter_upwards [(measurePreserving_snd.comp (Mix.split_law M)).quasiMeasurePreserving.ae h]
    with w hw
  change g (Mix.split M w).2 ∈ A ∧ a (Mix.split M w).2 = f (g (Mix.split M w).2) at hw
  intro p
  simp only [draw,hw.2]
  let y := g (Mix.split M w).2
  let P := (Mix.split M w).1 < (G.prob p (f x) (f y) : ℝ)
  classical
  change (if P then y else x) ∈ A ∧ (if P then f y else f x) = f (if P then y else x)
  split
  · exact ⟨hw.1,rfl⟩
  · exact ⟨hx,rfl⟩

end ParticleReview.Gate
