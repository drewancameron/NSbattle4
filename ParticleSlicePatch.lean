module

public import ParticleSliceRun
public import ParticleSliceValue
public import ParticlePoolHistory
public import ParticlePoolVector

/-! # A staged simulator sharing the exact draw on a reset band

On eligible seeds in the band the two samplers agree on every uniform
input. Elsewhere one uniform supplies all independent proposal blocks
for the staged walk. Thus the simulator keeps the staged law at every
cut and seed, including inputs that are never reached on a good path. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {l : List (Stage π)} {hl : 0 < l.length} {z : X → ℝ}
  (D : Menu.Lift (Plateau.witness l.length hl) π z (base l))

/-- A local representation uses the same list for all cuts in the band.
The law is needed only on seeds weakly below the cut. -/
def Implements (l : List (Stage π)) (z : X → ℝ) (c : ℝ) (G : ℝ → X → ℝ → X) : Prop :=
  ∀ a, c ≤ a → a ≤ 1 → ∀ x, z x ≤ a → ∀ {f : X → ℝ} {B : ℝ},
    Measurable f → (∀ y, |f y| ≤ B) →
      applyList z a l f x = ∫ y, f y ∂unitDraw.map (G a x)

def Representable (π : Measure X) (z : X → ℝ) (G : ℝ → X → ℝ → X) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ l : List (Stage π), 0 < l.length ∧ Implements l z c G

omit [IsProbabilityMeasure π] in
private theorem band_law {G : ℝ → X → ℝ → X} {c : ℝ} (hlaw : Implements l z c G)
    (hG : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2))
    {a : ℝ} (ha : c ≤ a) (ha1 : a ≤ 1) {x : X} (hx : z x ≤ a) :
    (Measure.pi fun _ : Fin (Plateau.witness l.length hl).T =>
      (Plateau.witness l.length hl).toSamplerData.proposal.prod unitDraw).map
        ((D.staged.presentation (probs l a)).walk (1-a) x) = unitDraw.map (G a x) := by
  have hm : Measurable (G a x) := hG.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let : IsProbabilityMeasure (unitDraw.map (G a x)) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  ext B hB
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hb (y) : |f y| ≤ 1 := by by_cases he : y ∈ B <;> simp [f,he]
  have he := (walk_applyList D a x hf hb).trans (hlaw a ha ha1 x hx hf hb)
  change (∫ y, B.indicator (1 : X → ℝ) y ∂(Measure.pi fun _ : Fin (Plateau.witness l.length hl).T =>
      (Plateau.witness l.length hl).toSamplerData.proposal.prod unitDraw).map
        ((D.staged.presentation (probs l a)).walk (1-a) x)) =
      ∫ y, B.indicator (1 : X → ℝ) y ∂_ at he
  rw [integral_indicator_one hB,integral_indicator_one hB] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

omit [IsProbabilityMeasure π] in
theorem patched (hz : Measurable z) {c : ℝ} {G : ℝ → X → ℝ → X}
    (hlaw : Implements l z c G)
    (hG : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2)) :
    ∃ F : ℝ → X → ℝ → X, Measurable (fun t : ℝ × X × ℝ => F t.1 t.2.1 t.2.2) ∧
      Pool.WalkLaw D.staged (Pool.vectorFit z hz (probs l) (continuous_probs l)) unitDraw F ∧
      ∀ a, c ≤ a → a ≤ 1 → ∀ x, z x ≤ a → ∀ e, F a x e = G a x e := by
  let ρ : Measure (Fin (Plateau.witness l.length hl).T → Point 2 × ℝ) := Measure.pi fun _ =>
    (Plateau.witness l.length hl).toSamplerData.proposal.prod unitDraw
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  obtain ⟨g,hg,he⟩ := Conull.uniform_draw (Kernel.const ℝ ρ)
  have hg0 : unitDraw.map (g 0) = ρ := (he 0).trans (Kernel.const_apply _ _)
  let W (a : ℝ) (x : X) := (D.staged.presentation (probs l a)).walk (1-a) x
  have hw : Measurable (fun t : ℝ × X × ℝ => W t.1 t.2.1 (g 0 t.2.2)) :=
    Mix.measurable_targetWalk D.staged.presentation hz D.staged.rank_eq
      (fun j => D.gate_measurable_target (stageGate X j).toScreen j)
      ((continuous_probs l).measurable.comp measurable_fst)
      (measurable_const.sub measurable_fst) measurable_snd.fst
      ((hg.of_uncurry_left (x := 0)).comp measurable_snd.snd)
  let F (a : ℝ) (x : X) (e : ℝ) :=
    if c ≤ a ∧ a ≤ 1 ∧ z x ≤ a then G a x e else W a x (g 0 e)
  have hf : Measurable (fun t : ℝ × X × ℝ => F t.1 t.2.1 t.2.2) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (hz.comp measurable_snd.fst) measurable_fst))) hG hw
  refine ⟨F,hf,?_,fun a ha ha1 x hx e => ite_eq_left ⟨ha,ha1,hx⟩⟩
  have hall (a : ℝ) (x : X) : ρ.map (W a x) = unitDraw.map (F a x) := by
    by_cases h : c ≤ a ∧ a ≤ 1 ∧ z x ≤ a
    · rw [show F a x = G a x from funext fun _ => ite_eq_left h]
      exact band_law D hlaw hG h.1 h.2.1 h.2.2
    · have hm : Measurable (W a x) := Mix.measurable_targetWalk
        D.staged.presentation hz D.staged.rank_eq
        (fun j => D.gate_measurable_target (stageGate X j).toScreen j)
        measurable_const measurable_const measurable_const measurable_id
      rw [show F a x = W a x ∘ g 0 from funext fun _ => ite_eq_right h,
        ← Measure.map_map hm hg.of_uncurry_left,hg0]
  exact fun _ _ _ _ x => hall _ x

end ParticleReview.Slice
