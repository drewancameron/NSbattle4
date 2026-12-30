module

public import ParticleSliceRepresentation

/-! # Stopped reports for a locally represented strict update

Fix a positive tolerance and the crossing before choosing the horizon.
One clock reference then works for every bounded mark and every finite
deadline separated from the crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Slice
open Pool Menu Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {G F : ℝ → X → ℝ → X} {H c δ a B t : ℝ}
    {d : ℕ} {M : Model d} {K : Unit → Fin M.T → Kernel X X}

def Compared (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℝ → X → Ω → X)
    (D : Lift M π z K) (p : ℝ → Fin M.T → Mix.Weight) (L : X → ℝ) (δ t : ℝ) : Prop :=
  ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
      DirectReports π μ z G L u δ t (∫ x, u x ∂π)
        ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
      NativeReports D.staged (clock X (vectorValue p)) L u δ t (∫ x, u x ∂π)
        ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W

theorem staged_reports [MeasurableEq X] (D : Lift M π z K) (hz : Measurable z)
    {p : ℝ → Fin M.T → Mix.Weight} (hp : Continuous p)
    (hF : Measurable (fun s : ℝ × X × ℝ => F s.1 s.2.1 s.2.2))
    (he : WalkLaw D.staged (vectorFit z hz p hp) unitDraw F)
    (hG : Measurable (fun s : ℝ × X × ℝ => G s.1 s.2.1 s.2.2))
    (hg : Match z F G c) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a)
    (hδ : 0 < δ) (ht : 0 < t) (ht' : gapCentre π z L δ t = 0)
    (hH : t < H) (hc : c < r H) :
    DirectStop π unitDraw z G L δ t ∧ Small π unitDraw z G (missed z L δ H) ∧
      Compared unitDraw G D p L δ t := by
  let C := vectorFit z hz p hp
  have hi : D.staged.VectorInference L := D.staged.vectorInference hL h0 hb ha ha1 hs
  have cmp := Lift.VectorInference.compare_cut hi hp
  obtain ⟨s,hs'⟩ := cmp.stopped hδ
  have stop := Pool.direct_stop D.staged C hF he hL hs'
  have hts : t = s := stop.unique ht.le ht'
  subst s
  have hr := staged_escape D C hF he (ht.trans hH).le hc
  have hist := Pool.history_law D.staged C hF he
  have hmiss : Small π unitDraw z F (missed z L δ H) :=
    miss_rate_of_history D.staged C hs' hL h0 hb hδ hH hist
  have agr := hg.agreement hr hmiss
  refine ⟨agr.stop hz hL hG stop,hg.miss_small hr hmiss,fun {_} hu bu => ?_⟩
  obtain ⟨V,W,hV,hW,rep,ref⟩ := Pool.direct_reports D.staged C hF he hL h0
    ⟨B,hb⟩ hδ hs' cmp.fitted cmp.reference hu bu
  exact ⟨V,W,hV,hW,agr.reports hz hL hG h0 hu bu rep,ref⟩

end ParticleReview.Slice
