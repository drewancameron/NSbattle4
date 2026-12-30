module

public import ParticlePoolSampling
public import ParticlePoolProduct
public import ParticlePoolRegular

/-! # Stopped inference for a pool drawn in the target space

The sampler uses only a conditional redraw and a ranking function.
Its reference uses a deterministic vector of probabilities evaluated
on the clock grid, retaining the actual strict test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Pool
open Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {m r : ℕ} {π : Measure X} [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : X → Ω → X}
    {R : Kernel X X} [IsMarkovKernel R] {z L : X → ℝ}

def Inference (hm : 0 < m) (π : Measure X) [IsProbabilityMeasure π] (z L : X → ℝ)
    (R : Kernel X X) [IsMarkovKernel R] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : X → Ω → X) : Prop :=
  ∃ (r : ℕ) (S : Representation R m z r)
    (D : Lift (Plateau.witness m hm) π z (fun (_ : Unit) _ => R)),
      S.Laws D L (blockLaw μ m) (sample m z g)

theorem Inference.stopped {hm : 0 < m} (h : Inference hm π z L R μ g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, DirectStop π (blockLaw μ m) z (sample m z g) L δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ DirectReports π (blockLaw μ m) z (sample m z g)
          L u δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  obtain ⟨t,ht,reports⟩ := h hδ
  refine ⟨t,ht,fun {_} hu bu => ?_⟩
  obtain ⟨V,W,hV,hW,hd,_⟩ := reports hu bu
  exact ⟨V,W,hV,hW,hd⟩

variable [StandardBorelSpace X]

theorem ranked (hm : 0 < m) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a)
    (hR : R.IsReversible π) (S : Representation R m z r)
    (hg : Measurable (Function.uncurry g)) (hl : ∀ x, μ.map (g x) = R x) :
    Inference hm π z L R μ g := by
  obtain ⟨D⟩ := exists_lift _ (Conull.plane_uniform hm) π z hz hu
    (fun (_ : Unit) _ => R) (fun _ _ => inferInstance) (fun _ _ => hR)
  exact ⟨r,S,D,S.laws D (implements_sample m hz hg hl) hL h0 hb ha ha1 hs⟩

theorem ranked_atomless (hm : 0 < m) (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hR : R.IsReversible π) (S : Representation R m (RandomRank.scoreRank π L) r)
    (hg : Measurable (Function.uncurry g)) (hl : ∀ x, μ.map (g x) = R x) :
    Inference hm π (RandomRank.scoreRank π L) L R μ g := by
  have hn : ∀ᵐ y ∂π.map L, y ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hz : ∀ᵐ x ∂π, 0 < L x := by
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with x hx
    exact lt_of_le_of_ne (h0 x) (Ne.symm hx)
  have ha : 0 < (π {x | 0 < L x}).toReal := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz, ENNReal.toReal_one]
    exact zero_lt_one
  exact ranked hm (RandomRank.measurable_scoreRank π hL)
    (RandomRank.scoreRank_preserving π hL).map_eq hL h0 hb ha measureReal_le_one
    (positive_scoreRank_iff π hL h0) hR S hg hl

theorem ranked_score (hm : 0 < m) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) (ha : 0 < (π {x | 0 < L x}).toReal)
    {K : Kernel (X × ℝ) (X × ℝ)} [IsMarkovKernel K] (hK : K.IsReversible (π.prod unitDraw))
    (S : Representation K m (RandomRank.rank π L) r) {f : X × ℝ → Ω → X × ℝ}
    (hf : Measurable (Function.uncurry f)) (hl : ∀ x, μ.map (f x) = K x) :
    Inference hm (π.prod unitDraw) (RandomRank.rank π L) (fun p => L p.1) K μ f := by
  obtain ⟨B,hb⟩ := hb
  exact ranked hm (RandomRank.measurable_rank π hL) (RandomRank.map_rank π hL)
    (hL.comp measurable_fst) (fun _ => h0 _) ⟨B,fun _ => hb _⟩ ha measureReal_le_one
    (positive_rank_iff π hL h0) hK S hf hl

omit [StandardBorelSpace X] in
theorem const_reversible (π : Measure X) : (Kernel.const X π).IsReversible π := by
  intro A B hA hB
  simp only [Kernel.const_apply,lintegral_const,Measure.restrict_apply_univ]
  exact mul_comm _ _

/-- One section suffices for a complete redraw. -/
def fullFibres (hz : Measurable z) (hu : π.map z = unitDraw) :
    Fibres (Kernel.const X π) z 1 where
  index _ := 0
  measurable := measurable_const
  stable _ := ae_of_all _ fun _ => rfl
  same _ _ _ := rfl
  q a _ := mass π z a
  continuous := continuous_pi fun _ => continuous_mass_of_ac Measure.AbsolutelyContinuous.rfl hz hu
  law _ _ := rfl

theorem atomless (π : Measure X) [IsProbabilityMeasure π] (hm : 0 < m)
    (hL : Measurable L) [NullSingletonClass (π.map L)] (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) :
    Inference hm π (RandomRank.scoreRank π L) L (Kernel.const X π) π (fun _ => id) :=
  ranked_atomless hm hL h0 hb (const_reversible π)
    ((fullFibres (RandomRank.measurable_scoreRank π hL)
      (RandomRank.scoreRank_preserving π hL).map_eq).representation hm)
    measurable_snd (fun _ => Measure.map_id)

/-- Each candidate is a fresh point and tie uniform. A seed selected by
index zero retains its existing coordinate, even at the victim's rank. -/
theorem score (π : Measure X) [IsProbabilityMeasure π] (hm : 0 < m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) :
    Inference hm (π.prod unitDraw) (RandomRank.rank π L) (fun p => L p.1)
      (Kernel.const _ (π.prod unitDraw)) (π.prod unitDraw) (fun _ => id) :=
  ranked_score hm hL h0 hb ha (const_reversible _)
    ((fullFibres (RandomRank.measurable_rank π hL) (RandomRank.map_rank π hL)).representation hm)
    measurable_snd (fun _ => Measure.map_id)

end ParticleReview.Pool
