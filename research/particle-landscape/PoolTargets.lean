-- Public contracts for finite conditional pools and exact conditional sections.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace PoolTargets
open ParticleReview.Pool

variable {m r : ℕ} {a b B C δ : ℝ} {X W Ω : Type} {z f g L : X → ℝ}

/-- A test can distinguish two index values even when their locations coincide. -/
theorem indices (y : Fin m → X) (v : Fin (m+1) → ℝ) :
    (∫ u, v (pickIndex z a y u) ∂unitDraw) =
      (v 0 + ∑ i, if z (y i) < a then v i.succ else 0) /
        (1 + ∑ i, if z (y i) < a then (1:ℝ) else 0) :=
  integral_pickIndex z a y v

theorem boundary (k : X → Ω → X) {x : X} (hx : z x = a) (w : Block Ω m) :
    sample m z k a x w = x ∨ z (sample m z k a x w) < z x :=
  sample_boundary hx w

theorem coupling (k : X → Ω → X) (hab : a ≤ b) (x : X) (w : Block Ω m)
    (hn : ∀ i, ¬ (a ≤ z (k x (w.1 i)) ∧ z (k x (w.1 i)) < b)) :
    sample m z k a x w = sample m z k b x w :=
  sample_agree hab x w hn

variable [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

theorem coefficients (m : ℕ) (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (a : ℝ) (x : X) :
    op π m z a f x = hold m (mass π z a) * f x +
      rate m (mass π z a) * (∫ y, if z y < a then f y else 0 ∂π) :=
  op_eq π m hz hf hb a x

theorem coin (hm : 0 < m) :
    Continuous (weight m) ∧ ∀ q ∈ Icc (0:ℝ) 1, (1 - (weight m q).val * q)^m = hold m q :=
  ⟨continuous_weight hm,fun _ hq => weight_pow_of_mem hm hq⟩

theorem conditional (m : ℕ) (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ C) (a : ℝ) :
    (∫ x, redraw D Q f x ∂π) = (∫ x, f x ∂π) ∧
    (∫ x, (if z x < a then f x else 0) * step D Q m z a g x ∂π) =
      ∫ x, (if z x < a then g x else 0) * step D Q m z a f x ∂π :=
  ⟨redraw_invariant h hf hb,step_balance m h hz hf hb hg hc a⟩

theorem control (m : ℕ) (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hn : 0 ≤ f) (hab : a ≤ b) (x : X) :
    step D Q m z a f x ≤ f x + m * redraw D Q f x ∧
    |step D Q m z b f x - step D Q m z a f x| ≤
      2 * B * m * redraw D Q (strip z a b) x :=
  ⟨step_le D Q m hz hf hb hn a x,step_strip D Q m hz hf hb hab x⟩

theorem products {ι : Type} (U : ι → Kernel X W) (V : ι → Kernel W X)
    [∀ i, IsMarkovKernel (U i)] [∀ i, IsMarkovKernel (V i)]
    {ρ : ι → Measure W} [∀ i, IsProbabilityMeasure (ρ i)]
    (h : ∀ i, (π ⊗ₘ U i).map Prod.swap = ρ i ⊗ₘ V i)
    (k : ι → ℕ) (hz : Measurable z) (hf : Measurable f) (hn : 0 ≤ f)
    (hb : ∀ x, |f x| ≤ B) (a : ℝ) (l : List ι) :
    ordered U V k z a f l ≤ envelope U V k f l ∧
    (∫ x, envelope U V k f l x ∂π) = factor k l * ∫ x, f x ∂π :=
  ⟨ordered_le U V k hz hf hn hb a l,envelope_integral U V k h hf hn hb l⟩

theorem variation (m : ℕ) (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x, |step D Q m z b f x - step D Q m z a f x| ∂π) ≤ 2 * B * m * (b - a) :=
  integrated_strip_uniform m h hz hu hf hb hab

/-- One representation and clock reference precede the tolerance and the mark. -/
theorem inference {μ : Measure Ω} [IsProbabilityMeasure μ] [StandardBorelSpace X]
    {R : Kernel X X} [IsMarkovKernel R] {k : X → Ω → X}
    (hm : 0 < m) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a)
    (hR : R.IsReversible π) (S : Representation R m z r)
    (hk : Measurable (Function.uncurry k)) (hl : ∀ x, μ.map (k x) = R x) :
    let F := sample m z k
    let ρ₀ := blockLaw μ m
    let M := Plateau.witness m hm
    ∃ (T : Menu.Lift M π z (fun (_ : Unit) _ => R)),
      (∀ n, IdentDistrib (Location.nativeHistory (T.gated S.gate) (S.fitted T) n)
        (directHistory z F n) (Menu.targetLaw M π n) (directLaw π ρ₀ n)) ∧
      (T.gated S.gate).VectorComparison L (S.fitted T) (vectorValue S.vector) ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ t, DirectStop π ρ₀ z F L δ t ∧
        ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
          ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
            DirectReports π ρ₀ z F L u δ t (∫ x, u x ∂π)
              ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
            NativeReports (T.gated S.gate) (Menu.clock X (vectorValue S.vector)) L u δ t (∫ x, u x ∂π)
              ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨T⟩ := Menu.exists_lift _ (Conull.plane_uniform hm) π z hz hu
    (fun (_ : Unit) _ => R) (fun _ _ => inferInstance) (fun _ _ => hR)
  exact ⟨T,Representation.laws (M := Plateau.witness m hm) S T
    (implements_sample m hz hk hl) hL h0 hb ha ha1 hs⟩

theorem carried [StandardBorelSpace X] (hm : 0 < m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) :
    Inference hm (π.prod unitDraw) (RandomRank.rank π L) (L ∘ Prod.fst)
      (Kernel.const _ (π.prod unitDraw)) (π.prod unitDraw) (fun _ => id) :=
  Pool.score π hm hL h0 hb ha

theorem retained [StandardBorelSpace X] (ρ : Measure (Fin r)) [IsProbabilityMeasure ρ]
    (hρ : ∀ i, ρ {i} ≠ 0) {l : Fin r × X → ℝ} (hm : 0 < m)
    (hl : Measurable l) (h0 : ∀ x, 0 ≤ l x) (hb : ∃ B : ℝ, ∀ x, |l x| ≤ B)
    (ha : 0 < ((ρ.prod π) {x | 0 < l x}).toReal) :
    Inference hm ((ρ.prod π).prod unitDraw) (RandomRank.rank (ρ.prod π) l)
      (l ∘ Prod.fst) (RandomRank.augment (Menu.redrawSnd π)) (π.prod unitDraw) replacePair :=
  product_score ρ π hρ hm hl h0 hb ha

theorem continuum (hm : 0 < m) :
    Inference hm (unitDraw.prod unitDraw) Square.rank Square.score
      (Menu.redrawSnd unitDraw) unitDraw Pool.replace ∧
    (∀ p : ℝ × ℝ, p.1 ∈ Icc (0:ℝ) 1 →
      mass (Menu.redrawSnd unitDraw p) Square.rank (1/2) = p.1) ∧
    ∀ r, IsEmpty (Fibres (Menu.redrawSnd unitDraw) Square.rank r) :=
  ⟨Square.stopped hm,Square.half_mass,Square.no_finite_fibres⟩

open Binary in
theorem plateau (hm : 0 < m) (hδ : 0 < δ) :
    let misses := fun n => directLaw (prior.prod unitDraw) (blockLaw (unitDraw.prod unitDraw) m) n
      {ζ | directIndex rank (sample m rank replacePair) Binary.L δ n ζ = 0}
    (∀ n, ENNReal.ofReal (1/2)^(n+2) ≤ misses n) ∧ Tendsto misses atTop (𝓝 0) := by
  obtain ⟨t,stop,_⟩ := (Binary.inference hm).stopped hδ
  exact ⟨fun n => miss_lower m n δ,stop.miss⟩

open TwinPeaks in
theorem peaks :
    StrictMonoOn poolRight (Icc 3 4) ∧ StrictAntiOn poolRight (Icc 4 5) ∧
      ∀ c, 5 ≤ c → poolRight c = 0 :=
  ⟨pool_right_increasing,pool_right_decreasing,fun _ hc => pool_right_gone hc⟩

theorem separation (ρ : Measure ℝ) :
    ¬ ∀ a ∈ ({1/2, 3/4} : Set ℝ), op unitDraw 2 id a quarter (1/3) =
      ∫ y, quarter (if y < a then y else 1/3) ∂ρ :=
  no_fixed_proposal ρ

theorem exact_comparison (m : ℕ) (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (a : ℝ) :
    (∫ x in {x | z x < a}, |step D Q m z a f x - sectionStep D Q z a f x| ∂π) ≤
      2 * B / ((m:ℝ) + 1) :=
  integrated_step_bias m h hz hf hb a

theorem exact_variation (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |sectionStep D Q z b f x - sectionStep D Q z a f x| ∂π) ≤
      2 * B * ∫ y, strip z a b y ∂π :=
  sectionStep_variation h hz hf hb hab

theorem attained {Z : W × X → ℝ} (hz : Measurable Z) (hab : a ≤ b) (p : W × X)
    (ha : secMass π Z a p.1 ≠ 0) :
    (∀ s : Set X, MeasurableSet s →
      |(law π Z b p).real s - (law π Z a p).real s| ≤ Pool.gap π Z a b p.1) ∧
    (law π Z a p).real {y | Z (p.1, y) < a} - (law π Z b p).real {y | Z (p.1, y) < a} =
      Pool.gap π Z a b p.1 :=
  ⟨fun _ hs => law_real_sub_le π hz hab p hs,law_real_cut π hz hab p ha⟩

theorem exact_control {Z : W × X → ℝ} (hz : Measurable Z)
    (hu : (ν.prod π).map Z = unitDraw) (hab : a ≤ b) :
    (∫ w, secMass π Z a w * Pool.gap π Z a b w ∂ν) ≤ b - a :=
  gibbs_strip π ν hz hu hab

/-- The same smaller-cut estimate works for every pool size and exact sections. -/
theorem common (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) (hz : Measurable z)
    (hu : π.map z = unitDraw) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) :
    (∫ x in {x | z x < a}, |sectionStep D Q z b f x - sectionStep D Q z a f x| ∂π) ≤
      2 * B * (b-a) ∧
    ∀ m, (∫ x in {x | z x < a}, |step D Q m z b f x - step D Q m z a f x| ∂π) ≤
      2 * B * (b-a) :=
  common_variation h hz hu hf hb hab

theorem localized {c : ℝ} (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hn : 0 ≤ f) (hc : 0 < c) (hq : ∀ x, ∀ᵐ w ∂D x, mass (Q w) z a = 0 ∨ c ≤ mass (Q w) z a) :
    let H := fun x => f x + redraw D Q f x / c
    (∫ x, H x ∂π) = (1 + 1/c) * (∫ x, f x ∂π) ∧
    ∀ x, sectionStep D Q z a f x ≤ H x ∧ ∀ m, step D Q m z a f x ≤ H x :=
  ⟨local_cost h hf hb c,fun x => local_bounds D Q hz hf hb hn hc x (hq x)⟩

theorem obstruction (C : ℝ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      ∀ D : ℝ → ℝ, Integrable D unitDraw → (∀ x, 0 ≤ D x) →
        (∀ a ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) a, sectionMean unitDraw id a f x ≤ D x) →
        C * (∫ y, f y ∂unitDraw) < ∫ y, D y ∂unitDraw :=
  no_section_envelope C

theorem pool_obstruction (C : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      ∀ D : ℝ → ℝ, Integrable D unitDraw → (∀ x, 0 ≤ D x) →
        (∀ a ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioo (0:ℝ) a, op unitDraw m id a f x ≤ D x) →
        C * (∫ y, f y ∂unitDraw) < ∫ y, D y ∂unitDraw :=
  no_uniform_pool_envelope C

end PoolTargets
#print axioms PoolTargets.indices
#print axioms PoolTargets.boundary
#print axioms PoolTargets.coupling
#print axioms PoolTargets.coefficients
#print axioms PoolTargets.coin
#print axioms PoolTargets.conditional
#print axioms PoolTargets.control
#print axioms PoolTargets.products
#print axioms PoolTargets.variation
#print axioms PoolTargets.inference
#print axioms PoolTargets.carried
#print axioms PoolTargets.retained
#print axioms PoolTargets.continuum
#print axioms PoolTargets.plateau
#print axioms PoolTargets.peaks
#print axioms PoolTargets.separation
#print axioms PoolTargets.exact_comparison
#print axioms PoolTargets.exact_variation
#print axioms PoolTargets.attained
#print axioms PoolTargets.exact_control
#print axioms PoolTargets.common
#print axioms PoolTargets.localized
#print axioms PoolTargets.obstruction
#print axioms PoolTargets.pool_obstruction
