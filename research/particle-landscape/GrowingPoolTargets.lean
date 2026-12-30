-- Public contracts for triangular arrays of direct conditional pools.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory
namespace GrowingPoolTargets
open ParticleReview.Pool ParticleReview.Shared

attribute [local irreducible] Pool.pickIndex Pool.pick

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure V} [IsProbabilityMeasure ν]
    {z L f : X → ℝ} {a b B c δ ε H p q r : ℝ} {m n k l : ℕ}
    {M : ℕ → ℕ} {moments : Bool}

section Index
variable {g : V → X} {G : ℝ → X → ℝ → X} {x : X} {μ : Measure X}

/-- Index zero is the seed, even if a candidate at the same location passes. -/
theorem seed_vote (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ) :
    (Growing.indexLaw ν m).real {e | pickIndex z a (g ∘ e.1.1) e.1.2 = 0} =
      hold m (mass μ z a) :=
  Growing.seed_probability m hz hg hν a

omit [MeasurableSpace X] [MeasurableSpace V] in
theorem fresh_winner (e : Block V m × ℝ) (h : pickIndex z a (g ∘ e.1.1) e.1.2 ≠ 0) :
    Growing.coupled m z g G a x e = pick z a x (g ∘ e.1.1) e.1.2 ∧
    ∃ i, z (g (e.1.1 i)) < a ∧ Growing.coupled m z g G a x e = g (e.1.1 i) :=
  ⟨Growing.coupled_of_fresh h,Growing.coupled_fresh h⟩

theorem exact_marginal (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (hG : Measurable (G a x)) (he : unitDraw.map (G a x) = Slice.exact μ z a x) :
    (Growing.indexLaw ν m).map (Growing.coupled m z g G a x) = Slice.exact μ z a x :=
  Growing.map_coupled_of m hz hg hν hG he

theorem empty_section [MeasurableSingletonClass X] (hz : Measurable z) (hg : Measurable g)
    (hν : ν.map g = μ) (hG : Measurable (G a x))
    (he : unitDraw.map (G a x) = Slice.exact μ z a x) (hzero : μ {y | z y < a} = 0) :
    (Growing.indexLaw ν m).real
      {e | Growing.coupled m z g G a x e ≠ pick z a x (g ∘ e.1.1) e.1.2} = 0 := by
  have h := Shared.charge_le m hz hg hν hG he
  rw [Shared.mass_eq μ hz,measureReal_def,measureReal_def,hzero,ENNReal.toReal_zero,Shared.charge,
    ite_eq_left rfl] at h
  exact le_antisymm h measureReal_nonneg

theorem positive_section (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (hc : 0 < c) (hm : c ≤ mass μ z a) :
    (Growing.indexLaw ν m).real
      {e | Growing.coupled m z g G a x e ≠ pick z a x (g ∘ e.1.1) e.1.2} ≤
      1 / (((m : ℝ)+1)*c) :=
  Growing.coupled_ne_pick_le_floor m hz hg hν G a x hc hm

theorem through_horizon [MeasurableEq X] {F J : ℝ → X → V → X}
    (hz : Measurable z) (hF : Measurable (fun t : ℝ × X × V => F t.1 t.2.1 t.2.2))
    (hJ : Measurable (fun t : ℝ × X × V => J t.1 t.2.1 t.2.2)) (hc : 0 < c)
    (hstep : ∀ a, c ≤ a → a ≤ 1 → ∀ x,
      ν.real {u | F a x u ≠ J a x u} ≤ 1 / (((m : ℝ)+1)*c)) :
    (directLaw π ν n).real {ζ | ¬Slice.Through (directHistory z F n ζ)
      (directHistory z J n ζ) (completed n H)} ≤
      (directLaw π ν n).real (directHistory z F n ⁻¹' Slice.escape z c H n) +
        completed n H / (((m : ℝ)+1)*c) := by
  simpa only [div_eq_mul_inv,one_mul] using
    Growing.disagreement_le π ν hz hF hJ n H (by positivity) hstep
end Index

section Prior
variable [StandardBorelSpace X]

/-- One tolerance and crossing for both rows and every bounded physical mark. -/
theorem physical (hm : Growing.Fast moments M) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ b : ℝ, ∀ x, |L x| ≤ b) (ha : 0 < (π {x | 0 < L x}).toReal) (hδ : 0 < δ) :
    let P := π.prod unitDraw
    let w := RandomRank.rank π L
    let μ := fun n => blockLaw P (M n)
    let F := fun n => sample (M n) w (fun _ => id)
    ∃ J t, (∀ a x, unitDraw.map (J a x) = Slice.exact P w a x) ∧
      DirectStop P unitDraw w J (L ∘ Prod.fst) δ t ∧
      Growing.RowStop P μ w F (L ∘ Prod.fst) δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ b : ℝ, ∀ x, |u x| ≤ b) →
        ∃ v s : ℝ, 0 ≤ v ∧ 0 ≤ s ∧
          DirectReports P unitDraw w J (L ∘ Prod.fst) (u ∘ Prod.fst) δ t
            (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) v s ∧
          Growing.Reports moments P μ w F (L ∘ Prod.fst) (u ∘ Prod.fst) δ t
            (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) v s := by
  obtain ⟨J,_,he,_,h⟩ := Growing.score π hm hL h0 hb ha
  obtain ⟨t,ht,ht',hr⟩ := h.physical hδ
  exact ⟨J,t,he,ht,ht',hr⟩

/-- The moment setting controls the actual scaled bias and variance of
the uncapped posterior, including the prescribed fallback at a miss. -/
theorem posterior_moments (hm : Growing.Fast true M) (hL : Measurable L)
    [NullSingletonClass (π.map L)] (h0 : ∀ x, 0 ≤ L x) (hb : ∃ b : ℝ, ∀ x, |L x| ≤ b)
    (hδ : 0 < δ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    let w := RandomRank.scoreRank π L
    let F := fun n => sample (M n) w (fun _ => id)
    let μ := fun n => directLaw π (blockLaw π (M n)) n
    let Y := fun n ζ => Location.History.posterior w L f n (directIndex w (F n) L δ n ζ)
      (directHistory w (F n) n ζ)
    let β := (∫ x, L x * f x ∂π) / (∫ x, L x ∂π)
    ∃ s : ℝ, 0 ≤ s ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - β)) atTop id μ
        (gaussianReal 0 s.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂μ n) - β)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (μ n)) atTop (𝓝 s) := by
  obtain ⟨_,_,_,_,h⟩ := Growing.atomless π hm hL h0 hb
  obtain ⟨_,_,_,hr⟩ := h hδ
  obtain ⟨_,s,_,hs,_,hp⟩ := hr hf ⟨B,bf⟩
  exact ⟨s,hs,hp.1.2.2⟩

theorem retained {d : ℕ} {σ : Measure (Fin d)} [IsProbabilityMeasure σ]
    {w A : Fin d × X → ℝ} (hm : Growing.Fast moments M) (hσ : ∀ i, σ {i} ≠ 0)
    (hw : Measurable w) (hu : (σ.prod π).map w = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < Slice.cdf π (fun x => w (i,x)) b)
    (hL : Measurable A) (h0 : ∀ x, 0 ≤ A x) (hb : ∃ b : ℝ, ∀ x, |A x| ≤ b)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂σ.prod π, 0 < A x ↔ w x < q) :
    ∃ J : ℝ → Fin d × X → ℝ → Fin d × X, (∀ a x u, (J a x u).1 = x.1) ∧
      (∀ a x, unitDraw.map (J a x) =
        (Slice.exact π (fun y => w (x.1,y)) a x.2).map (Prod.mk x.1)) ∧
      Growing.Comparison moments (σ.prod π) unitDraw (fun n => blockLaw π (M n)) w A J
        (fun n => sample (M n) w Pool.replace) := by
  obtain ⟨J,_,hold,he,_,h⟩ := Growing.retained σ π hm hσ hw hu hp hL h0 hb hq hq1 hs
  exact ⟨J,hold,fun a x => (he a x).trans (Growing.exact_retained π hw a x).symm,h⟩
end Prior

theorem two_peaks :
    Growing.Full false (fun n => (n+2)^2) unitDraw
      (RandomRank.scoreRank unitDraw TwinPeaks.score) TwinPeaks.score 1 ∧
    Growing.Full true (fun n => (n+2)^3) unitDraw
      (RandomRank.scoreRank unitDraw TwinPeaks.score) TwinPeaks.score 1 :=
  ⟨TwinPeaks.growing Growing.Fast.quadratic,TwinPeaks.growing Growing.Fast.cubic⟩

section Sections
variable {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {η : Measure W} [IsProbabilityMeasure η]
    (S : Draws D Q z ρ ν)

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
theorem both_histories :
    IdentDistrib (directHistory z (exactDraw S.d S.G) n) (directHistory z (S.reference m) n)
      (directLaw π (ρ.prod unitDraw) n) (directLaw π (jointLaw ρ ν m) n) ∧
    IdentDistrib (directHistory z (S.finite m) n) (directHistory z (auxiliary m z S.d S.g) n)
      (directLaw π (jointLaw ρ ν m) n) (directLaw π (ρ.prod (blockLaw ν m)) n) :=
  ⟨S.exact_history π n m,S.pool_history π n m⟩

/-- No section floor, no joint prior identity and no rank regularity. -/
theorem fixed_row [MeasurableEq X] :
    (∀ m, S.failure π n m l ≤
      Growing.historyCost ((directLaw π (ρ.prod unitDraw) n).map
        (directHistory z (exactDraw S.d S.G) n)) z (cost D Q m z) l) ∧
    Tendsto (fun m => S.failure π n m l) atTop (𝓝 0) :=
  ⟨fun m => S.failure_le π n m l,S.prefix_limit π n l⟩

theorem diagonal [MeasurableEq X] (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hits : ∀ n, ∀ᵐ ζ ∂directLaw π (ρ.prod unitDraw) n, ∀ δ : ℝ, 0 < δ →
      directIndex z (exactDraw S.d S.G) L δ n ζ ≠ 0)
    {d e : ℕ → ℝ} (hd : ∀ n, 0 < d n) (he : ∀ n, 0 < e n) :
    ∃ M : ℕ → ℕ, ∀ n m, M n ≤ m →
      (directLaw π (jointLaw ρ ν m) n).real
        {ζ | ∃ b ≥ d n, ζ ∈ Growing.failedHit z L b (S.reference m) (S.finite m) n} ≤ e n :=
  S.simultaneous hL h0 hits hd he

theorem averaged_maximal (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hz : Measurable z) (hf : Measurable f)
    (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∀ w, (∫ x, sectionMax (Q w) z f x ^ p ∂Q w) ≤ q ^ p * ∫ x, f x ^ p ∂Q w) ∧
    (∫ x, maxStep D Q z f x ^ p ∂π) ≤ q ^ p * ∫ x, f x ^ p ∂π :=
  ⟨fun w => sectionMax_lp (Q w) hp hz hf h0 hb, maxStep_lp h hp hz hf h0 hb⟩

/-- Uniform over deterministic times through k and all realised shells.
Here the direct row is the actual finite pool, with any pool size. -/
theorem historical_shells (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hu : π.map z = unitDraw) (ha : ∀ x, ∀ᵐ w ∂D x, Q w {y | z y = z x} = 0) (t : ℝ) :
    (directLaw π (ρ.prod (blockLaw ν m)) n).real {ζ | ∃ j ≤ k, ∃ a : ℝ,
      (1+2/(n+1:ℝ)*2)^k * (2 + Real.log (population n ^ 2 + 1) + t) ≤
        Growing.recordSum z ({x | z x = a}.indicator 1)
          (Slice.past z (auxiliary m z S.d S.g) j ζ)} ≤ Real.exp (-t) := by
  refine Growing.historical_shell_confidence (ρ.prod (blockLaw ν m)) h S.rank hu
    (measurable_auxiliary m S.rank S.md S.mg) ?_ n k t
  refine Growing.birthBound_of_sections _ S.rank ha fun a x _ g C hg bg => ?_
  exact Or.inr ⟨m, auxiliary_law m S.rank S.md S.aux S.mg S.point a x hg bg⟩

omit [IsProbabilityMeasure ν] in
theorem selected_parents (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (ha : ∀ x, ∀ᵐ w ∂D x, Q w {y | z y = z x} = 0)
    (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    Growing.historyCost ((directLaw π (ρ.prod unitDraw) n).map
      (directHistory z (exactDraw S.d S.G) n)) z (fun u => f u.2) l ≤
      l * 2 * Real.exp (2*q*l/population n) * (∫ x, f x ^ p ∂π) ^ (1/p) :=
  Growing.historyCost_maxStep π (ρ.prod unitDraw) h hp S.rank ha (measurable_exactDraw S.md S.mG)
    (fun a x _ _ hg bg => exactDraw_law S.rank S.md S.aux S.mG S.redraw a x hg bg)
    n l hf h0 hb

theorem first_positive (hL : Measurable L) (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hr : 0 < r) (hd : ∀ x, r ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) (hm : 0 < m) :
    Slice.waiting π (ρ.prod unitDraw) z L (exactDraw S.d S.G) n k ≤
      Real.exp (population n - r/2*k) ∧
    Slice.waiting π (ρ.prod (blockLaw ν m)) z L (auxiliary m z S.d S.g) n k ≤
      Real.exp (population n - (m*r/(m+1))/2*k) :=
  ⟨S.waiting_exp π hL ho hr hd n k,S.pool_waiting_exp π hm hL ho hr hd n k⟩

theorem finite_deadline (hm : 0 < m) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B) (hb : 0 < b)
    (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) :
    ((directLaw π (ρ.prod (blockLaw ν m)) n).map (directHistory z (auxiliary m z S.d S.g) n)).real
      (Slice.missed z L δ (4/(m*r/(m+1)) + 3 + Real.log (B/(δ*b)+1)) n) ≤ Real.exp (-population n) :=
  S.pool_miss π hm hL h0 hu hb hl hr hd hδ n

theorem all_scores [MeasurableEq X] :
    ∃ K : ℕ → ℕ, ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, K n ≤ m n) →
      ∀ {L : X → ℝ}, Measurable L → (∀ x, 0 ≤ L x) →
      Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L →
      Growing.Comparison true π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n)))
        z L (exactDraw S.d S.G) (fun n => auxiliary (m n) z S.d S.g) ∧
      ∀ {δ : ℝ}, 0 < δ → S.Tracks true π m L δ :=
  S.diagonal π

omit [IsMarkovKernel D] in
theorem inverse_budget [MeasurableEq X] (hi : InverseBound D Q z)
    (hm : Growing.Fast moments M) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    Growing.Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (M n)))
      z L (exactDraw S.d S.G) (fun n => auxiliary (M n) z S.d S.g) :=
  S.comparison_inverse hi hm hL h0 hj

section Rates
variable [∀ w, NullSingletonClass ((Q w).map z)]

theorem seed_budget (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : 1 < p) (hz : Measurable z) :
    (∫ x, budget D Q m z x ^ p ∂π) ≤ (1 + 1 / (p-1)) / ((m : ℝ)+1) :=
  budget_lp m h hp hz

variable [MeasurableEq X]

theorem bound (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q) (hp : p.HolderConjugate q) :
    S.failure π n m l ≤ (l : ℝ) * 2 * Real.exp (2*q*l/population n) *
      (((1+1/(p-1)) / ((m : ℝ)+1)) ^ (1/p)) :=
  S.bound h hp n m l

theorem horizon (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hH : 0 ≤ H) (hm : Shared.Fast p moments M) :
    Tendsto (fun n => population n ^ moments.toNat * S.failure π n (M n) (completed n H))
      atTop (𝓝 0) :=
  S.horizon h hp hH hm

theorem stopped (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hm : Shared.Fast p moments M)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) :
    S.Tracks moments π M L δ :=
  S.tracks (S.stopped h hp hm hL h0 hu hb hl hr hd hδ)

theorem stopped_inference (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hm : Shared.Fast p moments M)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    Growing.Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (M n)))
      z L (exactDraw S.d S.G) (fun n => auxiliary (M n) z S.d S.g) :=
  S.comparison h hp hm hL h0 hj
theorem all_larger (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hp : p.HolderConjugate q)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B)
    (hb : 0 < b) (hl : ∀ x, z x < c → b ≤ L x) (hr : 0 < r)
    (hd : ∀ x, r ≤ ∫ w, mass (Q w) z c ∂D x) (hδ : 0 < δ) :
    let j := completed n (4/r + 3 + Real.log (B/(δ*b) + 1))
    (directLaw π (jointLaw ρ ν m) n).real
      {ζ | ∃ t ≥ δ, ζ ∈ Growing.failedHit z L t (S.reference m) (S.finite m) n} ≤
      Real.exp (-population n) + (j : ℝ) * 2 * Real.exp (2*q*j/population n) *
        (((1+1/(p-1)) / ((m : ℝ) + 1)) ^ (1/p)) :=
  S.simultaneous_exp h hp hL h0 hu hb hl hr hd hδ n m

theorem slow_inference (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π (ρ.prod unitDraw) z (exactDraw S.d S.G) L) :
    let m := subpowerPool moments
    Growing.Comparison moments π (ρ.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n)))
      z L (exactDraw S.d S.G) (fun n => auxiliary (m n) z S.d S.g) :=
  S.comparison_slow h (subpower_lower moments) hL h0 hj

end Rates

omit [IsMarkovKernel D] [IsMarkovKernel Q] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] in
/-- Uniform over all sets of stopping indices, including zero on a miss. -/
theorem direct_readout (h : S.Tracks true π M L δ) (hL : Measurable L) :
    ∃ E : ℕ → ℝ, Tendsto (fun n => population n * E n) atTop (𝓝 0) ∧
      ∀ n (A : Set ℕ),
        |(directLaw π (ρ.prod unitDraw) n).real
            {ζ | directIndex z (exactDraw S.d S.G) L δ n ζ ∈ A} -
          (directLaw π (ρ.prod (blockLaw ν (M n))) n).real
            {ζ | directIndex z (auxiliary (M n) z S.d S.g) L δ n ζ ∈ A}| ≤ E n := by
  obtain ⟨E,hE,hr⟩ := h.readout (Y := fun _ => ℕ) hL
  refine ⟨E,hE,fun n A => ?_⟩
  exact hr n (fun i _ => i) (fun _ => measurable_const) (fun _ _ _ _ => rfl)
    A MeasurableSet.of_discrete
end Sections

theorem shared_growth (hε : 0 < ε) :
    Shared.Fast (1 + ε/4) false (fun n => ⌈population n ^ (1 + ε)⌉₊) ∧
    Shared.Fast (1 + ε/4) true (fun n => ⌈population n ^ (2 + ε)⌉₊) :=
  ⟨fast_weak_power hε,fast_moment_power hε⟩

theorem random_flag (S : Draws Flag.D Flag.Q Slice.Example.z unitDraw unitDraw)
    (hε : 0 < ε) :
    Growing.Comparison true Flag.prior (unitDraw.prod unitDraw)
      (fun n => unitDraw.prod (blockLaw unitDraw (powerPool true ε n)))
      Slice.Example.z Slice.Example.score (exactDraw S.d S.G)
      (fun n => auxiliary (powerPool true ε n) Slice.Example.z S.d S.g) ∧
    (∀ n, ∀ᵐ ζ ∂directLaw Flag.prior (unitDraw.prod unitDraw) n, ∀ δ : ℝ, 0 < δ →
      directIndex Slice.Example.z (exactDraw S.d S.G) Slice.Example.score δ n ζ ≠ 0) :=
  ⟨Flag.growing S true hε,(Flag.reaches S).hits⟩

theorem arbitrarily_small (hc : 0 < c) :
    (∀ x, 1/4 ≤ ∫ w, mass (Shared.Square.Q w) Pool.Square.rank (1/2) ∂Shared.Square.D x) ∧
    ¬∀ᵐ w ∂Shared.Square.ν, mass (Shared.Square.Q w) Pool.Square.rank (1/2) = 0 ∨
      c ≤ mass (Shared.Square.Q w) Pool.Square.rank (1/2) :=
  ⟨Shared.Square.average_half,Shared.Square.no_floor hc⟩

theorem folded_plateau (hε : 0 < ε) (hδ : 0 < δ) :
    Shared.Square.implementation.Tracks moments Shared.Square.prior (powerPool moments ε)
      (fun x => if Pool.Square.rank x < 1/2 then 1 else 0) δ :=
  Shared.Square.plateau moments hε hδ

theorem smaller_pool (hε : 0 < ε) (hδ : 0 < δ) :
    (∀ᶠ n in atTop, (subpowerPool moments n : ℝ) ≤
      population n ^ ((moments.toNat : ℝ) + 1 + ε)) ∧
    Shared.Square.implementation.Tracks moments Shared.Square.prior (subpowerPool moments)
      (fun x => if Pool.Square.rank x < 1/2 then 1 else 0) δ :=
  ⟨subpower_upper moments hε, Shared.Square.subpower moments hδ⟩

open Shared.Square in
theorem no_uniform_approximation (m : ℕ) :
    (¬ InverseBound D Q Pool.Square.rank) ∧
    0 < Shared.Square.prior {x | Pool.Square.rank x < 1/2 ∧
      1/4 < (unitDraw.prod (blockLaw Shared.Square.prior m)).real {e | pool m (1/2) x e = x} ∧
      (unitDraw.prod unitDraw).real
        {e | exactDraw implementation.d implementation.G (1/2) x e = x} = 0} :=
  ⟨no_inverse,implementation_gap m⟩

end GrowingPoolTargets

#print axioms GrowingPoolTargets.seed_vote
#print axioms GrowingPoolTargets.fresh_winner
#print axioms GrowingPoolTargets.exact_marginal
#print axioms GrowingPoolTargets.empty_section
#print axioms GrowingPoolTargets.positive_section
#print axioms GrowingPoolTargets.through_horizon
#print axioms GrowingPoolTargets.physical
#print axioms GrowingPoolTargets.posterior_moments
#print axioms GrowingPoolTargets.retained
#print axioms GrowingPoolTargets.two_peaks
#print axioms GrowingPoolTargets.both_histories
#print axioms GrowingPoolTargets.fixed_row
#print axioms GrowingPoolTargets.diagonal
#print axioms GrowingPoolTargets.averaged_maximal
#print axioms GrowingPoolTargets.historical_shells
#print axioms GrowingPoolTargets.selected_parents
#print axioms GrowingPoolTargets.first_positive
#print axioms GrowingPoolTargets.finite_deadline
#print axioms GrowingPoolTargets.seed_budget
#print axioms GrowingPoolTargets.bound
#print axioms GrowingPoolTargets.horizon
#print axioms GrowingPoolTargets.stopped
#print axioms GrowingPoolTargets.stopped_inference
#print axioms GrowingPoolTargets.direct_readout
#print axioms GrowingPoolTargets.shared_growth
#print axioms GrowingPoolTargets.random_flag
#print axioms GrowingPoolTargets.arbitrarily_small
#print axioms GrowingPoolTargets.folded_plateau
#print axioms GrowingPoolTargets.all_scores
#print axioms GrowingPoolTargets.inverse_budget
#print axioms GrowingPoolTargets.all_larger
#print axioms GrowingPoolTargets.slow_inference
#print axioms GrowingPoolTargets.smaller_pool
#print axioms GrowingPoolTargets.no_uniform_approximation
