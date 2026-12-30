-- Public contracts for exact redraws at the realised victim cut.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory
namespace SliceTargets
open ParticleReview.Slice

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L f : X → ℝ} {F : ℝ → X → Ω → X} {G : ℝ → X → ℝ → X}
    {a c H δ B q : ℝ} {x : X} {m : ℕ}

omit [IsProbabilityMeasure π] in
theorem null_cut (he : π {y | z y < a} = 0) :
    Slice.exact π z a x = Measure.dirac x :=
  exact_null he x

omit [IsProbabilityMeasure π] in
theorem strict_cut (he : π {y | z y < a} ≠ 0) :
    Slice.exact π z a x = π[|{y | z y < a}] :=
  exact_pos he x

theorem invariant (hz : Measurable z) (l : List (Stage π))
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) :
    (∫ y in {y | z y < a}, applyList z a l f y ∂π) = ∫ y in {y | z y < a}, f y ∂π :=
  applyList_invariant hz a l hf hb

/-- Three strict moves cover a closed band, including a boundary seed. -/
theorem three (hz : Measurable z) (hu : π.map z = unitDraw)
    (hc : 0 < c) (hc' : c ≤ 1/2) (ha : c ≤ a) (ha' : a ≤ 2*c)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (hx : z x ≤ a) :
    applyList z a (band π hz hu hc hc') f x = ∫ y, f y ∂Slice.exact π z a x :=
  Resets.value (band_resets π hz hu hc hc' ha ha') hz hu (hc.trans_le ha)
    (by linarith) hf hb hx

theorem one_list (hz : Measurable z) (hu : π.map z = unitDraw) (k : ℕ) :
    ∃ l : List (Stage π), l.length = 3*(k+1) ∧
      ∀ b, (1/2:ℝ)^(k+1) ≤ b → b ≤ 1 → ∀ y, z y ≤ b → ∀ g : X → ℝ,
        Measurable g → (∃ C : ℝ, ∀ w, |g w| ≤ C) →
          applyList z b l g y = ∫ w, g w ∂Slice.exact π z b y := by
  obtain ⟨l,hl,hr⟩ := dyadic π hz hu k
  refine ⟨l,hl,fun b hb hb' y hy g hg h => ?_⟩
  obtain ⟨C,hC⟩ := h
  exact Resets.value (hr b hb hb') hz hu (lt_of_lt_of_le (by positivity) hb) hb' hg hC hy

theorem flat_cdf [NullSingletonClass (π.map z)] (hz : Measurable z) :
    Slice.exact π (cdf π z ∘ z) (cdf π z a) x = Slice.exact π z a x :=
  exact_cdf π hz a x

theorem section_list [MeasurableSingletonClass X] [NullSingletonClass (π.map z)]
    (hz : Measurable z) (hp : ∀ b : ℝ, 0 < b → 0 < cdf π z b)
    (hd : ∀ b y, unitDraw.map (G b y) = Slice.exact π z b y) :
    Representable π z G :=
  represent_section hz hp hd

theorem same_history (hz : Measurable z)
    (hm : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hg : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2))
    (he : ∀ b y, z y ≤ b → μ.map (F b y) = unitDraw.map (G b y)) :
    SameLaw π μ unitDraw z F G :=
  direct_identical_le π μ unitDraw hz hm hg he

theorem fixed_horizon (h : Inference π μ z F L) (hH : 0 ≤ H) (hc : 0 < c)
    (hb : c < Real.exp (-H)) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (Pool.directLaw π μ n).real
      (Pool.directHistory z F n ⁻¹' escape z c H n)) atTop (𝓝 0) :=
  h.escape hH hc hb p

theorem clock_comparison (h : Inference π μ z F L) (hδ : 0 < δ) :
    ∃ t, Pool.DirectStop π μ z F L δ t ∧ ∀ {H : ℝ}, t < H →
      Small π μ z F (missed z L δ H) ∧
      ∃ (l : List (Stage π)) (hl : 0 < l.length) (D : Space l hl z),
        ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
          ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
            Pool.DirectReports π μ z F L u δ t (∫ x, u x ∂π)
              ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
            Pool.NativeReports D.staged (reference l) L u δ t (∫ x, u x ∂π)
              ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W :=
  h.comparison hδ

theorem one_null_set (h : Reaches π μ z L F q) (n : ℕ) :
    ∀ᵐ ζ ∂Pool.directLaw π μ n, ∀ δ : ℝ, 0 < δ → Pool.directIndex z F L δ n ζ ≠ 0 :=
  h.hits n

theorem wait_bound (h : Reaches π μ z L F q) (n : ℕ) :
    Summable (waiting π μ z L F n) ∧
    (∑' k, waiting π μ z L F n k) ≤ (population n + 1) / q :=
  ⟨h.summable n,h.bound n⟩

theorem full_pool (hm : 0 < m) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < q) :
    Reaches π (Pool.blockLaw π m) z L (Pool.sample m z (fun _ => id)) (m*q/(m+1)) :=
  pool_reaches hm hz hu hL h0 hb hq hq1 hs

variable [StandardBorelSpace X]

theorem patch (h : Representable π z G) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hm : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2)) (hc : 0 < c) :
    ∃ (l : List (Stage π)) (hl : 0 < l.length) (D : Space l hl z) (J : ℝ → X → ℝ → X),
      Measurable (fun t : ℝ × X × ℝ => J t.1 t.2.1 t.2.2) ∧
      Pool.WalkLaw D.staged (selector l hz) unitDraw J ∧ Match z J G c :=
  h.localize hz hu hm hc

theorem local_inference (h : Representable π z G) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hm : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2))
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < q) :
    Inference π unitDraw z G L :=
  h.inference hz hu hm hL h0 hb hq hq1 hs

theorem own_noise (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < q)
    (hm : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hd : ∀ b y, z y ≤ b → μ.map (F b y) = Slice.exact π z b y) :
    Inference π μ z F L ∧ Reaches π μ z L F q := by
  have h := implemented hz hu hL h0 hb hq hq1 hs hm hd
  exact ⟨h.toInference,h.toReaches⟩

theorem exact_score (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (ha : 0 < (π {y | 0 < L y}).toReal) :
    let w := RandomRank.rank π L
    ∃ J : ℝ → X × ℝ → ℝ → X × ℝ, Measurable (fun t : ℝ × (X × ℝ) × ℝ => J t.1 t.2.1 t.2.2) ∧
      (∀ b y, unitDraw.map (J b y) = Slice.exact (π.prod unitDraw) w b y) ∧
      Laws (π.prod unitDraw) unitDraw w (L ∘ Prod.fst) J (π {y | 0 < L y}).toReal :=
  Slice.score π hL h0 hb ha

theorem no_atoms (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) [NullSingletonClass (π.map L)] (h0 : ∀ y, 0 ≤ L y)
    (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) : Full π (RandomRank.scoreRank π L) L 1 :=
  Slice.atomless π hL h0 hb

theorem retained_coordinate {r : ℕ} (ν : Measure (Fin r)) (π : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] {w A : Fin r × X → ℝ}
    (hν : ∀ i, ν {i} ≠ 0) (hw : Measurable w) (hu : (ν.prod π).map w = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < cdf π (fun y => w (i,y)) b)
    (hL : Measurable A) (h0 : ∀ y, 0 ≤ A y) (hb : ∃ B : ℝ, ∀ y, |A y| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ y ∂ν.prod π, 0 < A y ↔ w y < q) :
    ∃ J : ℝ → Fin r × X → ℝ → Fin r × X,
      Measurable (fun t : ℝ × (Fin r × X) × ℝ => J t.1 t.2.1 t.2.2) ∧
      (∀ b y u, (J b y u).1 = y.1) ∧
      (∀ b y, unitDraw.map (J b y) =
        (Slice.exact π (fun v => w (y.1,v)) b y.2).map (Prod.mk y.1)) ∧
      ∃ b, 0 < b ∧ IsLeast (Set.range (fun i => cdf π (fun y => w (i,y)) q)) b ∧
        Laws (ν.prod π) unitDraw w A J b := by
  obtain ⟨J,hm,hk,hd,_⟩ := retained ν π hν hw hu hp hL h0 hb hq hq1 hs
  exact ⟨J,hm,hk,hd,implemented_retained ν π unitDraw hν hw hu hp hL h0 hb hq hq1 hs hm
    fun b y _ => hd b y⟩

theorem peaks : Full unitDraw (RandomRank.scoreRank unitDraw TwinPeaks.score) TwinPeaks.score 1 :=
  TwinPeaks.slice

theorem different_sections :
    cdf unitDraw (fun y => Example.z (0,y)) (1/2) = 3/4 ∧
    cdf unitDraw (fun y => Example.z (1,y)) (1/2) = 1/4 :=
  ⟨Example.half_zero,Example.half_one⟩

theorem retained_wait :
    ∃ J, Inference (Example.ν.prod unitDraw) unitDraw Example.z J Example.score ∧
      ∀ n, (∑' k, waiting (Example.ν.prod unitDraw) unitDraw Example.z Example.score J n k)
        ≤ 4 * (population n + 1) := by
  obtain ⟨J,_,_,_,h⟩ := Example.fixed_rows
  exact ⟨J,h.toInference,fun n => (h.bound n).trans_eq (by ring)⟩

open Pool Pool.Binary in
theorem plateau (hm : 0 < m) :
    Full (prior.prod unitDraw) rank Binary.L (1/2) ∧
    Reaches (prior.prod unitDraw) (blockLaw (prior.prod unitDraw) m) rank Binary.L
      (sample m rank (fun _ => id)) (m * (1/2) / (m+1)) ∧
    ∀ n δ, (1/2 : ℝ)^(n+2) ≤
      (directLaw (prior.prod unitDraw) (blockLaw (unitDraw.prod unitDraw) m) n).real
        {ζ | directIndex rank (sample m rank replacePair) Binary.L δ n ζ = 0} :=
  full_redraws hm

end SliceTargets

#print axioms SliceTargets.null_cut
#print axioms SliceTargets.strict_cut
#print axioms SliceTargets.invariant
#print axioms SliceTargets.three
#print axioms SliceTargets.one_list
#print axioms SliceTargets.flat_cdf
#print axioms SliceTargets.section_list
#print axioms SliceTargets.same_history
#print axioms SliceTargets.fixed_horizon
#print axioms SliceTargets.clock_comparison
#print axioms SliceTargets.one_null_set
#print axioms SliceTargets.wait_bound
#print axioms SliceTargets.full_pool
#print axioms SliceTargets.patch
#print axioms SliceTargets.local_inference
#print axioms SliceTargets.own_noise
#print axioms SliceTargets.exact_score
#print axioms SliceTargets.no_atoms
#print axioms SliceTargets.retained_coordinate
#print axioms SliceTargets.peaks
#print axioms SliceTargets.different_sections
#print axioms SliceTargets.retained_wait
#print axioms SliceTargets.plateau
