module

public import ParticleSharedDriftLaw
public import ParticlePoolAuxiliary
public import ParticleMenuAugment

/-! # Exact sections and finite pools sharing one auxiliary draw

The first group takes any measurable sampler whose bounded tests equal
`Pool.sectionStep`. Its rate is the averaged positive section mass q.
The second group is the direct finite pool `Pool.auxiliary`, with rate
mq/(m+1). The last group carries a tie uniform, so the score may have
atoms and a zero plateau of any mass below one. There the rank order and
the mass bound hold almost surely under the augmented prior, and the
sampler law is used at positive cuts only.

In each statement the waiting bound concerns the first positive deletion.
The later strict hit is finite almost surely. Its mean is not bounded here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Shared
open Pool Slice

section Plain
variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q c : ℝ} {S P G : Set X}

/-- Exact sections on an invariant set of full prior mass. -/
theorem section_reaches (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hS : MeasurableSet S) (hinit : ∀ᵐ x ∂π, x ∈ S) (hc : Closed D Q S)
    (hlaw : ∀ v x, v ∈ S → x ∈ S → z x ≤ z v → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F (z v) x ω) ∂μ) = sectionStep D Q z (z v) f x)
    (hP : MeasurableSet P) (hPL : ∀ y ∈ P, 0 < L y)
    (hcut : ∀ v ∈ S, ¬0 < L v → ∀ y ∈ P, z y < z v)
    (hq : 0 < q) (hdom : ∀ x ∈ S, q ≤ ∫ w, (Q w).real P ∂D x) :
    Reaches π μ z L F q := by
  have h := (Drift.exact (D := D) (Q := Q) hz).reaches one_pos le_rfl hz hL h0 hb hF hS
    hinit hc hlaw hP hPL hcut hq hdom
  rwa [one_mul] at h

/-- Exact sections with a pointwise order between positive and zero scores. -/
theorem section_reaches_order (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hlaw : ∀ a x, z x ≤ a → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F a x ω) ∂μ) = sectionStep D Q z a f x)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) :
    Reaches π μ z L F q := by
  have h := (Drift.exact (D := D) (Q := Q) hz).reaches_order (π := π) one_pos le_rfl hz hL
    h0 hb hF hlaw ho hq hdom
  rwa [one_mul] at h

/-- Exact sections with the rank threshold and the mass bound holding
almost surely under the prior. -/
theorem section_reaches_ae {η : Measure W} [SFinite η]
    (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hG : MeasurableSet G) (hπG : ∀ᵐ x ∂π, x ∈ G)
    (hlaw : ∀ v x, v ∈ G → x ∈ G → z x ≤ z v → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F (z v) x ω) ∂μ) = sectionStep D Q z (z v) f x)
    (hc : ∀ᵐ x ∂π, 0 < L x ↔ z x < c)
    (hq : 0 < q) (hdom : ∀ᵐ x ∂π, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) :
    Reaches π μ z L F q := by
  have h := (Drift.exact (D := D) (Q := Q) hz).reaches_ae h one_pos le_rfl hz hL h0 hb hF
    hG hπG hlaw hc hq hdom
  rwa [one_mul] at h

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {d : X → U → W} {g : W → V → X} {m : ℕ}

private theorem pool_rate (hm : 0 < m) :
    0 < (m:ℝ) / (m+1) ∧ (m:ℝ) / (m+1) ≤ 1 :=
  ⟨div_pos (Nat.cast_pos.mpr hm) (by positivity),
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)⟩

/-- The direct finite pool on an invariant set of full prior mass. -/
theorem auxiliary_reaches (hm : 0 < m) (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hd : Measurable (Function.uncurry d)) (hl : ∀ x, ρ.map (d x) = D x)
    (hg : Measurable (Function.uncurry g)) (hk : ∀ w, ν.map (g w) = Q w)
    (hS : MeasurableSet S) (hinit : ∀ᵐ x ∂π, x ∈ S) (hc : Closed D Q S)
    (hP : MeasurableSet P) (hPL : ∀ y ∈ P, 0 < L y)
    (hcut : ∀ v ∈ S, ¬0 < L v → ∀ y ∈ P, z y < z v)
    (hq : 0 < q) (hdom : ∀ x ∈ S, q ≤ ∫ w, (Q w).real P ∂D x) :
    Reaches π (ρ.prod (blockLaw ν m)) z L (auxiliary m z d g) (m * q / (m+1)) := by
  have h := (Drift.pool (D := D) (Q := Q) hz m).reaches (pool_rate hm).1 (pool_rate hm).2
    hz hL h0 hb (measurable_auxiliary m hz hd hg) hS hinit hc
    (fun v x _ _ _ f hf hf1 => auxiliary_law m hz hd hl hg hk (z v) x hf hf1)
    hP hPL hcut hq hdom
  rwa [div_mul_eq_mul_div] at h

/-- The direct finite pool with a pointwise order between positive and
zero scores. -/
theorem auxiliary_reaches_order (hm : 0 < m) (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hd : Measurable (Function.uncurry d)) (hl : ∀ x, ρ.map (d x) = D x)
    (hg : Measurable (Function.uncurry g)) (hk : ∀ w, ν.map (g w) = Q w)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) :
    Reaches π (ρ.prod (blockLaw ν m)) z L (auxiliary m z d g) (m * q / (m+1)) := by
  have h := (Drift.pool (D := D) (Q := Q) hz m).reaches_order (π := π) (pool_rate hm).1
    (pool_rate hm).2 hz hL h0 hb (measurable_auxiliary m hz hd hg)
    (fun a x _ f hf hf1 => auxiliary_law m hz hd hl hg hk a x hf hf1) ho hq hdom
  rwa [div_mul_eq_mul_div] at h

/-- The direct finite pool with the rank threshold and the mass bound
holding almost surely under the prior. -/
theorem auxiliary_reaches_ae {η : Measure W} [SFinite η]
    (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q) (hm : 0 < m)
    (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hd : Measurable (Function.uncurry d)) (hl : ∀ x, ρ.map (d x) = D x)
    (hg : Measurable (Function.uncurry g)) (hk : ∀ w, ν.map (g w) = Q w)
    (hc : ∀ᵐ x ∂π, 0 < L x ↔ z x < c)
    (hq : 0 < q) (hdom : ∀ᵐ x ∂π, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) :
    Reaches π (ρ.prod (blockLaw ν m)) z L (auxiliary m z d g) (m * q / (m+1)) := by
  have h := (Drift.pool (D := D) (Q := Q) hz m).reaches_ae h (pool_rate hm).1
    (pool_rate hm).2 hz hL h0 hb (measurable_auxiliary m hz hd hg) MeasurableSet.univ
    (ae_of_all _ fun _ => mem_univ _)
    (fun v x _ _ _ f hf hf1 => auxiliary_law m hz hd hl hg hk (z v) x hf hf1) hc hq hdom
  rwa [div_mul_eq_mul_div] at h

end Plain

section Score
variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel (X × ℝ) W} {Q : Kernel W (X × ℝ)} [IsMarkovKernel D] [IsMarkovKernel Q]
    {η : Measure W} [SFinite η] {L : X → ℝ} {q : ℝ}

/-- Score atoms and a zero plateau with exact sections of the augmented
prior. The sampler law is used at positive cuts with the seed weakly
below the cut. -/
theorem score_reaches (h : ((π.prod unitDraw) ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    {F : ℝ → X × ℝ → Ω → X × ℝ}
    (hF : Measurable (fun s : ℝ × (X × ℝ) × Ω => F s.1 s.2.1 s.2.2))
    (hlaw : ∀ a x, 0 < a → RandomRank.rank π L x ≤ a → ∀ f : X × ℝ → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) →
      (∫ ω, f (F a x ω) ∂μ) = sectionStep D Q (RandomRank.rank π L) a f x)
    (hq : 0 < q)
    (hdom : ∀ᵐ x ∂π.prod unitDraw, q ≤ ∫ w, (Q w).real {y | 0 < L y.1} ∂D x) :
    Reaches (π.prod unitDraw) μ (RandomRank.rank π L) (L ∘ Prod.fst) F q := by
  obtain ⟨B,hb⟩ := hb
  have hz := RandomRank.measurable_rank π hL
  exact section_reaches_ae (G := {x | 0 < RandomRank.rank π L x}) h hz
    (hL.comp measurable_fst) (fun _ => h0 _) ⟨B,fun _ => hb _⟩ hF
    (measurableSet_lt measurable_const hz) (Slice.rank_pos hz (RandomRank.map_rank π hL))
    (fun v x hv _ hzx => hlaw _ x hv hzx) (Menu.positive_rank_iff π hL h0) hq hdom

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {d : X × ℝ → U → W} {g : W → V → X × ℝ} {m : ℕ}

/-- Score atoms and a zero plateau with the direct finite pool sharing
one auxiliary draw on the augmented prior. -/
theorem score_auxiliary_reaches (h : ((π.prod unitDraw) ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hm : 0 < m) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hd : Measurable (Function.uncurry d)) (hl : ∀ x, ρ.map (d x) = D x)
    (hg : Measurable (Function.uncurry g)) (hk : ∀ w, ν.map (g w) = Q w)
    (hq : 0 < q)
    (hdom : ∀ᵐ x ∂π.prod unitDraw, q ≤ ∫ w, (Q w).real {y | 0 < L y.1} ∂D x) :
    Reaches (π.prod unitDraw) (ρ.prod (blockLaw ν m)) (RandomRank.rank π L) (L ∘ Prod.fst)
      (auxiliary m (RandomRank.rank π L) d g) (m * q / (m+1)) := by
  obtain ⟨B,hb⟩ := hb
  exact auxiliary_reaches_ae h hm (RandomRank.measurable_rank π hL)
    (hL.comp measurable_fst) (fun _ => h0 _) ⟨B,fun _ => hb _⟩ hd hl hg hk
    (Menu.positive_rank_iff π hL h0) hq hdom

end Score

end ParticleReview.Shared
