module

public import ParticleGrowingBridge
public import ParticleGrowingIndex
public import ParticleSharedSampler

/-! # A growing number of fresh proposals drawn from the parent kernel -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool

variable {X U V : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]
    {π : Measure X} [IsProbabilityMeasure π] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {ν : Measure V} [IsProbabilityMeasure ν] {R : Kernel X X} [IsMarkovKernel R]
    {z L : X → ℝ} {J : ℝ → X → U → X} {g : X → V → X}
    {moments : Bool} {m : ℕ → ℕ}

theorem mass_mono (μ : Measure X) [IsProbabilityMeasure μ] (hz : Measurable z) :
    Monotone (mass μ z) := by
  intro c a h
  rw [Shared.mass_eq μ hz,Shared.mass_eq μ hz]
  exact measureReal_mono fun _ hx => lt_of_lt_of_le hx h

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- The candidate law can depend on the seed. Only the reference sampler
needs a stopped law. The lower bound is imposed separately on each band. -/
theorem compare_sample [StandardBorelSpace X]
    (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hj : Slice.Inference π ρ z J L)
    (hJ : Measurable (fun t : ℝ × X × U => J t.1 t.2.1 t.2.2))
    (hg : Measurable (Function.uncurry g)) (hl : ∀ x, ν.map (g x) = R x)
    (he : ∀ a x, ρ.map (J a x) = Slice.exact (R x) z a x)
    (hm : Fast moments m)
    (hfloor : ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ mass (R x) z c) :
    Comparison moments π ρ (fun n => blockLaw ν (m n)) z L J
      (fun n => sample (m n) z g) := by
  obtain ⟨B,hB,hb⟩ := Shared.sampler R hz
  let F := fun n a x => coupled (m n) z (g x) (B x) a x
  let G := fun n a x (w : Block V (m n) × ℝ) => sample (m n) z g a x w.1
  have hF (n) : Measurable (fun s : ℝ × X × (Block V (m n) × ℝ) => F n s.1 s.2.1 s.2.2) :=
    (measurable_coupled_of (m n) hz hg hB).comp (measurable_snd.fst.prodMk measurable_id)
  have hP (n) := measurable_sample (m n) hz hg
  have hG (n) : Measurable (fun s : ℝ × X × (Block V (m n) × ℝ) => G n s.1 s.2.1 s.2.2) :=
    (hP n).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  intro δ hδ
  refine compare_of_rate (Ω := fun n => Block V (m n) × ℝ) (Λ := fun n => Block V (m n))
    (μ := fun n => indexLaw ν (m n)) (ν := fun n => blockLaw ν (m n)) (F := F) (G := G)
    (P := fun n => sample (m n) z g) hz hL h0 hj hF hG hP ?_ ?_ hm ?_ hδ
  · intro n
    refine Slice.direct_identical π ρ (indexLaw ν (m n)) (F := J) (G := F n) hz hJ (hF n) (fun a x => ?_) n
    exact (he a x).trans (map_coupled_of (g := g x) (G := B x) (a := a) (x := x) (m n) hz hg.of_uncurry_left (hl x)
      (hB.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))) (hb x a x)).symm
  · intro n
    refine Slice.direct_identical π (indexLaw ν (m n)) (blockLaw ν (m n))
      (F := G n) (G := sample (m n) z g) hz (hG n) (hP n) (fun a x => ?_) n
    have hs : Measurable (sample (m n) z g a x) := (hP n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    change (indexLaw ν (m n)).map (sample (m n) z g a x ∘ Prod.fst) = _
    rw [← Measure.map_map hs measurable_fst,indexLaw,Measure.map_fst_prod,measure_univ,one_smul]
  · intro c hc hc1
    obtain ⟨b,hb',hlow⟩ := hfloor c hc hc1
    refine ⟨1/b,by positivity,fun n a ha _ x => ?_⟩
    exact (coupled_ne_pick_le_floor (g := g x) (m n) hz hg.of_uncurry_left (hl x) (B x) a x hb'
      ((hlow x).trans (mass_mono (R x) hz ha))).trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev, one_mul])

end ParticleReview.Growing
