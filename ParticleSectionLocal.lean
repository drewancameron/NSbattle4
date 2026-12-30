module

public import ParticleSectionLocalFamily
public import ParticleSectionLocalRecord
public import ParticleSectionRoot

/-! # Small deterministic marks at all event indices

The cardinality enters logarithmically. No common pointwise envelope is
required. For polynomially many marks of prior L¹ size O(log N / √N)
the radius divided by √N tends to zero at polynomial confidence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool

def localBudget (n : ℕ) (H C s t a : ℝ) :=
  let N := population n
  let k := NestedSampling.completed n H
  let B := sectionBudget n k t
  let w := (1 / N)^2 + (3 * (C * (1+t) * sqrt N) + 1) / N
  let R := 2 * sqrt ((1+2/(n+1:ℝ)*2)^k * (2 * N * s + a) * a) + 4*a
  (R + k * ((1+5*B) / N + exp (2*H) * w^2) +
    exp H * ((2 + 2 * N * exp H * w) * s^2)) * exp (5*H)

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

theorem SectionRun.local_concentration (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {ι : Type} [Fintype ι] [Nonempty ι]
      (g : ι → X → ℝ), (∀ i, Measurable (g i)) → (∀ i x, |g i x| ≤ 1) →
      ∀ {s t a : ℝ}, 0 ≤ s → (∀ i, (∫ x, |g i x| ∂π) ≤ s^2) → 0 < t →
      log (Fintype.card ι) + log (Fintype.card (SectionCell n)) + t + 1 ≤ a →
      (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ i,
        localBudget n H C s t a <
          |recordSum z (g i) (Slice.past z F j ζ) - fluid π z n j (g i)|} ≤
          22 * exp (-t) := by
  obtain ⟨C,hC,hc⟩ := S.root hH
  refine ⟨C,hC,?_⟩
  intro n ι _ _ g hg hb s t a hs hi ht ha
  let k := NestedSampling.completed n H
  let B := sectionBudget n k t
  let M := C * (1+t) * sqrt (population n)
  let w := (1 / population n)^2 + (3 * M + 1) / population n
  let R := 2 * sqrt ((1+2/(n+1:ℝ)*2)^k * (2 * population n * s + a) * a) + 4*a
  have hn : 0 < population n := by unfold population; positivity
  have hB : 0 ≤ B := by
    have := Real.log_nonneg (show 1 ≤ population n ^ 2 + 1 by linarith [sq_nonneg (population n)])
    unfold B sectionBudget
    positivity
  have hR : 0 ≤ R := by
    have hi' := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card ι by exact_mod_cast Fintype.card_pos)
    have hn' := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card (SectionCell n) by
      exact_mod_cast Fintype.card_pos)
    have : 0 ≤ a := by linarith
    unfold R
    positivity
  have hw : 0 ≤ w := by unfold w M; positivity
  have hr := hc (f := fun _ => 1) measurable_const (fun _ => by simp) n t ht.le
  have hm := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n k t
  have hl := S.local_family hH n g hg hb hs hi ht ha
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (le_trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hr hm)) hl) (by linarith)))
  filter_upwards [S.ordered n,cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n]
    with ζ ho hunit
  rintro ⟨j,hj,i,hbad⟩
  by_contra he
  have hcut : RootGood π z F (fun _ => 1) n H M ζ :=
    by by_contra h; exact he (.inl (.inl fun hh => h hh.1))
  have hmesh (p) (hp : p ≤ k) : MeshGood D Q z (Slice.past z F p ζ) B :=
    by by_contra h; exact he (.inl (.inr ⟨p,hp,h⟩))
  choose c hc' using fun p => section_cell (hunit p (ζ.2 p).1) n
  have hw' (p) (hp : p ≤ k) : |leftEdge (c p) - radius n p| ≤ w := by
    refine (abs_sub_le _ (cut z (Slice.past z F p ζ).2 (ζ.2 p).1) _).trans
      (add_le_add ?_ ((le_div_iff₀ hn).mpr ((hcut p hp).2 _)))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hc' p).1)]
    exact (sub_le_iff_le_add').mpr (hc' p).2
  have hq (p d : ℕ) (hp : p + d ≤ k) (u : Fin d → SectionCell n) :
      |source π μ z F (realWord D Q z (g i) (leftEdge ∘ u)) p ζ| ≤ (d+1:ℝ) * R :=
    le_of_not_gt fun h => he (.inr ⟨p,d,hp,i,u,h⟩)
  exact (S.local_record (hg i) (hb i) (hi i) hH hw hB hR (sq_nonneg _)
    (fun p _ => ho p) hmesh c (fun p _ => hc' p) hw' hq hj).not_gt hbad

end ParticleReview.Growing
