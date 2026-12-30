module

public import ParticleSectionLocalDrift
public import ParticleSectionOverlap
public import ParticleSectionSparse
public import ParticleSectionConcentration
import all ParticleSectionConcentration

/-! # Local record errors with a small terminal mark

Keep one word fixed when summing its strip integrals over earlier
events. Balance bounds its prior L¹ norm by the terminal mark's norm,
uniformly in depth. Take the supremum over words only after this sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

private theorem local_sum_bound {N R T U m L : ℝ} {j d k : ℕ}
    (hN : 0 < N) (hT : 0 ≤ T) (hU : 0 ≤ U) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hj : j ≤ k) (E : ℕ → ℕ → ℝ) (hE : ∀ i r, 0 ≤ E i r)
    (a b : ℕ → ℝ)
    (ha : ∀ i < j, a i ≤ E i (d+1) / N + T + U * b i)
    (hb : (∑ i ∈ Finset.range j, b i) ≤ L * m) :
    let P := R + k * T + U * (L * m)
    (d+1:ℝ) * R + (∑ i ∈ Finset.range j, a i) ≤ (d+1:ℝ) * P +
      ∑ i ∈ Finset.range j, 1 / N * (E i (d+1) + E i 1 + P) := by
  let P := R + k * T + U * (L * m)
  have hp : 0 ≤ P := by unfold P; positivity
  have hs : (∑ i ∈ Finset.range j, a i) ≤ ∑ i ∈ Finset.range j,
      (1 / N * (E i (d+1) + E i 1 + P) + T + U * b i) := by
    refine Finset.sum_le_sum fun i hi => (ha i (Finset.mem_range.mp hi)).trans ?_
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (hE i 1)).trans (le_add_of_nonneg_right hp)) hN.le
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hs
  have hk := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj) hT
  have hl := mul_le_mul_of_nonneg_left hb hU
  rw [Finset.mul_sum] at hl
  have hd : 0 ≤ (d:ℝ) * (k * T + U * (L * m)) := by positivity
  dsimp only
  unfold P at hs
  linarith only [hs,hk,hl,hd]

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n j d : ℕ}
    {ζ : DirectNoise X Ω n} {w B R m H : ℝ}

omit [IsMarkovKernel D] [IsMarkovKernel Q] in
private theorem word_prepend (D : Kernel X W) (Q : Kernel W X) (z f : X → ℝ)
    (i : SectionCell n) (u : Fin d → SectionCell n) :
    realWord D Q z f (d := d+1) (leftEdge ∘ Fin.cons i u) =
      maskedStep D Q z (leftEdge i) (realWord D Q z f (leftEdge ∘ u)) := by
  have ht : Fin.tail (leftEdge ∘ Fin.cons i u) = leftEdge ∘ u := by
    funext r
    simp [Fin.tail]
  rw [realWord,ht]
  simp

private theorem word_strip (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hm : (∫ x, |f x| ∂π) ≤ m) (hH : 0 ≤ H) (hw : 0 ≤ w)
    (hj : j ≤ NestedSampling.completed n H) (u : Fin d → ℝ) :
    (∑ i ∈ Finset.range j, ∫ x in {x | |z x - radius n i| ≤ w},
      |realWord D Q z f u x| ∂π) ≤ (2 + 2 * population n * Real.exp H * w) * m := by
  obtain ⟨hg,hc⟩ := realWord_unit D Q hz hf hb u
  have hi : Integrable (realWord D Q z f u) π :=
    .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hc)
  have he := radius_strip_overlap hz hi.abs (fun _ => abs_nonneg _) hH hw n
  have hn : 0 < population n := by unfold population; positivity
  refine le_trans ?_ (he.trans
    (mul_le_mul_of_nonneg_left ((realWord_l1_bound h hz hf hb u).trans hm) (by positivity)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun _ _ _ => integral_nonneg fun _ => abs_nonneg _)

theorem SectionRun.local_record (S : SectionRun π μ ν D Q z F)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hm : (∫ x, |f x| ∂π) ≤ m)
    (hH : 0 ≤ H) (hw0 : 0 ≤ w) (hB : 0 ≤ B) (hR : 0 ≤ R) (hm0 : 0 ≤ m)
    (ho : ∀ i ≤ NestedSampling.completed n H, PastOrdered z (Slice.past z F i ζ))
    (hg : ∀ i ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F i ζ) B)
    (c : ℕ → SectionCell n)
    (hi : ∀ i ≤ NestedSampling.completed n H,
      cut z (Slice.past z F i ζ).2 (ζ.2 i).1 ∈ Icc (leftEdge (c i)) (rightEdge (c i)))
    (hw : ∀ i ≤ NestedSampling.completed n H, |leftEdge (c i) - radius n i| ≤ w)
    (hq : ∀ j d : ℕ, j + d ≤ NestedSampling.completed n H → ∀ u : Fin d → SectionCell n,
      |source π μ z F (realWord D Q z f (leftEdge ∘ u)) j ζ| ≤ (d+1:ℝ) * R)
    (hj : j ≤ NestedSampling.completed n H) :
    |recordSum z f (Slice.past z F j ζ) - fluid π z n j f| ≤
      (R + NestedSampling.completed n H * ((1+5*B) / population n + Real.exp (2*H) * w^2) +
        Real.exp H * ((2 + 2 * population n * Real.exp H * w) * m)) * Real.exp (5*H) := by
  let k := NestedSampling.completed n H
  let T := (1+5*B) / population n + Real.exp (2*H) * w^2
  let L := 2 + 2 * population n * Real.exp H * w
  let P := R + k * T + Real.exp H * (L * m)
  have hn : 0 < population n := by unfold population; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  let G {d : ℕ} (u : Fin d → SectionCell n) := realWord D Q z f (leftEdge ∘ u)
  let error (i : ℕ) (g : X → ℝ) := |recordSum z g (Slice.past z F i ζ) - fluid π z n i g|
  let E (i d : ℕ) := ⨆ u : Fin d → SectionCell n, error i (G u)
  have hle (i d : ℕ) (u : Fin d → SectionCell n) : error i (G u) ≤ E i d :=
    le_ciSup (f := fun v : Fin d → SectionCell n => error i (G v))
      (Set.finite_range _).bddAbove u
  have hE (i d) : 0 ≤ E i d :=
    (abs_nonneg _).trans (hle i d (Classical.arbitrary _))
  have recu (p d : ℕ) (hpd : p+d ≤ k) :
      E p d ≤ (d+1:ℝ)*P + ∑ i ∈ Finset.range p,
        1 / population n * (E i (d+1) + E i 1 + P) := by
    have hp : p ≤ k := by omega
    apply ciSup_le
    intro u
    unfold error
    rw [source_identity π μ]
    refine (abs_add_le _ _).trans ((add_le_add (hq p d hpd u)
      (Finset.abs_sum_le_sum_abs ..)).trans ?_)
    refine local_sum_bound hn hT (Real.exp_pos H).le hm0 hL hR hp E hE _ _ ?_
      (word_strip S.joint S.rank hf hb hm hH hw0 hp (leftEdge ∘ u))
    intro i hip
    have hik := hip.le.trans hp
    obtain ⟨hu,bu⟩ := realWord_unit D Q S.rank hf hb (leftEdge ∘ u)
    refine (S.local_drift hu bu (ho i hik) (hg i hik) (ζ.2 i).1 (hi i hik)
      (hw i hik) (event_time_le hH hik)).trans ?_
    have he := hle i (d+1) (Fin.cons (c i) u)
    unfold G at he
    rw [word_prepend] at he
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right he hn.le) le_rfl) le_rfl
  have hx := section_recursion hn zero_le_one hP E recu j 0 hj
  have he := (hle j 0 Fin.elim0).trans hx
  simp only [G,error,realWord,Nat.cast_zero,zero_add,one_mul,mul_one] at he
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (event_time_le hH hj) (by norm_num)

end ParticleReview.Growing
