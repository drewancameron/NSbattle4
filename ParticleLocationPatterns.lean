module

public import ParticleLocationPair
public import ParticleLocationTwo
public import ParticleLocationRay
import all ParticleHardSeparation
import all ParticleHardMeasurable

/-! # Two-step support tests at a fixed seed and a variable strict cut

Each set of active menu indices can match at most one diagonal level
at a given seed and cut. To integrate the fixed-cut result we use a
countable basis of open tests and approach the cut from below through
rational thresholds. This works for arbitrary kernels in the menu. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set TopologicalSpace NestedSampling
open scoped ENNReal
namespace ParticleReview.Location
open CurvedRidge

private theorem cut_pos_iff (μ : Measure (ℝ × ℝ)) (V : Set (ℝ × ℝ)) (w : ℝ) :
    0 < μ (V ∩ {z | Hard.ridgeRank z < w}) ↔
      ∃ q : ℚ, (q : ℝ) < w ∧ 0 < μ (V ∩ {z | Hard.ridgeRank z < q}) := by
  let Q := {q : ℚ | (q : ℝ) < w}
  have he : V ∩ {z | Hard.ridgeRank z < w} =
      ⋃ q ∈ Q, V ∩ {z | Hard.ridgeRank z < (q : ℝ)} := by
    ext z
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion,Q]
    constructor
    · rintro ⟨hz,hw⟩
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hw
      exact ⟨q,hq',hz,hq⟩
    · rintro ⟨q,hq,hz,hz'⟩
      exact ⟨hz,hz'.trans hq⟩
  rw [he,pos_iff_ne_zero,ne_eq,measure_biUnion_null_iff (to_countable Q)]
  simp only [not_forall,exists_prop,pos_iff_ne_zero,ne_eq,Q,mem_ofPred_eq]

variable {ι : Type*} [Fintype ι] (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ))

private def cutMenu (u : ι → ℝ≥0∞) (w : ℝ) (x : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (∑ j, u j • K j x).restrict {z | Hard.ridgeRank z < w}

private theorem measurable_cutMenu_pos (u : ι → ℝ≥0∞) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) :
    MeasurableSet {t : ℝ × ℝ × ℝ | 0 < cutMenu K u t.1 t.2 V} := by
  have he : {t : ℝ × ℝ × ℝ | 0 < cutMenu K u t.1 t.2 V} =
      {t : ℝ × ℝ × ℝ | ∃ q : ℚ, (q : ℝ) < t.1 ∧
        0 < (∑ j, u j • K j t.2) (V ∩ {z | Hard.ridgeRank z < q})} := by
    ext t
    simp only [mem_ofPred_eq,cutMenu,Measure.restrict_apply hV]
    exact cut_pos_iff _ _ _
  rw [he,ofPred_exists]
  refine MeasurableSet.iUnion fun q => ?_
  have hz : Measurable Hard.ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hs : MeasurableSet (V ∩ {z | Hard.ridgeRank z < (q : ℝ)}) :=
    hV.inter (measurableSet_lt hz measurable_const)
  have hm : Measurable fun x => (∑ j, u j • K j x) (V ∩ {z | Hard.ridgeRank z < (q : ℝ)}) := by
    simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ => ((K j).measurable_coe hs).const_mul _
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (hm.comp measurable_snd))

private theorem basis_matches (w : ℝ) (x : ℝ × ℝ) (μ : Measure (ℝ × ℝ)) :
    (∃ u : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → x ∉ V →
      (0 < μ V ↔ 0 < (∑ j, u j • K j x) (V ∩ {z | Hard.ridgeRank z < w}))) ↔
    ∃ A : Set ι, Hard.basisTests x μ (cutMenu K (A.indicator 1) w x) := by
  classical
  constructor
  · rintro ⟨u,hu⟩
    let A := {i | u i ≠ 0}
    have he : {i | A.indicator (1 : ι → ℝ≥0∞) i ≠ 0} = A := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    refine ⟨A,(Hard.basisTests_iff _ _ _).mpr ?_⟩
    intro V hV hs hn
    rw [cutMenu,Measure.restrict_apply hV.measurableSet,Hard.active,he]
    exact (hu V hV hs hn).trans (Hard.active K u x _)
  · rintro ⟨A,hA⟩
    refine ⟨A.indicator 1,?_⟩
    intro V hV hs hn
    have hh := (Hard.basisTests_iff _ _ _).mp hA V hV hs hn
    rw [cutMenu,Measure.restrict_apply hV.measurableSet] at hh
    exact hh

private theorem measurable_matches {μ : (ℝ × (ℝ × ℝ) × ℝ × ℝ) → Measure (ℝ × ℝ)}
    (hm : Measurable μ) :
    MeasurableSet {t : ℝ × (ℝ × ℝ) × ℝ × ℝ | ∃ u : ι → ℝ≥0∞,
      ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → t.2.1 ∉ V →
        (0 < μ t V ↔ 0 < (∑ j, u j • K j t.2.1) (V ∩ {z | Hard.ridgeRank z < t.1}))} := by
  classical
  simp_rw [basis_matches]
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun A => ?_
  unfold Hard.basisTests
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun U => ?_
  have hU := (isOpen_of_mem_countableBasis U.property).measurableSet
  exact (MeasurableSet.const _).imp ((hU.preimage measurable_snd.fst).compl.imp
    ((measurableSet_lt measurable_const ((Measure.measurable_coe hU).comp hm)).iff
      ((measurable_cutMenu_pos K (A.indicator 1) hU).preimage
        (measurable_fst.prodMk measurable_snd.fst))))

variable {τ w : ℝ} {x : ℝ × ℝ}

/-- Failure to match positivity on the band, with the same strict
rank test applied to all the menu destinations. -/
def seedFailure (hτ : 0 < τ) (w : ℝ) (x y : ℝ × ℝ) : Prop :=
  ¬ ∃ u : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → x ∉ V →
    (0 < twoStep (Gate.shape hτ (Hard.pair x y)) w x V ↔
      0 < (∑ j, u j • K j x) (V ∩ {z | Hard.ridgeRank z < w}))

theorem measurable_seedFailure (hτ : 0 < τ) :
    MeasurableSet {t : ℝ × (ℝ × ℝ) × ℝ × ℝ | seedFailure K hτ t.1 t.2.1 t.2.2} := by
  have hf : Measurable fun t : ℝ × (ℝ × ℝ) × ℝ × ℝ =>
      Gate.shape hτ (Hard.pair t.2.1 t.2.2) := by
    refine (Gate.continuous_shape hτ).measurable.comp (Measurable.of_eval fun j => ?_)
    have h := Mix.Covariance.measurable_features
      (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd j
    exact ((h.comp measurable_snd.fst).add (h.comp measurable_snd.snd)).div_const _
  have hm := measurable_twoStep.comp (hf.prodMk (measurable_fst.prodMk measurable_snd.fst))
  exact (measurable_matches K hm).compl

/-- Diagonal levels that can be reproduced at the given cut and seed. -/
def seedLevels (w : ℝ) (x : ℝ × ℝ) : Set ℝ :=
  {s | ∃ p : Gate.Shape, 2 ≤ level p (1,1) ∧ level p (1,1) = s ∧
    ∃ u : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → x ∉ V →
      (0 < twoStep p w x V ↔ 0 < (∑ j, u j • K j x) (V ∩ {z | Hard.ridgeRank z < w}))}

private theorem seed_injection (hx : x ∈ Hard.core) (hw : r (bandTime (3/8)) ≤ w) :
    ∃ A : seedLevels K w x → Set ι, Function.Injective A := by
  classical
  have h (s : seedLevels K w x) :
      ∃ (p : Gate.Shape) (A : Set ι), 2 ≤ level p (1,1) ∧ level p (1,1) = s.val ∧
        Hard.basisTests x (twoStep p w x) (cutMenu K (A.indicator 1) w x) := by
    obtain ⟨p,hp,hs,hu⟩ := s.property
    obtain ⟨A,hA⟩ := (basis_matches K w x _).mp hu
    exact ⟨p,A,hp,hs,hA⟩
  choose p A hp hs hA using h
  have hne (s t : seedLevels K w x) (he : A s = A t) :
      ¬ level (p s) (1,1) < level (p t) (1,1) := by
    intro hlt
    obtain ⟨V,hV,hsub,hn,hpos,hz⟩ := ray_separate hx (hp s) hlt hw
    have hy := ((Hard.basisTests_iff _ _ _).mp (hA s) V hV hsub hn).mp hpos
    rw [he] at hy
    have ht := ((Hard.basisTests_iff _ _ _).mp (hA t) V hV hsub hn).mpr hy
    exact ht.ne' hz
  refine ⟨A,fun s t he => Subtype.ext ?_⟩
  rw [← hs s,← hs t]
  exact le_antisymm (le_of_not_gt (hne t s he.symm)) (le_of_not_gt (hne s t he))

theorem seedLevels_finite (hx : x ∈ Hard.core) (hw : r (bandTime (3/8)) ≤ w) :
    (seedLevels K w x).Finite := by
  obtain ⟨A,hA⟩ := seed_injection K hx hw
  exact finite_coe_iff.mp (Finite.of_injective A hA)

theorem seedLevels_bound (hx : x ∈ Hard.core) (hw : r (bandTime (3/8)) ≤ w) :
    (seedLevels K w x).ncard ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨A,hA⟩ := seed_injection K hx hw
  rw [Set.ncard_def,← Fintype.card_set,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective A hA

/-- The cut and seed are fixed before drawing the other fitting label.
Weights can be selected afterwards, without a measurability requirement. -/
theorem seed_avoids (hx : x ∈ Hard.core) (hτ : 0 < τ) (hw : r (bandTime (3/8)) ≤ w) :
    ∀ᵐ y ∂prior, seedFailure K hτ w x y := by
  filter_upwards [pair_avoids x hτ (seedLevels_finite K hx hw).countable] with y hy
  exact fun h => hy ⟨_,pair_lower x y hτ,rfl,h⟩

/-- A destination different from the seed must have passed the strict
rank test on at least one of the two attempts. -/
theorem twoStep_cut (p : Gate.Shape) (w : ℝ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hx : x ∉ V) :
    twoStep p w x (V ∩ {z | Hard.ridgeRank z < w}) = twoStep p w x V := by
  let B := V \ {z | Hard.ridgeRank z < w}
  have hz : Measurable Hard.ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hB : MeasurableSet B := hV.diff (measurableSet_lt hz measurable_const)
  have ht (y : ℝ × ℝ) (hy : y ∉ B) : trial p w y B = 0 := by
    rw [trial,Hard.strictLaw_apply hz hB hy]
    exact measure_mono_null (fun z h => (h.1.2 h.2).elim) measure_empty
  have hm : Measurable (fun y => trial p w y B) :=
    (Measure.measurable_coe hB).comp (measurable_trial p w)
  have hnull : twoStep p w x B = 0 := by
    rw [twoStep,Measure.bind_apply hB (measurable_trial p w).aemeasurable,
      lintegral_eq_zero_iff hm]
    exact (measure_eq_zero_iff_ae_notMem.mp (ht x (fun h => hx h.1))).mono ht
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
  exact propext ⟨fun h => h.1,fun h => ⟨h,by_contra fun hn => hz ⟨h,hn⟩⟩⟩

theorem seedFailure.differs {K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)} {hτ : 0 < τ} {y : ℝ × ℝ}
    (h : seedFailure K hτ w x y) :
    Hard.DiffersAt K x w (twoStep (Gate.shape hτ (Hard.pair x y)) w x) := by
  classical
  intro u
  by_contra hn
  refine h ⟨u,fun V hV hs hx => ?_⟩
  have hz : Measurable Hard.ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hm : MeasurableSet (V ∩ {z | Hard.ridgeRank z < w}) :=
    hV.measurableSet.inter (measurableSet_lt hz measurable_const)
  by_contra he
  apply hn
  refine ⟨_,hm,fun h => hx h.1,inter_subset_left.trans hs,inter_subset_right,?_⟩
  rw [twoStep_cut _ _ hV.measurableSet hx]
  exact he

end ParticleReview.Location
