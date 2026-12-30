module

public import ParticleHardPatterns
import all ParticleHardSeparation

/-! # Measurability of the support comparison at a surviving seed

A countable topological basis suffices for the open destination tests.
The quantifier over all nonnegative coefficients reduces to one over
the finitely many sets of active indices. The resulting event is measurable
in the two surviving labels, so the fixed-seed result integrates directly. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set TopologicalSpace NestedSampling
open scoped ENNReal
namespace ParticleReview.Hard
open CurvedRidge
variable {τ : ℝ}

/-- Joint evaluation of a hard filtered redraw with fitted shape and seed. -/
theorem measurable_pair_move (hτ : 0 < τ) {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) :
    Measurable fun p : (ℝ × ℝ) × ℝ × ℝ => move (Gate.shape hτ (pair p.1 p.2)) p.1 V := by
  let f := fun p : (ℝ × ℝ) × ℝ × ℝ => Gate.shape hτ (pair p.1 p.2)
  have hf : Measurable f := by
    refine (Gate.continuous_shape hτ).measurable.comp (Measurable.of_eval fun j => ?_)
    have h := Mix.Covariance.measurable_features
      (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd j
    exact ((h.comp measurable_fst).add (h.comp measurable_snd)).div_const _
  let F := fun z : ((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ × ℝ =>
    if z.2.1 < (ellipsoid.prob (f z.1) z.1.1 z.2.2 : ℝ) then z.2.2 else z.1.1
  have hF : Measurable F := Measurable.ite (measurableSet_lt measurable_snd.fst
    (measurable_subtype_coe.comp (ellipsoid.measurable.comp
      ((hf.comp measurable_fst).prodMk (measurable_fst.fst.prodMk measurable_snd.snd)))))
    measurable_snd.snd measurable_fst.fst
  simp only [move,Gate.kernel_apply,Kernel.const_apply,
    Measure.map_apply (Gate.measurable_trial _ (ellipsoid.section_measurable _) _) hV]
  exact measurable_measure_prodMk_left (ν := unitDraw.prod prior) (hF hV)

private def basisTests (a : ℝ × ℝ) (μ ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ U : countableBasis (ℝ × ℝ), U.val ⊆ band (3/8) → a ∉ U.val →
    (0 < μ U.val ↔ 0 < ν U.val)

private theorem basisTests_iff (a : ℝ × ℝ) (μ ν : Measure (ℝ × ℝ)) :
    basisTests a μ ν ↔ ∀ V : Set (ℝ × ℝ), IsOpen V → V ⊆ band (3/8) → a ∉ V →
      (0 < μ V ↔ 0 < ν V) := by
  refine ⟨?_,fun h U => h U.val (isOpen_of_mem_countableBasis U.property)⟩
  intro h V hV hsub hn
  obtain ⟨B,hB,hc,he⟩ := (isBasis_countableBasis _).exists_countable_biUnion_of_isOpen hV
  rw [pos_iff_ne_zero,pos_iff_ne_zero,ne_eq,ne_eq,he,
    measure_biUnion_null_iff hc,measure_biUnion_null_iff hc]
  refine not_congr (forall_congr' fun W => forall_congr' fun hw => ?_)
  have hs : W ⊆ V := he ▸ subset_biUnion_of_mem (u := fun s => s) hw
  have hh := h ⟨W,hB hw⟩ (hs.trans hsub) (fun ha => hn (hs ha))
  simpa only [not_lt,nonpos_iff_eq_zero] using not_congr hh

variable {ι : Type*} [Fintype ι] (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ))

/-- Failure of support matching, allowing every nonnegative weighting. -/
def seedFailure (hτ : 0 < τ) (a b : ℝ × ℝ) : Prop :=
  ¬ ∃ w : ι → ℝ≥0∞, ∀ V : Set (ℝ × ℝ),
    IsOpen V → V ⊆ band (3/8) → a ∉ V →
      (0 < move (Gate.shape hτ (pair a b)) a V ↔
        0 < (∑ i, w i • K i a)
          (V ∩ {x | RandomRank.scoreRank prior score x < r (bandTime (3/8))}))

private def rankCut := {x | RandomRank.scoreRank prior score x < r (bandTime (3/8))}

private def restrictedMenu (w : ι → ℝ≥0∞) (a : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (∑ i, w i • K i a).restrict rankCut

private theorem basis_failure (hτ : 0 < τ) (a b : ℝ × ℝ) :
    seedFailure K hτ a b ↔
      ¬ ∃ A : Set ι, basisTests a (move (Gate.shape hτ (pair a b)) a)
        (restrictedMenu K (A.indicator 1) a) := by
  classical
  apply not_congr
  constructor
  · rintro ⟨w,hw⟩
    let A := {i | w i ≠ 0}
    have he : {i | A.indicator (1 : ι → ℝ≥0∞) i ≠ 0} = A := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    refine ⟨A,(basisTests_iff _ _ _).mpr ?_⟩
    intro V hV hs hn
    rw [restrictedMenu,Measure.restrict_apply hV.measurableSet,active,he]
    exact (hw V hV hs hn).trans (active K w a (V ∩ rankCut))
  · rintro ⟨A,hA⟩
    refine ⟨A.indicator 1,?_⟩
    intro V hV hs hn
    have hh := (basisTests_iff _ _ _).mp hA V hV hs hn
    rw [restrictedMenu,Measure.restrict_apply hV.measurableSet] at hh
    exact hh

private theorem measurable_restrictedMenu (w : ι → ℝ≥0∞)
    {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) :
    Measurable fun a => restrictedMenu K w a V := by
  have hs : MeasurableSet rankCut := measurableSet_lt
    (RandomRank.measurable_scoreRank prior measurable_score) measurable_const
  simp only [restrictedMenu,Measure.restrict_apply hV,Measure.finsetSum_apply,
    Measure.smul_apply,smul_eq_mul]
  exact Finset.measurable_sum _ fun i _ => ((K i).measurable_coe (hV.inter hs)).const_mul _

theorem measurable_seedFailure (hτ : 0 < τ) :
    MeasurableSet {p : (ℝ × ℝ) × ℝ × ℝ | seedFailure K hτ p.1 p.2} := by
  classical
  simp_rw [basis_failure]
  apply MeasurableSet.compl
  change MeasurableSet {p : (ℝ × ℝ) × ℝ × ℝ | ∃ A : Set ι,
    basisTests p.1 (move (Gate.shape hτ (pair p.1 p.2)) p.1)
      (restrictedMenu K (A.indicator 1) p.1)}
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun A => ?_
  unfold basisTests
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun U => ?_
  have hU := (isOpen_of_mem_countableBasis U.property).measurableSet
  exact (MeasurableSet.const _).imp ((hU.preimage measurable_fst).compl.imp
    ((measurableSet_lt measurable_const (measurable_pair_move hτ hU)).iff
      (measurableSet_lt measurable_const ((measurable_restrictedMenu K
        (A.indicator 1) hU).comp measurable_fst))))

theorem seedFailure_ae (hτ : 0 < τ) :
    ∀ᵐ p ∂prior.prod prior, p.1 ∈ core → seedFailure K hτ p.1 p.2 := by
  have hm : MeasurableSet core := measurableSet_Ioo.prod measurableSet_Ioo
  refine (Measure.ae_prod_iff_ae_ae ((hm.preimage measurable_fst).imp
    (measurable_seedFailure K hτ))).mpr (ae_of_all _ fun a => ?_)
  by_cases ha : a ∈ core
  · exact (seed_avoids K ha hτ).mono fun _ h _ => h
  exact ae_of_all _ fun _ h => (ha h).elim

end ParticleReview.Hard
