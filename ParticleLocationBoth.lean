module

public import ParticleLocationSeparation
import all ParticleLocationCloud

/-! # The two surviving parents on a single cloud event

Swapping the survivors preserves the cloud law and the fitted covariance.
Both possible choices of the first parent therefore admit the support
obstruction on one measurable cloud event of the original mass. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu
open Hard (core ridgeRank DiffersAt)

private theorem both_mass {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    {Q : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Prop}
    (hm : MeasurableSet {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ | Q t.1 t.2.1 t.2.2})
    (hq : ∀ u ∈ U, ∀ x ∈ core, ∀ᵐ y ∂prior, Q u x y) :
    prior U * (prior core * prior core) ≤
      (Measure.pi (fun _ : Label 1 => prior))
        {X | X 0 ∈ U ∧ X 1 ∈ core ∧ X 2 ∈ core ∧
          Q (X 0) (X 1) (X 2) ∧ Q (X 0) (X 2) (X 1)} := by
  have hc : MeasurableSet core := measurableSet_Ioo.prod measurableSet_Ioo
  have ht : MeasurableSet {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ |
      t.1 ∈ U → t.2.1 ∈ core → Q t.1 t.2.1 t.2.2} :=
    (measurable_fst hU).imp ((measurable_snd.fst hc).imp hm)
  have h : ∀ᵐ t ∂prior.prod (prior.prod prior),
      t.1 ∈ U → t.2.1 ∈ core → Q t.1 t.2.1 t.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae ht).mpr (ae_of_all _ fun u => ?_)
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left ht)).mpr (ae_of_all _ fun x => ?_)
    by_cases hu : u ∈ U
    · by_cases hx : x ∈ core
      · exact (hq u hu x hx).mono fun y hy _ _ => hy
      exact ae_of_all _ fun _ _ hx' => (hx hx').elim
    exact ae_of_all _ fun _ hu' => (hu hu').elim
  have hs : MeasurePreserving Prod.swap (prior.prod prior) (prior.prod prior) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hr := (((MeasurePreserving.id prior).prod hs).comp unpack_law).quasiMeasurePreserving.ae h
  refine (cloud_mass (Q := Q) hU hm hq).trans (measure_mono_ae ?_)
  filter_upwards [hr] with X hX
  rintro ⟨hu,hx,hy,hxy⟩
  exact ⟨hu,hx,hy,hxy,hX hu hy⟩

theorem pair_swap (x y : ℝ × ℝ) : Hard.pair x y = Hard.pair y x := by
  funext j
  unfold Hard.pair
  rw [add_comm]

variable {τ : ℝ} {I : ℕ → Type*} [∀ l, Fintype (I l)] (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ))
    (D : Lift two prior ridgeRank (fun p _ => full.kernel p)) (hτ : 0 < τ)

/-- Every order and both parent indices work on the same event of
initial clouds, simultaneously for all the prescribed menus. -/
theorem both_parents :
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1, victimRank ridgeRank X o = 0 ∧
        ∀ i : Fin 2, ∀ l, DiffersAt (K l) (X ((victimRank ridgeRank X o).succAbove i))
          (ridgeRank (X (victimRank ridgeRank X o))) (birthLaw D hτ X o i) := by
  let U := {u | r (bandTime (3/8)) ≤ ridgeRank u}
  let Q := fun u x y => ∀ l, seedFailure (K l) hτ (ridgeRank u) x y
  have hz : Measurable ridgeRank := RandomRank.measurable_scoreRank prior measurable_score
  have hu : MeasurableSet U := measurableSet_le measurable_const hz
  have hq : MeasurableSet {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ | Q t.1 t.2.1 t.2.2} := by
    unfold Q
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun l => (measurable_seedFailure (K l) hτ).preimage
      ((hz.comp measurable_fst).prodMk measurable_snd)
  have hsec (u) (hu : u ∈ U) (x) (hx : x ∈ core) : ∀ᵐ y ∂prior, Q u x y :=
    ae_all_iff.mpr fun l => seed_avoids (K l) hx hτ hu
  have hm := measurable_cloud (Q := fun u x y => Q u x y ∧ Q u y x) hu
    (hq.inter (hq.preimage (measurable_fst.prodMk (measurable_swap.comp measurable_snd))))
  refine ⟨_,hm,Hard.cloud_bound.trans (both_mass (Q := Q) hu hq hsec),?_⟩
  rintro X ⟨hw,hx,hy,hxy,hyx⟩ o
  have h1 : ridgeRank (X 1) < ridgeRank (X 0) := (Hard.core_rank hx).trans_le hw
  have h2 : ridgeRank (X 2) < ridgeRank (X 0) := (Hard.core_rank hy).trans_le hw
  have hv := Hard.first_deleted h1 h2 o
  refine ⟨hv,fun i l => ?_⟩
  have he := birthLaw_eq D hτ X o i
  dsimp only at he
  rw [he,hv,Hard.pair_fit hτ h1 h2 o,Fin.succAbove_zero]
  fin_cases i
  · exact (hxy l).differs
  rw [pair_swap]
  exact (hyx l).differs

theorem conditional_both [D.Joint] :
    let μ := targetLaw two prior 1
    let Z := fun ζ => D.targetBirth (physicalBallFit hτ) 1 ζ 1
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ᵐ ζ ∂μ, ζ.1 ∈ A → ∀ l,
        let v := victimRank ridgeRank ζ.1 (ζ.2 0).1
        DiffersAt (K l) (ζ.1 (v.succAbove (ζ.2 0).2.1)) (ridgeRank (ζ.1 v))
          (condDistrib Z birthInput μ (birthInput ζ)) := by
  intro μ Z
  obtain ⟨A,hm,ha,h⟩ := both_parents K D hτ
  refine ⟨A,hm,ha,?_⟩
  filter_upwards [condDistrib_birth D hτ] with ζ hζ
  intro hA l
  dsimp only [μ,Z]
  rw [show condDistrib (fun ξ => D.targetBirth (physicalBallFit hτ) 1 ξ 1)
    birthInput (targetLaw two prior 1) (birthInput ζ) = _ from hζ]
  exact (h ζ.1 hA (ζ.2 0).1).2 (ζ.2 0).2.1 l

private theorem uniform_singleton_ne_zero {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (z : α) : uniformFinite α {z} ≠ 0 := by
  rw [uniformFinite,Measure.uniformOfFinset_apply,div_eq_mul_inv]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ?_).ne') (by simp)
  exact ⟨z,by simp⟩

/-- For almost every cloud the conditional law agrees with the
two-attempt law at all orders and both parent indices. -/
theorem condDistrib_all_choices [D.Joint] :
    let μ := targetLaw two prior 1
    let Z := fun ζ => D.targetBirth (physicalBallFit hτ) 1 ζ 1
    ∀ᵐ X ∂Measure.pi (fun _ : Label 1 => prior), ∀ o : OrderCode 1, ∀ i : Fin 2,
      condDistrib Z birthInput μ (X,o,i) = birthLaw D hτ X o i := by
  intro μ Z
  have h : ∀ᵐ z ∂birthInputLaw, condDistrib Z birthInput μ z =
      birthLaw D hτ z.1 z.2.1 z.2.2 := by
    have he := birth_joint_law D hτ
    rw [← birthInput_preserving.map_eq] at he ⊢
    exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable birthInput_preserving.measurable
      (D.measurable_targetBirth (physicalBallFit hτ) 1 1) he
  filter_upwards [Measure.ae_ae_of_ae_prod h] with X hX
  intro o i
  by_contra hn
  have hz : ((uniformFinite (OrderCode 1)).prod (uniformFinite (Fin 2))) {(o,i)} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hX)
  rw [← singleton_prod_singleton,Measure.prod_prod] at hz
  exact mul_ne_zero (uniform_singleton_ne_zero o) (uniform_singleton_ne_zero i) hz

/-- Removing a null set of clouds gives a pointwise statement for the
conditional kernel, simultaneously for every discrete choice. -/
theorem conditional_all_parents [D.Joint] :
    let μ := targetLaw two prior 1
    let Z := fun ζ => D.targetBirth (physicalBallFit hτ) 1 ζ 1
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1, victimRank ridgeRank X o = 0 ∧
        ∀ i : Fin 2, ∀ l, DiffersAt (K l) (X ((victimRank ridgeRank X o).succAbove i))
          (ridgeRank (X (victimRank ridgeRank X o))) (condDistrib Z birthInput μ (X,o,i)) := by
  intro μ Z
  obtain ⟨A,hm,ha,h⟩ := both_parents K D hτ
  let ν := Measure.pi (fun _ : Label 1 => prior)
  let N := {X : Label 1 → ℝ × ℝ | ¬ ∀ o : OrderCode 1, ∀ i : Fin 2,
    condDistrib Z birthInput μ (X,o,i) = birthLaw D hτ X o i}
  have hn : ν (toMeasurable ν N) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp (condDistrib_all_choices D hτ)
  refine ⟨A \ toMeasurable ν N,hm.diff (measurableSet_toMeasurable _ _),
    ha.trans_eq (measure_sdiff_null hn).symm,?_⟩
  rintro X ⟨hx,hx'⟩ o
  have he : ∀ o i, condDistrib Z birthInput μ (X,o,i) = birthLaw D hτ X o i :=
    by_contra fun h => hx' (subset_toMeasurable ν N h)
  refine ⟨(h X hx o).1,fun i l => ?_⟩
  rw [he]
  exact (h X hx o).2 i l

end ParticleReview.Location
