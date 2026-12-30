module

public import ParticlePoolConditional

/-! # An invariant set of full prior mass inside any almost sure property

Hypotheses on the rank order and on the averaged positive section mass
are natural only up to prior-null sets, while a labelled cloud needs
them at every seed it visits. When the prior and the two kernels have
one joint law, prior-null sets are null for almost every section from
almost every seed. A countable intersection then gives a measurable set
of full prior mass, inside any prescribed one, which carries almost
every section drawn from each of its own points.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Shared

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} {ν : Measure W} {D : Kernel X W} {Q : Kernel W X} {A S T : Set X}

/-- From each seed in S, almost every auxiliary draw has its whole
section inside S. -/
def Closed (D : Kernel X W) (Q : Kernel W X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ᵐ w ∂D x, Q w Sᶜ = 0

theorem closed_univ (D : Kernel X W) (Q : Kernel W X) : Closed D Q univ :=
  fun _ _ => ae_of_all _ fun _ => by simp

/-- Seeds from which almost every section is carried by T. -/
def carried (D : Kernel X W) (Q : Kernel W X) (T : Set X) : Set X :=
  {x | ∀ᵐ w ∂D x, Q w Tᶜ = 0}

theorem measurableSet_carried (hT : MeasurableSet T) : MeasurableSet (carried D Q T) := by
  have hG : MeasurableSet {w | ¬Q w Tᶜ = 0} :=
    (measurableSet_eq_fun (Q.measurable_coe hT.compl) measurable_const).compl
  have h : carried D Q T = (fun x => D x {w | ¬Q w Tᶜ = 0}) ⁻¹' {0} := by
    ext x
    exact ae_iff
  rw [h]
  exact D.measurable_coe hG (measurableSet_singleton 0)

/-- Decreasing sets, each carrying almost every section from the next. -/
def core (D : Kernel X W) (Q : Kernel W X) (A : Set X) : ℕ → Set X
  | 0 => A
  | n+1 => core D Q A n ∩ carried D Q (core D Q A n)

theorem measurableSet_core (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (core D Q A n) := by
  induction n with
  | zero => exact hA
  | succ n ih => exact ih.inter (measurableSet_carried ih)

/-- Every almost sure measurable property contains an invariant set of full
prior mass, provided prior-null sets are null for almost every section
from almost every seed. -/
theorem exists_closed
    (hn : ∀ T, MeasurableSet T → π T = 0 → ∀ᵐ x ∂π, ∀ᵐ w ∂D x, Q w T = 0)
    (hA : MeasurableSet A) (hπ : ∀ᵐ x ∂π, x ∈ A) :
    ∃ S, MeasurableSet S ∧ S ⊆ A ∧ (∀ᵐ x ∂π, x ∈ S) ∧ Closed D Q S := by
  have hc (n : ℕ) : ∀ᵐ x ∂π, x ∈ core D Q A n := by
    induction n with
    | zero => exact hπ
    | succ n ih =>
      have h0 : π (core D Q A n)ᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr
        (ih.mono fun x hx h => h hx)
      filter_upwards [ih,hn _ (measurableSet_core hA n).compl h0] with x hx hw
      exact ⟨hx,hw⟩
  refine ⟨⋂ n, core D Q A n,MeasurableSet.iInter (measurableSet_core hA),
    fun x hx => mem_iInter.mp hx 0,?_,fun x hx => ?_⟩
  · filter_upwards [ae_all_iff.mpr hc] with x hx
    exact mem_iInter.mpr hx
  · have ha : ∀ᵐ w ∂D x, ∀ n, Q w (core D Q A n)ᶜ = 0 :=
      ae_all_iff.mpr fun n => (mem_iInter.mp hx (n+1)).2
    filter_upwards [ha] with w hw
    rw [compl_iInter]
    exact measure_iUnion_null hw

variable [IsProbabilityMeasure π] [SFinite ν] [IsMarkovKernel D] [IsMarkovKernel Q]

/-- With one joint law for the seed and its auxiliary draw, a prior-null
set is null for almost every section from almost every seed. -/
theorem null_sections (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) (hT : MeasurableSet T)
    (h0 : π T = 0) : ∀ᵐ x ∂π, ∀ᵐ w ∂D x, Q w T = 0 := by
  let G : Set W := {w | ¬Q w T = 0}
  have hG : MeasurableSet G :=
    (measurableSet_eq_fun (Q.measurable_coe hT) measurable_const).compl
  have h1 : (ν ⊗ₘ Q) (univ ×ˢ T) = 0 := by
    rw [← h,Measure.map_apply measurable_swap (MeasurableSet.univ.prod hT),
      preimage_swap_prod,Measure.compProd_apply_prod hT MeasurableSet.univ]
    exact setLIntegral_measure_zero _ _ h0
  rw [Measure.compProd_apply_prod MeasurableSet.univ hT,Measure.restrict_univ,
    lintegral_eq_zero_iff (Q.measurable_coe hT)] at h1
  have h2 : ν G = 0 := ae_iff.mp h1
  have h3 : (π ⊗ₘ D) (univ ×ˢ G) = 0 := by
    have he : (ν ⊗ₘ Q) (G ×ˢ univ) = 0 := by
      rw [Measure.compProd_apply_prod hG MeasurableSet.univ]
      exact setLIntegral_measure_zero _ _ h2
    rwa [← h,Measure.map_apply measurable_swap (hG.prod MeasurableSet.univ),
      preimage_swap_prod] at he
  rw [Measure.compProd_apply_prod MeasurableSet.univ hG,Measure.restrict_univ,
    lintegral_eq_zero_iff (D.measurable_coe hG)] at h3
  exact h3.mono fun x hx => ae_iff.mpr hx

/-- The invariant set of full prior mass under the joint-law hypothesis. -/
theorem exists_closed_of_joint (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hA : MeasurableSet A) (hπ : ∀ᵐ x ∂π, x ∈ A) :
    ∃ S, MeasurableSet S ∧ S ⊆ A ∧ (∀ᵐ x ∂π, x ∈ S) ∧ Closed D Q S :=
  exists_closed (fun _ hT h0 => null_sections h hT h0) hA hπ

end ParticleReview.Shared
