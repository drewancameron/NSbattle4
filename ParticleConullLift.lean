module

public import ParticleConullEncode
import Mathlib.Probability.Kernel.Composition.CompMap

/-! # Reversible lift without a measurable right inverse

Disintegrate the smooth prior given the target. On good target seeds
sampling the lifted destination and encoding it has exactly the target
transition law. On the exceptional seeds use a direct target draw. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Conull
variable {d : ℕ} (M : Model d) {E : Type*} [MeasurableSpace E]

/-- Projection of the lifted move recovers the target kernel at almost every
seed. Invariance controls exceptional destination fibers even on the diagonal. -/
theorem map_conditional_comp (f : Point d → E) (hf : Measurable f)
    (K : Kernel E E) [IsMarkovKernel K] (hinv : K.Invariant (M.prior.map f))
    (D : Kernel E (Point d)) [IsMarkovKernel D]
    (hD : ∀ᵐ y ∂M.prior.map f, (D y).map f = Measure.dirac y) :
    ∀ᵐ y ∂M.prior.map f, ((D ∘ₖ K) y).map f = K y := by
  have he : ∀ᵐ y ∂K ∘ₘ (M.prior.map f), (D y).map f = Measure.dirac y := by
    rwa [hinv.def]
  filter_upwards [Measure.ae_ae_of_ae_comp he] with x hx
  rw [← Kernel.map_apply _ hf, Kernel.map_comp]
  calc
    _ = (Kernel.id ∘ₖ K) x := by
      rw [Kernel.comp_apply, Kernel.comp_apply]
      apply Measure.bind_congr_right
      filter_upwards [hx] with y hy
      rw [Kernel.map_apply _ hf, hy, Kernel.id_apply]
    _ = K x := by rw [Kernel.id_comp]

variable [StandardBorelSpace E]

/-- A draw of the smooth destination given the target seed, coupled to a
target draw with the prescribed law at every seed. -/
theorem coupled_draw (f : Point d → E) (hf : Measurable f)
    (K : Kernel E E) [IsMarkovKernel K] (hinv : K.Invariant (M.prior.map f))
    (D : Kernel E (Point d)) [IsMarkovKernel D]
    (hD : ∀ᵐ y ∂M.prior.map f, (D y).map f = Measure.dirac y) :
    ∃ (g : E → Point d × ℝ → Point d) (a : E → Point d × ℝ → E),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry a) ∧
      (∀ y, (M.toSamplerData.proposal.prod unitDraw).map (g y) = (D ∘ₖ K) y) ∧
      (∀ y, (M.toSamplerData.proposal.prod unitDraw).map (a y) = K y) ∧
      ∀ᵐ x ∂M.prior, ∀ w, a (f x) w = f (g (f x) w) := by
  classical
  let : Nonempty E := ⟨f 0⟩
  obtain ⟨g,hg,hl⟩ := attempt_draw M (D ∘ₖ K)
  obtain ⟨b,hb,hd⟩ := attempt_draw M K
  obtain ⟨A,hA,hm,hproj⟩ := (map_conditional_comp M f hf K hinv D hD).exists_measurable_mem
  let a := fun y w => if y ∈ A then f (g y w) else b y w
  refine ⟨g,a,hg,Measurable.ite (hm.preimage measurable_fst) (hf.comp hg) hb,hl,?_,?_⟩
  · intro y
    by_cases hy : y ∈ A
    · rw [show a y = f ∘ g y from funext fun w => ite_eq_left hy,
        ← Measure.map_map hf hg.of_uncurry_left, hl, hproj y hy]
    · rw [show a y = b y from funext fun w => ite_eq_right hy, hd]
  · filter_upwards [ae_of_ae_map hf.aemeasurable hA] with x hx
    exact fun _ => ite_eq_left hx

theorem exists_lift (f : Point d → E) (hf : Measurable f) (z : E → ℝ) (hz : Measurable z)
    (hr : ∀ᵐ x ∂M.prior, z (f x) = M.mass x) (K : Fin M.T → Kernel E E)
    (hK : ∀ i, IsMarkovKernel (K i)) (hrev : ∀ i, (K i).IsReversible (M.prior.map f)) :
    ∃ (S : RefreshSchedule M) (P : Presentation S E), P.encode = f ∧
      P.Realizes (M.prior.map f) z K ∧ S.Reversible := by
  let : Nonempty E := ⟨f 0⟩
  let D := condDistrib id f M.prior
  have hj : (M.prior.map f) ⊗ₘ D = M.prior.map (fun x => (f x,x)) :=
    compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  have hD : ∀ᵐ y ∂M.prior.map f, (D y).map f = Measure.dirac y := by
    filter_upwards [condDistrib_comp (μ := M.prior) hf.aemeasurable
      measurable_id.aemeasurable hf,
      condDistrib_comp_self (μ := M.prior) hf.aemeasurable measurable_id] with y hy hz'
    rw [← Kernel.map_apply D hf y]
    exact hy.symm.trans hz'
  choose g a hmg hma hg ha he using fun i =>
    @coupled_draw d M E _ _ f hf (K i) (hK i) (by let := hK i; exact (hrev i).invariant) D _ hD
  let S : RefreshSchedule M := {
    kernel := fun i => (D ∘ₖ K i).comap f hf
    markov := fun i => by let := hK i; infer_instance
    draw := fun i x => g i (f x)
    measurable_draw := fun i => (hmg i).comp ((hf.comp measurable_fst).prodMk measurable_snd)
    law := fun i x => hg i (f x) }
  let P : Presentation S E := {
    encode := f
    measurable_encode := hf
    rank := z
    measurable_rank := hz
    rank_encode := hr
    draw := a
    measurable_draw := hma
    intertwine := fun i => (he i).mono fun _ hx => ae_of_all _ hx }
  refine ⟨S,P,rfl,⟨rfl,rfl,ha⟩,?_⟩
  intro i
  let := hK i
  exact rankLift_reversible M f hf (K i) D (hrev i) hj

/-- No section, attained extremum or assumption at exceptional seeds is required. -/
theorem exists_presentation (hM : HasUniform M) (π : Measure E) [IsProbabilityMeasure π]
    (z : E → ℝ) (hz : Measurable z) (hu : π.map z = unitDraw)
    (K : Fin M.T → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible π) :
    ∃ (S : RefreshSchedule M) (P : Presentation S E), P.Realizes π z K ∧ S.Reversible := by
  obtain ⟨f,hf,he,hr⟩ := exists_encoding M hM π z hz hu
  rw [← he] at hrev ⊢
  obtain ⟨S,P,_,h,hS⟩ := exists_lift M f hf z hz hr K hK hrev
  exact ⟨S,P,h,hS⟩

end ParticleReview.Conull
