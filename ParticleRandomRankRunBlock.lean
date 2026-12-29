module

public import ParticleConullStable
public import ParticleConullSequenceBase

/-! # A conull set for all proposed destinations in a fresh block

Follow both possibilities at each attempt, taking the proposal or keeping
the previous point. The same finite block of draws therefore covers every
intermediate state and every proposed destination, including rejections. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} {B C : Set E}

/-- All states obtained from the seed by any acceptance decisions lie in B. -/
def AllIn (B : Set E) : List (E → E) → E → Prop
  | [], x => x ∈ B
  | f :: fs, x => AllIn B fs x ∧ AllIn B fs (f x)

namespace AllIn

theorem seed {l : List (E → E)} {x : E} (h : AllIn B l x) : x ∈ B := by
  induction l with
  | nil => exact h
  | cons f fs ih => exact ih h.1

theorem mono (hBC : B ⊆ C) {l : List (E → E)} {x : E} (h : AllIn B l x) : AllIn C l x := by
  induction l generalizing x with
  | nil => exact hBC h
  | cons f fs ih => exact ⟨ih h.1,ih h.2⟩

end AllIn

variable [MeasurableSpace E] {d : ℕ} {M : Model d}
  {D : Fin M.T → E → Point d × ℝ → E}

/-- Turn each primitive draw into a map of its incoming point. -/
def proposals {k : ℕ} (D : Fin M.T → E → Point d × ℝ → E) (σ : Fin k → Fin M.T)
    (w : Fin k → Point d × ℝ) : List (E → E) :=
  (List.finRange k).map (fun j x => D (σ j) x (w j))

theorem measurableSet_allIn (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hB : MeasurableSet B) {k : ℕ} (σ : Fin k → Fin M.T)
    {A : Type*} [MeasurableSpace A] {x : A → E} {w : A → Fin k → Point d × ℝ}
    (hx : Measurable x) (hw : Measurable w) :
    MeasurableSet {a | AllIn B (proposals D σ (w a)) (x a)} := by
  unfold proposals
  induction List.finRange k generalizing x with
  | nil => exact hB.preimage hx
  | cons i l ih =>
    have hy : Measurable (fun a => D (σ i) (x a) (w a i)) :=
      (hD (σ i)).comp (hx.prodMk hw.eval)
    exact (ih hx).inter (ih hy)

/-- For each seed in the stable set, the exceptional null set of
proposal blocks can depend on that seed. -/
theorem allIn_block (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hB : MeasurableSet B) {K : Fin M.T → Kernel E E} (hK : Conull.Stable K B)
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    {x : E} (hx : x ∈ B) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw),
      AllIn B (proposals D id w) x := by
  let Q := M.toSamplerData.proposal.prod unitDraw
  suffices h : ∀ k (σ : Fin k → Fin M.T) (y : E), y ∈ B →
      ∀ᵐ w ∂Measure.pi (fun _ : Fin k => Q), AllIn B (proposals D σ w) y from h M.T id x hx
  intro k
  induction k with
  | zero => exact fun _ y hy => ae_of_all _ fun _ => hy
  | succ k ih =>
    intro σ y hy
    let τ := fun j : Fin k => σ j.succ
    have hd : Measurable (D (σ 0) y) := (hD _).of_uncurry_left
    have hs : ∀ᵐ e ∂Q, D (σ 0) y e ∈ B := by
      apply ae_of_ae_map (p := fun z => z ∈ B) hd.aemeasurable
      rw [hl]
      exact hK y hy _
    let R := Measure.pi fun _ : Fin k => Q
    have hp : ∀ᵐ p ∂Q.prod R, AllIn B (proposals D τ p.2) y ∧
        AllIn B (proposals D τ p.2) (D (σ 0) y p.1) := by
      apply (Measure.ae_prod_iff_ae_ae
        (p := fun p => AllIn B (proposals D τ p.2) y ∧
          AllIn B (proposals D τ p.2) (D (σ 0) y p.1))
        ((measurableSet_allIn hD hB τ measurable_const measurable_snd).inter
          (measurableSet_allIn hD hB τ (hd.comp measurable_fst) measurable_snd))).mpr
      filter_upwards [hs] with e he
      exact (ih τ y hy).and (ih τ _ he)
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) 0
    simpa only [proposals, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      AllIn, τ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
      Fin.removeNth_zero, Fin.tail_def] using hsplit.quasiMeasurePreserving.ae hp

end ParticleReview.RandomRank
