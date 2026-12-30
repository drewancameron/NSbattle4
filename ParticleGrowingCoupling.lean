module

public import ParticleSlicePotential
public import ParticleSliceEscape
public import ParticleSliceRare

/-! # Coupling two direct birth rules on a finite horizon

Use one stream of orders, parent slots and birth noise. Charge a departure
from the good set of cuts and seeds once, on the reference path alone.
On the good set, bound the chance of different outputs only at the actual
parent. The fresh event law makes this valid for adaptively selected cuts.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Growing
open Menu Pool Location

variable {X Ω : Type} {n : ℕ}

/-- The input read by the birth rule, before using the fresh birth noise. -/
def input (z : X → ℝ) (X₀ : Label n → X) (o : OrderCode n) (i : Fin (n+1)) : ℝ × X :=
  (cut z X₀ o, X₀ ((victimRank z X₀ o).succAbove i))

def outside (z : X → ℝ) (S : Set (ℝ × X)) (n l : ℕ) : Set (History X n) :=
  {P | ∃ k < l, input z (P k).1 (P k).2.1 (P k).2.2 ∉ S}

private def conflict (z : X → ℝ) (F G : ℝ → X → Ω → X) (S : Set (ℝ × X))
    (n k : ℕ) : Set (Slice.Past X n k × DirectEvent Ω n) :=
  {t | let u := input z t.1.2 t.2.1 t.2.2.1
       u ∈ S ∧ F u.1 u.2 t.2.2.2 ≠ G u.1 u.2 t.2.2.2}

variable {z : X → ℝ} {F G : ℝ → X → Ω → X} {S : Set (ℝ × X)} {p : ℝ}

private theorem through_of_no_conflict (ζ : DirectNoise X Ω n) (l : ℕ)
    (ho : directHistory z F n ζ ∉ outside z S n l)
    (hc : ∀ k < l, (Slice.past z F k ζ,ζ.2 k) ∉ conflict z F G S n k) :
    Slice.Through (directHistory z F n ζ) (directHistory z G n ζ) l := by
  have hs (k : ℕ) (hk : k ≤ l) : pathState (directUpdate z F) ζ k =
      pathState (directUpdate z G) ζ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let Y := pathState (directUpdate z F) ζ k
      let u := input z Y (ζ.2 k).1 (ζ.2 k).2.1
      have hu : u ∈ S := by_contra fun h => ho ⟨k,hk,h⟩
      have he : F u.1 u.2 (ζ.2 k).2.2 = G u.1 u.2 (ζ.2 k).2.2 :=
        by_contra fun h => hc k hk ⟨hu,h⟩
      rw [pathState,pathState,← ih (Nat.le_of_succ_le hk)]
      exact congrArg (Function.update Y (victimRank z Y (ζ.2 k).1)) he
  intro k hk
  change (pathState (directUpdate z F) ζ k,(ζ.2 k).1,(ζ.2 k).2.1) =
    (pathState (directUpdate z G) ζ k,(ζ.2 k).1,(ζ.2 k).2.1)
  rw [hs k hk]

private theorem prod_le {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) [IsProbabilityMeasure α] (β : Measure B) [IsProbabilityMeasure β]
    {T : Set (A × B)} (hT : MeasurableSet T) (hp : 0 ≤ p)
    (h : ∀ a, β.real (Prod.mk a ⁻¹' T) ≤ p) : (α.prod β).real T ≤ p := by
  apply ENNReal.toReal_le_of_le_ofReal hp
  rw [Measure.prod_apply hT]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal p) fun a =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp).mpr (h a)).trans ?_
  simp

variable [MeasurableSpace X] [MeasurableSpace Ω]

theorem measurable_input (hz : Measurable z) (n : ℕ) :
    Measurable (fun t : (Label n → X) × OrderCode n × Fin (n+1) =>
      input z t.1 t.2.1 t.2.2) := by
  have hv : Measurable (fun t : (Label n → X) × OrderCode n × Fin (n+1) =>
      victimRank z t.1 t.2.1) :=
    (measurable_victimRank hz n).comp (measurable_fst.prodMk measurable_snd.fst)
  have hi := (Measurable.of_discrete (f := fun q : Label n × Fin (n+1) =>
    q.1.succAbove q.2)).comp (hv.prodMk measurable_snd.snd)
  exact ((measurable_cut hz n).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (Mix.measurable_select measurable_fst hi)

theorem measurableSet_outside (hz : Measurable z) (hS : MeasurableSet S) (n l : ℕ) :
    MeasurableSet (outside z S n l) := by
  rw [outside,ofPred_exists]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    (((measurable_input hz n).comp (measurable_pi_apply k)) hS).compl

variable [MeasurableEq X]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem conflict_le (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × X × Ω => G t.1 t.2.1 t.2.2))
    (n k : ℕ) (hS : MeasurableSet S) (hp : 0 ≤ p)
    (hstep : ∀ a x, (a,x) ∈ S → μ.real {ω | F a x ω ≠ G a x ω} ≤ p) :
    (directLaw π μ n).real {ζ | (Slice.past z F k ζ,ζ.2 k) ∈ conflict z F G S n k} ≤ p := by
  let P := Slice.past z F (n := n) k
  have hm : MeasurableSet (conflict z F G S n k) := by
    have hu : Measurable (fun t : Slice.Past X n k × DirectEvent Ω n =>
        input z t.1.2 t.2.1 t.2.2.1) :=
      (measurable_input hz n).comp (measurable_fst.snd.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.fst))
    have ht := hu.fst.prodMk (hu.snd.prodMk measurable_snd.snd.snd)
    exact (hu hS).inter (measurableSet_eq_fun (hF.comp ht) (hG.comp ht)).compl
  have hP : Measurable P := Slice.measurable_past hz hF n k
  have hmap : Measurable (fun ζ : DirectNoise X Ω n => (Slice.past z F k ζ,ζ.2 k)) :=
    hP.prodMk measurable_snd.eval
  change (directLaw π μ n).real ((fun ζ => (Slice.past z F k ζ,ζ.2 k)) ⁻¹'
    conflict z F G S n k) ≤ p
  unfold Measure.real
  rw [← Measure.map_apply hmap hm, Slice.past_fresh π μ hz hF n k]
  have : IsProbabilityMeasure ((directLaw π μ n).map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  refine prod_le ((directLaw π μ n).map P) (directEventLaw μ n) hm hp fun b => ?_
  have hb := hm.preimage (measurable_prodMk_left (x := b))
  refine prod_le _ _ hb hp fun o => ?_
  refine prod_le _ _ (hb.preimage (measurable_prodMk_left (x := o))) hp fun i => ?_
  let u := input z b.2 o i
  change μ.real {ω | u ∈ S ∧ F u.1 u.2 ω ≠ G u.1 u.2 ω} ≤ p
  by_cases hu : u ∈ S
  · exact (measureReal_mono fun _ h => h.2).trans (hstep u.1 u.2 hu)
  simp [hu,hp]

/-- Local comparison on any measurable set of cuts and seeds. The first
term involves only the reference history and the selected parent slots. -/
theorem disagreement_local (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × X × Ω => G t.1 t.2.1 t.2.2))
    (n l : ℕ) (hS : MeasurableSet S) (hp : 0 ≤ p)
    (hstep : ∀ a x, (a,x) ∈ S → μ.real {ω | F a x ω ≠ G a x ω} ≤ p) :
    (directLaw π μ n).real {ζ | ¬ Slice.Through (directHistory z F n ζ)
      (directHistory z G n ζ) l} ≤
    (directLaw π μ n).real (directHistory z F n ⁻¹' outside z S n l) + l * p := by
  let B := fun k : ℕ => {ζ : DirectNoise X Ω n |
    (Slice.past z F k ζ,ζ.2 k) ∈ conflict z F G S n k}
  have hb : (directLaw π μ n).real (⋃ k ∈ Finset.range l, B k) ≤ l * p := by
    refine (measureReal_biUnion_finset_le (Finset.range l) B).trans ?_
    exact (Finset.sum_le_sum fun k _ => conflict_le π μ hz hF hG n k hS hp hstep).trans_eq
      (by simp)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hb))
  intro ζ h
  by_contra hn
  exact h (through_of_no_conflict ζ l (S := S) (fun e => hn (.inl e))
    (fun k hk e => hn (.inr (mem_biUnion (Finset.mem_range.mpr hk) e))))

/-- Each of the first ⌊NH⌋ events costs at most p before escape. -/
theorem disagreement_le (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hG : Measurable (fun t : ℝ × X × Ω => G t.1 t.2.1 t.2.2))
    (n : ℕ) (H : ℝ) {c p : ℝ} (hp : 0 ≤ p)
    (hstep : ∀ a, c ≤ a → a ≤ 1 → ∀ x, μ.real {ω | F a x ω ≠ G a x ω} ≤ p) :
    (directLaw π μ n).real {ζ | ¬ Slice.Through (directHistory z F n ζ)
      (directHistory z G n ζ) (completed n H)} ≤
    (directLaw π μ n).real (directHistory z F n ⁻¹' Slice.escape z c H n) +
      completed n H * p := by
  refine (disagreement_local π μ hz hF hG n (completed n H)
    (measurable_fst (β := X) (measurableSet_Icc (a := c) (b := 1))) hp
    (fun a x h => hstep a h.1 h.2 x)).trans (add_le_add (measureReal_mono ?_) le_rfl)
  rintro ζ ⟨k,hk,h⟩
  refine ⟨k,hk.le,?_⟩
  by_contra! he
  exact h he

end ParticleReview.Growing
