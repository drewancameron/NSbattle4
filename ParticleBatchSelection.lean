module

public import RefreshRecords
public import ConditionalBirth

/-! # Two deletions with a single tie-breaking order

Delete the first minimum in permutation order. Enumerate all other labels in
that same order, so the next minimum uses the identity order on this list. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch

variable {d n : ℕ} (M : Model d) (X : Label (n+1) → Point d) (o : OrderCode (n+1))

def first := victim M.toSamplerData X o

def remaining (i : Label n) : Label (n+1) :=
  let σ := decodeOrder (n+1) o
  σ ((σ.symm (first M X o)).succAbove i)

def reduced (i : Label n) := X (remaining M X o i)

def orderId (n : ℕ) := (decodeOrder n).symm (Equiv.refl _)

@[simp] theorem decode_orderId (n : ℕ) : decodeOrder n (orderId n) = Equiv.refl _ :=
  (decodeOrder n).apply_symm_apply _

def index := victim M.toSamplerData (reduced M X o) (orderId n)

def second := remaining M X o (index M X o)

def survivor (j : Fin (n+1)) := remaining M X o ((index M X o).succAbove j)

def cut := M.mass (X (second M X o))

theorem remaining_injective : Function.Injective (remaining M X o) :=
  (decodeOrder (n+1) o).injective.comp Fin.succAbove_right_injective

theorem remaining_ne_first (i : Label n) : remaining M X o i ≠ first M X o :=
  fun h => Fin.succAbove_ne _ _ ((decodeOrder (n+1) o).eq_symm_apply.mpr h)

theorem second_ne_first : second M X o ≠ first M X o := remaining_ne_first M X o _

theorem survivor_ne_first (j : Fin (n+1)) : survivor M X o j ≠ first M X o :=
  remaining_ne_first M X o _

theorem survivor_ne_second (j : Fin (n+1)) : survivor M X o j ≠ second M X o :=
  fun h => Fin.succAbove_ne _ _ (remaining_injective M X o h)

theorem survivor_injective : Function.Injective (survivor M X o) :=
  (remaining_injective M X o).comp Fin.succAbove_right_injective

theorem mem_range_survivor (i : Label (n+1)) :
    i ∈ Set.range (survivor M X o) ↔ i ≠ first M X o ∧ i ≠ second M X o := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨survivor_ne_first M X o j,survivor_ne_second M X o j⟩
  rintro ⟨h₁,h₂⟩
  let σ := decodeOrder (n+1) o
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (σ.symm.injective.ne h₁)
  have he : remaining M X o j = i := congrArg σ hj |>.trans (σ.apply_symm_apply i)
  have hn : j ≠ index M X o := fun h => h₂ (he.symm.trans (congrArg (remaining M X o) h))
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hn
  exact ⟨k,(congrArg (remaining M X o) hk).trans he⟩

theorem cut_le_first : cut M X o ≤ M.mass (X (first M X o)) :=
  RefreshSchedule.mass_le_victim (M := M) X o _

theorem mass_survivor_le_cut (j : Fin (n+1)) : M.mass (X (survivor M X o j)) ≤ cut M X o :=
  RefreshSchedule.mass_le_victim (M := M) (reduced M X o) (orderId n) ((index M X o).succAbove j)

theorem measurable_first (n : ℕ) :
    Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) => first M p.1 p.2) :=
  measurable_victim M.toSamplerData (n+1)

theorem measurable_remaining (n : ℕ) :
    Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) => remaining M p.1 p.2) := by
  let f (p : OrderCode (n+1) × Label (n+1)) (i : Label n) :=
    let σ := decodeOrder (n+1) p.1
    σ ((σ.symm p.2).succAbove i)
  exact (Measurable.of_discrete (f := f)).comp (measurable_snd.prodMk (measurable_first M n))

theorem measurable_reduced (n : ℕ) :
    Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) => reduced M p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_from_prod_countable_left (f := fun p : (Label (n+1) → Point d) × Label (n+1) =>
    p.1 p.2) measurable_pi_apply).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_remaining M n)))

theorem measurable_second (n : ℕ) :
    Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) => second M p.1 p.2) := by
  have hi := (measurable_victim M.toSamplerData n).comp
    ((measurable_reduced M n).prodMk (measurable_const (a := orderId n)))
  exact (measurable_from_prod_countable_left (f := fun p : (Label n → Label (n+1)) × Label n =>
    p.1 p.2) measurable_pi_apply).comp ((measurable_remaining M n).prodMk hi)

theorem measurable_cut (n : ℕ) :
    Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) => cut M p.1 p.2) :=
  M.measurable_mass.comp ((measurable_from_prod_countable_left
    (f := fun p : (Label (n+1) → Point d) × Label (n+1) => p.1 p.2)
    measurable_pi_apply).comp (measurable_fst.prodMk (measurable_second M n)))

end ParticleReview.Batch
