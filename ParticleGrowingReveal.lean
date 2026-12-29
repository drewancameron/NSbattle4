module

public import ParticleGrowingHistory
public import Mathlib.Probability.Process.Filtration

/-! # Marginal and sequential histories for a width that varies with population

G2T.19 on the child clock. The sigma field before the first child of
batch j+1 includes its order. After its last child it also includes
the next order. All attempts belonging to one child form a single block. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d) (k : Width n)

def historyFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Noise M k)) where
  seq j := MeasurableSpace.comap (history M k j) inferInstance
  mono' := monotone_nat_of_le_succ fun j =>
    MeasurableSpace.comap_le_comap_of_eq_comp
      (fun p : History M k (j+1) =>
        (p.1, (fun a : Fin j => p.2.1 a.castSucc), (p.2.1 (Fin.last j)).1))
      (by fun_prop) rfl
  le' j := (history_fresh_preserving M k j).measurable.fst.comap_le

abbrev childSigma (j : ℕ) (i : Slot k) : MeasurableSpace (Noise M k) :=
  MeasurableSpace.comap (childHistory M k j i) inferInstance

theorem history_le_childSigma (j : ℕ) (i : Slot k) :
    historyFiltration M k j ≤ childSigma M k j i :=
  MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl

theorem childSigma_le_history_succ (j : ℕ) (i : Slot k) :
    childSigma M k j i ≤ historyFiltration M k (j+1) :=
  MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : History M k (j+1) =>
      ((p.1, (fun a : Fin j => p.2.1 a.castSucc), (p.2.1 (Fin.last j)).1),
        fun l : Fin i.val => (p.2.1 (Fin.last j)).2 ⟨l.val,l.isLt.trans i.isLt⟩))
    (by fun_prop) rfl

theorem childSigma_mono (j : ℕ) : Monotone (childSigma M k j) := by
  intro i l h
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : ChildHistory M k j l => (p.1, fun a : Fin i.val => p.2 ⟨a.val,a.isLt.trans_le h⟩))
    (by fun_prop) rfl

def batchIndex (q : ℕ) := q / (k.val+1)

def childSlot (q : ℕ) : Slot k := ⟨q % (k.val+1), Nat.mod_lt _ (by omega)⟩

def childIndex (j : ℕ) (i : Slot k) := j * (k.val+1) + i.val

theorem batchIndex_childIndex (j : ℕ) (i : Slot k) :
    batchIndex k (childIndex k j i) = j := by
  rw [batchIndex, childIndex, Nat.mul_comm j, Nat.mul_add_div (by omega : 0 < k.val+1),
    Nat.div_eq_of_lt i.isLt, Nat.add_zero]

theorem childSlot_childIndex (j : ℕ) (i : Slot k) :
    childSlot k (childIndex k j i) = i :=
  Fin.ext (Nat.mul_add_mod_of_lt i.isLt)

theorem childIndex_decompose (q : ℕ) :
    childIndex k (batchIndex k q) (childSlot k q) = q :=
  Nat.div_add_mod' _ _

abbrev childSeq (q : ℕ) := childSigma M k (batchIndex k q) (childSlot k q)

theorem childSeq_mono : Monotone (childSeq M k) := by
  intro q r h
  have hle : batchIndex k q ≤ batchIndex k r := Nat.div_le_div_right h
  rcases hle.eq_or_lt with he|hlt
  · unfold childSeq
    rw [he]
    have hp := childIndex_decompose k q
    have hr := childIndex_decompose k r
    rw [he] at hp
    unfold childIndex at hp hr
    exact childSigma_mono M k _ (show (childSlot k q).val ≤ (childSlot k r).val by omega)
  · exact (childSigma_le_history_succ M k _ _).trans
      (((historyFiltration M k).mono hlt).trans (history_le_childSigma M k _ _))

/-- The child filtration has one tick per child, for every admissible width. -/
def childFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Noise M k)) where
  seq := childSeq M k
  mono' := childSeq_mono M k
  le' _ := (childSigma_le_history_succ M k _ _).trans ((historyFiltration M k).le _)

theorem childFiltration_index (j : ℕ) (i : Slot k) :
    childFiltration M k (childIndex k j i) = childSigma M k j i := by
  change childSeq M k _ = _
  rw [childSeq, batchIndex_childIndex, childSlot_childIndex]

theorem childFiltration_first (j : ℕ) :
    childFiltration M k (j * (k.val+1)) = historyFiltration M k j := by
  change childFiltration M k (childIndex k j 0) = _
  rw [childFiltration_index]
  refine le_antisymm ?_ (history_le_childSigma M k _ _)
  refine MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : History M k j => ((p, fun l : Fin 0 => Fin.elim0 l) : ChildHistory M k j 0))
    (measurable_id.prodMk (Measurable.of_eval fun l => Fin.elim0 l)) ?_
  funext ω
  exact Prod.ext rfl (funext fun l => Fin.elim0 l)

theorem measurable_block_succ (j : ℕ) (i : Slot k) :
    Measurable[childFiltration M k (childIndex k j i + 1)]
      (fun ω : Noise M k => (ω.2 j).2 i) := by
  by_cases h : i.val + 1 < k.val + 1
  · let l : Slot k := ⟨i.val+1,h⟩
    rw [show childIndex k j i + 1 = childIndex k j l by simp [childIndex,l, Nat.add_assoc],
      childFiltration_index]
    exact (measurable_pi_apply (⟨i.val,Nat.lt_succ_self _⟩ : Fin l.val)).comp
      (comap_measurable (childHistory M k j l)).snd
  · rw [show childIndex k j i + 1 = (j+1) * (k.val+1) by
      unfold childIndex; rw [Nat.succ_mul]; omega, childFiltration_first]
    exact (measurable_pi_apply i).comp
      (((measurable_pi_apply (Fin.last j)).comp (comap_measurable (history M k (j+1))).snd.fst).snd)

end ParticleReview.Growing
