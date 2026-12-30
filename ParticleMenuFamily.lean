module

public import ParticleScheduledRule
public import ParticleAdaptiveOrbit

/-! # A finite menu of reversible schedules as a walk family

An adaptive rule which always selects from a fixed finite list of prior-reversible
ordered schedules satisfies the two structural inputs of the G3 and G4 estimates.
The selection may depend on the whole cloud and the fresh order.

The net codes each menu entry by a vertex of the binary cube of dimension the
menu size. At every resolution j ≥ 1 the code is exact. At resolution zero the
cube has one vertex, and the uniform bound two for the difference of two strict
products of a unit test is used instead. The envelope is the sum of the ordered
positive products I + R over the menu, so its constant is the menu size times
2 ^ T. It is valid at every seed, every strict mass and on every horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Menu
variable {d : ℕ} {M : Model d} {ι : Type} [Fintype ι] [Nonempty ι]

/-- The vertex with a single top coordinate, at the position of the entry. -/
def code (j : ℕ) (i : ι) : Fin (Fintype.card ι) → Fin (j+1) :=
  fun r => if r = Fintype.equivFin ι i then Fin.last j else 0

omit [Nonempty ι] in
/-- Above resolution zero the top value differs from zero, so the code is exact. -/
theorem code_injective {j : ℕ} (hj : j ≠ 0) : Function.Injective (code (ι := ι) j) := by
  intro p q h
  by_contra hne
  have h' := congrFun h (Fintype.equivFin ι p)
  exact hj (by simpa [code,hne,Fin.ext_iff] using h')

/-- Every grid point decodes to some entry. Points outside the image of the
code receive an arbitrary entry. -/
def decode (j : ℕ) (c : Fin (Fintype.card ι) → Fin (j+1)) : ι :=
  open Classical in if h : ∃ i : ι, code j i = c then h.choose else Classical.arbitrary ι

theorem decode_code {j : ℕ} (hj : j ≠ 0) (i : ι) : decode j (code j i) = i := by
  have h : ∃ p : ι, code j p = code j i := ⟨i,rfl⟩
  rw [decode,dite_eq_left h]
  exact code_injective hj h.choose_spec

variable (S : ι → RefreshSchedule M) (hS : ∀ i, (S i).Reversible)

/-- The menu itself is the parameter set. No regularity in the parameter is used. -/
def family : WalkFamily M ι where
  schedule := S
  reversible := hS
  rank := Fintype.card ι
  K := 2
  K_nonneg := by norm_num
  net := decode
  approx := by
    intro j p
    refine ⟨code j p,fun a f _ hb x => ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · have h1 := abs_refreshProduct_le M (S p).moves (S p).markov_moves a hb x
      have h2 := abs_refreshProduct_le M (S (decode 0 (code 0 p))).moves
        (S (decode 0 (code 0 p))).markov_moves a hb x
      simp only [Nat.cast_zero,zero_add,div_one,Real.sqrt_one,mul_one]
      exact (abs_sub _ _).trans (by linarith)
    · rw [decode_code hj,sub_self,abs_zero]
      positivity

@[simp] theorem family_schedule : (family S hS).schedule = S := rfl

@[simp] theorem family_rank : (family S hS).rank = Fintype.card ι := rfl

@[simp] theorem family_K : (family S hS).K = 2 := rfl

variable (A : AdaptiveRule M) (h : ∀ n k X o, ∃ i, A.select n k X o = S i) (H : ℝ)

include h in
/-- The witness is the menu entry chosen before the birth. -/
theorem selects : A.Selects (family S hS) H := fun _ X o => h _ _ X o

/-- The sum over the menu of the positive ordered products dominates every
selected strict product, whichever entry the cloud and order select. -/
def envelope : A.Envelope H where
  L := Fintype.card ι * 2 ^ M.T
  one_le := by
    have h1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have h2 : (1:ℝ) ≤ 2 ^ M.T := one_le_pow₀ (by norm_num)
    nlinarith
  op f x := ∑ i, refreshEnvelope (S i).moves f x
  properties := by
    intro f B hf hn hb
    have hp (i : ι) : Measurable (refreshEnvelope (S i).moves f) ∧
        0 ≤ refreshEnvelope (S i).moves f ∧
        ∀ x, |refreshEnvelope (S i).moves f x| ≤ 2 ^ M.T * B := by
      simpa only [RefreshSchedule.length_moves] using
        refreshEnvelope_properties (S i).moves (S i).markov_moves hf hn hb
    have hi (i : ι) : (∫ x, refreshEnvelope (S i).moves f x ∂M.prior) =
        2 ^ M.T * ∫ x, f x ∂M.prior := by
      simpa only [RefreshSchedule.length_moves] using
        integral_refreshEnvelope M (S i).moves (S i).markov_moves
          ((S i).invariant_moves (hS i)) hf hn hb
    refine ⟨Finset.measurable_sum _ fun i _ => (hp i).1,
      fun x => Finset.sum_nonneg fun i _ => (hp i).2.1 x,fun x => ?_,?_⟩
    · calc
        |∑ i, refreshEnvelope (S i).moves f x| ≤ ∑ i, |refreshEnvelope (S i).moves f x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, 2 ^ M.T * B := Finset.sum_le_sum fun i _ => (hp i).2.2 x
        _ = Fintype.card ι * 2 ^ M.T * B := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    · rw [integral_finsetSum _ fun i _ => Integrable.of_bound (hp i).1.aestronglyMeasurable _
        (ae_of_all _ (hp i).2.2)]
      simp only [hi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact (mul_assoc _ _ _).ge
  dominates := by
    intro n k _ X o q f B hf hn hb
    obtain ⟨i,hi⟩ := h n k X o
    rw [hi]
    intro x
    exact ((refreshProduct_le_envelope M (S i).moves (S i).markov_moves q hf hn hb).2 x).trans
      (Finset.single_le_sum (f := fun i => refreshEnvelope (S i).moves f x)
        (fun i _ => (refreshEnvelope_properties (S i).moves (S i).markov_moves hf hn hb).2.1 x)
        (Finset.mem_univ i))

@[simp] theorem envelope_L : (envelope S hS A h H).L = Fintype.card ι * 2 ^ M.T := rfl

theorem envelope_op (f : Point d → ℝ) (x : Point d) :
    (envelope S hS A h H).op f x = ∑ i, refreshEnvelope (S i).moves f x := rfl

/-- Both inputs for any predictable rule choosing from the menu, on every horizon. -/
theorem inputs (S : ι → RefreshSchedule M) (hS : ∀ i, (S i).Reversible) (A : AdaptiveRule M)
    (h : ∀ n k X o, ∃ i, A.select n k X o = S i) (H : ℝ) :
    ∃ _ : A.Envelope H, A.Selects (family S hS) H :=
  ⟨envelope S hS A h H,selects S hS A h H⟩

end ParticleReview.Menu
