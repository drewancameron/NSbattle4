module

public import RankPresentation

/-! # Physical nested sampling on a space of likelihood ranks

The same permutation selects the first minimizing label before and after
encoding. The independent survivor index and the ordered attempts therefore
generate the encoded row, including at ties and on rejected proposals.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RankPresentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

/-- The least permutation index among all minimizers of the target likelihood. -/
def victim (X : Label n → E) (o : OrderCode n) : Label n := by
  classical
  let σ := decodeOrder n o
  let f := fun i => P.likelihood (X (σ i))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun i => f i = a)
  have h : ties.Nonempty := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  exact σ (ties.min' h)

private theorem at_min_iff (f : Label n → ℝ) (i : Label n) :
    f i = Finset.univ.inf' Finset.univ_nonempty f ↔ ∀ j, f i ≤ f j := by
  constructor
  · intro h j
    exact h.trans_le (Finset.inf'_le f (Finset.mem_univ j))
  · intro h
    exact le_antisymm (Finset.le_inf' _ _ fun j _ => h j) (Finset.inf'_le f (Finset.mem_univ i))

/-- The entire set of minimizing permutation indices is unchanged even when
the encoding identifies distinct positions. -/
theorem victim_encode (X : Label n → Point d) (o : OrderCode n) :
    P.victim (P.encode ∘ X) o = NestedSampling.victim M.toSamplerData X o := by
  have hmin {A B : Finset (Label n)} {hA : A.Nonempty} {hB : B.Nonempty}
      (h : A = B) : A.min' hA = B.min' hB := by subst B; rfl
  have hle (x y : Point d) :
      P.likelihood (P.encode x) ≤ P.likelihood (P.encode y) ↔
        M.toSamplerData.likelihood x ≤ M.toSamplerData.likelihood y := by
    rw [← not_lt, ← not_lt, P.order]
    exact not_congr (M.likelihood_lt_iff_mass_lt y x).symm
  unfold victim NestedSampling.victim
  apply congrArg (decodeOrder n o)
  apply hmin
  ext i
  simp only [Finset.mem_filter, Function.comp_apply]
  rw [at_min_iff (fun j => P.likelihood (P.encode (X (decodeOrder n o j)))) i,
    at_min_iff (fun j => M.toSamplerData.likelihood (X (decodeOrder n o j))) i]
  simp only [hle]

/-- The likelihood test is strict even when the seed is on the deleted level. -/
def step (i : Fin M.T) (level : ℝ) (x : E) (e : Point d × ℝ) : E :=
  let y := P.draw i x e
  if level < P.likelihood y then y else x

/-- The next attempt uses the current position, also after a rejection. -/
def walk (level : ℝ) (x : E) (steps : Fin M.T → Point d × ℝ) : E :=
  (List.finRange M.T).foldl (fun z i => P.step i level z (steps i)) x

def eventBirth (X : Label n → E) (e : EventNoise M.toSamplerData n) (i : Label n) : E :=
  P.walk (P.likelihood (X i)) (X (i.succAbove e.2.1)) e.2.2

theorem step_encode (i : Fin M.T) (z x : Point d) (e : Point d × ℝ) :
    P.step i (P.likelihood (P.encode z)) (P.encode x) e = P.encode (S.step i (M.mass z) x e) := by
  simp only [step, RefreshSchedule.step, P.intertwine, P.order, apply_ite P.encode]

theorem walk_encode (z x : Point d) (steps : Fin M.T → Point d × ℝ) :
    P.walk (P.likelihood (P.encode z)) (P.encode x) steps = P.encode (S.walk (M.mass z) x steps) := by
  unfold walk RefreshSchedule.walk
  induction List.finRange M.T generalizing x with
  | nil => rfl
  | cons i js ih => simp only [List.foldl_cons, P.step_encode, ih]

theorem eventBirth_encode (X : Label n → Point d) (e : EventNoise M.toSamplerData n) (i : Label n) :
    P.eventBirth (P.encode ∘ X) e i = P.encode (S.eventBirth X e i) :=
  P.walk_encode _ _ _

theorem live_zero (n : ℕ) (ω : Noise M.toSamplerData n) :
    P.live n ω 0 = P.encode ∘ ω.1 := rfl

/-- The fresh event block numbered k supplies birth k+1. -/
theorem birth_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    P.birth n ω (k+1) =
      P.eventBirth (P.live n ω k) (ω.2 k) (P.victim (P.live n ω k) (ω.2 k).1) := by
  simp only [live, P.victim_encode, P.eventBirth_encode]
  rfl

theorem live_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    P.live n ω (k+1) = Function.update (P.live n ω k)
      (P.victim (P.live n ω k) (ω.2 k).1) (P.birth n ω (k+1)) := by
  rw [P.birth_succ]
  simp only [live, P.victim_encode, P.eventBirth_encode, RefreshSchedule.live, Function.comp_update]

theorem measurable_live (n k : ℕ) : Measurable (fun ω => P.live n ω k) :=
  Measurable.of_eval fun i => P.measurable_encode.comp
    ((measurable_pi_apply i).comp (S.measurable_live n k))

theorem measurable_birth (n j : ℕ) : Measurable (fun ω => P.birth n ω j) :=
  P.measurable_encode.comp (S.measurable_birth n j)

/-- The target initial cloud is iid and independent of all original event blocks. -/
theorem measurePreserving_encode_runLaw (n : ℕ) :
    MeasurePreserving (fun ω : Noise M.toSamplerData n => (P.encode ∘ ω.1, ω.2))
      (runLaw M.toSamplerData n)
      ((Measure.pi fun _ : Label n => P.prior).prod
        (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)) := by
  have h : MeasurePreserving (fun X : Label n → Point d => P.encode ∘ X)
      (Measure.pi fun _ => M.prior) (Measure.pi fun _ => P.prior) := by
    refine ⟨Measurable.of_eval fun i => P.measurable_encode.comp (measurable_pi_apply i), ?_⟩
    exact Measure.pi_map_pi (μ := fun _ : Label n => M.prior) (f := fun _ => P.encode)
      (fun _ => P.measurable_encode.aemeasurable)
  exact h.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n))

end NestedSampling.RankPresentation
