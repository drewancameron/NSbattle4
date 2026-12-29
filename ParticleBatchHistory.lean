module

public import ParticleBatchRow

/-! # Information before drawing the two seeds

Record all completed batch blocks and the next permutation. The remaining
two coordinates in the next block retain their independent product law. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} (M : Model d)

abbrev History (n k : ℕ) :=
  (Label (n+1) → Point d) × (Fin k → Event M n) × OrderCode (n+1)

def history (n k : ℕ) (ω : Noise M n) : History M n k :=
  (ω.1,fun j => ω.2 j.val,(ω.2 k).1)

abbrev pastLaw (n k : ℕ) : Measure (History M n k) :=
  (Measure.pi fun _ : Label (n+1) => M.toSamplerData.prior).prod
    ((Measure.pi fun _ : Fin k => eventLaw M n).prod (uniformFinite (OrderCode (n+1))))

theorem history_fresh_preserving (n k : ℕ) :
    MeasurePreserving (fun ω : Noise M n => (history M n k ω, (ω.2 k).2))
      (runLaw M n) ((pastLaw M n k).prod ((blockLaw M n).prod (blockLaw M n))) := by
  let μ := eventLaw M n
  let I := Measure.pi fun _ : Label (n+1) => M.toSamplerData.prior
  let P := Measure.pi fun _ : Fin k => μ
  let O := uniformFinite (OrderCode (n+1))
  let R := (blockLaw M n).prod (blockLaw M n)
  have hsplit : MeasurePreserving (fun w : ℕ → Event M n =>
      ((fun j : Fin k => w j.val), w k)) (Measure.infinitePi fun _ : ℕ => μ) (P.prod μ) := by
    have h := Measure.measurePreserving_swap.comp ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (k+1) => μ) (Fin.last k)).comp (prefix_preserving μ (k+1)))
    convert h using 1
    funext w
    change ((fun j : Fin k => w j.val), w k) =
      ((fun j : Fin k => w ((Fin.last k).succAbove j).val), w k)
    simp
  have hblocks := (MeasurePreserving.id I).prod hsplit
  have hgroup := (MeasurePreserving.id I).prod (measurePreserving_prodAssoc P O R).symm
  exact (measurePreserving_prodAssoc I (P.prod O) R).symm.comp (hgroup.comp hblocks)

variable {M} (S : RefreshSchedule M)

theorem live_congr_history (n k : ℕ) {ω ω' : Noise M n}
    (h0 : ω.1 = ω'.1) (h : ∀ j < k, ω.2 j = ω'.2 j) : live S n ω k = live S n ω' k := by
  induction k with
  | zero => exact h0
  | succ k ih => simp only [live, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k k.lt_succ_self]

def historyLive (n k : ℕ) (h : History M n k) :=
  live S n (h.1, fun j => if hj : j < k then h.2.1 ⟨j,hj⟩ else
    (h.2.2,(0,fun _ => (0,0)),(0,fun _ => (0,0)))) k

theorem measurable_historyLive (n k : ℕ) : Measurable (historyLive S n k) := by
  apply (measurable_live S n k).comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k <;> simp [hj] <;> fun_prop

theorem historyLive_eq (n k : ℕ) (ω : Noise M n) :
    historyLive S n k (history M n k ω) = live S n ω k := by
  unfold historyLive
  apply live_congr_history S n k
  · rfl
  intro j hj
  simp [history,hj]

theorem measurable_live_history (n k : ℕ) :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω => live S n ω k) := by
  simpa only [Function.comp_def, historyLive_eq] using
    (measurable_historyLive S n k).comp (comap_measurable (history M n k))

end ParticleReview.Batch
