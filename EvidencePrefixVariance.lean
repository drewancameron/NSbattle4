module

public import EvidenceRecordedStop
public import EvidenceRecordedBirthVariance
public import PopulationBalance
public import EvidenceProjection

/-! # Recovering empirical live variances from a single recorded prefix

Each initial position contributes once. Each completed event removes
the deleted value and adds the replacement value. The identities hold
with ties and repeated positions, for arbitrary prefix-dependent tests.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d n k j : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Mean through event j, using just the initial positions and event pairs.
Beyond the recorded prefix all further increments are zero. -/
def prefixLiveMean (p : EvidencePrefix d n k) (j : ℕ) (f : Point d → ℝ) : ℝ :=
  ((∑ i, f (p.1 i)) + ∑ i ∈ Finset.range j,
    if h : i < k then f (p.2.1 ⟨i,h⟩).2 - f (p.2.1 ⟨i,h⟩).1 else 0) / population n

def prefixLiveVariance (p : EvidencePrefix d n k) (j : ℕ) (f : Point d → ℝ) : ℝ :=
  testCov (prefixLiveMean p j) f f

theorem prefixLiveMean_eq (D : SamplerData d) (ω : Noise D n) (hj : j ≤ k)
    (f : Point d → ℝ) :
    prefixLiveMean (recordedEvidencePrefix D n k ω) j f = liveMean D n ω j f := by
  have he : (∑ i ∈ Finset.range j,
      if h : i < k then f ((recordedEvidencePrefix D n k ω).2.1 ⟨i,h⟩).2 -
        f ((recordedEvidencePrefix D n k ω).2.1 ⟨i,h⟩).1 else 0) =
      ∑ i ∈ Finset.range j, (f (birth D n ω (i+1)) - f (deleted D n ω (i+1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]
    rfl
  rw [prefixLiveMean, he, Finset.sum_sub_distrib, ← add_sub_assoc,
    show (recordedEvidencePrefix D n k ω).1 = ω.1 from rfl, ← liveSum_add_deletedSum,
    add_sub_cancel_right]
  rfl

theorem prefixLiveVariance_eq (D : SamplerData d) (ω : Noise D n) (hj : j ≤ k)
    (f : Point d → ℝ) :
    prefixLiveVariance (recordedEvidencePrefix D n k ω) j f =
      testCov (liveMean D n ω j) f f := by
  simp only [prefixLiveVariance, testCov, prefixLiveMean_eq D ω hj]

theorem prefixLiveVariance_eq_recorded (M : Model d) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : completed n s ≤ k) (f : Point d → ℝ) :
    prefixLiveVariance (recordedEvidencePrefix M.toSamplerData n k ω) (completed n s) f =
      recordedLiveVariance M n ω s f :=
  prefixLiveVariance_eq M.toSamplerData ω hs f

theorem measurable_prefixLiveMean {p : Ω → EvidencePrefix d n k} {j : Ω → ℕ}
    {f : Ω → Point d → ℝ} (hp : Measurable p) (hj : Measurable j)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z => prefixLiveMean (p z) (j z) (f z)) := by
  have hm : Measurable (fun q : Ω × ℕ => prefixLiveMean (p q.1) q.2 (f q.1)) := by
    apply measurable_from_prod_countable_left
    intro l
    unfold prefixLiveMean
    apply Measurable.div_const
    apply Measurable.add
    · exact Finset.measurable_fun_sum _ fun i _ =>
        hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hp.fst))
    · dsimp only
      apply Finset.measurable_fun_sum
      intro i _
      by_cases h : i < k
      · simp only [dite_eq_left h]
        have he := (measurable_pi_apply (⟨i,h⟩ : Fin k)).comp hp.snd.fst
        exact (hf.comp (measurable_id.prodMk he.snd)).sub
          (hf.comp (measurable_id.prodMk he.fst))
      · simp only [dite_eq_right h]
        exact measurable_const
  exact hm.comp (measurable_id.prodMk hj)

theorem measurable_prefixLiveVariance {p : Ω → EvidencePrefix d n k} {j : Ω → ℕ}
    {f : Ω → Point d → ℝ} (hp : Measurable p) (hj : Measurable j)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z => prefixLiveVariance (p z) (j z) (f z)) := by
  have h := measurable_prefixLiveMean hp hj hf
  exact (measurable_prefixLiveMean hp hj (f := fun z x => f z x * f z x)
    (hf.mul hf)).sub (h.mul h)

/-- Initial variance plus integrated live variances through the last
available event. The fitted response may use the entire prefix. -/
def prefixEvidenceVariance (F : EvidencePrefix d n k → ℝ → Point d → ℝ)
    (p : EvidencePrefix d n k) : ℝ :=
  prefixLiveVariance p 0 (F p 0) +
    ∫ s in Ioo 0 ((k : ℝ)/population n), prefixLiveVariance p (completed n s) (F p s)

private theorem measurable_prefixInitial {F : EvidencePrefix d n k → ℝ → Point d → ℝ}
    (hF : Measurable (fun q : (EvidencePrefix d n k × ℝ) × Point d =>
      F q.1.1 q.1.2 q.2)) :
    Measurable (fun p => prefixLiveVariance p 0 (F p 0)) := by
  have hf0 : Measurable (Function.uncurry (fun p => F p 0)) := by
    convert hF.comp (show Measurable
      (fun z : EvidencePrefix d n k × Point d => ((z.1,(0:ℝ)),z.2)) from
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd) using 1
    funext z
    rfl
  exact
    measurable_prefixLiveVariance (f := fun p => F p 0) measurable_id measurable_const hf0

private theorem measurable_prefixIntegrand {F : EvidencePrefix d n k → ℝ → Point d → ℝ}
    (hF : Measurable (fun q : (EvidencePrefix d n k × ℝ) × Point d =>
      F q.1.1 q.1.2 q.2)) :
    Measurable (fun q : EvidencePrefix d n k × ℝ =>
      prefixLiveVariance q.1 (completed n q.2) (F q.1 q.2)) := by
  have hj : Measurable (fun q : EvidencePrefix d n k × ℝ => completed n q.2) :=
    (measurable_const.mul measurable_snd).nat_floor
  have hf : Measurable (Function.uncurry (fun q : EvidencePrefix d n k × ℝ => F q.1 q.2)) := by
    convert hF using 1
    funext q
    rfl
  exact measurable_prefixLiveVariance measurable_fst hj hf

theorem measurable_prefixEvidenceVariance {F : EvidencePrefix d n k → ℝ → Point d → ℝ}
    (hF : Measurable (fun q : (EvidencePrefix d n k × ℝ) × Point d =>
      F q.1.1 q.1.2 q.2)) :
    Measurable (prefixEvidenceVariance F) := by
  let H := (k:ℝ)/population n
  have : IsFiniteMeasure (volume.restrict (Ioo 0 H)) := ⟨by simp [Real.volume_Ioo]⟩
  have hi := measurable_prefixIntegrand hF
  have h0 := measurable_prefixInitial hF
  convert h0.add (hi.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 H))).measurable using 1
  funext p
  rfl

/-- Pathwise agreement, before imposing any regularity, independence or
accuracy hypothesis on the fitted response. -/
theorem prefixEvidenceVariance_eq (M : Model d) (ω : Noise M.toSamplerData n)
    (F : EvidencePrefix d n k → ℝ → Point d → ℝ) :
    let p := recordedEvidencePrefix M.toSamplerData n k ω
    prefixEvidenceVariance F p = recordedLiveVariance M n ω 0 (F p 0) +
      recordedBirthVariance M n ω ((k : ℝ)/population n) (F p) := by
  intro p
  have hz : completed n 0 = 0 := by simp [completed]
  unfold prefixEvidenceVariance recordedBirthVariance
  congr 1
  · simpa only [hz] using prefixLiveVariance_eq_recorded M ω
      (show completed n 0 ≤ k by simp [hz]) (F p 0)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have h : completed n s ≤ completed n ((k:ℝ)/population n) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le (by unfold population; positivity))
    rw [completed_grid] at h
    exact prefixLiveVariance_eq_recorded M ω h (F p s)

end NestedSampling
