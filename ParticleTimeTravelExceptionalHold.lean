module

public import ParticleTimeTravelExceptionalBirth

/-! # The holding phase from a low-improvement best site

The reset and the following births are tested on the continued row.
A hit before the end of the construction already suffices. In the
constant cloud every surviving seed gives the same holding bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {α D δ : ℝ} {n j : ℕ}

private theorem travel_flat_step (hα : 2*α ≤ 1)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hl : ∀ ω ∈ A, timeTravelImprove M (live M.toSamplerData n ω j 0) ≤ 2*α)
    (k : ℕ) :
    (1-2*α)^M.T * (runLaw M.toSamplerData n).real (energyFlat M n j k A) ≤
      (runLaw M.toSamplerData n).real (energyFlat M n j (k+1) A) := by
  let S := M.toSamplerData
  let l := j+k
  let x (ω : Noise S n) := live S n ω j 0
  let B (ω : Noise S n) : Set (Point d) := {x ω}
  have hx : Measurable[completedFiltration S n l] x :=
    ((measurable_pi_apply (0 : Label n)).comp (Rare.live_completed S n j)).mono
      ((completedFiltration S n).mono (Nat.le_add_right j k)) le_rfl
  have hB : MeasurableSet[(completedFiltration S n l).prod inferInstance]
      {p : Noise S n × Point d | p.2 ∈ B p.1} := by
    let : MeasurableSpace (Noise S n) := completedFiltration S n l
    exact measurableSet_eq_fun measurable_snd (hx.comp measurable_fst)
  have hf := energyFlat_measurable M n j k hA
  refine (time_travel_birth M l B hB (completed_le_deletionSigma S n l _ hf) ?_).trans
    (measureReal_mono ?_)
  · refine ae_of_all _ fun ω hw => ?_
    have he (a : Label n) : live M.toSamplerData n ω l a = x ω := hw.2 k le_rfl a
    rw [le_div_iff₀ (by positivity)]
    unfold timeBirthSum
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (time_travel_kernel_stay M hα (hl ω hw.1)) (by positivity)
  rintro ω ⟨hw,hb⟩
  refine ⟨hw.1,?_⟩
  intro t ht a
  rcases Nat.lt_or_eq_of_le ht with ht|rfl
  · exact hw.2 t (Nat.le_of_lt_succ ht) a
  let v := victim S (live S n ω l) (ω.2 l).1
  change live S n ω (l+1) a = x ω
  by_cases ha : a = v
  · rw [ha,live,Function.update_self]
    exact hb
  rw [live,Function.update_of_ne ha]
  exact hw.2 k le_rfl a

private theorem travel_flat_hold (hα : 2*α ≤ 1)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hl : ∀ ω ∈ A, timeTravelImprove M (live M.toSamplerData n ω j 0) ≤ 2*α)
    (he : ∀ ω ∈ A, ∀ a, live M.toSamplerData n ω j a = live M.toSamplerData n ω j 0)
    (k : ℕ) :
    ((1-2*α)^M.T)^k * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (energyFlat M n j k A) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    exact measureReal_mono fun ω hw => ⟨hw,fun t ht => by rw [Nat.eq_zero_of_le_zero ht]; exact he ω hw⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (pow_nonneg (sub_nonneg.mpr hα) _)).trans
      (travel_flat_step M hα hA hl k)

/-- A low-improvement highest label permits the agreement construction
followed by a full holding interval at that exact site. -/
theorem time_travel_low_stop (hreset : EnergyReset M D) (hα : 2*α ≤ 1) (hδ : 0 < δ)
    {A : Set (Noise M.toSamplerData n)}
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hl : A ⊆ timeTravelLow M α n j) :
    (((1-2*α)^M.T)^(holdLength n δ) * (2*exp (-D*population n))) *
      (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤
        j+(n+2+(n+2))+holdLength n δ}) := by
  let S := M.toSamplerData
  let Q (i : Label n) := {ω : Noise S n | timeTravelImprove M (live S n ω j i) ≤ 2*α}
  have hQ (i : Label n) : MeasurableSet[completedFiltration S n j] (Q i) := by
    let : MeasurableSpace (Noise S n) := completedFiltration S n j
    exact measurableSet_le ((measurable_timeTravelImprove M).comp
      ((measurable_pi_apply i).comp (Rare.live_completed S n j))) measurable_const
  obtain ⟨i,B,hB,hp,hb⟩ := hreset n j A Q hA hQ (fun _ hw => hl hw)
  let J := j+(n+2+(n+2))
  have hlow (ω : Noise S n) (hw : ω ∈ B) :
      timeTravelImprove M (live S n ω J 0) ≤ 2*α := by
    rw [(hb ω hw).2.2 0]
    exact (hb ω hw).2.1
  have he (ω : Noise S n) (hw : ω ∈ B) (a : Label n) :
      live S n ω J a = live S n ω J 0 :=
    ((hb ω hw).2.2 a).trans ((hb ω hw).2.2 0).symm
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (pow_nonneg (pow_nonneg (sub_nonneg.mpr hα) _) _)).trans
    ((travel_flat_hold M hα hB hlow he (holdLength n δ)).trans (measureReal_mono ?_))
  exact fun ω hw => ⟨(hb ω hw.1).1,energyFlat_stop M n J hδ hw⟩

end ParticleReview.Shrinking
