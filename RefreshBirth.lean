module

public import RefreshRows
import all ConditionalBirth

/-! # Conditional birth law for ordered schedules

G2T.3 and G2T.5. Given the initial positions, k completed events and the
permutation of event k+1, the unrevealed inputs have the original product law.
The conditional average counts all surviving labels, including ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RefreshSchedule
open ProofPlan
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem live_congr_history (n k : ℕ) {ω ω' : Noise M.toSamplerData n}
    (h0 : ω.1 = ω'.1) (h : ∀ j < k, ω.2 j = ω'.2 j) : S.live n ω k = S.live n ω' k := by
  induction k with
  | zero => exact h0
  | succ k ih => simp only [live, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k k.lt_succ_self]

/-- Any completion beyond the k revealed event blocks gives this cloud. -/
private def historyLive (n k : ℕ) (h : DeletionHistory M.toSamplerData n k) :=
  S.live n (h.1, fun j => if hj : j < k then h.2.1 ⟨j, hj⟩ else (h.2.2, 0, fun _ => (0, 0))) k

private theorem measurable_historyLive (n k : ℕ) :
    Measurable (S.historyLive n k) := by
  apply (S.measurable_live n k).comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k <;> simp [hj] <;> fun_prop

private theorem historyLive_eq (n k : ℕ) (ω : Noise M.toSamplerData n) :
    S.historyLive n k (deletionHistory M.toSamplerData n k ω) = S.live n ω k := by
  unfold historyLive
  apply S.live_congr_history n k
  · rfl
  intro j hj
  simp [deletionHistory, hj]

theorem measurable_live_deletionHistory (n k : ℕ) :
    Measurable[MeasurableSpace.comap (deletionHistory M.toSamplerData n k) inferInstance]
      (fun ω => S.live n ω k) := by
  simpa only [Function.comp_def, historyLive_eq] using
    (S.measurable_historyLive n k).comp (comap_measurable (deletionHistory M.toSamplerData n k))

theorem measurable_deleted_deletionHistory (n k : ℕ) :
    Measurable[MeasurableSpace.comap (deletionHistory M.toSamplerData n k) inferInstance]
      (fun ω => S.deleted n ω (k+1)) := by
  let D := M.toSamplerData
  have hX := S.measurable_historyLive n k
  have hd := measurable_select hX ((measurable_victim D n).comp (hX.prodMk measurable_snd.snd))
  convert hd.comp (comap_measurable (deletionHistory D n k)) using 1
  funext ω
  change _ = S.historyLive n k (deletionHistory D n k ω)
    (victim D (S.historyLive n k (deletionHistory D n k ω)) (ω.2 k).1)
  rw [S.historyLive_eq]
  rfl

private def birthFromHistory (n k : ℕ)
    (z : DeletionHistory M.toSamplerData n k × Fresh M.toSamplerData n) : Point d :=
  let X := S.historyLive n k z.1
  S.eventBirth X (z.1.2.2, z.2) (victim M.toSamplerData X z.1.2.2)

private theorem measurable_birthFromHistory (n k : ℕ) :
    Measurable (S.birthFromHistory n k) := by
  let D := M.toSamplerData
  have hX : Measurable (fun z : DeletionHistory D n k × Fresh D n => S.historyLive n k z.1) :=
    (S.measurable_historyLive n k).comp measurable_fst
  exact S.measurable_eventBirth hX (measurable_fst.snd.snd.prodMk measurable_snd)
    ((measurable_victim D n).comp (hX.prodMk measurable_fst.snd.snd))

private theorem integral_birthFromHistory (n k : ℕ)
    (h : DeletionHistory M.toSamplerData n k) (f : Point d → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ v, f (S.birthFromHistory n k (h, v)) ∂freshLaw M.toSamplerData n) =
      survivorRefreshMean M S.moves (S.historyLive n k h) h.2.2 f := by
  have hm : Measurable (fun v => f (S.birthFromHistory n k (h, v))) :=
    (hf.comp (S.measurable_birthFromHistory n k)).comp measurable_prodMk_left
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun v => hb _)), integral_uniform_seed]
  let X := S.historyLive n k h
  let i := victim M.toSamplerData X h.2.2
  unfold survivorRefreshMean
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    S.integral_walk (M.mass (X i)) (X (i.succAbove j)) f hf hb

/-- G2T.5 tested against any bounded Borel function of the deletion history. -/
theorem borelBirthLaw (n k : ℕ) (f : Point d → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let D := M.toSamplerData
    let past := deletionHistory D n k
    let avg := fun ω => survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
    Measurable[MeasurableSpace.comap past inferInstance] avg ∧
    Integrable (fun ω => f (S.birth n ω (k+1))) (runLaw D n) ∧
    Integrable avg (runLaw D n) ∧
    ∀ g : DeletionHistory D n k → ℝ, Measurable g → (∃ B : ℝ, ∀ h, |g h| ≤ B) →
      (∫ ω, g (past ω) * f (S.birth n ω (k+1)) ∂runLaw D n) =
        ∫ ω, g (past ω) * avg ω ∂runLaw D n := by
  intro D past pred
  obtain ⟨C,hC⟩ := hb
  let split := fun ω : Noise D n => (past ω, (ω.2 k).2)
  let payoff := f ∘ S.birthFromHistory n k
  let avg := fun h : DeletionHistory D n k => ∫ v, payoff (h,v) ∂freshLaw D n
  have hp := history_fresh_preserving D n k
  have hh := (measurePreserving_fst (μ := pastLaw D n k) (ν := freshLaw D n)).comp hp
  have hm : Measurable payoff := hf.comp (S.measurable_birthFromHistory n k)
  have ha : Measurable avg := hm.stronglyMeasurable.integral_prod_right'.measurable
  have bound (h) : |avg h| ≤ C := by
    simpa [avg, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := freshLaw D n) (f := fun v => payoff (h, v))
        (ae_of_all _ fun v => hC _))
  have birth_eq (ω : Noise D n) : f (S.birth n ω (k+1)) = payoff (split ω) := by
    simp only [payoff, split, past, D, Function.comp_apply, birthFromHistory, historyLive_eq]
    rfl
  have avg_eq : pred = avg ∘ past := by
    funext ω
    have he := S.integral_birthFromHistory n k (deletionHistory M.toSamplerData n k ω) f hf hC
    rw [S.historyLive_eq] at he
    exact he.symm
  rw [avg_eq]
  simp only [birth_eq]
  refine ⟨ha.comp (comap_measurable past), .of_bound (hm.comp hp.measurable).aestronglyMeasurable
    C (ae_of_all _ fun ω => hC _), .of_bound (ha.comp hh.measurable).aestronglyMeasurable C
    (ae_of_all _ fun ω => bound _), ?_⟩
  rintro g hg ⟨B,hB⟩
  let u := fun z : DeletionHistory D n k × Fresh D n => g z.1 * payoff z
  have hu : Measurable u := (hg.comp measurable_fst).mul hm
  have hui : Integrable u ((pastLaw D n k).prod (freshLaw D n)) := by
    apply Integrable.of_bound hu.aestronglyMeasurable (B*C)
    exact ae_of_all _ fun z => by
      simpa only [u, payoff, Function.comp_apply, Real.norm_eq_abs, abs_mul] using
        mul_le_mul (hB z.1) (hC (S.birthFromHistory n k z)) (abs_nonneg _)
          ((abs_nonneg _).trans (hB z.1))
  calc
    _ = ∫ z, u z ∂(pastLaw D n k).prod (freshLaw D n) := integral_pullback hp hu
    _ = ∫ h, g h * avg h ∂pastLaw D n k := by
      rw [integral_prod _ hui]
      simp only [u, integral_const_mul, avg]
    _ = _ := (integral_pullback hh (hg.mul ha)).symm

/-- The uniform choice ranges over all N-1 surviving labels. No assumption
of distinct sites or distinct masses is made. -/
theorem condExp_birth (n k : ℕ) (f : Point d → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => f (S.birth n ω (k+1)) |
      MeasurableSpace.comap (deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω => survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f := by
  intro D
  classical
  let past := deletionHistory D n k
  have hm : Measurable past := (history_fresh_preserving D n k).measurable.fst
  obtain ⟨hmPred, hPay, hPred, hTest⟩ := S.borelBirthLaw n k f hf hb
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le hPay
    (fun s _ _ => hPred.integrableOn) _ hmPred.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hA
  have hgBound (h) : |g h| ≤ 1 := by by_cases hh : h ∈ A <;> simp [g, hh]
  have tested := hTest g hg ⟨1, hgBound⟩
  have restrict_eq (u : Noise D n → ℝ) :
      (∫ ω, g (past ω) * u ω ∂runLaw D n) = ∫ ω in past ⁻¹' A, u ω ∂runLaw D n := by
    rw [← integral_indicator (hm hA)]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by by_cases h : past ω ∈ A <;> simp [g, h, Set.indicator, past]
  exact (restrict_eq _).symm.trans (tested.symm.trans (restrict_eq _))

end NestedSampling.RefreshSchedule
