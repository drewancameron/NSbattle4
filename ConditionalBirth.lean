module

public import ProofPlan
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Conditional law of the newborn given the deletion history -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace NestedSampling
open ProofPlan

variable {d n : ℕ}

theorem measurable_victim (D : SamplerData d) (n : ℕ) :
    Measurable (fun p : (Label n → Point d) × OrderCode n => victim D p.1 p.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro o
  let σ := decodeOrder n o
  let values (X : Label n → Point d) (i : Label n) := D.likelihood (X (σ i))
  let minimum (X : Label n → Point d) := Finset.univ.inf' Finset.univ_nonempty (values X)
  let ties (X : Label n → Point d) := Finset.univ.filter (fun i => values X i = minimum X)
  have hv (i : Label n) : Measurable (fun X => values X i) :=
    D.likelihood_measurable.comp (measurable_pi_apply _)
  have hmin : Measurable minimum :=
    (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
      (fun (i : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) i)).measurable.comp
      (Measurable.of_eval hv)
  have ht : Measurable ties := by
    apply measurable_finset_iff.mpr
    intro j
    simpa only [ties, Finset.mem_filter, Finset.mem_univ, true_and] using
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (hv j) hmin))
  let first (s : Finset (Label n)) := if h : s.Nonempty then σ (s.min' h) else σ 0
  have hfirst : Measurable first := .of_discrete
  convert hfirst.comp ht using 1
  ext X
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (values X)
  have hne : (ties X).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  simp only [Function.comp_apply, first, dite_eq_left hne]
  rfl

private theorem measurable_select {α ι E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {X : α → ι → E} (hX : Measurable X) {i : α → ι} (hi : Measurable i) :
    Measurable (fun a => X a (i a)) :=
  (measurable_from_prod_countable_left (f := fun p : (ι → E) × ι => p.1 p.2)
    measurable_pi_apply).comp (hX.prodMk hi)

theorem measurable_attempt {α : Type*} [MeasurableSpace α] (D : SamplerData d)
    {level : α → ℝ} {x : α → Point d} {e : α → Point d × ℝ}
    (hl : Measurable level) (hx : Measurable x) (he : Measurable e) :
    Measurable fun a => attempt D (level a) (x a) (e a) := by
  have hy := hx.add he.fst
  exact Measurable.ite ((measurableSet_lt hl (D.likelihood_measurable.comp hy)).inter
    ((measurableSet_lt measurable_const (D.p_measurable.comp hx)).inter
    (measurableSet_lt (he.snd.mul (D.p_measurable.comp hx)) (D.p_measurable.comp hy)))) hy hx

theorem measurable_walk {α ι : Type*} [MeasurableSpace α] (D : SamplerData d)
    {level : α → ℝ} {steps : α → ι → Point d × ℝ}
    (hl : Measurable level) (hs : Measurable steps) (js : List ι)
    {x : α → Point d} (hx : Measurable x) :
    Measurable fun a => js.foldl (fun z j => attempt D (level a) z (steps a j)) (x a) := by
  induction js generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (measurable_attempt D hl hx hs.eval)

theorem measurable_eventBirth {α : Type*} [MeasurableSpace α] (D : SamplerData d)
    {X : α → Label n → Point d} {e : α → EventNoise D n} {i : α → Label n}
    (hX : Measurable X) (he : Measurable e) (hi : Measurable i) :
    Measurable fun a => eventBirth D (X a) (e a) (i a) := by
  have hseed : Measurable (fun a => (i a).succAbove (e a).2.1) :=
    (Measurable.of_discrete (f := fun p : Label n × Fin (n+1) => p.1.succAbove p.2)).comp
      (hi.prodMk he.snd.fst)
  exact measurable_walk D (D.likelihood_measurable.comp (measurable_select hX hi))
    he.snd.snd _ (measurable_select hX hseed)

theorem measurable_live (D : SamplerData d) (n k : ℕ) :
    Measurable (fun ω => live D n ω k) := by
  classical
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    let e := fun ω : Noise D n => ω.2 k
    let i := fun ω => victim D (live D n ω k) (e ω).1
    have he : Measurable e := measurable_snd.eval
    have hi : Measurable i := (measurable_victim D n).comp (ih.prodMk he.fst)
    apply Measurable.of_eval
    intro j
    simp only [live, Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hi)
      (measurable_eventBirth D ih he hi) ih.eval

theorem measurable_deleted (D : SamplerData d) (n j : ℕ) :
    Measurable (fun ω => deleted D n ω j) :=
  measurable_select (measurable_live D n (j-1))
    ((measurable_victim D n).comp ((measurable_live D n (j-1)).prodMk
      ((measurable_pi_apply (j-1)).comp measurable_snd).fst))

theorem measurable_birth (D : SamplerData d) (n j : ℕ) :
    Measurable (fun ω => birth D n ω j) := by
  have hX := measurable_live D n (j-1)
  have he : Measurable (fun ω : Noise D n => ω.2 (j-1)) := measurable_snd.eval
  exact measurable_eventBirth D hX he ((measurable_victim D n).comp (hX.prodMk he.fst))

private abbrev Fresh (D : SamplerData d) (n : ℕ) :=
  Fin (n+1) × (Fin D.T → Point d × ℝ)

private abbrev freshLaw (D : SamplerData d) (n : ℕ) : Measure (Fresh D n) :=
  (uniformFinite (Fin (n+1))).prod (Measure.pi fun _ : Fin D.T => D.proposal.prod unitDraw)

private abbrev pastLaw (D : SamplerData d) (n k : ℕ) : Measure (DeletionHistory D n k) :=
  (Measure.pi fun _ : Label n => D.prior).prod
    ((Measure.pi fun _ : Fin k => eventLaw D n).prod (uniformFinite (OrderCode n)))

/-- Restricting a countable iid stream to its first k coordinates gives the finite product. -/
theorem prefix_preserving {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (fun w : ℕ → E => fun j : Fin k => w j.val)
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.pi fun _ : Fin k => μ) := by
  let s := Finset.range k
  let e : ↥s ≃ Fin k :=
    ⟨fun j => ⟨j.val, Finset.mem_range.mp j.property⟩,
     fun j => ⟨j.val, Finset.mem_range.mpr j.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  have hrest : MeasurePreserving (s.restrict (π := fun _ : ℕ => E))
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.pi fun _ : s => μ) :=
    ⟨s.measurable_restrict, Measure.infinitePi_map_restrict _⟩
  have h := (measurePreserving_piCongrLeft (α := fun _ : Fin k => E) (fun _ => μ) e).comp hrest
  convert h using 1
  funext w j
  obtain ⟨a, rfl⟩ := e.surjective j
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin k => E) e (s.restrict w) a).symm

/-- The unrevealed seed index and T attempt noises are independent of the deletion history. -/
private theorem history_fresh_preserving (D : SamplerData d) (n k : ℕ) :
    MeasurePreserving (fun ω : Noise D n => (deletionHistory D n k ω, (ω.2 k).2))
      (runLaw D n) ((pastLaw D n k).prod (freshLaw D n)) := by
  let μ := eventLaw D n
  let I := Measure.pi fun _ : Label n => D.prior
  let P := Measure.pi fun _ : Fin k => μ
  let O := uniformFinite (OrderCode n)
  let R := freshLaw D n
  have hsplit : MeasurePreserving (fun w : ℕ → EventNoise D n =>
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

private theorem live_congr_history (D : SamplerData d) (n k : ℕ) {ω ω' : Noise D n}
    (h0 : ω.1 = ω'.1) (h : ∀ j < k, ω.2 j = ω'.2 j) : live D n ω k = live D n ω' k := by
  induction k with
  | zero => exact h0
  | succ k ih => simp only [live, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k k.lt_succ_self]

/-- Reconstruct the live cloud from the initial sample and completed events. -/
private def historyLive (D : SamplerData d) (n k : ℕ) (h : DeletionHistory D n k) :=
  live D n (h.1, fun j => if hj : j < k then h.2.1 ⟨j, hj⟩ else (h.2.2, 0, fun _ => (0, 0))) k

private theorem measurable_historyLive (D : SamplerData d) (n k : ℕ) :
    Measurable (historyLive D n k) := by
  apply (measurable_live D n k).comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro j
  by_cases hj : j < k <;> simp [hj] <;> fun_prop

private theorem historyLive_eq (D : SamplerData d) (n k : ℕ) (ω : Noise D n) :
    historyLive D n k (deletionHistory D n k ω) = live D n ω k := by
  unfold historyLive
  apply live_congr_history D n k
  · rfl
  intro j hj
  simp [deletionHistory, hj]

/-- Both the current cloud and the deletion are measurable before the seed is drawn. -/
theorem measurable_live_deletionHistory (D : SamplerData d) (n k : ℕ) :
    Measurable[MeasurableSpace.comap (deletionHistory D n k) inferInstance]
      (fun ω => live D n ω k) := by
  simpa only [Function.comp_def, historyLive_eq] using
    (measurable_historyLive D n k).comp (comap_measurable (deletionHistory D n k))

theorem measurable_deleted_deletionHistory (D : SamplerData d) (n k : ℕ) :
    Measurable[MeasurableSpace.comap (deletionHistory D n k) inferInstance]
      (fun ω => deleted D n ω (k+1)) := by
  have hX := measurable_historyLive D n k
  have hd := measurable_select hX ((measurable_victim D n).comp (hX.prodMk measurable_snd.snd))
  convert hd.comp (comap_measurable (deletionHistory D n k)) using 1
  funext ω
  change _ = historyLive D n k (deletionHistory D n k ω)
    (victim D (historyLive D n k (deletionHistory D n k ω)) (ω.2 k).1)
  rw [historyLive_eq]
  rfl

/-- Expected test value after the T attempts at a fixed threshold and specified seed. -/
def walkTest (D : SamplerData d) (level : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∫ steps : Fin D.T → Point d × ℝ,
    f ((List.finRange D.T).foldl (fun z j => attempt D level z (steps j)) x)
    ∂(Measure.pi fun _ : Fin D.T => D.proposal.prod unitDraw)

/-- Survivor average after the deletion order is revealed. The sum counts labels. -/
def survivorBirthMean (D : SamplerData d) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) (f : Point d → ℝ) : ℝ :=
  let i := victim D X o
  (∑ a : Fin (n+1), walkTest D (D.likelihood (X i)) f (X (i.succAbove a))) / (n+1 : ℝ)

private def birthFromHistory (D : SamplerData d) (n k : ℕ)
    (z : DeletionHistory D n k × Fresh D n) : Point d :=
  let X := historyLive D n k z.1
  eventBirth D X (z.1.2.2, z.2) (victim D X z.1.2.2)

private theorem measurable_birthFromHistory (D : SamplerData d) (n k : ℕ) :
    Measurable (birthFromHistory D n k) := by
  have hX : Measurable (fun z : DeletionHistory D n k × Fresh D n => historyLive D n k z.1) :=
    (measurable_historyLive D n k).comp measurable_fst
  exact measurable_eventBirth D hX (measurable_fst.snd.snd.prodMk measurable_snd)
    ((measurable_victim D n).comp (hX.prodMk measurable_fst.snd.snd))

private theorem integral_uniform_seed (n : ℕ) (u : Fin (n+1) → ℝ) :
    (∫ i, u i ∂uniformFinite (Fin (n+1))) = (∑ i, u i) / (n+1 : ℝ) := by
  rw [integral_fintype (.of_finite (f := u))]
  simp [measureReal_def, uniformFinite, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum, ENNReal.toReal_add]

private theorem integral_birthFromHistory (D : SamplerData d) (n k : ℕ)
    (h : DeletionHistory D n k) (f : Point d → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ v, f (birthFromHistory D n k (h, v)) ∂freshLaw D n) =
      survivorBirthMean D (historyLive D n k h) h.2.2 f := by
  have hm : Measurable (fun v => f (birthFromHistory D n k (h, v))) :=
    (hf.comp (measurable_birthFromHistory D n k)).comp measurable_prodMk_left
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun v => hb _)), integral_uniform_seed]
  rfl

private theorem integral_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {p : A → B} (hp : MeasurePreserving p μ ν)
    {u : B → ℝ} (hu : Measurable u) : (∫ a, u (p a) ∂μ) = ∫ b, u b ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hu.aestronglyMeasurable]

/-- Conditional law of event k+1, tested against the entire deletion history. -/
theorem borelBirthLaw (D : SamplerData d) : BorelBirthLaw D := by
  intro n k f hf hbounded
  obtain ⟨C, hC⟩ := hbounded
  let past := deletionHistory D n k
  let split := fun ω : Noise D n => (past ω, (ω.2 k).2)
  let payoff := f ∘ birthFromHistory D n k
  let avg := fun h : DeletionHistory D n k => ∫ v, payoff (h,v) ∂freshLaw D n
  have hp := history_fresh_preserving D n k
  have hh := (measurePreserving_fst (μ := pastLaw D n k) (ν := freshLaw D n)).comp hp
  have hm : Measurable payoff := hf.comp (measurable_birthFromHistory D n k)
  have ha : Measurable avg := hm.stronglyMeasurable.integral_prod_right'.measurable
  have bound (h) : |avg h| ≤ C := by
    simpa [avg, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := freshLaw D n) (f := fun v => payoff (h, v))
        (ae_of_all _ fun v => hC _))
  have birth_eq (ω : Noise D n) : f (birth D n ω (k+1)) = payoff (split ω) := by
    simp only [payoff, split, past, Function.comp_apply, birthFromHistory, historyLive_eq]
    rfl
  have avg_eq (ω : Noise D n) : avg (past ω) =
      survivorBirthMean D (live D n ω k) (ω.2 k).1 f := by
    calc
      _ = survivorBirthMean D (historyLive D n k (past ω)) (past ω).2.2 f :=
        integral_birthFromHistory D n k (past ω) f hf hC
      _ = _ := by rw [show historyLive D n k (past ω) = _ from historyLive_eq D n k ω]; rfl
  change Measurable[MeasurableSpace.comap past inferInstance]
      (fun ω => survivorBirthMean D (live D n ω k) (ω.2 k).1 f) ∧
    Integrable (fun ω => f (birth D n ω (k+1))) (runLaw D n) ∧
    Integrable (fun ω => survivorBirthMean D (live D n ω k) (ω.2 k).1 f) (runLaw D n) ∧
    ∀ g : DeletionHistory D n k → ℝ, Measurable g → (∃ B : ℝ, ∀ h, |g h| ≤ B) →
      (∫ ω, g (past ω) * f (birth D n ω (k+1)) ∂runLaw D n) =
        ∫ ω, g (past ω) * survivorBirthMean D (live D n ω k) (ω.2 k).1 f ∂runLaw D n
  simp only [← avg_eq, birth_eq]
  refine ⟨ha.comp (comap_measurable past), .of_bound (hm.comp hp.measurable).aestronglyMeasurable
    C (ae_of_all _ fun ω => hC _), .of_bound (ha.comp hh.measurable).aestronglyMeasurable C
    (ae_of_all _ fun ω => bound _), ?_⟩
  intro g hg hgBound
  obtain ⟨B, hB⟩ := hgBound
  let u := fun z : DeletionHistory D n k × Fresh D n => g z.1 * payoff z
  have hu : Measurable u := (hg.comp measurable_fst).mul hm
  have hui : Integrable u ((pastLaw D n k).prod (freshLaw D n)) := by
    apply Integrable.of_bound hu.aestronglyMeasurable (B*C)
    exact ae_of_all _ fun z => by
      simpa only [u, payoff, Function.comp_apply, Real.norm_eq_abs, abs_mul] using
        mul_le_mul (hB z.1) (hC (birthFromHistory D n k z)) (abs_nonneg _)
          ((abs_nonneg _).trans (hB z.1))
  calc
    _ = ∫ z, u z ∂(pastLaw D n k).prod (freshLaw D n) := integral_pullback hp hu
    _ = ∫ h, g h * avg h ∂pastLaw D n k := by
      rw [integral_prod _ hui]
      simp only [u, integral_const_mul, avg]
    _ = _ := (integral_pullback hh (hg.mul ha)).symm

/-- The survivor average is a version of the conditional expectation given the initial cloud,
the first k event blocks and the order of deletion for event k+1. -/
theorem condExp_birth (D : SamplerData d) (n k : ℕ) (f : Point d → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (runLaw D n)[fun ω => f (birth D n ω (k+1)) |
      MeasurableSpace.comap (deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω => survivorBirthMean D (live D n ω k) (ω.2 k).1 f := by
  classical
  let past := deletionHistory D n k
  have hm : Measurable past :=
    (history_fresh_preserving D n k).measurable.fst
  obtain ⟨hmPred, hPay, hPred, hTest⟩ := borelBirthLaw D n k f hf hb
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

end NestedSampling
