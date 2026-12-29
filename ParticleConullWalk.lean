module

public import ParticleConullBase

/-! # Agreement of attempts and walks on stable seeds

Use the attempted destination law conditional on the current seed. After a
rejection the whole previous state remains available for the next attempt.
A single fixed cutoff is used throughout the walk. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : Presentation S E) {A : Set (Point d)}

/-- Every seed in A has the right rank. At each such seed almost every
attempt agrees with the encoded proposal and stays in A. -/
def StableSeeds (A : Set (Point d)) : Prop :=
  ∀ x ∈ A, P.rank (P.encode x) = M.mass x ∧
    ∀ i, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw),
      S.draw i x w ∈ A ∧ P.draw i (P.encode x) w = P.encode (S.draw i x w)

/-- For all cutoffs simultaneously, including equality with a proposed
rank. On a failed strict test the output is exactly the previous seed. -/
theorem step_encode_ae (hA : P.StableSeeds A) (i : Fin M.T) {x : Point d} (hx : x ∈ A) :
    ∀ᵐ e ∂(M.toSamplerData.proposal.prod unitDraw), ∀ a : ℝ,
      S.step i a x e ∈ A ∧ P.step i (1-a) (P.encode x) e = P.encode (S.step i a x e) := by
  filter_upwards [(hA x hx).2 i] with e he
  intro a
  simp only [step, RefreshSchedule.step, he.2, likelihood, (hA _ he.1).1, sub_lt_sub_iff_left]
  split
  · exact ⟨he.1,rfl⟩
  · exact ⟨hx,rfl⟩

private theorem at_min_iff (f : Label n → ℝ) (i : Label n) :
    f i = Finset.univ.inf' Finset.univ_nonempty f ↔ ∀ j, f i ≤ f j :=
  ⟨fun h j => h.trans_le (Finset.inf'_le f (Finset.mem_univ j)),
    fun h => le_antisymm (Finset.le_inf' _ _ fun j _ => h j) (Finset.inf'_le f (Finset.mem_univ i))⟩

/-- Equality of all minimizing indices preserves the priority rule at ties. -/
theorem victim_encode (X : Label n → Point d)
    (hX : ∀ i, P.rank (P.encode (X i)) = M.mass (X i)) (o : OrderCode n) :
    P.victim (P.encode ∘ X) o = NestedSampling.victim M.toSamplerData X o := by
  have hmin {B C : Finset (Label n)} {hB : B.Nonempty} {hC : C.Nonempty}
      (h : B = C) : B.min' hB = C.min' hC := by subst C; rfl
  have hle (i j : Label n) :
      P.likelihood (P.encode (X i)) ≤ P.likelihood (P.encode (X j)) ↔
        M.toSamplerData.likelihood (X i) ≤ M.toSamplerData.likelihood (X j) := by
    rw [← not_lt, ← not_lt, likelihood, likelihood, hX, hX, sub_lt_sub_iff_left]
    exact not_congr (M.likelihood_lt_iff_mass_lt _ _).symm
  unfold victim NestedSampling.victim
  apply congrArg (decodeOrder n o)
  apply hmin
  ext i
  simp only [Finset.mem_filter, Function.comp_apply]
  rw [at_min_iff (fun j => P.likelihood (P.encode (X (decodeOrder n o j)))) i,
    at_min_iff (fun j => M.toSamplerData.likelihood (X (decodeOrder n o j))) i]
  simp only [hle]

private def smoothFold {k : ℕ} (S : RefreshSchedule M) (σ : Fin k → Fin M.T)
    (a : ℝ) (x : Point d) (e : Fin k → Point d × ℝ) :=
  (List.finRange k).foldl (fun z j => S.step (σ j) a z (e j)) x

private def targetFold {k : ℕ} (σ : Fin k → Fin M.T)
    (a : ℝ) (x : E) (e : Fin k → Point d × ℝ) :=
  (List.finRange k).foldl (fun z j => P.step (σ j) (1-a) z (e j)) x

private theorem measurable_smoothFold {k : ℕ} (σ : Fin k → Fin M.T)
    {B : Type*} [MeasurableSpace B] (a : ℝ) {x : B → Point d} {e : B → Fin k → Point d × ℝ}
    (hx : Measurable x) (he : Measurable e) :
    Measurable fun b => smoothFold S σ a (x b) (e b) := by
  unfold smoothFold
  induction List.finRange k generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (S.measurable_step _ measurable_const hx he.eval)

private theorem measurable_targetFold {k : ℕ} (σ : Fin k → Fin M.T)
    {B : Type*} [MeasurableSpace B] (a : ℝ) {x : B → E} {e : B → Fin k → Point d × ℝ}
    (hx : Measurable x) (he : Measurable e) :
    Measurable fun b => P.targetFold σ a (x b) (e b) := by
  unfold targetFold
  induction List.finRange k generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (P.measurable_step _ measurable_const hx he.eval)

variable [MeasurableEq E]

/-- The tail of a split block is fresh even when the first attempt failed
or the first proposal lay exactly at the cutoff. -/
theorem walk_encode_ae (hm : MeasurableSet A) (hA : P.StableSeeds A) (a : ℝ)
    {x : Point d} (hx : x ∈ A) :
    ∀ᵐ e ∂Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw),
      S.walk a x e ∈ A ∧ P.walk (1-a) (P.encode x) e = P.encode (S.walk a x e) := by
  let μ := M.toSamplerData.proposal.prod unitDraw
  suffices h : ∀ k (σ : Fin k → Fin M.T) (y : Point d), y ∈ A →
      ∀ᵐ e ∂Measure.pi (fun _ : Fin k => μ), smoothFold S σ a y e ∈ A ∧
        P.targetFold σ a (P.encode y) e = P.encode (smoothFold S σ a y e) from
    h M.T id x hx
  intro k
  induction k with
  | zero => exact fun _ y hy => ae_of_all _ fun _ => ⟨hy,rfl⟩
  | succ k ih =>
    intro σ y hy
    let τ := fun j : Fin k => σ j.succ
    let R := fun p : (Point d × ℝ) × (Fin k → Point d × ℝ) =>
      smoothFold S τ a (S.step (σ 0) a y p.1) p.2
    let T := fun p : (Point d × ℝ) × (Fin k → Point d × ℝ) =>
      P.targetFold τ a (P.step (σ 0) (1-a) (P.encode y) p.1) p.2
    have hR : Measurable R := measurable_smoothFold τ a
      (S.measurable_step _ measurable_const measurable_const measurable_fst) measurable_snd
    have hT : Measurable T := P.measurable_targetFold τ a
      (P.measurable_step _ measurable_const measurable_const measurable_fst) measurable_snd
    have hp : ∀ᵐ p ∂μ.prod (Measure.pi fun _ : Fin k => μ),
        R p ∈ A ∧ T p = P.encode (R p) := by
      apply (Measure.ae_prod_iff_ae_ae (p := fun p => R p ∈ A ∧ T p = P.encode (R p))
        ((hm.preimage hR).inter
        (measurableSet_eq_fun hT (P.measurable_encode.comp hR)))).mpr
      filter_upwards [P.step_encode_ae hA (σ 0) hy] with e he
      simp only [T, R, (he a).2]
      exact ih τ _ (he a).1
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0
    simpa only [R, T, smoothFold, targetFold, List.finRange_succ, List.foldl_cons,
      List.foldl_map, τ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_symm_mk, Fin.removeNth, Fin.succAbove_zero] using
      hsplit.quasiMeasurePreserving.ae hp

/-- Simultaneous agreement for every possible victim and survivor label
of a fixed good cloud, with no independence assumption on its entries. -/
theorem eventBirth_encode_ae (hm : MeasurableSet A) (hA : P.StableSeeds A)
    (X : Label n → Point d) (hX : ∀ j, X j ∈ A) :
    ∀ᵐ e ∂eventLaw M.toSamplerData n, ∀ i,
      S.eventBirth X e i ∈ A ∧ P.eventBirth (P.encode ∘ X) e i = P.encode (S.eventBirth X e i) := by
  have hwalk : ∀ᵐ w ∂Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw),
      ∀ i j, S.walk (M.mass (X i)) (X j) w ∈ A ∧
        P.walk (1-M.mass (X i)) (P.encode (X j)) w =
          P.encode (S.walk (M.mass (X i)) (X j) w) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => P.walk_encode_ae hm hA _ (hX j)
  have hnoise : MeasurePreserving (fun e : EventNoise M.toSamplerData n => e.2.2)
      (eventLaw M.toSamplerData n)
      (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw) :=
    (measurePreserving_snd (μ := uniformFinite (Fin (n+1)))
      (ν := Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)).comp
      (measurePreserving_snd (μ := uniformFinite (OrderCode n))
        (ν := (uniformFinite (Fin (n+1))).prod
          (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)))
  filter_upwards [hnoise.quasiMeasurePreserving.ae hwalk] with e he
  intro i
  simp only [eventBirth, RefreshSchedule.eventBirth, Function.comp_apply, likelihood,
    (hA _ (hX i)).1]
  exact he i _

end ParticleReview.Conull.Presentation
