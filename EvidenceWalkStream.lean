module

public import EvidencePoissonDraw

/-! # C1 (47). Reading a random finite prefix of a common iid walk stream -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Independent blocks for all possible jump indices and a separate block
for the terminal forcing action. -/
abbrev EvidenceWalkStream (M : Model d) :=
  (ℕ → Fin M.T → Point d × ℝ) × (Fin M.T → Point d × ℝ)

abbrev evidenceWalkStreamLaw (M : Model d) :=
  (Measure.infinitePi fun _ : ℕ => fittedWalkLaw M M.T).prod (fittedWalkLaw M M.T)

def forcingPrefix (M : Model d) (k : ℕ) (w : EvidenceWalkStream M) : FittedForcingNoise M k :=
  (fun i => w.1 i.val, w.2)

theorem forcingPrefix_preserving (M : Model d) (k : ℕ) :
    MeasurePreserving (forcingPrefix M k) (evidenceWalkStreamLaw M) (fittedForcingLaw M k) :=
  (prefix_preserving (fittedWalkLaw M M.T) k).prod (MeasurePreserving.id _)

/-- Measurable elimination from the disjoint union, with arbitrary
additional jointly measurable parameters. -/
theorem measurable_poissonTimes_elim {u : Ω → PoissonTimes} (hu : Measurable u)
    {F : Ω → PoissonTimes → ℝ}
    (hF : ∀ (k : ℕ) (v : Ω → Fin k → ℝ), Measurable v →
      Measurable (fun ω => F ω ⟨k,v ω⟩)) :
    Measurable (fun ω => F ω (u ω)) := by
  let atCount (k : ℕ) (p : PoissonTimes) : Fin k → ℝ :=
    if h : p.1 = k then h ▸ p.2 else 0
  have hv (k) : Measurable (atCount k) := by
    apply measurable_poissonTimes_iff.mpr
    intro n
    by_cases hn : n = k
    · subst n
      simp [atCount]
      exact measurable_id
    · simp [atCount, hn]
  have hn : Measurable (fun p : PoissonTimes => p.1) :=
    measurable_poissonTimes_iff.mpr (fun _ => measurable_const)
  have he (p : PoissonTimes) : (⟨p.1,atCount p.1 p⟩ : PoissonTimes) = p := by
    cases p
    simp [atCount]
  intro S hS
  have eq : (fun ω => F ω (u ω)) ⁻¹' S = ⋃ k : ℕ,
      {ω | (u ω).1 = k} ∩ (fun ω => F ω ⟨k,atCount k (u ω)⟩) ⁻¹' S := by
    ext ω
    simp [he]
  rw [eq]
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_eq_fun (hn.comp hu) measurable_const).inter (hF k _ ((hv k).comp hu) hS)

def evidenceStreamDraw (M : Model d) (X : Fin m → Point d) (s H t : ℝ)
    (x : Point d) (u : PoissonTimes) (w : EvidenceWalkStream M) : ℝ :=
  fittedEvidenceDraw M X s H t x u.2 (forcingPrefix M u.1 w)

theorem measurable_evidenceStreamDraw (M : Model d) {X : Ω → Fin m → Point d} {s H t : Ω → ℝ}
    {x : Ω → Point d} {u : Ω → PoissonTimes} {w : Ω → EvidenceWalkStream M}
    (hX : Measurable X) (hs : Measurable s) (hH : Measurable H) (ht : Measurable t)
    (hx : Measurable x) (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun ω => evidenceStreamDraw M (X ω) (s ω) (H ω) (t ω) (x ω) (u ω) (w ω)) := by
  apply measurable_poissonTimes_elim hu
    (F := fun ω p => evidenceStreamDraw M (X ω) (s ω) (H ω) (t ω) (x ω) p (w ω))
  intro k v hv
  exact measurable_fittedEvidenceDraw M hX hs hH ht hx hv
    ((forcingPrefix_preserving M k).measurable.comp hw)

theorem integral_evidenceStreamDraw (M : Model d) (X : Fin m → Point d) (s H t : ℝ)
    (x : Point d) (u : PoissonTimes) :
    (∫ w, evidenceStreamDraw M X s H t x u w ∂evidenceWalkStreamLaw M) =
      ∫ z, fittedEvidenceDraw M X s H t x u.2 z ∂fittedForcingLaw M u.1 :=
by
  have hp := forcingPrefix_preserving M u.1
  have hm : Measurable (fittedEvidenceDraw M X s H t x u.2) :=
    measurable_fittedEvidenceDraw M measurable_const measurable_const measurable_const
      measurable_const measurable_const measurable_const measurable_id
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

end NestedSampling
