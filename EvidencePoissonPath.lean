module

public import EvidenceFittedWalk
public import EvidenceCurveEvolution

/-! # Killed fitted paths on the ordered simplices of C1 (44)–(48) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d m k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

abbrev FittedPathNoise (M : Model d) (k : ℕ) := Fin k → Fin M.T → Point d × ℝ

abbrev fittedPathLaw (M : Model d) (k : ℕ) :=
  Measure.pi (fun _ : Fin k => fittedWalkLaw M M.T)

/-- A path on the supplied times, with the earliest jump as the outermost
continuation. A failed strict cut kills the entire subsequent payoff. -/
def fittedPath (M : Model d) (X : Fin m → Point d) (u : Fin k → ℝ)
    (f : Point d → ℝ) (x : Point d) (w : FittedPathNoise M k) : ℝ :=
  (List.finRange k).foldr (fun i h y => fittedJump M X (r (u i)) h y (w i)) f x

theorem fittedPath_succ (M : Model d) (X : Fin m → Point d) (u : Fin (k+1) → ℝ)
    (f : Point d → ℝ) (x : Point d) (w : FittedPathNoise M (k+1)) :
    fittedPath M X u f x w = fittedJump M X (r (u 0))
      (fun y => fittedPath M X (u ∘ Fin.succ) f y (w ∘ Fin.succ)) x (w 0) := by
  simp [fittedPath, List.finRange_succ, List.foldr_map]

theorem abs_fittedPath_le (M : Model d) (X : Fin m → Point d) (u : Fin k → ℝ)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ y, |f y| ≤ B) (x : Point d) (w : FittedPathNoise M k) :
    |fittedPath M X u f x w| ≤ B := by
  induction k generalizing x with
  | zero => simpa [fittedPath] using hb x
  | succ k ih =>
    rw [fittedPath_succ]
    unfold fittedJump
    split
    · exact ih ..
    · simpa using (abs_nonneg _).trans (hb x)

theorem measurable_fittedPath (M : Model d) {X : Ω → Fin m → Point d} {u : Ω → Fin k → ℝ}
    {f : Ω → Point d → ℝ} {x : Ω → Point d} {w : Ω → FittedPathNoise M k}
    (hX : Measurable X) (hu : Measurable u) (hf : Measurable (Function.uncurry f))
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => fittedPath M (X ω) (u ω) (f ω) (x ω) (w ω)) := by
  induction k generalizing x with
  | zero => simpa [fittedPath, Function.comp_def, Function.uncurry] using hf.comp (measurable_id.prodMk hx)
  | succ k ih =>
    simp only [fittedPath_succ, fittedJump]
    have ha : Measurable (fun ω => r (u ω 0)) := Real.measurable_exp.comp hu.eval.neg
    exact Measurable.ite (measurableSet_fittedCut M hX ha hx)
      (ih (Measurable.of_eval fun _ => hu.eval) (measurable_fittedWalk M hX ha hx hw.eval)
        (Measurable.of_eval fun _ => hw.eval)) measurable_const

/-- C1 (45), conditional on any finite list of jump times. Independent
T-attempt walks act in chronological order, including the zero-jump case. -/
theorem integral_fittedPath (M : Model d) (X : Fin m → Point d) (u : Fin k → ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) (x : Point d) :
    (∫ w, fittedPath M X u f x w ∂fittedPathLaw M k) =
      curveWord M ((fittedMass M X ∘ r) ∘ u) (List.finRange k) f x := by
  induction k generalizing x with
  | zero => simp [fittedPath, curveWord]
  | succ k ih =>
    let Q := fittedWalkLaw M M.T
    let v := u ∘ Fin.succ
    let a := r (u 0)
    let g := curveWord M ((fittedMass M X ∘ r) ∘ v) (List.finRange k) f
    let F := fun p : (Fin M.T → Point d × ℝ) × FittedPathNoise M k =>
      fittedJump M X a (fun y => fittedPath M X v f y p.2) x p.1
    have hF : Measurable F := by
      apply measurable_fittedJump M measurable_const measurable_const measurable_const measurable_fst
      exact measurable_fittedPath M (f := fun _ => f) measurable_const measurable_const
        (hf.comp measurable_snd) measurable_snd (measurable_snd.comp measurable_fst)
    have hi : Integrable F (Q.prod (fittedPathLaw M k)) := by
      apply Integrable.of_bound hF.aestronglyMeasurable B
      filter_upwards with p
      simp only [F, fittedJump, Real.norm_eq_abs]
      split
      · exact abs_fittedPath_le M X v hb _ _
      · simpa using (abs_nonneg _).trans (hb x)
    have hfirst : (∫ w, fittedPath M X u f x w ∂fittedPathLaw M (k+1)) =
        ∫ p, F p ∂Q.prod (fittedPathLaw M k) := by
      have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) 0).integral_comp' F
      have he (w : FittedPathNoise M (k+1)) : Fin.removeNth 0 w = (fun i : Fin k => w i.succ) := by
        funext i
        simp [Fin.removeNth]
      simpa only [fittedPath_succ, F, v, a, Function.comp_def,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
        he] using hsplit
    have hg : Measurable g := (measurable_curveWord_param M
      (v := fun _ : Unit => (fittedMass M X ∘ r) ∘ v) (fun _ => measurable_const)
      (List.finRange k) (f := fun _ => f) (hf.comp measurable_snd)).comp
        ((measurable_const (a := ())).prodMk measurable_id)
    rw [hfirst, integral_prod _ hi]
    calc
      _ = ∫ e, fittedJump M X a g x e ∂Q := by
        apply integral_congr_ae
        filter_upwards with e
        by_cases h : fittedCut M X a x
        · simp only [F, fittedJump, ite_eq_left h]
          exact ih v _
        · simp [F, fittedJump, h]
      _ = _ := by
        rw [integral_fittedJump M X a x hg (abs_curveWord_le M _ _ hb)]
        simp [g, v, a, curveWord, List.finRange_succ, List.foldr_map, Function.comp_def]

/-- The terminal randomness may be integrated first, even on paths that
would stop early. In that case the entire integrand is zero. -/
theorem fittedPath_integral_terminal (M : Model d) (X : Fin m → Point d) (u : Fin k → ℝ)
    (μ : Measure Ω) (f : Ω → Point d → ℝ) (x : Point d) (w : FittedPathNoise M k) :
    (∫ z, fittedPath M X u (f z) x w ∂μ) =
      fittedPath M X u (fun y => ∫ z, f z y ∂μ) x w := by
  induction k generalizing x with
  | zero => simp [fittedPath]
  | succ k ih =>
    by_cases h : fittedCut M X (r (u 0)) x
    · simp only [fittedPath_succ, fittedJump, ite_eq_left h]
      exact ih ..
    · simp [fittedPath_succ, fittedJump, h]

abbrev FittedForcingNoise (M : Model d) (k : ℕ) :=
  FittedPathNoise M k × (Fin M.T → Point d × ℝ)

abbrev fittedForcingLaw (M : Model d) (k : ℕ) :=
  (fittedPathLaw M k).prod (fittedWalkLaw M M.T)

/-- The random increment in (47) at forcing time t. Its coefficient is
(H-s) r s since exp(t-s) r t = r s. -/
def fittedPathIncrement (M : Model d) (X : Fin m → Point d) (t : ℝ) (x : Point d)
    (u : Fin k → ℝ) (w : FittedForcingNoise M k) : ℝ :=
  fittedPath M X u (fun y => fittedForcingDraw M X (r t) y w.2) x w.1

theorem measurable_fittedPathIncrement (M : Model d) {X : Ω → Fin m → Point d} {t : Ω → ℝ}
    {x : Ω → Point d} {u : Ω → Fin k → ℝ} {w : Ω → FittedForcingNoise M k}
    (hX : Measurable X) (ht : Measurable t) (hx : Measurable x) (hu : Measurable u)
    (hw : Measurable w) :
    Measurable (fun ω => fittedPathIncrement M (X ω) (t ω) (x ω) (u ω) (w ω)) :=
  measurable_fittedPath M (f := fun p y => fittedForcingDraw M (X p) (r (t p)) y (w p).2)
    hX hu (measurable_fittedForcingDraw M (hX.comp measurable_fst)
      (Real.measurable_exp.comp (ht.comp measurable_fst).neg) measurable_snd
      (hw.snd.comp measurable_fst)) hx hw.fst

theorem abs_fittedPathIncrement_le (M : Model d) (X : Fin m → Point d) (t : ℝ) (x : Point d)
    (u : Fin k → ℝ) (w : FittedForcingNoise M k) :
    |fittedPathIncrement M X t x u w| ≤ 1 :=
  abs_fittedPath_le M X u (fun y => abs_fittedForcingDraw_le M X (r t) y w.2) x w.1

theorem integral_fittedPathIncrement (M : Model d) (X : Fin m → Point d) (t : ℝ)
    (x : Point d) (u : Fin k → ℝ) :
    (∫ w, fittedPathIncrement M X t x u w ∂fittedForcingLaw M k) =
      curveWord M ((fittedMass M X ∘ r) ∘ u) (List.finRange k)
        (evidenceForcingAtMass M (fittedMass M X (r t))) x := by
  have hi : Integrable (fittedPathIncrement M X t x u) (fittedForcingLaw M k) :=
    .of_bound (measurable_fittedPathIncrement M measurable_const measurable_const measurable_const
      measurable_const measurable_id).aestronglyMeasurable 1
        (ae_of_all _ (abs_fittedPathIncrement_le M X t x u))
  let g := fun z y => fittedForcingDraw M X (r t) y z
  have hg : Measurable (fun p : Point d × (Fin M.T → Point d × ℝ) => g p.2 p.1) :=
    measurable_fittedForcingDraw M measurable_const measurable_const measurable_fst measurable_snd
  have he (y) : (∫ z, g z y ∂fittedWalkLaw M M.T) =
      evidenceForcingAtMass M (fittedMass M X (r t)) y :=
    integral_fittedForcingDraw M X (r t) y
  have hm := (hg.stronglyMeasurable.integral_prod_right' (ν := fittedWalkLaw M M.T)).measurable
  change Measurable (fun y => ∫ z, g z y ∂fittedWalkLaw M M.T) at hm
  simp only [he] at hm
  have hb (y) : |evidenceForcingAtMass M (fittedMass M X (r t)) y| ≤ 1 := by
    rw [← he, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := fittedWalkLaw M M.T)
      (f := fun z => g z y) (ae_of_all _ (fun z => abs_fittedForcingDraw_le M X (r t) y z))
  rw [integral_prod _ hi, ← integral_fittedPath M X u hm hb x]
  apply integral_congr_ae
  filter_upwards with w
  exact (fittedPath_integral_terminal M X u (fittedWalkLaw M M.T) g x w).trans
    (by simp only [he])

end NestedSampling
