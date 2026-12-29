module

public import ParticleTargetLaw
public import ParticleSupported
public import RankBalance

/-! # Ordered strict kernels and the supported response on the target

At each simplex time the one-sided support removes the surface term.
The product keeps the attempted moves in order and uses the same cut
even at a seed on the boundary. All response equalities at encoded
points are pointwise. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
variable {d k : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : RankPresentation S E) {A : Type*} [MeasurableSpace A]

def targetStep (R : Kernel E E) (a : ℝ) (f : E → ℝ) (y : E) : ℝ :=
  ∫ z, if P.mass z < a then f z else f y ∂R y

def targetProduct (K : Fin M.T → Kernel E E) (a : ℝ) (f : E → ℝ) : E → ℝ :=
  (List.finRange M.T).foldr (fun i g => targetStep P (K i) a g) f

def targetSupportedStep (K : Fin M.T → Kernel E E) (s : ℝ) (f : E → ℝ) (y : E) : ℝ :=
  if P.mass y < r s then targetProduct P K (r s) f y else 0

def targetSupportedWord (K : Fin M.T → Kernel E E) (u : Fin k → ℝ) (f : E → ℝ) : E → ℝ :=
  (List.finRange k).foldr (fun i g => targetSupportedStep P K (u i) g) f

/-- The positive evolution includes the empty word. -/
def targetEvolution (K : Fin M.T → Kernel E E) (s t : ℝ) (f : E → ℝ) (y : E) : ℝ :=
  ∑' k : ℕ, ∫ u in timeSimplex k s t, targetSupportedWord P K u f y

theorem measurable_targetStep_param (R : Kernel E E) [IsMarkovKernel R]
    {a : A → ℝ} (ha : Measurable a) {f : A → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × E => targetStep P R (a p.1) (f p.1) p.2) := by
  let κ : Kernel (A × E) E := R.comap (Prod.snd : A × E → E) measurable_snd
  have h : Measurable (fun q : (A × E) × E =>
      if P.mass q.2 < a q.1.1 then f q.1.1 q.2 else f q.1.1 q.1.2) :=
    Measurable.ite (measurableSet_lt (P.measurable_mass.comp measurable_snd)
      (ha.comp (measurable_fst.comp measurable_fst)))
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hf.comp measurable_fst)
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

variable {π : Measure E} {L : E → ℝ} {K : Fin M.T → Kernel E E}

theorem measurable_targetProduct_param (hK : ∀ i, IsMarkovKernel (K i))
    {a : A → ℝ} (ha : Measurable a) {f : A → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × E => targetProduct P K (a p.1) (f p.1) p.2) := by
  let F (l : List (Fin M.T)) (v : A) :=
    l.foldr (fun i g => targetStep P (K i) (a v) g) (f v)
  have hF (l : List (Fin M.T)) : Measurable (Function.uncurry (F l)) := by
    induction l with
    | nil => exact hf
    | cons i l ih =>
      have := hK i
      exact measurable_targetStep_param P (K i) ha ih
  exact hF (List.finRange M.T)

theorem measurable_targetSupportedWord_param (hK : ∀ i, IsMarkovKernel (K i))
    {u : A → Fin k → ℝ} (hu : ∀ i, Measurable (fun v => u v i)) {f : A → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × E => targetSupportedWord P K (u p.1) (f p.1) p.2) := by
  let F (l : List (Fin k)) (v : A) :=
    l.foldr (fun i g => targetSupportedStep P K (u v i) g) (f v)
  have hF (l : List (Fin k)) : Measurable (Function.uncurry (F l)) := by
    induction l with
    | nil => exact hf
    | cons i l ih =>
      have hr : Measurable (fun v => r (u v i)) := Real.measurable_exp.comp (hu i).neg
      exact Measurable.ite (measurableSet_lt (P.measurable_mass.comp measurable_snd)
        (hr.comp measurable_fst)) (measurable_targetProduct_param P hK hr ih) measurable_const
  exact hF (List.finRange k)

/-- The lower and upper endpoints, the mark and the evaluation point
can all vary with a common measurable parameter. -/
theorem measurable_targetEvolution_param (hK : ∀ i, IsMarkovKernel (K i))
    {s t : A → ℝ} (hs : Measurable s) (ht : Measurable t)
    {X : A → E} (hX : Measurable X) {f : A → E → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun v => targetEvolution P K (s v) (t v) (f v) (X v)) := by
  apply Measurable.tsum
  intro j
  let U := {p : A × (Fin j → ℝ) | p.2 ∈ timeSimplex j (s p.1) (t p.1)}
  have hU : MeasurableSet U := by
    have he : U = (⋂ i : Fin j, ⋂ z : Fin j, ⋂ (_ : i < z),
        {p | p.2 i < p.2 z}) ∩ ⋂ i, {p | s p.1 < p.2 i ∧ p.2 i < t p.1} := by
      ext; simp [U, timeSimplex, StrictMono]
    rw [he]
    have heval (i : Fin j) : Measurable (fun p : A × (Fin j → ℝ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (MeasurableSet.iInter fun i => .iInter fun z => .iInter fun _ =>
      measurableSet_lt (heval i) (heval z)).inter (.iInter fun i =>
        (measurableSet_lt (hs.comp measurable_fst) (heval i)).inter
        (measurableSet_lt (heval i) (ht.comp measurable_fst)))
  let B := A × (Fin j → ℝ)
  have hf' : Measurable (Function.uncurry (fun p : B => f p.1)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF := (measurable_targetSupportedWord_param P hK
    (u := fun p : B => p.2) (fun i => (measurable_pi_apply i).comp measurable_snd) hf').comp
      (measurable_id.prodMk (hX.comp measurable_fst))
  have hI := (hF.indicator hU).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hI.measurable using 1
  funext y
  rw [← integral_indicator (measurableSet_timeSimplex j (s y) (t y))]
  rfl

theorem targetStep_encode (h : P.Realizes π L K) (i : Fin M.T) (a : ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    targetStep P (K i) a f ∘ P.encode = refreshStep M (S.kernel i) a (f ∘ P.encode) := by
  funext x
  rw [Function.comp_apply, targetStep, ← P.realizes_kernel_map h i x,
    integral_map P.measurable_encode.aemeasurable (Measurable.ite
      (measurableSet_lt P.measurable_mass measurable_const) hf measurable_const).aestronglyMeasurable]
  simp only [P.mass_encode,refreshStep,Function.comp_apply]

theorem targetProduct_encode (h : P.Realizes π L K) (a : ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    targetProduct P K a f ∘ P.encode = refreshProduct M S.moves a (f ∘ P.encode) := by
  let F (l : List (Fin M.T)) := l.foldr (fun i g => targetStep P (K i) a g) f
  have hF (l : List (Fin M.T)) :
      Measurable (F l) ∧ F l ∘ P.encode =
        l.foldr (fun i g => refreshStep M (S.kernel i) a g) (f ∘ P.encode) := by
    induction l with
    | nil => exact ⟨hf,rfl⟩
    | cons i l ih =>
      have := P.realizes_markov h i
      have hm := (measurable_targetStep_param P (K i)
        (a := fun _ : Unit => a) measurable_const
        (f := fun _ => F l) (ih.1.comp measurable_snd)).comp
          ((measurable_const (a := ())).prodMk measurable_id)
      exact ⟨hm, (targetStep_encode P h i a ih.1).trans
        (congrArg (refreshStep M (S.kernel i) a) ih.2)⟩
  rw [refreshProduct, RefreshSchedule.moves, List.ofFn_eq_map, List.foldr_map]
  exact (hF (List.finRange M.T)).2

theorem targetSupportedWord_encode (h : P.Realizes π L K) (u : Fin k → ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    targetSupportedWord P K u f ∘ P.encode = supportedWord S u (f ∘ P.encode) := by
  let F (l : List (Fin k)) := l.foldr (fun i g => targetSupportedStep P K (u i) g) f
  have hF (l : List (Fin k)) :
      Measurable (F l) ∧ F l ∘ P.encode =
        l.foldr (fun i g => supportedStep S (u i) g) (f ∘ P.encode) := by
    induction l with
    | nil => exact ⟨hf,rfl⟩
    | cons i l ih =>
      have hm := (measurable_targetProduct_param P (P.realizes_markov h)
        (a := fun _ : Unit => r (u i)) measurable_const
        (f := fun _ => F l) (ih.1.comp measurable_snd)).comp
          ((measurable_const (a := ())).prodMk measurable_id)
      refine ⟨Measurable.ite (measurableSet_lt P.measurable_mass measurable_const)
        hm measurable_const, ?_⟩
      change targetSupportedStep P K (u i) (F l) ∘ P.encode =
        supportedStep S (u i) _
      rw [← ih.2]
      funext x
      have he := congrFun (targetProduct_encode P h (r (u i)) ih.1) x
      simp only [Function.comp_apply] at he
      simp only [targetSupportedStep,Function.comp_apply,P.mass_encode,he,supportedStep,cutTest]
  exact (hF (List.finRange k)).2

theorem targetEvolution_encode (h : P.Realizes π L K) (s t : ℝ)
    {f : E → ℝ} (hf : Measurable f) :
    targetEvolution P K s t f ∘ P.encode = supportedEvolution S s t (f ∘ P.encode) := by
  funext x
  apply tsum_congr
  intro j
  exact integral_congr_ae (ae_of_all _ (fun u => congrFun (targetSupportedWord_encode P h u hf) x))

end ParticleReview
