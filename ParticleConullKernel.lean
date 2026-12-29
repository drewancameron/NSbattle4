module

public import ParticleConullWalk
public import ParticleConullReports
public import ParticleSupported

/-! # Ordered operators on a stable set of seeds

The two terminal tests need only agree on the stable set. Their values
on an accepted proposal agree almost surely conditional on each such
seed. Rejection uses their values at the actual current point. Induct
through the ordered factors, the supported words and the simplex integrals.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d k : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : Presentation S E) {A : Type*} [MeasurableSpace A]

def targetStep (R : Kernel E E) (a : ℝ) (f : E → ℝ) (y : E) : ℝ :=
  ∫ z, if P.rank z < a then f z else f y ∂R y

def targetProduct (K : Fin M.T → Kernel E E) (a : ℝ) (f : E → ℝ) : E → ℝ :=
  (List.finRange M.T).foldr (fun i g => targetStep P (K i) a g) f

def targetSupportedStep (K : Fin M.T → Kernel E E) (s : ℝ) (f : E → ℝ) (y : E) : ℝ :=
  if P.rank y < r s then targetProduct P K (r s) f y else 0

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
      if P.rank q.2 < a q.1.1 then f q.1.1 q.2 else f q.1.1 q.1.2) :=
    Measurable.ite (measurableSet_lt (P.measurable_rank.comp measurable_snd)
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
      exact Measurable.ite (measurableSet_lt (P.measurable_rank.comp measurable_snd)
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

variable {B : Set (Point d)} {f : E → ℝ} {g : Point d → ℝ}

/-- Agreement on stable seeds is preserved by one strictly censored
attempt, including kernels with atoms at the current seed. -/
theorem targetStep_encode (h : P.Realizes π L K) (hB : P.StableSeeds B)
    (i : Fin M.T) (a : ℝ) (hf : Measurable f) (hg : Measurable g)
    (he : ∀ x ∈ B, f (P.encode x) = g x) (x : Point d) (hx : x ∈ B) :
    P.targetStep (K i) a f (P.encode x) = refreshStep M (S.kernel i) a g x := by
  rw [targetStep, ← h.2.2 i _, integral_map (P.measurable_draw i).of_uncurry_left.aemeasurable
    (Measurable.ite (measurableSet_lt P.measurable_rank measurable_const)
      hf measurable_const).aestronglyMeasurable, ← S.integral_step i a x g hg]
  apply integral_congr_ae
  filter_upwards [(hB x hx).2 i] with e hd
  simp only [hd.2, (hB _ hd.1).1, he _ hd.1, he x hx, RefreshSchedule.step, apply_ite g]

theorem targetProduct_encode (h : P.Realizes π L K) (hB : P.StableSeeds B) (a : ℝ)
    (hf : Measurable f) (hg : Measurable g) (he : ∀ x ∈ B, f (P.encode x) = g x) :
    ∀ x ∈ B, P.targetProduct K a f (P.encode x) = refreshProduct M S.moves a g x := by
  let F (l : List (Fin M.T)) := l.foldr (fun i u => P.targetStep (K i) a u) f
  let G (l : List (Fin M.T)) := l.foldr (fun i u => refreshStep M (S.kernel i) a u) g
  have hF (l : List (Fin M.T)) : Measurable (F l) ∧ Measurable (G l) ∧
      ∀ x ∈ B, F l (P.encode x) = G l x := by
    induction l with
    | nil => exact ⟨hf,hg,he⟩
    | cons i l ih =>
      have := P.realizes_markov h i
      have := S.markov i
      have hm := (P.measurable_targetStep_param (K i) (a := fun _ : Unit => a) measurable_const
        (f := fun _ => F l) (ih.1.comp measurable_snd)).comp
          ((measurable_const (a := ())).prodMk measurable_id)
      exact ⟨hm, measurable_refreshStep M (S.kernel i) a ih.2.1,
        P.targetStep_encode h hB i a ih.1 ih.2.1 ih.2.2⟩
  rw [refreshProduct, RefreshSchedule.moves, List.ofFn_eq_map, List.foldr_map]
  exact (hF (List.finRange M.T)).2.2

theorem targetSupportedWord_encode (h : P.Realizes π L K) (hB : P.StableSeeds B)
    (u : Fin k → ℝ) (hf : Measurable f) (hg : Measurable g)
    (he : ∀ x ∈ B, f (P.encode x) = g x) :
    ∀ x ∈ B, P.targetSupportedWord K u f (P.encode x) = supportedWord S u g x := by
  let F (l : List (Fin k)) := l.foldr (fun i v => P.targetSupportedStep K (u i) v) f
  let G (l : List (Fin k)) := l.foldr (fun i v => supportedStep S (u i) v) g
  have hF (l : List (Fin k)) : Measurable (F l) ∧ Measurable (G l) ∧
      ∀ x ∈ B, F l (P.encode x) = G l x := by
    induction l with
    | nil => exact ⟨hf,hg,he⟩
    | cons i l ih =>
      have hm := (P.measurable_targetProduct_param (P.realizes_markov h)
        (a := fun _ : Unit => r (u i)) measurable_const
        (f := fun _ => F l) (ih.1.comp measurable_snd)).comp
          ((measurable_const (a := ())).prodMk measurable_id)
      refine ⟨Measurable.ite (measurableSet_lt P.measurable_rank measurable_const)
        hm measurable_const, Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        (measurable_refreshProduct M S.moves S.markov_moves _ ih.2.1) measurable_const, ?_⟩
      intro x hx
      change P.targetSupportedStep K (u i) (F l) (P.encode x) = supportedStep S (u i) (G l) x
      rw [targetSupportedStep, supportedStep, cutTest, (hB x hx).1,
        P.targetProduct_encode h hB _ ih.1 ih.2.1 ih.2.2 x hx]
  exact (hF (List.finRange k)).2.2

theorem targetEvolution_encode (h : P.Realizes π L K) (hB : P.StableSeeds B) (s t : ℝ)
    (hf : Measurable f) (hg : Measurable g) (he : ∀ x ∈ B, f (P.encode x) = g x)
    (x : Point d) (hx : x ∈ B) :
    P.targetEvolution K s t f (P.encode x) = supportedEvolution S s t g x := by
  apply tsum_congr
  intro j
  exact integral_congr_ae (ae_of_all _ fun u =>
    P.targetSupportedWord_encode h hB u hf hg he x hx)

end ParticleReview.Conull.Presentation
