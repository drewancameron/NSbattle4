module

public import ParticleLocationSquare

/-! # Exact law of a whole strict location walk

A fixed number of independent draws drives the walk. Each proposed
destination is tested against the same strict rank cut. Equality of the
proposal laws at every seed suffices even with different noise spaces
and without any assumption that the initial seed passes the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Location
open Menu

variable {E Ω Λ : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Λ]

def directStep (z : E → ℝ) (f : E → Ω → E) (w : ℝ) (x : E) (u : Ω) : E :=
  let y := f x u
  if z y < w then y else x

/-- The old seed survives rejection, including all carried coordinates. -/
def directWalk (T : ℕ) (z : E → ℝ) (f : E → Ω → E) (w : ℝ) (x : E) (e : Fin T → Ω) : E :=
  (List.finRange T).foldl (fun y i => directStep z f w y (e i)) x

section Fold
variable {n : ℕ} {g : Fin n → E → Ω → E}

private def run (g : Fin n → E → Ω → E) (x : E) (e : Fin n → Ω) : E :=
  (List.finRange n).foldl (fun y i => g i y (e i)) x

private theorem measurable_run (hg : ∀ i, Measurable (Function.uncurry (g i))) :
    Measurable (Function.uncurry (run g)) := by
  suffices h : ∀ (f : E × (Fin n → Ω) → E), Measurable f →
      Measurable (fun p => run g (f p) p.2) from h _ measurable_fst
  unfold run
  induction List.finRange n with
  | nil => exact fun _ hf => hf
  | cons i l ih =>
    intro f hf
    exact ih _ ((hg i).comp (hf.prodMk measurable_snd.eval))

private theorem run_succ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Fin (n+1) → E → Ω → E) (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (x : E) {V : Set E} (hV : MeasurableSet V) :
    ((Measure.pi fun _ : Fin (n+1) => μ).map (run g x)) V =
      ∫⁻ y, ((Measure.pi fun _ : Fin n => μ).map (run (fun i => g i.succ) y)) V
        ∂μ.map (g 0 x) := by
  let ν := Measure.pi fun _ : Fin n => μ
  let F := Function.uncurry (run (fun i : Fin n => g i.succ))
  have hF : Measurable F := measurable_run (fun i : Fin n => hg i.succ)
  have hstep : Measurable (g 0 x) := (hg 0).of_uncurry_left
  have split := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have push := (show MeasurePreserving (g 0 x) μ (μ.map (g 0 x)) from
    ⟨hstep,rfl⟩).prod (MeasurePreserving.id ν)
  have he : run g x = F ∘ (Prod.map (g 0 x) id ∘ MeasurableEquiv.piFinSuccAbove _ 0) := by
    funext e
    simp only [F,Function.comp_apply,Prod.map_apply,Function.uncurry,id_eq,run,
      List.finRange_succ,List.foldl_cons,List.foldl_map,
      MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Equiv.coe_fn_symm_mk,
      Fin.removeNth,Fin.succAbove_zero]
  rw [he,← Measure.map_map hF (push.comp split).measurable,(push.comp split).map_eq,
    Measure.map_apply hF hV,Measure.prod_apply (hV.preimage hF)]
  exact lintegral_congr fun y => (Measure.map_apply
    (measurable_run (fun i : Fin n => hg i.succ)).of_uncurry_left hV).symm

private theorem run_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Λ} [IsProbabilityMeasure ν] {h : Fin n → E → Λ → E}
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hh : ∀ i, Measurable (Function.uncurry (h i)))
    (he : ∀ i x, μ.map (g i x) = ν.map (h i x)) (x : E) :
    (Measure.pi fun _ : Fin n => μ).map (run g x) =
      (Measure.pi fun _ : Fin n => ν).map (run h x) := by
  induction n generalizing x with
  | zero =>
    change (Measure.pi fun _ : Fin 0 => μ).map (fun _ => x) =
      (Measure.pi fun _ : Fin 0 => ν).map (fun _ => x)
    rw [Measure.map_const,Measure.map_const,measure_univ,measure_univ]
  | succ n ih =>
    ext V hV
    rw [run_succ μ g hg x hV,run_succ ν h hh x hV,he]
    refine lintegral_congr fun y => congrArg (fun ρ : Measure E => ρ V) ?_
    exact ih (fun i => hg i.succ) (fun i => hh i.succ) (fun i => he i.succ) y

end Fold

variable {d : ℕ} {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
  {F : Family E π} {z : E → ℝ} {f : E → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem measurable_directStep (hz : Measurable z) (hf : Measurable (Function.uncurry f)) (w : ℝ) :
    Measurable (Function.uncurry (directStep z f w)) :=
  Measurable.ite (measurableSet_lt (hz.comp hf) measurable_const) hf measurable_fst

theorem measurable_directWalk (T : ℕ) (hz : Measurable z)
    (hf : Measurable (Function.uncurry f)) (w : ℝ) :
    Measurable (Function.uncurry (directWalk T z f w)) :=
  measurable_run (g := fun _ : Fin T => directStep z f w)
    (fun _ => measurable_directStep hz hf w)

/-- The simulator can use any independent noise law realizing the fitted
proposal at each seed. In particular it can draw from the physical disc. -/
theorem directWalk_law (D : Lift M π z (fun p _ => F.kernel p)) (p : Gate.Shape)
    (hf : Measurable (Function.uncurry f)) (hl : ∀ a, μ.map (f a) = F.kernel p a)
    (w : ℝ) (x : E) :
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
      ((D.presentation p).walk (1-w) x) =
      (Measure.pi fun _ : Fin M.T => μ).map (directWalk M.T z f w x) := by
  have hz : Measurable z := D.rank_eq p ▸ (D.presentation p).measurable_rank
  refine run_law (g := fun j => (D.presentation p).step j (1-w))
    (h := fun _ : Fin M.T => directStep z f w) ?_ (fun _ => measurable_directStep hz hf w) ?_ x
  · intro j
    exact (D.presentation p).measurable_step j measurable_const measurable_fst measurable_snd
  intro j a
  let accept := fun y => if z y < w then y else a
  have ha : Measurable accept :=
    Measurable.ite (measurableSet_lt hz measurable_const) measurable_id measurable_const
  have he : (D.presentation p).step j (1-w) a = accept ∘ (D.presentation p).draw j a := by
    funext u
    simp only [Conull.Presentation.step,Conull.Presentation.likelihood,D.rank_eq,
      sub_lt_sub_iff_left,Function.comp_apply,accept]
  rw [he,← Measure.map_map ha ((D.presentation p).measurable_draw j).of_uncurry_left,D.draw_law]
  change (F.kernel p a).map accept = μ.map (accept ∘ f a)
  rw [← Measure.map_map ha hf.of_uncurry_left,hl]

end ParticleReview.Location
