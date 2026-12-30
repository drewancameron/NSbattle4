module

public import ParticlePoolTracking
public import ParticleLocationPath
public import ParticleLocationRead

/-! # A single independent pool draw at each deletion

The direct event consists of the fresh deletion order, the parent slot and
one draw from μ. Its output is a birth, so no additional rank test is
applied. Equality of the conditional birth laws implies equality of the
whole labelled history, including the order and parent slot at every step. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Pool
open Menu Location
variable {d n : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

abbrev DirectEvent (Ω : Type*) (n : ℕ) := OrderCode n × Fin (n+1) × Ω

def directEventLaw (μ : Measure Ω) (n : ℕ) : Measure (DirectEvent Ω n) :=
  (uniformFinite (OrderCode n)).prod ((uniformFinite (Fin (n+1))).prod μ)

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (directEventLaw μ n) := by
  unfold directEventLaw
  infer_instance

abbrev DirectNoise (E Ω : Type*) (n : ℕ) := (Label n → E) × (ℕ → DirectEvent Ω n)

def directLaw (π : Measure E) (μ : Measure Ω) (n : ℕ) : Measure (DirectNoise E Ω n) :=
  (Measure.pi fun _ : Label n => π).prod (Measure.infinitePi fun _ : ℕ => directEventLaw μ n)

instance (π : Measure E) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (directLaw π μ n) := by
  unfold directLaw
  infer_instance

def directUpdate (z : E → ℝ) (F : ℝ → E → Ω → E) (_k : ℕ) (X : Label n → E)
    (b : DirectEvent Ω n) : (Label n → E) × OrderCode n × Fin (n+1) :=
  let v := victimRank z X b.1
  let x := X (v.succAbove b.2.1)
  (Function.update X v (F (cut z X b.1) x b.2.2),b.1,b.2.1)

def directHistory (z : E → ℝ) (F : ℝ → E → Ω → E) (n : ℕ) :
    DirectNoise E Ω n → History E n := path (directUpdate z F)

variable {M : Model d} {π : Measure E} {μ : Measure Ω} {z : E → ℝ}
    {F : ℝ → E → Ω → E} {ι : Type} [MeasurableSpace ι] {K : ι → Fin M.T → Kernel E E}
    (D : Lift M π z K) (C : Selector E ι)

private theorem measurable_replace {Λ : Type*} [MeasurableSpace Λ]
    {X : Λ → Label n → E} {v : Λ → Label n} {x : Λ → E} (hX : Measurable X)
    (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun t => Function.update (X t) (v t) (x t)) := by
  apply Measurable.of_eval
  intro j
  simp only [Function.update_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_const hv) hx hX.eval

theorem measurable_directUpdate (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2)) (n k : ℕ) :
    Measurable (Function.uncurry (directUpdate (n := n) z F k)) := by
  let Λ := (Label n → E) × DirectEvent Ω n
  have hv : Measurable (fun t : Λ => victimRank z t.1 t.2.1) :=
    (measurable_victimRank hz n).comp (measurable_fst.prodMk measurable_snd.fst)
  have hi := (Measurable.of_discrete (f := fun q : Label n × Fin (n+1) =>
    q.1.succAbove q.2)).comp (hv.prodMk measurable_snd.snd.fst)
  have hw := hz.comp (Mix.measurable_select measurable_fst hv)
  exact (measurable_replace measurable_fst hv (hF.comp (hw.prodMk
    ((Mix.measurable_select measurable_fst hi).prodMk measurable_snd.snd.snd)))).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst)

theorem measurable_directHistory (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2)) (n : ℕ) :
    Measurable (directHistory z F n) :=
  measurable_path (measurable_directUpdate hz hF n)

def nativeUpdate (k : ℕ) (X : Label n → E) (b : EventNoise M.toSamplerData n) :
    (Label n → E) × OrderCode n × Fin (n+1) :=
  (Function.update X (victimRank z X b.1) (D.targetEventBirth C k X b),b.1,b.2.1)

theorem measurable_nativeUpdate [D.Joint] (n k : ℕ) :
    Measurable (Function.uncurry (nativeUpdate (n := n) D C k)) :=
  (measurable_replace measurable_fst (D.measurable_targetVictim C k measurable_fst
    measurable_snd.fst) (D.measurable_targetEventBirth C k measurable_fst measurable_snd)).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst)

theorem path_native (n : ℕ) :
    path (nativeUpdate (n := n) D C) = nativeHistory D C n := by
  funext ζ k
  have he : pathState (nativeUpdate D C) ζ k = D.targetLive C n ζ k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pathState,nativeUpdate,ih,Lift.targetLive]
  simp only [path,nativeUpdate,nativeHistory,he]

/-- Conditional birth law for every cloud, deletion order and seed. -/
def WalkLaw (μ : Measure Ω) (F : ℝ → E → Ω → E) : Prop :=
  ∀ n k (X : Label n → E) o x,
    (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
      ((D.presentation (C.c n k X o)).walk (1 - cut z X o) x) = μ.map (F (cut z X o) x)

variable [D.Joint] [IsProbabilityMeasure μ]

theorem update_law (k : ℕ) (X : Label n → E)
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2)) (hl : WalkLaw D C μ F) :
    (eventLaw M.toSamplerData n).map (nativeUpdate D C k X) =
      (directEventLaw μ n).map (directUpdate z F k X) := by
  have hz : Measurable z := by
    rw [← D.rank_eq (C.c n k X 0)]
    exact (D.presentation _).measurable_rank
  have hn : Measurable (nativeUpdate D C k X) := (measurable_nativeUpdate D C n k).of_uncurry_left
  have hd : Measurable (directUpdate z F k X) :=
    (measurable_directUpdate hz hF n k).of_uncurry_left
  rw [eventLaw,directEventLaw]
  refine map_prod_eq _ _ _ hn hd fun o => ?_
  refine map_prod_eq _ _ _ (hn.comp measurable_prodMk_left) (hd.comp measurable_prodMk_left)
    fun i => ?_
  let v := victimRank z X o
  let p := C.c n k X o
  let x := X (v.succAbove i)
  let w := z (X v)
  let H := fun y => (Function.update X v y,o,i)
  have hH : Measurable H := (measurable_replace measurable_const measurable_const
    measurable_id).prodMk measurable_const
  have ha : Measurable ((D.presentation p).walk (1-w) x) :=
    (D.presentation p).measurable_walk measurable_const measurable_const measurable_id
  have hb : Measurable (F w x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (Measure.pi fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw).map
    (H ∘ (D.presentation p).walk (1-(D.presentation p).rank (X v)) x) = μ.map (H ∘ F w x)
  rw [D.rank_eq,← Measure.map_map hH ha,← Measure.map_map hH hb]
  exact congrArg (Measure.map H) (hl n k X o x)

theorem history_law [IsProbabilityMeasure π]
    (hF : Measurable (fun t : ℝ × E × Ω => F t.1 t.2.1 t.2.2)) (hl : WalkLaw D C μ F) (n : ℕ) :
    IdentDistrib (nativeHistory D C n) (directHistory z F n)
      (targetLaw M π n) (directLaw π μ n) := by
  have hz : Measurable z := by
    rw [← D.rank_eq (C.c n 0 (fun _ => D.encode 0) 0)]
    exact (D.presentation _).measurable_rank
  refine ⟨(measurable_nativeHistory D C n).aemeasurable,
    (measurable_directHistory hz hF n).aemeasurable,?_⟩
  rw [← path_native]
  exact path_law (Measure.pi fun _ : Label n => π) (eventLaw M.toSamplerData n)
    (directEventLaw μ n) (measurable_nativeUpdate D C n)
    (measurable_directUpdate hz hF n) (fun k X => update_law D C k X hF hl)

end ParticleReview.Pool
