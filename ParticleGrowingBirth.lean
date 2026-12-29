module

public import ParticleGrowingChild
public import ParticleGrowingReveal
public import ParticleGrowingKernel

/-! # Conditional product law for the complete batch and each revealed child

In the extension of G2T.3 and G2T.19 the order for batch j+1 and the
cloud after j batches fix a single marginal law. Even conditional on the
earlier parent draws and all their attempts, this remains the marginal
law for the next slot. No reversibility or asymptotic restriction on
the width enters the conditional laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

theorem live_congr_history (j : ℕ) {ω ω' : Noise M k}
    (h0 : ω.1 = ω'.1) (h : ∀ l < j, ω.2 l = ω'.2 l) : live S k ω j = live S k ω' j := by
  induction j with
  | zero => exact h0
  | succ j ih => simp only [live, ih (fun l hl => h l (Nat.lt_succ_of_lt hl)), h j j.lt_succ_self]

def historyLive (j : ℕ) (h : History M k j) :=
  live S k (h.1, fun l => if hl : l < j then h.2.1 ⟨l,hl⟩ else
    (h.2.2,fun _ => (0,fun _ => (0,0)))) j

theorem measurable_historyLive (j : ℕ) : Measurable (historyLive S k j) := by
  apply (measurable_live S k j).comp
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro l
  by_cases hl : l < j <;> simp [hl] <;> fun_prop

theorem historyLive_eq (j : ℕ) (ω : Noise M k) :
    historyLive S k j (history M k j ω) = live S k ω j := by
  unfold historyLive
  apply live_congr_history S k j
  · rfl
  intro l hl
  simp [history,hl]

theorem measurable_live_history (j : ℕ) :
    Measurable[historyFiltration M k j] (fun ω => live S k ω j) := by
  simpa only [Function.comp_def, historyLive_eq] using!
    (measurable_historyLive S k j).comp (comap_measurable (history M k j))

private theorem draw_comp {A O U Y Z : Type*}
    [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace Z]
    (F : A → O → U → Y) (hF : Measurable (fun p : (A × O) × U => F p.1.1 p.1.2 p.2))
    {X : Z → A} {o : Z → O} {u : Z → U} (hX : Measurable X) (ho : Measurable o)
    (hu : Measurable u) :
    Measurable (fun a => F (X a) (o a) (u a)) :=
  hF.comp ((hX.prodMk ho).prodMk hu)

theorem measurable_draw_comp {A : Type*} [MeasurableSpace A]
    {X : A → Label n → Point d} {o : A → OrderCode n} {u : A → Block M k}
    (hX : Measurable X) (ho : Measurable o) (hu : Measurable u) :
    Measurable (fun a => draw S k (X a) (o a) (u a)) :=
  draw_comp (draw S k) (measurable_draw S k) hX ho hu

private def histDraw (j : ℕ) (p : History M k j × Block M k) :=
  draw S k (historyLive S k j p.1) p.1.2.2 p.2

private theorem measurable_histDraw (j : ℕ) : Measurable (histDraw S k j) :=
  measurable_draw_comp S k ((measurable_historyLive S k j).comp measurable_fst)
    measurable_fst.snd.snd measurable_snd

private theorem histDraw_birth (j : ℕ) (ω : Noise M k) (i : Slot k) :
    birth S k ω (j+1) i = histDraw S k j (history M k j ω,(ω.2 j).2 i) := by
  simp only [histDraw, historyLive_eq]
  rfl

/-- A single exceptional set for the entire conditional measure on the
vector of newborn positions. -/
theorem condDistrib_birth (j : ℕ) :
    (fun ω => condDistrib (fun ξ => birth S k ξ (j+1)) (history M k j)
      (runLaw M k) (history M k j ω)) =ᵐ[runLaw M k]
      fun ω => Measure.pi (fun _ : Slot k => childLaw S k (live S k ω j) (ω.2 j).1) := by
  have h := conditional_pi (X := history M k j) (Q := blockLaw M k)
    (W := fun ω => birth S k ω (j+1)) (U := fun ω => (ω.2 j).2)
    (history_fresh_preserving M k j) (measurable_histDraw S k j) (histDraw_birth S k j)
  simpa only [histDraw,historyLive_eq] using! h

/-- Earlier blocks include every earlier parent choice and the full
stream of attempts for that slot. -/
theorem condDistrib_child (j : ℕ) (i : Slot k) :
    let H := childHistory M k j i
    (fun ω => condDistrib (fun ξ => birth S k ξ (j+1) i) H (runLaw M k) (H ω)) =ᵐ[runLaw M k]
      fun ω => childLaw S k (live S k ω j) (ω.2 j).1 := by
  intro H
  obtain ⟨ν,hν,hp⟩ := childHistory_fresh_preserving M k j i
  let F (p : ChildHistory M k j i × Block M k) := histDraw S k j (p.1.1,p.2)
  have hF : Measurable F := (measurable_histDraw S k j).comp (measurable_fst.fst.prodMk measurable_snd)
  have h := conditional_map (X := H) (U := fun ω => (ω.2 j).2 i)
    (W := fun ω => birth S k ω (j+1) i) hp hF (fun ω => histDraw_birth S k j ω i)
  have he ω z : F (H ω,z) = draw S k (live S k ω j) (ω.2 j).1 z := by
    change histDraw S k j (history M k j ω,z) = _
    rw [histDraw,historyLive_eq]
    rfl
  simpa only [he, childLaw] using h

theorem condExp_birth_history (j : ℕ)
    {f : History M k j × (Slot k → Point d) → ℝ} (hf : BB f) :
    (runLaw M k)[fun ω => f (history M k j ω,birth S k ω (j+1)) |
      historyFiltration M k j] =ᵐ[runLaw M k] fun ω =>
        ∫ y, f (history M k j ω,y) ∂Measure.pi
          (fun _ : Slot k => childLaw S k (live S k ω j) (ω.2 j).1) := by
  have hm : Measurable (history M k j) := (history_fresh_preserving M k j).measurable.fst
  have hy := measurable_birth S k (j+1)
  obtain ⟨C,hC⟩ := hf.bound
  have hi : Integrable (fun ω => f (history M k j ω,birth S k ω (j+1))) (runLaw M k) :=
    .of_bound (hf.meas.comp (hm.prodMk hy)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  refine (condExp_prod_ae_eq_integral_condDistrib hm hy.aemeasurable hf.meas.stronglyMeasurable hi).trans ?_
  filter_upwards [condDistrib_birth S k j] with ω hω
  rw [hω]

theorem condExp_child_history (j : ℕ) (i : Slot k)
    {f : ChildHistory M k j i × Point d → ℝ} (hf : BB f) :
    let H := childHistory M k j i
    (runLaw M k)[fun ω => f (H ω,birth S k ω (j+1) i) |
      childFiltration M k (childIndex k j i)] =ᵐ[runLaw M k] fun ω =>
        prediction S k (live S k ω j) (ω.2 j).1 (fun y => f (H ω,y)) := by
  intro H
  rw [childFiltration_index]
  obtain ⟨_,_,hp⟩ := childHistory_fresh_preserving M k j i
  have hm : Measurable H := hp.measurable.fst
  have hy : Measurable (fun ω => birth S k ω (j+1) i) :=
    (measurable_pi_apply i).comp (measurable_birth S k (j+1))
  obtain ⟨C,hC⟩ := hf.bound
  have hi : Integrable (fun ω => f (H ω,birth S k ω (j+1) i)) (runLaw M k) :=
    .of_bound (hf.meas.comp (hm.prodMk hy)).aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  refine (condExp_prod_ae_eq_integral_condDistrib hm hy.aemeasurable hf.meas.stronglyMeasurable hi).trans ?_
  filter_upwards [condDistrib_child S k j i] with ω hω
  rw [hω]
  rfl

theorem condExp_child (j : ℕ) (i : Slot k) {f : Point d → ℝ} (hf : BB f) :
    (runLaw M k)[fun ω => f (birth S k ω (j+1) i) |
      childFiltration M k (childIndex k j i)] =ᵐ[runLaw M k] fun ω =>
        prediction S k (live S k ω j) (ω.2 j).1 f :=
  condExp_child_history S k j i (hf.comp measurable_snd)

end ParticleReview.Growing
