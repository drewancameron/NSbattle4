module

public import ParticleMenuCoupling
public import ParticleMenuFeature
public import ParticleMenuThreshold
public import ParticleMenuChoice

/-! # A physical menu selector based on the survivor variance

The target law ranks the labelled cloud, removes the first worst label
in the fresh order, and computes the variance of a bounded feature using
all N−1 remaining labels. No proposal or seed enters the decision. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.Menu

variable {d n : ℕ} {E : Type*} [MeasurableSpace E] {z f : E → ℝ}

theorem measurable_victimRank (hz : Measurable z) (n : ℕ) :
    Measurable (fun p : (Label n → E) × OrderCode n => victimRank z p.1 p.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro o
  let σ := decodeOrder n o
  let values (X : Label n → E) (i : Label n) := 1 - z (X (σ i))
  let minimum (X : Label n → E) := Finset.univ.inf' Finset.univ_nonempty (values X)
  let ties (X : Label n → E) := Finset.univ.filter (fun i => values X i = minimum X)
  have hv (i : Label n) : Measurable (fun X => values X i) :=
    measurable_const.sub (hz.comp (measurable_pi_apply _))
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

def physicalMean (z f : E → ℝ) (X : Label n → E) (o : OrderCode n) : ℝ :=
  (∑ j : Fin (n+1), f (X ((victimRank z X o).succAbove j))) / (n+1:ℝ)

def physicalSpread (z f : E → ℝ) (X : Label n → E) (o : OrderCode n) : ℝ :=
  physicalMean z (fun x => f x ^ 2) X o - physicalMean z f X o ^ 2

theorem measurable_physicalMean (hz : Measurable z) (hf : Measurable f) (n : ℕ) :
    Measurable (fun p : (Label n → E) × OrderCode n => physicalMean z f p.1 p.2) := by
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro j _
  have hi : Measurable (fun p : (Label n → E) × OrderCode n =>
      (victimRank z p.1 p.2).succAbove j) :=
    (show Measurable (fun i : Label n => i.succAbove j) from .of_discrete).comp
      (measurable_victimRank hz n)
  exact hf.comp ((measurable_from_prod_countable_left
    (f := fun q : (Label n → E) × Label n => q.1 q.2) measurable_pi_apply).comp
      (measurable_fst.prodMk hi))

theorem measurable_physicalSpread (hz : Measurable z) (hf : Measurable f) (n : ℕ) :
    Measurable (fun p : (Label n → E) × OrderCode n => physicalSpread z f p.1 p.2) :=
  (measurable_physicalMean hz (hf.pow_const 2) n).sub
    ((measurable_physicalMean hz hf n).pow_const 2)

namespace Lift

variable {M : Model d} {π : Measure E} {ι : Type} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K)
  (C : Selector E ι)

/-- On the coupling event the physical feature variance on the encoded
cloud uses exactly the surviving labels of the smooth row. -/
theorem physicalSpread_agreement {ω : Noise M.toSamplerData n} (h : D.Agreement C n ω)
    (f : E → ℝ) (k : ℕ) :
    physicalSpread z f (D.encode ∘ (D.rule C).live n ω k) (ω.2 k).1 =
      spread M (f ∘ D.encode) ((D.rule C).live n ω k) (ω.2 k).1 := by
  have hv := h.victim k
  rw [h.live k] at hv
  simp only [physicalSpread, physicalMean, hv, spread, survivor, Function.comp_apply]

variable [MeasurableEq E] [Nonempty ι]

theorem physicalSpread_lln {H s : ℝ} (hs : s ∈ Ioo 0 H)
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |physicalSpread z f (D.encode ∘ (D.rule C).live n ω (completed n s))
        (ω.2 (completed n s)).1 - fluidSpread M (f ∘ D.encode) s|}) atTop (𝓝 0) := by
  obtain ⟨U,hU⟩ := D.rule_inputs C H
  have hd := spread_lln (D.rule C) (family D.schedule D.reversible) U hU hs
    (hf.comp D.measurable_encode) (fun x => hb (D.encode x)) ε hε
  refine hd.congr fun n => measure_congr ?_
  filter_upwards [D.agreement_ae C n] with ω hω
  simp only [D.physicalSpread_agreement C hω]

end Lift

/-- The strict gate chooses the second menu entry above the threshold.
At equality it keeps the first entry. -/
def switch (z : E → ℝ) (hz : Measurable z) (f : E → ℝ) (hf : Measurable f)
    (b : ℝ) : Selector E Bool where
  c _ _ X o := gate b (physicalSpread z f X o)
  measurable n _ := (measurable_gate b).comp (measurable_physicalSpread hz hf n)

namespace Lift
variable {M : Model d} {π : Measure E} {K : Bool → Fin M.T → Kernel E E}
  (D : Lift M π z K) {B b : ℝ}

/-- The reference menu index is determined by the fluid variance. -/
def switchClock (f : E → ℝ) (b s : ℝ) : Bool := gate b (fluidSpread M (f ∘ D.encode) s)

theorem continuous_fluidSpread (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Continuous (fluidSpread M (f ∘ D.encode)) := by
  have hm := hf.comp D.measurable_encode
  have hq (x : Point d) : |(f ∘ D.encode) x ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
  exact (continuous_fluidLiveMean_borel M (hm.pow_const 2) hq).sub
    ((continuous_fluidLiveMean_borel M hm (fun x => hb (D.encode x))).pow 2)

theorem measurable_switchClock (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (b : ℝ) :
    Measurable (D.switchClock f b) :=
  (measurable_gate b).comp (D.continuous_fluidSpread hf hb).measurable

theorem switchClock_grid (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s)
    (hne : fluidSpread M (f ∘ D.encode) s ≠ b) :
    ∀ᶠ n in atTop, D.switchClock f b ((completed n s : ℝ) / population n) = D.switchClock f b s := by
  have ht := ((D.continuous_fluidSpread hf hb).tendsto s).comp (grid_tendsto hs)
  have hε := abs_pos.mpr (sub_ne_zero.mpr hne)
  filter_upwards [Metric.tendsto_nhds.mp ht _ hε] with n hn
  rw [Real.dist_eq] at hn
  exact Classical.byContradiction fun h => hn.not_ge (abs_le_of_gate_ne h)

theorem switchClock_gridStable (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hne : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), fluidSpread M (f ∘ D.encode) s ≠ b) :
    GridStable (D.switchClock f b) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with s hs h
  exact D.switchClock_grid hf hb (le_of_lt hs) h

variable [MeasurableEq E]

theorem switch_limit (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) (hne : fluidSpread M (f ∘ D.encode) s ≠ b) :
    let C := switch z hz f hf b
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | C.c n (completed n s) (D.encode ∘ (D.rule C).live n ω (completed n s))
        (ω.2 (completed n s)).1 ≠ D.switchClock f b s}) atTop (𝓝 0) := by
  intro C
  exact gate_limit (runLaw M.toSamplerData)
    (fun n ω => physicalSpread z f (D.encode ∘ (D.rule C).live n ω (completed n s))
      (ω.2 (completed n s)).1) (D.physicalSpread_lln C hs hf hb) hne

theorem switch_agrees (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hne : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), fluidSpread M (f ∘ D.encode) s ≠ b) :
    D.Agrees (switch z hz f hf b) (D.switchClock f b) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with s hs h
  exact D.switch_limit hz hf hb (H := s+1) ⟨hs,lt_add_one s⟩ h

/-- For almost every threshold, both rules agree with the limiting
choice at almost every positive time in their respective senses. -/
theorem switch_ae (hz : Measurable z) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∀ᵐ b ∂(volume : Measure ℝ), D.Agrees (switch z hz f hf b) (D.switchClock f b) ∧
      GridStable (D.switchClock f b) := by
  filter_upwards [ae_threshold (D.continuous_fluidSpread hf hb).measurable] with b h
  have hne := ae_restrict_of_ae (s := Ioi (0:ℝ)) h
  exact ⟨D.switch_agrees hz hf hb hne,D.switchClock_gridStable hf hb hne⟩

end Lift
end ParticleReview.Menu
