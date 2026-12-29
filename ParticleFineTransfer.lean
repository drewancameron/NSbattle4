module

public import ParticleFineEntrance
public import ParticleFineEarly
public import ParticleFineLate

/-! # Transfer from the first-entry clock to the physical stop

To test a stopped event at level a it suffices that a full cut at each
smaller level forces it, and that it requires a fixed positive fraction
of the cloud in each larger cut. Both requirements are pathwise. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {a c p : ℝ}

def FineTest (δ : ℕ → ℝ) (a : ℝ) (H : ∀ n, Set (Noise M.toSamplerData n)) : Prop :=
  (∀ s : ℝ, 0 < s → s < a → ∀ᶠ n in atTop, ∀ ω,
    currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) <
      s / (population n * occupancyScale n (δ n)) → ω ∈ H n) ∧
  (∀ t : ℝ, a < t → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ ω ∈ H n,
    ε ≤ strictCount M (t / (population n * occupancyScale n (δ n))) n ω
      (stopIndex M.toSamplerData n ω (δ n)) / population n)

theorem fine_transfer (hc : 0 < c) (hh : FineHazard M c)
    (hδ : ∀ n, 0 < δ n) (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ha : 0 < a) {E H : ∀ n, Set (Noise M.toSamplerData n)}
    (hE : FinePrefix M E) (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n))
      atTop (𝓝 p)) (hH : FineTest M δ a H) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (H n ∩ E n))
      atTop (𝓝 ((1-exp (-(c*a))) * p)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hlim : Tendsto (fun u : ℝ => (1-exp (-(c*(a*u)*u))) * p)
        (𝓝[<] 1) (𝓝 ((1-exp (-(c*a))) * p)) := by
      simpa only [ContinuousWithinAt,mul_one] using (show Continuous (fun u : ℝ =>
        (1-exp (-(c*(a*u)*u))) * p) by fun_prop).continuousWithinAt
        (s := Iio 1) (x := 1)
    obtain ⟨u,hx',hu,hu'⟩ := ((hlim.eventually_const_lt hx).and
      (((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    have hu' : u < 1 := hu'
    have hs := mul_pos ha hu
    have hl := (fine_entry M hc hh hδ hr hs hu hE hP).sub
      (fine_early_clear M hδ hr hs hu hu')
    rw [sub_zero] at hl
    filter_upwards [hl.eventually_const_lt hx',
      hH.1 _ hs (mul_lt_of_lt_one_right ha hu')] with n hn hfull
    refine hn.trans_le (sub_le_iff_le_add.mpr ?_)
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro ω ⟨hω,hne⟩
    rcases lt_or_ge (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)))
      (a*u / (population n * occupancyScale n (δ n))) with hq|hq
    · exact Or.inl ⟨hfull ω hq,hω⟩
    refine Or.inr ⟨?_,hq⟩
    rw [mul_comm u,← mul_assoc]
    exact (strictCount_nonneg ..).lt_of_ne (Ne.symm hne)
  · intro x hx
    have hlim : Tendsto (fun t : ℝ => (1-exp (-(c*t))) * p)
        (𝓝[>] a) (𝓝 ((1-exp (-(c*a))) * p)) :=
      (show Continuous (fun t : ℝ => (1-exp (-(c*t))) * p) by fun_prop).continuousWithinAt
    obtain ⟨t,hx',ht⟩ := ((hlim.eventually_lt_const hx).and self_mem_nhdsWithin).exists
    obtain ⟨ε,he,hneed⟩ := hH.2 t ht
    have ht' : 0 < t := ha.trans ht
    have hl := (fine_entry M hc hh hδ hr ht' zero_lt_one hE hP).add
      (fine_late M hδ hr ht' he)
    rw [add_zero,mul_one] at hl
    filter_upwards [hl.eventually_lt_const hx',hneed] with n hn hreq
    refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _)) hn
    rintro ω ⟨hω,hEω⟩
    by_cases h : ω ∈ fineEmpty M δ t 1 n
    · refine Or.inr ⟨?_,hreq _ hω⟩
      simpa only [fineEmpty,mem_ofPred_eq,mul_one,completed] using h
    exact Or.inl ⟨hEω,h⟩

end ParticleReview.Shrinking
