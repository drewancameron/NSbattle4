module

public import ParticleModerateBracketRecord
public import DriftCoordinateMoment

/-! # Uniform exponential concentration of original survivor predictions -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate

variable {d : ℕ} {H ε : ℝ}

private theorem unit_drift (M : Model d) (hH : 0 ≤ H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hε : 0 < ε) :
    ∀ᶠ z in exponentialRows M, ∀ t ∈ Icc 0 H,
      |recordPredictiveDrift M H z.1 z.2 t f| < ε*sqrt (population z.1) := by
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hm (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have hb (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,bf]
  let b := wordOrbitDriftCoefficient H
  let η := ε/(b+2)
  have hbp : 0 < b := by unfold b wordOrbitDriftCoefficient; positivity
  have hη : 0 < η := by unfold η; positivity
  let U (n : ℕ) (ω : Noise M.toSamplerData n) :=
    ⨆ s : ClockInterval H, wordOrbitRecord M F 1 n ω s
  let A (n : ℕ) (ω : Noise M.toSamplerData n) :=
    sqrt (population n)*historicalAtomMaximum M n ⌈population n*H⌉₊ ω
  obtain ⟨B,hB,hw⟩ := bracket_record_moment (m := 2) M hH 1
  obtain ⟨C,hC,ha⟩ := atom_moment M hH
  have hu := coarse_of_moments (M := M) (X := U) hB
    (fun n p hp hnp => hw n p hp hnp F hm hb 0 rfl) hη
  have hv := coarse_of_moments (M := M) (X := A) hC ha hη
  filter_upwards [hu,hv,(population_atTop M).eventually (eventually_ge_atTop (3/η))]
    with z hU hA hn
  intro t ht
  let N := population z.1
  have hN : 0 < N := by unfold N population; positivity
  have h3 : 3/sqrt N ≤ η*sqrt N := by
    rw [div_le_iff₀ (by positivity : 0 < sqrt N),mul_assoc,Real.mul_self_sqrt hN.le]
    exact (div_le_iff₀' hη).mp hn
  let w : WordOrbitIndex 2 0 := ⟨1,[],le_rfl⟩
  have hD := abs_recordPredictiveDrift_wordOrbit_le M hm hb 0 rfl w z.2 ht
  have he : wordOrbitTest M F w = f := by simp [wordOrbitTest,wordTest,w,F]
  rw [he] at hD
  have hw' : wordOrbitRecord M F 1 z.1 z.2 t ≤ U z.1 z.2 := le_ciSup
    (f := fun s : ClockInterval H => wordOrbitRecord M F 1 z.1 z.2 s)
    ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hm hb 1 z.1 z.2 s.2).2⟩
    (⟨t,ht⟩ : ClockInterval H)
  apply hD.trans_lt
  change b*_+(A z.1 z.2+3/sqrt N) < _
  have hmain := mul_lt_mul_of_pos_left (hw'.trans_lt ((le_abs_self _).trans_lt hU)) hbp
  have heq : η*(b+2) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hmain,h3,(le_abs_self _).trans_lt hA,congrArg (· * sqrt N) heq]

/-- The horizon used for the drift bound is longer by one to retain
the actual next prediction at a terminal grid point. -/
theorem prediction (M : Model d) (hH : 0 ≤ H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hε : 0 < ε) :
    ∀ᶠ z in exponentialRows M, ∀ t ∈ Icc 0 H,
      |survivorBirthMean M.toSamplerData (live M.toSamplerData z.1 z.2 (completed z.1 t))
        (z.2.2 (completed z.1 t)).1 f - fluidLiveMean M t f| < ε := by
  obtain ⟨B,hB⟩ := bf
  let C := B+1
  have hc : 0 < C := by unfold C; linarith [(abs_nonneg _).trans (hB 0)]
  let g := fun x => f x / C
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = f x/C from rfl,abs_div,abs_of_pos hc,div_le_one hc]
    exact (hB x).trans (le_add_of_nonneg_right zero_le_one)
  have he (x) : C*g x = f x := by unfold g; field_simp
  filter_upwards [unit_drift M (by linarith : 0 ≤ H+1) g (hf.div_const C) bg
    (div_pos hε hc)] with z hz
  intro t ht
  have hd := hz t ⟨ht.1,by linarith [ht.2]⟩
  have hm := recordPredictiveDrift_const_mul M (H+1) z.1 z.2 t g C
  simp_rw [he] at hm
  have hr : 0 < sqrt (population z.1) := by unfold population; positivity
  have hx : |recordPredictiveDrift M (H+1) z.1 z.2 t f| < ε*sqrt (population z.1) := by
    rw [hm,abs_mul,abs_of_pos hc]
    exact (mul_lt_mul_of_pos_left hd hc).trans_eq (by field_simp)
  have hne : t ≠ H+1 := by linarith [ht.2]
  rw [recordPredictiveDrift,ite_eq_right (fun h => hne h.1),abs_mul,abs_of_pos hr,mul_comm ε] at hx
  exact (mul_lt_mul_iff_right₀ hr).mp hx

/-- Original Gaussian predictions with all actual ties, uniformly
including the next prediction at the closed right endpoint. -/
theorem prediction_exponential (M : Model d) (hH : 0 ≤ H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      ∃ t ∈ Icc 0 H, ε ≤ |survivorBirthMean M.toSamplerData
        (live M.toSamplerData n ω (completed n t)) (ω.2 (completed n t)).1 f -
          fluidLiveMean M t f|} ≤ Real.exp (-c * population n) := by
  simpa only [not_forall,not_lt,exists_prop] using
    exponentialRows_bound (prediction M hH f hf bf hε)

end ParticleReview.Moderate
