module

public import ParticleSectionRoot
public import ParticleSectionTrim
import all ParticleSectionTotal
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # A uniform first moment for the prediction minus the live mean

For a deterministic event index, two deterministic masks suffice to
control the live mean. Together with the prediction this gives three
applications of the root bound. The constants precede the choice of
mark and event index.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

theorem integral_of_root_tail {T : Type} [MeasurableSpace T] {ρ : Measure T}
    [IsProbabilityMeasure ρ] {Y : T → ℝ} (hi : Integrable Y ρ)
    {A K : ℝ} (ha : 0 < A) (hk : 1 ≤ K)
    (ht : ∀ v : ℝ, 0 ≤ v → ρ.real {x | A * (1+v) < |Y x|} ≤ K * exp (-v)) :
    (∫ x, |Y x| ∂ρ) ≤ K * exp 1 * A := by
  have hu (t : ℝ) : ρ.real {x | t < |Y x| / A} ≤ K * exp 1 * exp (-t) := by
    rw [mul_assoc,← Real.exp_add]
    rcases le_total t 1 with h|h
    · exact measureReal_le_one.trans
        (one_le_mul_of_one_le_of_one_le hk (Real.one_le_exp (by linarith)))
    rw [show 1 + -t = -(t-1) by ring]
    refine (measureReal_mono ?_).trans (ht (t-1) (sub_nonneg.mpr h))
    intro x hx
    change A * (1 + (t-1)) < |Y x|
    rw [show 1 + (t-1) = t by ring]
    exact (lt_div_iff₀' ha).mp hx
  rw [← div_le_iff₀ ha, ← integral_div]
  rw [(hi.abs.div_const A).integral_eq_integral_meas_lt
    (ae_of_all _ fun _ => div_nonneg (abs_nonneg _) ha.le)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    ((integrableOn_exp_neg_Ioi 0).const_mul (K * exp 1)) (ae_of_all _ hu)).trans_eq ?_
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem live_measurable (hf : Measurable f) (_hb : ∀ x, |f x| ≤ 1) (n j : ℕ) :
    Measurable (fun ζ : DirectNoise X Ω n => sqrt (population n) *
      (directPrediction μ z F f (Slice.past z F j ζ).2 -
        History.liveMean f n j (directHistory z F n ζ))) :=
  (((measurable_directPrediction μ S.rank S.draw hf n).comp
    (Slice.measurable_past S.rank S.draw n j).snd).sub
      ((History.measurable_liveMean hf n j).comp
        (measurable_directHistory S.rank S.draw n))).const_mul _

theorem live_integrable (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n j : ℕ) :
    Integrable (fun ζ => sqrt (population n) *
      (directPrediction μ z F f (Slice.past z F j ζ).2 -
        History.liveMean f n j (directHistory z F n ζ))) (directLaw π μ n) := by
  refine .of_bound (S.live_measurable hf hb n j).aestronglyMeasurable
    (sqrt (population n) * (1+1)) (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_directPrediction_le μ z F hb _) (Growing.live_bound hb j _)))
      (Real.sqrt_nonneg _)

/-- One tail bound for each deterministic index and deterministic mark. -/
theorem live_tail (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n j : ℕ, j ≤ NestedSampling.completed n H → ∀ v : ℝ, 0 ≤ v →
        (directLaw π μ n).real {ζ | A * (1+v) < |sqrt (population n) *
          (directPrediction μ z F f (Slice.past z F j ζ).2 -
            History.liveMean f n j (directHistory z F n ζ))|} ≤ 42 * exp (-v) := by
  obtain ⟨C,hC,hc⟩ := S.root hH
  have hd : 0 < driftFactor H := by unfold driftFactor; positivity
  refine ⟨(5 * driftFactor H + 2) * C, by positivity, fun {f} hf hb n j hj v hv => ?_⟩
  let M := C * (1+v) * sqrt (population n)
  let bad (g : X → ℝ) := {ζ : DirectNoise X Ω n | ¬ RootGood π z F g n H M ζ}
  have hmask (g : X → ℝ) (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) :
      (directLaw π μ n).real (bad (fun x => if z x < radius n j then g x else 0)) ≤
        14 * exp (-v) := by
    have hm : Measurable (fun x => if z x < radius n j then g x else 0) :=
      Measurable.ite (measurableSet_lt S.rank measurable_const) hg measurable_const
    have bm (x) : |if z x < radius n j then g x else 0| ≤ 1 := by split; exact bg _; simp
    refine (measureReal_mono ?_).trans (hc hm bm n v hv)
    exact fun _ h he => h he.1
  have hm := hmask f hf hb
  have h1 := hmask (fun _ => 1) measurable_const (by simp)
  have hp := hc hf hb n v hv
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans ((add_le_add hp
      ((measureReal_union_le _ _).trans (add_le_add hm h1))).trans_eq (by ring)))
  filter_upwards [S.ordered n] with ζ ho
  intro hζ
  by_contra h
  have ht : |directPrediction μ z F f (Slice.past z F j ζ).2 - inflow π z n j f| ≤
      5 * driftFactor H * M / population n := by
    by_contra he
    exact h (.inl (fun hx => he (hx.2 j hj)))
  have hr (g : X → ℝ) (hbad : ζ ∉ bad g) :
      |recordSum z g (Slice.past z F j ζ) - fluid π z n j g| ≤ M :=
    ((not_not.mp hbad) j hj).1
  have hl := (ho j).trim S.rank S.uniform hb
    (hr _ (fun he => h (.inr (.inl he)))) (hr _ (fun he => h (.inr (.inr he))))
  rw [abs_sub_comm] at hl
  have hn : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hn
  apply not_lt_of_ge _ hζ
  rw [abs_mul,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add ht hl)) hs.le).trans_eq ?_
  unfold M
  field_simp
  rw [Real.sq_sqrt hn.le]

/-- Uniform L¹ control of the scaled conditional drift of a completed total. -/
theorem live_bound (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n j : ℕ, j ≤ NestedSampling.completed n H →
        (∫ ζ, |sqrt (population n) *
          (directPrediction μ z F f (Slice.past z F j ζ).2 -
            History.liveMean f n j (directHistory z F n ζ))| ∂directLaw π μ n) ≤ C := by
  obtain ⟨A,ha,ht⟩ := S.live_tail hH
  exact ⟨42 * exp 1 * A, by positivity, fun {f} hf hb n j hj =>
    integral_of_root_tail (S.live_integrable hf hb n j) ha (by norm_num : (1:ℝ) ≤ 42)
      (ht hf hb n j hj)⟩

end SectionRun
end ParticleReview.Growing
