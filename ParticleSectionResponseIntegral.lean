module

public import ParticleSectionResponseAverage
public import ParticleSectionResponseField
public import ParticleSectionResponseStep
import Mathlib.MeasureTheory.Function.Floor

/-! # Integration of the response error

The exceptional probability can be estimated separately for each
deterministic time. The record grows at most linearly in the population
on each stream, so an inverse population tail suffices on the root scale. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K : ℝ}

private theorem measurable_step_error {U : Type} [MeasurableSpace U]
    {R : ℝ × U → ℝ} {P : ℕ → U → ℝ} (n : ℕ) (hR : Measurable R)
    (hP : ∀ j, Measurable (P j)) :
    Measurable (Function.uncurry (fun s x => R (s,x) - P (NestedSampling.completed n s) x)) := by
  have hs : Measurable (fun q : U × ℕ => P q.2 q.1) :=
    measurable_from_prod_countable_left hP
  have hc : Measurable (NestedSampling.completed n) := (measurable_const.mul measurable_id).nat_floor
  exact hR.sub (hs.comp (measurable_snd.prodMk (hc.comp measurable_fst)))

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F) (E : SectionEquation D Q z f B H K)
include S E

theorem responseError_measurable (n : ℕ) :
    Measurable (Function.uncurry (responseError (n := n) π μ z F f B H)) := by
  exact measurable_step_error n (S.response_field E.measurable n) (S.responseStep_measurable E n)

theorem responseError_bound {n : ℕ} (s : ℝ) (hs : s ∈ Ioc 0 H) (ζ : DirectNoise X Ω n) :
    |responseError π μ z F f B H s ζ| ≤ (2 * (1 + H) * K + 4) * population n := by
  have hn : 0 < population n := by unfold population; positivity
  have hj : (NestedSampling.completed n s : ℝ) ≤ population n * H :=
    (Nat.floor_le (mul_nonneg hn.le hs.1.le)).trans (mul_le_mul_of_nonneg_left hs.2 hn.le)
  refine (abs_sub ..).trans ((add_le_add (S.response_field_bound E.bound s ζ)
    (S.responseStep_bound E n _ ζ)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hj E.nonneg]

/-- No union over the continuum of times is used in the comparison. -/
theorem response_integral
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ s ∈ Icc 0 H,
      (directLaw π μ n).real {ζ | δ * Real.sqrt (population n) ≤
        |responseError π μ z F f B H s ζ|} ≤ 18 / population n)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε * Real.sqrt (population n) ≤ ∫ s in Ioc 0 H, |responseError π μ z F f B H s ζ|})
        atTop (𝓝 0) := by
  have hH := E.horizon
  have hK := E.nonneg
  let C := 2 * (1 + H) * K + 4
  have hC : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n => C * 18 / Real.sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  refine tendsto_order.mpr ⟨fun _ hx => .of_forall fun _ => hx.trans_le measureReal_nonneg,
    fun c hc => ?_⟩
  let δ := c * ε / (2 * (H + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hp δ hδ,ht'.eventually_lt_const hδ] with n hn hsmall
  have hN : 0 < population n := by unfold population; positivity
  have hr := Real.sqrt_pos.mpr hN
  have hbound := response_average (directLaw π μ n) hH (responseError π μ z F f B H)
    (S.responseError_measurable E n) (S.responseError_bound E)
    (fun s hs => hn s ⟨hs.1.le,hs.2⟩) (mul_nonneg hδ.le hr.le) (mul_nonneg hC hN.le)
    (mul_pos hε hr)
  have he : C * population n * (18 / population n) ≤ δ * Real.sqrt (population n) := by
    rw [mul_assoc, mul_div_cancel₀ _ hN.ne']
    exact ((div_lt_iff₀ hr).mp hsmall).le
  refine hbound.trans_lt ?_
  rw [div_lt_iff₀ (mul_pos hε hr)]
  have hx : H * (δ + δ) < c * ε := by
    have hd : δ * (2 * (H + 1)) = c * ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ,hd]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hH).trans_lt
    (by simpa only [add_mul, mul_assoc] using mul_lt_mul_of_pos_right hx hr)

end SectionRun
end ParticleReview.Growing
