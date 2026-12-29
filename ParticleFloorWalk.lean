module

public import ParticleFloorEscape
import RefreshRegularity

/-! # A uniform tail estimate through a fixed number of attempts

A target cut deeper by T times the one-attempt allowance can be reached
from outside the starting cut with probability at most T times the
one-attempt tail. Rejection and strict censoring both retain the seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Real
namespace ParticleReview
variable {d : ℕ} (M : Model d)

def depthTest (s : ℝ) := {x | M.mass x < r s}.indicator (1 : Point d → ℝ)

theorem measurable_depthTest (s : ℝ) : Measurable (depthTest M s) :=
  measurable_one.indicator (measurableSet_lt M.measurable_mass measurable_const)

theorem depthTest_nonneg (s : ℝ) : 0 ≤ depthTest M s :=
  indicator_nonneg fun _ _ => zero_le_one

theorem depthTest_bound (s : ℝ) (x) : |depthTest M s x| ≤ 1 := by
  by_cases h : M.mass x < r s <;> simp [depthTest,h]

theorem depthTest_anti : Antitone (depthTest M) := by
  intro s t h x
  by_cases hx : M.mass x < r t
  · have h' : M.mass x < r s := hx.trans_le (exp_le_exp.mpr (neg_le_neg h))
    simp [depthTest,hx,h']
  · exact (indicator_of_notMem (show x ∉ {x | M.mass x < r t} from hx) _).le.trans
      (depthTest_nonneg M s x)

theorem gaussian_walk_escape :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, C ≤ s → ∀ u : ℝ, 0 ≤ u →
      ∀ (B : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (x : Point d),
      refreshProduct M (gaussianSchedule M B).moves q
        (depthTest M (s + M.T * (d*(C+u)))) x ≤ depthTest M s x + M.T * exp (-u) := by
  obtain ⟨C,hC,h⟩ := gaussian_mass_escape M
  refine ⟨C,hC,fun s hs u hu B q x => ?_⟩
  let Q := multivariateGaussian (0 : Point d) B
  let R := randomWalkKernel M Q
  let a := (d:ℝ)*(C+u)
  have ha : 0 ≤ a := by unfold a; positivity
  have hr (k) : ∀ T ∈ List.replicate k R, IsMarkovKernel T := by
    intro T ht
    rw [(List.mem_replicate.mp ht).2]
    unfold R
    infer_instance
  rw [gaussianSchedule_moves]
  generalize M.T = k
  induction k generalizing s x with
  | zero => simp [refreshProduct]
  | succ k ih =>
    have hs' := hs.trans (le_add_of_nonneg_right (a := s) ha)
    let t := s+a+k*a
    let f := refreshProduct M (List.replicate k R) q (depthTest M t)
    have hm : Measurable f := measurable_refreshProduct M _ (hr k) q (measurable_depthTest M _)
    have hb : ∀ y, |f y| ≤ 1 := abs_refreshProduct_le M _ (hr k) q (depthTest_bound M _)
    have hf (y) : f y ≤ depthTest M (s+a) y + k*exp (-u) := ih _ hs' y
    rw [List.replicate_succ,Nat.cast_succ,add_comm (k:ℝ),add_mul,one_mul,← add_assoc]
    change refreshStep M (randomWalkKernel M Q) q f x ≤ _
    by_cases hx : M.mass x < r s
    · refine ((le_abs_self _).trans (abs_refreshStep_le M _ q hb x)).trans ?_
      simp only [depthTest,mem_ofPred_eq,hx,indicator_of_mem,Pi.one_apply]
      exact le_add_of_nonneg_right (by positivity)
    have hx' : ¬ M.mass x < r (s+a) := fun hh =>
      hx (hh.trans_le (exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right ha))))
    have hfx := hf x
    simp [depthTest,hx'] at hfx
    let U := {z | M.mass (x+z) < r (s+a)}
    have hmU : MeasurableSet U :=
      measurableSet_lt (M.measurable_mass.comp (measurable_const_add x)) measurable_const
    let g := U.indicator (1 : Point d → ℝ)
    have hg : Integrable g Q := (integrable_const _).indicator hmU
    have hp : Integrable (fun z => attemptPayoff M q f (x,z)) Q :=
      .of_bound ((measurable_attemptPayoff M q hm).comp measurable_prodMk_left).aestronglyMeasurable
        1 (ae_of_all _ fun z => abs_attemptPayoff_le M q hb (x,z))
    rw [refreshStep_randomWalkKernel M Q q f hm hb]
    calc
      _ ≤ ∫ z, g z + k * exp (-u) ∂Q := by
        apply integral_mono hp (hg.add (integrable_const _))
        intro z
        let α := massAcceptance M q x (x+z)
        have hα : α ∈ Icc 0 1 := massAcceptance_mem_Icc ..
        have hz : f (x+z) ≤ g z + k * exp (-u) := by
          simpa only [depthTest,indicator,g,U,mem_ofPred_eq,Pi.one_apply] using hf (x+z)
        have hn : 0 ≤ g z := indicator_nonneg (fun _ _ => zero_le_one) _
        change α * f (x+z) + (1-α)*f x ≤ g z + k * exp (-u)
        nlinarith [mul_le_mul_of_nonneg_left hz hα.1,
          mul_le_mul_of_nonneg_left hfx (sub_nonneg.mpr hα.2),
          mul_le_mul_of_nonneg_right hα.2 hn]
      _ ≤ _ := by
        rw [integral_add hg (integrable_const _),integral_const,probReal_univ,one_smul,
          show g = U.indicator (1 : Point d → ℝ) from rfl,integral_indicator_one hmU]
        have he : Q.real U ≤ exp (-u) := h s hs u hu B x (le_of_not_gt hx)
        linarith [show 0 ≤ depthTest M s x from depthTest_nonneg M s x]

end ParticleReview
