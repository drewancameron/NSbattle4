module

public import ParticleSectionPrimitiveBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A backward integral equation with a moving strict section

Iterate directly on the integrand. The difference at
each new depth is bounded by the time integral of the preceding bound.
The factorial series converges uniformly on the whole parameter space
because the iterates are zero outside the prescribed time interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {H C L s : ℝ} {R U V : ℝ → X → ℝ}

private def update (z : X → ℝ) (H : ℝ) (R U : ℝ → X → ℝ) (s : ℝ) (x : X) :=
  if s ∈ Icc 0 H then R s x + maskedStep D Q z (Real.exp (-s)) (sectionPrimitive U H s) x
  else 0

private theorem update_distance (hz : Measurable z) (R : ℝ → X → ℝ)
    (hU : Measurable (Function.uncurry U)) (hC : ∀ t x, |U t x| ≤ C)
    (hV : Measurable (Function.uncurry V)) (hL : ∀ t x, |V t x| ≤ L)
    (hs : s ∈ Icc 0 H) (b : ℝ → ℝ) (hc : Continuous b)
    (hb : ∀ t ∈ Icc 0 H, ∀ x, |U t x - V t x| ≤ b t) (x : X) :
    |update D Q z H R U s x - update D Q z H R V s x| ≤ ∫ t in s..H, b t := by
  rw [update, update, ite_eq_left hs, ite_eq_left hs, add_sub_add_left_eq_sub,
    maskedStep_sub D Q hz (measurable_sectionPrimitive hU H).of_uncurry_left
      (abs_sectionPrimitive hC H s) (measurable_sectionPrimitive hV H).of_uncurry_left
      (abs_sectionPrimitive hL H s)]
  refine abs_maskedStep_le D Q hz _ (fun y => ?_) x
  unfold sectionPrimitive
  rw [← intervalIntegral.integral_sub (sectionPrimitive_integrable hU hC s H y)
    (sectionPrimitive_integrable hV hL s H y)]
  exact intervalIntegral.norm_integral_le_of_norm_le (f := fun t => U t y - V t y)
    hs.2 (ae_of_all _ fun t ht =>
      hb t ⟨hs.1.trans ht.1.le,ht.2⟩ y) (hc.intervalIntegrable s H)

private def depth (H C : ℝ) (k : ℕ) (s : ℝ) := C * ((H - s)^k / k.factorial)

private theorem depth_succ (H C : ℝ) (k : ℕ) (s : ℝ) :
    (∫ t in s..H, depth H C k t) = depth H C (k+1) s := by
  unfold depth
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x => x^k), integral_pow]
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem picard_limit (A : ℕ → ℝ → X → ℝ) (h0 : ∀ s x, A 0 s x = 0)
    (hm : ∀ k, Measurable (Function.uncurry (A k)))
    (hd : ∀ k s x, |A (k+1) s x - A k s x| ≤ C * (H^k / k.factorial)) :
    ∃ B : ℝ → X → ℝ, Measurable (Function.uncurry B) ∧
      (∀ s x, |B s x| ≤ C * Real.exp H) ∧
      TendstoUniformly (fun k => Function.uncurry (A k)) (Function.uncurry B) atTop := by
  let F (k : ℕ) (p : ℝ × X) := A (k+1) p.1 p.2 - A k p.1 p.2
  let B (s : ℝ) (x : X) := ∑' k, F k (s,x)
  have hsum := (Real.summable_pow_div_factorial H).mul_left C
  have he : (fun n p => ∑ k ∈ Finset.range n, F k p) =
      fun n => Function.uncurry (A n) := by
    funext n p
    rw [show (∑ k ∈ Finset.range n, F k p) = A n p.1 p.2 - A 0 p.1 p.2 from
      Finset.sum_range_sub (fun i => A i p.1 p.2) n, h0, sub_zero]
    rfl
  have hu := tendstoUniformly_tsum_nat (f := F) hsum (fun k p => hd k p.1 p.2)
  rw [he] at hu
  refine ⟨B,measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hu.tendsto_at),?_,hu⟩
  intro s x
  refine (tsum_of_norm_bounded (f := fun k => F k (s,x)) hsum.hasSum (fun k => hd k s x)).trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- A bounded jointly measurable forcing admits a backward response under
strict masked section moves. No hypothesis on the distribution of ranks
or on the size of positive sections enters this construction. -/
theorem section_picard (hz : Measurable z) (hH : 0 ≤ H)
    (hR : Measurable (Function.uncurry R)) (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 H, ∀ x, |R s x| ≤ C) :
    ∃ B : ℝ → X → ℝ, Measurable (Function.uncurry B) ∧
      (∀ s x, |B s x| ≤ C * Real.exp H) ∧
      ∀ s ∈ Icc 0 H, ∀ x,
        B s x = R s x + maskedStep D Q z (Real.exp (-s)) (sectionPrimitive B H s) x := by
  let A (k : ℕ) := (update D Q z H R)^[k] (fun _ _ => 0)
  have zero (s : ℝ) (x : X) : A 0 s x = 0 := rfl
  have succ (k : ℕ) : A (k+1) = update D Q z H R (A k) := Function.iterate_succ_apply' ..
  have reg (k : ℕ) : Measurable (Function.uncurry (A k)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t x, |A k t x| ≤ L := by
    induction k with
    | zero => exact ⟨measurable_const,0,le_rfl,fun _ _ => abs_zero.le⟩
    | succ k ih =>
      obtain ⟨hm,L,hL,hb'⟩ := ih
      rw [succ]
      refine ⟨Measurable.ite (measurable_fst measurableSet_Icc)
        (hR.add (measurable_maskedStep_param D Q hz measurable_id.neg.exp
          (measurable_sectionPrimitive hm H))) measurable_const,
        C + L * H,by positivity,?_⟩
      intro t x
      unfold update
      split
      next ht =>
        refine (abs_add_le _ _).trans (add_le_add (hb t ht x) ?_)
        refine (abs_maskedStep_le D Q hz _ (abs_sectionPrimitive hb' H t) x).trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) hL
      rw [abs_zero]
      positivity
  have diff (k : ℕ) : ∀ s ∈ Icc 0 H, ∀ x,
      |A (k+1) s x - A k s x| ≤ depth H C k s := by
    induction k with
    | zero =>
      intro s hs x
      simpa [succ,update,hs,zero,sectionPrimitive,maskedStep,Pool.sectionStep,Pool.sectionMean,depth]
        using hb s hs x
    | succ k ih =>
      intro s hs x
      obtain ⟨hm,_,_,h⟩ := reg (k+1)
      obtain ⟨hm',_,_,h'⟩ := reg k
      rw [succ k,succ (k+1),← depth_succ]
      exact update_distance D Q hz R hm h hm' h' hs _ (by unfold depth; fun_prop) ih x
  have diff' (k : ℕ) (s : ℝ) (x : X) :
      |A (k+1) s x - A k s x| ≤ C * (H^k / k.factorial) := by
    by_cases hs : s ∈ Icc 0 H
    · refine (diff k s hs x).trans ?_
      unfold depth
      gcongr
      · exact sub_nonneg.mpr hs.2
      · exact sub_le_self _ hs.1
    have off (n : ℕ) : A n s x = 0 := by
      cases n with
      | zero => rfl
      | succ k => rw [succ,update,ite_eq_right hs]
    rw [off,off,sub_zero,abs_zero]
    positivity
  obtain ⟨B,hm,hbound,hu⟩ := picard_limit A zero (fun k => (reg k).1) diff'
  refine ⟨B,hm,hbound,fun s hs x => ?_⟩
  have ht : Tendsto (fun k => A (k+1) s x) atTop (𝓝 (B s x)) :=
    (hu.tendsto_at (s,x)).comp (tendsto_add_atTop_nat 1)
  have ht' : Tendsto (fun k => A (k+1) s x) atTop (𝓝 (update D Q z H R B s x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε / (H+1)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ] with k hk
    obtain ⟨ha,_,_,hA⟩ := reg k
    rw [Real.dist_eq,abs_sub_comm,succ]
    refine (update_distance D Q hz R hm hbound ha hA hs (fun _ => δ) continuous_const
      (fun t _ y => (Real.dist_eq _ _ ▸ (hk (t,y)).le)) x).trans_lt ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    calc
      _ < (H+1) * δ := mul_lt_mul_of_pos_right (by linarith [hs.1]) hδ
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [tendsto_nhds_unique ht ht',update,ite_eq_left hs]

end ParticleReview.Growing
