module

public import ParticleMirrorMix
public import ParticleMirrorUnique
import EvidencePoissonTimes
import all ParticleE2Comparison

/-! # Perturbation of the response by an independent prior draw

One replacement in a word costs at most twice the probability of
redrawing. The simplex weights sum the linear depth penalty exactly. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Real
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) (hT : M.T = 1)

include hT

theorem redrawMix_supportedStep_le (v : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |supportedStep (redrawMix S hε) v f x - supportedStep S v f x| ≤ 2*ε := by
  have hpos := hε.1
  let i : Fin M.T := ⟨0, by omega⟩
  have hm (A : RefreshSchedule M) : A.moves = [A.kernel i] := by
    obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp (A.length_moves.trans hT)
    have he : A.kernel i ∈ A.moves := List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [hK,List.mem_singleton] at he
    rw [he,hK]
  rw [supportedStep,supportedStep,hm,hm,cutTest,cutTest]
  split
  · change |refreshStep M (redrawKernel S ε i) (r v) f x - refreshStep M (S.kernel i) (r v) f x| ≤ _
    rw [redrawMixStep S hε i _ hf hb]
    have := S.markov i
    have hu := abs_refreshStep_le M (S.kernel i) (r v) hb x
    have hv := abs_refreshStep_le M (Kernel.const (Point d) M.prior) (r v) hb x
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  · rw [sub_zero,abs_zero]
    positivity

theorem redrawMix_word {k : ℕ} (u : Fin k → ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |scaleWord (fun _ => redrawMix S hε) u f x - scaleWord (fun _ => S) u f x| ≤
      2*ε*k := by
  have hp := hε.1
  induction k generalizing x with
  | zero => simp [scaleWord]
  | succ k ih =>
    let A := redrawMix S hε
    let g := scaleWord (fun _ => A) (Fin.tail u) f
    let h := scaleWord (fun _ => S) (Fin.tail u) f
    have hg : Measurable g := (measurable_scaleWord _ (scaleMeasurable_const A) k hf hb).comp
      (measurable_const.prodMk measurable_id)
    have hh : Measurable h := (measurable_scaleWord _ (scaleMeasurable_const S) k hf hb).comp
      (measurable_const.prodMk measurable_id)
    have bg (y) : |g y| ≤ 1 := abs_scaleWord_le _ _ hb y
    have bh (y) : |h y| ≤ 1 := abs_scaleWord_le _ _ hb y
    have hik (y) : |g y - h y| ≤ 2*ε*k := ih (Fin.tail u) y
    rw [← Fin.cons_self_tail u,scaleWord_cons,scaleWord_cons,Nat.cast_succ,mul_add,mul_one]
    apply (abs_sub_le _ (supportedStep A (u 0) h x) _).trans
    refine add_le_add ?_ (redrawMix_supportedStep_le S hε hT _ hh bh x)
    apply abs_le'.mpr
    refine ⟨step_sub_le A _ hg hh bg bh (by positivity)
      (fun y => (le_abs_self _).trans (hik y)) x,?_⟩
    rw [neg_sub]
    exact step_sub_le A _ hh hg bh bg (by positivity)
      (fun y => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hik y))) x

private theorem redrawMix_term {s b : ℝ} (hs : s ≤ b) (k : ℕ) (x : Point d) :
    let f := cutTest M (r b) (fun _ => 1)
    |scaleTerm (fun _ => redrawMix S hε) s b f (k+1) x -
      scaleTerm (fun _ => S) s b f (k+1) x| ≤ 2*ε*(b-s)*((b-s)^k/k.factorial) := by
  intro f
  have hp := hε.1
  have hi (A : RefreshSchedule M) :
      IntegrableOn (fun u => scaleWord (fun _ => A) u f x) (timeSimplex (k+1) s b) :=
    IntegrableOn.of_bound (timeSimplex_volume_lt_top _ _ _)
      ((measurable_scaleWord _ (scaleMeasurable_const A) _ (scaleCut_measurable M b)
        (scaleCut_bound M b)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      1 (ae_of_all _ fun u => abs_scaleWord_le _ u (scaleCut_bound M b) x)
  rw [scaleTerm,scaleTerm,← integral_sub (hi _) (hi _)]
  refine (norm_setIntegral_le_of_norm_le_const (f := fun u =>
    scaleWord (fun _ => redrawMix S hε) u f x - scaleWord (fun _ => S) u f x)
    (C := 2*ε*((k+1:ℕ):ℝ)) (timeSimplex_volume_lt_top (k+1) s b)
    (fun u _ => redrawMix_word S hε hT u (scaleCut_measurable M b) (scaleCut_bound M b) x)).trans_eq ?_
  rw [timeSimplex_real_volume _ hs,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

/-- This bound is simultaneous in the seed and the earlier time. -/
theorem redrawMix_response {s b : ℝ} (hs : s ≤ b) (x : Point d) :
    |scaleResponse (fun _ => redrawMix S hε) s b x - scaleResponse (fun _ => S) s b x| ≤
      2*ε*(b-s)*exp (b-s) := by
  let f := cutTest M (r b) (fun _ => 1)
  let T := fun (A : RefreshSchedule M) k => scaleTerm (fun _ => A) s b f k x
  have hi (A) : Summable (T A) :=
    .of_norm_bounded ((Real.summable_pow_div_factorial (b-s)).mul_left 1)
      (fun k => abs_scaleTerm_le _ hs (scaleCut_bound M b) k x)
  let A := redrawMix S hε
  change |(∑' k, T A k) - (∑' k, T S k)| ≤ _
  rw [(hi A).tsum_eq_zero_add,(hi S).tsum_eq_zero_add,
    show T A 0 = T S 0 by simp [T],add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr (hi A)).tsum_sub ((summable_nat_add_iff 1).mpr (hi S))]
  apply (tsum_of_norm_bounded (f := fun k => T A (k+1) - T S (k+1))
    ((Real.summable_pow_div_factorial (b-s)).mul_left (2*ε*(b-s))).hasSum
    (fun k => redrawMix_term S hε hT hs k x)).trans_eq
  rw [tsum_mul_left,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

end ParticleReview
