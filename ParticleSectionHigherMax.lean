module

public import HistoricalHigherMoments
import ParticleSectionTilt
import ParticleTimeTravelPrefixExp

/-! # Integer moments of the maximum over completed events

A fixed tilt on the root-population scale costs at most one unit of
compensator per unit time. Both signs use the same pre-event filtration.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
open Real (exp sqrt log)
namespace ParticleReview.Growing

private theorem section_prefix {U : Type} [m : MeasurableSpace U]
    (P : Measure U) [IsProbabilityMeasure P] (F : Filtration ℕ m) (Y : ℕ → U → ℝ)
    (hm : ∀ j, Measurable[F (j+1)] (Y j)) (hb : ∀ j ω, |Y j ω| ≤ 2)
    (hc : ∀ j, P[Y j | F j] =ᵐ[P] 0)
    {H : ℝ} (hH : 0 ≤ H) (n : ℕ) (u c : ℝ) (hc' : |c| = 1) :
    ∃ A : Set U, P.real A ≤ exp (-u) ∧ ∀ ω ∉ A, ∀ j ≤ NestedSampling.completed n H,
      c * ((∑ i ∈ Finset.range j, Y i ω) / sqrt (population n)) ≤ 4 * (H + u) := by
  let N := population n
  have hn : 0 < N := by unfold N population; positivity
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  let a := c / (4 * sqrt N)
  let X := fun i ω => a * Y i ω - 1/N
  have hx (i) : Measurable[F (i+1)] (X i) := ((hm i).const_mul _).sub_const _
  have bound (i ω) : |a * Y i ω| ≤ 2 / (4 * sqrt N) := by
    rw [abs_mul,show |a| = 1 / (4 * sqrt N) by
      unfold a; rw [abs_div,hc',abs_of_pos (by positivity : 0 < 4 * sqrt N)]]
    exact (mul_le_mul_of_nonneg_left (hb i ω) (by positivity)).trans_eq (by ring)
  have step (i ω) : exp (X i ω) ≤ 1 + a * Y i ω := by
    have h := bound i ω
    have h' : |a * Y i ω| ≤ 1/2 := h.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    refine (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)).trans (exp_sub_sq_le (abs_le.mp h').1)
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,div_pow,mul_pow 4,Real.sq_sqrt hn.le] at he
    exact he.trans (by field_simp; norm_num)
  have hi (i) : Integrable (fun ω => exp (X i ω)) P := by
    refine .of_bound (((hx i).mono (F.le _) le_rfl).exp.aestronglyMeasurable)
      (1 + 2/(4 * sqrt N)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (step i ω).trans (add_le_add_right ((le_abs_self _).trans (bound i ω)) _)
  have he (i) (A : Set U) (hA : MeasurableSet[F i] A) (_ : A ⊆ univ) :
      (∫ ω in A ∩ univ, exp (X i ω) ∂P) ≤ P.real A := by
    have hy : Integrable (Y i) P := .of_bound ((hm i).mono (F.le _) le_rfl).aestronglyMeasurable
      2 (ae_of_all _ (hb i))
    have hz : (∫ ω in A, Y i ω ∂P) = 0 := by
      rw [← setIntegral_condExp (F.le i) hy hA,integral_congr_ae (ae_restrict_of_ae (hc i))]
      simp
    rw [inter_univ]
    refine (integral_mono (hi i).restrict ((integrable_const 1).add
      (hy.restrict.const_mul a)) (step i)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hy.restrict.const_mul a),integral_const_mul,
      hz,setIntegral_const,smul_eq_mul,mul_one,mul_zero,add_zero]
  obtain ⟨A,_,ha,hw⟩ := Shrinking.time_travel_prefix_exp P F (fun _ => univ)
    (fun _ _ _ => Subset.rfl) (fun _ => MeasurableSet.univ) X hx hi he u
  refine ⟨A,ha,fun ω hω j hj => ?_⟩
  have h := hw ω hω j (mem_univ _)
  simp only [X,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at h
  have ht : (j : ℝ) * (1 / N) ≤ H := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn,mul_comm]
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hn.le hH))
  rw [show c * ((∑ i ∈ Finset.range j, Y i ω) / sqrt (population n)) =
    4 * (a * ∑ i ∈ Finset.range j, Y i ω) by unfold a N; ring]
  linarith

/-- Uniform bound for a maximum taken inside the row norm. The coefficient
can be absorbed in the increments before applying the theorem. -/
theorem section_maximal_lp {H : ℝ} (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ {U : Type} [m : MeasurableSpace U] (P : Measure U)
      [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (Y : ℕ → U → ℝ),
      (∀ j, Measurable[ℱ (j+1)] (Y j)) → (∀ j ω, |Y j ω| ≤ 2) →
      (∀ j, P[Y j | ℱ j] =ᵐ[P] 0) → ∀ n : ℕ, ∃ M : U → ℝ,
      MemLp M p P ∧ lpNorm M p P ≤ A ∧ ∀ ω (j : ℕ), j ≤ NestedSampling.completed n H →
      |(∑ i ∈ Finset.range j, Y i ω) / sqrt (population n)| ≤ M ω := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * (H + log 2) + 4 * p,by positivity,?_⟩
  intro U m P _ F Y hm hb hc n
  let J := NestedSampling.completed n H
  let g (j : Fin (J+1)) (ω : U) := |(∑ i ∈ Finset.range j.val, Y i ω) / sqrt (population n)|
  let M (ω : U) := Finset.univ.sup' Finset.univ_nonempty (fun j => g j ω)
  have hm' : Measurable M := by
    have hg (j) : Measurable (g j) := continuous_abs.measurable.comp
      ((Finset.measurable_fun_sum _ fun i _ => (hm i).mono (F.le _) le_rfl).div_const _)
    convert Finset.measurable_sup' Finset.univ_nonempty (fun j _ => hg j) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm
  have h0 (ω) : 0 ≤ M ω :=
    Finset.le_sup'_of_le _ (Finset.mem_univ 0) (abs_nonneg _)
  have ht (u : ℝ) (_ : 0 < u) : P.real {ω | 4 * (H + log 2) + 4*u < M ω} ≤ exp (-u) := by
    obtain ⟨A,ha,hA⟩ := section_prefix P F Y hm hb hc hH n (log 2 + u) 1 (by norm_num)
    obtain ⟨B,hb',hB⟩ := section_prefix P F Y hm hb hc hH n (log 2 + u) (-1) (by norm_num)
    refine (measureReal_mono ?_).trans ((measureReal_union_le A B).trans
      ((add_le_add ha hb').trans_eq ?_))
    · intro ω hω
      by_contra hw
      apply not_le.mpr (show _ < M ω from hω)
      refine Finset.sup'_le _ _ fun j _ => ?_
      have hj : j.val ≤ J := Nat.le_of_lt_succ j.isLt
      have hp' := hA ω (fun h => hw (.inl h)) j.val hj
      have hn := hB ω (fun h => hw (.inr h)) j.val hj
      unfold g
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
      ring
  obtain ⟨hi,hL⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hm' h0 (by positivity)
    (by norm_num) ht
  exact ⟨M,hi,hL,fun ω j hj =>
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨j,Nat.lt_succ_of_le hj⟩) le_rfl⟩

end ParticleReview.Growing
