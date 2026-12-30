module

public import ParticleSharedDriftEndpoint
public import ParticleSharedCoupling
public import ParticleSharedSamplerLaw

/-! # Exponential upper tail for the first positive deletion

Before a positive deletion use the exponential of minus the number of
positive labels. At the first such deletion set the weight to zero forever.
A positive birth halves the previous weight at least. Only the actual
conditional chance of a positive birth at a nonpositive victim is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped Classical
namespace ParticleReview.Shared
open Pool Menu Slice

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q : ℝ} {n k : ℕ}

private def unpaid (n : ℕ) (t : ℝ) := if t ≤ population n then Real.exp (-t) else 0

private theorem measurable_unpaid (n : ℕ) : Measurable (unpaid n) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_id.neg.exp measurable_const

private theorem unpaid_nonneg (n : ℕ) (t : ℝ) : 0 ≤ unpaid n t := by
  unfold unpaid
  split <;> positivity

private theorem unpaid_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖unpaid n t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (unpaid_nonneg n t)]
  unfold unpaid
  split
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact zero_le_one

private theorem gain (n : ℕ) {t : ℝ} (ht : t ≤ population n) (s : ℝ) :
    unpaid n (t + (if 0 < s then 1 else 0)) ≤
      unpaid n t - (unpaid n t / 2) * (if 0 < s then 1 else 0) := by
  by_cases hs : 0 < s
  · rw [ite_eq_left hs,mul_one,unpaid,unpaid,ite_eq_left ht]
    have h : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp 1])
    split
    · rw [neg_add,Real.exp_add]
      linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le]
    linarith [Real.exp_pos (-t)]
  simp [hs]

variable (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem contract_slot (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (p : Past X n k) (o : OrderCode n) (j : Fin (n+1))
    (hi : Integrable (fun u => unpaid n (nextPotential z L F p (o,j,u))) μ) :
    (∫ u, unpaid n (nextPotential z L F p (o,j,u)) ∂μ) ≤
      (1-q/2) * unpaid n (potential z L p) := by
  let v := victimRank z p.2 o
  by_cases h : done z L p ∨ 0 < L (p.2 v)
  · have he (u : Ω) : unpaid n (nextPotential z L F p (o,j,u)) = 0 := by
      rw [nextPotential,ite_eq_left h,unpaid,ite_eq_right (by linarith)]
    simp_rw [he,integral_zero]
    exact mul_nonneg (by linarith) (unpaid_nonneg _ _)
  obtain ⟨hn,hv⟩ := not_or.mp h
  let a := cut z p.2 o
  let x := p.2 (v.succAbove j)
  let g (y : X) := if 0 < L y then (1:ℝ) else 0
  have hg : Measurable g := measurable_positive hL
  have hf : Measurable (F a x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hj : Integrable (fun u => g (F a x u)) μ :=
    .of_bound (hg.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun u => abs_positive L _)
  have hl : q ≤ ∫ y, g y ∂μ.map (F a x) := hd (p.2 v) x hv (le_cut z p.2 o _)
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable] at hl
  let t := Slice.charge L p.2
  let w := unpaid n t
  have he (u : Ω) : nextPotential z L F p (o,j,u) = t + g (F a x u) := by
    rw [nextPotential,ite_eq_right h]
    exact charge_update L p.2 v (F a x u) hv
  have hd' (u : Ω) : unpaid n (nextPotential z L F p (o,j,u)) ≤ w - (w / 2)*g (F a x u) := by
    rw [he]
    exact gain n (Slice.charge_le L p.2) (L (F a x u))
  refine (integral_mono hi ((integrable_const w).sub (hj.const_mul (w/2))) hd').trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const w) (hj.const_mul (w/2)),integral_const_mul,
    integral_const,probReal_univ,one_smul,potential,ite_eq_right hn]
  change w - w/2 * _ ≤ (1-q/2)*w
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ w from unpaid_nonneg _ _)]

private theorem average_upper {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} [IsProbabilityMeasure ρ] {ν : Measure B} [IsProbabilityMeasure ν]
    {f : A × B → ℝ} (hi : Integrable f (ρ.prod ν)) {r : ℝ}
    (hl : ∀ u, (∫ v, f (u,v) ∂ν) ≤ r) : (∫ e, f e ∂ρ.prod ν) ≤ r := by
  rw [integral_prod _ hi]
  simpa using integral_mono hi.integral_prod_left (integrable_const r) hl

private theorem contract_event (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : ∀ v x, ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (p : Past X n k) :
    (∫ e, unpaid n (nextPotential z L F p e) ∂directEventLaw μ n) ≤
      Real.exp (-(q/2)) * unpaid n (potential z L p) := by
  have hm : Measurable (fun e => unpaid n (nextPotential z L F p e)) :=
    (measurable_unpaid n).comp (measurable_nextPotential hz hL hF n k).of_uncurry_left
  have hb (e : DirectEvent Ω n) : ‖unpaid n (nextPotential z L F p e)‖ ≤ 1 :=
    unpaid_le n (nextPotential_nonneg _ _ _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 1-q/2 ≤ Real.exp (-(q/2)) by linarith [Real.add_one_lt_exp (show -(q/2) ≠ 0 by linarith [hq])])
    (unpaid_nonneg _ _))
  unfold directEventLaw
  refine average_upper (.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)) fun o => ?_
  have hmo := hm.comp (measurable_prodMk_left (x := o))
  refine average_upper (.of_bound hmo.aestronglyMeasurable _
    (ae_of_all _ fun e => hb (o,e))) fun j => ?_
  exact contract_slot μ hL hF hq1 hd p o j (.of_bound
    (hmo.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun u => hb (o,j,u)))

private theorem contract_row (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : ∀ v x, ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (n k : ℕ) :
    (∫ ζ, unpaid n (potential z L (past z F (k+1) ζ)) ∂directLaw π μ n) ≤
      Real.exp (-(q/2)) * ∫ ζ, unpaid n (potential z L (past z F k ζ)) ∂directLaw π μ n := by
  let ρ := directLaw π μ n
  let P := past z F (n := n) k
  let g := fun t : Past X n k × DirectEvent Ω n => unpaid n (nextPotential z L F t.1 t.2)
  let f := fun p : Past X n k => unpaid n (potential z L p)
  have hp : Measurable P := measurable_past hz hF n k
  have : IsProbabilityMeasure (ρ.map P) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hm : Measurable g := (measurable_unpaid n).comp (measurable_nextPotential hz hL hF n k)
  have hf : Measurable f := (measurable_unpaid n).comp (measurable_potential hz hL n k)
  have hi : Integrable g ((ρ.map P).prod (directEventLaw μ n)) :=
    .of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun p => unpaid_le n (nextPotential_nonneg z L F p.1 p.2))
  have hj : Integrable f (ρ.map P) := .of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun p => unpaid_le n (potential_nonneg z L p))
  have hs : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 k)) :=
    hp.prodMk measurable_snd.eval
  simp_rw [← nextPotential_past z L F k]
  change (∫ ζ, g (P ζ,ζ.2 k) ∂ρ) ≤ Real.exp (-(q/2)) * ∫ ζ, f (P ζ) ∂ρ
  rw [← integral_map hs.aemeasurable hm.aestronglyMeasurable,past_fresh π μ hz hF n k,
    integral_prod _ hi,← integral_map hp.aemeasurable hf.aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_mono hi.integral_prod_left (hj.const_mul _) (contract_event μ hz hL hF hq hq1 hd)

/-- Probability that the first k deletion records all have nonpositive
score. The bound concerns the first positive deletion only. -/
theorem waiting_exp (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : ∀ v x, ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (n k : ℕ) :
    waiting π μ z L F n k ≤ Real.exp (population n - q/2*k) := by
  let ρ := directLaw π μ n
  let f := fun j (ζ : DirectNoise X Ω n) => unpaid n (potential z L (past z F j ζ))
  have hi (j : ℕ) : Integrable (f j) ρ :=
    .of_bound ((measurable_unpaid n).comp ((measurable_potential hz hL n j).comp
      (measurable_past hz hF n j))).aestronglyMeasurable 1
      (ae_of_all _ fun ζ => unpaid_le n (potential_nonneg z L (past z F j ζ)))
  have ht (j : ℕ) : (∫ ζ, f j ζ ∂ρ) ≤ Real.exp (-(q/2)*j) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,mul_zero,Real.exp_zero]
      refine (integral_mono (hi 0) (integrable_const (1:ℝ)) (fun ζ => ?_)).trans_eq (by simp)
      exact (le_abs_self _).trans (unpaid_le n (potential_nonneg z L (past z F 0 ζ)))
    | succ j ih =>
      refine (contract_row π μ hz hL hF hq hq1 hd n j).trans
        ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add,Nat.cast_succ]
      congr 1
      ring
  let T := {ζ : DirectNoise X Ω n | ¬paid z L (directHistory z F n ζ) k}
  have hT : MeasurableSet T :=
    (measurable_directHistory hz hF n (measurableSet_paid hz hL n k)).compl
  change ρ.real T ≤ _
  rw [← integral_indicator_one hT,sub_eq_add_neg,Real.exp_add,← neg_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht k) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hT) ((hi k).const_mul _) fun ζ => ?_
  by_cases h : ζ ∈ T
  · have hn : ¬done z L (past z F k ζ) := fun e => h ((done_past_iff z L F k ζ).mp e)
    rw [indicator_of_mem h,Pi.one_apply]
    unfold f
    rw [potential,ite_eq_right hn,unpaid,ite_eq_left (Slice.charge_le L _),← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith [Slice.charge_le L (past z F k ζ).2])
  rw [indicator_of_notMem h]
  exact mul_nonneg (Real.exp_pos _).le (unpaid_nonneg _ _)

variable {W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V}
    {T : ℝ → (X → ℝ) → X → ℝ} {r : ℝ}

/-- The conditional drift can be tested on a positive rank set strictly
below each nonpositive victim, after averaging over the auxiliary. -/
theorem Drift.waiting_exp_order (hT : Drift D Q z T r) (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hlaw : ∀ a x, z x ≤ a → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F a x ω) ∂μ) = T a f x)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x)
    (n k : ℕ) :
    waiting π μ z L F n k ≤ Real.exp (population n - r*q/2*k) := by
  have hq1 : q ≤ 1 := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    refine (hdom x).trans ((le_abs_self _).trans (abs_expect_le (D x) fun w => ?_))
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine waiting_exp π μ hz hL hF (mul_pos hr hq)
    ((mul_le_mul hr1 hq1 hq.le zero_le_one).trans_eq (one_mul 1)) ?_ n k
  intro v x hv hx
  have hf : Measurable (F (z v) x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [integral_map hf.aemeasurable (measurable_positive hL).aestronglyMeasurable,
    hlaw (z v) x hx _ (measurable_positive hL) (abs_positive L)]
  exact (mul_le_mul_of_nonneg_left (hdom x) hr.le).trans
    (hT.lower hL (measurableSet_lt measurable_const hL) (z v) x fun y hy => ⟨hy,ho y v hy hv⟩)

theorem section_waiting_exp (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hlaw : ∀ a x, z x ≤ a → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F a x ω) ∂μ) = sectionStep D Q z a f x)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x)
    (n k : ℕ) :
    waiting π μ z L F n k ≤ Real.exp (population n - q/2*k) := by
  have h := (Drift.exact (D := D) (Q := Q) hz).waiting_exp_order π μ
    one_pos le_rfl hz hL hF hlaw ho hq hdom n k
  rwa [one_mul] at h

/-- Exact section sampling with the actual auxiliary draw and one uniform. -/
theorem Draws.waiting_exp (S : Draws D Q z ρ ν) (hL : Measurable L)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x)
    (n k : ℕ) :
    waiting π (ρ.prod unitDraw) z L (exactDraw S.d S.G) n k ≤
      Real.exp (population n - q/2*k) :=
  section_waiting_exp π _ S.rank hL (measurable_exactDraw S.md S.mG)
    (fun a x _ _ hf hb => exactDraw_law S.rank S.md S.aux S.mG S.redraw a x hf hb)
    ho hq hdom n k

/-- Finite pools have the same tail estimate with rate reduced by m/(m+1). -/
theorem Draws.pool_waiting_exp [IsProbabilityMeasure ν] (S : Draws D Q z ρ ν)
    {m : ℕ} (hm : 0 < m) (hL : Measurable L)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x)
    (n k : ℕ) :
    waiting π (ρ.prod (blockLaw ν m)) z L (auxiliary m z S.d S.g) n k ≤
      Real.exp (population n - (m*q/(m+1))/2*k) := by
  have hr : 0 < (m:ℝ) / (m+1) := by positivity
  have hr1 : (m:ℝ) / (m+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := (Drift.pool (D := D) (Q := Q) S.rank m).waiting_exp_order π
    (ρ.prod (blockLaw ν m)) hr hr1 S.rank hL (measurable_auxiliary m S.rank S.md S.mg)
    (fun a x _ _ hf hb => auxiliary_law m S.rank S.md S.aux S.mg S.point a x hf hb)
    ho hq hdom n k
  rwa [show (m:ℝ) / (m+1) * q = m*q/(m+1) by ring] at h

end ParticleReview.Shared
