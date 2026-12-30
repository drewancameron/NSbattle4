module

public import ParticleSliceAlmost

/-! # Waiting bound with the drift tested on invariant seeds only

`Slice.reaches` asks for the positive-birth bound at every seed below
the cut. With a shared random auxiliary the bound is available only on
an invariant set of full prior mass. Here both the victim and the seed lie
in that set. The potential, the waiting probabilities and the conclusion
are unchanged.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology Set
open scoped Classical
namespace ParticleReview.Shared
open Pool Location Menu Slice

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q : ℝ} {S : Set X} {n k : ℕ}

private theorem increment_slot (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → x ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (p : Past X n k) (hp : ∀ i, p.2 i ∈ S) (o : OrderCode n) (j : Fin (n+1)) :
    potential z L p + (if done z L p then 0 else q) ≤
      ∫ u, nextPotential z L F p (o,j,u) ∂μ := by
  by_cases h : done z L p
  · simp [potential,nextPotential,h]
  let v := victimRank z p.2 o
  by_cases hv : 0 < L (p.2 v)
  · have hv' : 0 < L (p.2 (victimRank z p.2 o)) := hv
    simpa [potential,nextPotential,h,hv'] using add_le_add (charge_le L p.2) hq1
  let a := cut z p.2 o
  let x := p.2 (v.succAbove j)
  let g (y : X) := if 0 < L y then (1:ℝ) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const hL)
    measurable_const measurable_const
  have hf : Measurable (F a x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun u => g (F a x u)) μ :=
    .of_bound (hg.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun u => by
      unfold g; split <;> simp)
  have he (u : Ω) : nextPotential z L F p (o,j,u) = charge L p.2 + g (F a x u) := by
    rw [nextPotential, ite_eq_right (not_or.mpr ⟨h,hv⟩)]
    exact charge_update L p.2 v (F a x u) hv
  have hl : q ≤ ∫ y, g y ∂μ.map (F a x) :=
    hd (p.2 v) x (hp v) (hp _) hv (le_cut z p.2 o _)
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable] at hl
  simp_rw [he]
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    potential, ite_eq_right h, ite_eq_right h]
  exact add_le_add le_rfl hl

private theorem average_lower {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} [IsProbabilityMeasure ρ] {ν : Measure B} [IsProbabilityMeasure ν]
    {f : A × B → ℝ} (hi : Integrable f (ρ.prod ν)) {r : ℝ}
    (hl : ∀ u, r ≤ ∫ v, f (u,v) ∂ν) : r ≤ ∫ e, f e ∂ρ.prod ν := by
  rw [integral_prod _ hi]
  simpa using integral_mono (integrable_const r) hi.integral_prod_left hl

private theorem increment (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → x ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (p : Past X n k) (hp : ∀ i, p.2 i ∈ S) :
    potential z L p + (if done z L p then 0 else q) ≤
      ∫ e, nextPotential z L F p e ∂directEventLaw μ n := by
  have hm : Measurable (nextPotential z L F p) :=
    (measurable_nextPotential hz hL hF n k).of_uncurry_left
  have hb (e : DirectEvent Ω n) : ‖nextPotential z L F p e‖ ≤ population n + 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nextPotential_nonneg _ _ _ _ _)]
    exact nextPotential_le _ _ _ _ _
  unfold Pool.directEventLaw
  refine average_lower (.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)) fun o => ?_
  refine average_lower (.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable _
    (ae_of_all _ fun e => hb (o,e))) ?_
  exact increment_slot hL hF hq1 hd p hp o

/-- The expected potential gains at least q times the probability that no
positive deletion has yet occurred, using seeds in the invariant set only. -/
theorem expected_increment (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2)) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → x ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x))
    (hpos : ∀ᵐ ζ ∂directLaw π μ n, ∀ i, (directHistory z F n ζ k).1 i ∈ S) :
    expected π μ z L F n k + q * waiting π μ z L F n k ≤ expected π μ z L F n (k+1) := by
  let ρ := directLaw π μ n
  let P := past z F (n := n) k
  let T := {ζ : DirectNoise X Ω n | ¬paid z L (directHistory z F n ζ) k}
  have hT : MeasurableSet T :=
    (measurable_directHistory hz hF n (measurableSet_paid hz hL n k)).compl
  have hp : Measurable P := measurable_past hz hF n k
  have hi : Integrable (fun ζ => potential z L (P ζ)) ρ :=
    Integrable.of_bound ((measurable_potential hz hL n k).comp hp).aestronglyMeasurable
      (population n + 1) (ae_of_all _ fun ζ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (potential_nonneg z L (P ζ))]
        exact potential_le _ _ _)
  have hj : Integrable (fun ζ => ∫ e, nextPotential z L F (P ζ) e ∂directEventLaw μ n) ρ := by
    have hm := (measurable_nextPotential hz hL hF n k).comp
      ((hp.comp (measurable_fst (β := DirectEvent Ω n))).prodMk measurable_snd)
    refine Integrable.integral_prod_left (Integrable.of_bound
      hm.aestronglyMeasurable (population n + 1) (ae_of_all _ fun p => ?_))
    change ‖nextPotential z L F (P p.1) p.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (nextPotential_nonneg _ _ _ _ _)]
    exact nextPotential_le _ _ _ _ _
  have hiT : Integrable (T.indicator (1 : DirectNoise X Ω n → ℝ)) ρ :=
    (integrable_const (1:ℝ)).indicator hT
  rw [expected_update π μ hz hL hF n k]
  change (∫ ζ, potential z L (P ζ) ∂ρ) + q * ρ.real T ≤ _
  rw [← integral_indicator_one hT,← integral_const_mul,
    ← integral_add hi (hiT.const_mul q)]
  apply integral_mono_ae (hi.add (hiT.const_mul q)) hj
  filter_upwards [hpos] with ζ hζ
  have he : q * T.indicator (1 : DirectNoise X Ω n → ℝ) ζ =
      if done z L (P ζ) then 0 else q := by
    by_cases h : paid z L (directHistory z F n ζ) k <;>
      simp [Set.indicator,T,P,done_past_iff,h]
  rw [Pi.add_apply,he]
  exact increment hz hL hF hq1 hd (P ζ) hζ

/-- Fixed-row waiting bound and almost sure hitting when the drift is
known for victims and seeds in one invariant set of full prior mass. -/
theorem reaches (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hS : MeasurableSet S) (hinit : ∀ᵐ x ∂π, x ∈ S)
    (hpos : ∀ v x, v ∈ S → x ∈ S → z x ≤ z v → ∀ᵐ y ∂μ.map (F (z v) x), y ∈ S)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → x ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x)) :
    Reaches π μ z L F q := by
  obtain ⟨B,hb⟩ := hb
  have hsum (n m : ℕ) : ∑ k ∈ Finset.range m, waiting π μ z L F n k ≤
      (population n + 1) / q := by
    have hs : q * ∑ k ∈ Finset.range m, waiting π μ z L F n k ≤ expected π μ z L F n m := by
      induction m with
      | zero =>
        rw [Finset.sum_range_zero,mul_zero]
        exact integral_nonneg fun _ => potential_nonneg _ _ _
      | succ k ih =>
        rw [Finset.sum_range_succ,mul_add]
        exact (add_le_add_left ih _).trans (expected_increment hz hL hF hq1 hd
          (valid_cloud π μ hz hS hF hinit hpos n k))
    rw [le_div_iff₀ hq,mul_comm]
    apply (hs.trans (le_abs_self _)).trans
    have he : ∀ᵐ ζ ∂directLaw π μ n, ‖potential z L (past z F m ζ)‖ ≤ population n + 1 :=
      ae_of_all _ fun ζ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (potential_nonneg _ _ _)]
        exact potential_le _ _ _
    simpa [expected] using norm_integral_le_of_norm_le_const he
  have hn (n k : ℕ) : 0 ≤ waiting π μ z L F n k := measureReal_nonneg
  have hsm (n : ℕ) := summable_of_sum_range_le (hn n) (hsum n)
  refine ⟨hsm,fun n => (hsm n).tsum_le_of_sum_range_le (hsum n),fun n => ?_⟩
  have ha : ∀ᵐ ζ ∂directLaw π μ n, ∃ k, paid z L (directHistory z F n ζ) k := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    exact le_antisymm (ge_of_tendsto (hsm n).tendsto_atTop_zero (Eventually.of_forall fun k =>
      measureReal_mono (fun _ he hp => he ⟨k,hp⟩))) measureReal_nonneg
  filter_upwards [ha] with ζ hζ
  obtain ⟨k,hk⟩ := hζ
  exact fun _ hδ => paid_hit h0 hb hδ hk

end ParticleReview.Shared
