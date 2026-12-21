module

public import OrbitDepthClosure
import all OrbitDepthClosure

/-! # Vanishing pointwise errors in the record equation (G2T.58–59)

Apply the integral recursion to the amount by which a row norm exceeds
a deterministic factorial bound. At each step only one deterministic
test is fixed at a time. No uniformity of residual convergence in the
time or test is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling

/-- An iteration of the scalar norm inequality in G2T.58. The operator
may double the envelope. A uniform bound is needed for the error itself,
but the additive remainder need only vanish at each fixed time and test. -/
theorem recordVolterraLimit {α : Type*} [MeasurableSpace α] [Nonempty α] {H K : ℝ}
    (hK : 0 ≤ K) (E : ℕ → ℝ → (α → ℝ) → ℝ) (A : ℝ → (α → ℝ) → α → ℝ)
    (hA : ∀ s ∈ Ioo 0 H, ∀ {f : α → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      Measurable (A s f) ∧ ∀ x, |A s f x| ≤ 2*C)
    (hbound : ∀ n t, t ∈ Icc 0 H → ∀ {f : α → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      E n t f ∈ Icc 0 (K*C))
    (hstep : ∀ t ∈ Icc 0 H, ∀ {f : α → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
      (∀ n, IntegrableOn (fun s => E n s (A s f)) (Ioo 0 t)) ∧
      ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧
        ∀ n, E n t f ≤ R n + ∫ s in Ioo 0 t, E n s (A s f))
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => E n t f) atTop (𝓝 0) := by
  have hiter (k : ℕ) : Tendsto (fun n => max (E n t f - orbitDepthWeight 2 t k * (K*C)) 0)
      atTop (𝓝 0) := by
    induction k generalizing t f C with
    | zero =>
      have hz (n) : E n t f - K*C ≤ 0 := sub_nonpos.mpr (hbound n t ht hf hb).2
      simpa only [orbitDepthWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul, max_eq_right (hz _)] using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    | succ k ih =>
      obtain ⟨hI,R,hR,hrec⟩ := hstep t ht hf hb
      let b := fun s => orbitDepthWeight 2 s k * (K*(2*C))
      let U := Ioo (0:ℝ) t
      let P n s := max (E n s (A s f) - b s) 0
      have hC := (abs_nonneg _).trans (hb (Classical.arbitrary α))
      have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (by simp [U])
      have ib : IntegrableOn b U := by
        have hc : Continuous b := by unfold b orbitDepthWeight; fun_prop
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp (hc.intervalIntegrable _ _)
      have ip n : IntegrableOn (P n) U := ((hI n).sub ib).sup (integrable_const _)
      have hlim : Tendsto (fun n => ∫ s in U, P n s) atTop (𝓝 0) := by
        have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
          (F := P) (f := fun _ => (0:ℝ)) (fun _ => K*(2*C))
          (fun n => (ip n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
        · simpa using h
        · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
          have hs' := hs.2.trans_le ht.2
          obtain ⟨hm,hb'⟩ := hA s ⟨hs.1,hs'⟩ hf hb
          rw [Real.norm_of_nonneg (show 0 ≤ P n s from le_max_right ..)]
          exact max_le ((sub_le_self _ (mul_nonneg
            (orbitDepthWeight_nonneg (by norm_num) hs.1.le k) (by positivity))).trans
            (hbound n s ⟨hs.1.le,hs'.le⟩ hm hb').2) (by positivity)
        · filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioo] with s hs
          obtain ⟨hm,hb'⟩ := hA s ⟨hs.1,hs.2.trans_le ht.2⟩ hf hb
          exact ih ⟨hs.1.le,hs.2.le.trans ht.2⟩ hm hb'
      have he : (∫ s in U, b s) = orbitDepthWeight 2 t (k+1) * (K*C) := by
        rw [← integral_orbitDepthWeight, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun s => by dsimp [b]; ring)
      apply squeeze_zero (fun n => le_max_right ..) _
        (show Tendsto (fun n => max (R n + ∫ s in U, P n s) 0) atTop (𝓝 0) by
          simpa using (hR.add hlim).max (tendsto_const_nhds (x := (0:ℝ))))
      intro n
      apply max_le_max _ le_rfl
      have hmaj : (∫ s in U, E n s (A s f)) ≤ (∫ s in U, P n s) + ∫ s in U, b s := by
        rw [← integral_add (ip n) ib]
        exact integral_mono (hI n) ((ip n).add ib) (fun s => sub_le_iff_le_add.mp (le_max_left ..))
      rw [he] at hmaj
      exact sub_le_iff_le_add.mpr ((hrec n).trans ((add_le_add le_rfl hmaj).trans_eq (add_assoc ..).symm))
  have hdec : Tendsto (fun k => orbitDepthWeight 2 t k * (K*C)) atTop (𝓝 0) := by
    simpa [orbitDepthWeight] using
      (Real.summable_pow_div_factorial (2*t)).tendsto_atTop_zero.mul_const (K*C)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (hdec.eventually_lt_const (half_pos hε)).exists
  filter_upwards [(hiter k).eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbound n t ht hf hb).1]
  exact sub_lt_iff_lt_add.mp ((le_max_left ..).trans_lt hn) |>.trans_le (by linarith)

end NestedSampling
