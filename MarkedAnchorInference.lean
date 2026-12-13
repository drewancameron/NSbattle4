module

public import MarkedAnchorOracle
public import MarkedAnchorGrid
import StoppedEvidenceLLN

/-! # Consistency of a shared signed anchor covariance at a convergent clock -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace NestedSampling
variable {d n : ℕ} {φ ψ : Point d → ℝ} {R : ℝ} {ι : Type*}

/-- One pair of entries, with all operations on the same virtual row. -/
def markedAnchorPair (M : Model d) (φ ψ : Point d → ℝ) (n k : ℕ) (X : Label n → Point d) : ℝ :=
  anchorGridCov M n k X (markedAnchorResponse M φ X k) (markedAnchorResponse M ψ X k)

theorem measurable_markedAnchorPair (M : Model d) (hφ : Measurable φ) (hψ : Measurable ψ)
    (n k : ℕ) : Measurable (markedAnchorPair M φ ψ n k) := by
  have hv (j : ℕ) : Measurable (fun X : Label n → Point d =>
      testCov (anchorCutMean M X (r ((j:ℝ)/population n)))
        (markedAnchorResponse M φ X k j) (markedAnchorResponse M ψ X k j)) := by
    have h {f : Point d → ℝ} (hf : Measurable f) (i : Label n) :
        Measurable (fun X : Label n → Point d => markedAnchorResponse M f X k j (X i)) :=
      ((hf.comp (measurable_pi_apply i)).const_mul _).add
        (measurable_markedGridCorrection M hf (k-j) j measurable_id (measurable_pi_apply i))
    exact measurable_anchorCutCov M measurable_id measurable_const (h hφ) (h hψ)
  exact (hv 0).add ((Finset.measurable_fun_sum _ fun j _ => hv j).div_const _)

theorem measurable_subsampledMarkedCov (M : Model d) (B : AnchorBudget)
    (φ : ι → Point d → ℝ) (hφ : ∀ i, Measurable (φ i)) (n k : ℕ) (i j : ι) :
    Measurable (fun X => subsampledMarkedCov M B φ n k X i j) := by
  simp only [subsampledMarkedCov, markedAnchorCov_apply]
  exact (measurable_markedAnchorPair M (hφ i) (hφ j) _ _).comp (B.measurable_cloud n)

private theorem correction_bound (M : Model d) (bφ : ∀ x, |φ x| ≤ R)
    (X : Label n → Point d) (q j : ℕ) (x : Point d) :
    |markedGridCorrection M φ X q j x| ≤
      2*R * (Real.exp ((q:ℝ)/population n) * (q/population n)) := by
  have hN : 0 < population n := by unfold population; positivity
  have hR := (abs_nonneg _).trans (bφ x)
  induction q generalizing j x with
  | zero => simp [markedGridCorrection]
  | succ q ih =>
    let a := r ((j:ℝ)/population n)
    let D := markedGridCorrection M φ X q (j+1)
    let B := 2*R * (Real.exp ((q:ℝ)/population n) * (q/population n))
    have hD (y) : |D y| ≤ B := ih (j+1) y
    have hB : 0 ≤ B := by unfold B; positivity
    have hΔ : |empiricalReplacementTest M X a φ x - φ x| ≤ 2*R :=
      (abs_sub ..).trans ((add_le_add (abs_empiricalReplacementTest_le M X a bφ x) (bφ x)).trans_eq (by ring))
    have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hf : |a / population n * (empiricalReplacementTest M X a φ x - φ x)| ≤
        1 / population n * (2*R) := by
      rw [abs_mul, abs_of_pos (div_pos (show 0 < a from Real.exp_pos _) hN)]
      exact mul_le_mul (div_le_div_of_nonneg_right ha hN.le) hΔ (abs_nonneg _) (by positivity)
    have hp : |1 / population n * empiricalReplacementTest M X a D x| ≤
        1 / population n * B := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / population n)]
      exact mul_le_mul_of_nonneg_left (abs_empiricalReplacementTest_le M X a hD x) (by positivity)
    refine le_trans (b := 1 / population n * (2*R) + B + 1 / population n * B) ?_ ?_
    · simp only [markedGridCorrection]
      split
      · exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hf (hD x))) hp)
      · exact (hD x).trans ((le_add_of_nonneg_left (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
    have hstep : 1 + 1 / population n ≤ Real.exp (1 / population n) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    have he : 1 ≤ Real.exp (((q:ℝ)+1)/population n) := Real.one_le_exp (by positivity)
    push_cast
    have h := add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ 1 / population n * (2*R) by positivity))
      (mul_le_mul_of_nonneg_right hstep hB)
    unfold B at *
    rw [add_div, Real.exp_add]
    rw [add_div, Real.exp_add] at h
    linarith

private theorem correction_extra_cells (M : Model d) (bφ : ∀ x, |φ x| ≤ R) (X : Label n → Point d)
    (m q j : ℕ) (x : Point d) :
    |markedGridCorrection M φ X (m+q) j x - markedGridCorrection M φ X q j x| ≤
      2*R * (Real.exp (((m:ℝ)+q)/population n) * (m/population n)) := by
  have hR := (abs_nonneg _).trans (bφ x)
  have hN : 0 < population n := by unfold population; positivity
  have hstep : 1 + 1 / population n ≤ Real.exp (1 / population n) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  induction q generalizing j x with
  | zero =>
    simp only [markedGridCorrection, sub_zero, Nat.cast_zero, add_zero]
    exact correction_bound M bφ X m j x
  | succ q ih =>
    let B := 2*R * (Real.exp (((m:ℝ)+q)/population n) * (m/population n))
    have hB : 0 ≤ B := by unfold B; positivity
    have hh : 0 < 1 / population n := by positivity
    have hnext : (1 + 1 / population n) * B ≤
        2*R * (Real.exp (((m:ℝ)+(q+1:ℕ))/population n) * (m/population n)) := by
      refine (mul_le_mul_of_nonneg_right hstep hB).trans_eq ?_
      unfold B
      rw [mul_left_comm, ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
      push_cast
      ring_nf
    refine le_trans ?_ hnext
    rw [add_mul, one_mul]
    simp only [Nat.add_succ, markedGridCorrection]
    split
    · rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← mul_sub]
      refine (abs_add_le ..).trans (add_le_add (ih (j+1) x) ?_)
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left
        (abs_empiricalReplacementTest_sub_le M X _ (ih (j+1)) x) hh.le
    · exact (ih (j+1) x).trans (le_add_of_nonneg_right (mul_nonneg hh.le hB))


private theorem response_bound (M : Model d) (bφ : ∀ x, |φ x| ≤ R)
    (X : Label n → Point d) {k : ℕ} {U : ℝ} (hk : (k:ℝ)/population n ≤ U)
    (j : ℕ) (x : Point d) :
    |markedAnchorResponse M φ X k j x| ≤ R + 2*R*(Real.exp U*U) := by
  have hR := (abs_nonneg _).trans (bφ x)
  have hN : 0 < population n := by unfold population; positivity
  have hq : ((k-j:ℕ):ℝ)/population n ≤ U := (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) hN.le).trans hk
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (show 0 < r _ from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (bφ x)
  exact (correction_bound M bφ X (k-j) j x).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.exp_le_exp.mpr hq) hq (by positivity) (by positivity)) (by positivity))

private theorem horizon_change (M : Model d) (bφ : ∀ x, |φ x| ≤ R)
    (X : Label n → Point d) {k l j : ℕ} {U : ℝ} (hk : (k:ℝ)/population n ≤ U)
    (hkl : l ≤ k) (hj : j ≤ l) (x : Point d) :
    |markedAnchorResponse M φ X k j x - markedAnchorResponse M φ X l j x| ≤
      (2*R*Real.exp U) * |(k:ℝ)/population n - (l:ℝ)/population n| := by
  have hR := (abs_nonneg _).trans (bφ x)
  have hN : 0 < population n := by unfold population; positivity
  have htime : ((k:ℝ)-l)/population n = |(k:ℝ)/population n - (l:ℝ)/population n| := by
    rw [sub_div, abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hkl) hN.le))]
  unfold markedAnchorResponse
  rw [add_sub_add_left_eq_sub,show k-j = k-l+(l-j) by omega]
  refine (correction_extra_cells M bφ X (k-l) (l-j) j x).trans ?_
  rw [Nat.cast_sub hkl, Nat.cast_sub hj, htime, mul_assoc (2*R)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans ?_ hk)) (abs_nonneg _)
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hN.le

theorem markedAnchorPair_horizon_bound (M : Model d) (bφ : ∀ x, |φ x| ≤ R)
    (bψ : ∀ x, |ψ x| ≤ R) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (X : Label n → Point d) (k l : ℕ),
      (k:ℝ)/population n ≤ U → (l:ℝ)/population n ≤ U →
        |markedAnchorPair M φ ψ n k X - markedAnchorPair M φ ψ n l X| ≤
          C*|(k:ℝ)/population n - (l:ℝ)/population n| := by
  have hR := (abs_nonneg _).trans (bφ 0)
  let B := R + 2*R*(Real.exp U*U)
  let E := 2*R*Real.exp U
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨(1+U)*(4*B*E) + 2*B^2, by positivity, ?_⟩
  intro n X k l hk hl
  wlog hkl : l ≤ k generalizing k l
  · rw [abs_sub_comm, abs_sub_comm ((k:ℝ)/population n)]
    exact this l k hl hk (le_of_not_ge hkl)
  let v := fun (i j : ℕ) => testCov (anchorCutMean M X (r ((j:ℝ)/population n)))
    (markedAnchorResponse M φ X i j) (markedAnchorResponse M ψ X i j)
  unfold markedAnchorPair anchorGridCov
  refine grid_sum_change (A := 4*B*E) (B := 2*B^2) (by unfold population; positivity)
    (by positivity) (v k) (v l) hkl hl ?_ ?_
  · intro j hj
    dsimp only [v]
    rw [mul_assoc (4*B)]
    exact abs_anchorCutCov_sub_le M X _
      (fun i => response_bound M bφ X hk j (X i)) (fun i => response_bound M bψ X hl j (X i))
      (fun i => horizon_change M bφ X hk hkl hj (X i))
      (fun i => horizon_change M bψ X hk hkl hj (X i))
  · intro j _
    dsimp only [v]
    exact abs_anchorCutCov_le M X _ (fun i => response_bound M bφ X hk j (X i))
      (fun i => response_bound M bψ X hk j (X i))

/-- Entrywise consistency allows the very same cloud to fit the response
and compute its conditional means on each cell. -/
theorem markedAnchorPair_consistent (M : Model d) (hφ : Measurable φ) (hψ : Measurable ψ)
    (bφ : ∀ x, |φ x| ≤ R) (bψ : ∀ x, |ψ x| ≤ R)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |markedAnchorPair M φ ψ n (completed n H) ω.1 - markedLimitCov M H φ H ψ|})
      atTop (𝓝 0) := by
  have hR := (abs_nonneg _).trans (bφ 0)
  let B := R + 2*R*(Real.exp H*H) + (R + 2*R*H) + 1
  let C := (1+H)*(4*B)
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  let η := (ε/2)/C
  have hη : 0 < η := div_pos (half_pos hε) hC
  have hdε : C*η ≤ ε/2 := (le_div_iff₀' hC).mp le_rfl
  let f := fun (n j : ℕ) => markedResponse M φ ((j:ℝ)/population n) H
  let g := fun (n j : ℕ) => markedResponse M ψ ((j:ℝ)/population n) H
  have ho := markedOracleCov_consistent M hφ hψ bφ bψ hH _ (half_pos hε)
  have hp := (markedGridCorrection_consistent hφ bφ M hH η hη).add
    ((markedGridCorrection_consistent hψ bψ M hH η hη).add ho)
  rw [add_zero, add_zero] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  intro ω hbad
  by_contra hout
  let k := completed n H
  let N := population n
  let X := ω.1
  have hN : 0 < N := by unfold N population; positivity
  have htime : (k:ℝ)/N ≤ H := (evidence_grid_time_bounds n hH).1
  have hf (j : ℕ) (hj : j ≤ k) (i : Label n) :
      |markedAnchorResponse M φ X k j (X i) - f n j (X i)| ≤ η := by
    have h : |markedGridCorrection M φ X (k-j) j (X i) -
        markedCorrection M φ ((j:ℝ)/N) H (X i)| < η :=
      lt_of_not_ge (fun he => hout (Or.inl ⟨j,hj,X i,Or.inl ⟨i,rfl⟩,he⟩))
    simpa only [markedAnchorResponse, f, markedCorrection, N, sub_sub_eq_add_sub,
      add_comm (markedGridCorrection _ _ _ _ _ _)] using h.le
  have hg (j : ℕ) (hj : j ≤ k) (i : Label n) :
      |markedAnchorResponse M ψ X k j (X i) - g n j (X i)| ≤ η := by
    have h : |markedGridCorrection M ψ X (k-j) j (X i) -
        markedCorrection M ψ ((j:ℝ)/N) H (X i)| < η :=
      lt_of_not_ge (fun he => hout (Or.inr (Or.inl ⟨j,hj,X i,Or.inl ⟨i,rfl⟩,he⟩)))
    simpa only [markedAnchorResponse, g, markedCorrection, N, sub_sub_eq_add_sub,
      add_comm (markedGridCorrection _ _ _ _ _ _)] using h.le
  let v := fun j : ℕ => testCov (anchorCutMean M X (r ((j:ℝ)/N)))
    (markedAnchorResponse M φ X k j) (markedAnchorResponse M ψ X k j)
  let w := fun j : ℕ => testCov (anchorCutMean M X (r ((j:ℝ)/N))) (f n j) (g n j)
  have hd (j : ℕ) (hj : j ≤ k) : |v j - w j| ≤ 4*B*η := by
    have ht := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hN.le).trans htime
    refine abs_anchorCutCov_sub_le M X _ (fun i => ?_) (fun i => ?_) (hf j hj) (hg j hj)
    · apply (response_bound M bφ X htime j (X i)).trans
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ R+2*R*H)).trans
        (le_add_of_nonneg_right zero_le_one)
    · apply (abs_markedResponse_le M bψ (by positivity) ht (X i)).trans
      exact (le_add_of_nonneg_left (by positivity : 0 ≤ R+2*R*(Real.exp H*H))).trans
        (le_add_of_nonneg_right zero_le_one)
  have hsum : |(∑ j ∈ Finset.range k, v j) - ∑ j ∈ Finset.range k, w j| ≤
      (k:ℝ)*(4*B*η) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j hj =>
      hd j (Finset.mem_range.mp hj).le)).trans_eq (by simp))
  have hnear : |markedAnchorPair M φ ψ n k X - anchorGridCov M n k X (f n) (g n)| ≤ C*η := by
    change |(v 0 + _/N) - (w 0 + _/N)| ≤ _
    rw [add_sub_add_comm, ← sub_div]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_pos hN]
    refine (add_le_add (hd 0 (Nat.zero_le _)) (div_le_div_of_nonneg_right hsum hN.le)).trans ?_
    calc
      _ = 4*B*η + ((k:ℝ)/N)*(4*B*η) := by ring
      _ ≤ 4*B*η + H*(4*B*η) := by gcongr
      _ = C*η := by unfold C; ring
  have hor : |anchorGridCov M n k X (f n) (g n) - markedLimitCov M H φ H ψ| < ε/2 :=
    lt_of_not_ge fun he => hout (Or.inr (Or.inr he))
  exact (not_lt_of_ge hbad) ((abs_sub_le _ (anchorGridCov M n k X (f n) (g n)) _).trans_lt
    ((add_lt_add_of_le_of_lt (hnear.trans hdε) hor).trans_eq (add_halves ε)))

/-- Every growing anchor budget and every physical event clock converging
to the given nonnegative time, including the first uncapped strict hit. -/
theorem subsampledMarkedCov_consistent (M : Model d) (B : AnchorBudget)
    (φ : ι → Point d → ℝ) (hφ : ∀ i, EvidenceBounds.BB (φ i))
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hK : ∀ e : ℝ, 0 < e → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | e ≤ |(K n ω:ℝ)/population n - t|}) atTop (𝓝 0))
    (i j : ι) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |subsampledMarkedCov M B φ n (K n ω) ω.1 i j - markedLimitCov M t (φ i) t (φ j)|})
      atTop (𝓝 0) := by
  obtain ⟨hi,A,bi⟩ := hφ i
  obtain ⟨hj,D,bj⟩ := hφ j
  have b₁ x : |φ i x| ≤ max A D := le_max_of_le_left (bi x)
  have b₂ x : |φ j x| ≤ max A D := le_max_of_le_right (bj x)
  simp only [subsampledMarkedCov, markedAnchorCov_apply]
  exact anchorVariance_at_random_index M.toSamplerData B (markedAnchorPair M (φ i) (φ j))
    (measurable_markedAnchorPair M hi hj) K ht hK
    (markedAnchorPair_consistent M hi hj b₁ b₂ ht)
    (fun _ => markedAnchorPair_horizon_bound M b₁ b₂) ε hε

theorem subsampledCompletedMarkedCov_consistent (M : Model d) (B : AnchorBudget)
    (φ : ι → Point d → ℝ) (hφ : ∀ i, EvidenceBounds.BB (φ i))
    {H : ℝ} (hH : 0 ≤ H) (i j : ι) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |subsampledMarkedCov M B φ n (completed n H) ω.1 i j - markedLimitCov M H (φ i) H (φ j)|})
      atTop (𝓝 0) := by
  apply subsampledMarkedCov_consistent M B φ hφ (fun n _ => completed n H) hH _ i j ε hε
  intro e he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [(Tendsto.const_div_atTop hN (1:ℝ)).eventually_lt_const he] with n hn
  have hr := completed_time_rounding n hH
  have hgood : |(completed n H:ℝ)/population n-H| < e := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1.2)]
    exact hr.2.trans_lt hn
  simp [hgood.not_ge]

theorem subsampledReportedMarkedCov_consistent (M : Model d) (B : AnchorBudget)
    (φ : ι → Point d → ℝ) (hφ : ∀ i, EvidenceBounds.BB (φ i)) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (i j : ι) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |subsampledMarkedCov M B φ n (stopIndex M.toSamplerData n ω δ) ω.1 i j -
        markedLimitCov M t (φ i) t (φ j)|})
      atTop (𝓝 0) :=
  subsampledMarkedCov_consistent M B φ hφ (fun n ω => stopIndex M.toSamplerData n ω δ) ht.le
    (fun _ => stopIndexLLN M hδ ht heq) i j ε hε

end NestedSampling
