module

public import MarkedAnchorFit
public import MarkedAnchorTimeMesh

/-! # Cross-covariance on the anchor grid using the physical responses -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_anchorCutCov (M : Model d) {X : Ω → Label n → Point d}
    {a : Ω → ℝ} {f g : Ω → Point d → ℝ}
    (hX : Measurable X) (ha : Measurable a) (hf : ∀ i, Measurable (fun w => f w (X w i)))
    (hg : ∀ i, Measurable (fun w => g w (X w i))) :
    Measurable (fun w => testCov (anchorCutMean M (X w) (a w)) (f w) (g w)) := by
  have h1 := measurable_anchorAverage M (f := fun _ _ => 1) hX ha (fun _ => measurable_const)
  have hm := (measurable_anchorAverage M hX ha hf).div h1
  have hn := (measurable_anchorAverage M hX ha hg).div h1
  exact ((measurable_anchorAverage M (f := fun w x => f w x * g w x) hX ha
    (fun i => (hf i).mul (hg i))).div h1).sub (hm.mul hn)

theorem abs_anchorCutCov_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f g : Point d → ℝ} {B : ℝ} (bf : ∀ i, |f (X i)| ≤ B) (bg : ∀ i, |g (X i)| ≤ B) :
    |testCov (anchorCutMean M X a) f g| ≤ 2*B^2 := by
  have hp {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) : |x*y| ≤ B*B := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  exact (abs_sub ..).trans ((add_le_add
    (abs_anchorCutMean_le M X a (f := fun x => f x*g x) (fun i => hp (bf i) (bg i)))
    (hp (abs_anchorCutMean_le M X a bf) (abs_anchorCutMean_le M X a bg))).trans_eq (by ring))

theorem abs_anchorCutCov_sub_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f g F G : Point d → ℝ} {B e : ℝ} (bf : ∀ i, |f (X i)| ≤ B) (bG : ∀ i, |G (X i)| ≤ B)
    (hf : ∀ i, |f (X i)-F (X i)| ≤ e) (hg : ∀ i, |g (X i)-G (X i)| ≤ e) :
    |testCov (anchorCutMean M X a) f g - testCov (anchorCutMean M X a) F G| ≤ 4*B*e := by
  have hp {x y u v : ℝ} (hx : |x| ≤ B) (hv : |v| ≤ B)
      (hxu : |x-u| ≤ e) (hyv : |y-v| ≤ e) : |x*y-u*v| ≤ 2*B*e := by
    rw [show x*y-u*v=x*(y-v)+v*(x-u) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hx hyv (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul hv hxu (abs_nonneg _) ((abs_nonneg _).trans hv))).trans_eq (by ring)
  have h₁ := abs_anchorCutMean_le M X a (f := fun x => f x - F x) hf
  have h₂ := abs_anchorCutMean_le M X a (f := fun x => g x - G x) hg
  have h₃ := abs_anchorCutMean_le M X a (f := fun x => f x*g x-F x*G x)
    (fun i => hp (bf i) (bG i) (hf i) (hg i))
  rw [anchorCutMean_sub] at h₁ h₂ h₃
  unfold testCov
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add h₃ (hp (abs_anchorCutMean_le M X a bf)
    (abs_anchorCutMean_le M X a bG) h₁ h₂)).trans_eq (by ring))

theorem anchorCutCov_consistent (M : Model d) {a : ℝ} {b : ℕ → ℝ}
    (ha : a ∈ Ioc 0 1) (hb : ∀ n, b n ∈ Icc 0 1) (hba : Tendsto b atTop (𝓝 a))
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |testCov (anchorCutMean M ω.1 (b n)) f g -
      testCov (massCutMean M a) f g|}) atTop (𝓝 0) := by
  have bsq x : |f x*g x| ≤ B*B := by
    rw [abs_mul]
    exact mul_le_mul (bf x) (bg x) (abs_nonneg _) ((abs_nonneg _).trans (bf x))
  exact continuous_pair_row (runLaw M.toSamplerData) (g := fun p => p.1 - p.2)
    (by fun_prop) (anchorCutMean_consistent M ha hb hba (hf.mul hg) bsq)
    (continuous_pair_row (runLaw M.toSamplerData) (g := fun p => p.1 * p.2)
      (by fun_prop) (anchorCutMean_consistent M ha hb hba hf bf)
      (anchorCutMean_consistent M ha hb hba hg bg)) ε hε

def anchorGridCov (M : Model d) (n k : ℕ) (X : Label n → Point d)
    (f g : ℕ → Point d → ℝ) : ℝ :=
  let v := fun j : ℕ => testCov (anchorCutMean M X (r ((j : ℝ) / population n))) (f j) (g j)
  v 0 + (∑ j ∈ Finset.range k, v j) / population n

theorem markedAnchorCov_apply {ι : Type*} (M : Model d) (φ : ι → Point d → ℝ) (k : ℕ)
    (X : Label n → Point d) (i j : ι) :
    markedAnchorCov M φ n k X i j = anchorGridCov M n k X
      (markedAnchorResponse M (φ i) X k) (markedAnchorResponse M (φ j) X k) := by
  simp [markedAnchorCov, Matrix.sum_apply, anchorCutCovMatrix, anchorGridCov, div_eq_mul_inv, mul_comm]

private theorem inverse_population_zero :
    Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
  Filter.Tendsto.const_div_atTop
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop) _

def markedOracleCov (M : Model d) (φ ψ : Point d → ℝ) (n : ℕ) (X : Label n → Point d) (H : ℝ) : ℝ :=
  anchorGridCov M n (completed n H) X (fun j => markedResponse M φ ((j:ℝ)/population n) H)
    (fun j => markedResponse M ψ ((j:ℝ)/population n) H)

/-- Cross-covariance on the anchor grid, using the exact physical responses. -/
theorem markedOracleCov_consistent (M : Model d) {φ ψ : Point d → ℝ} {R : ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (bφ : ∀ x, |φ x| ≤ R) (bψ : ∀ x, |ψ x| ≤ R)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |markedOracleCov M φ ψ n ω.1 H -
      markedLimitCov M H φ H ψ|}) atTop (𝓝 0) := by
  let B := R + 2 * R * H
  have hR := (abs_nonneg _).trans (bφ 0)
  have hB : 0 ≤ B := by unfold B; positivity
  let G := fun s : ℝ => markedResponse M φ (max 0 (min s H)) H
  let F := fun s : ℝ => markedResponse M ψ (max 0 (min s H)) H
  have hm : Measurable (fun s : ℝ => max 0 (min s H)) :=
    measurable_const.max (measurable_id.min measurable_const)
  have hG : Measurable (Function.uncurry G) :=
    (boundedBorel_markedResponse M ⟨hφ,R,bφ⟩ hm (fun _ => le_max_left ..)
      (fun _ => max_le hH (min_le_right ..))).meas
  have hF : Measurable (Function.uncurry F) :=
    (boundedBorel_markedResponse M ⟨hψ,R,bψ⟩ hm (fun _ => le_max_left ..)
      (fun _ => max_le hH (min_le_right ..))).meas
  have bG (p : ℝ × Point d) : |G p.1 p.2| ≤ B :=
    abs_markedResponse_le M bφ (le_max_left ..) (max_le hH (min_le_right ..)) _
  have bF (p : ℝ × Point d) : |F p.1 p.2| ≤ B :=
    abs_markedResponse_le M bψ (le_max_left ..) (max_le hH (min_le_right ..)) _
  have hkey s (hs : s ∈ Icc 0 H) : G s = markedResponse M φ s H := by
    simp [G,min_eq_left hs.2,max_eq_right hs.1]
  have hkey' s (hs : s ∈ Icc 0 H) : F s = markedResponse M ψ s H := by
    simp [F,min_eq_left hs.2,max_eq_right hs.1]
  let u n (j : ℕ) := (j:ℝ)/population n
  let v n (ω : Noise M.toSamplerData n) j := testCov (anchorCutMean M ω.1 (r (u n j))) (G (u n j)) (F (u n j))
  let y n (s : ℝ) (ω : Noise M.toSamplerData n) :=
    if completed n s < completed n H then v n ω (completed n s) else 0
  let Z s := testCov (fluidLiveMean M s) (G s) (F s)
  have um (n) : Monotone (u n) := fun _ _ h => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h) (by unfold population; positivity)
  have up n j : 0 ≤ u n j := div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity)
  have bz s (hs : 0 ≤ s) : |Z s| ≤ 2*B^2 := by
    have ha : r s ∈ Ioc 0 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
    have h1 := abs_massCutMean_le M ha (fun x => bG (s,x))
    have h3 := abs_massCutMean_le M ha (fun x => bF (s,x))
    have h2 := abs_massCutMean_le M ha (f := fun x => G s x*F s x) (fun x => by
      rw [abs_mul]; exact mul_le_mul (bG (s,x)) (bF (s,x)) (abs_nonneg _) hB)
    unfold Z testCov
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    exact (add_le_add h2 (mul_le_mul h1 h3 (abs_nonneg _) hB)).trans_eq (by ring)
  have hy n : Measurable (Function.uncurry (y n)) := by
    have hj : Measurable (fun s : ℝ => completed n s) := (measurable_const.mul measurable_id).nat_floor
    have hmj (j) : Measurable (fun ω : Noise M.toSamplerData n => if j < completed n H then v n ω j else 0) := by
      split_ifs
      · exact measurable_anchorCutCov M measurable_fst measurable_const
          (fun i => hG.comp (measurable_const.prodMk (measurable_fst.eval (a := i))))
          (fun i => hF.comp (measurable_const.prodMk (measurable_fst.eval (a := i))))
      · exact measurable_const
    have hv : Measurable (fun p : Noise M.toSamplerData n × ℕ =>
        if p.2 < completed n H then v n p.1 p.2 else 0) :=
      measurable_from_prod_countable_left hmj
    exact hv.comp (measurable_snd.prodMk (hj.comp measurable_fst))
  have hz : Measurable Z := by
    have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
    have h := measurable_massCutMean M hr hG
    exact (measurable_massCutMean M hr (F := fun s x => G s x*F s x) (hG.mul hF)).sub (h.mul (measurable_massCutMean M hr hF))
  have by' n s ω : |y n s ω| ≤ 2*B^2 := by
    unfold y
    split_ifs
    · exact abs_anchorCutCov_le M _ _ (fun i => bG (_,ω.1 i)) (fun i => bF (_,ω.1 i))
    · rw [abs_zero]; positivity
  have hypo s (hs : s ∈ Ioo 0 H) (c : ℝ) (hc : 0<c) :
      Tendsto (fun n => runLaw M.toSamplerData n {ω | c ≤ |y n s ω - Z s|}) atTop (𝓝 0) := by
    let t n := u n (completed n s)
    have ha : r s ∈ Ioc 0 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
    have hb n : r (t n) ∈ Icc 0 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (up n _))⟩
    have hl : Tendsto (fun n => r (t n)) atTop (𝓝 (r s)) := by
      refine Metric.tendsto_nhds.mpr fun e he => ?_
      filter_upwards [inverse_population_zero.eventually_lt_const he] with n hn
      exact (evidence_grid_mass_bounds n hs.1.le).trans_lt hn
    have hprob := anchorCutCov_consistent M ha hb hl
      (hG.comp (measurable_const.prodMk measurable_id))
      (hF.comp (measurable_const.prodMk measurable_id)) (fun x => bG (s,x)) (fun x => bF (s,x)) _ (half_pos hc)
    have hk : ∀ᶠ n : ℕ in atTop, completed n s < completed n H := by
      filter_upwards [inverse_population_zero.eventually_lt_const (sub_pos.mpr hs.2)] with n hn
      by_contra! h
      have hu := (um n h).trans (evidence_grid_time_bounds n hs.1.le).1
      have hv := (evidence_grid_time_bounds n hH).2
      rw [add_div] at hv
      change u n (completed n H) ≤ s at hu
      dsimp only [u] at hu
      linarith
    have he := inverse_population_zero.const_mul (4*B*(3*R+2*R*H))
    rw [mul_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hk, he.eventually_lt_const (half_pos hc)] with n hn hn'
    apply measure_mono
    intro ω hω
    change c ≤ |(if completed n s < completed n H then v n ω (completed n s) else 0) - Z s| at hω
    rw [ite_eq_left hn] at hω
    have ht := (evidence_grid_time_bounds n hs.1.le).1
    have hr := (evidence_grid_time_bounds n hs.1.le).2
    rw [add_div] at hr
    have hdiff : s - t n ≤ 1/population n := by dsimp only [t,u]; linarith
    have bd := abs_anchorCutCov_sub_le M ω.1 (r (t n)) (f := G (t n)) (F := G s)
      (g := F (t n)) (G := F s)
      (fun i => bG (_,ω.1 i)) (fun i => bF (_,ω.1 i)) (fun i => by
        rw [hkey _ ⟨up n _,ht.trans hs.2.le⟩, hkey _ (Ioo_subset_Icc_self hs)]
        exact (abs_markedResponse_start_sub_le hφ bφ M (up n _) ht hs.2.le _).trans
          (mul_le_mul_of_nonneg_left hdiff (by positivity)))
      (fun i => by
        rw [hkey' _ ⟨up n _,ht.trans hs.2.le⟩, hkey' _ (Ioo_subset_Icc_self hs)]
        exact (abs_markedResponse_start_sub_le hψ bψ M (up n _) ht hs.2.le _).trans
          (mul_le_mul_of_nonneg_left hdiff (by positivity)))
    have bd' : (4*B) * ((3*R+2*R*H) * (1/population n)) < c/2 := by simpa only [mul_assoc] using hn'
    change c/2 ≤ |testCov (anchorCutMean M ω.1 (r (t n))) (G s) (F s) - Z s|
    by_contra! h
    exact (not_lt_of_ge hω) ((abs_sub_le _ (testCov (anchorCutMean M ω.1 (r (t n))) (G s) (F s)) _).trans_lt
      ((add_lt_add (bd.trans_lt bd') h).trans_eq (add_halves c)))
  have hsum := integral_row_error_consistent M H y Z hy hz
    (fun n s _ ω => by' n s ω) (fun s hs => bz s hs.1.le) hypo
  have heq (n) (ω : Noise M.toSamplerData n) :
      (∫ s in Ioo 0 H, y n s ω) = (∑ j ∈ Finset.range (completed n H), v n ω j)/population n := by
    have h := integral_completed_step n (fun j => if j<completed n H then v n ω j else 0) hH
    rw [intervalIntegral.integral_of_le hH,integral_Ioc_eq_integral_Ioo] at h
    have he : (∑ j ∈ Finset.range (completed n H), if j < completed n H then v n ω j else 0) =
        ∑ j ∈ Finset.range (completed n H), v n ω j :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    simpa only [y, he, lt_irrefl, ite_false,mul_zero,add_zero] using h
  have h0 := anchorCutCov_consistent M (a := (1:ℝ)) (b := fun _ => (1:ℝ))
    (by simp) (fun _ => by simp) tendsto_const_nhds
    (hG.comp (measurable_const.prodMk measurable_id))
      (hF.comp (measurable_const.prodMk measurable_id)) (fun x => bG (0,x)) (fun x => bF (0,x))
  have htarget : markedLimitCov M H φ H ψ =
      testCov (massCutMean M 1) (G 0) (F 0) + ∫ s in Ioo 0 H, Z s := by
    rw [markedLimitCov_eq_response M ⟨hφ,R,bφ⟩ ⟨hψ,R,bψ⟩ hH hH,min_self,hkey 0 ⟨le_rfl,hH⟩,hkey' 0 ⟨le_rfl,hH⟩]
    have hm : massCutMean M 1 = (fun f => ∫ x, f x ∂M.prior) := funext (massCutMean_one M)
    rw [hm]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => by
      simp only [Z,hkey _ (Ioo_subset_Icc_self hs),hkey' _ (Ioo_subset_Icc_self hs)])
  have hinit n (ω : Noise M.toSamplerData n) : markedOracleCov M φ ψ n ω.1 H =
      testCov (anchorCutMean M ω.1 1) (G 0) (F 0) + ∫ s in Ioo 0 H, y n s ω := by
    rw [heq,markedOracleCov,anchorGridCov]
    congr 1
    · simp [r,hkey 0 ⟨le_rfl,hH⟩,hkey' 0 ⟨le_rfl,hH⟩]
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [v]
      rw [hkey _ ⟨up n j,(um n (Nat.le_of_lt (Finset.mem_range.mp hj))).trans
        (evidence_grid_time_bounds n hH).1⟩]
      rw [hkey' _ ⟨up n j,(um n (Nat.le_of_lt (Finset.mem_range.mp hj))).trans
        (evidence_grid_time_bounds n hH).1⟩]
  have hj := (h0 _ (half_pos hε)).add (hsum _ (half_pos hε))
  rw [add_zero] at hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj (fun _ => bot_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change ε ≤ |markedOracleCov M φ ψ n ω.1 H - markedLimitCov M H φ H ψ| at hω
  rw [hinit,htarget,add_sub_add_comm] at hω
  by_contra h
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at h
  exact hω.not_gt ((abs_add_le ..).trans_lt ((add_lt_add h.1 h.2).trans_eq (add_halves ε)))

end NestedSampling
