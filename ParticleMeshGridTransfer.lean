module

public import ParticleMeshGrid
public import ParticleMeshTail
public import ParticleMeshHitLaw

/-! # Approximating the rank moment by a fixed grid on an earlier prefix

Choose the mesh width and cap before taking either limit. The deterministic
denominator u replaces the actual scaled weight, and a finite collection of
completed totals at NJ suffices for every sufficiently large integer J. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {p h u v ε η : ℝ}

theorem meshIndex_weight (hu : 0 < u) :
    Tendsto (fun n => population n * remainingWeight n (meshIndex u n)) atTop (𝓝 u) := by
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => log (population n) - (meshIndex u n : ℝ) / population n)
      atTop (𝓝 (log u)) := by
    have hs := (hn.const_div_atTop 1).const_add (log u)
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards [(edge_log_top (-log u)).eventually (eventually_ge_atTop 0)] with n h
      have hp : 0 < population n := by unfold population; positivity
      have hl : (meshIndex u n : ℝ) / population n ≤ log (population n) + -log u :=
        (div_le_iff₀' hp).mpr (Nat.floor_le (mul_nonneg hp.le h))
      linarith
    refine Eventually.of_forall fun n => ?_
    have hp : 0 < population n := by unfold population; positivity
    have hl : log (population n) + -log u ≤ ((meshIndex u n : ℝ) + 1) / population n :=
      (le_div_iff₀' hp).mpr (Nat.lt_floor_add_one _).le
    rw [add_div] at hl
    linarith
  have he := ht.rexp
  rw [Real.exp_log hu] at he
  apply he.congr
  intro n
  rw [sub_eq_add_neg,exp_add,exp_log (by unfold population; positivity),remainingWeight,neg_div]
  rfl

private theorem fraction_close (hu : 0 < u) (hv : 0 < v) {x y : ℝ}
    (hx : 0 ≤ x) (hw : |v-u| ≤ ε) (hy : |x-y| ≤ ε) :
    |min 1 (x/v) - min 1 (y/u)| ≤ 2 * ε / u := by
  let t := min 1 (x/v)
  have ht : |t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ t from le_min zero_le_one (div_nonneg hx hv.le))]
    exact min_le_left ..
  have hh : |u*t-v*t| ≤ ε := by
    rw [← sub_mul,abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hw
  rw [le_div_iff₀' hu,← abs_of_pos hu,← abs_mul,abs_of_pos hu,mul_sub]
  refine (abs_sub_le _ (v*t) _).trans ((add_le_add hh ?_).trans_eq (two_mul ε).symm)
  rw [show v*t = min v x by unfold t; rw [mul_min_of_nonneg _ _ hv.le,mul_one,mul_div_cancel₀ _ hv.ne'],
    mul_min_of_nonneg _ _ hu.le,mul_one,mul_div_cancel₀ _ hu.ne']
  exact (abs_min_sub_min_le_max ..).trans (max_le hw hy)

theorem meshGrid_close (hu : 0 < u) (hv : 0 < v) (hh : 0 ≤ h) (hw : |v-u| ≤ ε)
    {X Y : ℝ → ℝ} (hx : ∀ a, 0 ≤ X a) {m : ℕ}
    (hy : ∀ i ∈ Finset.range m, |X (meshLevel p h i) - Y (meshLevel p h i)| ≤ ε) :
    |meshGrid p h m v X - meshGrid p h m u Y| ≤ m * (h * (2*ε/u)) := by
  rw [meshGrid,meshGrid,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  conv_rhs => rw [← nsmul_eq_mul,← Finset.card_range m,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg hh,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (fraction_close hu hv (hx _) hw (hy i hi)) hh

private theorem mesh_finite_tail (M : Model d) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (m : ℕ) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      ∃ i ∈ Finset.range m, ∃ k ≥ completed n J,
        ε ≤ |meshTotal M (a i) n ω k - meshTotal M (a i) n ω (completed n J)|} ≤ η := by
  induction m generalizing η with
  | zero => simp [hη.le]
  | succ m ih =>
    filter_upwards [ih (half_pos hη),meshTotal_tail M (ha m) he (half_pos hη)] with J hj hk
    filter_upwards [hj,hk] with n hn ht
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add hn ht).trans_eq (add_halves η)))
    rintro ω ⟨i,hi,h⟩
    rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).eq_or_lt with rfl|hle
    · exact Or.inr h
    exact Or.inl ⟨i,Finset.mem_range.mpr hle,h⟩

theorem meshMoment_prefix (M : Model d) (hu : 0 < u) (hp : 0 < p)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∃ m : ℕ, ∀ᶠ J : ℕ in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ε ≤ |meshMoment M p n ω (meshIndex u n) -
        meshGrid p h m u (fun a => meshTotal M a n ω (completed n J))|} ≤ η := by
  obtain ⟨R,hR,hq⟩ := gaussian_mesh_cutoff_population M u (half_pos hη)
  let h := ε/3
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (R^p / h)
  have hcap := (div_lt_iff₀ hh).mp hm
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  let e := u / (2*m)
  have hE : 0 < e := by unfold e; positivity
  have heq : (m:ℝ) * (h * (2*e/u)) = h := by unfold e; field_simp
  have hf := mesh_finite_tail M (meshLevel p h)
    (fun i => rpow_nonneg (by positivity) _) m hE (half_pos hη)
  refine ⟨h,hh,m,?_⟩
  filter_upwards [hf] with J hJ
  filter_upwards [hJ,hq,(edge_log_top (-log u)).eventually (eventually_ge_atTop (J:ℝ)),
    Metric.tendsto_nhds.mp (meshIndex_weight hu) _ hE] with n hn hqn hl hw
  rw [Real.dist_eq] at hw
  have hN : 0 < population n := by unfold population; positivity
  let k := meshIndex u n
  have hj : completed n J ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left hl hN.le)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hqn hn).trans_eq (add_halves η)))
  intro ω hω
  by_contra hb
  have hmax : currentMass M n ω k < R / population n := by
    rw [← RefreshSchedule.gaussian_currentMass]
    exact lt_of_not_ge fun hg => hb (.inl hg)
  have hz : 0 ≤ currentMass M n ω k := by
    rw [← RefreshSchedule.gaussian_currentMass]
    exact ((RefreshSchedule.gaussian M).currentMass_bounds n ω k).1
  have hgrid := meshGrid_error M hp hh.le m n ω k
    ((rpow_le_rpow (mul_nonneg hN.le hz) ((lt_div_iff₀' hN).mp hmax).le hp.le).trans hcap.le)
  have hv : 0 < population n * remainingWeight n k := mul_pos hN (exp_pos _)
  have hclose := meshGrid_close hu hv hh.le hw.le (p := p) (m := m)
    (X := fun a => meshTotal M a n ω k) (Y := fun a => meshTotal M a n ω (completed n J))
    (fun a => meshTotal_nonneg M a n ω k)
    (fun i hi => (lt_of_not_ge fun ht => hb (.inr ⟨i,hi,k,hj,ht⟩)).le)
  rw [heq] at hclose
  dsimp only at hgrid
  apply (show ε ≤ _ from hω).not_gt
  refine (abs_sub_le _ (meshGrid p h m (population n * remainingWeight n k)
    (fun a => meshTotal M a n ω k)) _).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hgrid.1)]
  linarith only [hgrid.2,hclose,show h = ε/3 from rfl,he]

end ParticleReview.Shrinking
