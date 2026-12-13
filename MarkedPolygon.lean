module

public import MarkedCompletedApproximation
public import PolygonTimeModulus
public import RecordTightness

/-! # Signed completed sums on the common observation polygon -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- A mesh interval crosses at most one completed replacement. -/
private theorem liveMean_mesh_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t - s ≤ 1 / population n) :
    |liveMean M.toSamplerData n ω (completed n t) f -
      liveMean M.toSamplerData n ω (completed n s) f| ≤ 2*U / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have hU := (abs_nonneg _).trans (hu 0)
  have h₁ : completed n s ≤ completed n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hst hN.le)
  have h₂ : completed n t < completed n s + 2 := by
    unfold completed
    apply Nat.floor_lt (mul_nonneg hN.le (hs.trans hst)) |>.mpr
    push_cast
    linarith [Nat.lt_floor_add_one (population n*s), (le_div_iff₀ hN).mp ht]
  rcases show completed n t = completed n s ∨ completed n t = completed n s + 1 by omega with h | h
  · rw [h,sub_self,abs_zero]; positivity
  rw [h, le_div_iff₀ hN,mul_comm,← abs_of_pos hN,← abs_mul]
  rw [population_mul_liveMean_succ_sub]
  exact (abs_sub ..).trans ((add_le_add (hu _) (hu _)).trans_eq (two_mul U).symm)

private theorem polygon_mesh_le (n : ℕ) (w : ℝ → Coord m l → ℝ) (c : Coord m l)
    {U : ℝ} (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ 1/population n →
      |w t c - w s c| ≤ 4*U / sqrt (population n)) (t : ClockInterval H) :
    |w t c - polygonPath (by omega : 0 < n+2) H w t c| ≤ 4*U / sqrt (population n) := by
  rw [abs_sub_comm,← Real.dist_eq]
  apply dist_polygon_le_of_nearby (by omega : 0 < n+2) w c t
  intro u hu
  rw [Subtype.dist_eq,Real.dist_eq] at hu
  simp only [Nat.cast_add,Nat.cast_ofNat] at hu
  rw [Real.dist_eq]
  rcases le_total (t:ℝ) (u:ℝ) with htu | hut
  · exact h _ _ t.2.1 htu (abs_le.mp hu).2
  rw [abs_sub_comm]
  rw [abs_sub_comm] at hu
  exact h _ _ u.2.1 hut (abs_le.mp hu).2

private theorem mesh_scale {N U : ℝ} (hN : 0 < N) {x y : ℝ}
    (hx : |x| ≤ 2*U/N) (hy : |y| ≤ 2*U/N) :
    |sqrt N * (x-y)| ≤ 4*U / sqrt N := by
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hx hy))
    (sqrt_nonneg _)).trans_eq
  field_simp
  ring_nf
  rw [sq_sqrt hN.le]
  ring

/-- A uniform deterministic comparison, including the endpoint H of the
shortened last cell. It uses the same polygon as the first-hit path law. -/
theorem markedProjection_polygon_le (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin m) (j : Fin l)
    (hj : F.record i = F.base j) {U : ℝ} (hu : ∀ x, |F.base j x| ≤ U)
    (t : ClockInterval H) :
    |markedFluctuation M n ω t (F.record i) - markedProjectionPath hH i j
      (polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω)) t| ≤
      (7+8*H)*U / sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hU := (abs_nonneg _).trans (hu 0)
  have hf := (F.continuous_base j).measurable
  apply (markedProjection_bound M F hH n ω _ i j hj hu (E := 4*U/sqrt (population n)) ?_ ?_ t).trans_eq
  · ring
  · apply polygon_mesh_le
    intro s v hs hsv hv
    simp only [fluctuation,observation,centre,hj,← mul_sub]
    rw [sub_sub_sub_comm]
    have hm : U * (v-s) ≤ 2*U/population n :=
      (mul_le_mul_of_nonneg_left hv hU).trans (by field_simp; linarith)
    exact mesh_scale hN ((abs_recordAt_sub_le M n ω hs hsv hu).trans hm)
      ((abs_fluidRecordMean_time_sub_le M hs hsv hf hu).trans hm)
  · apply polygon_mesh_le
    intro s v hs hsv hv
    simp only [fluctuation,observation,centre,← mul_sub]
    rw [sub_sub_sub_comm]
    apply mesh_scale hN (liveMean_mesh_le M n ω hu hs hsv hv)
    rw [abs_sub_comm]
    exact (abs_fluidLiveMean_time_sub_le M hs hsv hf hu).trans
      ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*U)).trans_eq (by ring))

/-- One deterministic envelope works simultaneously for a finite family of
matched record/live pairs. Repeated marks are allowed. -/
theorem markedProjection_raw_error (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (j : Fin m → Fin l) (hj : ∀ i, F.record i = F.base (j i)) :
    ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω (t : ClockInterval H) (i : Fin m),
        |markedFluctuation M n ω t (F.record i) - markedProjectionPath hH i (j i)
          (polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω)) t| ≤ E n ω := by
  choose B hB using F.bounded_base
  have hn (i) := (abs_nonneg _).trans (hB i 0)
  let U := ∑ i, B i
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hn i
  have hb (i) (x) : |F.base i x| ≤ U :=
    (hB i x).trans (Finset.single_le_sum (f := B) (fun k _ => hn k) (Finset.mem_univ i))
  let a (n : ℕ) := (7+8*H)*U / sqrt (population n)
  refine ⟨fun n _ => a n,fun _ => measurable_const,fun _ => memLp_const _,?_,
    fun n ω t i => markedProjection_polygon_le M F hH n ω i (j i) (hj i) (hb _) t⟩
  have ha (n) : 0 ≤ a n := by dsimp [a]; positivity
  have he n : lpNorm (fun _ : Noise M.toSamplerData n => a n) 2 (runLaw M.toSamplerData n) = a n := by
    simp [Real.norm_of_nonneg (ha n)]
  simp_rw [he]
  exact Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)) _

end NestedSampling
