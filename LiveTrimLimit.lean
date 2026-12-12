module

public import QuantileStability
public import TrimStability
public import BoundaryTrim
public import RecordTightness

/-! # Completed live means along convergent historical paths -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

private theorem abs_recordAt_sub_completed (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {g : Point d → ℝ} {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    |recordAt M n ω t g - recordMean M n ω (completed n t) g| ≤ B / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  let θ := population n * t - completed n t
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ' : θ ≤ 1 := by
    have h := Nat.lt_floor_add_one (population n * t)
    dsimp [θ, completed]
    linarith
  simp only [recordAt]
  split_ifs with he
  · simpa using div_nonneg hB hN.le
  · rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg hθ, abs_of_pos hN]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hθ').trans (hb _)) hN.le

/-- Interpolating a partial birth changes the strict-trim and single-site
formula for the completed live mean by at most two test norms divided by N. -/
theorem abs_liveMean_sub_interpolatedTrim_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t)
    (hinj : InjOn M.mass (recordedSites M.toSamplerData n ω (completed n t))) (f : Point d →ᵇ ℝ) :
    let k := completed n t
    let a := currentMass M n ω k
    let ρ := recordMeasureAt M n ω t
    |liveMean M.toSamplerData n ω k f -
      ((∫ x in {x | M.mass x < a}, f x ∂(ρ : Measure _)) +
        (1 - (ρ {x | M.mass x < a} : ℝ)) * f (deleted M.toSamplerData n ω (k+1)))| ≤
      2 * ‖f‖ / population n := by
  intro k a ρ
  let A := {x | M.mass x < a}
  let g := cutTest M a f
  let u := cutTest M a (fun _ => (1 : ℝ))
  let z := deleted M.toSamplerData n ω (k+1)
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hg : Measurable g := f.continuous.measurable.indicator hA
  have hgB (x) : |g x| ≤ ‖f‖ := by
    by_cases hx : M.mass x < a
    · simpa [g, cutTest, hx] using f.norm_coe_le_norm x
    · simp [g, cutTest, hx]
  have huB (x) : |u x| ≤ 1 := by
    by_cases hx : M.mass x < a <;> simp [u, cutTest, hx]
  have hF : (∫ x in A, f x ∂(ρ : Measure _)) = recordAt M n ω t g := by
    rw [← integral_indicator hA]
    exact integral_recordMeasureAt_bounded M n ω ht hg hgB
  have hU : (ρ A : ℝ) = recordAt M n ω t u := recordMeasureAt_apply M n ω ht A
  have hD := liveMean_eq_strictTrim_add_site_of_injOn M n ω k hinj f
  have h1 := abs_recordAt_sub_completed M n ω ht hgB
  have h2 := abs_recordAt_sub_completed M n ω ht huB
  change |liveMean M.toSamplerData n ω k f - ((∫ x in A, f x ∂(ρ : Measure _)) +
    (1 - (ρ A : ℝ)) * f z)| ≤ _
  rw [hF, hU, hD]
  change |recordMean M n ω k g + (1-recordMean M n ω k u)*f z -
    (recordAt M n ω t g + (1-recordAt M n ω t u)*f z)| ≤ _
  rw [show recordMean M n ω k g + (1-recordMean M n ω k u)*f z -
    (recordAt M n ω t g + (1-recordAt M n ω t u)*f z) =
      (recordMean M n ω k g - recordAt M n ω t g) +
      (recordAt M n ω t u - recordMean M n ω k u)*f z by ring]
  apply (abs_add_le ..).trans
  rw [abs_sub_comm (recordMean ..), abs_mul]
  exact (add_le_add h1 (mul_le_mul h2 (f.norm_coe_le_norm z) (abs_nonneg _) (by
    unfold population; positivity))).trans_eq (by ring)

/-- Deterministic particle transfer in S1 Lemma 6. Along actual rows with
convergent interpolated records and current cutoffs, the completed live
population converges uniformly on every signed bounded continuous test. -/
theorem tendstoUniformly_liveMean_of_recordPath (M : Model d) {H : ℝ} (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) (ω : (j : ℕ) → Noise M.toSamplerData (row j))
    {v : C(ClockInterval H, FiniteMeasure (Point d))} {q : C(ClockInterval H, ℝ)}
    (hp : Tendsto (fun j => recordMeasurePath M (row j) (ω j) H) atTop (𝓝 v))
    (ha : TendstoUniformly (fun j (t : ClockInterval H) =>
      currentMass M (row j) (ω j) (completed (row j) t)) q atTop)
    (hz : ∀ t, (v t : Measure _) {x | M.mass x = q t} = 0)
    (hunit : ∀ t, (v t {x | M.mass x < q t} : ℝ) = 1)
    (hinj : ∀ j k, InjOn M.mass (recordedSites M.toSamplerData (row j) (ω j) k))
    (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun j (t : ClockInterval H) =>
      liveMean M.toSamplerData (row j) (ω j) (completed (row j) t) f)
      (fun t => ∫ x in {x | M.mass x < q t}, f x ∂(v t : Measure _)) atTop := by
  let site := fun j (t : ClockInterval H) =>
    deleted M.toSamplerData (row j) (ω j) (completed (row j) t + 1)
  have htrim := tendstoUniformly_strictTrim_add_site M hp ha hz hunit site f
  have hsmall : Tendsto (fun j => 2*‖f‖/population (row j)) atTop (𝓝 0) :=
    (Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _).comp hr
  rw [Metric.tendstoUniformly_iff] at htrim ⊢
  intro ε hε
  filter_upwards [htrim (ε/2) (half_pos hε), hsmall.eventually_lt_const (half_pos hε)] with j hj hs
  intro t
  have hdist := hj t
  have hbound := abs_liveMean_sub_interpolatedTrim_le M (row j) (ω j) t.2.1 (hinj j _) f
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdist
    (show dist _ (liveMean M.toSamplerData (row j) (ω j) (completed (row j) t) f) < ε/2 from
      by rw [Real.dist_eq, abs_sub_comm]; exact hbound.trans_lt hs)).trans_eq (add_halves ε))

/-- The limiting unit quantile determines both the cutoff and the live trim from
convergence of the historical record paths alone, along runs with the physical
tie property. -/
theorem tendstoUniformly_liveMean_of_diffuse_recordPath (M : Model d) {H : ℝ} (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) (ω : ∀ j, Noise M.toSamplerData (row j))
    {v : C(ClockInterval H, FiniteMeasure (Point d))}
    {q : C(ClockInterval H, Icc (0 : ℝ) 1)}
    (hp : Tendsto (fun j => recordMeasurePath M (row j) (ω j) H) atTop (𝓝 v))
    (hdom : ∀ t, M.prior ≤ (v t : Measure (Point d)))
    (hz : ∀ t (a : Icc (0 : ℝ) 1), (v t : Measure (Point d)) {x | M.mass x = a} = 0)
    (hunit : ∀ t, (v t : Measure (Point d)).real {x | M.mass x < q t} = 1)
    (hinj : ∀ j k, InjOn M.mass (recordedSites M.toSamplerData (row j) (ω j) k))
    (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun j (t : ClockInterval H) =>
      liveMean M.toSamplerData (row j) (ω j) (completed (row j) t) f)
      (fun t => ∫ x in {x | M.mass x < q t}, f x ∂(v t : Measure _)) atTop := by
  let level : C(ClockInterval H, ℝ) := ⟨fun t => (q t : ℝ), continuous_subtype_val.comp q.continuous⟩
  exact tendstoUniformly_liveMean_of_recordPath M row hr ω (q := level) hp
    (tendstoUniformly_currentMass_and_level_atoms M row ω hp hdom hz hunit).1
    (fun t => hz t (q t)) hunit hinj f

end NestedSampling
