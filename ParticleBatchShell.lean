module

public import ParticleBatchDensity
public import CenteredClassDrift

/-! # Constant-density approximation at the physical batch cut

The discrete version of G4.25 uses the density before the batch and
the reference cut after the batch. There is no error up to the old
cut. Beyond it each missed density step is charged only on the shell.
No regularity of a mark or continuity of a walk in the cut is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} (M : Model d)

theorem r_time_mem (n j : ℕ) : r (time n j) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (time_nonneg n j))⟩

private theorem density_deficit (n j : ℕ) {q : ℝ} {x : Point d}
    (hx : M.mass x ∈ Ico (r (time n j)) q) :
    |density M n j x - (r (time n j))⁻¹| ≤
      (q - r (time n (j+1))) / r (time n j) ^ 2 := by
  let b := r (time n j)
  have hb : 0 < b := Real.exp_pos _
  have hz : 0 < M.mass x := hb.trans_le hx.1
  rw [abs_of_nonpos (sub_nonpos.mpr (density_bounds M n j x).2), neg_sub]
  have h : 0 ≤ q - r (time n (j+1)) :=
    sub_nonneg.mpr (((r_time_lt n j).le.trans hx.1).trans hx.2.le)
  calc
    _ ≤ (q - r (time n (j+1))) / (b * M.mass x) := by
      rw [le_div_iff₀ (mul_pos hb hz), r_time_succ]
      have hl := mul_le_mul_of_nonneg_left (density_outer M n j hx.1) hb.le
      change (b⁻¹ - _) * (b * M.mass x) ≤ q - b * _
      rw [sub_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      linarith only [hl, hx.2]
    _ ≤ _ := div_le_div_of_nonneg_left h (sq_pos_of_pos hb)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hx.1 hb.le)

theorem abs_center_cut_sub_prior_le (n j : ℕ) (q : ℝ)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (bg : ∀ x, |g x| ≤ C) :
    |center M n j (cutTest M q g) -
      (r (time n j))⁻¹ * (∫ x, cutTest M q g x ∂M.prior)| ≤
        (q - r (time n (j+1))) ^ 2 / r (time n j) ^ 2 * C := by
  let b := r (time n j)
  let a := r (time n (j+1))
  let w := density M n j
  let G := cutTest M q g
  have hb : 0 < b := Real.exp_pos _
  have hC := (abs_nonneg _).trans (bg 0)
  rcases le_total q b with h | h
  · rw [center_cut M n j h, inv_mul_eq_div, sub_self, abs_zero]
    positivity
  have ha : a ≤ b := (r_time_lt n j).le
  have hgap : 0 ≤ q - a := sub_nonneg.mpr (ha.trans h)
  have mG : Measurable G := hg.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have bG (x) : |G x| ≤ C := by
    unfold G cutTest
    split
    · exact bg _
    · simpa using hC
  have iG : Integrable G M.prior :=
    .of_bound mG.aestronglyMeasurable C (ae_of_all _ bG)
  have iw : Integrable (fun x => w x * G x) M.prior :=
    (integrable_density M n j).mul_bdd mG.aestronglyMeasurable (ae_of_all _ bG)
  let D (x : Point d) := w x * G x - b⁻¹ * G x
  let A := M.mass ⁻¹' Ico b q
  have ms : MeasurableSet A := M.measurable_mass measurableSet_Ico
  have hs : A.indicator D = D := by
    funext x
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx D
    rw [indicator_of_notMem hx]
    by_cases hz : M.mass x < q
    · have hl : M.mass x < b := lt_of_not_ge fun h' => hx ⟨h', hz⟩
      simp [D, w, b, density_flat M n j hl]
    · simp [D, G, cutTest, hz]
  have hmass : M.prior.real A ≤ q - a := by
    change M.prior.real (M.mass ⁻¹' Ico b q) ≤ _
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h)]
    exact sub_le_sub_left ha _
  have hd : |∫ x, D x ∂M.prior| ≤ (q-a)^2 / b^2 * C := by
    rw [← hs, integral_indicator ms, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := (q-a)/b^2 * C)
      (measure_lt_top _ _) ?_).trans ?_
    · intro x hx
      unfold D
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul (density_deficit M n j hx) (bG x) (abs_nonneg _)
        (div_nonneg hgap (sq_nonneg _))
    · apply (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (q-a)/b^2*C)).trans_eq
      ring
  rw [center_eq_integral M n j mG bG, ← integral_const_mul,
    ← integral_sub iw (iG.const_mul b⁻¹)]
  exact hd

/-- Uniform over every possible physical cut. Stationarity is used only
on the constant-density part. The remaining bound is quadratic in the
distance to the next deterministic cut. -/
theorem abs_center_refresh_sub_prior_le {M : Model d} (S : RefreshSchedule M)
    (hrev : S.Reversible) (n j : ℕ) (q : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C) :
    |center M n j (cutTest M q (refreshProduct M S.moves q f)) -
      (r (time n j))⁻¹ * (∫ x, cutTest M q f x ∂M.prior)| ≤
        (q - r (time n (j+1))) ^ 2 / r (time n j) ^ 2 * C := by
  have he : (∫ x, cutTest M q (refreshProduct M S.moves q f) x ∂M.prior) =
      ∫ x, cutTest M q f x ∂M.prior := by
    let A := {x | M.mass x < q}
    have hm : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
    change (∫ x, A.indicator _ x ∂M.prior) = ∫ x, A.indicator f x ∂M.prior
    rw [integral_indicator hm, integral_indicator hm,
      setIntegral_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) q hf bf]
  rw [← he]
  exact abs_center_cut_sub_prior_le M n j q
    (measurable_refreshProduct M S.moves S.markov_moves q hf)
    (abs_refreshProduct_le M S.moves S.markov_moves q bf)

end ParticleReview.Batch
