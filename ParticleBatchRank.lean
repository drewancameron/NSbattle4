module

public import ParticleBatchTrim
public import ParticleBatchShell

/-! # Stability of the next batch cut

The G3.31 comparison uses the historical record through k and the
reference mass exp(-t_{k+1}). Both rank tests compare with 1-p.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} (M : Model d)

theorem abs_center_le (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |center M n k f| ≤ (1+k*fraction n)*C := by
  rw [center_eq_integral M n k hf hb, ← Real.norm_eq_abs, ← center_one M n k,
    center_eq_integral M n k measurable_const (C := 1) (fun _ => by simp)]
  simp only [mul_one, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((integrable_density M n k).mul_const C)
  refine ae_of_all _ fun x => ?_
  have hd := zero_lt_one.trans_le (density_bounds M n k x).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (hb x) hd.le

theorem center_increment (n k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ center M n k (cutTest M b (fun _ => 1)) -
      center M n k (cutTest M a (fun _ => 1)) := by
  let g c := cutTest M c (fun _ => 1)
  have hi (c) : Integrable (g c) M.prior :=
    (integrable_const _).indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hp (c) (hc : c ∈ Icc (0:ℝ) 1) : (∫ x, g c x ∂M.prior) = c := by
    change (∫ x, {y | M.mass y < c}.indicator (1 : Point d → ℝ) x ∂M.prior) = _
    rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const), prior_mass_cut M hc]
  have hmon (t : ℝ) : fluidLiveMean M t (g a) ≤ fluidLiveMean M t (g b) := by
    rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral]
    refine div_le_div_of_nonneg_right (integral_mono (hi a).integrableOn
      (hi b).integrableOn ?_) (Real.exp_pos _).le
    intro x
    by_cases h : M.mass x < a
    · simp [g, cutTest, h, h.trans_le hab]
    · simp [g, cutTest, h]; split <;> norm_num
  rw [center, center, hp a ⟨ha,hab.trans hb⟩, hp b ⟨ha.trans hab,hb⟩]
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range k)
    (fun i _ => hmon (time n (i+1)))) (fraction_pos n).le
  unfold g at hs
  linarith only [hs]

variable {M} (S : RefreshSchedule M) (n : ℕ) (ω : Noise M n) (k : ℕ)

def strictCutError : ℝ :=
  ⨆ a : Icc (0:ℝ) 1, |centeredRecord S n ω k (cutTest M a (fun _ => 1))|

theorem le_strictCutError {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    |centeredRecord S n ω k (cutTest M a (fun _ => 1))| ≤ strictCutError S n ω k := by
  let F (u : Icc (0:ℝ) 1) := |centeredRecord S n ω k (cutTest M u (fun _ => 1))|
  apply le_ciSup (f := F) _ ⟨a,ha⟩
  refine ⟨Real.sqrt (population (n+1)) * ((1+k*fraction n)*1 + (1+k*fraction n)*1),
    forall_mem_range.mpr fun u => ?_⟩
  let g := cutTest M u (fun _ => 1)
  have hm : Measurable g := measurable_const.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hb (x) : |g x| ≤ 1 := by unfold g cutTest; split <;> norm_num
  unfold F
  rw [centeredRecord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_recordMean_le S n ω k hb) (abs_center_le M n k hm hb))) (Real.sqrt_nonneg _)

/-- Uniform over all batch indices and noise streams, with no condition
on the multiplicities of the masses on either side of the cut. -/
theorem scaled_threshold_le :
    Real.sqrt (population (n+1)) * |threshold S n ω k - r (time n (k+1))| ≤
      strictCutError S n ω k := by
  let N := population (n+1)
  let a := r (time n (k+1))
  let q := threshold S n ω k
  let F (u : ℝ) := center M n k (cutTest M u (fun _ => 1))
  let G (u : ℝ) := recordMean S n ω k (cutTest M u (fun _ => 1))
  let D := strictCutError S n ω k / Real.sqrt N
  have hs : 0 < Real.sqrt N := by unfold N population; positivity
  have ha : a ∈ Icc (0:ℝ) 1 := r_time_mem n (k+1)
  have hq : q ∈ Icc (0:ℝ) 1 := threshold_mem S n ω k
  have herr (u) (hu : u ∈ Icc (0:ℝ) 1) : |G u - F u| ≤ D := by
    unfold D
    rw [le_div_iff₀ hs, mul_comm, ← abs_of_pos hs, ← abs_mul]
    exact le_strictCutError S n ω k hu
  have hd : 0 ≤ D := (abs_nonneg _).trans (herr q hq)
  have hrank (u) : 1 - fraction n < G u ↔ q < u := strict_rank S n ω k u
  have hinc {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      v-u ≤ F v - F u := center_increment M n k hu huv hv
  have he : F a = 1 - fraction n := survivor_mass M n k
  change Real.sqrt N * |q-a| ≤ _
  rw [mul_comm, ← le_div_iff₀ hs]
  change |q-a| ≤ D
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra! h
    obtain ⟨u,hqu,hu⟩ := exists_between (show q < a-D by linarith only [h])
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hq.1.trans hqu.le, by linarith [ha.2]⟩
    have hi := hinc hu'.1 (by linarith : u ≤ a) ha.2
    linarith only [hi, he, hu, (abs_le.mp (herr u hu')).2, (hrank u).mpr hqu]
  · by_cases h : q ≤ a
    · linarith only [h, hd]
    have hi := hinc ha.1 (le_of_not_ge h) hq.2
    have hg : G q ≤ 1 - fraction n := not_lt.mp fun h' => (lt_irrefl q) ((hrank q).mp h')
    linarith only [hi, he, hg, (abs_le.mp (herr q hq)).1]

end ParticleReview.Batch
