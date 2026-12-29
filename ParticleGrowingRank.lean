module

public import ParticleGrowingTrim
public import ParticleGrowingShell

/-! # Stability of the next batch cut

The G3.31 comparison uses the historical record through j and the
reference mass exp(-t_{j+1}). Both rank tests compare with 1-p.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d)

theorem abs_center_le (k : Width n) (j : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |center M k j f| ≤ (1+j*fraction k)*C := by
  rw [center_eq_integral M k j hf hb, ← Real.norm_eq_abs, ← center_one M k j,
    center_eq_integral M k j measurable_const (C := 1) (fun _ => by simp)]
  simp only [mul_one, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((integrable_density M k j).mul_const C)
  refine ae_of_all _ fun x => ?_
  have hd := zero_lt_one.trans_le (density_bounds M k j x).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left (hb x) hd.le

theorem center_increment (k : Width n) (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ center M k j (cutTest M b (fun _ => 1)) -
      center M k j (cutTest M a (fun _ => 1)) := by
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
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range j)
    (fun i _ => hmon (time k (i+1)))) (fraction_pos k).le
  unfold g at hs
  linarith only [hs]

variable {M} (S : RefreshSchedule M) (k : Width n) (ω : Noise M k) (j : ℕ)

def strictCutError : ℝ :=
  ⨆ a : Icc (0:ℝ) 1, |centeredRecord S k ω j (cutTest M a (fun _ => 1))|

theorem le_strictCutError {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    |centeredRecord S k ω j (cutTest M a (fun _ => 1))| ≤ strictCutError S k ω j := by
  let F (u : Icc (0:ℝ) 1) := |centeredRecord S k ω j (cutTest M u (fun _ => 1))|
  apply le_ciSup (f := F) _ ⟨a,ha⟩
  refine ⟨Real.sqrt (population n) * ((1+j*fraction k)*1 + (1+j*fraction k)*1),
    forall_mem_range.mpr fun u => ?_⟩
  let g := cutTest M u (fun _ => 1)
  have hm : Measurable g := measurable_const.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hb (x) : |g x| ≤ 1 := by unfold g cutTest; split <;> norm_num
  unfold F
  rw [centeredRecord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_recordMean_le S k ω j hb) (abs_center_le M k j hm hb))) (Real.sqrt_nonneg _)

/-- Uniform over all batch indices and noise streams, with no condition
on the multiplicities of the masses on either side of the cut. -/
theorem scaled_threshold_le :
    Real.sqrt (population n) * |threshold S k ω j - r (time k (j+1))| ≤
      strictCutError S k ω j := by
  let N := population n
  let a := r (time k (j+1))
  let q := threshold S k ω j
  let F (u : ℝ) := center M k j (cutTest M u (fun _ => 1))
  let G (u : ℝ) := recordMean S k ω j (cutTest M u (fun _ => 1))
  let D := strictCutError S k ω j / Real.sqrt N
  have hs : 0 < Real.sqrt N := by unfold N population; positivity
  have ha : a ∈ Icc (0:ℝ) 1 := r_time_mem k (j+1)
  have hq : q ∈ Icc (0:ℝ) 1 := threshold_mem S k ω j
  have herr (u) (hu : u ∈ Icc (0:ℝ) 1) : |G u - F u| ≤ D := by
    unfold D
    rw [le_div_iff₀ hs, mul_comm, ← abs_of_pos hs, ← abs_mul]
    exact le_strictCutError S k ω j hu
  have hd : 0 ≤ D := (abs_nonneg _).trans (herr q hq)
  have hrank (u) : 1 - fraction k < G u ↔ q < u := strict_rank S k ω j u
  have hinc {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      v-u ≤ F v - F u := center_increment M k j hu huv hv
  have he : F a = 1 - fraction k := survivor_mass M k j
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
    have hg : G q ≤ 1 - fraction k := not_lt.mp fun h' => (lt_irrefl q) ((hrank q).mp h')
    linarith only [hi, he, hg, (abs_le.mp (herr q hq)).1]

end ParticleReview.Growing
