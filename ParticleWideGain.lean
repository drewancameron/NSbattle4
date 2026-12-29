module

public import ParticleWideMean
public import ParticleWideBase

/-! # Accumulated gain between two completed record times

The G2T.60 recursion on the two completed prefixes at h/2 and h. A positive mean
drift on each intervening batch yields a gain proportional to h even
after rounding both times to the logarithmic grid. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem weight_lower (k : Width n) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1)
    (hs : step k ≤ h/8) :
    h/8 ≤ ((completed k h : ℝ) - completed k (h/2)) * fraction k := by
  have hl := (sequential_le_time k _).trans (time_completed_le k (half_pos hh.1).le)
  have hr := lt_time_completed_succ k h
  rw [time_succ] at hr
  have hg := (time_gap_le k (completed k h)).trans
    (mul_le_of_le_one_left (fraction_pos k).le ((time_completed_le k hh.1.le).trans hh.2))
  rw [sub_mul]
  linarith only [hl,hr,hg,hs,fraction_le_step k,hh.1]

theorem mean_gain (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    {h b : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ j, completed (K n) (h/2) ≤ j → j < completed (K n) h →
        b ≤ ∫ ω, predictiveDrift S (K n) ω j f ∂runLaw M (K n)) →
      h/8*b ≤ (∫ ω, centeredRecord S (K n) ω (completed (K n) h) f ∂runLaw M (K n)) -
        (∫ ω, centeredRecord S (K n) ω (completed (K n) (h/2)) f ∂runLaw M (K n)) := by
  obtain ⟨_,_,hD⟩ := drift_moment S K hp hrev hh.1.le
  have hh0 := hh.1
  filter_upwards [(step_tendsto K hp).eventually_le_const (by positivity : 0 < h/8)]
    with n hs f hf bf hgain
  let k := K n
  let l := completed k (h/2)
  let u := completed k h
  let X (j : ℕ) := ∫ ω, centeredRecord S k ω j f ∂runLaw M k
  have hlu : l ≤ u := completed_mono k (half_le_self hh0.le)
  calc
    _ ≤ ((u : ℝ) - l) * fraction k * b :=
      mul_le_mul_of_nonneg_right (weight_lower k hh hs) hb.le
    _ = ∑ _j ∈ Finset.Ico l u, fraction k * b := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hlu, mul_assoc]
    _ ≤ ∑ j ∈ Finset.Ico l u, (X (j+1) - X j) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hjl,hju⟩ := Finset.mem_Ico.mp hj
      have ht := (time_mono k hju.le).trans (time_completed_le k hh0.le)
      have hi := (hD n j ht hf bf).1.integrable (by norm_num)
      have he := mean_step S k j (show BB f from ⟨hf,1,bf⟩) hi (A := univ) MeasurableSet.univ
      simp only [Measure.restrict_univ] at he
      exact (mul_le_mul_of_nonneg_left (hgain j hjl hju) (fraction_pos k).le).trans_eq he.symm
    _ = _ := Finset.sum_Ico_sub X hlu

end ParticleReview.Growing.Wide
