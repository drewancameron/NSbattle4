module

public import ParticleG4
public import ParticleG4Unit
import MovingCutMeasurability
import MovingCutTimeModulus
import RefreshCovarianceRegularity

/-! # G4. Split-time survival conditional on related pairs

The terminal cloud is fixed. Among ordered distinct pairs with the same
founder, count the proportion still related after resetting at l. The
profile is identically zero on a row with no such pair.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {t l : ℝ}

def splitProfile (n : ℕ) (ω : Noise M.toSamplerData n) (l t : ℝ) : ℝ :=
  splitPairs S n ω l t (fun _ => 1) (fun _ => 1) /
    splitPairs S n ω 0 t (fun _ => 1) (fun _ => 1)

def splitProfileLimit (l t : ℝ) : ℝ :=
  splitIntegral S l t (fun _ => 1) (fun _ => 1) / (cutVariance S t + t)

theorem splitProfile_fallback (n : ℕ) (ω : Noise M.toSamplerData n)
    (h : splitPairs S n ω 0 t (fun _ => 1) (fun _ => 1) = 0) (l : ℝ) :
    splitProfile S n ω l t = 0 := by simp [splitProfile,h]

theorem splitProfile_bounds (n : ℕ) (ω : Noise M.toSamplerData n) (hl : l ∈ Icc 0 t) :
    splitProfile S n ω l t ∈ Icc (0:ℝ) 1 ∧
      splitProfile S n ω l t * splitPairs S n ω 0 t (fun _ => 1) (fun _ => 1) =
        splitPairs S n ω l t (fun _ => 1) (fun _ => 1) := by
  let u : Point d → ℝ := fun _ => 1
  let X s := splitPairs S n ω s t u u
  have hm : AntitoneOn X (Icc 0 t) :=
    splitPairs_antitone S n ω t (fun _ => zero_le_one) (fun _ => zero_le_one)
  have ht := hl.1.trans hl.2
  have hx : 0 ≤ X l := (splitPairs_self S n ω t u u).symm.le.trans
    (hm hl ⟨ht,le_rfl⟩ hl.2)
  have hy := hm ⟨le_rfl,ht⟩ hl hl.1
  change X l / X 0 ∈ Icc (0:ℝ) 1 ∧ X l / X 0 * X 0 = X l
  rcases (hx.trans hy).eq_or_lt with h|h
  · have he := hx.antisymm (hy.trans h.ge)
    simp [← h,← he]
  exact ⟨⟨div_nonneg hx h.le,(div_le_one h).mpr hy⟩,div_mul_cancel₀ _ h.ne'⟩

/-- Uniform in reset time including zero and the terminal time. The
normalization is controlled by the deterministic limit even at fallback. -/
theorem splitProfile_uniform (hrev : S.Reversible) (ht : 0 < t) :
    UniformRowL2 M t (fun n ω l => splitProfile S n ω l t - splitProfileLimit S l t) := by
  let : Nonempty (ClockInterval t) := ⟨⟨0,le_rfl,ht.le⟩⟩
  let u : Point d → ℝ := fun _ => 1
  have hu : Measurable u := measurable_const
  have bu : ∀ x, |u x| ≤ 1 := fun _ => abs_one.le
  let D := cutVariance S t + t
  obtain ⟨hm,hb⟩ := movingCut_test_bound M hu bu (r t)
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (refreshXiCov_self_nonneg M S.moves S.markov_moves ht.le hm ⟨_,hb⟩) ht
  let E n ω l := splitProfile S n ω l t - splitProfileLimit S l t
  let A n := supError t (fun ω l => splitPairs S n ω l t u u - splitIntegral S l t u u)
  have ha := splitTimeGenealogy S hrev ht.le hu hu bu bu
  have hd n ω l (hl : l ∈ Icc 0 t) : |E n ω l| ≤ (2/D) * A n ω := by
    obtain ⟨hp,he⟩ := splitProfile_bounds S n ω hl
    let P := splitProfile S n ω l t
    let X s := splitPairs S n ω s t u u
    let Y s := splitIntegral S s t u u
    have h₀ : |D - X 0| ≤ A n ω := by
      rw [abs_sub_comm,show D = Y 0 from (splitIntegral_unit_zero S hrev ht.le).symm]
      exact le_ciSup (ha.1 n ω) ⟨0,le_rfl,ht.le⟩
    have h₁ : |X l - Y l| ≤ A n ω := le_ciSup (ha.1 n ω) ⟨l,hl⟩
    have he' : P * X 0 = X l := he
    change |P - Y l / D| ≤ _
    rw [sub_div' hD.ne',abs_div,abs_of_pos hD,div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hD,show P*D-Y l = P*(D-X 0)+(X l-Y l) by rw [mul_sub,he']; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg hp.1).le.trans hp.2)).trans h₀) h₁
  have hc : ContinuousOn (fun l => splitProfileLimit S l t) (Icc 0 t) :=
    (continuousOn_splitIntegral S hrev ht.le hu hu bu bu).div_const _
  have hs n : Measurable (supError t (E n)) := by
    apply measurable_supError_of_right ht.le _ _ (fun ω => ⟨_,hd n ω⟩)
    · intro l _
      exact ((measurable_splitPairs S n l t hu hu).div
        (measurable_splitPairs S n 0 t hu hu)).sub_const _
    intro ω l hl
    have hr : ContinuousWithinAt (fun v => splitProfile S n ω v t) (Ici l) l := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_completed_eq_right n l] with v hv
      simp only [splitProfile,splitPairs,hv]
    exact hr.sub ((hc l ⟨hl.1,hl.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hl.2) (Icc_subset_Icc_left hl.1)))
  refine ⟨fun n ω => ⟨_,forall_mem_range.mpr fun l => hd n ω _ l.2⟩,
    (ha.2.const_mul (2/D)).of_dom (fun n => (hs n).aestronglyMeasurable) ?_⟩
  intro n ω
  rw [abs_of_nonneg (show 0 ≤ supError t (E n) ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact ciSup_le fun l : ClockInterval t => hd n ω _ l.2

theorem splitProfile_integral (hrev : S.Reversible) (ht : 0 < t) :
    let E n := supError t (fun ω l => splitProfile S n ω l t - splitProfileLimit S l t)
    (∀ n, Integrable (fun ω => (E n ω)^2) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, (E n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  (splitProfile_uniform S hrev ht).2.integral_sq

end ParticleReview
