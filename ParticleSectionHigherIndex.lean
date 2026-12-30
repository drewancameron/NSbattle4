module

public import ParticleSectionMeanSquareIndex

/-! # Transferring moment bounds through a deterministic cap

Only the upper tail at one horizon is needed. The exceptional set can be
nonmeasurable since its measurable envelope has the same outer measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

def SectionCapped (π : Measure X) (μ : Measure Ω)
    (J : ∀ n, DirectNoise X Ω n → ℕ) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ r : ℕ, Tendsto (fun n => population n ^ r * (directLaw π μ n).real
    {ζ | NestedSampling.completed n T < J n ζ}) atTop (𝓝 0)

theorem section_capped_deterministic (π : Measure X) (μ : Measure Ω) (hH : 0 ≤ H) :
    SectionCapped π μ (fun n _ => NestedSampling.completed n H) := by
  refine ⟨H,hH,fun r => ?_⟩
  simp

private theorem capped_of_index (h : ∀ ε : ℝ, 0 < ε → ∀ r : ℕ,
    Tendsto (fun n => population n ^ r * (directLaw π μ n).real
      {ζ | ε ≤ |(J n ζ : ℝ) / population n - H|}) atTop (𝓝 0)) :
    SectionCapped π μ J := by
  refine ⟨|H|+1,by positivity,fun r => ?_⟩
  have ht : H < |H|+1 := (le_abs_self H).trans_lt (lt_add_one _)
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity))
    (h _ (sub_pos.mpr ht) r)
  intro ζ hζ
  have hn : 0 < population n := by unfold population; positivity
  have hu : |H|+1 < (J n ζ : ℝ) / population n :=
    (lt_div_iff₀' hn).mpr (Nat.lt_of_floor_lt hζ)
  exact (sub_le_sub hu.le le_rfl).trans (le_abs_self _)

theorem SectionStop.tail_cap (stop : SectionStop π μ z F L δ H) :
    SectionCapped π μ (fun n ζ => History.index z L δ n (directHistory z F n ζ)) := by
  apply capped_of_index (H := H)
  intro ε he r
  simpa only [Set.preimage_ofPred_eq] using stop.index he r

theorem SectionStop.tail_cap_deadline (stop : SectionStop π μ z F L δ H) (b : ℕ → ℝ)
    (hb : ∃ c > H, ∀ᶠ n in atTop, c ≤ b n) :
    SectionCapped π μ (fun n ζ => History.deadline z L δ (b n) n (directHistory z F n ζ)) := by
  apply capped_of_index (H := H)
  intro ε he r
  simpa only [Set.preimage_ofPred_eq] using stop.capped_small b hb he r

private theorem indicator_lp {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] {E : Set A} (he : MeasurableSet E)
    {b : ℝ} (hb : 0 ≤ b) {p : ℕ} (hp : 0 < p) :
    lpNorm (E.indicator (fun _ => b)) p P = (P.real E * b^p) ^ (p : ℝ)⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
    (measurable_const.indicator he).aestronglyMeasurable, ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast]
  have h : (fun x => ‖E.indicator (fun _ => b) x‖ ^ p) = E.indicator (fun _ => b^p) := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx,Real.norm_eq_abs,abs_of_nonneg hb]
    · simp [hx,zero_pow hp.ne']
  rw [h,integral_indicator_const _ he,smul_eq_mul]

theorem section_rare_lp {E : ∀ n, Set (DirectNoise X Ω n)}
    (he : ∀ r : ℕ, Tendsto (fun n => population n ^ r * (directLaw π μ n).real (E n))
      atTop (𝓝 0))
    {Y : ∀ n, DirectNoise X Ω n → ℝ} (hm : ∀ n, Measurable (Y n))
    (hb : ∃ B : ℝ, ∀ n ζ, |Y n ζ| ≤ B * Real.sqrt (population n))
    (p : ℕ) (hp : 0 < p)
    (hgood : ∃ C : ℝ, ∀ n, ∃ M : DirectNoise X Ω n → ℝ,
      MemLp M p (directLaw π μ n) ∧ lpNorm M p (directLaw π μ n) ≤ C ∧
      ∀ ζ, ζ ∉ E n → |Y n ζ| ≤ M ζ) :
    ∃ C : ℝ, ∀ n, MemLp (Y n) p (directLaw π μ n) ∧ lpNorm (Y n) p (directLaw π μ n) ≤ C := by
  obtain ⟨K,hK⟩ := (he p).bddAbove_range
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hgood
  refine ⟨C + (K * |B|^p) ^ (p : ℝ)⁻¹,fun n => ?_⟩
  obtain ⟨M,hM,hl,hd⟩ := hC n
  let P := directLaw π μ n
  let A := toMeasurable P (E n)
  have ha : MeasurableSet A := measurableSet_toMeasurable _ _
  let R := A.indicator (fun _ => |B| * population n)
  have hr : MemLp R p P := (memLp_const _).indicator ha.nullMeasurableSet
  have hn : 1 ≤ population n := by unfold population; linarith
  have hn' := zero_le_one.trans hn
  have hdom : ∀ ζ, ‖Y n ζ‖ ≤ (fun x => ‖M x‖) ζ + R ζ := by
    intro ζ
    simp only [Real.norm_eq_abs,R]
    by_cases hx : ζ ∈ A
    · rw [Set.indicator_of_mem hx]
      exact (hB n ζ).trans ((mul_le_mul (le_abs_self _) (Real.sqrt_le_self_iff.mpr (.inr hn))
        (Real.sqrt_nonneg _) (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _)))
    rw [Set.indicator_of_notMem hx,add_zero]
    exact (hd ζ (fun h => hx (subset_toMeasurable P (E n) h))).trans (le_abs_self _)
  have hm' := hM.norm.add hr
  refine ⟨hm'.mono' (hm n).aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hm' hdom).trans ((lpNorm_add_le hM.norm (by exact_mod_cast hp)).trans ?_)⟩
  rw [lpNorm_norm hM.aestronglyMeasurable,indicator_lp P ha (by positivity) hp]
  refine add_le_add hl (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  have heq : P.real A = P.real (E n) := by simp [Measure.real,A,measure_toMeasurable]
  rw [heq,mul_pow,mul_comm (|B|^p),← mul_assoc,mul_comm (P.real (E n))]
  exact mul_le_mul_of_nonneg_right (hK ⟨n,rfl⟩) (by positivity)

theorem SectionCapped.lp (hc : SectionCapped π μ J)
    {Y : ∀ n, DirectNoise X Ω n → ℝ} (hm : ∀ n, Measurable (Y n))
    (hb : ∃ B : ℝ, ∀ n ζ, |Y n ζ| ≤ B * Real.sqrt (population n))
    (p : ℕ) (hp : 0 < p)
    (hcap : ∀ {T : ℝ}, 0 ≤ T → ∃ C : ℝ, ∀ n, ∃ M : DirectNoise X Ω n → ℝ,
      MemLp M p (directLaw π μ n) ∧ lpNorm M p (directLaw π μ n) ≤ C ∧
      ∀ ζ, J n ζ ≤ NestedSampling.completed n T → |Y n ζ| ≤ M ζ) :
    ∃ C : ℝ, ∀ n, MemLp (Y n) p (directLaw π μ n) ∧ lpNorm (Y n) p (directLaw π μ n) ≤ C := by
  obtain ⟨T,hT,he⟩ := hc
  apply section_rare_lp he hm hb p hp
  simpa only [Set.mem_ofPred_eq,not_lt] using hcap hT

end ParticleReview.Growing
