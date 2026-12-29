module

public import ParticleTimeMomentScale
public import ParticleTimeMomentTail
import InitialObservationCLT

/-! # An exact second moment criterion on exceptional runs

Remove an event whose probability tends to zero. The restricted variable
has the same weak limit, and a cubic tail on the complement controls all
of its moments through order two. The unrestricted moments converge
exactly when the removed part is eventually square integrable and its
second moment vanishes.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ}
  {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {Y : A → ℝ}

private theorem time_mean_zero_of_second (hi : ∀ᶠ n in atTop, MemLp (X n) 2 (P n))
    (hs : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 0) := by
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hi] with n hn
  have hv := variance_nonneg (X n) (P n)
  rw [variance_eq_sub hn,sub_nonneg] at hv
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hv

/-- Keep the integrability clause even when the exceptional probability
vanishes. The real integral alone cannot detect a nonintegrable square. -/
theorem time_moments_iff_exception (hX : TendstoInDistribution X atTop Y P Q)
    (hm : ∀ n, Measurable (X n)) (B : ∀ n, Set (Ω n)) (hB : ∀ n, MeasurableSet (B n))
    (he : Tendsto (fun n => P n (B n)) atTop (𝓝 0))
    (ht : CubicTail P (fun n ω => |(B n)ᶜ.indicator (X n) ω|)) :
    TimeMoments P X Q Y ↔
      ((∀ᶠ n in atTop, MemLp ((B n).indicator (X n)) 2 (P n)) ∧
       Tendsto (fun n => ∫ ω, ((B n).indicator (X n) ω)^2 ∂P n) atTop (𝓝 0)) := by
  let G := fun n => (B n)ᶜ.indicator (X n)
  let D := fun n => (B n).indicator (X n)
  have hG : TendstoInDistribution G atTop Y P Q := by
    refine tendstoInDistribution_of_row_perturbation hX
      (fun n => (hm n).indicator (hB n).compl) hm ?_
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => bot_le) (fun n => measure_mono ?_)
    intro ω hω
    by_contra hb
    have hg : G n ω = X n ω := indicator_of_mem (mem_compl hb) _
    exact hε.not_ge (by simpa only [mem_ofPred_eq,hg,sub_self,norm_zero] using hω)
  obtain ⟨_,_,ht'⟩ := ht
  obtain ⟨hg,hz,hgm,hgs,_⟩ := time_moments_of_tail hG ht'
  have hsum (n) : G n + D n = X n := (B n).indicator_compl_add_self _
  have hsquare (n) : (fun ω => X n ω ^ 2) = fun ω => G n ω ^ 2 + D n ω ^ 2 := by
    funext ω
    by_cases hb : ω ∈ B n <;> simp [G,D,hb]
  have hsplit (n) (h₁ : MemLp (G n) 2 (P n)) (h₂ : MemLp (D n) 2 (P n)) :
      (∫ ω, X n ω ^ 2 ∂P n) = (∫ ω, G n ω ^ 2 ∂P n) + ∫ ω, D n ω ^ 2 ∂P n := by
    rw [hsquare n,integral_add h₁.integrable_sq h₂.integrable_sq]
  constructor
  · rintro ⟨hi,_,_,hs,_⟩
    have hd : ∀ᶠ n in atTop, MemLp (D n) 2 (P n) :=
      hi.mono fun n hn => hn.indicator (hB n).nullMeasurableSet
    have h := hs.sub hgs
    rw [sub_self] at h
    refine ⟨hd,h.congr' ?_⟩
    filter_upwards [hg,hd] with n h₁ h₂
    exact sub_eq_of_eq_add' (hsplit n h₁ h₂)
  · rintro ⟨hd,hds⟩
    have hi : ∀ᶠ n in atTop, MemLp (X n) 2 (P n) := by
      filter_upwards [hg,hd] with n h₁ h₂
      exact hsum n ▸ h₁.add h₂
    have hm' := hgm.add (time_mean_zero_of_second hd hds)
    rw [add_zero] at hm'
    have hmean : Tendsto (fun n => ∫ ω, X n ω ∂P n) atTop (𝓝 (∫ ω, Y ω ∂Q)) := by
      refine hm'.congr' ?_
      filter_upwards [hg,hd] with n h₁ h₂
      rw [← integral_add (h₁.integrable one_le_two) (h₂.integrable one_le_two)]
      exact congrArg (fun f => ∫ ω, f ω ∂P n) (hsum n)
    have hs' := hgs.add hds
    rw [add_zero] at hs'
    have hs : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂Q)) := by
      refine hs'.congr' ?_
      filter_upwards [hg,hd] with n h₁ h₂
      exact (hsplit n h₁ h₂).symm
    refine ⟨hi,hz,hmean,hs,?_⟩
    rw [variance_eq_sub hz]
    refine (hs.sub (hmean.pow 2)).congr' ?_
    filter_upwards [hi] with n hn
    exact (variance_eq_sub hn).symm

end ParticleReview.Shrinking
