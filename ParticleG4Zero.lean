module
public import ParticleG4Pairs
public import ParticleG4Target
public import ParticleGenealogy
public import ParticleFamilyTransfer

/-! # G4. Removing the live diagonal and applying G1 when the reset is zero -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {l t C D : ℝ} {f g : Point d → ℝ}

private theorem correction : RowL2 M (fun n _ => population n / (n+1:ℝ) - 1) := by
  refine ⟨fun _ => memLp_const _, ?_⟩
  have hlim : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop _
  apply hlim.congr
  intro n
  have e : population n / (n+1:ℝ) - 1 = 1/(n+1:ℝ) := by unfold population; field_simp; ring
  simp [e, lpNorm_const', Measure.real, abs_of_pos (by positivity : 0 < (n+1:ℝ))]

theorem splitPairs_of_resetGram (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (h : RowL2 M (fun n ω => resetGram S n ω l t f g -
      (splitIntegral S l t f g + fluidLiveMean M t (fun x => f x * g x)))) :
    RowL2 M (fun n ω => splitPairs S n ω l t f g - splitIntegral S l t f g) := by
  have bp (x) : |f x * g x| ≤ C*D := by
    rw [abs_mul]
    exact mul_le_mul (bf x) (bg x) (abs_nonneg _) ((abs_nonneg _).trans (bf x))
  have hu := liveMean_uniform S hrev ht (hf.mul hg) bp
  have hl : RowL2 M (fun n ω => S.liveMean n ω (completed n t) (fun x => f x * g x) -
      fluidLiveMean M t (fun x => f x * g x)) := hu.2.of_dom
    (fun n => ((measurable_scheduled_liveMean S (hf.mul hg) n _).sub
      measurable_const).aestronglyMeasurable)
    (fun n ω => le_ciSup (hu.1 n ω) (⟨t,ht,le_rfl⟩ : ClockInterval t))
  have hb (n : ℕ) (_ : Noise M.toSamplerData n) : |population n / (n+1:ℝ)| ≤ 2 := by
    unfold population
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ((correction (M := M)).mul_approx (h.sub_approx hl) hb).congr
    fun n ω => by rw [splitPairs_eq]; ring

theorem splitPairs_zero_rowL2 (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => splitPairs S n ω 0 t f g - splitIntegral S 0 t f g) := by
  apply splitPairs_of_resetGram S hrev ht hf hg bf bg
  have hu := (genealogicalCovariance_pair S hrev ht hf hg bf bg).1
  have he (n ω) : resetGram S n ω 0 t f g = markedGram S n ω t f t g := by
    simp only [resetGram, resetLive, show completed n 0 = 0 by simp [completed],
      resetFamily_zero, markedGram, familyLive]
  simp only [he, splitIntegral_zero S hrev ht hf hg bf bg, sub_add_cancel]
  let u : ClockInterval t := ⟨t,ht,le_rfl⟩
  exact hu.rowL2.of_dom
    (fun n => ((measurable_markedGram S n t t hf hg).sub measurable_const).aestronglyMeasurable)
    (fun n ω => le_ciSup (hu.1 n ω) (u,u))

end ParticleReview
