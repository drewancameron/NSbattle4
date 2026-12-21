module

public import ParticleFamilyGram
public import ParticleFamilyCell

/-! # G4. Split intensity integrated from the reset to the terminal time

The interval excludes both endpoints since the intensity has a Lebesgue
density. The row sum instead includes the terminal completed birth.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t C D : ℝ} {f g : Point d → ℝ}

def splitIntegral (l t : ℝ) (f g : Point d → ℝ) : ℝ :=
  ∫ s in Ioo l t, splitProduct S s
    (refreshBackward M S.moves s t (cutTest M (r t) f))
    (refreshBackward M S.moves s t (cutTest M (r t) g))

@[simp] theorem splitIntegral_self (t : ℝ) (f g : Point d → ℝ) :
    splitIntegral S t t f g = 0 := by simp [splitIntegral]

theorem splitIntegral_zero (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    splitIntegral S 0 t f g = markedGramTarget S t f t g -
      fluidLiveMean M t (fun x => f x * g x) := by
  have he := (family_target_split S hrev ht le_rfl hf hg bf bg).2
  dsimp only at he
  rw [refreshBackward_eq_of_le M S.moves le_rfl] at he
  have hm : fluidLiveMean M t (fun x => f x * cutTest M (r t) g x) =
      fluidLiveMean M t (fun x => f x * g x) := by
    unfold fluidLiveMean
    congr 1
    apply integral_congr_ae (ae_of_all _ _)
    intro x
    by_cases h : M.mass x < r t <;> simp [cutTest,h]
  rw [markedGramTarget,min_self,he,hm,add_sub_cancel_left]
  rfl

theorem continuousOn_splitIntegral (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    ContinuousOn (fun l => splitIntegral S l t f g) (Icc 0 t) := by
  have hi := (family_target_split S hrev ht le_rfl hf hg bf bg).1
  have h := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff').mp ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr hi))
  rw [uIcc_of_le ht] at h
  apply h.congr
  intro l hl
  simp only [splitIntegral, intervalIntegral.integral_of_le hl.2, integral_Ioc_eq_integral_Ioo]

/-- Initial diagonal at reset plus the subsequent common births. -/
def splitProductRow (n : ℕ) (ω : Noise M.toSamplerData n) (l t : ℝ)
    (U V : ℝ → Point d → ℝ) : ℝ :=
  ((∑ a : Label n, U (familyGrid n (completed n l)) (S.live n ω (completed n l) a) *
    V (familyGrid n (completed n l)) (S.live n ω (completed n l) a)) +
    ∑ j ∈ Finset.Ico (completed n l) (completed n t),
      U (familyGrid n (j+1)) (S.birth n ω (j+1)) *
      V (familyGrid n (j+1)) (S.birth n ω (j+1))) / population n

end ParticleReview
