module

public import ParticleFineStep
public import ParticleOccupancyContinue

/-! # Survival on the original deletion history

The geometric approximation costs at most one conditional error per event.
The cost of reaching a small enough maximum rank and the cost of a previous
entry are charged only once, at the beginning of the interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem fine_iterate {n j k : ℕ} {b t c ε : ℝ} {E : Set (Noise M.toSamplerData n)}
    (hj : j ≤ k) (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (ht : 0 < t) (he : 0 < ε) (hs : 1-c*t ∈ Icc (0:ℝ) 1)
    (hp : ∀ (i : ℕ) (ω : Noise M.toSamplerData n), currentMass M n ω i ≤ b →
      strictCount M t n ω i = 0 →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω i)
        (ω.2 i).1 (rankMark M t) - c*t| ≤ ε*t) :
    let μ := runLaw M.toSamplerData n
    |μ.real (E ∩ {ω | strictCount M t n ω k = 0}) - (1-c*t)^(k-j) * μ.real E| ≤
      (k:ℝ) * (ε*t) + μ.real {ω | b < currentMass M n ω j} +
        μ.real {ω | 0 < strictCount M t n ω j} := by
  intro μ
  let G := {ω | currentMass M n ω j ≤ b}
  let Z := fun i => {ω | strictCount M t n ω i = 0}
  let F := fun i => (E ∩ G) ∩ Z i
  let s := 1-c*t
  have hs' : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hm : MeasurableSet[deletionSigma M.toSamplerData n j] (E ∩ G) := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n j
    exact hE.inter (measurableSet_le (measurable_currentMass_deletion ..) measurable_const)
  have hstep (i : ℕ) (hi : j ≤ i) :
      |μ.real (F (i+1)) - s * μ.real (F i)| ≤ ε*t := by
    have hm' : MeasurableSet[deletionSigma M.toSamplerData n i] (F i) := by
      let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n i
      exact (deletionSigma_mono_index M n hi _ hm).inter
        (measurableSet_eq_fun (measurable_strictCount_deletion ..) measurable_const)
    have h := fine_step M hm' (fun _ h => h.2 : ∀ ω ∈ F i, strictCount M t n ω i = 0)
      (fun ω h => hp i ω ((antitone_currentMass M n ω hi).trans h.1.2) h.2)
    have hz : F i ∩ Z (i+1) = F (i+1) := by
      ext ω
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1, le_antisymm
        ((strictCount_mono M t n ω (Nat.le_succ i)).trans_eq h.2)
        (strictCount_nonneg ..)⟩,h.2⟩⟩
    change _ ≤ μ.real (F i ∩ Z (i+1)) ∧ μ.real (F i ∩ Z (i+1)) ≤ _ at h
    rw [hz] at h
    have h1 : μ.real (F i) ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ (F i))
    unfold s
    apply abs_le.mpr
    constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_left h1 (mul_pos he ht).le]
  have hpow : |μ.real (F k) - s^(k-j) * μ.real (F j)| ≤ (k:ℝ) * (ε*t) := by
    induction k, hj using Nat.le_induction with
    | base => simp; positivity
    | succ i hi ih =>
      rw [Nat.succ_sub hi,pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
      refine (abs_sub_le _ (s * μ.real (F i)) _).trans (add_le_add (hstep i hi) ?_)
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans ih
  have hsub : μ.real E ≤ μ.real (F j) + (μ.real {ω | b < currentMass M n ω j} +
      μ.real {ω | 0 < strictCount M t n ω j}) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    intro ω hω
    by_cases h : currentMass M n ω j ≤ b
    · rcases (strictCount_nonneg M t n ω j).eq_or_lt with hz|hz
      · exact Or.inl ⟨⟨hω,h⟩,hz.symm⟩
      · exact Or.inr (Or.inr hz)
    · exact Or.inr (Or.inl (not_le.mp h))
  have hle : μ.real (E ∩ Z k) ≤ μ.real (F k) + μ.real {ω | b < currentMass M n ω j} := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro ω ⟨hω,hz⟩
    exact (le_or_gt (currentMass M n ω j) b).imp (fun h => ⟨⟨hω,h⟩,hz⟩) id
  have hmono : μ.real (F k) ≤ μ.real (E ∩ Z k) :=
    measureReal_mono fun _ h => ⟨h.1.1,h.2⟩
  have hj' : μ.real (F j) ≤ μ.real E := measureReal_mono fun _ h => h.1.1
  have hdiff := mul_le_of_le_one_left (sub_nonneg.mpr hj')
    (pow_le_one₀ hs.1 hs.2 (n := k-j))
  have hdiff' := mul_le_mul_of_nonneg_left hj' (pow_nonneg hs.1 (k-j))
  have hn : 0 ≤ μ.real {ω | 0 < strictCount M t n ω j} := measureReal_nonneg
  change |μ.real (E ∩ Z k) - s^(k-j) * μ.real E| ≤ _
  change s^(k-j) * _ ≤ _ at hdiff hdiff'
  apply abs_le.mpr
  constructor <;> linarith only [hsub,hle,hmono,hdiff,hdiff',abs_le.mp hpow,hn]

end ParticleReview.Shrinking
