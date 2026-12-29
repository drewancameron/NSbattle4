module

public import ParticleBandSurvivalStep
import CutoffDynamics

/-! # Geometric approximation until the maximum exits a rank interval

At each step compare the event of avoiding the next birth with the
geometric prediction. The lower exit is absorbing by monotonicity of the
maximum. Adding its cumulative probability to the lower comparison charges
it just once, including when the birth itself brings the maximum below
the lower level. The upper level need only be tested at the initial index. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n j k : ℕ} {a b c ε : ℝ} {A : Set (Point d)}

private theorem survival_recursion (F Q : ℕ → ℝ) {e s m u : ℝ}
    (hj : j ≤ k) (hs : s ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hq : ∀ i, 0 ≤ Q i) (hj' : F j ≤ m) (hi : m ≤ F j + u + Q j)
    (hstep : ∀ i, j ≤ i → i < k →
      F (i+1) ≤ s * F i + e ∧ s * F i + Q i ≤ F (i+1) + Q (i+1) + e) :
    F k ≤ s^(k-j) * m + ((k-j:ℕ):ℝ) * e ∧
      s^(k-j) * m ≤ F k + ((k-j:ℕ):ℝ) * e + u + Q k := by
  induction k, hj using Nat.le_induction with
  | base =>
    simpa only [Nat.sub_self,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using
      And.intro hj' hi
  | succ i hi ih =>
    have hh := hstep i hi (Nat.lt_succ_self i)
    obtain ⟨h1,h2⟩ := ih fun l hl hl' => hstep l hl (Nat.lt_succ_of_lt hl')
    rw [Nat.succ_sub hi,pow_succ',mul_assoc,Nat.cast_succ]
    have h3 := mul_le_mul_of_nonneg_left h1 hs.1
    have h4 := mul_le_mul_of_nonneg_left h2 hs.1
    have h5 := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i-j)) he) hs.2
    have h6 := mul_le_of_le_one_left hu hs.2
    have h7 := mul_le_of_le_one_left (hq i) hs.2
    constructor <;> linarith only [hh.1,hh.2,h3,h4,h5,h6,h7]

/-- An arbitrary prefix can include the next deletion order. The hazard
approximation is only required on the prefix, while the rank stays in
the closed interval and the whole history still misses the target.
The error accumulates over exactly k−j births, weighted by the prefix
probability. -/
theorem band_survival_prefix {E : Set (Noise M.toSamplerData n)} (hA : MeasurableSet A)
    (hj : j ≤ k) (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (he : 0 < ε) (hc : ε < c) (hp : (c+ε) * M.prior.real A ≤ 1)
    (hpred : ∀ i, j ≤ i → i < k → ∀ ω ∈ E, ω ∈ occupancyMissed M A n i →
      a ≤ currentMass M n ω i → currentMass M n ω i ≤ b →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω i) (ω.2 i).1
        (A.indicator (fun _ => (1:ℝ))) - c * M.prior.real A| ≤ ε * M.prior.real A) :
    let μ := runLaw M.toSamplerData n
    |μ.real (E ∩ occupancyMissed M A n k) - (1-c*M.prior.real A)^(k-j) * μ.real E| ≤
      ((k-j:ℕ):ℝ) * (ε*M.prior.real A) * μ.real E + μ.real {ω | b < currentMass M n ω j} +
        μ.real (occupancyMissed M A n j)ᶜ + μ.real {ω | currentMass M n ω k < a} := by
  intro μ
  let s := 1-c*M.prior.real A
  let e := ε*M.prior.real A
  let L := occupancyMissed M A n
  let U := {ω | b < currentMass M n ω j}
  let Q := fun i => {ω | currentMass M n ω i < a}
  let F := fun i => {ω | ω ∈ E ∧ ω ∈ L i ∧ currentMass M n ω j ≤ b ∧ a ≤ currentMass M n ω i}
  have he' : 0 ≤ e := mul_nonneg he.le measureReal_nonneg
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) measureReal_nonneg).trans hp),
    sub_le_self _ (mul_nonneg (he.trans hc).le measureReal_nonneg)⟩
  have hQ (i) : MeasurableSet (Q i) := by
    have hm := (deletionSigma_le_completed_succ M.toSamplerData n i).trans
      ((completedFiltration M.toSamplerData n).le _)
    exact measurableSet_lt ((measurable_currentMass_deletion M n i).mono hm le_rfl) measurable_const
  have hF (i) (hi : j ≤ i) : MeasurableSet[deletionSigma M.toSamplerData n i] (F i) := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n i
    have hd := deletionSigma_mono_index M n hi
    exact (hd _ hE).inter ((measurable_occupancyMissed M hA n i).inter
      ((measurableSet_le ((measurable_currentMass_deletion M n j).mono hd le_rfl)
        measurable_const).inter (measurableSet_le measurable_const (measurable_currentMass_deletion M n i))))
  have hsub (i) : F i ⊆ E := fun _ h => h.1
  have hdiff (i) : μ.real (E ∩ L i) ≤ μ.real (F i) + μ.real U + μ.real (Q i) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      (add_le_add (measureReal_union_le ..) le_rfl))
    rintro ω ⟨hω,hw⟩
    rcases lt_or_ge (currentMass M n ω i) a with hl|hl
    · exact Or.inr hl
    rcases lt_or_ge b (currentMass M n ω j) with hu|hu
    · exact Or.inl (Or.inr hu)
    exact Or.inl (Or.inl ⟨hω,hw,hu,hl⟩)
  have hi : μ.real E ≤ μ.real (F j) + (μ.real U + μ.real (L j)ᶜ) + μ.real (Q j) := by
    have h0 : μ.real E ≤ μ.real (E ∩ L j) + μ.real (L j)ᶜ := by
      refine (measureReal_mono ?_).trans (measureReal_union_le ..)
      intro ω hw
      exact or_iff_not_imp_left.mpr fun h hl => h ⟨hw,hl⟩
    linarith only [h0,hdiff j]
  have hstep (i) (hji : j ≤ i) (hik : i < k) :
      μ.real (F (i+1)) ≤ s * μ.real (F i) + e * μ.real E ∧
      s * μ.real (F i) + μ.real (Q i) ≤ μ.real (F (i+1)) + μ.real (Q (i+1)) + e * μ.real E := by
    let W := F i ∩ L (i+1)
    have hb : |μ.real W - s * μ.real (F i)| ≤ e * μ.real E :=
      (band_survival_step M hA (hF i hji) (fun _ h => h.2.1) (fun ω h =>
        hpred i hji hik ω h.1 h.2.1 h.2.2.2
          ((antitone_currentMass M n ω hji).trans h.2.2.1))).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono (hsub i)) he')
    have hm : μ.real (F (i+1)) ≤ μ.real W := by
      refine measureReal_mono ?_
      rintro ω ⟨hw,hl,hu,hq⟩
      exact ⟨⟨hw,fun l h => hl l (h.trans (Nat.le_succ i)),hu,
        hq.trans (antitone_currentMass M n ω (Nat.le_succ i))⟩,hl⟩
    have hd : Disjoint W (Q i) := disjoint_left.mpr fun _ h hq => h.1.2.2.2.not_gt hq
    have hl : μ.real W + μ.real (Q i) ≤ μ.real (F (i+1)) + μ.real (Q (i+1)) := by
      rw [← measureReal_union hd (hQ i)]
      refine (measureReal_mono ?_).trans (measureReal_union_le ..)
      rintro ω (hw|hq)
      · rcases lt_or_ge (currentMass M n ω (i+1)) a with h|h
        · exact Or.inr h
        exact Or.inl ⟨hw.1.1,hw.2,hw.1.2.2.1,h⟩
      exact Or.inr ((antitone_currentMass M n ω (Nat.le_succ i)).trans_lt hq)
    constructor <;> linarith only [abs_le.mp hb,hm,hl]
  have hn : 0 ≤ μ.real (L j)ᶜ := measureReal_nonneg
  obtain ⟨h1,h2⟩ := survival_recursion (fun i => μ.real (F i)) (fun i => μ.real (Q i)) hj
    hs (mul_nonneg he' measureReal_nonneg) (add_nonneg measureReal_nonneg hn)
    (fun _ => measureReal_nonneg) (measureReal_mono (hsub j)) hi hstep
  have h3 : μ.real (F k) ≤ μ.real (E ∩ L k) := measureReal_mono fun _ h => ⟨h.1,h.2.1⟩
  change |μ.real (E ∩ L k) - s^(k-j) * μ.real E| ≤
    ((k-j:ℕ):ℝ) * e * μ.real E + μ.real U + μ.real (L j)ᶜ + μ.real (Q k)
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,h3,hdiff k,hn]

/-- Deterministic-index miss probability. Each of the three exceptional
probabilities is charged once, regardless of the length of the window. -/
theorem band_survival_window (hA : MeasurableSet A) (hj : j ≤ k) (he : 0 < ε) (hc : ε < c)
    (hp : (c+ε) * M.prior.real A ≤ 1)
    (hpred : ∀ i, j ≤ i → i < k → ∀ ω, ω ∈ occupancyMissed M A n i →
      a ≤ currentMass M n ω i → currentMass M n ω i ≤ b →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω i) (ω.2 i).1
        (A.indicator (fun _ => (1:ℝ))) - c * M.prior.real A| ≤ ε * M.prior.real A) :
    let μ := runLaw M.toSamplerData n
    |μ.real (occupancyMissed M A n k) - (1-c*M.prior.real A)^(k-j)| ≤
      ((k-j:ℕ):ℝ) * (ε*M.prior.real A) + μ.real {ω | b < currentMass M n ω j} +
        μ.real (occupancyMissed M A n j)ᶜ + μ.real {ω | currentMass M n ω k < a} := by
  simpa only [univ_inter,probReal_univ,mul_one] using
    band_survival_prefix M (a := a) (b := b) hA hj MeasurableSet.univ he hc hp
      (fun i hi hk ω _ => hpred i hi hk ω)

/-- A bound depending on the terminal index alone for the accumulated
error, useful when the starting index varies. -/
theorem band_survival (hA : MeasurableSet A) (hj : j ≤ k) (he : 0 < ε) (hc : ε < c)
    (hp : (c+ε) * M.prior.real A ≤ 1)
    (hpred : ∀ i, j ≤ i → i < k → ∀ ω, ω ∈ occupancyMissed M A n i →
      a ≤ currentMass M n ω i → currentMass M n ω i ≤ b →
      |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω i) (ω.2 i).1
        (A.indicator (fun _ => (1:ℝ))) - c * M.prior.real A| ≤ ε * M.prior.real A) :
    let μ := runLaw M.toSamplerData n
    |μ.real (occupancyMissed M A n k) - (1-c*M.prior.real A)^(k-j)| ≤
      (k:ℝ) * (ε*M.prior.real A) + μ.real {ω | b < currentMass M n ω j} +
        μ.real (occupancyMissed M A n j)ᶜ + μ.real {ω | currentMass M n ω k < a} := by
  exact (band_survival_window M hA hj he hc hp hpred).trans
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le k j)) (mul_nonneg he.le measureReal_nonneg))
      le_rfl) le_rfl) le_rfl)

end ParticleReview.Shrinking
