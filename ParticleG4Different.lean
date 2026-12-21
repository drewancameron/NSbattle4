module

public import ParticleFamilyGram
public import ParticleFamilyLive

/-! # G4. Conditional moments for pairs from different initial families

The two uniform slots are drawn independently. Different founders force the
slots to be distinct, so conditioning the ordered distinct-pair law gives
the same ratios. The conditioning is across the run and both draws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Conditional on the run, the product times the different-founder indicator.
The denominator includes all ordered pairs, even the diagonal. -/
def differentRow (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f g : Point d → ℝ) :=
  let k := completed n t
  let A := family S n ω k
  let X := S.live n ω k
  (∑ i, ∑ j, if A i ≠ A j then f (X i) * g (X j) else 0) / (population n)^2

theorem differentRow_eq (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f g : Point d → ℝ) :
    differentRow S n ω t f g =
      S.liveMean n ω (completed n t) f * S.liveMean n ω (completed n t) g -
        markedGram S n ω t f t g / population n := by
  let k := completed n t
  let A := family S n ω k
  let F i := f (S.live n ω k i)
  let G i := g (S.live n ω k i)
  have he : (∑ i, ∑ j, if A i ≠ A j then F i * G j else 0) =
      (∑ i, F i) * (∑ j, G j) -
      ∑ a, (∑ i, (if A i = a then (1:ℝ) else 0) * F i) *
        (∑ j, (if A j = a then (1:ℝ) else 0) * G j) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (f := fun a i =>
      ((if A i = a then (1:ℝ) else 0) * F i) *
        ∑ j, (if A j = a then (1:ℝ) else 0) * G j), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : A i = A j <;> simp [h, Ne.symm]
  unfold differentRow
  dsimp only
  rw [he]
  unfold F G A k RefreshSchedule.liveMean markedGram familyLive population
  field_simp

variable (T : ∀ n, Noise M.toSamplerData n → ℝ)

def differentMoment (f g : Point d → ℝ) (n : ℕ) :=
  ∫ ω, differentRow S n ω (T n ω) f g ∂runLaw M.toSamplerData n

/-- Different-founder probability for two independent uniform slots. The
ordered distinct-pair law multiplies this and each numerator by N/(N−1). -/
def differentMass (n : ℕ) := differentMoment S T (fun _ => 1) (fun _ => 1) n

/-- The conditional covariance, with zero returned when conditioning has zero mass. -/
def differentCov (f g : Point d → ℝ) (n : ℕ) :=
  differentMoment S T f g n / differentMass S T n -
    (differentMoment S T f (fun _ => 1) n / differentMass S T n) *
    (differentMoment S T (fun _ => 1) g n / differentMass S T n)

def pairLive (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  S.liveMean n ω (completed n (T n ω)) f

def pairGram (f g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  markedGram S n ω (T n ω) f (T n ω) g

def pairMean (f : Point d → ℝ) (n : ℕ) :=
  ∫ ω, pairLive S T f n ω ∂runLaw M.toSamplerData n

def pairGramMean (f g : Point d → ℝ) (n : ℕ) :=
  ∫ ω, pairGram S T f g n ω ∂runLaw M.toSamplerData n

theorem pairLive_one (n : ℕ) (ω : Noise M.toSamplerData n) :
    pairLive S T (fun _ => 1) n ω = 1 := by
  simp [pairLive,RefreshSchedule.liveMean,Label]
  positivity

variable {f g : Point d → ℝ} {n : ℕ}

theorem differentMoment_eq (hf : MemLp (pairLive S T f n) 2 (runLaw M.toSamplerData n))
    (hg : MemLp (pairLive S T g n) 2 (runLaw M.toSamplerData n))
    (hi : Integrable (pairGram S T f g n) (runLaw M.toSamplerData n)) :
    differentMoment S T f g n =
      covariance (pairLive S T f n) (pairLive S T g n) (runLaw M.toSamplerData n) +
      pairMean S T f n * pairMean S T g n - pairGramMean S T f g n / population n := by
  unfold differentMoment
  simp_rw [differentRow_eq]
  change (∫ ω, (pairLive S T f n * pairLive S T g n) ω - pairGram S T f g n ω / population n ∂runLaw M.toSamplerData n) = _
  rw [integral_sub (hf.integrable_mul hg) (hi.div_const _), integral_div,
    covariance_eq_sub hf hg]
  unfold pairMean pairGramMean
  rw [sub_add_cancel]

theorem differentMass_eq (hi : Integrable (pairGram S T (fun _ => 1) (fun _ => 1) n)
    (runLaw M.toSamplerData n)) :
    differentMass S T n = 1 - pairGramMean S T (fun _ => 1) (fun _ => 1) n / population n := by
  unfold differentMass differentMoment
  simp_rw [differentRow_eq]
  change (∫ ω, pairLive S T (fun _ => 1) n ω * pairLive S T (fun _ => 1) n ω -
    pairGram S T (fun _ => 1) (fun _ => 1) n ω / population n ∂runLaw M.toSamplerData n) = _
  simp_rw [pairLive_one,one_mul]
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_div,
    integral_const,probReal_univ,one_smul]
  rfl


theorem differentMoment_right_one (hf : MemLp (pairLive S T f n) 2 (runLaw M.toSamplerData n))
    (hi : Integrable (pairGram S T f (fun _ => 1) n) (runLaw M.toSamplerData n)) :
    differentMoment S T f (fun _ => 1) n =
      pairMean S T f n - pairGramMean S T f (fun _ => 1) n / population n := by
  unfold differentMoment
  simp_rw [differentRow_eq]
  change (∫ ω, pairLive S T f n ω * pairLive S T (fun _ => 1) n ω -
    pairGram S T f (fun _ => 1) n ω / population n ∂runLaw M.toSamplerData n) = _
  simp_rw [pairLive_one,mul_one]
  rw [integral_sub (hf.integrable (by norm_num)) (hi.div_const _),integral_div]
  rfl

theorem differentMoment_left_one (hg : MemLp (pairLive S T g n) 2 (runLaw M.toSamplerData n))
    (hi : Integrable (pairGram S T (fun _ => 1) g n) (runLaw M.toSamplerData n)) :
    differentMoment S T (fun _ => 1) g n =
      pairMean S T g n - pairGramMean S T (fun _ => 1) g n / population n := by
  unfold differentMoment
  simp_rw [differentRow_eq]
  change (∫ ω, pairLive S T (fun _ => 1) n ω * pairLive S T g n ω -
    pairGram S T (fun _ => 1) g n ω / population n ∂runLaw M.toSamplerData n) = _
  simp_rw [pairLive_one,one_mul]
  rw [integral_sub (hg.integrable (by norm_num)) (hi.div_const _),integral_div]
  rfl

end ParticleReview
