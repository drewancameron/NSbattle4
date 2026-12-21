module

public import ParticleFamilyLimit
public import ParticleFamilyLive

/-! # G3. A centred response carried by the seed forest

The auxiliary process inserts the centred response at the chosen family and
subtracts a predictable, diffuse decrement. Its terminal observation may be
replaced in a product against any other family score with a size bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

abbrev G3Array (M : Model d) := ∀ n : ℕ, ℕ → Label n → Noise M.toSamplerData n → ℝ

def g3Centered (M : Model d) (U : ℝ → Point d → ℝ) (s : ℝ) (x : Point d) :=
  U s x - fluidLiveMean M s (U s)

def g3Birth (U : ℝ → Point d → ℝ) (n j : ℕ) (ω : Noise M.toSamplerData n) :=
  g3Centered M U (familyGrid n (j+1)) (S.birth n ω (j+1))

def g3Path (U : ℝ → Point d → ℝ) (D : G3Array M) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :=
  g3Centered M U 0 (ω.1 a) + ∑ j ∈ Finset.range k,
    (familyIncrement S n j a ω * g3Birth S U n j ω - D n j a ω)

/-- The centring in the auxiliary process is deterministic, even for cuts
whose actual score uses a fitted mean at its terminal event. -/
structure G3Slot (t : ℝ) (U : ℝ → Point d → ℝ) (D X : G3Array M) : Prop where
  time : 0 ≤ t
  regular : RegularCurve t U
  measurable : ∀ n j, j < completed n t → ∀ a,
    Measurable[deletionSigma M.toSamplerData n j] (D n j a)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < completed n t → ∀ a ω,
    |D n j a ω| ≤ C / population n * familyRecordCount S n j a ω
  linear : ∀ (W : G3Array M) (B : ℝ), 0 ≤ B →
    (∀ n j, j < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n j] (W n j a)) →
    (∀ n j, j < completed n t → ∀ a ω, |W n j a ω| ≤ B * familyRecordCount S n j a ω) →
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      (W n j (family S n ω j (parentLabel S n j ω)) ω * g3Birth S U n j ω -
        ∑ a, W n j a ω * D n j a ω)) / population n)
  terminal : ∀ H : ℝ, t ≤ H → ∀ (W : ∀ n, Label n → Noise M.toSamplerData n → ℝ)
    (B : ℝ), 0 ≤ B → (∀ n a, Measurable (W n a)) →
    (∀ n a ω, |W n a ω| ≤ B * familyRecordCount S n (completed n H) a ω) →
    FamilySmall M (fun n ω => (∑ a, W n a ω * (X n (completed n t) a ω -
      g3Path S U D n (completed n t) a ω)) / population n)

theorem g3Path_succ (U : ℝ → Point d → ℝ) (D : G3Array M) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :
    g3Path S U D n (k+1) a ω = g3Path S U D n k a ω +
      (familyIncrement S n k a ω * g3Birth S U n k ω - D n k a ω) := by
  simp only [g3Path,Finset.sum_range_succ,add_assoc]

/-- Two deterministic bounds suffice to pass from fixed endpoints to all times. -/
structure G3Observed (H : ℝ) (X : G3Array M) (B : ℝ) : Prop where
  pos : 0 ≤ B
  meas : ∀ n k, k ≤ completed n H → ∀ a, Measurable (X n k a)
  bound : ∀ n k, k ≤ completed n H → ∀ a ω,
    |X n k a ω| ≤ B * familyRecordCount S n k a ω
  step : ∀ n k, k < completed n H → ∀ ω, (∑ a, |X n (k+1) a ω - X n k a ω|) ≤ 2*B

end ParticleReview
