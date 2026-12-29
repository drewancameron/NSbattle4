module

public import ParticleTimeHoldLaw

/-! # Birth targets for gathering a set of eligible seeds

During the first population of births we prepare the cloud around one
highest label. Once its proposal quantile is reached we need only to
avoid raising the highest likelihood. During the second population we
ask for exact copies of the tracked location until all likelihoods tie.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (ε : ℝ)

def freeZone (x : Point d) : Set (Point d) :=
  {y | ‖y-x‖ ≤ 1 ∧ M.likelihood y ≤ M.likelihood x ∧ ε ≤ holdCDF M x (M.likelihood y)}

def FreeKernel (b : ℝ) : Prop :=
  ∀ x z : Point d,
    (∀ s ∈ freeZone M ε x, b ≤ replacementTest M (M.mass z)
      ((freeZone M ε x).indicator (fun _ => 1)) s) ∧
    (ε ≤ holdCDF M x (M.likelihood z) → b ≤ replacementTest M (M.mass z)
      (({x} : Set (Point d)).indicator (fun _ => 1)) x) ∧
    b ≤ replacementTest M (M.mass z) ({y | M.likelihood y ≤ M.likelihood x}.indicator
      (fun _ => 1)) x

variable (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n)

def freeTied (l : ℕ) : Prop :=
  ∀ a, M.likelihood (live M.toSamplerData n ω l a) = M.likelihood (live M.toSamplerData n ω l i)

open scoped Classical in
def freeTarget (l k : ℕ) : Set (Point d) :=
  let x := live M.toSamplerData n ω l i
  if k < n+2 then
    if wideReady M ε n i ω l then {y | M.likelihood y ≤ M.likelihood x}
    else freeZone M ε x
  else if freeTied M n i ω l then {y | M.likelihood y = M.likelihood x} else {x}

def freeBirth (j k : ℕ) : Prop :=
  birth M.toSamplerData n ω (j+k+1) ∈ freeTarget M ε n i ω (j+k) k

open scoped Classical in
def freeEligible (l k : ℕ) (a : Label n) : Prop :=
  if k < n+2 then
    wideReady M ε n i ω l ∨
      live M.toSamplerData n ω l a ∈ freeZone M ε (live M.toSamplerData n ω l i)
  else
    freeTied M n i ω l ∨ live M.toSamplerData n ω l a = live M.toSamplerData n ω l i

end ParticleReview.Shrinking
