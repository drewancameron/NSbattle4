module

public import ParticleAdaptivePhysical
public import ParticleHitCenter
public import ParticleCoordinates

/-! # Capped strict thresholds on the physical adaptive rows

Count failures before the cap, including a tie with the target mass.
The four reports use the cloud at that count, even if the cap is reached
without clearance. Their comparison uses the interpolated history at b. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview
namespace AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

def hit (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ :=
  let K := completed n H
  ((Finset.range K).filter (fun j => r b ≤ S.currentMass n ω j)).card

def hitValue (H b : ℝ) (f : Point d → ℝ) (i : Fin 4) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  let j := hit S H b n ω
  let p := (1 - 1 / population n) ^ j
  let l := S.liveMean n ω j f
  if i = 0 then j / population n else if i = 1 then p else if i = 2 then l else p * l

def hitError (H : ℝ) (f : Point d → ℝ) (i : Fin 4)
    (n : ℕ) (ω : Noise M.toSamplerData n) (b : ℝ) : ℝ :=
  let j := hit S H b n ω
  let N := population n
  let a := r b
  let m := fluidLiveMean M b f
  let u := S.centeredRecord n ω b (cutTest M a (fun _ => 1))
  let z := S.centeredRecord n ω b (cutTest M a f)
  let p := (1 - 1 / N) ^ j
  let l := S.liveMean n ω j f
  if i = 0 then Real.sqrt N * (j / N - b) + u
  else if i = 1 then Real.sqrt N * (p - a) - a * u
  else if i = 2 then Real.sqrt N * (l - m) - (z - m * u)
  else Real.sqrt N * (p * l - a * m) - a * z

end AdaptiveRule
end ParticleReview
