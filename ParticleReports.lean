module

public import KernelExtension

/-! # Strict thresholds, completed marked totals and the parent forest -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def RowL2 (M : Model d) (X : (n : ℕ) → Noise M.toSamplerData n → ℝ) : Prop :=
  (∀ n, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
  Tendsto (fun n => lpNorm (X n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)

def UniformRowL2 (M : Model d) (H : ℝ)
    (X : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ) : Prop :=
  (∀ n ω, BddAbove (Set.range (fun t : ClockInterval H => |X n ω t|))) ∧
  RowL2 M (fun n => supError H (X n))

def hit (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ :=
  let K := completed n H
  ((Finset.range K).filter (fun j => r b ≤ S.currentMass n ω j)).card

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

def HitComparison : Prop :=
  S.Reversible → ∀ B H : ℝ, 0 ≤ B → B < H →
    ∀ f : Point d → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∀ i : Fin 4, UniformRowL2 M B (hitError S H f i)

def totalAt (t : ℝ) (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let k := completed n t
  (∑ i ∈ Finset.range k, eventWeight n (i+1) * g (S.deleted n ω (i+1))) +
    remainingWeight n k * S.liveMean n ω k g

def totalCurve (t : ℝ) (g : Point d → ℝ) (s : ℝ) (x : Point d) : ℝ :=
  let u := min s t
  let B := fun v => cutTest M (r v) (fun y => refreshProduct M S.moves (r v) g y - g y)
  r u * g x + ∫ v in Set.Ioo u t, r v * refreshBackward M S.moves u v (B v) x

def TotalComparison : Prop :=
  S.Reversible → ∀ H : ℝ, 0 ≤ H → ∀ t ∈ Set.Icc 0 H,
    ∀ g : Point d → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      let w := totalCurve S t g
      (∀ s ∈ Set.Icc 0 H, Measurable (w s)) ∧
      (∃ D : ℝ, ∀ s ∈ Set.Icc 0 H, ∀ x, |w s x| ≤ D) ∧
      UniformTimeTest H w ∧
      RowL2 M (fun n ω => Real.sqrt (population n) *
        (totalAt S t g n ω - ∫ x, g x ∂M.prior) - S.generalDrivingNoise t (w 0) w n ω)

def family (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ → Label n → Label n
  | 0 => id
  | k+1 =>
    let e := ω.2 k
    let i := victim M.toSamplerData (S.live n ω k) e.1
    let a := family n ω k
    Function.update a i (a (i.succAbove e.2.1))

def clockFit (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  let k := completed n t
  let count := fun a : Label n =>
    ((Finset.univ.filter (fun i => family S n ω k i = a)).card : ℝ)
  (∑ a, (count a - 1)^2) / population n - k / population n

def ClockFitConsistency : Prop :=
  S.Reversible → ∀ H : ℝ, 0 ≤ H →
    UniformRowL2 M H (fun n ω t =>
      let c := cutTest M (r t) (fun _ => 1)
      clockFit S n ω t - refreshXiCov M S.moves t c t c)

end ParticleReview
