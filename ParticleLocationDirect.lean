module

public import ParticleLocationAligned
public import ParticleLocationWalk
public import ParticleLocationBand
public import ParticleLocationEndpoint

/-! # Direct disc walks and adaptive inference for both orientations

For a fixed orientation and length, use one simulator for every
choice of fitting coordinates, ridge, tolerance and bounded report.
At every frozen shape, seed and threshold the entire offspring law
can be generated with independent disc draws and the strict test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu
variable {A : Set (ℝ × ℝ)} {m : ℕ} {L : ℝ × ℝ → ℝ}

/-- For fitted matrix B the linear maps are B⁻¹ and B / det B respectively. -/
inductive Orientation where
  | inverse
  | aligned

def Orientation.index : Orientation → Gate.Shape → Gate.Shape
  | .inverse => id
  | .aligned => adj

def Orientation.family (o : Orientation) (hA : MeasurableSet A) (ha : 0 < prior.real A) :
    Family (ℝ × ℝ) (restricted A) :=
  match o with
  | .inverse => ellipse hA ha
  | .aligned => (ellipse hA ha).aligned

variable (o : Orientation) (hA : MeasurableSet A) (ha : 0 < prior.real A)

theorem Orientation.law (p : Gate.Shape) (x : ℝ × ℝ) :
    letI := restricted_probability ha
    (volume[|disc]).map (propose A (o.index p) x) = (o.family hA ha).kernel p x := by
  let := restricted_probability ha
  have h := propose_law hA ha (ellipse hA ha) rfl (o.index p) x
  cases o <;> exact h

theorem Orientation.carried_law (p : Gate.Shape) (x : (ℝ × ℝ) × ℝ) :
    letI := restricted_probability ha
    ((volume[|disc]).prod unitDraw).map (proposePair A (o.index p) x) =
      (o.family hA ha).carried.kernel p x := by
  let := restricted_probability ha
  have h := proposePair_law hA ha (o.index p) x
  cases o <;> exact h

theorem disc_band (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let M := Plateau.witness m hm
    let z := RandomRank.scoreRank π score
    ∃ S : Simulation M z (o.family hA ha),
      (∀ (p : Gate.Shape) (w : ℝ) x,
        (Measure.pi fun _ : Fin m => M.toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).walk (1-w) x) =
        (Measure.pi fun _ : Fin m => volume[|disc]).map
          (directWalk m z (propose A (o.index p)) w x)) ∧
      S.lift.VectorInference score ∧
      (∀ {δ : ℝ}, 0 < δ → ∃ t > 0, S.Fits score δ t) ∧
      ∀ v : ℝ, 0 < π.real (band v) → π.real (band v) < 1 → ∃ δ > 0,
        S.Fits score δ (-Real.log (π.real (band v))) ∧
        (∀ᵐ x ∂π, z x < r (-Real.log (π.real (band v))) ↔ x ∈ band v) := by
  intro π hπ M z
  let : NullSingletonClass (π.map score) := Hard.truncated_atomless hA ha
  let := disc_probability
  obtain ⟨S,h⟩ := atomlessCLT (o.family hA ha) measurable_score (fun x => (score_pos x).le)
    score_bound hm
  refine ⟨S,?_,h,fun {_} => S.fits h measurable_score (fun x => (score_pos x).le) score_bound,
    band_fits hA ha S h⟩
  intro p w x
  have hf : Measurable (Function.uncurry (propose A (o.index p))) :=
    (measurable_joint_propose hA).comp (measurable_const.prodMk measurable_id)
  exact directWalk_law S.lift p hf (o.law hA ha p) w x

theorem disc_score (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) (hpos : 0 < (restricted A {x | 0 < L x}).toReal)
    (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let M := Plateau.witness m hm
    let z := RandomRank.rank π L
    let f := fun x : (ℝ × ℝ) × ℝ => L x.1
    ∃ S : Simulation M z (o.family hA ha).carried,
      (∀ (p : Gate.Shape) (w : ℝ) x,
        (Measure.pi fun _ : Fin m => M.toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).walk (1-w) x) =
        (Measure.pi fun _ : Fin m => (volume[|disc]).prod unitDraw).map
          (directWalk m z (proposePair A (o.index p)) w x)) ∧
      S.lift.VectorInference f ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, S.Fits f δ t := by
  intro π hπ M z f
  let := disc_probability
  obtain ⟨S,h⟩ := scoreCLT (o.family hA ha) hL h0 hb hpos hm
  obtain ⟨B,hB⟩ := hb
  refine ⟨S,?_,h,fun {_} => S.fits h (hL.comp measurable_fst) (fun x => h0 x.1)
    ⟨B,fun x => hB x.1⟩⟩
  intro p w x
  have hf : Measurable (Function.uncurry (proposePair A (o.index p))) :=
    (measurable_joint_proposePair hA).comp (measurable_const.prodMk measurable_id)
  exact directWalk_law S.lift p hf (o.carried_law hA ha p) w x

end ParticleReview.Location
