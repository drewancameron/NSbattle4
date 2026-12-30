-- External contracts for the normalized covariance location walk.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace LocationTargets
open ParticleReview.Location ParticleReview.Menu ParticleReview.CurvedRidge
variable {m : ℕ} {τ δ t : ℝ} {L u : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)}

theorem normalization (p : Gate.Shape) :
    3/4 ≤ det p ∧ det p ≤ 4 ∧ volume.real (region p) = volume.real disc / det p ∧
      MeasurePreserving (unmul p) (volume[|disc]) (volume[|region p]) :=
  ⟨(det_bounds p).1,(det_bounds p).2,region_volume p,unmul_law p⟩

theorem boundary (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (p q : Gate.Shape) (x : ℝ × ℝ) :
    prior.real (changeSet p q x) ≤ 640 * dist p q ∧
    (∫ y, |weight A p x y - weight A q x y| ∂restricted A) ≤
      2565 / volume.real disc * dist p q :=
  ⟨change_bound p q x,weight_variation hA ha p q x⟩

/-- Both direct draws use the same fitted shape. -/
theorem direct (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (p : Gate.Shape) (x : ℝ × ℝ) (v : ℝ) :
    letI := restricted_probability ha
    let F := ellipse hA ha
    (F.kernel p).IsReversible (restricted A) ∧
    (volume[|disc]).map (propose A p x) = F.kernel p x ∧
    (F.carried.kernel p).IsReversible ((restricted A).prod unitDraw) ∧
    ((volume[|disc]).prod unitDraw).map (proposePair A p (x,v)) = F.carried.kernel p (x,v) := by
  let := restricted_probability ha
  let F := ellipse hA ha
  exact ⟨F.reversible p,propose_law hA ha F rfl p x,F.carried.reversible p,
    proposePair_law hA ha p (x,v)⟩

/-- Even before a rank cut, no single prior redraw with a rejection screen
can match this full-square law at a seed in the closed square when det ≥ 1. -/
theorem concentrated {x : ℝ × ℝ} (hx : x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ x ∉ V ∧ prior.real V = 1/64 ∧
      ∀ p : Gate.Shape, 1 ≤ det p → prior V < (volume[|disc]).map (propose univ p x) V := by
  let := restricted_probability full_mass
  obtain ⟨V,hV,_,hne,hπ,h⟩ := density_obstruction hx
  refine ⟨V,hV,hne,hπ,fun p hp => ?_⟩
  rw [full_propose_law,full_eq]
  exact (h p hp).2

section General
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z : E → ℝ}
    (F : Family E π) (D : Lift M π z (fun p _ => F.kernel p))

theorem uniform_bound (p q : Gate.Shape) (w : ℝ) {v : E → ℝ}
    (hv : Measurable v) (bv : ∀ y, v y ∈ Icc (0:ℝ) 1) (x : E) :
    |product F D p w v x - product F D q w v x| ≤
      1 - (1 - min 1 (F.lip * dist p q))^M.T :=
  product_bound F D p q w hv bv x

variable [StandardBorelSpace E]
theorem physical_prior {f : E → ℝ} (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a)
    (hb : ∃ C : ℝ, ∀ a, |f a| ≤ C) (ha : 0 < (π {a | 0 < f a}).toReal) (hm : 0 < m) :
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.rank π f) F.carried,
      S.lift.VectorInference (fun a => f a.1) ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, S.Fits (fun a => f a.1) δ t := by
  obtain ⟨S,h⟩ := scoreCLT F hf h0 hb ha hm
  obtain ⟨C,hC⟩ := hb
  exact ⟨S,h,fun {_} => S.fits h (hf.comp measurable_fst) (fun a => h0 a.1) ⟨C,fun a => hC a.1⟩⟩
end General

variable {hm : 0 < m} {S : Simulation (Plateau.witness m hm) Hard.ridgeRank full}

theorem reports (h : S.Fits score δ t) (hτ : 0 < τ)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    let H := S.lift
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
      ∀ C, C = physicalBallFit hτ ∨ C = clock (ℝ × ℝ) (physicalBallClock hτ) →
        let μ := targetLaw (Plateau.witness m hm) prior
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
          Mix.Report μ (fun n ζ => H.targetTotal C n ζ (J n ζ) u) (∫ x, u x ∂prior) V ∧
          Mix.Report μ (fun n ζ => H.targetPosterior C score u n ζ (J n ζ))
            ((∫ x, score x * u x ∂prior) / (∫ x, score x ∂prior)) W
        R (H.targetIndex C score δ) ∧
        ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
          R (fun n => H.deadlineIndex C score δ (b n) n) :=
  ((h measurable_fst measurable_snd physical_coordinates_L2.1 physical_coordinates_L2.2).2 hτ).2 hu bu

theorem whole_walk (h : S.Fits score δ t) (hτ : 0 < τ) (ε : ℝ) (hε : 0 < ε) :
    let H := S.lift
    let C := physicalBallFit hτ
    Tendsto (fun n => targetLaw (Plateau.witness m hm) prior n {ζ | ∃ (w : ℝ) (x : ℝ × ℝ)
      (v : ℝ × ℝ → ℝ), Measurable v ∧ (∀ y, v y ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |product full H (H.nextVector C n ζ (H.targetIndex C score δ n ζ)) w v x -
          product full H (physicalBallClock hτ t) w v x|}) atTop (𝓝 0) :=
  matrix_product_stopped full S.lift measurable_fst measurable_snd physical_coordinates_L2.1
    physical_coordinates_L2.2 hτ
    ((h measurable_fst measurable_snd physical_coordinates_L2.1 physical_coordinates_L2.2).2 hτ).1 ε hε

theorem ray {x : ℝ × ℝ} (hx : x ∈ Hard.core) {p q : Gate.Shape}
    (hp : 2 ≤ level p (1,1)) (hpq : level p (1,1) < level q (1,1))
    {w : ℝ} (hw : r (bandTime (3/8)) ≤ w) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ band (3/8) ∧ x ∉ V ∧
      0 < twoStep p w x V ∧ twoStep q w x V = 0 :=
  ray_separate hx hp hpq hw

/-- The same two-attempt simulator has the exact disc proposal, the stopped
laws at every band and a conditional obstruction at population three. -/
theorem conditional :
    ∃ D : Simulation two Hard.ridgeRank full,
      (∀ (p : Gate.Shape) (j : Fin 2) x, (two.toSamplerData.proposal.prod unitDraw).map
        ((D.lift.presentation p).draw j x) = (volume[|disc]).map (propose univ p x)) ∧
      (∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ > 0,
        D.Fits score δ (bandTime w) ∧ gapCentre prior Hard.ridgeRank score δ (bandTime w) = 0 ∧
        (∀ᵐ x ∂prior, Hard.ridgeRank x < r (bandTime w) ↔ x ∈ band w)) ∧
      ∀ {I : ℕ → Type*} [∀ l, Fintype (I l)] (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ))
        {τ : ℝ} (hτ : 0 < τ),
        let Z := fun ζ => D.lift.targetBirth (physicalBallFit hτ) 1 ζ 1
        ∃ B : Set (Label 1 → ℝ × ℝ), MeasurableSet B ∧
          ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) B ∧
          ∀ X ∈ B, ∀ o : OrderCode 1, victimRank Hard.ridgeRank X o = 0 ∧
            ∀ i : Fin 2, ∀ l, Hard.DiffersAt (K l) (X ((victimRank Hard.ridgeRank X o).succAbove i))
              (Hard.ridgeRank (X (victimRank Hard.ridgeRank X o)))
              (condDistrib Z birthInput (targetLaw two prior 1) (X,o,i)) := by
  obtain ⟨D,draw,_,bands⟩ := Location.ridge (show 0 < 2 by decide)
  refine ⟨D,draw,?_,fun {_} [_] K {_} hτ => conditional_all_parents K D.lift hτ⟩
  intro w hw hu
  obtain ⟨δ,hδ,fits⟩ := bands w hw hu
  have stop := (fits measurable_fst measurable_snd physical_coordinates_L2.1
    physical_coordinates_L2.2).1.1
  exact ⟨δ,hδ,fits,stop.crossing,native_cut hw⟩

theorem truncation (hA : MeasurableSet A) (ha : 0 < prior.real A) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank π score) (ellipse hA ha),
      (∀ (p : Gate.Shape) (j : Fin m) x,
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).draw j x) = (volume[|disc]).map (propose A p x)) ∧
      S.lift.VectorInference score ∧
      ∀ w : ℝ, 0 < π.real (band w) → π.real (band w) < 1 → ∃ δ > 0,
        S.Fits score δ (-Real.log (π.real (band w))) ∧
        (∀ᵐ x ∂π, RandomRank.scoreRank π score x < r (-Real.log (π.real (band w))) ↔
          x ∈ band w) :=
  truncated_band hA ha hm

theorem inner_band (hm : 0 < m) :
    let π := restricted (band (1/4))
    let ha : 0 < prior.real (band (1/4)) := (band_mass_mem (by norm_num) (by norm_num)).1
    let _ : IsProbabilityMeasure π := restricted_probability ha
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank π score)
        (ellipse (measurableSet_band (1/4)) ha), ∃ δ > 0,
      S.Fits score δ (-Real.log (π.real (band (1/128)))) ∧
      (∀ᵐ x ∂π, RandomRank.scoreRank π score x < r (-Real.log (π.real (band (1/128)))) ↔
        x ∈ band (1/128)) :=
  small_band_fit hm

theorem carried (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hpos : 0 < (restricted A {x | 0 < L x}).toReal) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let f := fun x : (ℝ × ℝ) × ℝ => L x.1
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.rank π L) (ellipse hA ha).carried,
      (∀ (p : Gate.Shape) (j : Fin m) x,
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).draw j x) =
            ((volume[|disc]).prod unitDraw).map (proposePair A p x)) ∧
      S.lift.VectorInference f ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, S.Fits f δ t :=
  truncated_score hA ha hL h0 hb hpos hm

theorem centres {A : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ} {m : ℕ}
    (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hpos : 0 < (restricted A {x | 0 < L x}).toReal) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let z := RandomRank.rank π L
    let f := fun x : (ℝ × ℝ) × ℝ => L x.1
    ∃ S : Simulation (Plateau.witness m hm) z (ellipse hA ha).carried,
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0,
        let X : Measurable (fun a : (ℝ × ℝ) × ℝ => a.1.1) := measurable_fst.fst
        let Y : Measurable (fun a : (ℝ × ℝ) × ℝ => a.1.2) := measurable_fst.snd
        let law := fun (C : Selector ((ℝ × ℝ) × ℝ) Gate.Shape) (i : ℝ → Gate.Shape) =>
          S.lift.VectorStopped f i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
            (∃ U : ℝ, ∀ a, |u a| ≤ U) → S.Reports f (u ∘ Prod.fst) C i δ t
              (∫ a, u a ∂π) ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π))
        law (Gate.rawFit z S.hz X Y) (Gate.value (π.prod unitDraw) z
          (Mix.Covariance.features (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)) Gate.rawShape) ∧
        ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z S.hz X Y hτ)
          (Gate.matrixClock (π.prod unitDraw) z (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ) :=
  truncated_reports hA ha hL h0 hb hpos hm

/-- The projection is exact even at exceptional auxiliary seeds. -/
theorem projects {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {F : Family E π} {z : E → ℝ}
    (D : Simulation M z F) (p : Gate.Shape) (j : Fin M.T) (x : Point d) :
    ((D.lift.schedule p).kernel j x).map D.lift.encode = F.kernel p (D.lift.encode x) :=
  D.projects p j x

theorem fitted_axes (hτ : 0 < τ) {X : Label 1 → ℝ × ℝ}
    (h1 : Hard.ridgeRank (X 1) < Hard.ridgeRank (X 0))
    (h2 : Hard.ridgeRank (X 2) < Hard.ridgeRank (X 0)) (o : OrderCode 1) :
    let p := (physicalBallFit hτ).c 1 0 X o
    let v := X 1 - X 2
    let w := (-v.2,v.1)
    let s := v.1^2 + v.2^2
    unmul (adj p) v = v ∧ unmul (adj p) w = (1 + s / (4*τ+s))⁻¹ • w := by
  dsimp only
  rw [Hard.pair_fit hτ h1 h2,unmul_adj,unmul_adj]
  exact pair_scaled_axes (X 1) (X 2) hτ

/-- Every cloud, order and parent slot, in one probability law. -/
theorem process {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {π : Measure E} [IsProbabilityMeasure π] {F : Family E π} {z : E → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Gate.Shape → E → Ω → E}
    (D : Simulation (Plateau.witness m hm) z F) (C : Selector E Gate.Shape)
    (hf : Measurable (fun t : Gate.Shape × E × Ω => f t.1 t.2.1 t.2.2))
    (hl : ∀ p x, μ.map (f p x) = F.kernel p x) (n : ℕ) :
    (targetLaw (Plateau.witness m hm) π n).map (nativeHistory D.lift C n) =
      (directLaw (Plateau.witness m hm) π μ n).map
        (directHistory (Plateau.witness m hm) z f C n) :=
  (history_law D.lift C ⟨hf,hl⟩ n).map_eq

theorem disc_bands (o : Orientation) (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let _ := disc_probability
    let z := RandomRank.scoreRank π score
    let stop := DirectStop (Plateau.witness m hm) π (volume[|disc]) z
      (fun p => propose A (o.index p)) score
    let H := DirectFits (Plateau.witness m hm) π (volume[|disc]) z
      (RandomRank.measurable_scoreRank π measurable_score) (fun p => propose A (o.index p)) score
    (∀ {δ : ℝ}, 0 < δ → ∃ t > 0, stop δ t ∧ H δ t) ∧
    ∀ w : ℝ, 0 < π.real (band w) → π.real (band w) < 1 → ∃ δ > 0,
      stop δ (-Real.log (π.real (band w))) ∧
      H δ (-Real.log (π.real (band w))) ∧
      (∀ᵐ x ∂π, z x < r (-Real.log (π.real (band w))) ↔ x ∈ band w) :=
  sample_band o hA ha hm

theorem disc_atoms (o : Orientation) (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) (hpos : 0 < (restricted A {x | 0 < L x}).toReal)
    (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let _ := disc_probability
    let z := RandomRank.rank π L
    let hz := RandomRank.measurable_rank π hL
    let ν := π.prod unitDraw
    ∀ {δ : ℝ}, 0 < δ → ∃ t > 0,
      DirectStop (Plateau.witness m hm) ν ((volume[|disc]).prod unitDraw) z
        (fun p => proposePair A (o.index p)) (fun a => L a.1) δ t ∧
      ∀ {x y : ℝ × ℝ → ℝ} (hx : Measurable x) (hy : Measurable y),
        MemLp x 2 π → MemLp y 2 π →
        ∀ {u : ℝ × ℝ → ℝ}, Measurable u → (∃ U : ℝ, ∀ a, |u a| ≤ U) →
          let X := hx.comp (measurable_fst (β := ℝ))
          let Y := hy.comp (measurable_fst (β := ℝ))
          let law := fun C i => DirectReports (Plateau.witness m hm) ν
            ((volume[|disc]).prod unitDraw) z (fun p => proposePair A (o.index p))
            (fun a => L a.1) (u ∘ Prod.fst) C i δ t
            (∫ a, u a ∂π) ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π))
          law (Gate.rawFit z hz X Y) (Gate.value ν z
            (Mix.Covariance.features (x ∘ Prod.fst) (y ∘ Prod.fst)) Gate.rawShape) ∧
          ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z hz X Y hτ)
            (Gate.matrixClock ν z (x ∘ Prod.fst) (y ∘ Prod.fst) hτ) :=
  sample_score o hA ha hL h0 hb hpos hm

theorem observed {I : ℕ → Type*} [∀ l, Fintype (I l)]
    (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ)) (hτ : 0 < τ) :
    ∃ A : Set (Label 1 → ℝ × ℝ), MeasurableSet A ∧
      ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A ∧
      ∀ X ∈ A, ∀ o : OrderCode 1, victimRank Hard.ridgeRank X o = 0 ∧
        ∀ i : Fin 2, ∀ l, Hard.DiffersAt (K l) (X ((victimRank Hard.ridgeRank X o).succAbove i))
          (Hard.ridgeRank (X (victimRank Hard.ridgeRank X o)))
          (condDistrib (observedBirth hτ) (observedInput hτ) observedLaw (X,o,i)) :=
  observed_all_parents K hτ

/-- The direct clock has a unique crossing and the actual algorithm
uses a measurable first hit for every selector. -/
theorem direct_time {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {π : Measure E} [IsProbabilityMeasure π] {f : Gate.Shape → E → Ω → E}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z g : E → ℝ}
    (h : DirectStop (Plateau.witness m hm) π μ z f g δ t) (C : Selector E Gate.Shape) :
    let M := Plateau.witness m hm
    let J := directIndex M z f C g δ
    gapCentre π z g δ t = 0 ∧ (∀ s, 0 ≤ s → gapCentre π z g δ s = 0 → s = t) ∧
    (∀ n, Measurable (J n)) ∧
    Tendsto (fun n => directLaw M π μ n {ζ | J n ζ = 0}) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => directLaw M π μ n
      {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0) :=
  ⟨h.crossing,fun _ => h.unique,h.measurable C,h.miss C,h.consistent C⟩

theorem first {E : Type*} (z g : E → ℝ) (δ : ℝ) (n : ℕ) (ξ : History E n) :
    let J := History.index z g δ n ξ
    let hit := fun k => 1 ≤ k ∧ History.gap z g δ n k ξ < 0
    (J = 0 ↔ ¬ ∃ k, hit k) ∧ ((∃ k, hit k) → hit J) ∧
      ∀ j, 1 ≤ j → j < J → 0 ≤ History.gap z g δ n j ξ :=
  History.first z g δ n ξ

end LocationTargets

#print axioms LocationTargets.normalization
#print axioms LocationTargets.boundary
#print axioms LocationTargets.direct
#print axioms LocationTargets.concentrated
#print axioms LocationTargets.uniform_bound
#print axioms LocationTargets.physical_prior
#print axioms LocationTargets.reports
#print axioms LocationTargets.whole_walk
#print axioms LocationTargets.ray
#print axioms LocationTargets.conditional
#print axioms LocationTargets.truncation
#print axioms LocationTargets.inner_band
#print axioms LocationTargets.carried
#print axioms LocationTargets.centres
#print axioms LocationTargets.projects
#print axioms LocationTargets.fitted_axes
#print axioms LocationTargets.process
#print axioms LocationTargets.disc_bands
#print axioms LocationTargets.disc_atoms
#print axioms LocationTargets.observed
#print axioms LocationTargets.direct_time
#print axioms LocationTargets.first

#print axioms ParticleReview.Location.Family.reversible
#print axioms ParticleReview.Location.Family.pull_kernel_map
#print axioms ParticleReview.Location.Family.kernel_le
#print axioms ParticleReview.Location.Family.integral_centered
#print axioms ParticleReview.Location.Family.kernel_variation
#print axioms ParticleReview.Location.Family.step_lipschitz
#print axioms ParticleReview.Location.Family.majorant_properties
#print axioms ParticleReview.Location.Family.product_le
#print axioms ParticleReview.Location.Family.exists_ticket_draw
#print axioms ParticleReview.Location.Family.ticket_target
#print axioms ParticleReview.Location.Family.ticket_smooth
#print axioms ParticleReview.Location.Family.kernel_map
#print axioms ParticleReview.Location.Simulation.commute
#print axioms ParticleReview.Location.Simulation.projects
#print axioms ParticleReview.Location.Simulation.compare_matrix
#print axioms ParticleReview.Location.Simulation.compare_raw
#print axioms ParticleReview.Location.Simulation.reports
#print axioms ParticleReview.Location.Simulation.fits
#print axioms ParticleReview.Location.Simulation.physical_reports
#print axioms ParticleReview.Location.simulate
#print axioms ParticleReview.Location.atomlessCLT
#print axioms ParticleReview.Location.scoreCLT
#print axioms ParticleReview.Location.det_bounds
#print axioms ParticleReview.Location.det_lip
#print axioms ParticleReview.Location.level_lip
#print axioms ParticleReview.Location.region_volume
#print axioms ParticleReview.Location.unmul_law
#print axioms ParticleReview.Location.det_shape
#print axioms ParticleReview.Location.det_rawShape
#print axioms ParticleReview.Location.density_obstruction
#print axioms ParticleReview.Location.weight_variation
#print axioms ParticleReview.Location.weight_mass
#print axioms ParticleReview.Location.ellipse
#print axioms ParticleReview.Location.full_propose_law
#print axioms ParticleReview.Location.propose_law
#print axioms ParticleReview.Location.proposePair_law
#print axioms ParticleReview.Location.product_bound
#print axioms ParticleReview.Location.product_lipschitz
#print axioms ParticleReview.Location.matrix_product_stopped
#print axioms ParticleReview.Location.ridge
#print axioms ParticleReview.Location.truncated_ridge
#print axioms ParticleReview.Location.truncated_score
#print axioms ParticleReview.Location.truncated_reports
#print axioms ParticleReview.Location.truncated_band
#print axioms ParticleReview.Location.small_band_mass
#print axioms ParticleReview.Location.small_band_fit
#print axioms ParticleReview.Location.pair_level
#print axioms ParticleReview.Location.pair_avoids
#print axioms ParticleReview.Location.trial_support
#print axioms ParticleReview.Location.twoStep_null
#print axioms ParticleReview.Location.twoStep_pos
#print axioms ParticleReview.Location.ray_separate
#print axioms ParticleReview.Location.event_birth_law
#print axioms ParticleReview.Location.birth_joint_law
#print axioms ParticleReview.Location.condDistrib_birth
#print axioms ParticleReview.Location.seedLevels_bound
#print axioms ParticleReview.Location.seed_avoids
#print axioms ParticleReview.Location.first_birth_not_mixture
#print axioms ParticleReview.Location.conditional_not_mixture
#print axioms ParticleReview.Location.both_parents
#print axioms ParticleReview.Location.condDistrib_all_choices
#print axioms ParticleReview.Location.conditional_all_parents
#print axioms ParticleReview.Location.dist_adj
#print axioms ParticleReview.Location.det_adj
#print axioms ParticleReview.Location.unmul_adj_law
#print axioms ParticleReview.Location.Family.aligned_kernel
#print axioms ParticleReview.Location.mul_matrixFit
#print axioms ParticleReview.Location.mul_rawShape_zero
#print axioms ParticleReview.Location.scaled_eigen_strictMono
#print axioms ParticleReview.Location.pair_axes
#print axioms ParticleReview.Location.pair_scaled_axes
#print axioms ParticleReview.Location.raw_pair_axes
#print axioms ParticleReview.Location.directWalk_law
#print axioms ParticleReview.Location.disc_band
#print axioms ParticleReview.Location.disc_score
#print axioms ParticleReview.Location.update_law
#print axioms ParticleReview.Location.path_law
#print axioms ParticleReview.Location.History.total_native
#print axioms ParticleReview.Location.History.index_native
#print axioms ParticleReview.Location.History.deadline_native
#print axioms ParticleReview.Location.History.posterior_native
#print axioms ParticleReview.Location.history_law
#print axioms ParticleReview.Location.Orientation.implements
#print axioms ParticleReview.Location.Orientation.implements_pair
#print axioms ParticleReview.Location.observed_joint_law
#print axioms ParticleReview.Location.observed_condDistrib
#print axioms ParticleReview.Location.observed_all_parents
#print axioms ParticleReview.Location.report_of_history
#print axioms ParticleReview.Location.direct_reports
#print axioms ParticleReview.Location.direct_fits
#print axioms ParticleReview.Location.sample_band
#print axioms ParticleReview.Location.sample_score
#print axioms ParticleReview.Location.DirectStop.unique
#print axioms ParticleReview.Location.direct_stop
#print axioms ParticleReview.Location.History.first
