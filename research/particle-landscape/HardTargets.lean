-- Check the hard ellipsoid through the public import alone.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace HardTargets
open ParticleReview.Hard ParticleReview.Menu ParticleReview.CurvedRidge
variable {m n : ℕ} {τ δ t : ℝ} {L u : ℝ × ℝ → ℝ}

theorem boundary (p q : Gate.Shape) (a : ℝ × ℝ) {η : ℝ} (hη : 0 ≤ η) :
    volume.real {x | x ∈ Hard.box ∧ |Hard.level p x - 1| ≤ η} ≤ 8 * η ∧
    prior.real (changeSet p q a) ≤ 64 * dist p q ∧
    (∫ b, |(ellipsoid.prob p a b : ℝ) - (ellipsoid.prob q a b : ℝ)| ∂prior) ≤ 64 * dist p q :=
  ⟨annulus_volume_eight (continuous_level p) (level_smul p) hη,
    change_bound p q a,ellipsoid_averaged p q a⟩

open Hard.Atom in
/-- Deterministic clouds with three labels suffice for the boundary obstruction. -/
theorem atomic (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (hμ : 0 < μ.real {jump}) (C : ℝ) :
    let fit := fun v => Gate.shape ridge_pos (fun i =>
      physicalMean Prod.snd (Mix.Covariance.features Prod.fst Prod.snd i)
        (cloud v) ((decodeOrder 1).symm 1))
    ∃ a ∈ Ioo (0:ℝ) 1, (∀ i, cloud a i ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
      C * dist (fit a) (fit 1) < ∫ x, |Atom.indicator (fit a) x - Atom.indicator (fit 1) x| ∂μ := by
  intro fit
  have he (v : ℝ) : fit v = fitted v := by unfold fit fitted; rw [realized]
  obtain ⟨a,ha,h⟩ := no_lipschitz_of_atom μ hμ C
  exact ⟨a,ha,cloud_inside ⟨ha.1,ha.2.le⟩,by rw [he,he]; exact h⟩

/-- A common simulator across every band, both covariance conventions and every ridge. -/
theorem bands (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior ridgeRank (Gate.base hm (ballBase m)),
      D.MeanInference score ∧
      (∀ (p : Gate.Shape) (j : Fin m) (a : ℝ × ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          (((D.screened ellipsoid).presentation p).draw j a) = Hard.move p a) ∧
      (D.screened ellipsoid).BorelVectorComparison score ballFit ballClock ∧
      (∀ {τ : ℝ} (hτ : 0 < τ), (D.screened ellipsoid).VectorComparison score
        (physicalBallFit hτ) (physicalBallClock hτ)) ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ > 0,
        (D.screened ellipsoid).VectorStopped score ballClock δ (bandTime w) ∧
        ∀ {τ : ℝ} (hτ : 0 < τ),
          (D.screened ellipsoid).VectorStopped score (physicalBallClock hτ) δ (bandTime w) :=
  physical_hard hm

variable {hm : 0 < m}
    {D : Lift (Plateau.witness m hm) prior ridgeRank (Gate.base hm (ballBase m))}

theorem reports (h : D.MeanInference score) (hτ : 0 < τ)
    (stop : (D.screened ellipsoid).VectorStopped score (physicalBallClock hτ) δ t)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    let H := D.screened ellipsoid
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
      ∀ A, A = physicalBallFit hτ ∨ A = clock (ℝ × ℝ) (physicalBallClock hτ) →
      let μ := targetLaw (Plateau.witness m hm) prior
      let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
        Mix.Report μ (fun n ζ => H.targetTotal A n ζ (J n ζ) u) (∫ a, u a ∂prior) V ∧
        Mix.Report μ (fun n ζ => H.targetPosterior A score u n ζ (J n ζ))
          ((∫ a, score a * u a ∂prior) / (∫ a, score a ∂prior)) W
      R (H.targetIndex A score δ) ∧
      ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) → R (fun n => H.deadlineIndex A score δ (b n) n) :=
  hard_reports h hτ stop hδ hu bu

/-- Structural zeros and atoms with a carried rank coordinate. -/
theorem augmented (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) (ha : 0 < (prior {a | 0 < L a}).toReal) (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) (prior.prod unitDraw) (RandomRank.rank prior L)
        (Gate.base hm (fun _ => Kernel.const _ (prior.prod unitDraw))),
      ∀ {τ δ : ℝ} (hτ : 0 < τ), 0 < δ → ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
      (∃ U : ℝ, ∀ a, |u a| ≤ U) →
      let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
      let H := D.screened G
      let X := (measurable_fst (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let Y := (measurable_snd (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let C := Gate.matrixFit _ D.base_rank X Y hτ
      let i := Gate.matrixClock (prior.prod unitDraw) (RandomRank.rank prior L)
        (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ
      let f := fun p : (ℝ × ℝ) × ℝ => L p.1
      ∃ t V W : ℝ, H.VectorStopped f i δ t ∧ 0 ≤ V ∧ 0 ≤ W ∧
        ∀ A, A = C ∨ A = clock ((ℝ × ℝ) × ℝ) i →
          let μ := targetLaw (Plateau.witness m hm) (prior.prod unitDraw)
          let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) ((ℝ × ℝ) × ℝ) n → ℕ =>
            Mix.Report μ (fun n ζ => H.targetTotal A n ζ (J n ζ) (u ∘ Prod.fst))
              (∫ a, u a ∂prior) V ∧
            Mix.Report μ (fun n ζ => H.targetPosterior A f (u ∘ Prod.fst) n ζ (J n ζ))
              ((∫ a, L a * u a ∂prior) / (∫ a, L a ∂prior)) W
          R (H.targetIndex A f δ) ∧
          ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
            R (fun n => H.deadlineIndex A f δ (b n) n) := by
  obtain ⟨D,h,compare⟩ := score_square hL h0 hb ha hm
  refine ⟨D,?_⟩
  intro τ δ hτ hδ u hu bu G H X Y C i f
  have comp := compare hτ
  obtain ⟨t,stop⟩ := comp.stopped hδ
  have hG : Averaged G (fun _ => prior.prod unitDraw) 64 :=
    ellipsoid_averaged.pull measurable_fst (fun _ => measurePreserving_fst.map_eq)
  obtain ⟨B,hB⟩ := hb
  obtain ⟨U,hU⟩ := bu
  obtain ⟨V,W,hV,hW,both⟩ := h.projects.reports (B := 64) (by norm_num) (fun _ => hG) stop
    comp.fitted comp.reference (hL.comp measurable_fst) (fun a => h0 a.1) ⟨B,fun a => hB a.1⟩
    hδ (hu.comp measurable_fst) ⟨U,fun a => hU a.1⟩
  refine ⟨t,V,W,stop,hV,hW,?_⟩
  rw [← RandomRank.payoff_integral prior hu,
      ← RandomRank.payoff_integral prior (g := fun x => L x * u x) (hL.mul hu),
      ← RandomRank.payoff_integral prior hL]
  exact both

/-- Outer probability for simultaneous comparison over all common cuts, seeds and rewards. -/
theorem whole_walk (h : D.MeanInference score) (hτ : 0 < τ)
    (stop : (D.screened ellipsoid).VectorStopped score (physicalBallClock hτ) δ t)
    (ε : ℝ) (hε : 0 < ε) :
    let H := D.screened ellipsoid
    let Q := fun p => (D.presentation ()).targetProduct (D.screenKernel ellipsoid p)
    Tendsto (fun n => targetLaw (Plateau.witness m hm) prior n {ζ | ∃ (a : ℝ) (x : ℝ × ℝ)
      (v : ℝ × ℝ → ℝ), Measurable v ∧ (∀ y, v y ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |Q (H.nextVector (physicalBallFit hτ) n ζ (H.targetIndex (physicalBallFit hτ) score δ n ζ)) a v x -
          Q (physicalBallClock hτ t) a v x|}) atTop (𝓝 0) :=
  hard_walk_stopped h.projects hτ stop ε hε

theorem jump {s w : ℝ} (hs : 0 ≤ s) (hw : r (bandTime (1/8)) ≤ w) :
    let T := ballTarget ∩ {b | ridgeRank b < w}
    (s < bandTime (1/8) → Hard.move (ballClock s) ballSeed T = 0) ∧
    (bandTime (1/8) ≤ s → Hard.move (ballClock s) ballSeed T = ENNReal.ofReal (1/128)) :=
  support_jump_cut hs hw

/-- No agreement on positive sets at the actual parent after both tests. -/
theorem birth (D : Lift Hard.one prior ridgeRank (Gate.base zero_lt_one (ballBase 1)))
    (hτ : 0 < τ) {I : ℕ → Type*} [∀ l, Fintype (I l)]
    (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ)) :
    ∃ B : Set (TargetNoise Hard.one (ℝ × ℝ) 1), MeasurableSet B ∧
      ENNReal.ofReal (1/524288) ≤ targetLaw Hard.one prior 1 B ∧
      ∀ ζ ∈ B, ∀ l,
        let o := (ζ.2 0).1
        let i := (ζ.2 0).2.1
        let v := victimRank ridgeRank ζ.1 o
        let a := ζ.1 (v.succAbove i)
        ∀ w : I l → ℝ≥0∞, ∃ V : Set (ℝ × ℝ), MeasurableSet V ∧ a ∉ V ∧
          V ⊆ band (3/8) ∧ V ⊆ {b | ridgeRank b < ridgeRank (ζ.1 v)} ∧
          ¬ (0 < birthLaw D hτ ζ.1 o i V ↔ 0 < (∑ j, w j • K l j a) V) :=
  first_birth_not_mixture K D hτ

/-- The same obstruction applies to the conditional distribution of the
native first birth given the information before the proposal draw. -/
theorem conditional (D : Lift Hard.one prior ridgeRank (Gate.base zero_lt_one (ballBase 1)))
    (hτ : 0 < τ) {I : ℕ → Type*} [∀ l, Fintype (I l)]
    (K : ∀ l, I l → Kernel (ℝ × ℝ) (ℝ × ℝ)) :
    let μ := targetLaw Hard.one prior 1
    let Z := fun ζ => (D.screened ellipsoid).targetBirth (physicalBallFit hτ) 1 ζ 1
    ∃ B : Set (TargetNoise Hard.one (ℝ × ℝ) 1), MeasurableSet B ∧
      ENNReal.ofReal (1/524288) ≤ μ B ∧
      ∀ᵐ ζ ∂μ, ζ ∈ B → ∀ l,
        let v := victimRank ridgeRank ζ.1 (ζ.2 0).1
        DiffersAt (K l) (ζ.1 (v.succAbove (ζ.2 0).2.1)) (ridgeRank (ζ.1 v))
          (condDistrib Z birthInput μ (birthInput ζ)) := by
  intro μ Z
  obtain ⟨B,hm,hb,h⟩ := first_birth_not_mixture K D hτ
  refine ⟨B,hm,hb,?_⟩
  filter_upwards [condDistrib_birth D hτ] with ζ hζ
  intro hB l
  dsimp only [μ,Z]
  rw [show condDistrib (fun ξ => (D.screened ellipsoid).targetBirth (physicalBallFit hτ) 1 ξ 1)
    birthInput (targetLaw Hard.one prior 1) (birthInput ζ) = _ from hζ]
  exact h ζ hB l

/-- Conditional uniform redraw from any measurable part of the square.
The prior and its rank change together. -/
theorem truncated {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    let z := RandomRank.scoreRank π score
    ∃ D : Lift (Plateau.witness m hm) π z
        (Gate.base hm (fun _ => Kernel.const _ π)),
      D.MeanInference score ∧
      (D.screened ellipsoid).BorelVectorComparison score
        (Gate.rawFit z D.base_rank measurable_fst measurable_snd)
        (Gate.value π z (Mix.Covariance.features Prod.fst Prod.snd) Gate.rawShape) ∧
      ∀ {τ δ : ℝ} (hτ : 0 < τ), 0 < δ →
        (D.screened ellipsoid).VectorComparison score
          (Gate.matrixFit z D.base_rank measurable_fst measurable_snd hτ)
          (Gate.matrixClock π z Prod.fst Prod.snd hτ) ∧
        ∃ t, (D.screened ellipsoid).VectorStopped score
          (Gate.matrixClock π z Prod.fst Prod.snd hτ) δ t := by
  intro π hπ z
  obtain ⟨D,hd,raw,h⟩ := truncated_ridge hA ha hm
  exact ⟨D,hd,raw,fun {_ _} hτ hδ => ⟨h hτ,(h hτ).stopped hδ⟩⟩

/-- A single crossing for every positive ridge and physical mark, including score atoms. -/
theorem truncated_augmented {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C)
    (hpos : 0 < (prior[|A] {a | 0 < L a}).toReal) (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    ∃ D : Lift (Plateau.witness m hm) (π.prod unitDraw) (RandomRank.rank π L)
        (Gate.base hm (fun _ => Kernel.const _ (π.prod unitDraw))),
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, ∀ {τ : ℝ} (hτ : 0 < τ),
      let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
      let H := D.screened G
      let X := (measurable_fst (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let Y := (measurable_snd (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let C := Gate.matrixFit _ D.base_rank X Y hτ
      let i := Gate.matrixClock (π.prod unitDraw) (RandomRank.rank π L)
        (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ
      let f := fun p : (ℝ × ℝ) × ℝ => L p.1
      H.VectorStopped f i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
        (∃ U : ℝ, ∀ a, |u a| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = C ∨ S = clock ((ℝ × ℝ) × ℝ) i →
          let μ := targetLaw (Plateau.witness m hm) (π.prod unitDraw)
          let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) ((ℝ × ℝ) × ℝ) n → ℕ =>
            Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) (u ∘ Prod.fst))
              (∫ a, u a ∂π) V ∧
            Mix.Report μ (fun n ζ => H.targetPosterior S f (u ∘ Prod.fst) n ζ (J n ζ))
              ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
          R (H.targetIndex S f δ) ∧
          ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
            R (fun n => H.deadlineIndex S f δ (b n) n) :=
  Hard.truncated_reports hA ha hL h0 hb hpos hm

/-- Both covariance conventions on the restricted ridge, without a carried tie. -/
theorem truncated_physical {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (ha : 0 < prior.real A) (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    let z := RandomRank.scoreRank π score
    ∃ D : Lift (Plateau.witness m hm) π z (Gate.base hm (fun _ => Kernel.const _ π)),
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0,
      let H := D.screened ellipsoid
      let law := fun (C : Selector (ℝ × ℝ) Gate.Shape) (i : ℝ → Gate.Shape) =>
        H.VectorStopped score i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
        (∃ U : ℝ, ∀ a, |u a| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = C ∨ S = clock (ℝ × ℝ) i →
          let μ := targetLaw (Plateau.witness m hm) π
          let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
            Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) u) (∫ a, u a ∂π) V ∧
            Mix.Report μ (fun n ζ => H.targetPosterior S score u n ζ (J n ζ))
              ((∫ a, score a * u a ∂π) / (∫ a, score a ∂π)) W
          R (H.targetIndex S score δ) ∧
          ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
            R (fun n => H.deadlineIndex S score δ (b n) n)
      law (Gate.rawFit z D.base_rank measurable_fst measurable_snd)
          (Gate.value π z (Mix.Covariance.features Prod.fst Prod.snd) Gate.rawShape) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z D.base_rank measurable_fst measurable_snd hτ)
          (Gate.matrixClock π z Prod.fst Prod.snd hτ) :=
  Hard.truncated_ridge_reports hA ha hm

/-- Stopped reports at the exact zero-trace jump of the duplicated band feature. -/
theorem jump_reports (hm : 0 < m) :
    ∃ (D : Lift (Plateau.witness m hm) prior ridgeRank (Gate.base hm (ballBase m))) (δ : ℝ),
      0 < δ ∧ (D.screened ellipsoid).VectorStopped score ballClock δ (bandTime (1/8)) ∧
      ∀ {u : ℝ × ℝ → ℝ}, Measurable u → (∃ U : ℝ, ∀ a, |u a| ≤ U) →
      let H := D.screened ellipsoid
      ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = ballFit ∨ S = clock (ℝ × ℝ) ballClock →
        let μ := targetLaw (Plateau.witness m hm) prior
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
          Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) u) (∫ a, u a ∂prior) V ∧
          Mix.Report μ (fun n ζ => H.targetPosterior S score u n ζ (J n ζ))
            ((∫ a, score a * u a ∂prior) / (∫ a, score a ∂prior)) W
        R (H.targetIndex S score δ) ∧
        ∀ b : ℕ → ℝ, (∃ c > bandTime (1/8), ∀ᶠ n in atTop, c ≤ b n) →
          R (fun n => H.deadlineIndex S score δ (b n) n) := by
  obtain ⟨D,h,_,_,_,levels⟩ := physical_hard hm
  obtain ⟨δ,hδ,stop,_⟩ := levels (1/8) (by norm_num) (by norm_num)
  exact ⟨D,δ,hδ,stop,fun {_} hu bu => Hard.raw_reports h stop hδ hu bu⟩

/-- One crossing even when the raw and ridged features vary on the full square. -/
theorem square_features (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hf : ∃ F : ℝ, ∀ a, |L a| ≤ F) (ha : 0 < (prior {a | 0 < L a}).toReal) (hm : 0 < m) :
    ScoreLaws prior L hm :=
  score_reports prior (B := 64) (by norm_num) ellipsoid_averaged hL h0 hf ha hm

/-- No integrability assumption on the physical position. Clipping changes
the covariance fit only, with the original displacement in every strict walk. -/
theorem clipped (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    {C : ℝ} (hc : 0 < C) (hd : π ≤ ENNReal.ofReal C • volume)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hf : ∃ F : ℝ, ∀ a, |L a| ≤ F)
    (ha : 0 < (π {a | 0 < L a}).toReal) (hm : 0 < m) :
  let z := RandomRank.rank π L
  ∃ D : Lift (Plateau.witness m hm) (π.prod unitDraw) z
      (Gate.base hm (fun _ => Kernel.const _ (π.prod unitDraw))),
    ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, ∀ {b : ℝ} (hb : 0 < b),
    let x := Hard.clip b ∘ (Prod.fst : ℝ × ℝ → ℝ)
    let y := Hard.clip b ∘ (Prod.snd : ℝ × ℝ → ℝ)
    let hx : Measurable x := (Hard.clip_feature measurable_fst hb π).1
    let hy : Measurable y := (Hard.clip_feature measurable_snd hb π).1
    let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
    let H := D.screened G
    let X := hx.comp (measurable_fst (β := ℝ))
    let Y := hy.comp (measurable_fst (β := ℝ))
    let f := fun p : (ℝ × ℝ) × ℝ => L p.1
    let law := fun (C : Selector ((ℝ × ℝ) × ℝ) Gate.Shape) (i : ℝ → Gate.Shape) =>
      H.VectorStopped f i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
      (∃ U : ℝ, ∀ a, |u a| ≤ U) →
      ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = C ∨ S = clock ((ℝ × ℝ) × ℝ) i →
        let μ := targetLaw (Plateau.witness m hm) (π.prod unitDraw)
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) ((ℝ × ℝ) × ℝ) n → ℕ =>
          Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) (u ∘ Prod.fst))
            (∫ a, u a ∂π) V ∧
          Mix.Report μ (fun n ζ => H.targetPosterior S f (u ∘ Prod.fst) n ζ (J n ζ))
            ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
        R (H.targetIndex S f δ) ∧
        ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
          R (fun n => H.deadlineIndex S f δ (b n) n)
    law (Gate.rawFit z D.base_rank X Y)
        (Gate.value (π.prod unitDraw) z
          (Mix.Covariance.features (x ∘ Prod.fst) (y ∘ Prod.fst)) Gate.rawShape) ∧
    ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z D.base_rank X Y hτ)
        (Gate.matrixClock (π.prod unitDraw) z (x ∘ Prod.fst) (y ∘ Prod.fst) hτ) := by
  obtain ⟨D,h⟩ := density_reports π hc hd hL h0 hf ha hm
  refine ⟨D,?_⟩
  intro δ hδ
  obtain ⟨t,ht,law⟩ := h hδ
  refine ⟨t,ht,?_⟩
  intro b hb
  obtain ⟨hx,bx⟩ := Hard.clip_feature measurable_fst hb π
  obtain ⟨hy,by'⟩ := Hard.clip_feature measurable_snd hb π
  exact law hx hy bx by'

end HardTargets

#print axioms HardTargets.boundary
#print axioms HardTargets.atomic
#print axioms HardTargets.bands
#print axioms HardTargets.reports
#print axioms HardTargets.augmented
#print axioms HardTargets.whole_walk
#print axioms HardTargets.jump
#print axioms HardTargets.birth
#print axioms HardTargets.conditional
#print axioms HardTargets.truncated
#print axioms HardTargets.truncated_augmented
#print axioms HardTargets.truncated_physical
#print axioms HardTargets.jump_reports
#print axioms HardTargets.square_features
#print axioms HardTargets.clipped
#print axioms Hard.volume_change
#print axioms Hard.volume_averaged
#print axioms Hard.clip_feature
#print axioms Hard.ScoreLaws
#print axioms Hard.score_reports
#print axioms Hard.density_reports
#print axioms Hard.conditional_laws
#print axioms Hard.truncated_ridge_reports
#print axioms Hard.birthInput_preserving
#print axioms Hard.measurable_birthLaw
#print axioms Hard.birth_joint_law
#print axioms Hard.birthLaw_conditional
#print axioms Hard.condDistrib_birth
#print axioms Hard.truncated_averaged
#print axioms Hard.truncated_coordinates
#print axioms Hard.truncated_atomless
#print axioms Hard.truncated_ridge
#print axioms Hard.truncated_score
#print axioms Hard.annulus_volume_eight
#print axioms Hard.prior_sub_box
#print axioms Hard.level_lip
#print axioms Hard.ellipsoid
#print axioms Hard.regular_prob
#print axioms Hard.raw_prob
#print axioms Hard.change_bound
#print axioms Hard.ellipsoid_averaged
#print axioms Hard.averaged_of_density
#print axioms Hard.Averaged.pull
#print axioms Hard.step_bound
#print axioms Hard.targetProduct_bound
#print axioms Hard.targetProduct_linear
#print axioms Gate.Screen
#print axioms Menu.Lift.screened
#print axioms Menu.Lift.screenEnvelope
#print axioms Menu.Lift.Projects
#print axioms Menu.Lift.averaged_step
#print axioms Menu.Lift.averagedFamily
#print axioms Menu.Lift.Projects.product_stopped
#print axioms Menu.Lift.Projects.reports
#print axioms Menu.Lift.MeanInference.compare_integrable
#print axioms Menu.Lift.MeanInference.compare_matrix
#print axioms Menu.Lift.MeanInference.compare_raw
#print axioms Hard.redraw_of_encoding
#print axioms Hard.atomlessCLT
#print axioms Hard.scoreCLT
#print axioms Hard.score_square
#print axioms CurvedRidge.physical_hard
#print axioms CurvedRidge.hard_reports
#print axioms CurvedRidge.hard_walk_stopped
#print axioms Hard.support_jump_cut
#print axioms Hard.Atom.no_lipschitz_of_atom
#print axioms Hard.Atom.realized
#print axioms Hard.move_reversible
#print axioms Hard.move_support_identifies
#print axioms Hard.possible_bound
#print axioms Hard.first_attempt_not_mixture
#print axioms Hard.pair_avoids
#print axioms Hard.ray_identifies
#print axioms Hard.move_cut
#print axioms Hard.seedLevels_bound
#print axioms Hard.measurable_seedFailure
#print axioms Hard.seedFailure_ae
#print axioms Hard.pair_fit
#print axioms Hard.event_birth_law
#print axioms Hard.birth_cloud
#print axioms Hard.first_birth_not_mixture
#print axioms Hard.truncated_reports
#print axioms Hard.raw_reports
#print axioms Hard.Atom.not_averaged
