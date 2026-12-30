-- Acceptance checks from the public umbrella alone.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace GateTargets
open ParticleReview.Menu ParticleReview.Gate
variable {d m n : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L x y u : E → ℝ}
    {K : Unit → Fin M.T → Kernel E E} {δ τ B : ℝ}

/-- One simulation before choosing any filter, fit or report. -/
theorem atomless [StandardBorelSpace E] [NullSingletonClass (π.map L)] (hL : Measurable L)
    (h0 : ∀ a, 0 ≤ L a) (hb : ∃ B : ℝ, ∀ a, |L a| ≤ B) (hm : 0 < m)
    (R : Fin m → Kernel E E) (hR : ∀ j, IsMarkovKernel (R j))
    (hr : ∀ j, (R j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m hm) π (RandomRank.scoreRank π L) (Gate.base hm R),
      ∀ {r : ℕ} (G : FilterFamily E r),
        (∀ (p : Fin r → Mix.Weight) (j : Fin m) (a : E),
          ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
            (((D.gated G).presentation p).draw j a) =
          @Gate.kernel _ _ (R j) (hR j) (G.prob p) (G.section_measurable p) a) ∧
        ∀ {l : ℕ} (f : Fin l → E → ℝ) (hf : ∀ j, Measurable (f j)), (∀ j, Integrable (f j) π) →
          ∀ (g : (Fin l → ℝ) → Fin r → Mix.Weight) (hg : Continuous g),
            (D.gated G).VectorComparison L (Gate.fit _ D.base_rank f hf g hg)
              (Gate.value π (RandomRank.scoreRank π L) f g) := by
  obtain ⟨D,h⟩ := Gate.atomlessCLT π hL h0 hb hm R hR hr
  exact ⟨D,fun {_} G => ⟨fun p j a => (D.gated G).draw_law p j a,
    fun {_} _ hf bf _ hg => Lift.VectorInference.compare_integrable (h G) hf bf hg⟩⟩

/-- Same two variances for the pair of runs, at their own first strict
hits and through every sequence of deadlines with a fixed margin. -/
theorem ball_reports [MeasurableEq E] {D : Lift M π z K} (h : D.GateInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∀ a, |L a| ≤ B)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ a, |u a| ≤ U) :
    let H := D.gated (Gate.ball hx hy)
    let C := matrixFit z D.base_rank hx hy hτ
    let i := matrixClock π z x y hτ
    ∃ t V W : ℝ, H.VectorStopped L i δ t ∧ 0 ≤ V ∧ 0 ≤ W ∧
      ∀ A, A = C ∨ A = clock E i →
        let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
          Mix.Report (targetLaw M π) (fun n ζ => H.targetTotal A n ζ (J n ζ) u)
            (∫ a, u a ∂π) V ∧
          Mix.Report (targetLaw M π) (fun n ζ => H.targetPosterior A L u n ζ (J n ζ))
            ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
        R (H.targetIndex A L δ) ∧
        ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
          R (fun n => H.deadlineIndex A L δ (b n) n) := by
  intro H C i
  have comp := h.compare_ball hx hy bx by' hτ
  obtain ⟨t,stop⟩ := comp.stopped hδ
  obtain ⟨V,hV,tot⟩ := stop.total_deadline hL h0 hb hδ hu bu
  obtain ⟨W,hW,post⟩ := stop.posterior_deadline hL h0 hb hδ hu bu
  refine ⟨t,V,W,stop,hV,hW,fun A ha => ?_⟩
  have ht : H.TracksVector A i := ha.elim (fun he => he.symm ▸ comp.fitted)
    (fun he => he.symm ▸ comp.reference)
  exact ⟨⟨(tot A ht).1,(post A ht).1⟩,fun b hb => ⟨(tot A ht).2 b hb,(post A ht).2 b hb⟩⟩

/-- Atoms and structural zeros. The coordinates for fitting and proposed
displacements are physical. The first strict test uses the carried rank. -/
theorem score [StandardBorelSpace E] (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hb : ∃ B : ℝ, ∀ a, |L a| ≤ B) (ha : 0 < (π {a | 0 < L a}).toReal) (hm : 0 < m)
    (R : Fin m → Kernel E E) (hR : ∀ j, IsMarkovKernel (R j)) (hr : ∀ j, (R j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m hm) (π.prod unitDraw) (RandomRank.rank π L)
        (fun _ : Unit => fun j => RandomRank.augment (R j)),
      D.GateInference (fun p => L p.1) ∧
      ∀ {x y u : E → ℝ} {τ δ : ℝ} (hx : Measurable x) (hy : Measurable y),
        MemLp x 2 π → MemLp y 2 π → ∀ (hτ : 0 < τ), 0 < δ → Measurable u →
        (∃ U : ℝ, ∀ a, |u a| ≤ U) →
      let X := hx.comp (measurable_fst (β := ℝ))
      let Y := hy.comp (measurable_fst (β := ℝ))
      let H := D.gated (Gate.ball X Y)
      let C := matrixFit _ D.base_rank X Y hτ
      let i := matrixClock (π.prod unitDraw) (RandomRank.rank π L) (x ∘ Prod.fst) (y ∘ Prod.fst) hτ
      let f := fun p : E × ℝ => L p.1
      ∃ t V W : ℝ, H.VectorStopped f i δ t ∧ 0 ≤ V ∧ 0 ≤ W ∧
        ∀ A, A = C ∨ A = clock (E × ℝ) i →
          let μ := targetLaw (Plateau.witness m hm) (π.prod unitDraw)
          let report := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (E × ℝ) n → ℕ =>
            Mix.Report μ (fun n ζ => H.targetTotal A n ζ (J n ζ) (u ∘ Prod.fst))
              (∫ a, u a ∂π) V ∧
            Mix.Report μ (fun n ζ => H.targetPosterior A f (u ∘ Prod.fst) n ζ (J n ζ))
              ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
          report (H.targetIndex A f δ) ∧
          ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
            report (fun n => H.deadlineIndex A f δ (b n) n) := by
  obtain ⟨D,h⟩ := Gate.scoreCLT π hL h0 hb ha hm R hR hr
  refine ⟨D,h,?_⟩
  intro x y u τ δ hx hy bx by' hτ hδ hu bu X Y H C i f
  obtain ⟨B,hB⟩ := hb
  obtain ⟨U,hU⟩ := bu
  rw [← RandomRank.payoff_integral π hu,
      ← RandomRank.payoff_integral π (g := fun x => L x * u x) (hL.mul hu),
      ← RandomRank.payoff_integral π hL]
  exact ball_reports h X Y (bx.comp_measurePreserving measurePreserving_fst)
    (by'.comp_measurePreserving measurePreserving_fst) hτ (hL.comp measurable_fst)
    (fun p => h0 p.1) (B := B) (fun p => hB p.1) hδ (hu.comp measurable_fst) ⟨U,fun p => hU p.1⟩

open CurvedRidge in
/-- All physical coordinates enter. A menu is chosen before drawing
the cloud but its nonnegative coefficients may observe the cloud. -/
theorem square (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior CurvedRidge.score)
        (Gate.base hm (ballBase m)),
      (∀ (p : Shape) (j : Fin m) (a : ℝ × ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          (((D.gated ballGate).presentation p).draw j a) = planeMove p a) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ),
        (D.gated ballGate).VectorComparison CurvedRidge.score
          (physicalBallFit hτ) (physicalBallClock hτ) ∧
        (∃ δ > 0, (D.gated ballGate).VectorStopped CurvedRidge.score
          (physicalBallClock hτ) δ (bandTime (1/128))) ∧
        (∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι] (R : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)),
          ∀ᵐ X ∂Measure.pi (fun _ : Label n => prior), ∀ o : OrderCode n,
            ¬ PlaneRepresented R ((physicalBallFit hτ).c n 0 X o)) ∧
        ∀ {n : ℕ}, 0 < n → ∀ {ι : ℕ → Type} [∀ l, Fintype (ι l)]
          (R : ∀ l, ι l → Kernel (ℝ × ℝ) (ℝ × ℝ)),
          ∀ᵐ ζ ∂targetLaw (Plateau.witness m hm) prior n, ∀ l (j : Fin m),
            let p := (D.gated ballGate).nextVector (physicalBallFit hτ) n ζ 0
            ¬ ∃ w : ι l → ENNReal, ∀ᵐ a ∂prior,
              D.gateKernel ballGate p j a = ∑ i, w i • R l i a := by
  obtain ⟨D,draw,hall⟩ := physical_ellipsoid hm
  refine ⟨D,draw,fun {_} hτ => ?_⟩
  obtain ⟨comp,levels,sep⟩ := hall hτ
  exact ⟨comp,levels (1/128) (by norm_num) (by norm_num),sep,
    fun {_} hn {_} _ R => first_attempt_not_mixture D hτ hn R⟩

open CurvedRidge in
/-- A first zero trace exactly at the crossing. The next matrix is
not required to converge at the discontinuity. -/
theorem jump (hm : 0 < m) :
    ∃ (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior CurvedRidge.score)
        (Gate.base hm (ballBase m))) (δ : ℝ),
      0 < δ ∧ (D.gated ballGate).VectorStopped CurvedRidge.score ballClock δ (bandTime (1/8)) ∧
      (D.gated ballGate).TracksVector ballFit ballClock ∧
      (D.gated ballGate).TracksVector (clock (ℝ × ℝ) ballClock) ballClock ∧
      ∀ (j : Fin m) (s : ℝ), 0 ≤ s →
        let P := D.gateKernel ballGate (ballClock s) j ballSeed ballTarget
        (s < bandTime (1/8) → P = 0) ∧
        (bandTime (1/8) ≤ s → ENNReal.ofReal (1/10240) ≤ P) := by
  obtain ⟨D,h,levels⟩ := physical_raw_ball hm
  obtain ⟨δ,hδ,stop⟩ := levels (1/8) (by norm_num) (by norm_num)
  exact ⟨D,δ,hδ,stop,h.fitted,h.reference,fun j _ hs => ball_support_jump D j hs⟩

open TwinPeaks in
/-- One simulator covers both component changes. Each level has a single
tolerance for every positive ridge and both displacement filters. -/
theorem peaks (hm : 0 < m) :
    let S := fun c : ℝ => {x | c < TwinPeaks.score x}
    IsConnected (S (13/4)) ∧ ¬ IsPreconnected (S (7/2)) ∧ ¬ IsPreconnected (S 4) ∧
    IsConnected (S 5) ∧ IsConnected (S (21/4)) ∧
    ∃ D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw TwinPeaks.score)
        (Gate.base hm (halfSteps m)),
      ∀ c ∈ ({13/4,7/2,4,5,21/4} : Set ℝ), ∃ δ > 0,
        ∀ {τ : ℝ} (hτ : 0 < τ),
        ∀ G ∈ ({Gate.ball measurable_feature measurable_score,
          quadratic measurable_feature measurable_score} : Set (FilterFamily ℝ 3)),
          (D.gated G).VectorComparison TwinPeaks.score (shapeFit hτ) (shapeClock hτ) ∧
          (D.gated G).VectorStopped TwinPeaks.score (shapeClock hτ) δ
            (-Real.log (RandomRank.above unitDraw TwinPeaks.score c)) := by
  intro S
  obtain ⟨D,h⟩ := physical_matrix hm
  refine ⟨connected_low,disconnected_saddle,disconnected_four,connected_five,connected_high,
    D,fun c hc => ?_⟩
  have hr : 3 < c ∧ c < 6 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨δ,hδ,hgap⟩ := native_crossing D hr.1 hr.2
  refine ⟨δ,hδ,fun {_} hτ G _ => ⟨(h G hτ).1,?_⟩⟩
  obtain ⟨_,stop⟩ := (h G hτ).1.stopped hδ
  exact stop.at_crossing (native_time_pos hr.1 hr.2).le hgap

/-- The vector used for event J+1 is fitted using the fresh order after
the strict stop J. The entire product of attempted moves approaches the
reference operator at time t in outer probability for all common cuts. -/
theorem whole_walk [MeasurableEq E] {D : Lift M π z K} (h : D.GateInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) (hδ : 0 < δ) :
    let H := D.gated (Gate.ball hx hy)
    let C := matrixFit z D.base_rank hx hy hτ
    let i := matrixClock π z x y hτ
    let Q := fun p => (D.presentation ()).targetProduct (D.gateKernel (Gate.ball hx hy) p)
    ∃ t, H.VectorStopped L i δ t ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => targetLaw M π n {ζ | ∃ (a : ℝ) (w : E) (f : E → ℝ),
        Measurable f ∧ (∀ b, f b ∈ Icc (0:ℝ) 1) ∧ ε ≤
          |Q (H.nextVector C n ζ (H.targetIndex C L δ n ζ)) a f w - Q (i t) a f w|})
        atTop (𝓝 0) := by
  intro H C i Q
  obtain ⟨t,stop⟩ := (h.compare_ball hx hy bx by' hτ).stopped hδ
  exact ⟨t,stop,D.ball_walk_stopped hx hy bx by' hτ stop⟩

open CurvedRidge Mix.Covariance in
/-- For a tapered independent redraw on the square, positivity on open
targets recovers all three covariance entries at a fixed positive ridge. -/
theorem recover {m k : Fin 5 → ℝ} (hm : Gate.Valid m) (hk : Gate.Valid k) (hτ : 0 < τ)
    (h : ∀ V : Set (ℝ × ℝ), IsOpen V → ∀ᵐ a ∂prior,
      0 < planeMove (shape hτ m) a V ↔ 0 < planeMove (shape hτ k) a V) :
    diagX m = diagX k ∧ diagY m = diagY k ∧ cross m = cross k :=
  hm.shape_injective hk hτ (plane_support_identifies h)

end GateTargets

#print axioms GateTargets.atomless
#print axioms GateTargets.ball_reports
#print axioms GateTargets.score
#print axioms GateTargets.square
#print axioms GateTargets.jump
#print axioms GateTargets.peaks
#print axioms GateTargets.whole_walk
#print axioms GateTargets.recover
#print axioms Gate.kernel
#print axioms Gate.reversible
#print axioms Gate.draw_coupling
#print axioms Gate.family_close
#print axioms Gate.targetProduct_bound
#print axioms Gate.step_lipschitz
#print axioms Gate.Valid.spectral
#print axioms Gate.valid_cut
#print axioms Gate.matrixFit_ball
#print axioms Gate.Valid.ball_iff
#print axioms Gate.Valid.raw_spectral
#print axioms Gate.separates
#print axioms Gate.Valid.shape_injective
#print axioms Gate.shape_avoids
#print axioms Gate.scoreCLT
#print axioms Gate.atomlessCLT
#print axioms Menu.Lift.gated
#print axioms Menu.Lift.gateEnvelope
#print axioms Menu.Lift.LipschitzFamily
#print axioms Menu.Lift.TracksVector.follows
#print axioms Menu.Lift.VectorInference.compare_integrable
#print axioms Menu.Lift.GateInference.compare_ball
#print axioms Menu.Lift.GateInference.compare_quadratic
#print axioms Menu.Lift.fit_kernel_stopped
#print axioms Menu.Lift.gated_product_stopped
#print axioms Menu.Lift.ball_walk_stopped
#print axioms Menu.Lift.VectorInference.compare_raw_shape
#print axioms Menu.Lift.raw_shape_stopped
#print axioms Menu.Lift.raw_shape_flat_rate
#print axioms Gate.Square.no_cloud_mixture
#print axioms Gate.Supports.physical
#print axioms Gate.Supports.no_cloud_mixture
#print axioms Gate.Supports.no_seed_mixture
#print axioms TwinPeaks.physical_matrix
#print axioms TwinPeaks.matrix_bridge
#print axioms TwinPeaks.matrix_bridge_stopped
#print axioms CurvedRidge.physical_ellipsoid
#print axioms CurvedRidge.plane_support_identifies
#print axioms CurvedRidge.plane_possible_bound
#print axioms CurvedRidge.physical_raw_ball
#print axioms CurvedRidge.ball_support_jump
#print axioms CurvedRidge.ball_not_finite
#print axioms Gate.Supports.interval_physical
#print axioms CurvedRidge.first_attempt_not_mixture
