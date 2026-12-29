module

public import ParticleTimeModelAbove
import all ParticleTimeMomentTransfer
import all ParticleBandMomentTransfer

/-! # Uniform control of second moments on arbitrary row events

The clipping argument treats all rows, including the finite prefix.
The event may depend on the whole run. No weak limit is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
open Real Filter Topology


section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

private theorem travel_event_clip (hi : MemLp X 2 P) {E : Set Ω} (hE : MeasurableSet E)
    (R : ℝ) :
    (∫ ω in E, X ω ^ 2 ∂P) ≤ (∫ ω, X ω ^ 2 ∂P) - (∫ ω, bandClipSq R (X ω) ∂P) +
      R^2 * P.real E := by
  have hc := bandClipSq_integrable hi.aemeasurable R
  have hk := (integrable_const (μ := P) (R^2)).indicator hE
  have hsub : Integrable (fun ω => X ω ^ 2 - bandClipSq R (X ω)) P := hi.integrable_sq.sub hc
  rw [← integral_indicator hE,← integral_sub hi.integrable_sq hc,
    show R^2 * P.real E = ∫ ω, E.indicator (fun _ => R^2) ω ∂P by
      rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm],
    ← integral_add hsub hk]
  apply integral_mono (hi.integrable_sq.indicator hE) ((hi.integrable_sq.sub hc).add hk)
  intro ω
  simp only [Pi.add_apply,Pi.sub_apply]
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact sub_add_cancel (X ω ^ 2) (bandClipSq R (X ω)) |>.symm.trans_le
      (add_le_add le_rfl (min_le_right ..))
  rw [indicator_of_notMem h,indicator_of_notMem h,add_zero]
  exact sub_nonneg.mpr (min_le_left ..)

private theorem travel_event_row (hi : MemLp X 2 P) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, MeasurableSet E →
      (∫ ω in E, X ω ^ 2 ∂P) ≤ ε + C * P.real E := by
  have ht := (tendsto_const_nhds (x := ∫ ω, X ω ^ 2 ∂P)).sub (time_clip_limit hi)
  rw [sub_self] at ht
  obtain ⟨l,hl⟩ := (ht.eventually_le_const he).exists
  exact ⟨(l:ℝ)^2 + 1,by positivity,fun _ hE => (travel_event_clip hi hE l).trans
    (add_le_add hl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      measureReal_nonneg))⟩

private theorem travel_event_tail (hi : MemLp X 2 P) {C R : ℝ} (hr : 1 ≤ R)
    (ht : ∀ y : ℝ, 1 ≤ y → P.real {ω | y ≤ |X ω|} ≤ C/y^3)
    {E : Set Ω} (hE : MeasurableSet E) :
    (∫ ω in E, X ω ^ 2 ∂P) ≤ 8*C/R + R^2*P.real E := by
  refine (travel_event_clip hi hE R).trans (add_le_add ?_ le_rfl)
  rw [sub_le_iff_le_add]
  exact le_of_tendsto (time_clip_limit hi) (Eventually.of_forall fun l =>
    time_clip_gain hi.aemeasurable ht hr l (Nat.cast_nonneg _))

end

/-- Uniform absolute continuity and a uniform second moment bound
in a single estimate. The exceptional component need only vanish in L². -/
theorem time_uniform_of_window {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} (hi : ∀ n, MemLp (X n) 2 (P n))
    (A : ∀ n, Set (Ω n)) (hA : ∀ n, MeasurableSet (A n))
    (ht : CubicTail P (fun n ω => |(A n)ᶜ.indicator (X n) ω|))
    (hz : Tendsto (fun n => ∫ ω, ((A n).indicator (X n) ω)^2 ∂P n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, ∀ E : Set (Ω n), MeasurableSet E →
      (∫ ω in E, (X n ω)^2 ∂P n) ≤ ε + D * (P n).real E := by
  obtain ⟨C,hC,h⟩ := ht
  have he' := half_pos he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hz.eventually_le_const he'))
  let R := max 1 (8*C/(ε/2))
  have hr : 1 ≤ R := le_max_left ..
  have hr' : 8*C/R ≤ ε/2 :=
    (div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
      ((div_le_iff₀' he').mp (le_max_right ..))
  have aux (m : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ n, N ≤ n ∨ n < m → ∀ E : Set (Ω n), MeasurableSet E →
      (∫ ω in E, (X n ω)^2 ∂P n) ≤ ε + D * (P n).real E := by
    induction m with
    | zero =>
      refine ⟨R^2,by positivity,?_⟩
      intro n hn E hE
      obtain ⟨ht',hz'⟩ := hN n (by omega)
      have hx := (hi n).indicator (hA n).compl.nullMeasurableSet
      have hy := (hi n).indicator (hA n).nullMeasurableSet
      have hb := travel_event_tail hx hr ht' hE
      have hl : (∫ ω in E, X n ω ^ 2 ∂P n) ≤
          (∫ ω in E, ((A n)ᶜ.indicator (X n) ω)^2 ∂P n) +
            (∫ ω, ((A n).indicator (X n) ω)^2 ∂P n) := by
        rw [← integral_indicator hE,← integral_indicator hE,
          ← integral_add (hx.integrable_sq.indicator hE) hy.integrable_sq]
        refine integral_mono ((hi n).integrable_sq.indicator hE)
          ((hx.integrable_sq.indicator hE).add hy.integrable_sq) ?_
        intro ω
        by_cases hw : ω ∈ E <;> by_cases ha : ω ∈ A n <;> simp [ha,hw,sq_nonneg]
      linarith only [hl,hb,hz',hr']
    | succ k ih =>
      obtain ⟨D,hD,hk⟩ := travel_event_row (hi k) he
      obtain ⟨D',hD',hi'⟩ := ih
      refine ⟨max D D',lt_max_of_lt_left hD,?_⟩
      intro n hn E hE
      by_cases hnk : n = k
      · subst n
        exact (hk E hE).trans (by gcongr; exact le_max_left ..)
      exact (hi' n (by omega) E hE).trans (by gcongr; exact le_max_right ..)
  obtain ⟨D,hD,hd⟩ := aux N
  exact ⟨D,hD,fun n => hd n (by omega)⟩

end ParticleReview.Shrinking
