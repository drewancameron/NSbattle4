module

public import ParticleBandVisit
public import ParticleBandFill
public import ParticleBandUniform

/-! # Uniform exponential avoidance above the population mesh

A set can change arbitrarily with the row. The estimate is uniform in
the deterministic Borel set and controls absolute probability error. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

private theorem band_repair (hs : ∀ᶠ n in atTop, MeasurableSet (A n) ∧
    ∀ y ∈ A n, M.mass y < 2*r (t n)) :
    ∃ D : ℕ → Set (Point d), (∀ n, MeasurableSet (D n)) ∧
      (∀ᶠ n in atTop, ∀ y ∈ D n, M.mass y < 2*r (t n)) ∧ D =ᶠ[atTop] A := by
  classical
  let D n := if MeasurableSet (A n) then A n else ∅
  have heq : D =ᶠ[atTop] A := hs.mono fun _ h => ite_eq_left h.1
  refine ⟨D,fun n => ?_,?_,heq⟩
  · unfold D
    split
    · assumption
    · exact MeasurableSet.empty
  · filter_upwards [hs,heq] with n hn he
    rw [he]
    exact hn.2

/-- Uniform absolute error for no visit through the physical hit, for
every Borel target strictly below twice the exact crossing rank. -/
theorem gaussian_band_avoid (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ D : Set (Point d), MeasurableSet D →
      (∀ y ∈ D, M.mass y < 2*r (t n)) →
      |bandAvoid M δ n D - exp (-(fineRate M x * bandBudget M δ n D))| < ε := by
  let ok := fun n (D : Set (Point d)) => MeasurableSet D ∧ ∀ y ∈ D, M.mass y < 2*r (t n)
  let F := fun n D => bandAvoid M δ n D - exp (-(fineRate M x * bandBudget M δ n D))
  suffices h : ∀ᶠ n in atTop, ∀ D, ok n D → |F n D| < ε from
    h.mono fun _ hn D hD hs => hn D ⟨hD,hs⟩
  refine band_uniform ok (bandBudget M δ) F ?_ (band_fill M hδ hd hbig ht)
    (band_fill_top M hδ hd hbig ht) ?_ ?_ he
  · filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop 0] with n hn D _
    exact mul_nonneg (mul_nonneg (by unfold population; positivity) measureReal_nonneg) hn
  · intro A hs τ hτ
    obtain ⟨D,hD,hs',heq⟩ := band_repair M hs
    have hb : Tendsto (fun n => bandBudget M δ n (D n)) atTop (𝓝 τ) :=
      hτ.congr' (heq.mono fun n he' => congrArg (bandBudget M δ n) he'.symm)
    have h := (band_visit M hx hδ hd hbig ht hD hs' hb).sub
      ((Real.continuous_exp.tendsto _).comp (hb.const_mul (fineRate M x)).neg)
    rw [sub_self] at h
    refine (show Tendsto (fun n => F n (D n)) atTop (𝓝 0) from h).congr' ?_
    exact heq.mono fun n he' => congrArg (F n) he'
  · intro A hs hτ
    obtain ⟨D,hD,hs',heq⟩ := band_repair M hs
    have hb : Tendsto (fun n => bandBudget M δ n (D n)) atTop atTop :=
      hτ.congr' (heq.mono fun n he' => congrArg (bandBudget M δ n) he'.symm)
    have h := (band_large M hδ hd hbig ht hD hs' hb).sub
      (tendsto_exp_neg_atTop_nhds_zero.comp (hb.const_mul_atTop (fineRate_pos M x)))
    rw [sub_self] at h
    refine (show Tendsto (fun n => F n (D n)) atTop (𝓝 0) from h).congr' ?_
    exact heq.mono fun n he' => congrArg (F n) he'

end ParticleReview.Shrinking
