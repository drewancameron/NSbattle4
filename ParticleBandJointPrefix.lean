module

public import ParticleBandFirst
public import ParticleBandEvents
public import ParticleFineEntrance

/-! # Independence from events approximable by fixed prefixes

Approximate the event in symmetric difference before increasing the
starting horizon. Its occurrence is allowed to depend on the fresh
order at the next deletion. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

theorem band_pre_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ))
    {E : ∀ n, Set (Noise M.toSamplerData n)} {p : ℝ} (hE : FinePrefix M E)
    (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩
      occupancyMissed M (A n) n (bandPre n (δ n)))) atTop (𝓝 (exp (-(fineRate M x * τ)) * p)) := by
  have hτ' : 0 ≤ τ := ge_of_tendsto hτ (by
    filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop 0] with n hn
    exact mul_nonneg (mul_nonneg (by unfold population; positivity) measureReal_nonneg) hn)
  let s := exp (-(fineRate M x * τ))
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (fineRate_pos M x).le hτ'))⟩
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real
      (E n ∩ occupancyMissed M (A n) n (bandPre n (δ n))) -
      s * (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using h.add (hP.const_mul s)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have he : 0 < η/3 := by positivity
  obtain ⟨J,F,hF,herr⟩ := hE he
  filter_upwards [herr,band_pre_prefix M hx hδ hd hbig ht hA hs hτ J he] with n hn hg
  rw [Real.dist_eq,sub_zero]
  exact (fine_event_error _ _ _ _ hs' hn (hg _ (hF n))).trans_eq (by ring)

end ParticleReview.Shrinking
