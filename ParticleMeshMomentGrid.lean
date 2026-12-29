module

public import ParticleMeshGridTransfer

/-! # A sequence of rank grids at the deterministic mesh index

Both the live moment and the completed rank totals are evaluated at
the same event. The approximation replaces only the denominator by its
limit and rounds the powered ranks on a grid of width 1/(j+1)
whose upper endpoint is j+1. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {u p ε η : ℝ}

theorem meshIndex_late (u : ℝ) (j : ℕ) :
    ∀ᶠ n in atTop, completed n j ≤ meshIndex u n := by
  filter_upwards [(edge_log_top (-log u)).eventually (eventually_ge_atTop (j:ℝ))] with n hn
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity))

theorem meshTotal_zero (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    meshTotal M 0 n ω k = 0 := by
  have he : rankMark M 0 = fun _ => 0 := by
    funext x
    exact ite_eq_right (show 0 ≤ M.mass x from ENNReal.toReal_nonneg).not_gt
  simp [meshTotal,gridTotal,he,RefreshSchedule.liveMean]

def meshWidth (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

def meshSize (j : ℕ) : ℕ := (j+1)^2

theorem meshWidth_pos (j : ℕ) : 0 < meshWidth j := by unfold meshWidth; positivity

theorem meshWidth_tendsto : Tendsto meshWidth atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1

theorem meshSize_mul_width (j : ℕ) : (meshSize j : ℝ) * meshWidth j = j+1 := by
  unfold meshSize meshWidth
  push_cast
  field_simp

/-- One sequence of grids works for every tolerance and probability budget.
Take the population limit for each fixed grid before refining the grid. -/
theorem meshMoment_riemann (M : Model d) (hu : 0 < u) (hp : 0 < p)
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ε ≤ |meshMoment M p n ω (meshIndex u n) -
        meshGrid p (meshWidth j) (meshSize j) u (fun a => meshTotal M a n ω (meshIndex u n))|} ≤ η := by
  obtain ⟨R,_,hq⟩ := gaussian_mesh_cutoff_population M u hη
  have htop : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [meshWidth_tendsto.eventually_lt_const (half_pos he),
    htop.eventually (eventually_ge_atTop (R^p))] with j hj hr
  let h := meshWidth j
  let m := meshSize j
  have hh : 0 < h := meshWidth_pos j
  have hcap : R^p ≤ m*h := hr.trans_eq (meshSize_mul_width j).symm
  have hm' : 0 < (m:ℝ) := by unfold m meshSize; positivity
  let e := u / (2*m)
  have hE : 0 < e := by unfold e; positivity
  have heq : (m:ℝ) * (h * (2*e/u)) = h := by unfold e; field_simp
  filter_upwards [hq,Metric.tendsto_nhds.mp (meshIndex_weight hu) _ hE] with n hn hw
  rw [Real.dist_eq] at hw
  have hN : 0 < population n := by unfold population; positivity
  let k := meshIndex u n
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  change R/population n ≤ (RefreshSchedule.gaussian M).currentMass n ω k
  rw [RefreshSchedule.gaussian_currentMass]
  by_contra! hmax
  have hz : 0 ≤ currentMass M n ω k := by
    rw [← RefreshSchedule.gaussian_currentMass]
    exact ((RefreshSchedule.gaussian M).currentMass_bounds n ω k).1
  have hgrid := meshGrid_error M hp hh.le m n ω k
    ((rpow_le_rpow (mul_nonneg hN.le hz) ((lt_div_iff₀' hN).mp hmax).le hp.le).trans hcap)
  let Y := fun a => meshTotal M a n ω k
  have hv : 0 < population n * remainingWeight n k := mul_pos hN (exp_pos _)
  have hclose := meshGrid_close hu hv hh.le hw.le (p := p) (m := m)
    (X := Y) (Y := Y) (fun a => meshTotal_nonneg M a n ω k)
    (fun _ _ => by rw [sub_self,abs_zero]; exact hE.le)
  rw [heq] at hclose
  dsimp only at hgrid
  change ε ≤ |meshMoment M p n ω k - meshGrid p h m u Y| at hω
  apply hω.not_gt
  refine (abs_sub_le _ (meshGrid p h m (population n * remainingWeight n k) Y) _).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hgrid.1)]
  have hg : meshMoment M p n ω k ≤ meshGrid p h m (population n * remainingWeight n k) Y + h := hgrid.2
  linarith only [hg,hclose,show h < ε/2 from hj]

theorem meshMoment_grid (M : Model d) (hu : 0 < u) (hp : 0 < p)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∃ m : ℕ, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ε ≤ |meshMoment M p n ω (meshIndex u n) -
        meshGrid p h m u (fun a => meshTotal M a n ω (meshIndex u n))|} ≤ η := by
  obtain ⟨j,hj⟩ := (meshMoment_riemann M hu hp he hη).exists
  exact ⟨meshWidth j,meshWidth_pos j,meshSize j,hj⟩

end ParticleReview.Shrinking
