module

public import ParticleTimeRegionWindow
import all ParticleTimeVolumeScale

/-! # Late hits require escape from every set of at most exponential volume

The exponential rate in the volume bound is arbitrary. Increasing it
only changes the prefix length. The event concerns the unmodified
live locations through that prefix.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

private theorem no_region_records {S : Set (Point d)} (n : ℕ) (ω : Noise M.toSamplerData n)
    (m : ℕ) (h : ∀ j ≤ m, ∀ i, live M.toSamplerData n ω j i ∈ S) :
    regionRecords M S n ω m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let D := M.toSamplerData
    let v := victim D (live D n ω m) (ω.2 m).1
    have hb : birth D n ω (m+1) ∈ S := by
      have ht := h (m+1) le_rfl v
      unfold v at ht
      rw [live,Function.update_self] at ht
      exact ht
    rw [regionRecords,ih (fun j hj => h j (hj.trans (Nat.le_succ m))),ite_eq_right
      (fun he => he.2 hb),zero_add]

private theorem energy_budget_scale {F D : ℝ} (hF : 0 < F) {n k : ℕ}
    (h : exp (population n) / exp (-population n) -
      (k:ℝ)*exp (-(D+F)*population n)/2 ≤ -exp (population n)/(2*population n^2)) :
    exp (F*population n) / exp (-population n) -
      (k:ℝ)*exp (-D*population n)/2 ≤ -exp (population n)/(2*population n^2) := by
  have hN : 0 < population n := by unfold population; positivity
  have ht : 1 ≤ exp (F*population n) := one_le_exp (by positivity)
  have hneg : -exp (population n)/(2*population n^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (by positivity)
  have hn := mul_le_mul_of_nonpos_right ht hneg
  rw [one_mul] at hn
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (exp_pos (F*population n)).le).trans hn)
  rw [mul_sub,← mul_div_assoc,← mul_div_assoc, mul_left_comm _ (k:ℝ),← exp_add (F*population n) (-(D+F)*population n)]
  rw [show F * population n + -(D+F)*population n = -D*population n by ring]
  exact sub_le_sub (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (exp_pos _).le (one_le_exp hN.le)) (exp_pos _).le) le_rfl

/-- A long surviving trajectory must set at least one strict record
outside a prescribed region, up to the displayed exceptional probability. -/
theorem firstHitTime_mesh_no_records (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) {F : ℝ} (hF : 0 < F) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ S : Set (Point d), MeasurableSet S →
      volume S ≠ ⊤ → volume.real S ≤ exp (F*population n) →
      (runLaw M.toSamplerData n).real {ω |
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        regionRecords M S n ω ⌊exp (a*population n)⌋₊ = 0} ≤
          exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨b,hb,C,hC,hb'⟩ := time_region_block M
  obtain ⟨D,hD,hq⟩ := volume_factorial hb
  refine ⟨D+F+6,by positivity,?_⟩
  filter_upwards [volume_rows (D+F) (by positivity) hC (m := fun n => holdLength n (δ n))
    (holdLength_bound hδ (mesh_hold_scale hδ hr hρ))] with n hn
  intro S hS hfin hsize
  obtain ⟨hsmall,k,hk,he⟩ := hn
  let l := n+2+(n+2)+holdLength n (δ n)+1
  let G := completedFiltration M.toSamplerData n
  have hq' : exp (-D*population n) ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le)
      (by unfold population; positivity))⟩
  have hone : exp (-(population n)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold population; positivity))
  have hs := time_region_survival (runLaw M.toSamplerData n) (F := fun j => G j)
    (V := regionBudget M S n) (X := fun ω => stopIndex M.toSamplerData n ω (δ n)) (l := l)
    (fun _ _ h => G.mono h) (fun j => G.le j) (measurable_regionBudget M hS n)
    (fun j => time_hold_survival_measurable M n j (hδ n)) (regionBudget_anti M hfin n)
    (exp_pos (-(population n))) hq' (fun j A hA hx =>
      (mul_le_mul_of_nonneg_right (hq n) measureReal_nonneg).trans
        (hb' S hS hfin n (hδ n) _ (exp_pos _) hone hsmall j A hA hx)) (exp (F*population n)) k
  refine (measureReal_mono ?_).trans (hs.trans (exp_le_exp.mpr (energy_budget_scale hF he)))
  intro ω hw
  have hzero := (regionRecords_mono M S n ω (Nat.le_floor hk)).trans_eq hw.2
  refine ⟨(regionBudget_le M hfin n ω).trans hsize,Nat.cast_lt.mp (hk.trans_lt hw.1),?_⟩
  exact (neg_nonneg.mpr hzero).trans (regionBudget_lower M S n ω (k*l))

/-- Uniformly for deterministic regions of volume at most exp(F N),
survival in the region up to an exponential horizon has negligible cost. -/
theorem firstHitTime_mesh_local (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) {F : ℝ} (hF : 0 < F) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ S : Set (Point d), MeasurableSet S →
      volume S ≠ ⊤ → volume.real S ≤ exp (F*population n) →
      (runLaw M.toSamplerData n).real {ω |
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        ∀ j ≤ ⌊exp (a*population n)⌋₊, ∀ i, live M.toSamplerData n ω j i ∈ S} ≤
          exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨a,ha,h⟩ := firstHitTime_mesh_no_records M hδ hr hρ hF
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with n hn
  intro S hS hfin hsize
  refine (measureReal_mono ?_).trans (hn S hS hfin hsize)
  exact fun ω hw => ⟨hw.1,no_region_records M n ω _ hw.2⟩

end ParticleReview.Shrinking
