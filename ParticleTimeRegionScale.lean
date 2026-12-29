module

public import ParticleTimeVolumeScale
import all ParticleTimeVolumeScale

/-! # Counting likelihood records outside a prescribed region

Suppose a decreasing process starts below half the budget and ends
above minus half the budget whenever there have been few records. Shift
it by half the budget and use the survival bound with a lower endpoint.
The probability estimate is uniform over regions on all sufficiently large rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

theorem time_region_rows (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (V R : Set (Point d) → ∀ n, Noise M.toSamplerData n → ℕ → ℝ)
    (hm : ∀ {S}, MeasurableSet S → ∀ n j, Measurable[completedFiltration M.toSamplerData n j]
      (fun ω => V S n ω j))
    (ha : ∀ {S}, volume S ≠ ⊤ → ∀ n ω, Antitone (V S n ω))
    (hu : ∀ {S}, volume S ≠ ⊤ → ∀ n ω, V S n ω 0 ≤ volume.real S)
    (hl : ∀ S n ω j, -R S n ω j ≤ V S n ω j)
    (hmr : ∀ S n ω, Monotone (R S n ω))
    (h : ∃ b ∈ Ioc (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Point d),
      MeasurableSet S → volume S ≠ ⊤ → ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ (u : ℝ), 0 < u → u ≤ 1 → (holdLength n δ:ℝ) * (C * u) ≤ 1/2 →
      ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A →
      (∀ ω ∈ A, j < stopIndex M.toSamplerData n ω δ) →
      let l := n+2+(n+2)+holdLength n δ+1
      ((((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 / (2 * population n)) *
        (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
          (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+l ∨ V S n ω (j+l) ≤ V S n ω j - u})) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ S : Set (Point d), MeasurableSet S →
      volume S ≠ ⊤ → volume.real S ≤ exp (population n)/2 →
      (runLaw M.toSamplerData n).real {ω |
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        R S n ω ⌊exp (a*population n)⌋₊ ≤ exp (population n)/2} ≤
          exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨b,hb,C,hC,hb'⟩ := h
  obtain ⟨D,hD,hq⟩ := volume_factorial hb
  refine ⟨D+6,by positivity,?_⟩
  filter_upwards [volume_rows D hD hC (m := fun n => holdLength n (δ n))
    (holdLength_bound hδ (mesh_hold_scale hδ hr hρ))] with n hn
  intro S hS hfin hsize
  obtain ⟨hsmall,k,hk,he⟩ := hn
  let l := n+2+(n+2)+holdLength n (δ n)+1
  let F := completedFiltration M.toSamplerData n
  let W (ω : Noise M.toSamplerData n) (j : ℕ) := V S n ω j + exp (population n)/2
  have hq' : exp (-D*population n) ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le)
      (by unfold population; positivity))⟩
  have hone : exp (-(population n)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold population; positivity))
  have hs := time_region_survival (runLaw M.toSamplerData n) (F := fun j => F j)
    (V := W) (X := fun ω => stopIndex M.toSamplerData n ω (δ n)) (l := l)
    (fun _ _ h => F.mono h) (fun j => F.le j) (fun j => (hm hS n j).add_const _)
    (fun j => time_hold_survival_measurable M n j (hδ n))
    (fun ω _ _ h => add_le_add_left (ha hfin n ω h) _) (exp_pos (-(population n))) hq'
    (fun j A hA hx => ((mul_le_mul_of_nonneg_right (hq n) measureReal_nonneg).trans
        (hb' S hS hfin n (hδ n) _ (exp_pos _) hone hsmall j A hA hx)).trans
      (measureReal_mono (fun ω hw => ⟨hw.1,
        hw.2.imp_right fun hh => by unfold W; linarith only [hh]⟩))) (exp (population n)) k
  refine (measureReal_mono ?_).trans (hs.trans (exp_le_exp.mpr he))
  intro ω hw
  refine ⟨?_,Nat.cast_lt.mp (hk.trans_lt hw.1),?_⟩
  · unfold W
    linarith only [hu hfin n ω,hsize]
  · have hle := (hmr S n ω (Nat.le_floor hk)).trans hw.2
    unfold W
    linarith only [hle,hl S n ω (k*l)]

end ParticleReview.Shrinking
