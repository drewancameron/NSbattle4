module

public import ParticleTimeTravelExceptionalHold

/-! # At most T further exceptional births

At each stage the entire starting event is divided at its current
history. Either a low-improvement best site is already present, or
one forced record reduces the remaining depth by one. The two possible
initial reasons for exceptionality are handled by the same estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking

private theorem travel_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q h : ℝ} {A S : Set Ω} (hp : p ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q)
    (h₁ : q * P.real (A ∩ S) ≤ h) (h₂ : q * (p * P.real (A \ S)) ≤ h) :
    (p/2)*q * P.real A ≤ h := by
  have he : A ⊆ (A ∩ S) ∪ (A \ S) := by
    intro ω hw
    by_cases hs : ω ∈ S
    · exact Or.inl ⟨hw,hs⟩
    exact Or.inr ⟨hw,hs⟩
  have hle := (measureReal_mono (μ := P) he).trans (measureReal_union_le ..)
  have h₀ : p*q*P.real (A ∩ S) ≤ h := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hq measureReal_nonneg) hp.2).trans h₁
  linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg hp.1 hq),h₀,h₂]

variable {d : ℕ} (M : Model d) {n j : ℕ} {α η p q δ : ℝ}

private theorem travel_weak_stop {m : ℕ} (h : TravelForced M η p) (he : η ≤ α)
    (hp : p/(n+1:ℝ) ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q)
    (hstop : ∀ (j : ℕ) (A : Set (Noise M.toSamplerData n)),
      MeasurableSet[completedFiltration M.toSamplerData n j] A → A ⊆ timeTravelLow M α n j →
      q * (runLaw M.toSamplerData n).real A ≤ (runLaw M.toSamplerData n).real
        (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+m}))
    (i : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hweak : A ⊆ timeTravelWeak M α i n j) :
    (p/(n+1:ℝ)/2)^i * q * (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+i+m}) := by
  let P := runLaw M.toSamplerData n
  induction i generalizing A j with
  | zero =>
    have hempty : A = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hw => ?_
      obtain ⟨a,_,ha⟩ := hweak hw
      exact ha (mem_univ _)
    simp [hempty]
  | succ i ih =>
    let S := timeTravelLow M α n j
    let U := A \ S
    let B := U ∩ timeTravelWeak M α i n (j+1)
    have hS := measurable_timeTravelLow M α n j
    have hU : MeasurableSet[completedFiltration M.toSamplerData n j] U := hA.diff hS
    have hB : MeasurableSet[completedFiltration M.toSamplerData n (j+1)] B :=
      ((completedFiltration M.toSamplerData n).mono (Nat.le_succ j) _ hU).inter
        (measurable_timeTravelWeak M α i n (j+1))
    have hi : 0 ≤ (p/(n+1:ℝ)/2)^i := pow_nonneg (div_nonneg hp.1 (by norm_num)) i
    rw [pow_succ',mul_assoc _ _ q]
    refine travel_branch P (S := S) hp (mul_nonneg hi hq) ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hq
        (pow_le_one₀ (div_nonneg hp.1 (by norm_num)) (by linarith only [hp.2]) : (p/(n+1:ℝ)/2)^i ≤ 1))
        measureReal_nonneg).trans ((hstop j _ (hA.inter hS) inter_subset_right).trans
          (measureReal_mono ?_))
      exact fun _ hw => ⟨hw.1.1,Nat.le_trans hw.2 (by omega)⟩
    have hb : p/(n+1:ℝ) * P.real U ≤ P.real B :=
      time_travel_weak_birth M h he hU (fun _ hw => ⟨hweak hw.1,hw.2⟩)
    refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hi hq)).trans
      ((ih B hB inter_subset_right).trans (measureReal_mono ?_))
    exact fun _ hw => ⟨hw.1.1.1,Nat.le_trans hw.2 (by omega)⟩

/-- An explicit finite-population lower bound for reaching the hit from
either part of the exceptional event. -/
theorem time_travel_exceptional_steps {D : ℝ} (hreset : EnergyReset M D)
    (h : TravelForced M η p) (he : η ≤ α) (hp : p/(n+1:ℝ) ∈ Icc (0:ℝ) 1)
    (hα : 2*α ≤ 1) (hδ : 0 < δ)
    (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hex : A ⊆ timeTravelExceptional M α η n j) :
    (p/(n+1:ℝ)/2)^(M.T+1) * (((1-2*α)^M.T)^(holdLength n δ) * (2*exp (-D*population n))) *
      (runLaw M.toSamplerData n).real A ≤
      (runLaw M.toSamplerData n).real (A ∩ {ω | stopIndex M.toSamplerData n ω δ ≤
        j+(M.T+1)+(n+2+(n+2)+holdLength n δ)}) := by
  let P := runLaw M.toSamplerData n
  let S := timeTravelWeak M α M.T n j
  let U := A \ S
  let B := U ∩ timeTravelWeak M α M.T n (j+1)
  let m := n+2+(n+2)+holdLength n δ
  let q := ((1-2*α)^M.T)^(holdLength n δ) * (2*exp (-D*population n))
  have hq : 0 ≤ q := by have := sub_nonneg.mpr hα; unfold q; positivity
  have hstop (j : ℕ) (V : Set (Noise M.toSamplerData n))
      (hm : MeasurableSet[completedFiltration M.toSamplerData n j] V)
      (hl : V ⊆ timeTravelLow M α n j) :
      q * P.real V ≤ P.real (V ∩ {ω | stopIndex M.toSamplerData n ω δ ≤ j+m}) := by
    unfold m
    rw [← Nat.add_assoc]
    exact time_travel_low_stop M hreset hα hδ hm hl
  have hweak (j : ℕ) := travel_weak_stop M (j := j) h he hp hq hstop M.T
  have hS := measurable_timeTravelWeak M α M.T n j
  have hU : MeasurableSet[completedFiltration M.toSamplerData n j] U := hA.diff hS
  have hB : MeasurableSet[completedFiltration M.toSamplerData n (j+1)] B :=
    ((completedFiltration M.toSamplerData n).mono (Nat.le_succ j) _ hU).inter
      (measurable_timeTravelWeak M α M.T n (j+1))
  have hi : 0 ≤ (p/(n+1:ℝ)/2)^M.T * q := mul_nonneg (pow_nonneg (div_nonneg hp.1 (by norm_num)) _) hq
  rw [pow_succ',mul_assoc _ _ q]
  refine travel_branch P (S := S) hp hi ?_ ?_
  · refine (hweak j _ (hA.inter hS) inter_subset_right).trans (measureReal_mono ?_)
    exact fun _ hw => ⟨hw.1.1,Nat.le_trans hw.2 (by unfold m; omega)⟩
  have hb : p/(n+1:ℝ) * P.real U ≤ P.real B :=
    time_travel_possible_birth M h hU (fun _ hw => (hex hw.1).resolve_left hw.2)
  refine (mul_le_mul_of_nonneg_left hb hi).trans
    ((hweak (j+1) B hB inter_subset_right).trans (measureReal_mono ?_))
  exact fun _ hw => ⟨hw.1.1.1,Nat.le_trans hw.2 (by unfold m; omega)⟩

end ParticleReview.Shrinking
