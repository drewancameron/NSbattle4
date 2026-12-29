module

public import ParticleTimeTravelPath
public import ParticleTimeSeparationPrefix

/-! # Passing from two prefix bounds to total separation

Use the travel estimate for the current and preceding epoch. The
one-point shift in the separation sum costs one extra epoch, charged to
the additive allowance. We use one extra epoch of the travel estimate
to avoid a boundary exception for the final point.
-/

@[expose] public section
noncomputable section
open Finset NestedSampling Real
namespace ParticleReview.Shrinking
variable {d m n l : ℕ} {G D : ℕ → ℝ} {R u h J L Q : ℝ}

theorem timeTravelPrepend_sum (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k+1), timeTravelPrepend 0 f i = ∑ i ∈ range k, f i := by
  rw [sum_range_succ']
  simp only [timeTravelPrepend,add_zero]

theorem timeTravelGap_sum (u : ℝ) (G : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k+1), timeTravelGap u G i = u * ∑ i ∈ range k, G i := by
  rw [timeTravelGap,timeTravelPrepend_sum,mul_sum]

/-- The additive allowance for all prefixes in the separation lemma. -/
def timeTravelSlack (R h J : ℝ) := 8*R*(1+J)+2*h

theorem time_travel_budget (hr : 0 ≤ R) (hh : 0 ≤ h) (hj : 0 ≤ J)
    (hl : 8*R ≤ L*u) (hg : ∀ i < m, 0 ≤ G i)
    (hc : ∀ j ≤ m, 3/4 * (j:ℝ) - J ≤ ∑ i ∈ range j, G i)
    (ht : ∀ j ≤ m+1, (∑ i ∈ range j, D i) ≤ R*j + h) :
    ∀ j ≤ m+1, (∑ i ∈ range j, timeTravelCost R D i) ≤
      timeTravelSlack R h J + L * ∑ i ∈ range j, timeTravelGap u G i := by
  rintro (_|k) hk
  · simp only [range_zero,sum_empty,mul_zero,add_zero]
    unfold timeTravelSlack
    positivity
  have hk' : k ≤ m := by omega
  have h0 : 0 ≤ ∑ i ∈ range k, G i :=
    sum_nonneg fun i hi => hg i ((mem_range.mp hi).trans_le hk')
  simp only [timeTravelCost,sum_add_distrib,timeTravelPrepend_sum,sum_const,
    card_range,nsmul_eq_mul,timeTravelGap_sum,timeTravelSlack]
  have h1 := ht (k+1) hk
  rw [Nat.cast_add,Nat.cast_one] at h1 ⊢
  linarith only [ht k (by omega),h1,hr,mul_le_mul_of_nonneg_left (hc k hk') hr,
    mul_le_mul_of_nonneg_right hl h0]

/-- A simultaneous upper bound for the number of good epochs times
the separation width. It only uses the aggregate estimate in the unit ball. -/
theorem time_travel_total (M : Model d) (ω : Noise M.toSamplerData n)
    {z : Point d} (hz : M.V z = 0)
    (hr : 0 ≤ R) (hu : 0 < u) (hh : 0 ≤ h) (hj : 0 ≤ J)
    (hl : 8*R ≤ L*u) (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (ha : TimeSeparationAggregate d (2*L+2) Q)
    (hg : ∀ i < m, 0 ≤ G i) (hd : ∀ i ≤ m, 0 ≤ D i)
    (hs : ∀ i < m, TimeTravelStep M ω l i R u (G i) (D i))
    (hc : ∀ j ≤ m, 3/4 * (j:ℝ) - J ≤ ∑ i ∈ range j, G i)
    (ht : ∀ j ≤ m+1, (∑ i ∈ range j, D i) ≤ R*j + h) :
    u * (∑ i ∈ range m, G i) ≤
      (1 + timeTravelSlack R h J + (timeEnergyMax M (fun y => ‖y‖) n ω 0 + ‖z‖)) *
        exp ((L+2)*Q) := by
  obtain ⟨x,hx,hsep,hstep⟩ := time_travel_path M ω hz hr hu hs
  have hp := time_travel_budget hr hh hj hl hg hc ht
  have hgap : ∀ i < m+1, 0 ≤ timeTravelGap u G i := by
    rintro (_|i) hi
    · exact le_rfl
    exact mul_nonneg hu.le (hg i (by omega))
  have hcost : ∀ i < m+1, 0 ≤ timeTravelCost R D i := by
    intro i hi
    have h1 := hd i (by omega)
    have h2 : 0 ≤ timeTravelPrepend 0 D i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact hd i (by omega)
    unfold timeTravelCost
    positivity
  have hsl : 0 ≤ timeTravelSlack R h J := by unfold timeTravelSlack; positivity
  have hres := time_separation_prefix hL hsl hQ ha hsep hgap hcost hstep hp
  rw [timeTravelGap_sum] at hres
  exact hres.trans (mul_le_mul_of_nonneg_right (by gcongr) (exp_pos _).le)

end ParticleReview.Shrinking
