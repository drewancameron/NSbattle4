module

public import ParticleSectionInnovation
public import ParticleSectionWindowMax

/-! # Replacing a deterministic endpoint by a consistent index

Consistency places both endpoints in one short deterministic window.
The row maximum is taken before evaluating the index, so the index need
not be a stopping time. The event bounds also apply to outer measures.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Topology Set
namespace ParticleReview.Growing
open Pool

private theorem window_bound {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (Y : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable[F (j+1)] (Y j)) (hb : ∀ j ω, |Y j ω| ≤ 2)
    (hc : ∀ j, μ[Y j | F j] =ᵐ[μ] 0)
    (J : Ω → ℕ) (n : ℕ) {H ε δ : ℝ} (hH : 0 ≤ H) (hε : 0 < ε)
    (hδ : 0 < δ) (hN : 1 ≤ population n * δ) :
    μ.real {ω | ε ≤ |(∑ j ∈ Finset.range (J ω), Y j ω) / Real.sqrt (population n) -
      (∑ j ∈ Finset.range (NestedSampling.completed n H), Y j ω) / Real.sqrt (population n)|} ≤
      μ.real {ω | δ ≤ |(J ω:ℝ) / population n - H|} + 192 * δ / ε^2 := by
  let l := NestedSampling.completed n (H-δ)
  let r := NestedSampling.completed n (H+δ)
  let k := NestedSampling.completed n H
  have hn : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hn
  have hl : l ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hr : k ≤ r := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hw : ((r-l : ℕ) : ℝ) ≤ 3 * population n * δ := by
    rw [Nat.cast_sub (hl.trans hr)]
    have h₁ : (r:ℝ) ≤ population n * (H+δ) := Nat.floor_le (by positivity)
    have h₂ : population n * (H-δ) < (l:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨M,hM,h₂,hmax⟩ := window_maximal μ F Y hm hb hc l r
  let b := ε * Real.sqrt (population n) / 2
  have htail : μ.real {ω | b^2 ≤ M ω ^ 2} ≤ 192 * δ / ε^2 := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω => sq_nonneg (M ω)) hM.integrable_sq (b^2)
    rw [← mul_le_mul_iff_right₀ (show 0 < b^2 by unfold b; positivity)]
    refine (h.trans h₂).trans ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_)
    unfold b
    rw [div_pow,mul_pow,Real.sq_sqrt hn.le]
    field_simp
    ring
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add le_rfl htail))
  intro ω h
  by_cases ha : δ ≤ |(J ω:ℝ) / population n - H|
  · exact Or.inl ha
  right
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (lt_of_not_ge ha)
  have hjl : l ≤ J ω := by
    have hle : population n * (H-δ) ≤ (J ω:ℝ) := (le_div_iff₀' hn).mp (by linarith)
    simpa [l,NestedSampling.completed] using Nat.floor_mono hle
  have hjr : J ω ≤ r := Nat.le_floor ((div_le_iff₀' hn).mp (by linarith))
  let S (i : ℕ) := ∑ j ∈ Finset.range i, Y j ω
  change ε ≤ |S (J ω) / Real.sqrt (population n) - S k / Real.sqrt (population n)| at h
  rw [← sub_div,abs_div,abs_of_pos hs,le_div_iff₀ hs] at h
  have hd : |S (J ω) - S k| ≤ M ω + M ω :=
    (abs_sub_le _ (S l) _).trans (add_le_add (hmax ω _ hjl hjr)
      ((abs_sub_comm _ _).trans_le (hmax ω _ hl hr)))
  exact pow_le_pow_left₀ (show 0 ≤ b by unfold b; positivity)
    (show b ≤ M ω by unfold b; linarith) 2

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) (μ : Measure Ω) [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

theorem section_window (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hH : 0 ≤ H) (a : ℕ → ℕ → X → ℝ)
    (ha : ∀ n j, Measurable (a n j)) (ba : ∀ n j x, |a n j x| ≤ 1)
    (J : ∀ n, DirectNoise X Ω n → ℕ)
    (hJ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (directLaw π μ n).real
      {ζ | δ ≤ |(J n ζ:ℝ) / population n - H|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |(∑ j ∈ Finset.range (J n ζ), sectionInnovation μ z F (a n j) j ζ) /
        Real.sqrt (population n) -
        (∑ j ∈ Finset.range (NestedSampling.completed n H), sectionInnovation μ z F (a n j) j ζ) /
          Real.sqrt (population n)|}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ => hx.trans_le measureReal_nonneg,
    fun c hc => ?_⟩
  let δ := c * ε^2 / 384
  have hd : 0 < δ := by unfold δ; positivity
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(hJ δ hd).eventually (gt_mem_nhds (half_pos hc)),
    ht.eventually (eventually_ge_atTop (1/δ))] with n h hN
  have htail : 192 * δ / ε^2 = c/2 := by unfold δ; field_simp; ring
  refine (window_bound (directLaw π μ n) (sectionFiltration X Ω n)
    (fun j => sectionInnovation μ z F (a n j) j)
    (fun j => measurable_sectionInnovation μ hz hF (ha n j) n j)
    (fun j ζ => by simpa using abs_sectionInnovation_le μ z F (ba n j) j ζ)
    (fun j => condExp_sectionInnovation π μ hz hF (ha n j) (ba n j) n j)
    (J n) n hH hε hd ((div_le_iff₀ hd).mp hN)).trans_lt ?_
  rw [htail]
  exact (add_lt_add_left h (c/2)).trans_eq (add_halves c)

end ParticleReview.Growing
