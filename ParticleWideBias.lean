module

public import ParticleWidePositive
public import ParticleWideFixedGain
public import ParticleWideScalar

/-! # A persistent bias at one fixed positive time

Both observation times are fixed before taking the population limit.
At least one of them retains a bias along infinitely many rows. Uniform
second moments then rule out every centered weak limit there. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- One mark for the full sequence. Its prior mean may be arbitrarily
small while the lower bound on the absolute scaled bias stays fixed. -/
theorem fixed_bias (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    (hw : ¬ RootBound K) {H : ℝ} (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
      ∃ f : Point d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
        (∫ x, f x ∂M.prior) ≤ δ ∧ ∃ t ∈ Ioc (0:ℝ) H,
          ∃ᶠ n in atTop, η ≤ |∫ ω, polygon S (K n) ω t f ∂runLaw M (K n)| := by
  obtain ⟨h,hh,hhH,b,hb,hpos⟩ := positive_drift S K hp hrev hw hH
  have hh0 := hh.1
  let η := h/32*b
  refine ⟨η,by unfold η; positivity,?_⟩
  intro δ hδ
  obtain ⟨f,hf,hf₀,hf₁,hvol,φ,hφ,hd⟩ := hpos δ hδ
  refine ⟨f,hf,hf₀,hf₁,hvol,?_⟩
  have bf x : |f x| ≤ 1 := (abs_of_nonneg (hf₀ x)).trans_le (hf₁ x)
  let m t (n : ℕ) := ∫ ω, polygon S (K n) ω t f ∂runLaw M (K n)
  have hlarge : ∃ᶠ n in atTop, η ≤ |m h n| ∨ η ≤ |m (h/2) n| := by
    intro he
    obtain ⟨i,hi,hi',hno⟩ := (hd.and (hφ.tendsto_atTop.eventually
      ((fixed_gain S K hp hrev hh hb).and he))).exists
    have hm : h/16*b ≤ m h (φ i) - m (h/2) (φ i) := hi' hf bf hi
    apply hno
    by_cases ht : η ≤ |m h (φ i)|
    · exact Or.inl ht
    right
    have hu := abs_sub (m h (φ i)) (m (h/2) (φ i))
    have hl := hm.trans (le_abs_self _)
    unfold η at ht ⊢
    linarith only [ht,hu,hl]
  rcases frequently_or_distrib.mp hlarge with ht|ht
  · exact ⟨h,⟨hh0,hhH⟩,ht⟩
  · exact ⟨h/2,⟨half_pos hh0,(half_le_self hh0.le).trans hhH⟩,ht⟩

/-- Even a scalar marginal at a fixed time can fail to have a
mean-zero weak limit, whatever the proposed covariance. -/
theorem scalar_failure (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    (hw : ¬ RootBound K) {H : ℝ} (hH : 0 < H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Point d → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∫ x, f x ∂M.prior) ≤ δ ∧ ∃ t ∈ Ioc (0:ℝ) H,
        ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], (∫ x, x ∂Q) = 0 →
          ¬ TendstoInDistribution (fun n ω => polygon S (K n) ω t f)
            atTop id (fun n => runLaw M (K n)) Q := by
  obtain ⟨η,hη,h⟩ := fixed_bias S K hp hrev hw hH
  obtain ⟨f,hf,hf₀,hf₁,hvol,t,ht,ht'⟩ := h δ hδ
  refine ⟨f,hf,hf₀,hf₁,hvol,t,ht,?_⟩
  intro Q hP hzero hQ
  have bf x : |f x| ≤ 1 := (abs_of_nonneg (hf₀ x)).trans_le (hf₁ x)
  have hl := polygon_mean_limit S K hp hrev ht.1.le hf bf hQ
  rw [hzero] at hl
  have hlim := hl.abs
  rw [abs_zero] at hlim
  exact ht' ((hlim.eventually_lt_const hη).mono fun _ hi => not_le.mpr hi)

end ParticleReview.Growing.Wide
