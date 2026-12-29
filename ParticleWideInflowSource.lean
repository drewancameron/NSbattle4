module

public import ParticleGrowingLocalSource
import all RefreshDifferenceSource
import WordDifferenceSource

/-! # The nearby source at the next deterministic batch cut

Apply G4.29–30 to the two inflow words at depth one. The radius
compares the random cut directly to the right endpoint, so no bound
on the scaled width enters the estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem source_mul {n : ℕ} (k : Width n) (f : Point d → ℝ) (j : ℕ)
    (ω : Noise M k) (c : ℝ) :
    sourceNumerator S k (fun x => c * f x) j ω = c * sourceNumerator S k f j ω := by
  simp only [sourceNumerator, innovation, prediction, integral_const_mul, mul_add, mul_sub,
    Finset.mul_sum]

/-- A depth-one word at an arbitrary threshold, using the second leaf. -/
def inflowWord (u : Icc (0:ℝ) 1) : WordOrbitIndex 2 1 :=
  ⟨1,[.inflow u],by simp⟩

/-- One small L² envelope covers every pair of nearby cuts, all observations
through time one and every choice of the cuts on each realization. -/
theorem near_inflow_source (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    {F : Fin 2 → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (bF : ∀ i x, |F i x| ≤ 1)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hd : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Z : Noise M (K n) → ℝ, 0 ≤ Z ∧ MemLp Z 2 (runLaw M (K n)) ∧
      lpNorm Z 2 (runLaw M (K n)) < ε ∧
      ∀ (ω : Noise M (K n)) (j : ℕ), time (K n) j ≤ 1 →
        ∀ a b : Icc (0:ℝ) 1, |a.val - b.val| < δ n →
          let X u := sourceNumerator S (K n) (S.wordOrbitTest F (inflowWord u)) j ω /
            sqrt (population n)
          |X a - X b| ≤ 2 * Z ω := by
  let σ := fun n => wordDifferenceRadius M 1 (δ n)
  have hs : Tendsto σ atTop (𝓝 0) := by
    simpa [σ,wordDifferenceRadius] using (tendsto_const_nhds (x := (1:ℝ))).min
      ((hd.const_mul (2^(M.T+1)-1)).sqrt)
  have hψ : Tendsto (fun n => sourcePsi (σ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul] using continuousAt_sourcePsi_zero.tendsto.comp hs
  let B := chainConstant M 1 2 * (2*fullWordEntropyConstant M 2*((1:ℝ)+1)^2)
  have hlim := (hψ.add tendsto_sourceRho).const_mul B
  rw [zero_add,mul_zero] at hlim
  filter_upwards [hp.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    hlim.eventually_lt_const hε] with n hk hn
  obtain ⟨Z,hz,hm,hl,hZ⟩ := halfDifference_source S hF bF hrev zero_le_one (hδ n) 1 0 (K n) hk
  simp only [Nat.cast_one,Nat.cast_zero,zero_add,one_pow,mul_one] at hl
  refine ⟨Z,hz,hm,hl.trans_lt hn,?_⟩
  intro ω j hj a b hab X
  let w : WordDifferenceIndex 2 1 0 (δ n) :=
    ⟨1,[],[(true,a,b)],by simp,by simp,by simpa using hab⟩
  let g u := S.wordOrbitTest F (inflowWord u)
  have he : g a - g b = fun x => 2 * halfDifference S F w x := by
    funext x
    change g a x - g b x = 2 * ((g a x - g b x)/2)
    ring
  obtain ⟨ma,ba⟩ := S.wordOrbitTest_properties hF bF (inflowWord a)
  obtain ⟨mb,bb⟩ := S.wordOrbitTest_properties hF bF (inflowWord b)
  dsimp only [X]
  rw [← sub_div, ← sourceNumerator_sub S (K n) ma mb ba bb, he, source_mul, abs_div,
    abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (sqrt_nonneg _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hZ ω j hj w) zero_le_two

end ParticleReview.Growing.Wide
