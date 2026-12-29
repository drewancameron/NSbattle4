module

public import ParticleBandHighWindow
import all ParticleLateVariation

/-! # Closing the high moment on a common event

A deterministic final truncation works on every stream. Iterate the
half contraction at fixed population before taking any population
limit. No stopped norm is deduced from pointwise-in-time bounds alone. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.High
open ParticleReview.Shrinking.Small (weight_one Region cost_scale lateConstant)
variable {d : ℕ} {M : Model d}

theorem variation {S : RefreshSchedule M} {n j k K : ℕ}
    {E : Set (Noise M.toSamplerData n)} {f : Point d → ℝ} {A B D : ℝ}
    (bf : ∀ x, |f x| ≤ 1) (hjk : j ≤ k) (hk : k ≤ K)
    (h1 : Cap (runLaw M.toSamplerData n) (E.indicator (predictionCost S f n j k)) A)
    (h2 : Cap (runLaw M.toSamplerData n) (E.indicator (predictionCost S f n k K)) B)
    (h3 : Cap (runLaw M.toSamplerData n) (lateNoiseSup S f n j) D) :
    Cap (runLaw M.toSamplerData n) (E.indicator (lateGap S f n j K))
      (D + Real.sqrt (population n) * (A+B) + 2 / Real.sqrt (population n)) := by
  have hN : 0 < population n := by unfold population; positivity
  apply ((h3.add ((h1.add h2).mul (Real.sqrt_nonneg (population n)))).add
    (Cap.const _ (by positivity : 0 ≤ 2 / Real.sqrt (population n)))).upper
  intro ω
  have hn : 0 ≤ lateNoiseSup S f n j ω :=
    (abs_nonneg _).trans (le_lateNoiseSup S bf n j j ω)
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω,indicator_of_mem hω]
    have he : predictionCost S f n j k ω + predictionCost S f n k K ω =
        predictionCost S f n j K ω := Finset.sum_Ico_consecutive _ hjk hk
    rw [he]
    apply ciSup_le
    intro i
    split
    · next hi =>
      rw [gridTotal_late S f n ω hi.1]
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
        (add_le_add (le_lateNoiseSup S bf n j i ω) (prediction_le S ω j hi.2)))
        ((abs_lateWidth_le S bf n ω hi.1).trans ?_))
      exact div_le_div_of_nonneg_right (by linarith [weight_one n j]) (Real.sqrt_nonneg _)
    · have h0 : 0 ≤ predictionCost S f n j K ω :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (eventWeight_succ_pos ..).le (abs_nonneg _)
      positivity
  · rw [indicator_of_notMem hω,indicator_of_notMem hω,indicator_of_notMem hω]
    positivity


variable {S : RefreshSchedule M} {n j k K : ℕ}
    {a η C A B D P Y : ℝ} {E : Set (Noise M.toSamplerData n)}
    {f : Point d → ℝ}

def AllControl (S : RefreshSchedule M) (n : ℕ) (a : ℝ)
    (E : Set (Noise M.toSamplerData n)) (B : ℝ) : Prop :=
  ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ x, a ≤ M.mass x → f x = 0) →
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 12 (runLaw M.toSamplerData n) ∧
      lpNorm U 12 (runLaw M.toSamplerData n) ≤ B ∧ ∀ ω ∈ E, ∀ i,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω

theorem AllControl.weaken (h : AllControl S n a E A) (hab : A ≤ B) : AllControl S n a E B := by
  intro f hf bf hs
  obtain ⟨U,hU,hb,hu⟩ := h hf bf hs
  exact ⟨U,hU,hb.trans hab,hu⟩

private theorem AllControl.control (h : AllControl S n a E A) :
    Control S n a E (A / Real.sqrt (population n)) := by
  intro i f hf bf hs
  obtain ⟨U,hU,hb,hu⟩ := h hf bf hs
  have hR : 0 < Real.sqrt (population n) := by unfold population; positivity
  rw [div_eq_inv_mul]
  apply ((Cap.of_norm hU hb).mul (inv_nonneg.mpr hR.le)).upper
  intro ω
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,le_inv_mul_iff₀ hR]
    exact (hu ω hω i).trans (le_abs_self _)
  · rw [indicator_of_notMem hω]
    positivity

theorem contract (h : TotalControl S n (A / Real.sqrt (population n))) (ha : 0 ≤ A)
    (hη : 0 < η) (hy : 0 ≤ Y)
    (hi : ∀ B : ℝ, 0 ≤ B → Control S n a E (B / Real.sqrt (population n)) →
      AllControl S n a E (Y + B/2)) :
    AllControl S n a E (2*Y + η) := by
  let b := fun i : ℕ => 2*Y + (1/2:ℝ)^i * A
  have hb (i) : 0 ≤ b i := by unfold b; positivity
  have hc (i) : Control S n a E (b i / Real.sqrt (population n)) := by
    induction i with
    | zero =>
      apply control_start
      intro f hf bf k
      apply (h hf bf k).weaken
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simp [b,hy]
    | succ i ih =>
      have he : b (i+1) = Y + b i/2 := by unfold b; rw [pow_succ]; ring
      rw [he]
      exact AllControl.control (hi _ (hb i) ih)
  have ht : Tendsto (fun i : ℕ => (1/2:ℝ)^i * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const A
  obtain ⟨i,hl⟩ := (ht.eventually_lt_const hη).exists
  intro f
  refine AllControl.weaken (hi _ (hb i) (hc i)) ?_
  unfold b
  linarith

theorem assemble (bf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hp : ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 12 (runLaw M.toSamplerData n) ∧
      lpNorm U 12 (runLaw M.toSamplerData n) ≤ P ∧ ∀ ω ∈ E, ∀ i ≤ j,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω)
    (hv : ∀ K ≥ k, Cap (runLaw M.toSamplerData n) (E.indicator (lateGap S f n j K)) B) :
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 12 (runLaw M.toSamplerData n) ∧
      lpNorm U 12 (runLaw M.toSamplerData n) ≤ η + (P + B) ∧ ∀ ω ∈ E, ∀ i,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω := by
  let R := Real.sqrt (population n)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ht : Tendsto (fun K => R * (2*1*remainingWeight n K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*1)).const_mul R
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop k).and (ht.eventually_lt_const hη)).exists
  obtain ⟨U,hU,hb,hu⟩ := hp
  have hU' : Cap (runLaw M.toSamplerData n) U P := ⟨_,hU,hb,fun _ => le_rfl⟩
  obtain ⟨V,hV,hV',hle⟩ := (Cap.const _ hη.le).add (hU'.add (hv K hK))
  refine ⟨V,hV,hV',fun ω hω i => ?_⟩
  let T := gridTotal S f n ω
  let m := ∫ x, f x ∂M.prior
  have htr : R * |T i - T (min i K)| ≤ η := by
    rcases le_total i K with h|h
    · simpa only [min_eq_left h,sub_self,abs_zero,mul_zero] using hη.le
    rw [min_eq_right h]
    exact (mul_le_mul_of_nonneg_left (gridTotal_tail S bf n ω h) hR).trans hsmall.le
  apply le_trans _ (hle ω)
  dsimp only
  rw [indicator_of_mem hω]
  change R * |T i - m| ≤ _
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T (min i K)) _) hR).trans
  rw [mul_add]
  refine add_le_add htr ?_
  rcases le_total (min i K) j with hi|hi
  · apply (hu ω hω _ hi).trans
    exact le_add_of_nonneg_right (Real.iSup_nonneg fun _ => by split <;>
      first | exact le_rfl | exact abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T j) _) hR).trans
  rw [mul_add,add_comm]
  have hg := le_lateGap S bf ω hi (min_le_right i K)
  rw [abs_mul,abs_of_nonneg hR] at hg
  exact add_le_add (hu ω hω j le_rfl) hg

theorem improve_inner (h : Small.Kernel M C)
    (ht : TotalControl (.gaussian M) n (A / Real.sqrt (population n)))
    (hc : Control (.gaussian M) n a E (B / Real.sqrt (population n)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hη : 0 < η) (he : 2*η ≤ r 1) (ha : 0 ≤ a) (haη : a ≤ η^2)
    (hn : 1 / population n ≤ η^2)
    (hj : 2 * remainingWeight n j ≤ r 1) (hj' : remainingWeight n j * C ≤ 1/2)
    (hjk : j ≤ k) (hk : η < remainingWeight n k) (hk' : remainingWeight n (k+1) ≤ η)
    (hE : Region (.gaussian M) n j k a η E)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0)
    (hnoise : Cap (runLaw M.toSamplerData n) (lateNoiseSup (.gaussian M) f n j)
      (D * Real.sqrt (a + 1 / population n))) (K : ℕ) (hK : k+1 ≤ K) :
    Cap (runLaw M.toSamplerData n) (E.indicator (lateGap (.gaussian M) f n j K))
      (lateConstant C A D * η + B/2) := by
  have hn' : 0 < population n := by unfold population; positivity
  have h1 : η ≤ 1 := by linarith [show r 1 ≤ 1 from Real.exp_le_one_iff.mpr (by norm_num)]
  have hm := middle_cost h ht hc (by positivity) (by positivity) hη h1 ha haη hj hk hE hf bf hs
  have hl := tail_cost h ht (by positivity) hη he hk' hE hf bf K
  apply (variation bf (hjk.trans (Nat.le_succ _)) hK hm hl hnoise).weaken
  exact cost_scale (Real.sqrt_pos_of_pos hn') (Real.sq_sqrt hn'.le)
    hA hB h.walk.pos.le hD ha hη h1 haη hn (weight_one n j) hj'

end ParticleReview.Shrinking.High
