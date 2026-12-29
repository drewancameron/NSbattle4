module

public import ParticleLateCriticalScale
public import ParticleLateCriticalVariation

/-! # Closing the small-cut estimate on one common event

A full-run L² bound on the event follows from the fixed prefix and
the two later windows. Iterate the factor one half on each row. At
each step the input involves only deterministic event indices and
the output controls all of them on the same stream.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n j k K : ℕ}
    {a η C A B D P Y : ℝ} {E : Set (Noise M.toSamplerData n)}
    {f : Point d → ℝ}

def AllControl (S : RefreshSchedule M) (n : ℕ) (a : ℝ)
    (E : Set (Noise M.toSamplerData n)) (B : ℝ) : Prop :=
  ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ x, a ≤ M.mass x → f x = 0) →
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ B ∧ ∀ ω ∈ E, ∀ i,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω

theorem AllControl.weaken (h : AllControl S n a E A) (hab : A ≤ B) : AllControl S n a E B := by
  intro f hf bf hs
  obtain ⟨U,hU,hb,hu⟩ := h hf bf hs
  exact ⟨U,hU,hb.trans hab,hu⟩

private theorem AllControl.control (h : AllControl S n a E A) :
    Control S n a E (A / Real.sqrt (population n)) := by
  intro f hf bf hs i
  obtain ⟨U,hU,hb,hu⟩ := h hf bf hs
  have hR : 0 < Real.sqrt (population n) := by unfold population; positivity
  rw [div_eq_inv_mul]
  apply ((L2Cap.of_norm hU hb).mul (inv_nonneg.mpr hR.le)).upper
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
      intro f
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
    (hp : ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ P ∧ ∀ ω, ∀ i ≤ j,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω)
    (hv : ∀ K ≥ k, L2Cap (runLaw M.toSamplerData n) (E.indicator (lateGap S f n j K)) B) :
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
      lpNorm U 2 (runLaw M.toSamplerData n) ≤ η + (P + B) ∧ ∀ ω ∈ E, ∀ i,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω := by
  let R := Real.sqrt (population n)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ht : Tendsto (fun K => R * (2*1*remainingWeight n K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*1)).const_mul R
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop k).and (ht.eventually_lt_const hη)).exists
  obtain ⟨U,hU,hb,hu⟩ := hp
  have hU' : L2Cap (runLaw M.toSamplerData n) U P := ⟨_,hU,hb,fun _ => le_rfl⟩
  obtain ⟨V,hV,hV',hle⟩ := (L2Cap.const _ hη.le).add (hU'.add (hv K hK))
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
  · apply (hu ω _ hi).trans
    exact le_add_of_nonneg_right (Real.iSup_nonneg fun _ => by split <;>
      first | exact le_rfl | exact abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T j) _) hR).trans
  rw [mul_add,add_comm]
  have hg := le_lateGap S bf ω hi (min_le_right i K)
  rw [abs_mul,abs_of_nonneg hR] at hg
  exact add_le_add (hu ω j le_rfl) hg

theorem Kernel.improve (h : Kernel M C)
    (ht : TotalControl (.gaussian M) n (A / Real.sqrt (population n)))
    (hc : Control (.gaussian M) n a E (B / Real.sqrt (population n)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hη : 0 < η) (he : 2*η ≤ r 1) (ha : 0 ≤ a) (haη : a ≤ η^2)
    (hn : 1 / population n ≤ η^2)
    (hj : 2 * remainingWeight n j ≤ r 1) (hj' : remainingWeight n j * C ≤ 1/2)
    (hjk : j ≤ k) (hk : η < remainingWeight n k) (hk' : remainingWeight n (k+1) ≤ η)
    (hE : Region (.gaussian M) n j k a η E)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hs : ∀ x, a ≤ M.mass x → f x = 0)
    (hnoise : L2Cap (runLaw M.toSamplerData n) (lateNoiseSup (.gaussian M) f n j)
      (D * Real.sqrt (a + 1 / population n))) (K : ℕ) (hK : k+1 ≤ K) :
    L2Cap (runLaw M.toSamplerData n) (E.indicator (lateGap (.gaussian M) f n j K))
      (lateConstant C A D * η + B/2) := by
  have hn' : 0 < population n := by unfold population; positivity
  have h1 : η ≤ 1 := by linarith [show r 1 ≤ 1 from Real.exp_le_one_iff.mpr (by norm_num)]
  have hm := h.middle_cost ht hc (by positivity) (by positivity) hη h1 ha haη hj hk hE hf bf hs
  have hl := h.tail_cost ht (by positivity) hη he hk' hE hf bf K
  apply (variation bf (hjk.trans (Nat.le_succ _)) hK hm hl hnoise).weaken
  exact cost_scale (Real.sqrt_pos_of_pos hn') (Real.sq_sqrt hn'.le)
    hA hB h.walk.pos.le hD ha hη h1 haη hn (weight_one n j) hj'

end ParticleReview.Shrinking.Small
