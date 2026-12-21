module

public import ParticleG3Modulus
import all ParticleFamilyUniform

/-! # G3. Uniform convergence of a mixed Gram entry

The G1 family moment bounds apply to either observed score. First use
the fixed-pair law and the third moment to obtain row L² convergence.
The observed time modulus then passes to the target and a deterministic
finite grid controls the two-time supremum on the same run.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t s u H C D : ℝ} {X Y : G3Array M} {K : ℝ → ℝ → ℝ}

private def g3Err (X Y : G3Array M) (K : ℝ → ℝ → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t u : ℝ) := g3Gram X Y n ω t u - K t u

private theorem g3Err_comm (X Y : G3Array M) (K : ℝ → ℝ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    g3Err X Y K n ω t u = g3Err Y X (fun u t => K t u) n ω u t :=
  congrArg (· - K t u) (g3Gram_comm X Y n ω t u)

section
variable (hx : G3Observed S H X C) (hy : G3Observed S H Y D) (h : G3PairLLN H X Y K)
    (ht : t ∈ Icc 0 H) (hu : u ∈ Icc 0 H)
include hx hy h ht hu

theorem g3Gram_limit :
    Tendsto (fun n => ∫ ω, |g3Gram X Y n ω t u - K t u| ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  (h ht hu).tendsto fun n =>
    (integrable_g3Gram hx hy (ht.1.trans ht.2) n ht.2 hu.2).sub (integrable_const _)

theorem g3GramTarget_bound :
    |K t u| ≤ C*D * Real.exp (2*H*(2^(2:ℕ)-1)) := by
  have hC := hx.pos
  have hD := hy.pos
  have hH := ht.1.trans ht.2
  apply ge_of_tendsto (show Tendsto (fun n => (∫ ω, |g3Err X Y K n ω t u| ∂runLaw M.toSamplerData n) +
      C*D * Real.exp (2*H*(2^(2:ℕ)-1))) atTop (𝓝 (C*D * Real.exp (2*H*(2^(2:ℕ)-1)))) from
    by simpa [g3Err] using (g3Gram_limit S hx hy h ht hu).add_const (C*D * Real.exp (2*H*(2^(2:ℕ)-1))))
  refine Eventually.of_forall fun n => ?_
  let μ := runLaw M.toSamplerData n
  let A := familyEnvelope S H 2 n
  have hi : Integrable A μ := (familyRecordCount_average_moments S hH 2 n).1
  have he : Integrable (fun ω => |g3Err X Y K n ω t u|) μ :=
    ((integrable_g3Gram hx hy (ht.1.trans ht.2) n ht.2 hu.2).sub (integrable_const _)).abs
  have hd (ω) : |K t u| ≤ |g3Err X Y K n ω t u| + (C*D)*A ω := by
    unfold g3Err
    rw [abs_sub_comm]
    have htr := abs_sub_le (K t u) (g3Gram X Y n ω t u) 0
    simp only [sub_zero] at htr
    exact htr.trans (add_le_add le_rfl (g3Gram_bound hx hy n ω ht.2 hu.2))
  have hi' := integral_mono (μ := μ) (integrable_const _) (he.add (hi.const_mul _)) hd
  rw [integral_const, probReal_univ, one_smul,integral_add' he (hi.const_mul _),integral_const_mul] at hi'
  exact hi'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (familyRecordCount_average_moments S hH 2 n).2 (by positivity)))

private theorem g3Err_bound (n : ℕ) (ω : Noise M.toSamplerData n) :
    |g3Err X Y K n ω t u| ≤
      (C*D + C*D * Real.exp (2*H*(2^(2:ℕ)-1))) * familyEnvelope S H 2 n ω := by
  have hC := hx.pos
  have hD := hy.pos
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add (g3Gram_bound hx hy n ω ht.2 hu.2)
    ((g3GramTarget_bound S hx hy h ht hu).trans
      (le_mul_of_one_le_right (by positivity) (envelope_one S H n ω))))

private theorem g3Err_integrable (n : ℕ) :
    Integrable (fun ω => g3Err X Y K n ω t u ^ 2) (runLaw M.toSamplerData n) := by
  have hC := hx.pos
  have hD := hy.pos
  simpa only [sq_abs,g3Err] using (envelope_pow S (ht.1.trans ht.2) 2 n
    ((measurable_g3Gram hx hy n ht.2 hu.2).sub_const _) (by positivity)
    (g3Err_bound S hx hy h ht hu n)).1

private theorem g3Err_limit :
    Tendsto (fun n => ∫ ω, g3Err X Y K n ω t u ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hC := hx.pos
  have hD := hy.pos
  let A₀ := C*D + C*D * Real.exp (2*H*(2^(2:ℕ)-1))
  let L := A₀^3 * Real.exp (2*H*(2^(2*3:ℕ)-1))
  have hL : 0 ≤ L := by unfold L A₀; positivity
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε hε
  let R := (L+1)/(ε/2)
  have hR : 0 < R := by unfold R; positivity
  have hr : L/R < ε/2 := by
    rw [div_lt_iff₀ hR]
    unfold R
    rw [mul_div_cancel₀ _ (half_pos hε).ne']
    linarith
  have hl := ((g3Gram_limit S hx hy h ht hu).const_mul R).add_const (L/R)
  filter_upwards [hl.eventually_lt_const (show R*0+L/R < ε by linarith)] with n hn
  let E := fun ω => g3Err X Y K n ω t u
  let μ := runLaw M.toSamplerData n
  have hi : Integrable (fun ω => |E ω|) μ :=
    ((integrable_g3Gram hx hy (ht.1.trans ht.2) n ht.2 hu.2).sub (integrable_const _)).abs
  have h₃ : Integrable (fun ω => |E ω|^3) μ ∧ (∫ ω, |E ω|^3 ∂μ) ≤ L :=
    envelope_pow S (ht.1.trans ht.2) 3 n ((measurable_g3Gram hx hy n ht.2 hu.2).sub_const _)
      (by unfold A₀; positivity) (g3Err_bound S hx hy h ht hu n)
  have hd (ω) : E ω ^ 2 ≤ R*|E ω| + |E ω|^3/R := by
    rw [← sq_abs]
    rcases le_total |E ω| R with h'|h'
    · exact (show |E ω|^2 ≤ R*|E ω| by rw [sq]; gcongr).trans
        (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ hR, pow_succ _ 2]
      gcongr
  refine lt_of_le_of_lt ?_ hn
  apply (integral_mono (g3Err_integrable S hx hy h ht hu n)
    ((hi.const_mul _).add (h₃.1.div_const _)) hd).trans
  rw [integral_add' (hi.const_mul _) (h₃.1.div_const _), integral_const_mul, integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h₃.2 hR.le)
end

section
variable (hx : G3Observed S H X C) (hy : G3Observed S H Y D) (h : G3PairLLN H X Y K)
include hx hy h

theorem g3GramTarget_modulus
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hu : u ∈ Icc 0 H) :
    (K t u - K s u)^2 ≤
      12*(C*D)^2*|t-s| *Real.exp (2*H*(2^(3:ℕ)-1)) := by
  have hH := ht.1.trans ht.2
  let c n := 4*(C*D)^2*(|t-s|+1/population n)
  let T n := (∫ ω, g3Err X Y K n ω t u ^ 2 ∂runLaw M.toSamplerData n)
  let U n := (∫ ω, g3Err X Y K n ω s u ^ 2 ∂runLaw M.toSamplerData n)
  have hl : Tendsto (fun n => 3*(T n + c n*cubeBound H + U n)) atTop
      (𝓝 (12*(C*D)^2*|t-s| *Real.exp (2*H*(2^(3:ℕ)-1)))) := by
    have hlim := (((g3Err_limit S hx hy h ht hu).add
      (((mesh_limit.const_add |t-s|).const_mul (4*(C*D)^2)).mul_const (cubeBound H))).add
      (g3Err_limit S hx hy h hs hu)).const_mul 3
    convert hlim using 2
    unfold cubeBound
    ring
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  let μ := runLaw M.toSamplerData n
  let A := familyEnvelope S H 3 n
  have hi := g3Err_integrable S hx hy h ht hu n
  have hj := g3Err_integrable S hx hy h hs hu n
  have hA : Integrable A μ ∧ (∫ ω, A ω ∂μ) ≤ cubeBound H := familyRecordCount_average_moments S hH 3 n
  have hc : 0 ≤ c n := by dsimp [c,population]; positivity
  have hbd (ω : Noise M.toSamplerData n) :
      (K t u - K s u)^2 ≤
        3*(g3Err X Y K n ω t u ^ 2 + c n*A ω + g3Err X Y K n ω s u ^ 2) := by
    have he : K t u - K s u =
        -g3Err X Y K n ω t u + (g3Gram X Y n ω t u - g3Gram X Y n ω s u) +
        g3Err X Y K n ω s u := by unfold g3Err; ring
    rw [he]
    apply (three_sq _ _ _).trans
    rw [neg_sq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (g3Gram_modulus hx hy n ω ht hs hu.2)) le_rfl)
      (by norm_num)
  have hb := integral_mono (μ := μ) (integrable_const _)
    (((hi.add (hA.1.const_mul (c n))).add hj).const_mul 3) hbd
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add' (hi.add (hA.1.const_mul (c n))) hj,integral_add' hi (hA.1.const_mul _),integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA.2 hc)) le_rfl) (by norm_num))

theorem continuousOn_g3GramTarget (hu : u ∈ Icc 0 H) :
    ContinuousOn (fun t => K t u) (Icc 0 H) := by
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let A₀ := 12*(C*D)^2*cubeBound H
  have hK : 0 ≤ A₀ := by unfold A₀ cubeBound; positivity
  refine ⟨ε^2/(A₀+1),by positivity,?_⟩
  intro t ht hts
  rw [Real.dist_eq] at hts ⊢
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  apply (g3GramTarget_modulus S hx hy h ht hs hu).trans_lt
  have h' := (lt_div_iff₀ (by positivity : 0 < A₀+1)).mp hts
  unfold A₀ cubeBound at h'
  nlinarith only [h',abs_nonneg (t-s)]

end

section
variable (hH : 0 ≤ H) (hx : G3Observed S H X C) (hy : G3Observed S H Y D) (h : G3PairLLN H X Y K)
include hH hx hy h

omit hH hx hy h in
private theorem g3Gram_right (X Y : G3Array M) (n : ℕ) (ω : Noise M.toSamplerData n) (t u : ℝ) :
    ContinuousWithinAt (fun s => g3Gram X Y n ω s u) (Ici t) t := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_completed_eq_right n t] with s hs
  simp only [g3Gram,hs]

omit hH in
private theorem g3Err_right (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : t ∈ Ico 0 H) (hu : u ∈ Icc 0 H) :
    ContinuousWithinAt (fun s => g3Err X Y K n ω s u) (Ici t) t := by
  have hc := continuousOn_g3GramTarget S hx hy h hu
  exact (g3Gram_right X Y n ω t u).sub
    ((hc t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))

private theorem g3Err_regular (n : ℕ) :
    (∀ ω, BddAbove (range fun z : ClockInterval H × ClockInterval H => |g3Err X Y K n ω z.1 z.2|)) ∧
    Measurable (pairSup H (g3Err X Y K n)) ∧
    Integrable (fun ω => pairSup H (g3Err X Y K n) ω ^ 2) (runLaw M.toSamplerData n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let A₀ := C*D + C*D * Real.exp (2*H*(2^(2:ℕ)-1))
  have hC := hx.pos
  have hD := hy.pos
  have hb (ω) : BddAbove (range fun z : ClockInterval H × ClockInterval H =>
      |g3Err X Y K n ω z.1 z.2|) :=
    ⟨A₀ * familyEnvelope S H 2 n ω,forall_mem_range.mpr fun z =>
      g3Err_bound S hx hy h z.1.2 z.2.2 n ω⟩
  have hm : Measurable (pairSup H (g3Err X Y K n)) := by
    refine measurable_pairSup_of_right hH
      (fun t ht u hu => (measurable_g3Gram hx hy n ht.2 hu.2).sub_const _)
      (fun ω _ ht _ hu => g3Err_right S hx hy h n ω ht hu) ?_ hb
    intro ω t ht u hu
    rw [show g3Err X Y K n ω t = (fun r => g3Err Y X (fun u t => K t u) n ω r t) from
      funext fun _ => g3Err_comm X Y K n ω]
    exact g3Err_right S hy hx h.swap n ω hu ht
  refine ⟨hb,hm,?_⟩
  have hd (ω) : |pairSup H (g3Err X Y K n) ω| ≤ A₀ * familyEnvelope S H 2 n ω := by
    rw [abs_of_nonneg (show 0 ≤ pairSup H (g3Err X Y K n) ω from
      Real.iSup_nonneg fun _ => abs_nonneg _)]
    exact ciSup_le fun z => g3Err_bound S hx hy h z.1.2 z.2.2 n ω
  simpa only [sq_abs] using (envelope_pow S hH 2 n hm (by unfold A₀; positivity) hd).1

omit hH in
private theorem g3Err_modulus (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hu : u ∈ Icc 0 H)
    {δ : ℝ} (hd : |t-s| ≤ δ) :
    (g3Err X Y K n ω t u - g3Err X Y K n ω s u)^2 ≤
      8*(C*D)^2*(δ+1/population n)*familyEnvelope S H 3 n ω +
      24*(C*D)^2*δ*cubeBound H := by
  have hA := familyEnvelope_nonneg S H 3 n ω
  have h1 := g3Gram_modulus hx hy n ω ht hs hu.2
  have h2 := g3GramTarget_modulus S hx hy h ht hs hu
  have h3 (a b c d : ℝ) : (a-b-(c-d))^2 ≤ 2*(a-c)^2+2*(b-d)^2 := by
    nlinarith [sq_nonneg (a-c+(b-d))]
  unfold g3Err
  apply (h3 _ _ _ _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))).trans
  unfold cubeBound
  apply add_le_add
  · apply le_trans (b := 8*(C*D)^2*(|t-s|+1/population n)*familyEnvelope S H 3 n ω)
    · exact le_of_eq (by ring)
    · gcongr
  · apply le_trans (b := 24*(C*D)^2*|t-s| *Real.exp (2*H*(2^(3:ℕ)-1)))
    · exact le_of_eq (by ring)
    · gcongr

set_option maxHeartbeats 600000 in
private theorem g3Err_grid {δ : ℝ} (hδ : 0 < δ)
    (A : Finset (ℝ × ℝ)) (ha : ∀ z ∈ A, z.1 ∈ Icc 0 H ∧ z.2 ∈ Icc 0 H)
    (hnet : ∀ t ∈ Icc 0 H, ∀ u ∈ Icc 0 H, ∃ z ∈ A, |t-z.1| ≤ δ ∧ |u-z.2| ≤ δ) (n : ℕ) :
    (∫ ω, pairSup H (g3Err X Y K n) ω ^ 2 ∂runLaw M.toSamplerData n) ≤
      3*(2*(8*(C*D)^2*(δ+1/population n)*cubeBound H + 24*(C*D)^2*δ*cubeBound H) +
        ∑ z ∈ A, ∫ ω, g3Err X Y K n ω z.1 z.2 ^ 2 ∂runLaw M.toSamplerData n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let μ := runLaw M.toSamplerData n
  let c := 8*(C*D)^2*(δ+1/population n)
  let d₀ := 24*(C*D)^2*δ*cubeBound H
  let Y₀ := familyEnvelope S H 3 n
  let W := fun ω => ∑ z ∈ A, g3Err X Y K n ω z.1 z.2 ^ 2
  let R := fun ω => 3*(2*(c*Y₀ ω+d₀)+W ω)
  have hc : 0 ≤ c := by dsimp [c,population]; positivity
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀,cubeBound]; positivity
  have hY : Integrable Y₀ μ ∧ (∫ ω, Y₀ ω ∂μ) ≤ cubeBound H :=
    familyRecordCount_average_moments S hH 3 n
  have hi z (hz : z ∈ A) := g3Err_integrable S hx hy h (ha z hz).1 (ha z hz).2 n
  have hw : Integrable W μ := integrable_finsetSum A hi
  have hv : Integrable (fun ω => c*Y₀ ω+d₀) μ := (hY.1.const_mul c).add (integrable_const d₀)
  have hr : Integrable R μ := ((hv.const_mul 2).add hw).const_mul _
  have hdom (ω) : pairSup H (g3Err X Y K n) ω ^ 2 ≤ R ω := by
    have hy₀ : 0 ≤ Y₀ ω := familyEnvelope_nonneg S H 3 n ω
    have hw0 : 0 ≤ W ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr0 : 0 ≤ R ω := by dsimp [R]; positivity
    have hs0 : 0 ≤ pairSup H (g3Err X Y K n) ω := Real.iSup_nonneg fun _ => abs_nonneg _
    apply (Real.le_sqrt hs0 hr0).mp
    apply ciSup_le
    rintro ⟨t,u⟩
    rw [Real.le_sqrt (abs_nonneg _) hr0, sq_abs]
    obtain ⟨⟨s,v⟩,hz,ht,hu⟩ := hnet t t.2 u u.2
    obtain ⟨hs,hv⟩ := ha (s,v) hz
    have h₁ : (g3Err X Y K n ω t u - g3Err X Y K n ω s u)^2 ≤ c*Y₀ ω+d₀ :=
      g3Err_modulus S hx hy h n ω t.2 hs u.2 ht
    have h₂ : (g3Err X Y K n ω s u - g3Err X Y K n ω s v)^2 ≤ c*Y₀ ω+d₀ := by
      rw [g3Err_comm X Y K n ω (t := s) (u := (u:ℝ)),g3Err_comm X Y K n ω (t := s) (u := v)]
      simpa only [mul_comm D C] using g3Err_modulus S hy hx h.swap n ω u.2 hv hs hu
    have h₃ : g3Err X Y K n ω s v ^ 2 ≤ W ω :=
      Finset.single_le_sum (a := (s,v)) (s := A) (f := fun z : ℝ × ℝ => g3Err X Y K n ω z.1 z.2 ^ 2) (fun _ _ => sq_nonneg _) hz
    change (g3Err X Y K n ω t u)^2 ≤ 3*(2*(c*Y₀ ω+d₀)+W ω)
    have htri (a b c : ℝ) : a^2 ≤ 3*((a-b)^2+(b-c)^2+c^2) := by
      simpa only [sub_add_sub_cancel,sub_add_cancel] using three_sq (a-b) (b-c) c
    rw [two_mul]
    exact (htri _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num))
  apply (integral_mono (g3Err_regular S hH hx hy h n).2.2 hr hdom).trans
  unfold R
  rw [integral_const_mul,integral_add (hv.const_mul 2) hw,integral_const_mul,
    integral_add (hY.1.const_mul _) (integrable_const _),integral_const,
    probReal_univ,one_smul,integral_const_mul]
  unfold W
  rw [integral_finsetSum _ hi]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hY.2 hc) le_rfl) (by norm_num)) le_rfl) (by norm_num)

end

/-- Any two observed family arrays satisfying the fixed-pair law give
a uniform row L² fit, with both time suprema inside the expectation. -/
theorem g3Gram_uniform (hH : 0 ≤ H) (hx : G3Observed S H X C) (hy : G3Observed S H Y D)
    (h : G3PairLLN H X Y K) :
    UniformPairL2 M H (fun n ω t u => g3Gram X Y n ω t u - K t u) := by
  have hr := g3Err_regular S hH hx hy h
  refine ⟨fun n => (hr n).1,fun n => (hr n).2.1,fun n => (hr n).2.2,?_⟩
  have hc : 0 < cubeBound H := Real.exp_pos _
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε hε
  let δ := ε/(192*(C*D)^2*cubeBound H + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A,ha,hfin,hcov⟩ :=
    (isCompact_Icc : IsCompact (Icc (0:ℝ) H)).finite_cover_balls hδ
  let G := hfin.toFinset
  have hg' (s) (hs : s ∈ G) : s ∈ Icc 0 H := ha (hfin.mem_toFinset.mp hs)
  have hnet (t) (ht : t ∈ Icc 0 H) : ∃ s ∈ G, |t-s| ≤ δ := by
    obtain ⟨s,hs,hd⟩ := mem_iUnion₂.mp (hcov ht)
    exact ⟨s,hfin.mem_toFinset.mpr hs,(Real.dist_eq t s).symm.trans_le (Metric.mem_ball.mp hd).le⟩
  let P := G ×ˢ G
  have hp (z) (hz : z ∈ P) : z.1 ∈ Icc 0 H ∧ z.2 ∈ Icc 0 H :=
    ⟨hg' _ (Finset.mem_product.mp hz).1,hg' _ (Finset.mem_product.mp hz).2⟩
  have hnet' (t) (ht : t ∈ Icc 0 H) (u) (hu : u ∈ Icc 0 H) :
      ∃ z ∈ P, |t-z.1| ≤ δ ∧ |u-z.2| ≤ δ := by
    obtain ⟨s,hs,hts⟩ := hnet t ht
    obtain ⟨v,hv,huv⟩ := hnet u hu
    exact ⟨(s,v),Finset.mem_product.mpr ⟨hs,hv⟩,hts,huv⟩
  have hsum : Tendsto (fun n => ∑ z ∈ P, ∫ ω, g3Err X Y K n ω z.1 z.2 ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum P (fun z hz =>
      g3Err_limit S hx hy h (hp z hz).1 (hp z hz).2)
  have hlim := ((((((mesh_limit.const_add δ).const_mul (8*(C*D)^2)).mul_const
    (cubeBound H)).add_const (24*(C*D)^2*δ*cubeBound H)).const_mul 2).add hsum).const_mul 3
  have hl : 3*(2*(8*(C*D)^2*(δ+0)*cubeBound H + 24*(C*D)^2*δ*cubeBound H) + 0) < ε := by
    have he : δ * (192*(C*D)^2*cubeBound H + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  filter_upwards [hlim.eventually_lt_const hl] with n hn
  exact (g3Err_grid S hH hx hy h hδ P hp hnet' n).trans_lt hn

end ParticleReview
