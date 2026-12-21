module

public import ParticleFamilyModulus

/-! # G1. From fixed pairs in mean to the full two-time supremum

The fixed-pair errors have bounded third moments and so converge in row L².
The observed time modulus then passes to the deterministic target. A finite
grid in the square controls the full supremum before taking the expectation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t s u v H C D : ℝ} {f g : Point d → ℝ}

private def err (f g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t u : ℝ) : ℝ :=
  markedGram S n ω t f u g - markedGramTarget S t f u g

private theorem err_comm (n : ℕ) (ω : Noise M.toSamplerData n) :
    err S f g n ω t u = err S g f n ω u t := by
  rw [err,err,markedGram_comm S n ω t, markedGramTarget_comm S t]

private theorem mesh_limit :
    Tendsto (fun n => 1/population n) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact hN.const_div_atTop _

private theorem envelope_one (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    1 ≤ familyEnvelope S H 2 n ω := by
  have hN : 0 < population n := by unfold population; positivity
  rw [familyEnvelope,le_div_iff₀ hN,one_mul]
  have hi : (∑ _ : Label n, (1:ℝ)) = population n := by simp [Label,population]
  exact hi.symm.trans_le (Finset.sum_le_sum fun a _ =>
    one_le_pow₀ (familyRecordCount_bounds S n _ a ω).1)

private theorem envelope_pow (hH : 0 ≤ H) (p n : ℕ)
    {X : Noise M.toSamplerData n → ℝ} (hm : Measurable X) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ω, |X ω| ≤ K * familyEnvelope S H 2 n ω) :
    Integrable (fun ω => |X ω| ^ p) (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ^ p ∂runLaw M.toSamplerData n) ≤ K^p * Real.exp (2*H*(2^(2*p)-1)) := by
  let A := familyEnvelope S H 2 n
  have hi : Integrable (fun ω => A ω ^ p) (runLaw M.toSamplerData n) :=
    (familyRecordCount_average_pow S hH 2 p n).1
  have hd (ω) : |X ω|^p ≤ K^p * A ω^p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) _
  have hx := (hi.const_mul (K^p)).mono'
    ((continuous_abs.measurable.comp hm).pow_const p).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (show 0 ≤ |X ω|^p by positivity)).trans_le (hd ω))
  refine ⟨hx,(integral_mono hx (hi.const_mul _) hd).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (familyRecordCount_average_pow S hH 2 p n).2 (by positivity)

section
variable (h : MarkedGramLLN S) (ht : t ∈ Icc 0 H) (hu : u ∈ Icc 0 H)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
include h ht hu hf hg bf bg

theorem markedGramTarget_bound :
    |markedGramTarget S t f u g| ≤ C*D * Real.exp (2*H*(2^(2:ℕ)-1)) := by
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  have hH := ht.1.trans ht.2
  apply ge_of_tendsto (show Tendsto (fun n => (∫ ω, |err S f g n ω t u| ∂runLaw M.toSamplerData n) +
      C*D * Real.exp (2*H*(2^(2:ℕ)-1))) atTop (𝓝 (C*D * Real.exp (2*H*(2^(2:ℕ)-1)))) from
    by simpa [err] using (h ht.1 hu.1 hf hg bf bg).add_const (C*D * Real.exp (2*H*(2^(2:ℕ)-1))))
  refine Eventually.of_forall fun n => ?_
  let μ := runLaw M.toSamplerData n
  let A := familyEnvelope S H 2 n
  have hi : Integrable A μ := (familyRecordCount_average_moments S hH 2 n).1
  have he : Integrable (fun ω => |err S f g n ω t u|) μ :=
    ((integrable_markedGram S n t u hf hg bf bg).sub (integrable_const _)).abs
  have hd (ω) : |markedGramTarget S t f u g| ≤ |err S f g n ω t u| + (C*D)*A ω := by
    unfold err
    rw [abs_sub_comm]
    have htr := abs_sub_le (markedGramTarget S t f u g) (markedGram S n ω t f u g) 0
    simp only [sub_zero] at htr
    exact htr.trans (add_le_add le_rfl (markedGram_bound S n ω ht.2 hu.2 bf bg))
  have hi' := integral_mono (μ := μ) (integrable_const _) (he.add (hi.const_mul _)) hd
  rw [integral_const, probReal_univ, one_smul,integral_add' he (hi.const_mul _),integral_const_mul] at hi'
  exact hi'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (familyRecordCount_average_moments S hH 2 n).2 (by positivity)))

private theorem err_bound (n : ℕ) (ω : Noise M.toSamplerData n) :
    |err S f g n ω t u| ≤
      (C*D + C*D * Real.exp (2*H*(2^(2:ℕ)-1))) * familyEnvelope S H 2 n ω := by
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add (markedGram_bound S n ω ht.2 hu.2 bf bg)
    ((markedGramTarget_bound S h ht hu hf hg bf bg).trans
      (le_mul_of_one_le_right (by positivity) (envelope_one S H n ω))))

private theorem err_integrable (n : ℕ) :
    Integrable (fun ω => err S f g n ω t u ^ 2) (runLaw M.toSamplerData n) := by
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  simpa only [sq_abs,err] using (envelope_pow S (ht.1.trans ht.2) 2 n
    ((measurable_markedGram S n t u hf hg).sub_const _) (by positivity)
    (err_bound S h ht hu hf hg bf bg n)).1

private theorem err_limit :
    Tendsto (fun n => ∫ ω, err S f g n ω t u ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  let K := C*D + C*D * Real.exp (2*H*(2^(2:ℕ)-1))
  let L := K^3 * Real.exp (2*H*(2^(2*3:ℕ)-1))
  have hL : 0 ≤ L := by unfold L K; positivity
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
  have hl := ((h ht.1 hu.1 hf hg bf bg).const_mul R).add_const (L/R)
  filter_upwards [hl.eventually_lt_const (show R*0+L/R < ε by linarith)] with n hn
  let E := fun ω => err S f g n ω t u
  let μ := runLaw M.toSamplerData n
  have hi : Integrable (fun ω => |E ω|) μ :=
    ((integrable_markedGram S n t u hf hg bf bg).sub (integrable_const _)).abs
  have h₃ : Integrable (fun ω => |E ω|^3) μ ∧ (∫ ω, |E ω|^3 ∂μ) ≤ L :=
    envelope_pow S (ht.1.trans ht.2) 3 n ((measurable_markedGram S n t u hf hg).sub_const _)
      (by unfold K; positivity) (err_bound S h ht hu hf hg bf bg n)
  have hd (ω) : E ω ^ 2 ≤ R*|E ω| + |E ω|^3/R := by
    rw [← sq_abs]
    rcases le_total |E ω| R with h'|h'
    · exact (show |E ω|^2 ≤ R*|E ω| by rw [sq]; gcongr).trans
        (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ hR, pow_succ _ 2]
      gcongr
  refine lt_of_le_of_lt ?_ hn
  apply (integral_mono (err_integrable S h ht hu hf hg bf bg n)
    ((hi.const_mul _).add (h₃.1.div_const _)) hd).trans
  rw [integral_add' (hi.const_mul _) (h₃.1.div_const _), integral_const_mul, integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h₃.2 hR.le)
end

private theorem three_sq (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

private def cubeBound (H : ℝ) := Real.exp (2*H*(2^(3:ℕ)-1))

theorem markedGramTarget_modulus (h : MarkedGramLLN S)
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hu : u ∈ Icc 0 H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    (markedGramTarget S t f u g - markedGramTarget S s f u g)^2 ≤
      12*(C*D)^2*|t-s| *Real.exp (2*H*(2^(3:ℕ)-1)) := by
  have hH := ht.1.trans ht.2
  let c n := 4*(C*D)^2*(|t-s|+1/population n)
  let T n := (∫ ω, err S f g n ω t u ^ 2 ∂runLaw M.toSamplerData n)
  let U n := (∫ ω, err S f g n ω s u ^ 2 ∂runLaw M.toSamplerData n)
  have hl : Tendsto (fun n => 3*(T n + c n*cubeBound H + U n)) atTop
      (𝓝 (12*(C*D)^2*|t-s| *Real.exp (2*H*(2^(3:ℕ)-1)))) := by
    have hlim := (((err_limit S h ht hu hf hg bf bg).add
      (((mesh_limit.const_add |t-s|).const_mul (4*(C*D)^2)).mul_const (cubeBound H))).add
      (err_limit S h hs hu hf hg bf bg)).const_mul 3
    convert hlim using 2
    unfold cubeBound
    ring
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  let μ := runLaw M.toSamplerData n
  let A := familyEnvelope S H 3 n
  have hi := err_integrable S h ht hu hf hg bf bg n
  have hj := err_integrable S h hs hu hf hg bf bg n
  have hA : Integrable A μ ∧ (∫ ω, A ω ∂μ) ≤ cubeBound H := familyRecordCount_average_moments S hH 3 n
  have hc : 0 ≤ c n := by dsimp [c,population]; positivity
  have hbd (ω : Noise M.toSamplerData n) :
      (markedGramTarget S t f u g - markedGramTarget S s f u g)^2 ≤
        3*(err S f g n ω t u ^ 2 + c n*A ω + err S f g n ω s u ^ 2) := by
    have he : markedGramTarget S t f u g - markedGramTarget S s f u g =
        -err S f g n ω t u + (markedGram S n ω t f u g - markedGram S n ω s f u g) +
        err S f g n ω s u := by unfold err; ring
    rw [he]
    apply (three_sq _ _ _).trans
    rw [neg_sq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (markedGram_modulus S n ω ht hs hu.2 bf bg)) le_rfl)
      (by norm_num)
  have hb := integral_mono (μ := μ) (integrable_const _)
    (((hi.add (hA.1.const_mul (c n))).add hj).const_mul 3) hbd
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add' (hi.add (hA.1.const_mul (c n))) hj,integral_add' hi (hA.1.const_mul _),integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA.2 hc)) le_rfl) (by norm_num))

theorem continuousOn_markedGramTarget (h : MarkedGramLLN S) (H : ℝ) (hu : u ∈ Icc 0 H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    ContinuousOn (fun t => markedGramTarget S t f u g) (Icc 0 H) := by
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let K := 12*(C*D)^2*cubeBound H
  have hK : 0 ≤ K := by unfold K cubeBound; positivity
  refine ⟨ε^2/(K+1),by positivity,?_⟩
  intro t ht hts
  rw [Real.dist_eq] at hts ⊢
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  apply (markedGramTarget_modulus S h ht hs hu hf hg bf bg).trans_lt
  have h' := (lt_div_iff₀ (by positivity : 0 < K+1)).mp hts
  unfold K cubeBound at h'
  nlinarith only [h',abs_nonneg (t-s)]

section
variable (h : MarkedGramLLN S) (hH : 0 ≤ H)
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
include h hH hf hg bf bg

omit hH in
private theorem err_right (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : t ∈ Ico 0 H) (hu : u ∈ Icc 0 H) :
    ContinuousWithinAt (fun s => err S f g n ω s u) (Ici t) t := by
  have hc := continuousOn_markedGramTarget S h H hu hf hg bf bg
  exact (markedGram_right S n ω t f u g).sub
    ((hc t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))

private theorem err_regular (n : ℕ) :
    (∀ ω, BddAbove (range fun z : ClockInterval H × ClockInterval H => |err S f g n ω z.1 z.2|)) ∧
    Measurable (pairSup H (err S f g n)) ∧
    Integrable (fun ω => pairSup H (err S f g n) ω ^ 2) (runLaw M.toSamplerData n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let K := C*D + C*D * Real.exp (2*H*(2^(2:ℕ)-1))
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  have hb (ω) : BddAbove (range fun z : ClockInterval H × ClockInterval H =>
      |err S f g n ω z.1 z.2|) :=
    ⟨K * familyEnvelope S H 2 n ω,forall_mem_range.mpr fun z =>
      err_bound S h z.1.2 z.2.2 hf hg bf bg n ω⟩
  have hm : Measurable (pairSup H (err S f g n)) := by
    refine measurable_pairSup_of_right hH
      (fun t _ u _ => (measurable_markedGram S n t u hf hg).sub_const _)
      (fun ω _ ht _ hu => err_right S h hf hg bf bg n ω ht hu) ?_ hb
    intro ω t ht u hu
    rw [show err S f g n ω t = (fun r => err S g f n ω r t) from funext fun _ => err_comm S n ω]
    exact err_right S h hg hf bg bf n ω hu ht
  refine ⟨hb,hm,?_⟩
  have hd (ω) : |pairSup H (err S f g n) ω| ≤ K * familyEnvelope S H 2 n ω := by
    rw [abs_of_nonneg (show 0 ≤ pairSup H (err S f g n) ω from
      Real.iSup_nonneg fun _ => abs_nonneg _)]
    exact ciSup_le fun z => err_bound S h z.1.2 z.2.2 hf hg bf bg n ω
  simpa only [sq_abs] using (envelope_pow S hH 2 n hm (by unfold K; positivity) hd).1

omit hH in
private theorem err_modulus (n : ℕ) (ω : Noise M.toSamplerData n)
    (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H) (hu : u ∈ Icc 0 H)
    {δ : ℝ} (hd : |t-s| ≤ δ) :
    (err S f g n ω t u - err S f g n ω s u)^2 ≤
      8*(C*D)^2*(δ+1/population n)*familyEnvelope S H 3 n ω +
      24*(C*D)^2*δ*cubeBound H := by
  have hA := familyEnvelope_nonneg S H 3 n ω
  have h1 := markedGram_modulus S n ω ht hs hu.2 bf bg
  have h2 := markedGramTarget_modulus S h ht hs hu hf hg bf bg
  have h3 (a b c d : ℝ) : (a-b-(c-d))^2 ≤ 2*(a-c)^2+2*(b-d)^2 := by
    nlinarith [sq_nonneg (a-c+(b-d))]
  unfold err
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
private theorem err_grid {δ : ℝ} (hδ : 0 < δ)
    (A : Finset (ℝ × ℝ)) (ha : ∀ z ∈ A, z.1 ∈ Icc 0 H ∧ z.2 ∈ Icc 0 H)
    (hnet : ∀ t ∈ Icc 0 H, ∀ u ∈ Icc 0 H, ∃ z ∈ A, |t-z.1| ≤ δ ∧ |u-z.2| ≤ δ) (n : ℕ) :
    (∫ ω, pairSup H (err S f g n) ω ^ 2 ∂runLaw M.toSamplerData n) ≤
      3*(2*(8*(C*D)^2*(δ+1/population n)*cubeBound H + 24*(C*D)^2*δ*cubeBound H) +
        ∑ z ∈ A, ∫ ω, err S f g n ω z.1 z.2 ^ 2 ∂runLaw M.toSamplerData n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let μ := runLaw M.toSamplerData n
  let c := 8*(C*D)^2*(δ+1/population n)
  let d₀ := 24*(C*D)^2*δ*cubeBound H
  let Y := familyEnvelope S H 3 n
  let W := fun ω => ∑ z ∈ A, err S f g n ω z.1 z.2 ^ 2
  let R := fun ω => 3*(2*(c*Y ω+d₀)+W ω)
  have hc : 0 ≤ c := by dsimp [c,population]; positivity
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀,cubeBound]; positivity
  have hY : Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ cubeBound H :=
    familyRecordCount_average_moments S hH 3 n
  have hi z (hz : z ∈ A) := err_integrable S h (ha z hz).1 (ha z hz).2 hf hg bf bg n
  have hw : Integrable W μ := integrable_finsetSum A hi
  have hv : Integrable (fun ω => c*Y ω+d₀) μ := (hY.1.const_mul c).add (integrable_const d₀)
  have hr : Integrable R μ := ((hv.const_mul 2).add hw).const_mul _
  have hdom (ω) : pairSup H (err S f g n) ω ^ 2 ≤ R ω := by
    have hy : 0 ≤ Y ω := familyEnvelope_nonneg S H 3 n ω
    have hw0 : 0 ≤ W ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr0 : 0 ≤ R ω := by dsimp [R]; positivity
    have hs0 : 0 ≤ pairSup H (err S f g n) ω := Real.iSup_nonneg fun _ => abs_nonneg _
    apply (Real.le_sqrt hs0 hr0).mp
    apply ciSup_le
    rintro ⟨t,u⟩
    rw [Real.le_sqrt (abs_nonneg _) hr0, sq_abs]
    obtain ⟨⟨s,v⟩,hz,ht,hu⟩ := hnet t t.2 u u.2
    obtain ⟨hs,hv⟩ := ha (s,v) hz
    have h₁ : (err S f g n ω t u - err S f g n ω s u)^2 ≤ c*Y ω+d₀ :=
      err_modulus S h hf hg bf bg n ω t.2 hs u.2 ht
    have h₂ : (err S f g n ω s u - err S f g n ω s v)^2 ≤ c*Y ω+d₀ := by
      rw [err_comm S n ω (t := s) (u := (u:ℝ)),err_comm S n ω (t := s) (u := v)]
      simpa only [mul_comm D C] using err_modulus S h hg hf bg bf n ω u.2 hv hs hu
    have h₃ : err S f g n ω s v ^ 2 ≤ W ω :=
      Finset.single_le_sum (a := (s,v)) (s := A) (f := fun z : ℝ × ℝ => err S f g n ω z.1 z.2 ^ 2) (fun _ _ => sq_nonneg _) hz
    change (err S f g n ω t u)^2 ≤ 3*(2*(c*Y ω+d₀)+W ω)
    have htri (a b c : ℝ) : a^2 ≤ 3*((a-b)^2+(b-c)^2+c^2) := by
      simpa only [sub_add_sub_cancel,sub_add_cancel] using three_sq (a-b) (b-c) c
    rw [two_mul]
    exact (htri _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num))
  apply (integral_mono (err_regular S h hH hf hg bf bg n).2.2 hr hdom).trans
  unfold R
  rw [integral_const_mul,integral_add (hv.const_mul 2) hw,integral_const_mul,
    integral_add (hY.1.const_mul _) (integrable_const _),integral_const,
    probReal_univ,one_smul,integral_const_mul]
  unfold W
  rw [integral_finsetSum _ hi]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hY.2 hc) le_rfl) (by norm_num)) le_rfl) (by norm_num)

end

/-- For a fixed pair of bounded Borel marks the full two-time supremum of
the Gram error converges in row L². The same mark may be used twice. -/
theorem markedGram_uniform (h : MarkedGramLLN S) (hH : 0 ≤ H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformPairL2 M H (fun n ω t u => markedGram S n ω t f u g - markedGramTarget S t f u g) := by
  have hr := err_regular S h hH hf hg bf bg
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
  have hsum : Tendsto (fun n => ∑ z ∈ P, ∫ ω, err S f g n ω z.1 z.2 ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum P (fun z hz =>
      err_limit S h (hp z hz).1 (hp z hz).2 hf hg bf bg)
  have hlim := ((((((mesh_limit.const_add δ).const_mul (8*(C*D)^2)).mul_const
    (cubeBound H)).add_const (24*(C*D)^2*δ*cubeBound H)).const_mul 2).add hsum).const_mul 3
  have hl : 3*(2*(8*(C*D)^2*(δ+0)*cubeBound H + 24*(C*D)^2*δ*cubeBound H) + 0) < ε := by
    have he : δ * (192*(C*D)^2*cubeBound H + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  filter_upwards [hlim.eventually_lt_const hl] with n hn
  exact (err_grid S h hH hf hg bf bg hδ P hp hnet' n).trans_lt hn

end ParticleReview
