module

public import ParticleHitBound

/-! # Pathwise first-order expansion of the four strict threshold statistics -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H B b Y δ : ℝ} {f : Point d → ℝ} {n : ℕ} {ω : Noise M.toSamplerData n}

private theorem r_mem {t : ℝ} (ht : 0 ≤ t) : r t ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

private theorem live_bound (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (bf : ∀ x, |f x| ≤ 1) :
    |S.liveMean n ω k f| ≤ 1 := by
  rw [RefreshSchedule.liveMean, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+2),
    div_le_one (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [Label] using Finset.sum_le_sum (s := Finset.univ)
    (fun i : Label n => fun _ => bf (S.live n ω k i))

private theorem quadratic {s x Y : ℝ} (hs : 0 < s) (hx : s * |x| ≤ Y) :
    s * x^2 ≤ Y^2 / s := by
  rw [le_div_iff₀ hs, mul_right_comm, ← sq, ← mul_pow]
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (mul_nonneg hs.le (abs_nonneg _)) hx 2

/-- Random time substitution. When the hit is within δ of the level, apply both
moduli. Otherwise their role is taken by a product of two fourth moment bounds. -/
theorem recordAt_hit_substitution (hH : B ≤ H) (hb : b ∈ Icc 0 B)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hY : HitControl S B H f n ω Y) (hδ : 0 < δ) :
    |S.centeredRecord n ω (hitTime S H b n ω) (cutTest M (r b) f) -
      S.centeredRecord n ω b (cutTest M (r b) f)| ≤
      hitModulus S H f δ n ω + (2/δ)*(Y^2 / Real.sqrt (population n)) := by
  have hH' := hb.1.trans (hb.2.trans hH)
  let t : ClockInterval H := ⟨hitTime S H b n ω,hitTime_mem S hH' b n ω⟩
  let u : ClockInterval H := ⟨b,hb.1,hb.2.trans hH⟩
  by_cases h : |t.val-b| < δ
  · have hmass : dist (r b) (r t) < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact (r_lipschitz t.2.1 hb.1).trans_lt h
    have htime : dist t u < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact h
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← Real.dist_eq]
    apply (dist_triangle _ (S.movingCutRecord n f ω t) _).trans
    exact add_le_add (S.dist_cutRecord_le_wordRecordModulus n hf bf ω t (r_mem hb.1)
      (r_mem t.2.1) hmass) (dist_le_timeModulus
        ⟨_,fun v => S.movingCutRecord_bound n hf bf ω v (r v)⟩ htime)
  · apply le_add_of_nonneg_of_le (hitModulus_nonneg S hH' hf bf δ n ω)
    apply (abs_sub _ _).trans
    apply (add_le_add (hY.mark t _ (r_mem hb.1)) (hY.mark u _ (r_mem hb.1))).trans
    have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
    have hy := (mul_le_mul_of_nonneg_left (le_of_not_gt h) hs.le).trans (hY.timing b hb)
    have hy' := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hY.one)
    field_simp
    linarith

/-- The marked record at clearance has deterministic first derivative equal to
the conditional mean. At constant one this gives the negative count correction. -/
theorem hit_live_expansion (hH : B ≤ H) (hb : b ∈ Icc 0 B)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hY : HitControl S B H f n ω Y) (hδ : 0 < δ) :
    let s := Real.sqrt (population n)
    let m := fluidLiveMean M b f
    let t := hitTime S H b n ω
    let z := S.centeredRecord n ω b (cutTest M (r b) f)
    |s*(S.liveMean n ω (hit S H b n ω) f - m) - z - m*(s*(t-b))| ≤
      hitModulus S H f δ n ω + (4+2/δ)*(Y^2 / s) := by
  intro s m t z
  let L := S.liveMean n ω (hit S H b n ω) f
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hH' := hb.1.trans (hb.2.trans hH)
  have ht := hitTime_mem S hH' b n ω
  have htY : s*|t-b| ≤ Y := hY.timing b hb
  have hm : |m| ≤ 1 := abs_fluidLiveMean M hb.1 bf
  have hk : 0 ≤ Y^2/s := by positivity
  by_cases hsucc : S.currentMass n ω (completed n H) < r b
  · let g := cutTest M (r b) f
    have hE : s*(L-m)-z-m*(s*(t-b)) =
        (S.centeredRecord n ω t g-z) + s*(fluidRecordMean M t g - m - m*(t-b)) := by
      have he : S.recordAt n ω t g = L := recordAt_hit S H b n ω hsucc f
      rw [RefreshSchedule.centeredRecord,he]
      dsimp only [s]
      ring
    change |s*(L-m)-z-m*(s*(t-b))| ≤ _
    rw [hE]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hs]
    apply (add_le_add (recordAt_hit_substitution S hH hb hf bf hY hδ)
      (mul_le_mul_of_nonneg_left (hit_center_bound M hb.1 ht.1 hf bf) hs.le)).trans
    change _ + (2/δ)*(Y^2/s) + s*(2*1*(t-b)^2) ≤ _
    linarith only [hk, quadratic hs htY]
  · have hmiss : s ≤ Y := hY.miss b hb (le_of_not_gt hsucc)
    have hL : |L| ≤ 1 := live_bound S _ _ _ bf
    have hz : |z| ≤ Y := hY.mark ⟨b,hb.1,hb.2.trans hH⟩ _ (r_mem hb.1)
    have h1 : |s*(L-m)| ≤ 2*Y := by
      rw [abs_mul,abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hL hm)) hs.le).trans
        (by linarith)
    have h2 : |m*(s*(t-b))| ≤ Y := by
      rw [abs_mul,abs_mul,abs_of_pos hs]
      exact (mul_le_of_le_one_left (by positivity) hm).trans htY
    apply (abs_sub _ _).trans
    apply (add_le_add ((abs_sub _ _).trans (add_le_add h1 hz)) h2).trans
    apply le_add_of_nonneg_of_le (hitModulus_nonneg S hH' hf bf δ n ω)
    have hy : Y ≤ Y^2/s := (le_div_iff₀ hs).mpr (by
      rw [sq]; exact mul_le_mul_of_nonneg_left hmiss (zero_le_one.trans hY.one))
    linarith only [hy,mul_nonneg (by positivity : 0 ≤ 2/δ) hk]

theorem hit_probability_expansion (hH : B ≤ H) (hb : b ∈ Icc 0 B)
    (hY : HitControl S B H f n ω Y) :
    let s := Real.sqrt (population n)
    let t := hitTime S H b n ω
    let p := (1-1/population n)^(hit S H b n ω)
    |s*(p-r b) + r b*(s*(t-b))| ≤ 2*(Y^2/s) ∧ |p-r b| ≤ 2*Y/s := by
  intro s t p
  have hN : 1 ≤ population n := by simp [population]; linarith
  have hs1 : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hY0 := zero_le_one.trans hY.one
  have ht : t ∈ Icc 0 H := hitTime_mem S (hb.1.trans (hb.2.trans hH)) b n ω
  have htY : s*|t-b| ≤ Y := hY.timing b hb
  have hsq : s^2 = population n := Real.sq_sqrt (zero_le_one.trans hN)
  have he : |p-r t| ≤ t/population n := hitProduct_sub_r n _
  have htt : t ≤ Y := ht.2.trans hY.horizon
  constructor
  · rw [show s*(p-r b)+r b*(s*(t-b)) = s*(p-r t) + s*(r t-r b+r b*(t-b)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hs,two_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_left he hs.le).trans ?_)
      ((mul_le_mul_of_nonneg_left (r_taylor ht.1 hb.1) hs.le).trans (quadratic hs htY))
    rw [← hsq,show s*(t/s^2) = t/s by field_simp]
    exact div_le_div_of_nonneg_right (htt.trans (le_self_pow₀ hY.one (by decide))) hs.le
  · apply (abs_sub_le _ (r t) _).trans
    rw [two_mul, add_div]
    refine add_le_add (he.trans ?_) ((r_lipschitz ht.1 hb.1).trans ((le_div_iff₀' hs).mpr htY))
    rw [← hsq]
    exact div_le_div₀ hY0 htt hs (le_self_pow₀ hs1 (by decide))

private theorem hit_assembly {s t b a p m L u z E F w Y : ℝ} (i : Fin 4)
    (hs : 0 < s) (hp : |p| ≤ 1) (ha : |a| ≤ 1) (hm : |m| ≤ 1)
    (ht : s*|t-b| ≤ Y) (hz : |z| ≤ Y) (hp' : |p-a| ≤ 2*Y/s)
    (hE : |s*(L-m)-z-m*(s*(t-b))| ≤ E)
    (hF : |s*(t-b)+u| ≤ F) (hw : |s*(p-a)+a*(s*(t-b))| ≤ 2*w)
    (hw' : Y^2/s = w) :
    |if i = 0 then s*(t-b) + u else if i = 1 then s*(p-a)-a*u
     else if i = 2 then s*(L-m)-(z-m*u) else s*(p*L-a*m)-a*z| ≤ E+F+6*w := by
  have he := (abs_nonneg _).trans hE
  have hf := (abs_nonneg _).trans hF
  have hw0 : 0 ≤ w := hw' ▸ div_nonneg (sq_nonneg _) hs.le
  have hm' {c x : ℝ} (h : |c| ≤ 1) : |c*x| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h
  split_ifs
  · linarith
  · rw [show s*(p-a)-a*u = (s*(p-a)+a*(s*(t-b))) - a*(s*(t-b)+u) by ring]
    exact (abs_sub _ _).trans ((add_le_add hw ((hm' ha).trans hF)).trans (by linarith))
  · rw [show s*(L-m)-(z-m*u) = (s*(L-m)-z-m*(s*(t-b))) + m*(s*(t-b)+u) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hE ((hm' hm).trans hF)).trans (by linarith))
  · have hcross : |(p-a)*(z+m*(s*(t-b)))| ≤ 4*w := by
      have h1 : |z+m*(s*(t-b))| ≤ Y+Y := by
        apply (abs_add_le _ _).trans
        refine add_le_add hz ((hm' hm).trans ?_)
        rwa [abs_mul,abs_of_pos hs]
      rw [abs_mul]
      apply (mul_le_mul hp' h1 (abs_nonneg _) ((abs_nonneg _).trans hp')).trans_eq
      rw [← hw']
      ring
    rw [show s*(p*L-a*m)-a*z =
      p*(s*(L-m)-z-m*(s*(t-b))) + m*(s*(p-a)+a*(s*(t-b))) + (p-a)*(z+m*(s*(t-b))) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ((hm' hp).trans hE) ((hm' hm).trans hw))) hcross).trans ?_)
    linarith

/-- The product row uses the same hit and mark as the probability and conditional
mean. Its first-order time term cancels. -/
theorem hitError_bound (hH : B ≤ H) (hb : b ∈ Icc 0 B)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hY : HitControl S B H f n ω Y) (h1 : HitControl S B H (fun _ => 1) n ω Y)
    (hδ : 0 < δ) (i : Fin 4) :
    |hitError S H f i n ω b| ≤ hitModulus S H f δ n ω + hitModulus S H (fun _ => 1) δ n ω +
      ((14+4/δ) / Real.sqrt (population n)) * (Y*Y) := by
  have h := hit_live_expansion S hH hb hf bf hY hδ
  have hu := hit_live_expansion S hH hb measurable_const (fun _ => abs_one.le) h1 hδ
  have hc : S.liveMean n ω (hit S H b n ω) (fun _ => 1) = 1 := by
    simp [RefreshSchedule.liveMean, Label]; positivity
  dsimp only at hu
  rw [hc,fluidLiveMean_one M hb.1,sub_self,mul_zero,zero_sub,one_mul,
    ← neg_add',abs_neg,add_comm (S.centeredRecord ..)] at hu
  have ht := hY.timing b hb
  have hp := hit_probability_expansion S hH hb hY
  have hp' := hitProduct_bounds n (hit S H b n ω)
  refine (hit_assembly i (by unfold population; positivity : 0 < Real.sqrt (population n))
    ((abs_of_nonneg hp'.1).trans_le hp'.2)
    ((abs_of_nonneg (r_mem hb.1).1).trans_le (r_mem hb.1).2)
    (abs_fluidLiveMean M hb.1 bf) ht
    (hY.mark ⟨b,hb.1,hb.2.trans hH⟩ _ (r_mem hb.1)) hp.2 h hu hp.1 rfl).trans_eq ?_
  ring

private theorem crude_hit_assembly {s t b a p m L u z H C : ℝ} (i : Fin 4)
    (hs : 0 ≤ s) (hH : 0 ≤ H) (ht : t ∈ Icc 0 H) (hb : b ∈ Icc 0 H)
    (ha : |a| ≤ 1) (hp : |p| ≤ 1) (hm : |m| ≤ 1) (hL : |L| ≤ 1)
    (hu : |u| ≤ C) (hz : |z| ≤ C) :
    |if i = 0 then s*(t-b) + u else if i = 1 then s*(p-a)-a*u
     else if i = 2 then s*(L-m)-(z-m*u) else s*(p*L-a*m)-a*z| ≤ s*(H+2)+2*C := by
  have hC := (abs_nonneg _).trans hu
  have hprod {x y D : ℝ} (h : |x| ≤ 1) (h' : |y| ≤ D) : |x*y| ≤ D := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h).trans h'
  have hsum {x y : ℝ} (h : |x| ≤ 1) (h' : |y| ≤ 1) : |s*(x-y)| ≤ s*2 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add h h').trans (by norm_num))) hs
  have ht' : |s*(t-b)| ≤ s*H := by
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hb.2],by linarith [ht.2,hb.1]⟩) hs
  have h0 := mul_nonneg hs hH
  split_ifs
  · exact (abs_add_le _ _).trans ((add_le_add ht' hu).trans (by linarith))
  · exact (abs_sub _ _).trans ((add_le_add (hsum hp ha) (hprod ha hu)).trans (by linarith))
  · exact (abs_sub _ _).trans ((add_le_add (hsum hL hm)
      ((abs_sub _ _).trans (add_le_add hz (hprod hm hu)))).trans (by linarith))
  · exact (abs_sub _ _).trans ((add_le_add (hsum (hprod hp hL) (hprod ha hm))
      (hprod ha hz)).trans (by linarith))

/-- Deterministic finite bound, including the finitely many rows before the
asymptotic modulus estimates are available. -/
theorem hitError_row_bound (hH : B ≤ H) (hb : b ∈ Icc 0 B) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ 1) (i : Fin 4) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |hitError S H f i n ω b| ≤ Real.sqrt (population n)*(H+2) +
      2*(2*Real.sqrt (population n)*(1+H)*1) := by
  have h := hb.1.trans (hb.2.trans hH)
  let t : ClockInterval H := ⟨b,hb.1,hb.2.trans hH⟩
  have hp := hitProduct_bounds n (hit S H b n ω)
  exact crude_hit_assembly i (Real.sqrt_nonneg _) h (hitTime_mem S h b n ω) t.2
    ((abs_of_nonneg (r_mem hb.1).1).trans_le (r_mem hb.1).2)
    ((abs_of_nonneg hp.1).trans_le hp.2)
    (abs_fluidLiveMean M hb.1 bf) (live_bound S _ _ _ bf)
    (S.movingCutRecord_bound n measurable_const (fun _ => abs_one.le) ω t (r b))
    (S.movingCutRecord_bound n hf bf ω t (r b))

end ParticleReview
