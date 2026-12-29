module

public import ParticleModerateDriftTrim
import all WordDifferenceModulus
import all AdaptiveWordModulus

/-! # Equicontinuity of the rank-dependent record under tilted laws -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {h : ℕ → ℝ} {H : ℝ}
  {ν : ∀ n, Measure (Noise M.toSamplerData n)} [∀ n, IsProbabilityMeasure (ν n)]
  {F : Fin 1 → Point d → ℝ}

theorem tilt_difference (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (hd' : ∀ᶠ n in atTop, 0 ≤ δ n) :
    (∀ᶠ n in atTop, MemLp (wordRecordModulus M F 1 n H (δ n)) 2 (ν n)) ∧
    Tendsto (fun n => lpNorm (wordRecordModulus M F 1 n H (δ n)) 2 (ν n) / h n)
      atTop (𝓝 0) := by
  let a n := wordDifferenceRadius M 1 (δ n)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a,wordDifferenceRadius] using (tendsto_const_nhds (x := (1:ℝ))).min
      ((hd.const_mul ((2^(M.T+1)-1)*((1:ℕ):ℝ))).sqrt)
  have hψ : Tendsto (fun n => sourcePsi (a n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul] using continuousAt_sourcePsi_zero.tendsto.comp ha
  let p := order h
  let ρ n := sourceRho (resolution n (p n))
  have hρ : Tendsto ρ atTop (𝓝 0) :=
    tendsto_sourceRho.comp (hh.resolution_atTop (order_pos h) hh.order_four)
  let E n := centeredClassError M n H (2*(a n)^2) 2
  obtain ⟨hmem,he⟩ := tilt_class M hh hH hv ha
  obtain ⟨D,hD,htilt⟩ := hv
  obtain ⟨B,hB,hb'⟩ := difference_moment (m := 1) M hH
  let C := exp H * (1+2*H+H^2+H)
  have bound : ∀ᶠ n in atTop, MemLp (wordRecordModulus M F 1 n H (δ n)) 2 (ν n) ∧
      lpNorm (wordRecordModulus M F 1 n H (δ n)) 2 (ν n) / h n ≤
        C * (8*D*B*(sourcePsi (a n)+ρ n) + lpNorm (E n) 2 (ν n)/h n) := by
    filter_upwards [hmem,htilt,hd',hh.pos,hh.order_small hh.order_four two_pos,
      hh.order_four] with n hm ht hδ hn hs hp
    let R := 8*D*B*(sourcePsi (a n)+ρ n)*h n + lpNorm (E n) 2 (ν n)
    have hψ' : 0 ≤ sourcePsi (a n) := sourcePsi_nonneg (wordDifferenceRadius_nonneg M 1 _)
    have hρ' : 0 ≤ ρ n := sourceRho_nonneg _
    have hR : 0 ≤ R := add_nonneg (by positivity) lpNorm_nonneg
    let A j := wordDifferenceSource M F 1 j (δ n) n H + E n
    have hA (j) : MemLp (A j) 2 (ν n) ∧ lpNorm (A j) 2 (ν n) ≤ R*((j:ℝ)+1)^2 := by
      obtain ⟨hmS,hS⟩ := hb' n (p n) (order_pos h n) hs F hf hb 1 j (δ n) hδ
      obtain ⟨hmY,hY⟩ := ht 2 (by norm_num) hmS
      refine ⟨hmY.add hm, (lpNorm_add_le hmY (by norm_num)).trans ?_⟩
      unfold R
      rw [add_mul]
      apply add_le_add _ (le_mul_of_one_le_right lpNorm_nonneg (one_le_pow₀ (by simp)))
      have hroot : sqrt (p n) ≤ 2*h n := sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
      have hj : (1:ℕ)+(j:ℝ)+1 ≤ 2*((j:ℝ)+1) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      apply (hY.trans (mul_le_mul_of_nonneg_left hS hD.le)).trans
      change D*(B*sqrt (p n)*(sourcePsi (a n)+ρ n)*((1:ℕ)+(j:ℝ)+1)^2) ≤ _
      calc
        _ ≤ D*(B*(2*h n)*(sourcePsi (a n)+ρ n)*(2*((j:ℝ)+1))^2) := by gcongr
        _ = _ := by ring
    obtain ⟨hmX,hX⟩ := centered_depth_limit (ν n) hH
      (show 0 ≤ 2*sqrt (population n)*(1+H)*2 by positivity) hR
      (fun j => wordDifferenceRecord M F 1 j (δ n) n) A
      (measurable_wordDifferenceRecord_time_sup M hf hb 1 0 (δ n) n hH)
      (fun j ω _ hu => wordDifferenceRecord_bounds M hf hb 1 j (δ n) n ω hu)
      (fun j ω _ hu => intervalIntegrable_wordDifferenceRecord M hf hb 1 j (δ n) n ω hu.1)
      (fun j ω _ hu => wordDifferenceRecord_drift_recursion M hf hb 1 j hδ n ω hu) hA
    refine ⟨hmX,(div_le_div_of_nonneg_right hX hn.le).trans_eq ?_⟩
    unfold R C
    field_simp
  refine ⟨bound.mono fun _ h => h.1,?_⟩
  have hlim := ((((hψ.add hρ).const_mul (8*D*B)).add he).const_mul C)
  simp only [mul_zero,add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_
    (bound.mono fun _ h => h.2)
  filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le

theorem tilt_modulus (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    let Y n := fun ω => wordRecordModulus M F 1 n H (cutoffLocalizationRadius M n H ω) ω
    (∀ n, MemLp (Y n) 2 (ν n)) ∧
    Tendsto (fun n => lpNorm (Y n) 2 (ν n) / h n) atTop (𝓝 0) := by
  intro Y
  constructor
  · intro n
    apply MemLp.of_bound (C := 2*sqrt (population n)*(1+H)*2)
    · exact (measurable_wordRecordModulus_of_radius M hf hb 1 n hH
        (((measurable_scaledCurrentCutoffGrid M n H).add_const 1).div_const _)).aestronglyMeasurable
    · exact ae_of_all _ fun ω =>
        (Real.norm_of_nonneg (wordRecordModulus_bounds M hf hb 1 n hH _ ω).1).trans_le
          (wordRecordModulus_bounds M hf hb 1 n hH _ ω).2
  obtain ⟨W,hW,hX⟩ := tilt_orbit M hh hH hv
  obtain ⟨P,hP,hQ⟩ := tilt_cut M hh hH hv
  apply tendsto_order.2
  refine ⟨fun a ha => hh.pos.mono fun _ hn => ha.trans_le (div_nonneg lpNorm_nonneg hn.le), ?_⟩
  intro b hb'
  have htail : Tendsto (fun R : ℝ => 2*W*P/R) atTop (𝓝 0) :=
    Tendsto.const_div_atTop tendsto_id _
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and (htail.eventually_lt_const hb')).exists
  let δ n := 2*(R*h n)/sqrt (population n)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_div_assoc,mul_zero] using (hh.small.const_mul R).const_mul 2
  have hd' : ∀ᶠ n in atTop, 0 ≤ δ n := by
    filter_upwards [hh.pos] with n hn
    unfold δ
    positivity
  obtain ⟨hdet,hδ⟩ := tilt_difference M hh hH hv hf hb hd hd'
  have hlim := hδ.add_const (2*W*P/R)
  rw [zero_add] at hlim
  filter_upwards [hdet,hlim.eventually_lt_const hr,hX,hQ,hh.grow.eventually
    (eventually_ge_atTop 1)] with n hZ hn hx' hq' hh'
  let μ := ν n
  let Q := scaledCurrentCutoffGrid M n H
  let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F 1 n ω t
  let Z := wordRecordModulus M F 1 n H (δ n)
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hn' : 0 < h n := zero_lt_one.trans_le hh'
  have hR'' : 1 ≤ R*h n := one_le_mul_of_one_le_of_one_le hR hh'
  obtain ⟨hx,hxn⟩ := hx' F hf hb
  have hp := lpNorm_mul_four_four_le hx hq'.1
  have hpos (ω) : 0 ≤ X ω := Real.iSup_nonneg fun t => (wordOrbitRecord_bounds M hf hb 1 n ω t.2).1
  have hxy (ω) : ‖Y n ω‖ ≤ (Z + (2/(R*h n)) • (X*Q)) ω := by
    rw [Real.norm_of_nonneg (wordRecordModulus_bounds M hf hb 1 n hH _ ω).1]
    change Y n ω ≤ Z ω + (2/(R*h n))*(X ω*Q ω)
    by_cases hsmall : Q ω ≤ R*h n
    · apply (wordRecordModulus_mono M hf hb 1 n hH (η := δ n) (δ := cutoffLocalizationRadius M n H ω) ?_ ω).trans
      · exact le_add_of_nonneg_right (by positivity [hpos ω, scaledCurrentCutoffGrid_nonneg M n H ω])
      · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        change Q ω + 1 ≤ 2*(R*h n)
        linarith
    · have hy : Y n ω ≤ 2*X ω := by
        apply ciSup_le
        intro t
        exact (wordDifferenceRecord_le_twice_orbit M hf hb 1 _ n ω t.2.1).trans
          (mul_le_mul_of_nonneg_left (le_ciSup
            (f := fun s : ClockInterval H => wordOrbitRecord M F 1 n ω s)
            ⟨_,forall_mem_range.mpr fun s => (wordOrbitRecord_bounds M hf hb 1 n ω s.2).2⟩ t) (by norm_num))
      apply hy.trans (le_add_of_nonneg_of_le (wordRecordModulus_bounds M hf hb 1 n hH _ ω).1 ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ (zero_lt_one.trans_le hR'')]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (hpos ω)]
  have hc : 0 ≤ 2/(R*h n) := by positivity
  have hbound := (lpNorm_mono_real (hZ.add (hp.1.const_smul _)) hxy).trans
    (lpNorm_add_le (g := (2/(R*h n)) • (X*Q)) hZ (by norm_num))
  have hPQ : lpNorm (X*Q) 2 μ ≤ W*h n*(P*h n) := hp.2.trans
    (mul_le_mul_of_nonneg hxn hq'.2.1 lpNorm_nonneg (by positivity))
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc] at hbound
  apply lt_of_le_of_lt _ hn
  refine (div_le_div_of_nonneg_right (hbound.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPQ hc))) hn'.le).trans_eq ?_
  field_simp

end ParticleReview.Moderate
