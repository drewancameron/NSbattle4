module

public import ParticleModerateDriftTilt
public import BorelDriftLimit

/-! # Scaled trimming errors under changes of row law -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {h : ℕ → ℝ} {H : ℝ}
  {ν : ∀ n, Measure (Noise M.toSamplerData n)} [∀ n, IsProbabilityMeasure (ν n)]

omit [∀ n, IsProbabilityMeasure (ν n)] in
theorem tilt_orbit (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n in atTop, ∀ (F : Fin 1 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) →
      let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F 1 n ω t
      MemLp X 4 (ν n) ∧ lpNorm X 4 (ν n) ≤ W*h n := by
  obtain ⟨W,hW,hword⟩ := record_orbit M hh hH (orbital M hh hH) (order_pos h) hh.order_four
  obtain ⟨D,hD,hd⟩ := hv
  refine ⟨D*W*4,by positivity,?_⟩
  filter_upwards [hword,hd] with n hw hn
  intro F hF hb X
  obtain ⟨hm,hx⟩ := hw F hF hb 1
  obtain ⟨ht,ht'⟩ := hn 4 le_rfl hm
  exact ⟨ht,ht'.trans ((mul_le_mul_of_nonneg_left hx hD.le).trans_eq (by push_cast; ring))⟩

theorem tilt_cut (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ n in atTop,
      let Q := scaledCurrentCutoffGrid M n H
      MemLp Q 4 (ν n) ∧ lpNorm Q 4 (ν n) ≤ P*h n ∧
      MemLp Q 2 (ν n) ∧ lpNorm Q 2 (ν n) ≤ P*h n := by
  obtain ⟨W,hW,hword⟩ := tilt_orbit M hh hH hv
  refine ⟨W,hW,?_⟩
  filter_upwards [hword] with n hw
  intro Q
  obtain ⟨hm,hx⟩ := hw (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => abs_one.le)
  have hd (ω) : ‖Q ω‖ ≤
      ⨆ t : ClockInterval H, wordOrbitRecord M (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
    rw [Real.norm_of_nonneg (scaledCurrentCutoffGrid_nonneg M n H ω)]
    exact (scaledCurrentCutoffGrid_le_sup M n hH ω).trans
      (scaledCurrentCutoffSup_le_wordOrbitRecord M n hH ω)
  have hq := hm.mono' (measurable_scaledCurrentCutoffGrid M n H).aestronglyMeasurable
    (ae_of_all _ hd)
  have hb := (lpNorm_mono_real hm hd).trans hx
  refine ⟨hq,hb,hq.mono_exponent (by norm_num),?_⟩
  exact (ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : (2:ENNReal) ≤ 4))).trans hb

theorem tilt_trim (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν) :
    (∀ᶠ n in atTop, MemLp (gridTrimEnvelope M n H) 2 (ν n)) ∧
    Tendsto (fun n => lpNorm (gridTrimEnvelope M n H) 2 (ν n) / h n) atTop (𝓝 0) := by
  obtain ⟨P,hP,hq⟩ := tilt_cut M hh hH hv
  obtain ⟨D,hD,hd⟩ := hv
  let A := scaledAtom M H
  let C := exp (2*H)/2
  have he (n) : gridTrimEnvelope M n H =
      (C/sqrt (population n)) • (scaledCurrentCutoffGrid M n H * scaledCurrentCutoffGrid M n H) + A n := by
    funext ω
    simp only [gridTrimEnvelope,C,A,scaledAtom,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring
  have bound : ∀ᶠ n in atTop, MemLp (gridTrimEnvelope M n H) 2 (ν n) ∧
      lpNorm (gridTrimEnvelope M n H) 2 (ν n) / h n ≤
        (C*P^2)*(h n/sqrt (population n)) +
        D*(lpNorm (A n) (order h n) (runLaw M.toSamplerData n)/h n) := by
    filter_upwards [hh.pos,hq,hd] with n hn hq' ht
    have hmA : MemLp (A n) (order h n) (runLaw M.toSamplerData n) :=
      (lpNorm_scaled_historicalAtomMaximum_le_order M n (order h n) (order_pos h n) hH).1
    obtain ⟨hm,ha⟩ := ht 2 (by norm_num) hmA
    obtain ⟨hmQ,hQQ⟩ := lpNorm_mul_four_four_le hq'.1 hq'.1
    have hc : 0 ≤ C/sqrt (population n) := by unfold C; positivity
    have hsq := hQQ.trans (mul_self_le_mul_self lpNorm_nonneg hq'.2.1)
    rw [he]
    refine ⟨(hmQ.const_smul _).add hm, ?_⟩
    apply (div_le_div_of_nonneg_right (lpNorm_add_le (hmQ.const_smul _) (by norm_num)) hn.le).trans
    rw [lpNorm_const_smul,coe_nnnorm, Real.norm_of_nonneg hc]
    refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hsq hc) ha) hn.le).trans_eq ?_
    have hN : 0 < sqrt (population n) := by unfold population; positivity
    field_simp
  refine ⟨bound.mono fun _ h => h.1,?_⟩
  have hlim := (hh.small.const_mul (C*P^2)).add
    ((atom_limit M hh hH (order_pos h) hh.order_four).const_mul D)
  simp only [mul_zero,add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_
    (bound.mono fun _ h => h.2)
  filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le

theorem tilt_class (hh : Scale h) (hH : 0 ≤ H) (hv : Tilt (runLaw M.toSamplerData) h ν)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    let E := fun n => centeredClassError M n H (2*(a n)^2) 2
    (∀ᶠ n in atTop, MemLp (E n) 2 (ν n)) ∧
    Tendsto (fun n => lpNorm (E n) 2 (ν n) / h n) atTop (𝓝 0) := by
  intro E
  obtain ⟨P,hP,hq⟩ := tilt_cut M hh hH hv
  obtain ⟨het,ht⟩ := tilt_trim M hh hH hv
  let U n := 4*exp (2*H)*(a n)^2
  have bound : ∀ᶠ n in atTop, MemLp (E n) 2 (ν n) ∧
      lpNorm (E n) 2 (ν n) / h n ≤ U n*(P+1) +
        2*H*(lpNorm (gridTrimEnvelope M n H) 2 (ν n) / h n) + 12*H/h n := by
    filter_upwards [hh.grow.eventually (eventually_ge_atTop 1),hq,het] with n hn hq' ht'
    let u := 1/sqrt (population n)
    let Q := scaledCurrentCutoffGrid M n H
    let X := Q + fun _ => u
    have hn' : 0 < h n := zero_lt_one.trans_le hn
    have hu : 0 ≤ u := by unfold u; positivity
    have hu' : u ≤ 1 := by
      have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le zero_lt_one (by simpa using sqrt_le_sqrt hN) |>.trans (by simp)
    have hx : MemLp X 2 (ν n) := hq'.2.2.1.add (memLp_const _)
    have bx : lpNorm X 2 (ν n) ≤ P*h n + h n := by
      refine (lpNorm_add_le hq'.2.2.1 (by norm_num) (g := fun _ => u)).trans ?_
      simpa [Real.norm_of_nonneg hu] using add_le_add hq'.2.2.2 (hu'.trans hn)
    have he : E n = U n • X + (2*H) • gridTrimEnvelope M n H + fun _ => 12*H*u := by
      funext ω
      simp only [E,U,X,Q,u,centeredClassError,gridTrimEnvelope,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    have hX := hx.const_smul (U n)
    have hY := ht'.const_smul (2*H)
    refine ⟨(hX.add hY).add (memLp_const _),?_⟩
    apply (div_le_div_of_nonneg_right ((lpNorm_add_le (hX.add hY) (by norm_num)).trans
      (add_le_add (lpNorm_add_le hX (by norm_num)) le_rfl)) hn'.le).trans
    have hU : 0 ≤ U n := by unfold U; positivity
    have hc : lpNorm (fun _ : Noise M.toSamplerData n => 12*H*u) 2 (ν n) ≤ 12*H := by
      simpa [Real.norm_of_nonneg (show 0 ≤ 12*H*u by positivity)] using
        mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 12*H)
    rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,
      Real.norm_of_nonneg hU,Real.norm_of_nonneg (show 0 ≤ 2*H by positivity)]
    refine (div_le_div_of_nonneg_right (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left bx hU) le_rfl) hc) hn'.le).trans_eq ?_
    field_simp
  refine ⟨bound.mono fun _ h => h.1,?_⟩
  have hlim := ((((ha.pow 2).const_mul (4*exp (2*H))).mul_const (P+1)).add
    (ht.const_mul (2*H))).add (Tendsto.const_div_atTop hh.grow (12*H))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_
    (bound.mono fun _ h => h.2)
  filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le

end ParticleReview.Moderate
