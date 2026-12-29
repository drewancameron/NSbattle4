module

public import ParticleFloorBudget
import all ParticleAdaptiveRemainder

/-! # Historical maxima and the terminal source remainder

Use one positive bound simultaneously for the observed and predictable
means at every earlier event. The one random weight is the historical
record of the inverse density power at the last event. Only its p-th
moment enters. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {m H θ : ℝ} {p : ℕ}

/-- Every θ in (0,1] with pθ < 2/(d+2) is admissible.
The constant is uniform over all rows, family sizes, tests and prior means. -/
theorem floorFamily_majorant (hm : 0 < m) (hS : InGaussianFloor M S m)
    (hH : 0 ≤ H) (hp : 0 < p) (ht : θ ∈ Ioc (0:ℝ) 1) (hu : (p:ℝ)*θ < 2/((d:ℝ)+2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → Point d → ℝ),
    (∀ i, Measurable (w i)) → (∀ i, 0 ≤ w i) → (∀ i x, w i x ≤ 4) →
    ∀ {a : ℝ}, (∀ i, (∫ x, w i x ∂M.prior) ≤ a) →
    let μ := runLaw M.toSamplerData n
    let N := population n
    ∃ Y : Noise M.toSamplerData n → ℝ, MemLp Y p μ ∧
      lpNorm Y p μ ≤ K * (a^θ + (log (3*(Fintype.card ι : ℝ)) + p)/N) ∧
      ∀ ω i k, k ≤ ⌈N*H⌉₊ →
        S.recordMean n ω k (w i) + S.predictableMean n ω k (w i) ≤ Y ω := by
  obtain ⟨C,hC,hW⟩ := S.floorWeight_history hS ht.1 hH hp hu
  obtain ⟨D,hD,hf⟩ := S.floor_predict hm hS ht
  let L := 3 * exp (2 * (2*H+1))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L*(20+D*C),by positivity,?_⟩
  intro n ι _ _ w hw hn hb a ha μ N
  let J := ⌈N*H⌉₊
  have hN : 0 < N := by unfold N population; positivity
  let W (ω : Noise M.toSamplerData n) := S.recordMean n ω J (floorWeight M θ)
  have hw0 (ω) : 0 ≤ W ω :=
    S.recordMean_nonneg n ω J (fun x => (floorWeight_pos M θ x).le)
  obtain ⟨hmem,hbW⟩ := hW n J (Nat.ceil_le_floor_add_one _)
  have hwb i x : |w i x| ≤ 4 := (abs_of_nonneg (hn i x)).trans_le (hb i x)
  obtain ⟨U,hu0,huM,huB,hcross⟩ := S.sourceBernstein_family n J p hp w hw hwb
    (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  let h := log (3*(Fintype.card ι : ℝ)) + p
  have hc : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hU : lpNorm U p μ ≤ h := by
    apply huB.trans
    exact add_le_add (log_le_log (by positivity) (by linarith)) le_rfl
  have h0 := lpNorm_nonneg.trans hU
  have ha0 : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have ht0 : 0 ≤ a^θ := Real.rpow_nonneg ha0 _
  let Y := L • (((fun _ : Noise M.toSamplerData n => 4*a^θ) + (D*a^θ) • W) + (16/N) • U)
  have h1 : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  have hX : MemLp ((fun _ : Noise M.toSamplerData n => 4*a^θ) + (D*a^θ) • W) p μ :=
    (memLp_const _).add (hmem.const_smul _)
  refine ⟨Y,(hX.add (huM.const_smul _)).const_smul _,?_,?_⟩
  · unfold Y
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hL.le,mul_assoc L]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply (lpNorm_add_le hX h1).trans
    apply (add_le_add (lpNorm_add_le (memLp_const (4*a^θ)) h1) le_rfl).trans
    rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ 4*a^θ),lpNorm_const_smul,lpNorm_const_smul,
      coe_nnnorm,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ D*a^θ),
      Real.norm_of_nonneg (by positivity : 0 ≤ 16/N)]
    have hmul := mul_le_mul_of_nonneg_left hbW (by positivity : 0 ≤ D*a^θ)
    have hmul' := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 16/N)
    refine (add_le_add (add_le_add le_rfl hmul) hmul').trans ?_
    change 4*a^θ+D*a^θ*C+16/N*h ≤ (20+D*C)*(a^θ+h/N)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    nlinarith [show 0 ≤ h/N by positivity,show 0 ≤ D*C*(h/N) by positivity]
  intro ω i k hk
  let v := ∫ x, w i x ∂M.prior
  have hv : 0 ≤ v := integral_nonneg (hn i)
  have hv' : v ≤ 4*a^θ := by
    rcases le_total a 1 with ha1|ha1
    · have hx : a ≤ a^θ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' ha0 ha1 ht.1.le ht.2
      exact (ha i).trans (hx.trans (by linarith))
    · have hv4 : v ≤ 4 := by
        simpa using integral_mono_of_nonneg (μ := M.prior) (ae_of_all _ (hn i))
          (integrable_const (4:ℝ)) (ae_of_all _ (hb i))
      exact hv4.trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow ha1 ht.1.le))
  have hvθ := Real.rpow_le_rpow hv (ha i) ht.1.le
  have hA : 0 ≤ D*v^θ*W ω := mul_nonneg (by positivity) (hw0 ω)
  have hh := S.floor_budget n J hH le_rfl ω (hw i) (hn i) (hb i) (hu0 ω) hA
    (fun j hj => hf n j J hj ω _ (hw i) (hn i) (hb i)) (hcross ω i) k hk
  refine hh.trans ?_
  change L * (v+D*v^θ*W ω+16*U ω/N) ≤ L * (4*a^θ+D*a^θ*W ω+16/N*U ω)
  rw [div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv'
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvθ hD.le) (hw0 ω))) le_rfl) hL.le

/-- A positive bracket width bounds every smaller payoff on the same row.
No common exceptional set over uncountably many functions is needed. -/
theorem floor_remainder (n : ℕ) (hH : 0 ≤ H) (ω : Noise M.toSamplerData n)
    {g w : Point d → ℝ} (hg : Measurable g) (hw : Measurable w) (hn : 0 ≤ g)
    (hle : g ≤ w) (hb : ∀ x, w x ≤ 4) {Y : ℝ}
    (hy : ∀ k ≤ ⌈population n * H⌉₊, S.recordMean n ω k w + S.predictableMean n ω k w ≤ Y) :
    supError H (S.interpolatedSource n g) ω ≤ sqrt (population n) * Y := by
  have hN : 0 < population n := by unfold population; positivity
  apply S.source_sup_le_of_knots n hH g ω
  intro k hk
  rw [numerator_eq_predictableMean,abs_mul,abs_of_pos hN,div_le_iff₀ (sqrt_pos.mpr hN),
    mul_right_comm (sqrt _),← sq,sq_sqrt hN.le]
  apply mul_le_mul_of_nonneg_left _ hN.le
  obtain ⟨hp,hp'⟩ := S.predictableMean_compare n k ω hg hw hn hle hb
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (S.recordMean_nonneg n ω k hn),abs_of_nonneg hp]
  exact (add_le_add (S.mean_mono_test n ω k hle) hp').trans (hy k hk)

end ParticleReview.AdaptiveRule
