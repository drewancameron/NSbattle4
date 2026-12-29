module

public import ParticleFloorMax
import all RefreshSourceConcentration
import ParticleAdaptiveSourceHigher

/-! # Finite-family source estimate without an upper covariance bound

Apply the simultaneous Bernstein inequality with a deterministic tilt
chosen from an Lᵖ bound on the variance budget. G4.15 then has σ^θ
instead of σ, with the same logarithmic cost in the family size.
The initial sample has variance N times its prior variance. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {m H θ : ℝ} {p : ℕ}

private theorem source_of_budget (n : ℕ) (hH : 0 ≤ H) (hp : 0 < p)
    {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ 2)
    {Y : Noise M.toSamplerData n → ℝ} (hy : MemLp Y p (runLaw M.toSamplerData n))
    {v : ℝ} (hv : 0 < v) (hyv : lpNorm Y p (runLaw M.toSamplerData n) ≤ v)
    (hvar : ∀ ω i k, k ≤ ⌈population n * H⌉₊ → S.sourceVarianceProxy n k (f i) ω ≤ Y ω) :
    let μ := runLaw M.toSamplerData n
    let N := population n
    let h := log (3*(Fintype.card ι : ℝ)) + p
    MemLp (S.sourceTestMaximum n H f) p μ ∧
      lpNorm (S.sourceTestMaximum n H f) p μ ≤ (sqrt (2*(N*v)*h) + 4*2*h) / sqrt N := by
  classical
  intro μ N h
  let J := ⌈N*H⌉₊
  let X := S.sourceTestMaximum n H f
  let A := sqrt (2*(N*v)*h) + 4*2*h
  have hN : 0 < N := by unfold N population; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hc : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hh : 0 < h := add_pos_of_nonneg_of_pos (log_nonneg (by linarith)) (by positivity)
  obtain ⟨t,ht,hs,ha⟩ := RefreshSchedule.bernstein_tilt (b := 2*2) (mul_pos hN hv)
    (by norm_num) hh
  let c := bernsteinCoeff t 2
  have hcoef : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  change h ≤ t * (sqrt (2*(N*v)*h)+2*(2*2)*h) - c*(N*v) at ha
  rw [show (2:ℝ)*(2*2) = 4*2 by norm_num] at ha
  change h ≤ t*A - c*(N*v) at ha
  have ht' : 0 < t := ht.lt_of_ne (by
    intro hzero
    rw [← hzero,zero_mul] at ha
    linarith [mul_nonneg hcoef (mul_pos hN hv).le])
  obtain ⟨U,_,hu,hub,hcross⟩ := S.sourceBernstein_family n J p hp f hf hb ht hs
  have hu' : lpNorm U p μ ≤ h :=
    hub.trans (add_le_add (log_le_log (by positivity) (by linarith)) le_rfl)
  let Z := (t * sqrt N)⁻¹ • (U + (c*N) • Y)
  have hZ : MemLp Z p μ := (hu.add (hy.const_smul _)).const_smul _
  have hz (ω) : ‖X ω‖ ≤ Z ω := by
    have hx : 0 ≤ X ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
      (Real.iSup_nonneg fun _ => abs_nonneg _)
    rw [Real.norm_of_nonneg hx]
    apply Finset.sup'_le
    intro i _
    apply S.source_sup_le_of_knots n hH (f i) ω
    intro k hk
    change |S.sourceNumerator n (f i) k ω| / sqrt N ≤
      (t*sqrt N)⁻¹ * (U ω + c*N*Y ω)
    rw [le_inv_mul_iff₀ (by positivity),mul_assoc,mul_div_cancel₀ _ hroot.ne',mul_assoc c]
    exact (hcross ω i k hk).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hvar ω i k hk) hN.le) hcoef))
  have hm : Measurable X := by
    let W i := supError H (S.interpolatedSource n (f i))
    have hw (i) : Measurable (W i) := S.measurable_interpolatedSource_sup n hH (hf i) (hb i)
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hw i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty W ω).symm
  refine ⟨hZ.mono' hm.aestronglyMeasurable (ae_of_all _ hz),
    (lpNorm_mono_real hZ hz).trans ?_⟩
  have h1 : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  unfold Z
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ (t*sqrt N)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  apply (lpNorm_add_le hu h1).trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ c*N)]
  refine (add_le_add hu' (mul_le_mul_of_nonneg_left hyv (by positivity))).trans ?_
  change h + c*N*v ≤ t*sqrt N*(A/sqrt N)
  rw [mul_assoc t,mul_div_cancel₀ _ hroot.ne',mul_assoc c]
  exact le_sub_iff_add_le.mp ha

/-- Raw variance II.3. For each order there is an exponent and one
pair of estimates for the entire deterministic class of finite families. -/
theorem floorFamilyBounds (hm : 0 < m) (hS : InGaussianFloor M S m)
    (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ θ : ℝ, Nonempty (S.FloorFamilyBounds H θ p) := by
  obtain ⟨θ,ht0,ht⟩ := exists_between (show (0:ℝ) < min 1 (2/((d:ℝ)+2)/p) by positivity)
  have ht' := lt_min_iff.mp ht
  have hu : (p:ℝ)*θ < 2/((d:ℝ)+2) := (lt_div_iff₀' (by positivity : 0 < (p:ℝ))).mp ht'.2
  obtain ⟨K,hK,h⟩ := S.floorFamily_majorant hm hS hH hp ⟨ht0,ht'.1.le⟩ hu
  let L := max (sqrt (2*(1+2*K))) (sqrt (2*K)+4)
  have hL : 0 ≤ L := (sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨θ,⟨⟨max K (2*L),lt_of_lt_of_le hK (le_max_left _ _),⟨ht0,ht'.1.le⟩,?_,?_⟩⟩⟩
  · intro n ι _ _ w hw hn hb a ha μ N
    have hb' i x := (hb i x).trans (by norm_num : (2:ℝ) ≤ 4)
    obtain ⟨Y,hy,hyb,hh⟩ := h n w hw hn hb' ha
    have ha' := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
    have hcard : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    have hl : 0 ≤ log (3*(Fintype.card ι:ℝ)) := log_nonneg (by linarith)
    have hN : 0 < N := by unfold N population; positivity
    refine ⟨Y,hy,hyb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,?_⟩
    · intro ω i
      exact le_trans (le_add_of_nonneg_right
        (S.predictableMean_compare n _ ω (hw i) (hw i) (hn i) le_rfl (hb i)).1)
        (hh ω i _ le_rfl)
    · intro ω i g hg hg0 hgw
      exact S.floor_remainder n hH ω hg (hw i) hg0 hgw (hb' i) (hh ω i)
  intro n ι _ _ f hf hb σ hσ μ x
  let N := population n
  let P := (σ^θ)^2
  let w i z := (f i z)^2
  have hN : 0 < N := by unfold N population; positivity
  have hσ0 := lpNorm_nonneg.trans (hσ (Classical.arbitrary ι))
  have hP : 0 ≤ P := sq_nonneg _
  have hcard : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hx : 0 < x := add_pos_of_nonneg_of_pos (log_nonneg (by linarith)) (by positivity)
  have hw (i) : (∫ z, w i z ∂M.prior) ≤ σ^2 := by
    unfold w
    rw [← lpNorm_two_sq_eq_integral_sq _ (hf i)]
    exact pow_le_pow_left₀ lpNorm_nonneg (hσ i) _
  have hb' i z : w i z ≤ 4 := by
    unfold w
    exact (sq_le_sq.mpr ((hb i z).trans (le_abs_self _))).trans (by norm_num)
  obtain ⟨Y,hy,hyb,hh⟩ := h n w (fun i => (hf i).pow_const 2)
    (fun _ _ => sq_nonneg _) hb' hw
  let v := (1+2*K)*P + K*2^2*x/N
  have hv : 0 < v := by unfold v; positivity
  have he : (σ^2)^θ = P := by
    unfold P
    rw [← Real.rpow_natCast_mul hσ0,← Real.rpow_mul_natCast hσ0,mul_comm]
  rw [he] at hyb
  have hv' : lpNorm Y p μ ≤ v := by
    apply hyb.trans
    change K*(P+x/N) ≤ (1+2*K)*P + K*2^2*x/N
    rw [mul_div_assoc]
    nlinarith [mul_nonneg hK.le hP,show 0 ≤ K*(x/N) by positivity]
  have hV (ω i k) (hk : k ≤ ⌈N*H⌉₊) : S.sourceVarianceProxy n k (f i) ω ≤ Y ω :=
    (S.proxy_le_predictableMean n k ω (hf i)).trans ((le_add_of_nonneg_left
      (S.recordMean_nonneg n ω k (f := w i) (fun _ => sq_nonneg _))).trans (hh ω i k hk))
  obtain ⟨hm',hbound⟩ := S.source_of_budget n hH hp f hf hb hy hv hv' hV
  refine ⟨hm',hbound.trans ?_⟩
  have ht := RefreshSchedule.source_threshold_le hN hK.le hP (by norm_num : (0:ℝ) ≤ 2) hx.le
  refine ht.trans ?_
  change L * (sqrt ((σ^θ)^2) * sqrt x + 2*x/sqrt N) ≤
    max K (2*L) * (σ^θ * sqrt x + x/sqrt N)
  rw [sqrt_sq (Real.rpow_nonneg hσ0 _),mul_div_assoc]
  exact le_trans (by nlinarith [show 0 ≤ L * (σ^θ * sqrt x) by positivity])
    (mul_le_mul_of_nonneg_right (le_max_right K (2*L)) (by positivity))

end ParticleReview.AdaptiveRule
