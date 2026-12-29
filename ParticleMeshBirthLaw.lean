module

public import ParticleMeshBirthSplit
import ParticleLateTransferChar
import RefreshGaussianRows
import StoppingMeasurability

/-! # Integrated rare birth error on a fixed prefix

For the original Gaussian walk, sum absolute prediction errors over
the whole prefix before passing to the limit. The moving strict cut is
at a/N and all repeated live labels contribute to the copy term. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a ε : ℝ} {m : Point d} {n : ℕ}

theorem meshRate_integrable (M : Model d) (m : Point d) (a : ℝ) (n k : ℕ) :
    Integrable (fun ω => meshRate M m a n ω k) (runLaw M.toSamplerData n) := by
  have hi : Integrable (fun ω => (RefreshSchedule.gaussian M).liveMean n ω k
      (rankMark M (a/population n))) (runLaw M.toSamplerData n) := by
    have hm : Measurable (fun ω => (RefreshSchedule.gaussian M).liveMean n ω k
        (rankMark M (a/population n))) := by
      simp only [RefreshSchedule.gaussian_liveMean]
      exact measurable_liveMean _ _ _ (rankMark_measurable M _)
    exact .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω =>
      abs_liveMean (.gaussian M) (rankMark_bound M _) n ω k)
  exact (hi.const_mul _).add (integrable_const _)

private theorem cap_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {B : ℝ}
    (h : L2Cap μ X B) (hx : ∀ ω, 0 ≤ X ω) : (∫ ω, X ω ∂μ) ≤ B := by
  obtain ⟨V,hV,hb,hv⟩ := h
  exact (integral_mono_of_nonneg (ae_of_all _ hx) (hV.integrable (by norm_num)).norm
    (ae_of_all _ fun ω => (hv ω).trans (le_abs_self _))).trans
    ((late_integral_norm_le hV).trans hb)

private theorem scaled_live {S : RefreshSchedule M} {A B : ℝ}
    (h : TotalControl S n A) (k : ℕ) {D : Point d → ℝ} (hD : Measurable D)
    (hB : 0 < B) (bd : ∀ x, |D x| ≤ B) :
    L2Cap (runLaw M.toSamplerData n) (fun ω =>
      |remainingWeight n k * S.liveMean n ω k D -
        ∫ x, cutTest M (remainingWeight n k) D x ∂M.prior|) (B*(A+A)) := by
  let g := fun x => D x/B
  have bg (x) : |g x| ≤ 1 := by unfold g; rw [abs_div,abs_of_pos hB]; exact (div_le_one hB).mpr (bd x)
  apply ((h.live (hD.div_const B) bg k).mul hB.le).upper
  intro ω
  have hcut (x) : cutTest M (remainingWeight n k) g x =
      cutTest M (remainingWeight n k) D x/B := by unfold cutTest g; split <;> simp
  have hl : S.liveMean n ω k g = S.liveMean n ω k D / B := by
    simp only [g,RefreshSchedule.liveMean,← Finset.sum_div]
    ring
  change _ ≤ B*|remainingWeight n k*S.liveMean n ω k g -
    ∫ x, cutTest M (remainingWeight n k) g x ∂M.prior|
  simp_rw [hcut,hl,integral_div,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hB,
    mul_div_cancel₀ _ hB.ne',le_refl]

private theorem mesh_frozen_estimate (hm : M.V m = 0) (ha : 0 < a) (J : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (completed n J), ∫ ω,
        |meshFrozen M a n ω k - meshRate M m a n ω k| ∂runLaw M.toSamplerData n) ≤
          B*ε+C/sqrt (population n) := by
  obtain ⟨A,hA,ha'⟩ := gaussian_total_control M
  obtain ⟨D,hD,hd⟩ := meshCount_majorant M ha.le J
  obtain ⟨C,hC,hc⟩ := mesh_frozen_split M
  let P := (J:ℝ)*(D+exp J*a)
  let Q := (J:ℝ)*exp J*C*a*(A+A)
  refine ⟨P,Q,by unfold P; positivity,by unfold Q; positivity,?_⟩
  intro ε he
  obtain ⟨b,hb,hhold⟩ := mesh_holding_uniform hm J he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(hN.const_div_atTop a).eventually_le_const
    (show 0 < min b (exp (-(J:ℝ))) by positivity)] with n hn
  obtain ⟨ht,hv⟩ := le_min_iff.mp hn
  let N := population n
  let R := sqrt N
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let t := a/N
  let j := completed n J
  have hp : 0 < N := by unfold N population; positivity
  have hR : 0 < R := by unfold R; positivity
  have ht' : 0 < t := div_pos ha hp
  obtain ⟨V,hV,hv',hv''⟩ := hd n ((div_le_one hp).mp (hv.trans (exp_le_one_iff.mpr (by simp))))
  let Y := ε*(D/N) + exp J * (C*t*(A/R+A/R) + ε*t)
  have hj : (j:ℝ) ≤ N*J := Nat.floor_le (by positivity)
  have hi (k : ℕ) (hk : k ∈ Finset.range j) :
      (∫ ω, |meshFrozen M a n ω k - meshRate M m a n ω k| ∂μ) ≤ Y := by
    have hk' : k ≤ j := (Finset.mem_range.mp hk).le
    have hs : (k:ℝ)/N ∈ Icc (0:ℝ) J := ⟨by positivity,
      (div_le_iff₀' hp).mpr ((Nat.cast_le.mpr hk').trans hj)⟩
    have hw : exp (-(J:ℝ)) ≤ remainingWeight n k := by
      rw [← remainingWeight_integer n J]
      exact Small.weight_anti n hk'
    obtain ⟨g,hg,bg,hu⟩ := hc m n k ha.le (hv.trans hw) (fun x hx =>
      hhold _ hs x (hx.trans_le ht))
    have hcount : L2Cap μ (fun ω => S.liveMean n ω k (rankMark M t)) (D/N) := by
      rw [div_eq_inv_mul D N]
      have hh : L2Cap μ (fun ω => N*S.liveMean n ω k (rankMark M t)) D :=
        ⟨V,hV,hv',fun ω => hv'' ω k hk'⟩
      apply (hh.mul (inv_nonneg.mpr hp.le)).upper
      intro ω
      rw [inv_mul_cancel_left₀ hp.ne']
    have hacc := scaled_live (ha' n) k hg (mul_pos hC ht') bg
    have hcap := (hcount.mul he.le).add
      ((hacc.add (L2Cap.const μ (mul_nonneg he.le ht'.le))).mul (exp_pos (J:ℝ)).le)
    refine cap_mean (hcap.upper ?_) (fun _ => abs_nonneg _)
    intro ω
    apply (hu ω).trans
    apply add_le_add le_rfl
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [exp_neg] at hw
    exact (inv_le_comm₀ (exp_pos _) (show 0 < remainingWeight n k from exp_pos _)).mp hw
  apply (Finset.sum_le_sum hi).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hj (show 0 ≤ Y by unfold Y; positivity)).trans_eq
  change N*J*Y = P*ε+Q/R
  unfold Y P Q t
  field_simp
  ring

/-- Integrated absolute error for the conditional birth probability in
the strict rank cut at a/N. The order used to select the victim is
already revealed in the prediction. -/
theorem mesh_birth_error (hm : M.V m = 0) (ha : 0 < a) (J : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∫ ω,
      |meshPrediction M a n ω k - meshRate M m a n ω k| ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) := by
  obtain ⟨A,_,hA⟩ := mesh_freeze_bound M ha.le J
  obtain ⟨B,C,hB,_,hb⟩ := mesh_frozen_estimate hm ha J
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro η hη
  let ε := (η/2)/(B+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : B*ε ≤ η/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : B+1 ≠ 0))
  filter_upwards [hb ε he,(hN.const_div_atTop a).eventually_le_const (exp_pos (-(J:ℝ))),
    ((tendsto_sqrt_atTop.comp hN).const_div_atTop (A+C)).eventually_lt_const
      (half_pos hη)] with n h₁ h₂ h₃
  have hl : A/sqrt (population n) + (B*ε+C/sqrt (population n)) < η := by
    change (A+C)/sqrt (population n) < η/2 at h₃
    rw [add_div] at h₃
    linarith only [he',h₃]
  apply lt_of_le_of_lt _ ((add_le_add (hA n h₂) h₁).trans_lt hl)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hi := ((meshPrediction_integrable M a n k).sub (meshFrozen_integrable M a n k)).abs
  have hj := ((meshFrozen_integrable M a n k).sub (meshRate_integrable M m a n k)).abs
  simp only [Pi.sub_apply] at hi hj
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
    (ae_of_all _ fun ω => abs_sub_le _ (meshFrozen M a n ω k) _)

end ParticleReview.Shrinking
