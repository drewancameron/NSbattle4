module

public import ParticleMeshHitLinear
import all ParticleMeshHitLinear

/-! # Physical time as a sum of evidence noise and a mesh likelihood error -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p : ℝ}

private theorem mesh_time_algebra {X Z L m J R ε T : ℝ}
    (he : log X - log Z = T + log L - log m)
    (hx : |R * (log X - log Z - (X-Z)/Z)| < ε/4)
    (hl : |R * (log L - (L-1))| < ε/4)
    (hm : |R * (log m - (m-1))| < ε/4)
    (hj : |R * (L-J)| < ε/4) :
    |R * (T - (X-Z)/Z - (m-J))| < ε := by
  apply abs_lt.mpr
  constructor <;> linarith only [abs_lt.mp hx,abs_lt.mp hl,abs_lt.mp hm,abs_lt.mp hj,
    congrArg (R * ·) he]

/-- No density expansion is needed for this version. Both the mesh
likelihood and the normalized strict remainder use the original noise. -/
theorem mesh_time_linear (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hp : 0 < p) (hhalf : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω -
        (normalizedRemainder M δ n ω - M.evidence) / M.evidence -
        (fluidLiveMean M (t n) M.likelihood -
         liveMean M.toSamplerData n ω (meshIndex (ρ * M.evidence) n) M.likelihood))|})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  have hh : 0 < η/4 := by positivity
  have he : 0 < ε/4 := by positivity
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  obtain ⟨A,hA,_,ha⟩ := gaussian_stop_cutoff_population M (ρ+1) hh
  obtain ⟨B,_,hb⟩ := gaussian_mesh_cutoff_population M (ρ*M.evidence) hh
  obtain ⟨C,hC,hc⟩ := mesh_remainder_tight M hδ hhalf hh
  obtain ⟨D,hD,hd⟩ := peak_oscillation_power M hpeak
  let U := max (max A B) (ρ * M.evidence + 1)
  have hU : 0 < U := (hA.trans_le (le_max_left ..)).trans_le (le_max_left ..)
  let L := D * U^p
  have hL : 0 < L := by unfold L; positivity
  have hg := meshIndex_hit M hδ hr hρ (div_pos he hL)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hU' : Tendsto (fun n => U / population n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hN.const_div_atTop U,Eventually.of_forall fun n =>
      show 0 < U / population n by unfold population; positivity⟩
  have hu := mesh_crossing_mass M hδ hρ ht
  filter_upwards [ha,hb,hρ.eventually_le_const (lt_add_one ρ),hg.eventually_lt_const hh,
    hu.eventually_le_const (lt_add_one _),hU'.eventually hd,mesh_log_uniform hz hC he hp,
    mesh_log_uniform zero_lt_one hL he hp] with n han hbn hn hgn hun hdn hxn hln
  have hN' : 0 < population n := by unfold population; positivity
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add (han (hδ n) hn) hbn))
        (hc n))) hgn).trans_eq (by ring)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hbad
  have hj := (lt_of_not_ge fun h => hbad (Or.inl (Or.inl h))).trans_le
    (div_le_div_of_nonneg_right (show A ≤ U from (le_max_left ..).trans (le_max_left ..)) hN'.le)
  have hk := (lt_of_not_ge fun h => hbad (Or.inl (Or.inr h))).trans_le
    (div_le_div_of_nonneg_right (show B ≤ U from (le_max_right ..).trans (le_max_left ..)) hN'.le)
  have hx := hxn _ (le_of_not_gt fun h => hbad (Or.inr h.le))
  have hR := rpow_pos_of_pos hN' p
  have hscale : (population n)^p * (D * (U / population n)^p) = L := by
    rw [Real.div_rpow hU.le hN'.le]
    unfold L
    field_simp
  have hm := peak_mean_bound (ht n).1.le
    ((le_div_iff₀' hN').mpr (hun.trans (le_max_right ..))) hdn
  obtain ⟨hl,hgap⟩ := likelihood_mesh_gap M n _ _ ω (by positivity) hdn hj hk
  have hm' := hln _ ((mul_le_mul_of_nonneg_left
    (show |fluidLiveMean M (t n) M.likelihood - 1| ≤ D * (U / population n)^p by
      rw [abs_of_nonpos (sub_nonpos.mpr hm.2)]; linarith only [hm.1]) hR.le).trans_eq hscale)
  have hl' := hln _ ((mul_le_mul_of_nonneg_left hl hR.le).trans_eq hscale)
  rw [log_one,sub_zero,div_one] at hm' hl'
  have hmpos : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (exp_pos _)
  have hlog : log (normalizedRemainder M δ n ω) - log M.evidence =
      t n - firstHitTime M (δ n) n ω + log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood) :=
    log_weight_time M hδ ht n ω (stopMean_pos M δ n ω)
  rw [log_div (stopMean_pos M δ n ω).ne' hmpos.ne',← add_sub_assoc] at hlog
  by_contra hsmall
  have hdist := (lt_div_iff₀' hL).mp (lt_of_not_ge hsmall)
  have hJ := mul_le_mul_of_nonneg_left hgap hR.le
  rw [← mul_assoc,hscale,← abs_of_pos hR,← abs_mul] at hJ
  exact (mesh_time_algebra hlog hx hl' hm' (hJ.trans_lt hdist)).not_ge hω

end ParticleReview.Shrinking
