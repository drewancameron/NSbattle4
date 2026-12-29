module

public import ParticleMeshCrossBound
public import ParticleMeshFlowAnalysis
public import ParticleMeshFlowDriftEvent

/-! # Vanishing mixed variation on disjoint rank intervals

Both transforms are read on the very same Gaussian row. The estimate
controls the sum of products of absolute increments, so it also controls
all partial sums and requires no martingale cancellation. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) {l a b c t u : ℝ}

private theorem meshInterval_increment (hla : l ≤ a) (J : ℕ) (ht : 0 ≤ t) (n k : ℕ) :
    let F := meshIntervalFlow M x l a J t n
    Measurable (fun ω => ‖(F (k+1) - F k) ω‖) ∧ ∀ ω, ‖(F (k+1) - F k) ω‖ ≤ 2 := by
  intro F
  have hm (i : ℕ) : Measurable (F i) :=
    (meshIntervalFlow_adapted M x l a J t n i).mono ((completedFiltration M.toSamplerData n).le i) le_rfl
  have hb := meshIntervalFlow_bound M x l a J t (meshLog_nonneg M x J ht)
    (fun _ hs => meshImm_nonneg M x (sub_nonneg.mpr hla) J ht hs) n
  exact ⟨((hm (k+1)).sub (hm k)).norm,fun ω =>
    (norm_sub_le _ _).trans ((add_le_add (hb (k+1) ω) (hb k ω)).trans (by norm_num))⟩

theorem meshIntervalFlow_cross_bound (hl : 0 ≤ l) (hla : l ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (J : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (completed n J), ∫ ω,
        ‖(meshIntervalFlow M x l a J t n (k+1) - meshIntervalFlow M x l a J t n k) ω‖ *
        ‖(meshIntervalFlow M x b c J u n (k+1) - meshIntervalFlow M x b c J u n k) ω‖
        ∂runLaw M.toSamplerData n) ≤ C / population n := by
  have ha := hl.trans hla
  have hc := (ha.trans hab).trans hbc
  obtain ⟨A,hA,hf⟩ := meshFlow_variation_event (l := l) (a := a)
    (meshLog_nonneg M x J ht) (fun _ hs => meshImm_nonneg M x (sub_nonneg.mpr hla) J ht hs)
    (meshFlow_step M x (sub_nonneg.mpr hla) J ht)
  obtain ⟨B,hB,hg⟩ := meshFlow_variation_event (l := b) (a := c)
    (meshLog_nonneg M x J hu) (fun _ hs => meshImm_nonneg M x (sub_nonneg.mpr hbc) J hu hs)
    (meshFlow_step M x (sub_nonneg.mpr hbc) J hu)
  obtain ⟨D,hD,hd⟩ := meshCross_majorant M ha hc J
  let R := (J:ℝ)*A*B+A+B
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨R * D,mul_nonneg hR hD,?_⟩
  filter_upwards [hd,hf,hg] with n hn hf' hg'
  obtain ⟨U,hi,hint,hU⟩ := hn
  let μ := runLaw M.toSamplerData n
  let F := meshIntervalFlow M x l a J t n
  let G := meshIntervalFlow M x b c J u n
  let z := fun k ω => ‖(F (k+1) - F k) ω‖ * ‖(G (k+1) - G k) ω‖
  have hN : 0 < population n := by unfold population; positivity
  have hz (k) : Integrable (z k) μ := by
    obtain ⟨mf,bf⟩ := meshInterval_increment M x hla J ht n k
    obtain ⟨mg,bg⟩ := meshInterval_increment M x hbc J hu n k
    apply Integrable.of_bound (mf.mul mg).aestronglyMeasurable (2 * 2)
    refine ae_of_all _ fun ω => ?_
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (bf ω) (bg ω) (norm_nonneg _) zero_le_two
  change (∑ k ∈ Finset.range (completed n J), ∫ ω, z k ω ∂μ) ≤ _
  rw [← integral_finsetSum _ (fun k _ => hz k)]
  have hb (ω) : (∑ k ∈ Finset.range (completed n J), z k ω) ≤ R / population n * U ω ^ 2 :=
    meshCross_bound M hab n J ω hA hB (fun k hk => hU ω k hk l b)
      (F := fun k => F k ω) (G := fun k => G k ω)
      (fun k hk => hf' k hk ω) (fun k hk => hg' k hk ω)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hi.const_mul (R / population n))
    (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hint (div_nonneg hR hN.le)).trans_eq (by ring)

theorem meshIntervalFlow_cross (hl : 0 ≤ l) (hla : l ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (J : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∫ ω,
      ‖(meshIntervalFlow M x l a J t n (k+1) - meshIntervalFlow M x l a J t n k) ω‖ *
      ‖(meshIntervalFlow M x b c J u n (k+1) - meshIntervalFlow M x b c J u n k) ω‖
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := meshIntervalFlow_cross_bound M x hl hla hab hbc J ht hu
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hN.const_div_atTop C) (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc

end ParticleReview.Shrinking
