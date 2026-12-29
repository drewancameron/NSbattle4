module

public import ParticleMeshFlowAnalysisDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniform one-step approximation for the terminal transform

The derivative is evaluated at an intermediate time. Uniform continuity
on the time square then permits separate left and right endpoints for
the birth intensity and the change of the transform. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) {a t : ℝ}

private theorem mesh_square_uniform {J ε : ℝ} (he : 0 < ε)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∀ᶠ n in atTop, ∀ s v : ℝ, 0 ≤ s → v ≤ J → v - s = 1 / population n →
      ∀ u ∈ Ioo s v, |f (u,u) - f (v,s)| ≤ ε := by
  have hI := isCompact_Icc (a := (0:ℝ)) (b := J)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((hI.prod hI).uniformContinuousOn_of_continuous hf.continuousOn) ε he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(hN.const_div_atTop 1).eventually_lt_const hδ] with n hn
  intro s v hs hv hsv u hu
  have hsu := hu.1.le
  have huv := hu.2.le
  have hU : u ∈ Icc 0 J := ⟨hs.trans hsu,huv.trans hv⟩
  have hd : dist (u,u) (v,s) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr huv),
      abs_of_nonneg (sub_nonneg.mpr hsu)]
    exact max_lt (by linarith) (by linarith)
  have ht := h (u,u) ⟨hU,hU⟩ (v,s)
    ⟨⟨hU.1.trans huv,hv⟩,⟨hs,hsu.trans hU.2⟩⟩ hd
  rw [Real.dist_eq] at ht
  exact ht.le

private theorem mesh_flow_mvt (a : ℝ) (J : ℕ) (ht : 0 ≤ t)
    {s v : ℝ} (h : s < v) (c : ℝ) :
    ∃ u ∈ Ioo s v, meshCost M x a J t s c - meshCost M x a J t v c =
      (1 - exp (-meshLog M x J t u)) *
        (rareHolding M u x * c + a * exp u * (1 - rareHolding M u x)) * (v-s) := by
  have hc : Continuous (fun z => meshCost M x a J t z c) :=
    continuous_iff_continuousAt.mpr fun z => (meshCost_deriv M x a J ht z c).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun z => meshCost M x a J t z c)
    (fun z => -((1 - exp (-meshLog M x J t z)) *
      (rareHolding M z x * c + a * exp z * (1 - rareHolding M z x))))
    h hc.continuousOn (fun z _ => meshCost_deriv M x a J ht z c)
  refine ⟨u,hu,?_⟩
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  linarith only [he]

private theorem mesh_flow_bound (ha : 0 ≤ a) (J : ℕ) (ht : 0 ≤ t)
    {u c : ℝ} (hu : u ≤ J) (hc : 0 ≤ c) :
    (1 - exp (-meshLog M x J t u)) *
      (rareHolding M u x * c + a * exp u * (1 - rareHolding M u x)) ∈
        Icc 0 ((1 + a * exp J) * (1+c)) := by
  obtain ⟨hl,hh⟩ := rareHolding_mem_Icc M u x
  have hD := sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (meshLog_nonneg M x J ht u)))
  have hC := mul_nonneg hl hc
  have hA := mul_nonneg (mul_nonneg ha (exp_pos u).le) (sub_nonneg.mpr hh)
  refine ⟨mul_nonneg hD (add_nonneg hC hA),?_⟩
  apply (mul_le_of_le_one_left (add_nonneg hC hA) (sub_le_self _ (exp_pos _).le)).trans
  have hu' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) ha
  have hv := (mul_le_of_le_one_right (mul_nonneg ha (exp_pos u).le)
    (sub_le_self _ hl)).trans hu'
  linarith only [mul_le_of_le_one_left hc hh,hv,mul_nonneg (mul_nonneg ha (exp_pos (J:ℝ)).le) hc]

theorem meshFlow_step (ha : 0 ≤ a) (J : ℕ) (ht : 0 ≤ t) :
    MeshFlowStep M x a J t := by
  refine ⟨1 + a * exp J,by positivity,fun ε he => ?_⟩
  let D := fun z => 1 - exp (-meshLog M x J t z)
  let h := fun z => rareHolding M z x
  let F := fun p : ℝ × ℝ => D p.1 * h p.2
  let G := fun p : ℝ × ℝ => D p.1 * (a * exp p.2 * (1 - h p.2))
  have hd : Continuous D := continuous_const.sub (continuous_exp.comp (meshLog_continuous M x J ht).neg)
  have hh : Continuous h := meshHolding_continuous M x
  have hf : Continuous F := (hd.comp continuous_fst).mul (hh.comp continuous_snd)
  have hg : Continuous G := (hd.comp continuous_fst).mul
    ((continuous_const.mul (continuous_exp.comp continuous_snd)).mul
      (continuous_const.sub (hh.comp continuous_snd)))
  filter_upwards [mesh_square_uniform (J := J) he hf,mesh_square_uniform (J := J) he hg]
    with n hF hG
  intro k hk c hc s v z w d'
  have hN : 0 < population n := by unfold population; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hv : v ≤ J := by
    rw [show v = ((k:ℝ)+1) / population n from rfl,div_le_iff₀' hN]
    have hk' : ((k+1:ℕ):ℝ) ≤ (completed n J : ℝ) := Nat.cast_le.mpr hk
    push_cast at hk'
    exact hk'.trans (Nat.floor_le (by positivity))
  have hv' : v - s = 1 / population n := by unfold s v; ring
  have hsv : s < v := sub_pos.mp (hv'.trans_gt (by positivity))
  obtain ⟨u,hu,hz⟩ := mesh_flow_mvt M x a J ht hsv c
  rw [hv',mul_one_div] at hz
  unfold z
  rw [hz]
  constructor
  · have hb := mesh_flow_bound M x ha J ht (hu.2.le.trans hv) hc
    exact ⟨div_nonneg hb.1 hN.le,div_le_div_of_nonneg_right hb.2 hN.le⟩
  have hf' := hF s v hs hv hv' u hu
  have hg' := hG s v hs hv hv' u hu
  have hdiff : |(F (u,u) - F (v,s)) * c + (G (u,u) - G (v,s))| ≤ ε * (1+c) := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hc]
    exact (add_le_add (mul_le_mul_of_nonneg_right hf' hc) hg').trans_eq (by ring)
  unfold w
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  convert hdiff using 2
  unfold F G D h d'
  ring

end ParticleReview.Shrinking
