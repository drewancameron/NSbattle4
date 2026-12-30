module

public import ParticleMixKernel
public import ParticleConullDraw

/-! # Shared attempt noise for continuously mixed kernels

A measurable split of the original attempt block supplies an independent
coin and a full attempt block. For almost every original block, both
branch couplings hold on this same new block, hence at every weight. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Mix

variable {d : ℕ} (M : Model d)

theorem exists_split : ∃ f : Point d × ℝ → ℝ × Point d × ℝ,
    MeasurePreserving f (M.toSamplerData.proposal.prod unitDraw)
      (unitDraw.prod (M.toSamplerData.proposal.prod unitDraw)) := by
  let ν := unitDraw.prod (M.toSamplerData.proposal.prod unitDraw)
  obtain ⟨g,hg,hl⟩ := Conull.attempt_draw M (Kernel.const Unit ν)
  exact ⟨g (),hg.of_uncurry_left,hl ()⟩

def split : Point d × ℝ → ℝ × Point d × ℝ := (exists_split M).choose

theorem split_law : MeasurePreserving (split M) (M.toSamplerData.proposal.prod unitDraw)
    (unitDraw.prod (M.toSamplerData.proposal.prod unitDraw)) := (exists_split M).choose_spec

theorem measurable_split : Measurable (split M) := (split_law M).measurable

def draw {Y : Type*} (p : Weight) (g : Bool → Point d × ℝ → Y) (w : Point d × ℝ) : Y :=
  if (split M w).1 < (p : ℝ) then g true (split M w).2 else g false (split M w).2

theorem measurable_draw {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    {p : Ω → Weight} {g : Bool → Ω → Point d × ℝ → Y} {w : Ω → Point d × ℝ}
    (hp : Measurable p) (hg : ∀ b, Measurable (Function.uncurry (g b))) (hw : Measurable w) :
    Measurable (fun v => draw M (p v) (fun b => g b v) (w v)) := by
  have hs := (measurable_split M).comp hw
  exact Measurable.ite (measurableSet_lt hs.fst (measurable_subtype_coe.comp hp))
    ((hg true).comp (measurable_id.prodMk hs.snd))
    ((hg false).comp (measurable_id.prodMk hs.snd))

theorem split_ae {P : Bool → Point d × ℝ → Prop}
    (h : ∀ b, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), P b w) :
    ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), ∀ b, P b (split M w).2 := by
  exact (measurePreserving_snd.comp (split_law M)).quasiMeasurePreserving.ae
    (ae_all_iff.mpr h)

theorem draw_ae {Y Z : Type*} (f : Y → Z) (g : Bool → Point d × ℝ → Y)
    (a : Bool → Point d × ℝ → Z)
    (h : ∀ b, ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), a b w = f (g b w)) :
    ∀ᵐ w ∂(M.toSamplerData.proposal.prod unitDraw), ∀ p : Weight,
      draw M p a w = f (draw M p g w) := by
  filter_upwards [split_ae M (P := fun b w => a b w = f (g b w)) h] with w hw
  intro p
  unfold draw
  split <;> apply hw

theorem coin_true (p : Weight) : unitDraw (Iio (p:ℝ)) = ENNReal.ofReal (p:ℝ) := by
  rw [unitDraw, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo, Real.volume_Ioo,
    min_eq_left p.2.2, sub_zero]

theorem coin_false (p : Weight) : unitDraw (Iio (p:ℝ))ᶜ = ENNReal.ofReal (1-(p:ℝ)) := by
  rw [measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, coin_true,
    ENNReal.ofReal_sub _ p.2.1, ENNReal.ofReal_one]

theorem draw_law {E : Type*} [MeasurableSpace E] (p : Weight) (K : Bool → Kernel E E)
    (x : E) (g : Bool → Point d × ℝ → E) (hg : ∀ b, Measurable (g b))
    (hl : ∀ b, (M.toSamplerData.proposal.prod unitDraw).map (g b) = K b x) :
    (M.toSamplerData.proposal.prod unitDraw).map (draw M p g) = kernel p K x := by
  let F := fun z : ℝ × Point d × ℝ => if z.1 < (p:ℝ) then g true z.2 else g false z.2
  have hF : Measurable F := Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    ((hg true).comp measurable_snd) ((hg false).comp measurable_snd)
  rw [show draw M p g = F ∘ split M from rfl, ← Measure.map_map hF (measurable_split M),
    (split_law M).map_eq, kernel_apply, ← hl true, ← hl false]
  ext A hA
  let B := Iio (p:ℝ)
  have he : F ⁻¹' A = B ×ˢ (g true ⁻¹' A) ∪ Bᶜ ×ˢ (g false ⁻¹' A) := by
    ext z
    by_cases hz : z.1 < (p:ℝ)
    · simp [F, B, hz]
    · simp [F, B, hz, le_of_not_gt hz]
  have hd : Disjoint (B ×ˢ (g true ⁻¹' A)) (Bᶜ ×ˢ (g false ⁻¹' A)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1 h₁.1
  rw [Measure.map_apply hF hA, he, measure_union hd
    (measurableSet_Iio.compl.prod ((hg false) hA)), Measure.prod_prod, Measure.prod_prod,
    coin_true, coin_false]
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply (hg _) hA]

end ParticleReview.Mix
