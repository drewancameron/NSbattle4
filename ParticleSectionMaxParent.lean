module

public import ParticleGrowingCost
public import ParticleSectionMaxMix
import all ConditionalBirth

/-! # Selecting the actual parent in the direct history

Read the fresh block after the past. Conditional on its order, average
over all N-1 surviving slots, including every tied survivor. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B C : ℝ}

def liveSum (z : X → ℝ) (F : ℝ → X → Ω → X) (n k : ℕ) (f : X → ℝ)
    (ζ : DirectNoise X Ω n) := ∑ i, f ((directHistory z F n ζ k).1 i)

theorem liveSum_integrable (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (n k : ℕ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Integrable (liveSum z F n k f) (directLaw π μ n) :=
  integrable_finsetSum _ fun _ _ => .of_bound
    (hf.comp (measurable_directHistory hz hF n).eval.fst.eval).aestronglyMeasurable
    B (ae_of_all _ fun _ => hb _)

theorem fresh_input_le (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (n k : ℕ) (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B)
    {g : ℝ × X × Ω → ℝ} (hg : Measurable g) (hc : ∀ t, |g t| ≤ C)
    (he : ∀ a x, z x ≤ a → (∫ e, g (a,x,e) ∂μ) ≤ f x) :
    (∫ ζ, let u := input z (directHistory z F n ζ k).1 (ζ.2 k).1 (ζ.2 k).2.1
          g (u.1,u.2,(ζ.2 k).2.2) ∂directLaw π μ n) ≤
      (∫ ζ, liveSum z F n k f ζ ∂directLaw π μ n) / (n+1:ℝ) := by
  let P := Slice.past z F (n := n) k
  let G (t : Slice.Past X n k × DirectEvent Ω n) :=
    let u := input z t.1.2 t.2.1 t.2.2.1
    g (u.1,u.2,t.2.2.2)
  let L (t : Slice.Past X n k) := ∑ i, f (t.2 i)
  have hu := (measurable_input hz n).comp
    (show Measurable (fun t : Slice.Past X n k × DirectEvent Ω n =>
      (t.1.2,t.2.1,t.2.2.1)) from measurable_fst.snd.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have hm : Measurable G := hg.comp (hu.fst.prodMk (hu.snd.prodMk measurable_snd.snd.snd))
  have hP : Measurable P := Slice.measurable_past hz hF n k
  have hmap : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 k)) :=
    hP.prodMk measurable_snd.eval
  let ρ := (directLaw π μ n).map P
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  have hL : Measurable L := Finset.measurable_fun_sum _ fun _ _ => hf.comp measurable_snd.eval
  have hi : Integrable L ρ := integrable_finsetSum _ fun _ _ =>
    .of_bound (hf.comp measurable_snd.eval).aestronglyMeasurable B (ae_of_all _ fun _ => hb _)
  have hj : Integrable G (ρ.prod (directEventLaw μ n)) :=
    .of_bound hm.aestronglyMeasurable C (ae_of_all _ fun _ => hc _)
  change (∫ ζ, G (P ζ,ζ.2 k) ∂directLaw π μ n) ≤ (∫ ζ, L (P ζ) ∂directLaw π μ n) / _
  rw [← integral_map hmap.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hP.aemeasurable hL.aestronglyMeasurable, Slice.past_fresh π μ hz hF n k,
    integral_prod _ hj, ← integral_div]
  refine integral_mono hj.integral_prod_left (hi.div_const _) fun t => ?_
  have hi' : Integrable (fun e => G (t,e)) (directEventLaw μ n) :=
    .of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun _ => hc _)
  unfold directEventLaw at hi' ⊢
  rw [integral_prod _ hi']
  refine (integral_mono hi'.integral_prod_left (integrable_const (L t / (n+1:ℝ)))
    fun o => ?_).trans_eq (by simp)
  have hio : Integrable (fun e => G (t,o,e)) ((uniformFinite (Fin (n+1))).prod μ) :=
    .of_bound ((hm.comp measurable_prodMk_left).comp measurable_prodMk_left).aestronglyMeasurable
      C (ae_of_all _ fun _ => hc _)
  rw [integral_prod _ hio,integral_uniform_seed]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let v := victimRank z t.2 o
  dsimp only [L]
  rw [Fin.sum_univ_succAbove (fun i => f (t.2 i)) v]
  exact (Finset.sum_le_sum fun i _ =>
    he _ (t.2 (v.succAbove i)) (Slice.le_cut z t.2 o _)).trans (le_add_of_nonneg_left (h0 _))

end ParticleReview.Growing
