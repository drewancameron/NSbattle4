module

public import ParticleSectionFiltration
import all ParticlePlateauSequence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Centred innovations given the completed direct events

The next event is independent of the initial cloud and the entire
completed noise prefix. Its conditional law averages over the fresh
order as well as the parent slot and birth noise.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
open NestedSampling.RankPresentation (past_map)
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ} {n : ℕ}

theorem measurable_sectionInnovation (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (n j : ℕ) :
    Measurable[sectionFiltration X Ω n (j+1)] (sectionInnovation (n := n) μ z F f j) := by
  have hp := (section_cloud_measurable hz hF n j).mono
    ((sectionFiltration X Ω n).mono (Nat.le_succ j)) le_rfl
  exact (hf.comp ((measurable_freshBirth hz hF n).comp
    (hp.prodMk (section_event_measurable X Ω n j)))).sub
      ((measurable_directPrediction μ hz hF hf n).comp hp)

omit [MeasurableSpace X] in
private theorem abs_centered_fresh (z : X → ℝ) (F : ℝ → X → Ω → X)
    (hb : ∀ x, |f x| ≤ B) (p : Label n → X) (e : DirectEvent Ω n) :
    |f (freshBirth z F p e) - directPrediction μ z F f p| ≤ 2 * B :=
  (abs_sub ..).trans ((add_le_add (hb _) (abs_expect_le (directEventLaw μ n)
    (fun _ => hb _))).trans_eq (two_mul B).symm)

omit [MeasurableSpace X] in
theorem abs_sectionInnovation_le (z : X → ℝ) (F : ℝ → X → Ω → X)
    (hb : ∀ x, |f x| ≤ B) (j : ℕ) (ζ : DirectNoise X Ω n) :
    |sectionInnovation μ z F f j ζ| ≤ 2 * B :=
  abs_centered_fresh μ z F hb (Slice.past z F j ζ).2 (ζ.2 j)

private theorem condExp_event (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (n j : ℕ) (g : (Label n → X) × DirectEvent Ω n → ℝ)
    (hg : Measurable g) (hb : ∀ t, |g t| ≤ B) :
    (directLaw π μ n)[fun ζ => g ((Slice.past z F j ζ).2,ζ.2 j) |
      sectionFiltration X Ω n j] =ᵐ[directLaw π μ n]
        fun ζ => ∫ e, g ((Slice.past z F j ζ).2,e) ∂directEventLaw μ n := by
  classical
  let : Inhabited (DirectEvent Ω n) :=
    ⟨Classical.choice (nonempty_of_isProbabilityMeasure (directEventLaw μ n))⟩
  let T := ((Label n → X) × (Fin j → DirectEvent Ω n)) × (Label n → X)
  let P (ζ : DirectNoise X Ω n) : T := (sectionHistory X Ω n j ζ,(Slice.past z F j ζ).2)
  let L := directLaw π μ n
  let E := directEventLaw μ n
  let Y := fun ζ : DirectNoise X Ω n => (Slice.past z F j ζ).2
  let avg (p : Label n → X) := ∫ e, g (p,e) ∂E
  have hm : Measurable (sectionHistory X Ω n j) := measurable_fst.prodMk
    (Measurable.of_eval fun _ => measurable_snd.eval)
  have hmY : Measurable[sectionFiltration X Ω n j] Y := section_cloud_measurable hz hF n j
  have hY : Measurable Y := hmY.mono ((sectionFiltration X Ω n).le j) le_rfl
  have hP : Measurable P := hm.prodMk hY
  have hpair : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 j)) :=
    hP.prodMk measurable_snd.eval
  have hp : L.map (fun ζ => (P ζ,ζ.2 j)) = (L.map P).prod E := by
    refine past_map (Measure.pi fun _ : Label n => π) E j hP ?_
    intro x y hxy he
    have hs (k : ℕ) (hk : k ≤ j) :
        Location.pathState (directUpdate z F) x k =
        Location.pathState (directUpdate z F) y k := by
      induction k with
      | zero => exact hxy
      | succ k ih => simp only [Location.pathState,ih (by omega),he k hk]
    exact Prod.ext (Prod.ext hxy (funext fun i => he _ i.isLt)) (hs j le_rfl)
  have ha : Measurable avg := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hi : Integrable (fun ζ => g (Y ζ,ζ.2 j)) L := .of_bound
    (hg.comp (hY.prodMk measurable_snd.eval)).aestronglyMeasurable B (ae_of_all _ fun _ => hb _)
  have hi' : Integrable (fun ζ => avg (Y ζ)) L := .of_bound
    (ha.comp hY).aestronglyMeasurable B (ae_of_all _ fun _ => abs_expect_le E fun _ => hb _)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((sectionFiltration X Ω n).le j) hi
    (fun _ _ _ => hi'.integrableOn) _ (ha.comp hmY).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let G (t : T × DirectEvent Ω n) := if t.1.1 ∈ A then g (t.1.2,t.2) else 0
  let H (p : T) := if p.1 ∈ A then avg p.2 else 0
  have hG : Measurable G := Measurable.ite (hA.preimage measurable_fst.fst)
    (hg.comp (measurable_fst.snd.prodMk measurable_snd)) measurable_const
  have hH : Measurable H := Measurable.ite (hA.preimage measurable_fst)
    (ha.comp measurable_snd) measurable_const
  have hgi : Integrable G ((L.map P).prod E) := by
    refine .of_bound hG.aestronglyMeasurable B (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    unfold G
    split
    · exact hb _
    · rw [abs_zero]; exact (abs_nonneg _).trans (hb (t.1.2,t.2))
  rw [← integral_indicator (hm hA), ← integral_indicator (hm hA)]
  change (∫ ζ, H (P ζ) ∂L) = ∫ ζ, G (P ζ,ζ.2 j) ∂L
  rw [← integral_map hP.aemeasurable hH.aestronglyMeasurable,
    ← integral_map hpair.aemeasurable hG.aestronglyMeasurable, hp, integral_prod _ hgi]
  exact integral_congr_ae (ae_of_all _ fun p => by
    by_cases h : p.1 ∈ A <;> simp [G,H,h,avg])

theorem condExp_sectionInnovation (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (n j : ℕ) :
    (directLaw π μ n)[sectionInnovation μ z F f j | sectionFiltration X Ω n j]
      =ᵐ[directLaw π μ n] 0 := by
  let g (t : (Label n → X) × DirectEvent Ω n) :=
    f (freshBirth z F t.1 t.2) - directPrediction μ z F f t.1
  have hg : Measurable g := (hf.comp (measurable_freshBirth hz hF n)).sub
    ((measurable_directPrediction μ hz hF hf n).comp measurable_fst)
  refine (condExp_event π μ hz hF n j g hg (fun t => abs_centered_fresh μ z F hb t.1 t.2)).trans ?_
  refine ae_of_all _ fun ζ => ?_
  let p := (Slice.past z F j ζ).2
  have hi : Integrable (fun e => f (freshBirth z F p e)) (directEventLaw μ n) :=
    .of_bound (hf.comp (measurable_freshBirth hz hF n).of_uncurry_left).aestronglyMeasurable
      B (ae_of_all _ fun _ => hb _)
  change (∫ e, f (freshBirth z F p e) - directPrediction μ z F f p ∂directEventLaw μ n) = 0
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_self _

private theorem integral_centered_mul (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, (f x - ∫ y, f y ∂π) * (f x - ∫ y, f y ∂π) ∂π) =
      (∫ x, f x ^ 2 ∂π) - (∫ x, f x ∂π)^2 := by
  let m := ∫ y, f y ∂π
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hs : Integrable (fun x => f x ^ 2) π := by
    refine .of_bound (hf.pow_const 2).aestronglyMeasurable (B^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have he (x) : (f x - m) * (f x - m) = f x ^ 2 - 2 * m * f x + m ^ 2 := by ring
  change (∫ x, (f x - m) * (f x - m) ∂π) = _
  simp_rw [he]
  have hd : Integrable (fun x => f x ^ 2 - 2 * m * f x) π := hs.sub (hi.const_mul _)
  rw [integral_add hd (integrable_const _),
    integral_sub hs (hi.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold m
  ring

theorem condExp_sectionInnovation_mul (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (n j : ℕ) :
    (directLaw π μ n)[sectionInnovation μ z F f j * sectionInnovation μ z F f j |
      sectionFiltration X Ω n j] =ᵐ[directLaw π μ n] fun ζ =>
        directPrediction μ z F (fun x => f x ^ 2) (Slice.past z F j ζ).2 -
          (directPrediction μ z F f (Slice.past z F j ζ).2)^2 := by
  let g (t : (Label n → X) × DirectEvent Ω n) :=
    f (freshBirth z F t.1 t.2) - directPrediction μ z F f t.1
  have hg : Measurable g := (hf.comp (measurable_freshBirth hz hF n)).sub
    ((measurable_directPrediction μ hz hF hf n).comp measurable_fst)
  have hgb (t) : |g t * g t| ≤ (2 * B)^2 := by
    rw [← sq,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_centered_fresh μ z F hb t.1 t.2) 2
  refine (condExp_event π μ hz hF n j (fun t => g t * g t) (hg.mul hg) hgb).trans ?_
  refine ae_of_all _ fun ζ => ?_
  exact integral_centered_mul (directEventLaw μ n)
    (f := fun e => f (freshBirth z F (Slice.past z F j ζ).2 e))
    (hf.comp (measurable_freshBirth hz hF n).of_uncurry_left) (fun _ => hb _)

end ParticleReview.Growing
