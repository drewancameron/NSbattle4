module

public import ParticleG4Target
import all ParticleExcess
import all ParticleProductRule

/-! # G4. Deterministic target for the raw product at reset

Apply the E1 product rule up to the reset, retaining the original terminal
tests. Subtract the integrated split products before the reset from G1.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {l t C D : ℝ} {f g : Point d → ℝ}

private theorem prefix_rule (hrev : S.Reversible) (hl : 0 ≤ l) (hlt : l ≤ t)
    (zf : ∀ x, r t ≤ M.mass x → f x = 0) (zg : ∀ x, r t ≤ M.mass x → g x = 0)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let U s := refreshBackward M S.moves s t f
    let V s := refreshBackward M S.moves s t g
    let P s := fluidLiveMean M s (fun x => U s x * V s x)
    (∫ s in Ioo 0 l, P s - splitProduct S s (U s) (V s)) =
      P l - ∫ x, U 0 x * V 0 x ∂M.prior := by
  intro U V P
  have hi : Integrable (Function.uncurry (fun s => pairDerivative S s (U s) (V s)))
      ((volume.restrict (Ioo 0 l)).prod M.prior) :=
    (integrable_pairDerivative S (hl.trans hlt) le_rfl hf hg bf bg).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hlt) le_rfl) le_rfl)
  have hUV (s) (hs : 0 ≤ s) (hst : s ≤ t) :
      Integrable (fun x => U s x * V s x) M.prior := by
    obtain ⟨hU,_,bu⟩ := response_bb S hs hst hf bf
    obtain ⟨hV,_,bv⟩ := response_bb S hs hst hg bg
    have hU₂ : MemLp (U s) 2 M.prior := .of_bound hU.aestronglyMeasurable _ (ae_of_all _ bu)
    have hV₂ : MemLp (V s) 2 M.prior := .of_bound hV.aestronglyMeasurable _ (ae_of_all _ bv)
    exact hU₂.integrable_mul hV₂
  have he : EqOn (fun s => P s - splitProduct S s (U s) (V s))
      (fun s => ∫ x, pairDerivative S s (U s) (V s) x ∂M.prior) (Ioo 0 l) := by
    intro s hs
    have hst := hs.2.le.trans hlt
    have hU := response_bb S hs.1.le hst hf bf
    have hV := response_bb S hs.1.le hst hg bg
    dsimp only [P,U,V]
    rw [integral_pairDerivative S hrev (backward_eq_zero_of_mass_ge S hs.1.le hst zf)
      (backward_eq_zero_of_mass_ge S hs.1.le hst zg) hU.meas hV.meas
      hU.bound.choose_spec hV.bound.choose_spec,splitProduct_eq S hrev hU hV,testCov]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_integral_swap hi]
  unfold P
  rw [fluid_pair (backward_eq_zero_of_mass_ge S hl hlt zf), ← integral_const_mul,
    ← integral_sub ((hUV l hl hlt).const_mul _) (hUV 0 le_rfl (hl.trans hlt))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  obtain ⟨hF,hA⟩ := supported_primitive S hl hlt zf hf bf x
  obtain ⟨hG,hB⟩ := supported_primitive S hl hlt zg hg bg x
  exact weighted_product (A := fun u => U u x) (B := fun u => V u x) hl hF hG hA hB

theorem split_target_raw (hrev : S.Reversible) (hl : 0 ≤ l) (hlt : l ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let U s := refreshBackward M S.moves s t (cutTest M (r t) f)
    let V s := refreshBackward M S.moves s t (cutTest M (r t) g)
    let P s := fluidLiveMean M s (fun x => U s x * V s x)
    P l + ((∫ s in Ioo 0 t, P s) - ∫ s in Ioo 0 l, P s) =
      fluidLiveMean M t (fun x => f x * g x) + splitIntegral S l t f g := by
  intro U V P
  let E s := splitProduct S s (U s) (V s)
  have ht := hl.trans hlt
  obtain ⟨zf,hF,bF⟩ := mark_cut M t hf bf
  obtain ⟨zg,hG,bG⟩ := mark_cut M t hg bg
  have hr := family_target_raw S hrev ht ht hf hg bf bg
  have hP : IntegrableOn P (Ioo 0 t) := by simpa only [min_self] using hr.2.1
  have hE : IntegrableOn E (Ioo 0 t) := (family_target_split S hrev ht le_rfl hf hg bf bg).1
  have hs : Ioo 0 l ⊆ Ioo 0 t := Ioo_subset_Ioo_right hlt
  have hp : (∫ s in Ioo 0 l, P s - E s) = P l - ∫ x, U 0 x * V 0 x ∂M.prior :=
    prefix_rule S hrev hl hlt zf zg hF hG bF bG
  rw [integral_sub (hP.mono_set hs) (hE.mono_set hs)] at hp
  have he : (∫ s in Ioo 0 l, E s) + splitIntegral S l t f g = splitIntegral S 0 t f g := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr (hE.mono_set hs))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt).mpr
        (hE.mono_set (Ioo_subset_Ioo_left hl)))
    simpa only [splitIntegral,E,U,V,intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hlt,
      intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo] using ha
  have hraw : (∫ x, U 0 x * V 0 x ∂M.prior) + (∫ s in Ioo 0 t, P s) =
      markedGramTarget S t f t g := by
    simpa only [markedGramTarget,min_self] using hr.2.2
  rw [splitIntegral_zero S hrev ht hf hg bf bg] at he
  linarith only [hp,he,hraw]

end ParticleReview
