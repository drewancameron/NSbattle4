module

public import ParticleSharedSampler

/-! # The law of a draw through one shared auxiliary value

The auxiliary value is drawn once from the seed and the conditional draw
then uses its section. Retaining the auxiliary variable gives a
composition over its law, which is the form needed to couple two rows by
the same auxiliary draw. The general identities hold for any conditional
kernel implemented by the second coordinate. For the exact strict-cut
redraw the marginal is the exact section step. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ProbabilityTheory
namespace ParticleReview.Shared

variable {X W U : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace U]
    {z f : X → ℝ} {B : ℝ}

/-- The mean of the exact strict-cut redraw is the exact section mean,
including the held seed on a null section. -/
theorem integral_exact (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z)
    (hf : Measurable f) (a : ℝ) (x : X) :
    ∫ y, f y ∂Slice.exact μ z a x = Pool.sectionMean μ z a f x := by
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  unfold Pool.sectionMean
  by_cases h : μ {y | z y < a} = 0
  · rw [Slice.exact_null h, ite_eq_left ((mass_eq_zero_iff μ hz a).2 h),
      integral_dirac' _ _ hf.stronglyMeasurable]
  · rw [Slice.exact_pos h, ite_eq_right (mt (mass_eq_zero_iff μ hz a).1 h), ProbabilityTheory.cond,
      integral_smul_measure, ← integral_indicator hs, mass_eq μ hz, Measure.real,
      ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div]
    rfl

/-- Draw the auxiliary value from the seed, then draw from the conditional
kernel at that value, the cut and the seed. -/
def mix (D : Kernel X W) (K : Kernel (W × ℝ × X) X) : Kernel (ℝ × X) X :=
  K ∘ₖ ((D.comap Prod.snd measurable_snd) ×ₖ Kernel.id)

instance (D : Kernel X W) [IsMarkovKernel D] (K : Kernel (W × ℝ × X) X) [IsMarkovKernel K] :
    IsMarkovKernel (mix D K) := by
  unfold mix
  infer_instance

private theorem mix_base (D : Kernel X W) [IsSFiniteKernel D] (a : ℝ) (x : X) :
    ((D.comap Prod.snd measurable_snd) ×ₖ (Kernel.id : Kernel (ℝ × X) (ℝ × X))) (a,x) =
      (D x).map (fun w => (w,a,x)) := by
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.id_apply, Measure.prod_dirac]

theorem mix_apply' (D : Kernel X W) [IsSFiniteKernel D] (K : Kernel (W × ℝ × X) X)
    (a : ℝ) (x : X) {S : Set X} (hS : MeasurableSet S) :
    mix D K (a,x) S = ∫⁻ w, K (w,a,x) S ∂D x := by
  rw [mix, Kernel.comp_apply' _ _ _ hS, mix_base,
    lintegral_map (K.measurable_coe hS) (measurable_prodMk_right)]

/-- The mixed kernel is the composition of the conditional kernel over the
auxiliary law at the seed. -/
theorem mix_apply (D : Kernel X W) [IsSFiniteKernel D] (K : Kernel (W × ℝ × X) X)
    (a : ℝ) (x : X) :
    mix D K (a,x) =
      K.comap (fun w => (w,a,x)) (measurable_prodMk_right) ∘ₘ D x := by
  ext S hS
  rw [mix_apply' D K a x hS, Measure.bind_apply hS (Kernel.aemeasurable _)]
  rfl

theorem integral_mix (D : Kernel X W) [IsMarkovKernel D] (K : Kernel (W × ℝ × X) X)
    [IsMarkovKernel K] (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (a : ℝ) (x : X) :
    ∫ y, f y ∂mix D K (a,x) = ∫ w, ∫ y, f y ∂K (w,a,x) ∂D x := by
  have hi : Integrable f (mix D K (a,x)) :=
    .of_bound hf.aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hb y)
  unfold mix at hi ⊢
  rw [Kernel.integral_comp hi, mix_base,
    integral_map (measurable_prodMk_right).aemeasurable
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable]

/-- Each fixed auxiliary value, cut and seed gives a measurable draw. -/
theorem measurable_draw {G : W → ℝ → X → ℝ → X}
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (w : W) (a : ℝ) (x : X) : Measurable (G w a x) :=
  hG.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    measurable_id)))

section general

variable {ρ : Measure U} [IsProbabilityMeasure ρ] {d : X → U → W}
    {G : W → ℝ → X → ℝ → X} {D : Kernel X W} {K : Kernel (W × ℝ × X) X}

omit [MeasurableSpace U] in
/-- Given its own variable, the draw has the conditional law at the
auxiliary value selected by that variable. -/
theorem exactDraw_section (hk : ∀ w a x, unitDraw.map (G w a x) = K (w,a,x))
    (a : ℝ) (x : X) (u : U) :
    unitDraw.map (fun r => exactDraw d G a x (u,r)) = K (d x u,a,x) := hk (d x u) a x

/-- The auxiliary variable and the draw have the composition law over `ρ`.
Two rows using the same variable are coupled through this identity. -/
theorem exactDraw_pair [IsMarkovKernel K] (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = K (w,a,x)) (a : ℝ) (x : X) :
    (ρ.prod unitDraw).map (fun e => (e.1, exactDraw d G a x e)) =
      ρ ⊗ₘ K.comap (fun u => (d x u,a,x)) (hd.of_uncurry_left.prodMk measurable_const) :=
  Conull.conditional_pair ρ
    (K.comap (fun u => (d x u,a,x)) (hd.of_uncurry_left.prodMk measurable_const))
    (f := fun u r => G (d x u) a x r)
    (hG.comp ((hd.of_uncurry_left.comp measurable_fst).prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
    (fun u => hk (d x u) a x)

/-- The draw alone is the conditional kernel composed over `ρ`. -/
theorem exactDraw_comp [IsMarkovKernel K] (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = K (w,a,x)) (a : ℝ) (x : X) :
    (ρ.prod unitDraw).map (exactDraw d G a x) =
      K.comap (fun u => (d x u,a,x)) (hd.of_uncurry_left.prodMk measurable_const) ∘ₘ ρ := by
  have hm := measurable_exactDraw_right hd hG a x
  rw [← Measure.snd_compProd, ← exactDraw_pair hd hG hk a x, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk hm)]
  rfl

/-- The auxiliary value itself and the draw have the composition law over
the auxiliary kernel at the seed. -/
theorem exactDraw_auxiliary [IsMarkovKernel K] (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = K (w,a,x)) (a : ℝ) (x : X)
    (hl : ρ.map (d x) = D x) :
    (ρ.prod unitDraw).map (fun e => (d x e.1, exactDraw d G a x e)) =
      D x ⊗ₘ K.comap (fun w => (w,a,x)) (measurable_prodMk_right) := by
  have hm := measurable_exactDraw_right hd hG a x
  have hdx : Measurable (d x) := hd.of_uncurry_left
  have hp : Measurable (fun e : U × ℝ => (d x e.1, exactDraw d G a x e)) :=
    (hdx.comp measurable_fst).prodMk hm
  have : IsProbabilityMeasure (D x) := hl ▸
    (Measure.isProbabilityMeasure_map_iff hdx.aemeasurable).2 inferInstance
  ext A hA
  have hc : Measurable (fun w => K (w,a,x) (Prod.mk w ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left
      (κ := K.comap (fun w => (w,a,x)) (measurable_prodMk_right)) hA
  rw [Measure.map_apply hp hA, Measure.prod_apply (hp hA), Measure.compProd_apply hA, ← hl]
  simp only [Kernel.comap_apply]
  rw [lintegral_map hc hdx]
  refine lintegral_congr fun u => ?_
  rw [← hk (d x u) a x, Measure.map_apply (measurable_draw hG _ _ _)
    (measurable_prodMk_left hA)]
  rfl

omit [IsProbabilityMeasure ρ] in
/-- The draw alone has the mixed kernel at the cut and the seed. -/
theorem exactDraw_mix [IsSFiniteKernel D] (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = K (w,a,x)) (a : ℝ) (x : X)
    (hl : ρ.map (d x) = D x) :
    (ρ.prod unitDraw).map (exactDraw d G a x) = mix D K (a,x) := by
  have hm := measurable_exactDraw_right hd hG a x
  have hdx : Measurable (d x) := hd.of_uncurry_left
  ext S hS
  have hc : Measurable (fun w => K (w,a,x) S) :=
    (K.measurable_coe hS).comp measurable_prodMk_right
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), mix_apply' D K a x hS, ← hl,
    lintegral_map hc hdx]
  refine lintegral_congr fun u => ?_
  rw [← hk (d x u) a x, Measure.map_apply (measurable_draw hG _ _ _) hS]
  rfl

end general

section exact

variable {ρ : Measure U} [IsProbabilityMeasure ρ] {d : X → U → W}
    {G : W → ℝ → X → ℝ → X} {D : Kernel X W} [IsMarkovKernel D]
    {Q : Kernel W X} [IsMarkovKernel Q]

/-- The exact redraw through one auxiliary value drawn at the seed, as a
kernel in the cut and the seed. -/
def law (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel Q] (hz : Measurable z) :
    Kernel (ℝ × X) X :=
  mix D (kernel Q hz)

instance (hz : Measurable z) : IsMarkovKernel (law D Q hz) := by
  unfold law
  infer_instance

theorem law_apply' (hz : Measurable z) (a : ℝ) (x : X) {S : Set X} (hS : MeasurableSet S) :
    law D Q hz (a,x) S = ∫⁻ w, Slice.exact (Q w) z a x S ∂D x :=
  mix_apply' D (kernel Q hz) a x hS

/-- Bounded tests of the shared exact kernel give the exact section step. -/
theorem integral_law (hz : Measurable z) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (a : ℝ) (x : X) :
    ∫ y, f y ∂law D Q hz (a,x) = Pool.sectionStep D Q z a f x := by
  rw [law, integral_mix D (kernel Q hz) hf hb, Pool.sectionStep]
  exact integral_congr_ae (ae_of_all _ fun w => integral_exact (Q w) hz hf a x)

omit [IsProbabilityMeasure ρ] in
/-- The draw through one shared auxiliary value has the shared exact
kernel at every cut and seed. -/
theorem exactDraw_map (hz : Measurable z) (hd : Measurable (Function.uncurry d))
    (hl : ∀ x, ρ.map (d x) = D x)
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x) (a : ℝ) (x : X) :
    (ρ.prod unitDraw).map (exactDraw d G a x) = law D Q hz (a,x) :=
  exactDraw_mix (K := kernel Q hz) hd hG hk a x (hl x)

omit [IsProbabilityMeasure ρ] in
/-- Bounded tests of the draw through one shared auxiliary value give the
exact section step. No section mass is bounded below. -/
theorem exactDraw_law (hz : Measurable z) (hd : Measurable (Function.uncurry d))
    (hl : ∀ x, ρ.map (d x) = D x)
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x) (a : ℝ) (x : X)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) :
    (∫ e, f (exactDraw d G a x e) ∂ρ.prod unitDraw) = Pool.sectionStep D Q z a f x := by
  rw [← integral_law hz hf hb a x, ← exactDraw_map hz hd hl hG hk a x,
    integral_map (measurable_exactDraw_right hd hG a x).aemeasurable hf.aestronglyMeasurable]

/-- Retaining the auxiliary variable, the pair has the exact section at
the selected auxiliary value composed over `ρ`. -/
theorem exactDraw_exact_pair (hz : Measurable z) (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x) (a : ℝ) (x : X) :
    (ρ.prod unitDraw).map (fun e => (e.1, exactDraw d G a x e)) =
      ρ ⊗ₘ (kernel Q hz).comap (fun u => (d x u,a,x))
        (hd.of_uncurry_left.prodMk measurable_const) :=
  exactDraw_pair (K := kernel Q hz) hd hG hk a x

omit [IsMarkovKernel D] in
/-- Retaining the auxiliary value, the pair has the exact section composed
over the auxiliary kernel at the seed. -/
theorem exactDraw_exact_auxiliary (hz : Measurable z)
    (hd : Measurable (Function.uncurry d)) (hl : ∀ x, ρ.map (d x) = D x)
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (hk : ∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x) (a : ℝ) (x : X) :
    (ρ.prod unitDraw).map (fun e => (d x e.1, exactDraw d G a x e)) =
      D x ⊗ₘ (kernel Q hz).comap (fun w => (w,a,x))
        (measurable_prodMk_right) :=
  exactDraw_auxiliary (K := kernel Q hz) hd hG hk a x (hl x)

/-- For standard Borel spaces one measurable function of the cut, the seed
and two uniforms draws the auxiliary value once and then redraws exactly
from its strict section, at every cut and seed. -/
theorem implemented [StandardBorelSpace X] [StandardBorelSpace W] (D : Kernel X W)
    [IsMarkovKernel D] (Q : Kernel W X) [IsMarkovKernel Q] (hz : Measurable z) :
    ∃ (d : X → ℝ → W) (G : W → ℝ → X → ℝ → X),
      Measurable (Function.uncurry d) ∧ (∀ x, unitDraw.map (d x) = D x) ∧
      Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
      (∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x) ∧
      Measurable (fun t : ℝ × X × ℝ × ℝ => exactDraw d G t.1 t.2.1 t.2.2) ∧
      (∀ a x, (unitDraw.prod unitDraw).map (exactDraw d G a x) = law D Q hz (a,x)) ∧
      ∀ a x (f : X → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
        (∫ e, f (exactDraw d G a x e) ∂unitDraw.prod unitDraw) =
          Pool.sectionStep D Q z a f x := by
  obtain ⟨G,hG,hk⟩ := sampler Q hz
  have key (d : X → ℝ → W) (hd : Measurable (Function.uncurry d))
      (hl : ∀ x, unitDraw.map (d x) = D x) :
      ∃ (d : X → ℝ → W) (G : W → ℝ → X → ℝ → X),
        Measurable (Function.uncurry d) ∧ (∀ x, unitDraw.map (d x) = D x) ∧
        Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
        (∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x) ∧
        Measurable (fun t : ℝ × X × ℝ × ℝ => exactDraw d G t.1 t.2.1 t.2.2) ∧
        (∀ a x, (unitDraw.prod unitDraw).map (exactDraw d G a x) = law D Q hz (a,x)) ∧
        ∀ a x (f : X → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
          (∫ e, f (exactDraw d G a x e) ∂unitDraw.prod unitDraw) =
            Pool.sectionStep D Q z a f x :=
    ⟨d, G, hd, hl, hG, hk, measurable_exactDraw hd hG,
      fun a x => exactDraw_map hz hd hl hG hk a x,
      fun a x _ _ hf hb => exactDraw_law hz hd hl hG hk a x hf hb⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rcases isEmpty_or_nonempty W with hW | ⟨⟨w₀⟩⟩
    · exact ⟨fun x _ => (hX.false x).elim, fun w _ _ _ => (hW.false w).elim,
        measurable_of_empty_codomain _, fun x => (hX.false x).elim,
        measurable_of_empty_codomain _, fun w => (hW.false w).elim,
        measurable_of_empty_codomain _, fun _ x => (hX.false x).elim,
        fun _ x => (hX.false x).elim⟩
    · exact key (fun _ _ => w₀) measurable_const fun x => (hX.false x).elim
  · have : Nonempty W := nonempty_of_isProbabilityMeasure (D x₀)
    obtain ⟨d,hd,hl⟩ := Conull.uniform_draw D
    exact key d hd hl

end exact

end ParticleReview.Shared
