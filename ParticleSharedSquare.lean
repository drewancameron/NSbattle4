module

public import ParticlePoolSquare
public import ParticlePoolAuxiliary
public import ParticlePoolLimit

/-! # A random shared auxiliary on the square with no section floor

The prior is uniform on the unit square with the folded rank. From a seed
`x` a fair coin chooses the auxiliary value. Heads gives `Sum.inl ()`,
whose section is the full independent square. Tails gives `Sum.inr x.1`,
whose section retains the first coordinate and redraws the second. The
same seed therefore selects two different sections at random.

The joint law of seed and auxiliary value disintegrates over the stated
auxiliary law. Every section has an atomless rank law. At the half cut
the retained section at `t` has mass `t`, so sections of arbitrarily
small positive mass have positive probability. The full square alone
gives the average over the auxiliary draw a lower bound at every seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal
namespace ParticleReview.Shared.Square

open Pool.Square (rank measurable_rank)

/-- The uniform prior on the square. -/
abbrev prior : Measure (ℝ × ℝ) := unitDraw.prod unitDraw

/-- Either no information or the retained first coordinate. -/
abbrev Aux : Type := Unit ⊕ ℝ

/-- A fair coin read from one uniform chooses the full square or the
first coordinate of the seed. -/
def draw (x : ℝ × ℝ) (u : ℝ) : Aux := if u < 1/2 then Sum.inl () else Sum.inr x.1

theorem measurable_draw : Measurable (Function.uncurry draw) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
    (measurable_inr.comp measurable_fst.fst)

/-- The auxiliary kernel at the seed. -/
def D : Kernel (ℝ × ℝ) Aux :=
  (Kernel.id ×ₖ Kernel.const (ℝ × ℝ) unitDraw).map (Function.uncurry draw)

instance : IsMarkovKernel D := by
  unfold D
  exact Kernel.IsMarkovKernel.map _ measurable_draw

/-- The coin implements the auxiliary kernel at every seed. -/
theorem draw_law (x : ℝ × ℝ) : unitDraw.map (draw x) = D x := by
  rw [D, Kernel.map_apply _ measurable_draw, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_draw
      measurable_prodMk_left]
  rfl

private theorem half_left : unitDraw (Iio (2⁻¹:ℝ)) = 2⁻¹ :=
  (Mix.coin_true ⟨2⁻¹, by norm_num, by norm_num⟩).trans (by
    change ENNReal.ofReal (2⁻¹:ℝ) = 2⁻¹
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat])

private theorem half_right : unitDraw (Ici (2⁻¹:ℝ)) = 2⁻¹ := by
  rw [← compl_Iio]
  exact (Mix.coin_false ⟨2⁻¹, by norm_num, by norm_num⟩).trans (by
    change ENNReal.ofReal (1 - (2⁻¹:ℝ)) = 2⁻¹
    rw [show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat])

/-- The auxiliary value is the full square or the retained coordinate
with probability one half each. -/
theorem D_eq (x : ℝ × ℝ) :
    D x = (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inl () : Aux) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inr x.1 : Aux) := by
  ext A hA
  rw [← draw_law, Measure.map_apply measurable_draw.of_uncurry_left hA, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hA]
  by_cases h1 : (Sum.inl () : Aux) ∈ A <;> by_cases h2 : (Sum.inr x.1 : Aux) ∈ A
  · have he : draw x ⁻¹' A = univ := by
      ext u
      change draw x u ∈ A ↔ u ∈ univ
      unfold draw
      by_cases h : u < 1/2
      · rw [ite_eq_left h]; exact iff_of_true h1 trivial
      · rw [ite_eq_right h]; exact iff_of_true h2 trivial
    simp [he, h1, h2, ENNReal.inv_two_add_inv_two]
  · have he : draw x ⁻¹' A = Iio (1/2) := by
      ext u
      change draw x u ∈ A ↔ u < 1/2
      unfold draw
      by_cases h : u < 1/2
      · rw [ite_eq_left h]; exact iff_of_true h1 h
      · rw [ite_eq_right h]; exact iff_of_false h2 h
    simp [he, h1, h2, half_left]
  · have he : draw x ⁻¹' A = (Iio (1/2))ᶜ := by
      ext u
      change draw x u ∈ A ↔ ¬u < 1/2
      unfold draw
      by_cases h : u < 1/2
      · rw [ite_eq_left h]; exact iff_of_false h1 (not_not.mpr h)
      · rw [ite_eq_right h]; exact iff_of_true h2 h
    simp [he, h1, h2, half_right]
  · have he : draw x ⁻¹' A = ∅ := by
      ext u
      change draw x u ∈ A ↔ u ∈ (∅ : Set ℝ)
      unfold draw
      by_cases h : u < 1/2
      · rw [ite_eq_left h]; exact iff_of_false h1 (notMem_empty u)
      · rw [ite_eq_right h]; exact iff_of_false h2 (notMem_empty u)
    simp [he, h1, h2]

/-- Redraw the second coordinate at a retained first coordinate. -/
def line : Kernel ℝ (ℝ × ℝ) := Kernel.id ×ₖ Kernel.const ℝ unitDraw

theorem line_apply (t : ℝ) : line t = unitDraw.map (Prod.mk t) := by
  rw [line, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]

/-- The section of the auxiliary value. -/
def Q : Kernel Aux (ℝ × ℝ) where
  toFun := Sum.elim (fun _ => prior) line
  measurable' := Measurable.sumElim measurable_const line.measurable

@[simp] theorem Q_inl (u : Unit) : Q (Sum.inl u) = prior := rfl

theorem Q_inr (t : ℝ) : Q (Sum.inr t) = unitDraw.map (Prod.mk t) := line_apply t

/-- The retained section is the second-coordinate redraw of the pool example. -/
theorem Q_redraw (p : ℝ × ℝ) : Q (Sum.inr p.1) = Menu.redrawSnd unitDraw p := by
  rw [Q_inr, Menu.redrawSnd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod]

instance : IsMarkovKernel Q :=
  ⟨fun w => by
    cases w with
    | inl u => rw [Q_inl]; infer_instance
    | inr t => rw [Q_inr]; infer_instance⟩

/-- The law of the auxiliary value under the prior. -/
def ν : Measure Aux :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inl () : Aux) + (2⁻¹ : ℝ≥0∞) • unitDraw.map Sum.inr

instance : IsProbabilityMeasure ν :=
  ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩

/-- The seed with its auxiliary value has the auxiliary law with its
section. This is the joint identity for the shared comparison. -/
theorem joint : (prior ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hl : Measurable fun x : ℝ × ℝ => f (Sum.inl (), x) := hf.comp measurable_prodMk_left
  have hr : Measurable fun x : ℝ × ℝ => f (Sum.inr x.1, x) :=
    hf.comp ((measurable_inr.comp measurable_fst).prodMk measurable_id)
  have hQ : Measurable fun w => ∫⁻ x, f (w,x) ∂Q w := hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf measurable_swap, Measure.lintegral_compProd (f := fun p => f p.swap) (hf.comp measurable_swap),
    Measure.lintegral_compProd hf]
  have hD (x : ℝ × ℝ) : ∫⁻ w, f (Prod.swap (x,w)) ∂D x =
      2⁻¹ * f (Sum.inl (), x) + 2⁻¹ * f (Sum.inr x.1, x) := by
    have hm : Measurable fun w : Aux => f (Prod.swap (x,w)) := hf.comp measurable_prodMk_right
    rw [D_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    rfl
  simp_rw [hD]
  rw [lintegral_add_left (hl.const_mul _), lintegral_const_mul _ hl, lintegral_const_mul _ hr,
    ν, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hQ, lintegral_map hQ measurable_inr, Q_inl]
  congr 2
  rw [lintegral_prod _ hr.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [Q_inr, lintegral_map (f := fun x => f (Sum.inr t, x)) (hf.comp measurable_prodMk_left)
    measurable_prodMk_left]

/-- The auxiliary law is the prior average of the auxiliary kernel. -/
theorem bind_prior : D ∘ₘ prior = ν := by
  rw [← Measure.snd_compProd, ← Measure.fst_compProd ν Q, ← joint, Measure.fst,
    Measure.map_map measurable_fst measurable_swap]
  rfl

private theorem ae_open : ∀ᵐ y ∂unitDraw, y ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private theorem rank_cases (p : ℝ × ℝ) (h : p.2 ∈ Ioo (0:ℝ) 1) :
    rank p = p.2 ∨ rank p = 1-p.2 := by
  rw [rank, ite_eq_left h]
  split
  · exact min_choice _ _
  split
  · exact max_choice _ _
  exact Or.inl rfl

private theorem unit_atomless : NullSingletonClass unitDraw := by
  unfold unitDraw; infer_instance

/-- Every section has an atomless rank law. -/
instance atomless (w : Aux) : NullSingletonClass ((Q w).map rank) := by
  have := unit_atomless
  cases w with
  | inl u => rw [Q_inl, Pool.Square.map_rank]; exact unit_atomless
  | inr t =>
    refine ⟨fun c => ?_⟩
    have hm : Measurable (rank ∘ Prod.mk t) := measurable_rank.comp measurable_prodMk_left
    have hn (b : ℝ) : ∀ᵐ y ∂unitDraw, y ≠ b := by
      rw [ae_iff]; simp
    rw [Q_inr, Measure.map_map measurable_rank measurable_prodMk_left,
      Measure.map_apply hm (measurableSet_singleton c)]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [ae_open, hn c, hn (1-c)] with y hy h1 h2 h
    have h : rank (t,y) = c := h
    rcases rank_cases (t,y) hy with e | e
    · exact h1 (e.symm.trans h)
    · exact h2 (by linarith [e.symm.trans h])

private theorem mass_eq (μ : Measure (ℝ × ℝ)) (a : ℝ) :
    Pool.mass μ rank a = μ.real (rank ⁻¹' Iio a) :=
  integral_indicator_one (measurable_rank measurableSet_Iio)

theorem mass_nonneg (w : Aux) (a : ℝ) : 0 ≤ Pool.mass (Q w) rank a := by
  rw [mass_eq]; exact measureReal_nonneg

theorem mass_le_one (w : Aux) (a : ℝ) : Pool.mass (Q w) rank a ≤ 1 := by
  rw [mass_eq]; exact measureReal_le_one

/-- The full square has the uniform rank law. -/
theorem mass_inl (u : Unit) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    Pool.mass (Q (Sum.inl u)) rank a = a := by
  rw [mass_eq, Q_inl, measureReal_def, ← Measure.map_apply measurable_rank measurableSet_Iio,
    Pool.Square.map_rank, Mix.coin_true ⟨a,ha⟩, ENNReal.toReal_ofReal ha.1]

/-- At the half cut the retained section has mass equal to its coordinate. -/
theorem mass_inr {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Pool.mass (Q (Sum.inr t)) rank (1/2) = t := by
  rw [Q_redraw (t,0)]
  exact Pool.Square.half_mass (t,0) ht

/-- The two auxiliary values available to one seed have different sections. -/
theorem Q_ne (t : ℝ) : Q (Sum.inl ()) ≠ Q (Sum.inr t) := by
  have := unit_atomless
  intro h
  have hs : MeasurableSet (Prod.fst ⁻¹' {t} : Set (ℝ × ℝ)) :=
    measurable_fst (measurableSet_singleton t)
  have h1 : Q (Sum.inl ()) (Prod.fst ⁻¹' {t}) = 0 := by
    rw [Q_inl, measurePreserving_fst.measure_preimage (measurableSet_singleton t).nullMeasurableSet]
    exact measure_singleton t
  have h2 : Q (Sum.inr t) (Prod.fst ⁻¹' {t}) = 1 := by
    rw [Q_inr, Measure.map_apply measurable_prodMk_left hs]
    have he : Prod.mk t ⁻¹' (Prod.fst ⁻¹' {t} : Set (ℝ × ℝ)) = univ := by ext; simp
    rw [he, measure_univ]
  rw [h, h2] at h1
  exact one_ne_zero h1

private theorem singletons : MeasurableSingletonClass Aux :=
  ⟨fun w => by
    cases w with
    | inl u => rw [← image_singleton]; exact measurableSet_inl_image.mpr (measurableSet_singleton u)
    | inr t => rw [← image_singleton]; exact measurableSet_inr_image.mpr (measurableSet_singleton t)⟩

/-- An integral against the auxiliary kernel is the average of the two values. -/
theorem integral_D (h : Aux → ℝ) (x : ℝ × ℝ) :
    ∫ w, h w ∂D x = (h (Sum.inl ()) + h (Sum.inr x.1)) / 2 := by
  have := singletons
  have hi (a : Aux) : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [D_eq, integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The average strict section mass at each seed and cut. -/
theorem average_mass_eq (x : ℝ × ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ∫ w, Pool.mass (Q w) rank a ∂D x = (a + Pool.mass (Q (Sum.inr x.1)) rank a) / 2 := by
  rw [integral_D, mass_inl () ha]

/-- At every seed the full square alone keeps half of each cut on average. -/
theorem average_mass (x : ℝ × ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    a / 2 ≤ ∫ w, Pool.mass (Q w) rank a ∂D x := by
  rw [average_mass_eq x ha]
  linarith [mass_nonneg (Sum.inr x.1) a]

/-- The marginal lower bound at the half cut, at every seed. -/
theorem average_half (x : ℝ × ℝ) : 1/4 ≤ ∫ w, Pool.mass (Q w) rank (1/2) ∂D x := by
  have h := average_mass x (a := 1/2) ⟨by norm_num, by norm_num⟩
  linarith

/-- On the square the average at the half cut is explicit. -/
theorem average_half_eq (x : ℝ × ℝ) (hx : x.1 ∈ Icc (0:ℝ) 1) :
    ∫ w, Pool.mass (Q w) rank (1/2) ∂D x = 1/4 + x.1/2 := by
  rw [average_mass_eq x ⟨by norm_num, by norm_num⟩, mass_inr hx]
  ring

/-- The sections with small positive mass at the half cut. -/
def small (ε : ℝ) : Set Aux :=
  {w | 0 < Pool.mass (Q w) rank (1/2) ∧ Pool.mass (Q w) rank (1/2) < ε}

private theorem unit_Ioo {δ : ℝ} (h1 : δ ≤ 1) :
    unitDraw (Ioo 0 δ) = ENNReal.ofReal δ := by
  rw [unitDraw, Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, Real.volume_Ioo,
    max_self, min_eq_left h1, sub_zero]

private theorem inr_small {ε t : ℝ} (ht : t ∈ Ioo 0 (min ε 1)) : Sum.inr t ∈ small ε := by
  have hm := mass_inr ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩
  change 0 < Pool.mass (Q (Sum.inr t)) rank (1/2) ∧ Pool.mass (Q (Sum.inr t)) rank (1/2) < ε
  rw [hm]
  exact ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩

/-- A quantitative lower bound for the probability of a small positive section. -/
theorem small_lower (ε : ℝ) : ENNReal.ofReal (min ε 1) / 2 ≤ ν (small ε) := by
  have hs : Ioo 0 (min ε 1) ⊆ (Sum.inr : ℝ → Aux) ⁻¹' small ε := fun t ht => inr_small ht
  have h1 : unitDraw (Ioo 0 (min ε 1)) ≤ (unitDraw.map (Sum.inr : ℝ → Aux)) (small ε) :=
    (measure_mono hs).trans (Measure.le_map_apply measurable_inr.aemeasurable _)
  rw [unit_Ioo (min_le_right _ _)] at h1
  rw [ν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
  exact (mul_le_mul_right h1 _).trans le_add_self

/-- Sections of arbitrarily small positive mass have positive probability. -/
theorem small_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ν {w | 0 < Pool.mass (Q w) rank (1/2) ∧ Pool.mass (Q w) rank (1/2) < ε} :=
  lt_of_lt_of_le (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (lt_min hε one_pos)).ne'
    ENNReal.ofNat_ne_top) (small_lower ε)

/-- No positive constant bounds the nonzero section masses below. -/
theorem no_floor {c : ℝ} (hc : 0 < c) :
    ¬∀ᵐ w ∂ν, Pool.mass (Q w) rank (1/2) = 0 ∨ c ≤ Pool.mass (Q w) rank (1/2) := by
  intro h
  have hs : small c ⊆
      {w | ¬(Pool.mass (Q w) rank (1/2) = 0 ∨ c ≤ Pool.mass (Q w) rank (1/2))} := by
    rintro w hw (e | e)
    · exact hw.1.ne' e
    · exact not_le.mpr hw.2 e
  exact (small_pos hc).ne' (measure_mono_null hs (ae_iff.mp h))

/-- A positive prior mass of seeds selects a small positive section with
probability at least one half. -/
theorem seed_small {ε : ℝ} (hε : 0 < ε) : 0 < prior {x | 2⁻¹ ≤ D x (small ε)} := by
  have hs : Prod.fst ⁻¹' Ioo 0 (min ε 1) ⊆ {x : ℝ × ℝ | 2⁻¹ ≤ D x (small ε)} := by
    intro x hx
    change 2⁻¹ ≤ D x (small ε)
    rw [D_eq, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    have hd : (1 : ℝ≥0∞) ≤ Measure.dirac (Sum.inr x.1 : Aux) (small ε) := by
      simp [inr_small hx]
    calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
      _ ≤ 2⁻¹ * Measure.dirac (Sum.inr x.1 : Aux) (small ε) := mul_le_mul_right hd _
      _ ≤ _ := le_add_self
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [measurePreserving_fst.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    unit_Ioo (min_le_right _ _)]
  exact ENNReal.ofReal_pos.mpr (lt_min hε one_pos)

/-- A candidate from the section of the auxiliary value, read from one
independent draw of the square. -/
def fresh (w : Aux) (v : ℝ × ℝ) : ℝ × ℝ :=
  if w.isLeft then v else (Sum.elim (fun _ => (0:ℝ)) id w, v.2)

theorem measurable_fresh : Measurable (Function.uncurry fresh) := by
  have hs : MeasurableSet {p : Aux × (ℝ × ℝ) | p.1.isLeft = true} := by
    have he : {p : Aux × (ℝ × ℝ) | p.1.isLeft = true} = Prod.fst ⁻¹' range Sum.inl := by
      ext ⟨w,v⟩; cases w <;> simp
    rw [he]
    exact measurable_fst measurableSet_range_inl
  exact Measurable.ite hs measurable_snd
    (((Measurable.sumElim measurable_const measurable_id).comp measurable_fst).prodMk
      measurable_snd.snd)

/-- The candidate has the section law at every auxiliary value. -/
theorem fresh_law (w : Aux) : prior.map (fresh w) = Q w := by
  cases w with
  | inl u =>
    have he : fresh (Sum.inl u) = id := by ext v <;> rfl
    rw [he, Measure.map_id, Q_inl]
  | inr t =>
    have he : fresh (Sum.inr t) = Prod.mk t ∘ Prod.snd := by ext v <;> rfl
    rw [he, ← Measure.map_map measurable_prodMk_left measurable_snd,
      measurePreserving_snd.map_eq, Q_inr]

/-- The direct pool through one shared auxiliary value. One uniform
draws the auxiliary value from the seed. Every candidate is then read
from its own independent draw of the square through that value. -/
def pool (m : ℕ) (a : ℝ) (x : ℝ × ℝ) (e : ℝ × Pool.Block (ℝ × ℝ) m) : ℝ × ℝ :=
  Pool.auxiliary m rank draw fresh a x e

theorem measurable_pool (m : ℕ) :
    Measurable (fun t : ℝ × (ℝ × ℝ) × ℝ × Pool.Block (ℝ × ℝ) m => pool m t.1 t.2.1 t.2.2) :=
  Pool.measurable_auxiliary m measurable_rank measurable_draw measurable_fresh

/-- The direct pool has the shared conditional pool step at every cut and seed. -/
theorem pool_law (m : ℕ) (a : ℝ) (x : ℝ × ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) :
    (∫ e, f (pool m a x e) ∂unitDraw.prod (Pool.blockLaw prior m)) =
      Pool.step D Q m rank a f x :=
  Pool.auxiliary_law m measurable_rank measurable_draw draw_law measurable_fresh fresh_law a x
    hf hb

end ParticleReview.Shared.Square
