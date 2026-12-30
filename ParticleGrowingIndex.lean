module

public import ParticlePoolSampling
public import ParticlePoolLimit
public import ParticleSliceSampler

/-! # Seed-index coupling of a finite pool with one exact section draw

One section `μ` of the prior, one strict cut `a` and one seed `x`. The
noise is a candidate block `Pool.Block V m` and one further independent
uniform, under `(Pool.blockLaw ν m).prod unitDraw`. The generator `g`
sends candidate noise to the section, `ν.map g = μ`. The pool row is
`Pool.pick z a x (g ∘ w.1.1) w.1.2`.

The coupled row keeps the pool point whenever a fresh index wins. Only
when the seed index wins does it spend the extra uniform on an exact
draw `G a x w.2`. A seed vote is counted by index, so a fresh candidate
located at the seed still counts as fresh.

* `coupled` and `seedWins` are the interface.
* `measurable_coupled` and `measurable_coupled_of` give joint
  measurability, the second with generator and exact sampler depending
  measurably on an auxiliary parameter.
* `map_coupled` gives the exact marginal at every cut and seed,
  including null sections.
* `seed_probability` gives the exact probability of a seed win.
* `coupled_ne_pick_le` bounds the disagreement with the pool row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing

variable {V X P : Type} [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace P]
    {m : ℕ} {z f : X → ℝ} {g : V → X} {G : ℝ → X → ℝ → X} {a : ℝ} {x : X}

/-! ### Interface -/

/-- The selected pool point when a fresh index wins and the supplied
point `e` when the seed index wins. -/
def couple (z : X → ℝ) (a : ℝ) (x : X) (y : Fin m → X) (u : ℝ) (e : X) : X :=
  if Pool.pickIndex z a y u = 0 then e else Pool.pick z a x y u

/-- Candidate block and one further uniform for the exact draw. -/
abbrev indexLaw (ν : Measure V) (m : ℕ) : Measure (Pool.Block V m × ℝ) :=
  (Pool.blockLaw ν m).prod unitDraw

/-- The coupled exact row. The candidates are `g ∘ w.1.1`, the selection
uniform is `w.1.2` and the exact sampler `G` reads `w.2`. -/
def coupled (m : ℕ) (z : X → ℝ) (g : V → X) (G : ℝ → X → ℝ → X) (a : ℝ) (x : X)
    (w : Pool.Block V m × ℝ) : X :=
  couple z a x (g ∘ w.1.1) w.1.2 (G a x w.2)

/-- The seed index wins the pool. This does not depend on the seed. -/
def seedWins (m : ℕ) (z : X → ℝ) (g : V → X) (a : ℝ) : Set (Pool.Block V m × ℝ) :=
  {w | Pool.pickIndex z a (g ∘ w.1.1) w.1.2 = 0}

/-! ### Pathwise properties -/

omit [MeasurableSpace V] [MeasurableSpace X] in
/-- The pool row in the form of `Pool.sample`. -/
theorem pick_eq_sample (m : ℕ) (z : X → ℝ) (g : V → X) (a : ℝ) (x : X)
    (w : Pool.Block V m × ℝ) :
    Pool.pick z a x (g ∘ w.1.1) w.1.2 = Pool.sample m z (fun _ => g) a x w.1 := rfl

omit [MeasurableSpace V] [MeasurableSpace X] in
theorem coupled_of_seed {w : Pool.Block V m × ℝ} (h : w ∈ seedWins m z g a) :
    coupled m z g G a x w = G a x w.2 :=
  ite_eq_left h

omit [MeasurableSpace V] [MeasurableSpace X] in
theorem coupled_of_fresh {w : Pool.Block V m × ℝ} (h : w ∉ seedWins m z g a) :
    coupled m z g G a x w = Pool.pick z a x (g ∘ w.1.1) w.1.2 :=
  ite_eq_right h

omit [MeasurableSpace V] [MeasurableSpace X] in
/-- A fresh winner is a candidate strictly below the cut, for every seed. -/
theorem coupled_fresh {w : Pool.Block V m × ℝ} (h : w ∉ seedWins m z g a) :
    ∃ i, z (g (w.1.1 i)) < a ∧ coupled m z g G a x w = g (w.1.1 i) := by
  rw [coupled_of_fresh h]
  have hp := Pool.passes_pickIndex z a (g ∘ w.1.1) w.1.2
  rcases Fin.eq_zero_or_eq_succ (Pool.pickIndex z a (g ∘ w.1.1) w.1.2) with h0 | ⟨i,hi⟩
  · exact absurd h0 h
  · rw [hi,Pool.passes_succ] at hp
    exact ⟨i,hp,by rw [Pool.pick,hi,Fin.cons_succ]; rfl⟩

omit [MeasurableSpace V] [MeasurableSpace X] in
/-- The two rows can differ only when the seed index wins. -/
theorem disagree_subset (m : ℕ) (z : X → ℝ) (g : V → X) (G : ℝ → X → ℝ → X) (a : ℝ) (x : X) :
    {w : Pool.Block V m × ℝ | coupled m z g G a x w ≠ Pool.pick z a x (g ∘ w.1.1) w.1.2} ⊆
      seedWins m z g a :=
  fun _ hw => by_contra fun h => hw (coupled_of_fresh h)

/-! ### Joint measurability -/

/-- Every argument may vary measurably. -/
theorem measurable_couple_of {Ω : Type} [MeasurableSpace Ω] {a : Ω → ℝ} {x : Ω → X}
    {y : Ω → Fin m → X} {u : Ω → ℝ} {e : Ω → X} (hz : Measurable z) (ha : Measurable a)
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) (he : Measurable e) :
    Measurable (fun ω => couple z (a ω) (x ω) (y ω) (u ω) (e ω)) :=
  Measurable.ite ((Pool.measurable_pickIndex_of hz ha hy hu) (measurableSet_singleton 0)) he
    (Pool.measurable_pick_of hz ha hx hy hu)

/-- Generator and exact sampler depending measurably on a parameter. -/
theorem measurable_coupled_of (m : ℕ) (hz : Measurable z) {g : P → V → X}
    (hg : Measurable (Function.uncurry g)) {G : P → ℝ → X → ℝ → X}
    (hG : Measurable (fun t : P × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Measurable (fun t : P × ℝ × X × (Pool.Block V m × ℝ) =>
      coupled m z (g t.1) (G t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  have hy : Measurable (fun t : P × ℝ × X × (Pool.Block V m × ℝ) => g t.1 ∘ t.2.2.2.1.1) :=
    Measurable.of_eval fun _ => hg.comp (measurable_fst.prodMk measurable_snd.snd.snd.fst.fst.eval)
  exact measurable_couple_of hz measurable_snd.fst measurable_snd.snd.fst hy
    measurable_snd.snd.snd.fst.snd (hG.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd))))

/-- Joint measurability in the cut, the seed and the noise. -/
theorem measurable_coupled (m : ℕ) (hz : Measurable z) (hg : Measurable g)
    (hG : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2)) :
    Measurable (fun t : ℝ × X × (Pool.Block V m × ℝ) => coupled m z g G t.1 t.2.1 t.2.2) := by
  have hy : Measurable (fun t : ℝ × X × (Pool.Block V m × ℝ) => g ∘ t.2.2.1.1) :=
    Measurable.of_eval fun _ => hg.comp measurable_snd.snd.fst.fst.eval
  exact measurable_couple_of hz measurable_fst measurable_snd.fst hy measurable_snd.snd.fst.snd
    (hG.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))

/-- Measurability in the noise alone needs only the section of `G`. -/
theorem measurable_coupled_noise (m : ℕ) (hz : Measurable z) (hg : Measurable g)
    (hG : Measurable (G a x)) : Measurable (coupled m z g G a x) := by
  have hy : Measurable (fun w : Pool.Block V m × ℝ => g ∘ w.1.1) :=
    Measurable.of_eval fun _ => hg.comp measurable_fst.fst.eval
  exact measurable_couple_of hz measurable_const measurable_const hy measurable_fst.snd
    (hG.comp measurable_snd)

theorem measurableSet_seedWins (m : ℕ) (hz : Measurable z) (hg : Measurable g) (a : ℝ) :
    MeasurableSet (seedWins m z g a) := by
  have hy : Measurable (fun w : Pool.Block V m × ℝ => g ∘ w.1.1) :=
    Measurable.of_eval fun _ => hg.comp measurable_fst.fst.eval
  exact (Pool.measurable_pickIndex_of hz measurable_const hy measurable_fst.snd)
    (measurableSet_singleton 0)

/-! ### The index law with an arbitrary seed value -/

private theorem measurable_seedValue (m : ℕ) (hz : Measurable z) (hf : Measurable f)
    (a v : ℝ) :
    Measurable (fun y : Fin m → X => (v + ∑ i, if z (y i) < a then f (y i) else 0) /
      (1 + ∑ i, if z (y i) < a then (1:ℝ) else 0)) := by
  have h (i : Fin m) : MeasurableSet {y : Fin m → X | z (y i) < a} :=
    measurableSet_lt (hz.comp (measurable_pi_apply i)) measurable_const
  exact (measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (h i) (hf.comp (measurable_pi_apply i)) measurable_const)).div
    (measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (h i) measurable_const measurable_const))

/-- The pool average with the seed value replaced by an arbitrary number.
A second copy of the space carries a seed which never passes. -/
private theorem integral_seedValue (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)
    (hz : Measurable z) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a v : ℝ) :
    (∫ y : Fin m → X, (v + ∑ i, if z (y i) < a then f (y i) else 0) /
        (1 + ∑ i, if z (y i) < a then (1:ℝ) else 0) ∂Measure.pi fun _ => μ) =
      Pool.hold m (Pool.mass μ z a) * v +
        Pool.rate m (Pool.mass μ z a) * ∫ t, if z t < a then f t else 0 ∂μ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let ι : X → X × Bool := fun y => (y,true)
  have hι : Measurable ι := measurable_id.prodMk measurable_const
  let z' : X × Bool → ℝ := fun p => if p.2 = true then z p.1 else a
  let f' : X × Bool → ℝ := fun p => if p.2 = true then f p.1 else v
  have hs : MeasurableSet {p : X × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hz' : Measurable z' := Measurable.ite hs (hz.comp measurable_fst) measurable_const
  have hf' : Measurable f' := Measurable.ite hs (hf.comp measurable_fst) measurable_const
  have hb' : ∀ p, |f' p| ≤ max B |v| := fun p => by
    by_cases h : p.2 = true
    · simp only [f',h,ite_true]
      exact (hb _).trans (le_max_left _ _)
    · simp only [f',h]
      exact le_max_right _ _
  have hint (k : X × Bool → ℝ) (hk : Measurable k) : ∫ t, k t ∂μ.map ι = ∫ y, k (ι y) ∂μ :=
    integral_map hι.aemeasurable hk.aestronglyMeasurable
  have hlt : MeasurableSet {p : X × Bool | z' p < a} := measurableSet_lt hz' measurable_const
  have hmass : Pool.mass (μ.map ι) z' a = Pool.mass μ z a := by
    unfold Pool.mass
    rw [hint _ (Measurable.ite hlt measurable_const measurable_const)]
    simp [z',ι]
  have hpart : (∫ t, if z' t < a then f' t else 0 ∂μ.map ι) =
      ∫ t, if z t < a then f t else 0 ∂μ := by
    rw [hint _ (Measurable.ite hlt hf' measurable_const)]
    simp [z',f',ι]
  have hpi : (Measure.pi fun _ : Fin m => μ).map (fun y i => ι (y i)) =
      Measure.pi fun _ : Fin m => μ.map ι :=
    Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ => ι) (fun _ => hι.aemeasurable)
  have hmap : Measurable (fun y : Fin m → X => fun i => ι (y i)) :=
    Measurable.of_eval fun i => hι.comp (measurable_pi_apply i)
  have havg : Measurable (Pool.avg (m := m) z' a f' (x₀,false)) :=
    (Pool.measurable_avg m hz' hf').comp (measurable_const (a := (a,(x₀,false))) |>.prodMk
      measurable_id)
  have hop := Pool.op_eq (μ.map ι) m hz' hf' hb' a (x₀,false)
  rw [Pool.op,← hpi,integral_map hmap.aemeasurable havg.aestronglyMeasurable,hmass,hpart] at hop
  rw [← show f' (x₀,false) = v by simp [f'],← hop]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [Pool.avg,z',f',ι]

variable {μ : Measure X} {ν : Measure V} [IsProbabilityMeasure ν]

/-- Average over the candidate block of a function of the winning index,
with value `v` at the seed index and `f` at the winning fresh point. -/
private theorem integral_index (m : ℕ) (hz : Measurable z) (hg : Measurable g)
    (hν : ν.map g = μ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a v : ℝ) :
    (∫ b, (Fin.cons v (fun i => f (g (b.1 i))) : Fin (m+1) → ℝ)
        (Pool.pickIndex z a (g ∘ b.1) b.2) ∂Pool.blockLaw ν m) =
      Pool.hold m (Pool.mass μ z a) * v +
        Pool.rate m (Pool.mass μ z a) * ∫ t, if z t < a then f t else 0 ∂μ := by
  have : IsProbabilityMeasure μ := hν ▸ (inferInstance : IsProbabilityMeasure (ν.map g))
  have hy : Measurable (fun b : Pool.Block V m => g ∘ b.1) :=
    Measurable.of_eval fun _ => hg.comp measurable_fst.eval
  have hfy : Measurable (fun b : Pool.Block V m => fun i => f (g (b.1 i))) :=
    Measurable.of_eval fun _ => hf.comp (hg.comp measurable_fst.eval)
  have hm : Measurable (fun b : Pool.Block V m =>
      (Fin.cons v (fun i => f (g (b.1 i))) : Fin (m+1) → ℝ)
        (Pool.pickIndex z a (g ∘ b.1) b.2)) :=
    Pool.measurable_cons_apply measurable_const hfy
      (Pool.measurable_pickIndex_of hz measurable_const hy measurable_snd)
  have hi : Integrable (fun b : Pool.Block V m =>
      (Fin.cons v (fun i => f (g (b.1 i))) : Fin (m+1) → ℝ)
        (Pool.pickIndex z a (g ∘ b.1) b.2)) (Pool.blockLaw ν m) :=
    .of_bound hm.aestronglyMeasurable (max B |v|) (ae_of_all _ fun b => by
      rw [Real.norm_eq_abs]
      rcases Fin.eq_zero_or_eq_succ (Pool.pickIndex z a (g ∘ b.1) b.2) with h | ⟨i,h⟩
      · rw [h,Fin.cons_zero]
        exact le_max_right _ _
      · rw [h,Fin.cons_succ]
        exact (hb _).trans (le_max_left _ _))
  have hd : (Measure.pi fun _ : Fin m => ν).map (fun w => g ∘ w) = Measure.pi fun _ : Fin m => μ := by
    rw [← hν]
    exact Measure.pi_map_pi (μ := fun _ : Fin m => ν) (f := fun _ => g)
      (fun _ => hg.aemeasurable)
  have hc : Measurable (fun w : Fin m → V => g ∘ w) :=
    Measurable.of_eval fun _ => hg.comp (measurable_pi_apply _)
  rw [Pool.blockLaw,integral_prod _ hi,← integral_seedValue μ m hz hf hb a v,← hd,
    integral_map hc.aemeasurable (measurable_seedValue m hz hf a v).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  refine (Pool.integral_pickIndex z a (g ∘ w)
    (Fin.cons v (fun i => f (g (w i))) : Fin (m+1) → ℝ)).trans ?_
  simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply]

/-! ### The probability of a seed win -/

/-- The seed index wins with probability exactly `hold m (mass μ z a)`,
on the candidate block alone. -/
theorem blockLaw_seed (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (a : ℝ) :
    (Pool.blockLaw ν m).real {b | Pool.pickIndex z a (g ∘ b.1) b.2 = 0} =
      Pool.hold m (Pool.mass μ z a) := by
  have hy : Measurable (fun b : Pool.Block V m => g ∘ b.1) :=
    Measurable.of_eval fun _ => hg.comp measurable_fst.eval
  have hs : MeasurableSet {b : Pool.Block V m | Pool.pickIndex z a (g ∘ b.1) b.2 = 0} :=
    (Pool.measurable_pickIndex_of hz measurable_const hy measurable_snd)
      (measurableSet_singleton 0)
  have h := integral_index (ν := ν) (f := fun _ => 0) m hz hg hν measurable_const
    (B := 0) (fun _ => by simp) a 1
  rw [← integral_indicator_one hs]
  simp only [ite_self,integral_zero,mul_zero,add_zero,mul_one] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  rcases Fin.eq_zero_or_eq_succ (Pool.pickIndex z a (g ∘ b.1) b.2) with h0 | ⟨i,hi⟩
  · simp [h0]
  · simp [hi]

/-- The seed index wins with probability exactly `hold m (mass μ z a)`. -/
theorem seed_probability (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (a : ℝ) :
    (indexLaw ν m).real (seedWins m z g a) = Pool.hold m (Pool.mass μ z a) := by
  have hy : Measurable (fun b : Pool.Block V m => g ∘ b.1) :=
    Measurable.of_eval fun _ => hg.comp measurable_fst.eval
  have hs : MeasurableSet {b : Pool.Block V m | Pool.pickIndex z a (g ∘ b.1) b.2 = 0} :=
    (Pool.measurable_pickIndex_of hz measurable_const hy measurable_snd)
      (measurableSet_singleton 0)
  rw [← blockLaw_seed m hz hg hν a,measureReal_def,measureReal_def]
  congr 1
  have he : seedWins m z g a =
      {b : Pool.Block V m | Pool.pickIndex z a (g ∘ b.1) b.2 = 0} ×ˢ (univ : Set ℝ) := by
    ext w
    simp [seedWins]
  rw [he,indexLaw,Measure.prod_prod,measure_univ,mul_one]

theorem seed_measure (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (a : ℝ) :
    indexLaw ν m (seedWins m z g a) = ENNReal.ofReal (Pool.hold m (Pool.mass μ z a)) := by
  rw [← seed_probability m hz hg hν a,ofReal_measureReal]

/-! ### The exact marginal -/

/-- Mean of the exact redraw, including the held seed at a null section. -/
theorem integral_exact (μ : Measure X) [IsProbabilityMeasure μ] (hz : Measurable z)
    (hf : Measurable f) (a : ℝ) (x : X) :
    ∫ y, f y ∂Slice.exact μ z a x = Pool.sectionMean μ z a f x := by
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have hq : Pool.mass μ z a = μ.real {y | z y < a} := integral_indicator_one hs
  have hp : (∫ y, if z y < a then f y else 0 ∂μ) = ∫ y in {y | z y < a}, f y ∂μ :=
    integral_indicator hs
  unfold Pool.sectionMean
  by_cases h : μ {y | z y < a} = 0
  · rw [Slice.exact_null h,integral_dirac' _ _ hf.stronglyMeasurable,
      ite_eq_left (by rw [hq,measureReal_def,h,ENNReal.toReal_zero])]
  · have h0 : Pool.mass μ z a ≠ 0 := by
      rw [hq,measureReal_def]
      exact (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top _ _⟩)
    rw [Slice.exact_pos h,ite_eq_right h0,hp,hq,ProbabilityTheory.cond,integral_smul_measure,
      ENNReal.toReal_inv,measureReal_def,smul_eq_mul,inv_mul_eq_div]

/-- Expectation of a bounded test of the coupled row. -/
theorem integral_coupled (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (hG : Measurable (G a x)) (hl : unitDraw.map (G a x) = Slice.exact μ z a x)
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∫ w, f (coupled m z g G a x w) ∂indexLaw ν m = ∫ y, f y ∂Slice.exact μ z a x := by
  have : IsProbabilityMeasure μ := hν ▸ (inferInstance : IsProbabilityMeasure (ν.map g))
  have hc := measurable_coupled_noise m hz hg hG
  have hi : Integrable (fun w => f (coupled m z g G a x w)) (indexLaw ν m) :=
    .of_bound (hf.comp hc).aestronglyMeasurable B (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact hb _)
  have hin (b : Pool.Block V m) : (∫ u, f (coupled m z g G a x (b,u)) ∂unitDraw) =
      (Fin.cons (∫ y, f y ∂Slice.exact μ z a x) (fun i => f (g (b.1 i))) : Fin (m+1) → ℝ)
        (Pool.pickIndex z a (g ∘ b.1) b.2) := by
    rcases Fin.eq_zero_or_eq_succ (Pool.pickIndex z a (g ∘ b.1) b.2) with h | ⟨i,h⟩
    · rw [h,Fin.cons_zero,← hl,integral_map hG.aemeasurable hf.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [coupled,couple,h,ite_true]
    · rw [h,Fin.cons_succ]
      have he (u : ℝ) : f (coupled m z g G a x (b,u)) = f (g (b.1 i)) := by
        simp only [coupled,couple,Pool.pick,h,Fin.succ_ne_zero,ite_false,Fin.cons_succ,
          Function.comp_apply]
      simp [he]
  rw [indexLaw,integral_prod _ hi]
  simp only [hin]
  rw [integral_index m hz hg hν hf hb a,integral_exact μ hz hf a x]
  linear_combination Pool.op_bias μ m hz hf hb a x - Pool.op_eq μ m hz hf hb a x

/-- The coupled row has the exact redraw law at this cut and seed. A null
section holds the seed. -/
theorem map_coupled_of (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (hG : Measurable (G a x)) (hl : unitDraw.map (G a x) = Slice.exact μ z a x) :
    (indexLaw ν m).map (coupled m z g G a x) = Slice.exact μ z a x := by
  have : IsProbabilityMeasure μ := hν ▸ (inferInstance : IsProbabilityMeasure (ν.map g))
  have hc := measurable_coupled_noise m hz hg hG
  refine Measure.ext fun S hS => ?_
  have hi : Measurable (S.indicator (1 : X → ℝ)) := measurable_one.indicator hS
  have hb : ∀ y, |S.indicator (1 : X → ℝ) y| ≤ 1 := fun y => by
    by_cases h : y ∈ S <;> simp [h]
  have h := integral_coupled (ν := ν) m hz hg hν hG hl hi hb
  rw [← integral_map hc.aemeasurable hi.aestronglyMeasurable,integral_indicator_one hS,
    integral_indicator_one hS,measureReal_def,measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-- The exact marginal at every cut and every seed for a jointly
measurable exact sampler, including null sections. -/
theorem map_coupled (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (hG : Measurable (fun t : ℝ × X × ℝ => G t.1 t.2.1 t.2.2))
    (hl : ∀ a x, unitDraw.map (G a x) = Slice.exact μ z a x) (a : ℝ) (x : X) :
    (indexLaw ν m).map (coupled m z g G a x) = Slice.exact μ z a x :=
  map_coupled_of m hz hg hν
    (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (hl a x)

/-! ### Disagreement with the pool row -/

/-- The coupled row and the pool row differ with probability at most the
seed coefficient, for every seed, every exact sampler and every section,
with no measurability of the disagreement set required. -/
theorem coupled_ne_pick_le (m : ℕ) (hz : Measurable z) (hg : Measurable g) (hν : ν.map g = μ)
    (G : ℝ → X → ℝ → X) (a : ℝ) (x : X) :
    (indexLaw ν m).real
        {w | coupled m z g G a x w ≠ Pool.pick z a x (g ∘ w.1.1) w.1.2} ≤
      Pool.hold m (Pool.mass μ z a) := by
  rw [← seed_probability m hz hg hν a]
  exact measureReal_mono (disagree_subset m z g G a x)

/-- Above a positive floor for the section mass the disagreement is at
most `1 / ((m+1) c)`. -/
theorem coupled_ne_pick_le_floor (m : ℕ) (hz : Measurable z) (hg : Measurable g)
    (hν : ν.map g = μ) (G : ℝ → X → ℝ → X) (a : ℝ) (x : X) {c : ℝ} (hc : 0 < c)
    (hq : c ≤ Pool.mass μ z a) :
    (indexLaw ν m).real
        {w | coupled m z g G a x w ≠ Pool.pick z a x (g ∘ w.1.1) w.1.2} ≤
      1 / (((m:ℝ) + 1) * c) := by
  have : IsProbabilityMeasure μ := hν ▸ (inferInstance : IsProbabilityMeasure (ν.map g))
  have hm : Pool.mass μ z a ∈ Icc (0:ℝ) 1 := by
    rw [show Pool.mass μ z a = μ.real {y | z y < a} from
      integral_indicator_one (measurableSet_lt hz measurable_const)]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have hh : 0 ≤ Pool.hold m (Pool.mass μ z a) :=
    (pow_nonneg (sub_nonneg.mpr hm.2) m).trans (Pool.hold_bounds m hm).1
  refine (coupled_ne_pick_le m hz hg hν G a x).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((m:ℝ) + 1) * (c * Pool.hold m (Pool.mass μ z a)) := by ring
    _ ≤ ((m:ℝ) + 1) * (Pool.mass μ z a * Pool.hold m (Pool.mass μ z a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hh) (by positivity)
    _ ≤ ((m:ℝ) + 1) * (1 / ((m:ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (Pool.hold_mass_le m hm) (by positivity)
    _ = 1 := by field_simp

end ParticleReview.Growing
