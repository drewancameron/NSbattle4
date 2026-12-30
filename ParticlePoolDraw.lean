module

public import ParticlePoolAverage
public import Challenge
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Finset.Sort

/-! # One uniform draw selecting among the eligible indices of a finite pool

Index zero is the seed and index `i.succ` is candidate `i`. The seed is
always eligible. Candidate `i` is eligible exactly when `z (y i) < a`. One
`unitDraw` coordinate `u` selects the eligible index of ordered position
`⌊u * n⌋₊`, where `n` is the number of eligible indices. Repeated locations
keep their separate indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Pool

/-! ### Equal cells of the unit interval -/

/-- The cell of `u` among `n` equal cells. Outside `(0,1)` the value is
reduced modulo `n`. -/
def drawSlot {n : ℕ} (hn : 0 < n) (u : ℝ) : Fin n :=
  ⟨⌊u * n⌋₊ % n, Nat.mod_lt _ hn⟩

theorem measurable_drawSlot {n : ℕ} (hn : 0 < n) : Measurable (drawSlot hn) :=
  (measurable_from_nat (f := fun k : ℕ => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n))).comp
    ((measurable_id.mul_const (n:ℝ)).nat_floor)

theorem unitDraw_drawSlot {n : ℕ} (hn : 0 < n) (j : Fin n) :
    unitDraw (drawSlot hn ⁻¹' {j}) = ENNReal.ofReal (1 / n) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hj : ((j:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hlen : (((j:ℕ):ℝ) + 1) / n - ((j:ℕ):ℝ) / n = 1 / n := by ring
  rw [unitDraw, Measure.restrict_apply (measurable_drawSlot hn (measurableSet_singleton j))]
  apply le_antisymm
  · refine (measure_mono (t := Ico (((j:ℕ):ℝ) / n) ((((j:ℕ):ℝ) + 1) / n)) ?_).trans_eq
      (by rw [Real.volume_Ico, hlen])
    rintro u ⟨hu, h0, h1⟩
    have hun : 0 ≤ u * n := mul_nonneg h0.le hn'.le
    have hlt : ⌊u * n⌋₊ < n := (Nat.floor_lt hun).2 (mul_lt_of_lt_one_left hn' h1)
    have he : ⌊u * n⌋₊ = j := by
      have h := congrArg Fin.val (show drawSlot hn u = j from hu)
      rwa [show (drawSlot hn u).val = ⌊u * n⌋₊ % n from rfl, Nat.mod_eq_of_lt hlt] at h
    obtain ⟨h2, h3⟩ := (Nat.floor_eq_iff hun).1 he
    exact ⟨(div_le_iff₀ hn').2 h2, (lt_div_iff₀ hn').2 h3⟩
  · refine (le_of_eq (by rw [Real.volume_Ioo, hlen])).trans
      (measure_mono (s := Ioo (((j:ℕ):ℝ) / n) ((((j:ℕ):ℝ) + 1) / n)) ?_)
    rintro u ⟨h2, h3⟩
    have h0 : 0 < u := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn'.le) h2
    have h2' := (div_lt_iff₀ hn').1 h2
    have h3' := (lt_div_iff₀ hn').1 h3
    have hun : 0 ≤ u * n := mul_nonneg h0.le hn'.le
    have he : ⌊u * n⌋₊ = j := (Nat.floor_eq_iff hun).2 ⟨h2'.le, h3'⟩
    refine ⟨?_, h0, ?_⟩
    · change drawSlot hn u = j
      apply Fin.ext
      change ⌊u * n⌋₊ % n = j
      rw [he, Nat.mod_eq_of_lt j.2]
    · by_contra h
      have h4 : (n:ℝ) ≤ u * n := le_mul_of_one_le_left hn'.le (not_lt.1 h)
      linarith

/-- Under `unitDraw` the cell is uniform on `Fin n`. -/
theorem integral_drawSlot {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    ∫ u, g (drawSlot hn u) ∂unitDraw = (∑ j, g j) / n := by
  have hs (j : Fin n) : MeasurableSet (drawSlot hn ⁻¹' {j}) :=
    measurable_drawSlot hn (measurableSet_singleton j)
  have h : (fun u => g (drawSlot hn u)) =
      fun u => ∑ j, (drawSlot hn ⁻¹' {j}).indicator (fun _ => g j) u := by
    funext u
    have h1 : ∀ j ∈ Finset.univ, j ≠ drawSlot hn u →
        (drawSlot hn ⁻¹' {j}).indicator (fun _ => g j) u = 0 := fun j _ hj =>
      indicator_of_notMem (fun h' : drawSlot hn u = j => hj h'.symm) _
    have h2 : (drawSlot hn ⁻¹' {drawSlot hn u}).indicator
        (fun _ => g (drawSlot hn u)) u = g (drawSlot hn u) :=
      indicator_of_mem (show drawSlot hn u = drawSlot hn u from rfl) _
    rw [Finset.sum_eq_single (drawSlot hn u) h1 (fun h' => absurd (Finset.mem_univ _) h'), h2]
  have hj (j : Fin n) :
      ∫ u, (drawSlot hn ⁻¹' {j}).indicator (fun _ => g j) u ∂unitDraw = g j / n := by
    rw [integral_indicator_const _ (hs j), measureReal_def, unitDraw_drawSlot hn j,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  rw [h, integral_finsetSum _ fun j _ => (integrable_const (g j)).indicator (hs j)]
  exact (Finset.sum_congr rfl fun j _ => hj j).trans (Finset.sum_div _ _ _).symm

/-! ### A uniform element of a finite set of indices -/

variable {m : ℕ}

/-- The element of `S` at the ordered position chosen by `drawSlot`.
The default `d` is used only for the empty set. -/
def drawFrom (S : Finset (Fin (m+1))) (d : Fin (m+1)) (u : ℝ) : Fin (m+1) :=
  if h : 0 < S.card then S.orderEmbOfFin rfl (drawSlot h u) else d

theorem drawFrom_mem {S : Finset (Fin (m+1))} (hS : S.Nonempty) (d : Fin (m+1)) (u : ℝ) :
    drawFrom S d u ∈ S := by
  unfold drawFrom
  split_ifs with h
  · exact S.orderEmbOfFin_mem rfl _
  · exact absurd hS.card_pos h

theorem measurable_drawFrom (S : Finset (Fin (m+1))) (d : Fin (m+1)) :
    Measurable (drawFrom S d) := by
  by_cases h : 0 < S.card
  · have he : drawFrom S d = (fun k => S.orderEmbOfFin rfl k) ∘ drawSlot h := by
      funext u
      simp only [drawFrom, h, ↓reduceDIte, Function.comp_apply]
    rw [he]
    exact Measurable.of_discrete.comp (measurable_drawSlot h)
  · have he : drawFrom S d = fun _ => d := by
      funext u
      simp only [drawFrom, h, ↓reduceDIte]
    rw [he]
    exact measurable_const

theorem integral_drawFrom {S : Finset (Fin (m+1))} (hS : S.Nonempty) (d : Fin (m+1))
    (g : Fin (m+1) → ℝ) :
    ∫ u, g (drawFrom S d u) ∂unitDraw = (∑ e ∈ S, g e) / S.card := by
  have h : 0 < S.card := hS.card_pos
  have he : (fun u => g (drawFrom S d u)) =
      fun u => (fun k => g (S.orderEmbOfFin rfl k)) (drawSlot h u) := by
    funext u
    simp only [drawFrom, h, ↓reduceDIte]
  rw [he, integral_drawSlot h fun k => g (S.orderEmbOfFin rfl k)]
  congr 1
  calc ∑ k, g (S.orderEmbOfFin rfl k) = ∑ e : S, g e :=
        Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl
    _ = ∑ e ∈ S, g e := Finset.sum_coe_sort S g

/-! ### Eligible indices of the seed and the pool -/

variable {X : Type} {z f : X → ℝ} {a b : ℝ}

/-- The seed passes unconditionally. Candidate `i` passes at the strict cut. -/
def passes (z : X → ℝ) (a : ℝ) (y : Fin m → X) (e : Fin (m+1)) : Prop :=
  Fin.cases (motive := fun _ => Prop) True (fun i => z (y i) < a) e

@[simp] theorem passes_zero (z : X → ℝ) (a : ℝ) (y : Fin m → X) : passes z a y 0 := by
  simp [passes]

@[simp] theorem passes_succ (z : X → ℝ) (a : ℝ) (y : Fin m → X) (i : Fin m) :
    passes z a y i.succ ↔ z (y i) < a := by
  simp [passes]

/-- Indices rather than locations. -/
def eligible (z : X → ℝ) (a : ℝ) (y : Fin m → X) : Finset (Fin (m+1)) :=
  open Classical in Finset.univ.filter (passes z a y)

theorem mem_eligible (z : X → ℝ) (a : ℝ) (y : Fin m → X) (e : Fin (m+1)) :
    e ∈ eligible z a y ↔ passes z a y e := by
  simp [eligible]

theorem zero_mem_eligible (z : X → ℝ) (a : ℝ) (y : Fin m → X) : 0 ∈ eligible z a y :=
  (mem_eligible z a y 0).2 (passes_zero z a y)

theorem eligible_nonempty (z : X → ℝ) (a : ℝ) (y : Fin m → X) : (eligible z a y).Nonempty :=
  ⟨0, zero_mem_eligible z a y⟩

theorem sum_eligible (z : X → ℝ) (a : ℝ) (y : Fin m → X) (g : Fin (m+1) → ℝ) :
    ∑ e ∈ eligible z a y, g e = g 0 + ∑ i, if z (y i) < a then g i.succ else 0 := by
  classical
  rw [eligible, Finset.sum_filter, Fin.sum_univ_succ]
  simp

theorem card_eligible (z : X → ℝ) (a : ℝ) (y : Fin m → X) :
    ((eligible z a y).card : ℝ) = 1 + ∑ i, if z (y i) < a then (1:ℝ) else 0 := by
  rw [← sum_eligible z a y fun _ => 1]
  simp

theorem eligible_congr {y : Fin m → X} (h : ∀ i, z (y i) < a ↔ z (y i) < b) :
    eligible z a y = eligible z b y := by
  ext e
  rw [mem_eligible, mem_eligible]
  induction e using Fin.cases with
  | zero => simp
  | succ i => simpa using h i

/-! ### The selected index and location -/

/-- Selected index. Zero is the seed. -/
def pickIndex (z : X → ℝ) (a : ℝ) (y : Fin m → X) (u : ℝ) : Fin (m+1) :=
  drawFrom (eligible z a y) 0 u

/-- Selected location among the seed `x` and the pool `y`. -/
def pick (z : X → ℝ) (a : ℝ) (x : X) (y : Fin m → X) (u : ℝ) : X :=
  (Fin.cons x y : Fin (m+1) → X) (pickIndex z a y u)

theorem pickIndex_mem (z : X → ℝ) (a : ℝ) (y : Fin m → X) (u : ℝ) :
    pickIndex z a y u ∈ eligible z a y :=
  drawFrom_mem (eligible_nonempty z a y) 0 u

theorem passes_pickIndex (z : X → ℝ) (a : ℝ) (y : Fin m → X) (u : ℝ) :
    passes z a y (pickIndex z a y u) :=
  (mem_eligible z a y _).1 (pickIndex_mem z a y u)

/-- The result is the seed or a candidate passing the strict cut. -/
theorem pick_eq (z : X → ℝ) (a : ℝ) (x : X) (y : Fin m → X) (u : ℝ) :
    pick z a x y u = x ∨ ∃ i, z (y i) < a ∧ pick z a x y u = y i := by
  have h := passes_pickIndex z a y u
  unfold pick
  generalize pickIndex z a y u = e at h ⊢
  induction e using Fin.cases with
  | zero => exact Or.inl (by simp)
  | succ i => exact Or.inr ⟨i, (passes_succ z a y i).1 h, by simp⟩

/-- An interior seed gives an interior result. -/
theorem pick_lt (hx : z x < a) (y : Fin m → X) (u : ℝ) : z (pick z a x y u) < a := by
  rcases pick_eq z a x y u with h | ⟨i, hi, h⟩
  · rwa [h]
  · rwa [h]

/-- Common pool and selection uniform at two cuts. The selections agree
unless a candidate changes eligibility. -/
theorem pickIndex_congr {y : Fin m → X} (h : ∀ i, z (y i) < a ↔ z (y i) < b) (u : ℝ) :
    pickIndex z a y u = pickIndex z b y u := by
  unfold pickIndex
  rw [eligible_congr h]

theorem pick_congr {y : Fin m → X} (h : ∀ i, z (y i) < a ↔ z (y i) < b) (x : X) (u : ℝ) :
    pick z a x y u = pick z b x y u := by
  unfold pick
  rw [pickIndex_congr h]

/-- Conditional on seed and pool the selected index is uniform on the
eligible indices. No measurability is required. -/
theorem integral_pickIndex (z : X → ℝ) (a : ℝ) (y : Fin m → X) (g : Fin (m+1) → ℝ) :
    ∫ u, g (pickIndex z a y u) ∂unitDraw =
      (g 0 + ∑ i, if z (y i) < a then g i.succ else 0) /
        (1 + ∑ i, if z (y i) < a then (1:ℝ) else 0) := by
  refine (integral_drawFrom (eligible_nonempty z a y) 0 g).trans ?_
  rw [sum_eligible, card_eligible]

/-- The selection uniform integrates to the pool average, for every seed
and every pool. No measurability or bound on `f` is required. -/
theorem integral_pick (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) (y : Fin m → X) :
    ∫ u, f (pick z a x y u) ∂unitDraw = avg z a f x y := by
  refine (integral_pickIndex z a y fun e => f ((Fin.cons x y : Fin (m+1) → X) e)).trans ?_
  simp only [Fin.cons_zero, Fin.cons_succ, avg]

theorem abs_pick_le {B : ℝ} (hb : ∀ x, |f x| ≤ B) (z : X → ℝ) (a : ℝ) (x : X)
    (y : Fin m → X) (u : ℝ) : |f (pick z a x y u)| ≤ B :=
  hb _

/-! ### Joint measurability -/

variable [MeasurableSpace X]

theorem measurableSet_eligible (hz : Measurable z) (S : Finset (Fin (m+1))) :
    MeasurableSet {p : ℝ × (Fin m → X) | eligible z p.1 p.2 = S} := by
  have h : {p : ℝ × (Fin m → X) | eligible z p.1 p.2 = S} =
      ⋂ e : Fin (m+1), {p | passes z p.1 p.2 e ↔ e ∈ S} := by
    ext p
    simp [Finset.ext_iff, mem_eligible]
  rw [h]
  refine MeasurableSet.iInter fun e => ?_
  have hp : MeasurableSet {p : ℝ × (Fin m → X) | passes z p.1 p.2 e} := by
    induction e using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [passes_succ]
      exact measurableSet_lt (hz.comp ((measurable_pi_apply i).comp measurable_snd))
        measurable_fst
  by_cases he : e ∈ S
  · simpa [he] using hp
  · simpa [he, Set.compl_ofPred] using hp.compl

/-- Selected index for measurably varying cut, pool and uniform. Use this
form in compositions. It avoids unfolding the ordered enumeration. -/
theorem measurable_pickIndex_of {Ω : Type} [MeasurableSpace Ω] {a : Ω → ℝ}
    {y : Ω → Fin m → X} {u : Ω → ℝ} (hz : Measurable z) (ha : Measurable a)
    (hy : Measurable y) (hu : Measurable u) :
    Measurable (fun ω => pickIndex z (a ω) (y ω) (u ω)) := by
  refine measurable_to_countable' fun e => ?_
  have h : (fun ω => pickIndex z (a ω) (y ω) (u ω)) ⁻¹' {e} =
      ⋃ S : Finset (Fin (m+1)),
        ((fun ω => (a ω, y ω)) ⁻¹' {p : ℝ × (Fin m → X) | eligible z p.1 p.2 = S}) ∩
          ((fun ω => drawFrom S 0 (u ω)) ⁻¹' {e}) := by
    ext ω
    simp [pickIndex]
  rw [h]
  exact MeasurableSet.iUnion fun S => ((ha.prodMk hy) (measurableSet_eligible hz S)).inter
    (((measurable_drawFrom S 0).comp hu) (measurableSet_singleton e))

/-- Joint measurability of the selected index in the cut, pool and uniform. -/
theorem measurable_pickIndex (m : ℕ) (hz : Measurable z) :
    Measurable (fun t : (ℝ × (Fin m → X)) × ℝ => pickIndex z t.1.1 t.1.2 t.2) :=
  measurable_pickIndex_of hz (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd

/-- A measurably chosen entry of a measurable seed and pool. -/
theorem measurable_cons_apply {Ω : Type} [MeasurableSpace Ω] {x : Ω → X}
    {y : Ω → Fin m → X} {k : Ω → Fin (m+1)} (hx : Measurable x) (hy : Measurable y)
    (hk : Measurable k) :
    Measurable (fun ω => (Fin.cons (x ω) (y ω) : Fin (m+1) → X) (k ω)) := by
  intro s hs
  have h : (fun ω => (Fin.cons (x ω) (y ω) : Fin (m+1) → X) (k ω)) ⁻¹' s =
      ⋃ e : Fin (m+1), (k ⁻¹' {e}) ∩
        ((fun ω => (Fin.cons (x ω) (y ω) : Fin (m+1) → X) e) ⁻¹' s) := by
    ext ω
    simp
  rw [h]
  refine MeasurableSet.iUnion fun e => (hk (measurableSet_singleton e)).inter ?_
  induction e using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact hx hs
  | succ i =>
    simp only [Fin.cons_succ]
    exact ((measurable_pi_apply i).comp hy) hs

/-- Selected location for measurably varying cut, seed, pool and uniform.
Use this form in compositions. -/
theorem measurable_pick_of {Ω : Type} [MeasurableSpace Ω] {a : Ω → ℝ} {x : Ω → X}
    {y : Ω → Fin m → X} {u : Ω → ℝ} (hz : Measurable z) (ha : Measurable a)
    (hx : Measurable x) (hy : Measurable y) (hu : Measurable u) :
    Measurable (fun ω => pick z (a ω) (x ω) (y ω) (u ω)) := by
  have hi := measurable_pickIndex_of hz ha hy hu
  unfold pick
  exact measurable_cons_apply hx hy hi

/-- Joint measurability in the cut, seed, pool and uniform, with the
argument order of `measurable_avg`. -/
theorem measurable_pick (m : ℕ) (hz : Measurable z) :
    Measurable (fun t : ((ℝ × X) × (Fin m → X)) × ℝ =>
      pick z t.1.1.1 t.1.1.2 t.1.2 t.2) :=
  measurable_pick_of hz (measurable_fst.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) measurable_snd

/-- Composition with a measurable test. -/
theorem measurable_comp_pick (m : ℕ) (hz : Measurable z) (hf : Measurable f) :
    Measurable (fun t : ((ℝ × X) × (Fin m → X)) × ℝ =>
      f (pick z t.1.1.1 t.1.1.2 t.1.2 t.2)) :=
  hf.comp (measurable_pick m hz)

/-- Integrating the selection uniform and then the pool gives `op`. -/
theorem integral_pick_pool (μ : Measure X) (m : ℕ) (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) :
    ∫ y : Fin m → X, ∫ u, f (pick z a x y u) ∂unitDraw ∂Measure.pi (fun _ => μ) =
      op μ m z a f x := by
  simp only [integral_pick]
  rfl

end ParticleReview.Pool
