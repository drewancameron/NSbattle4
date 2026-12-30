module

public import ParticleSectionTilt

/-! # A single signed crossing bound using the observed sum of squares

At the first crossing the wealth is at least exp a. At every later
time use exactly exp a. The hit at the current event can be read before
drawing the next order, slot and birth noise. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
open Real (exp exp_pos exp_le_exp)
open scoped Classical
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n k : ℕ} {u : ℝ}

private def earlier (i : Fin k) (p : Slice.Past X n k) : Slice.Past X n i :=
  (fun j => p.1 ⟨j,lt_trans j.isLt i.isLt⟩, (p.1 i).1)

private def scoreAt (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (u : ℝ) (p : Slice.Past X n k) :=
  u * pastSource π μ z F f p - u^2 * recordSum z (fun x => f x ^ 2) p

private def crossed (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (u a : ℝ) (p : Slice.Past X n k) : Prop :=
  ∃ i : Fin k, a ≤ scoreAt π μ z F f u (earlier i p)

private def wealth (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (u a : ℝ) (p : Slice.Past X n k) :=
  if crossed π μ z F f u a p then exp a else exp (scoreAt π μ z F f u p)

omit [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
private theorem scoreAt_past (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (u : ℝ) (k : ℕ) (ζ : DirectNoise X Ω n) :
    scoreAt π μ z F f u (Slice.past z F k ζ) =
      u * source π μ z F f k ζ - u^2 * recordSum z (fun x => f x ^ 2) (Slice.past z F k ζ) := by
  rw [source_eq_pastSource]; rfl

omit [IsProbabilityMeasure π] in
private theorem measurable_scoreAt (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (u : ℝ) (n k : ℕ) :
    Measurable (scoreAt (n := n) (k := k) π μ z F f u) :=
  (measurable_const.mul (measurable_pastSource π μ hz hF hf n k)).sub
    (measurable_const.mul (recordSum_measurable hz (hf.pow_const 2) n k))

omit [IsProbabilityMeasure π] in
private theorem measurable_crossed (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (u a : ℝ) (n k : ℕ) :
    MeasurableSet {p : Slice.Past X n k | crossed π μ z F f u a p} := by
  simp only [crossed,ofPred_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const
    ((measurable_scoreAt π μ hz hF hf u n i).comp ?_)
  exact (Measurable.of_eval fun _ => measurable_fst.eval).prodMk measurable_fst.eval.fst

private theorem scoreAt_bound (z : X → ℝ) (F : ℝ → X → Ω → X)
    (hb : ∀ x, |f x| ≤ 1) (u : ℝ) (p : Slice.Past X n k) :
    scoreAt π μ z F f u p ≤ |u| * (2 * (population n + k)) := by
  have hn : 0 ≤ recordSum z (fun x => f x ^ 2) p :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (sub_le_self _ (mul_nonneg (sq_nonneg u) hn)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_pastSource_le π μ z F hb p) (abs_nonneg _)

private theorem wealth_integrable (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (u a : ℝ)
    (η : Measure (Slice.Past X n k)) [IsFiniteMeasure η] :
    Integrable (wealth π μ z F f u a) η := by
  have hm : Measurable (wealth (n := n) (k := k) π μ z F f u a) :=
    Measurable.ite (measurable_crossed π μ hz hF hf u a n k) measurable_const
      (measurable_scoreAt π μ hz hF hf u n k).exp
  refine .of_bound hm.aestronglyMeasurable (max (exp a) (exp (|u| * (2 * (population n + k)))))
    (ae_of_all _ fun p => ?_)
  unfold wealth
  rw [Real.norm_eq_abs]
  split
  · rw [abs_of_pos (exp_pos _)]
    exact le_max_left _ _
  · rw [abs_of_pos (exp_pos _)]
    exact le_max_of_le_right (exp_le_exp.mpr (scoreAt_bound π μ z F hb u p))

omit [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
private theorem crossed_succ (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (u a : ℝ) (k : ℕ) (ζ : DirectNoise X Ω n) :
    crossed π μ z F f u a (Slice.past z F (k+1) ζ) ↔
      crossed π μ z F f u a (Slice.past z F k ζ) ∨
      a ≤ scoreAt π μ z F f u (Slice.past z F k ζ) := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i.val < k
    · exact Or.inl ⟨⟨i.val,h⟩,hi⟩
    · have : i = Fin.last k := Fin.ext (by simp; omega)
      subst i
      exact Or.inr hi
  · rintro (⟨i,hi⟩|hi)
    · exact ⟨i.castSucc,hi⟩
    · exact ⟨Fin.last k,hi⟩

private theorem wealth_step (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (n k : ℕ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (u a : ℝ)
    (ht : ∀ g : DirectEvent Ω n → ℝ, Measurable g → (∀ e, |g e| ≤ 1) →
      (∫ e, exp (u * (g e - ∫ r, g r ∂directEventLaw μ n) - u^2 * g e ^ 2)
        ∂directEventLaw μ n) ≤ 1) :
    (∫ ζ, wealth π μ z F f u a (Slice.past z F (k+1) ζ) ∂directLaw π μ n) ≤
      (∫ ζ, wealth π μ z F f u a (Slice.past z F k ζ) ∂directLaw π μ n) := by
  let P := Slice.past z F (n := n) k
  let L := scoreAt (n := n) (k := k) π μ z F f u
  let C := {p : Slice.Past X n k | crossed π μ z F f u a p ∨ a ≤ L p}
  let Y (t : Slice.Past X n k × DirectEvent Ω n) := f (freshBirth z F t.1.2 t.2)
  let B (t : Slice.Past X n k × DirectEvent Ω n) :=
    u * (Y t - directPrediction μ z F f t.1.2) - u^2 * Y t ^ 2
  let G (t : Slice.Past X n k × DirectEvent Ω n) :=
    if t.1 ∈ C then exp a else exp (L t.1) * exp (B t)
  have hP : Measurable P := Slice.measurable_past hz hF n k
  have hmap : Measurable (fun ζ : DirectNoise X Ω n => (P ζ,ζ.2 k)) :=
    hP.prodMk measurable_snd.eval
  let η := (directLaw π μ n).map P
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  have hl : Measurable L := measurable_scoreAt π μ hz hF hf u n k
  have hc : MeasurableSet C := (measurable_crossed π μ hz hF hf u a n k).union
    (measurableSet_le measurable_const hl)
  have hy : Measurable Y := hf.comp ((measurable_freshBirth hz hF n).comp
    (measurable_fst.snd.prodMk measurable_snd))
  have hm : Measurable B := (measurable_const.mul
    (hy.sub ((measurable_directPrediction μ hz hF hf n).comp measurable_fst.snd))).sub
    (measurable_const.mul (hy.pow_const 2))
  have hg : Measurable G := Measurable.ite (hc.preimage measurable_fst) measurable_const
    ((hl.exp.comp measurable_fst).mul hm.exp)
  have hw : Measurable (wealth (n := n) (k := k) π μ z F f u a) :=
    Measurable.ite (measurable_crossed π μ hz hF hf u a n k) measurable_const hl.exp
  have hi : Integrable G (η.prod (directEventLaw μ n)) := by
    refine .of_bound hg.aestronglyMeasurable
      (max (exp a) (exp (|u| * (2 * (population n+k))) * exp (|u| * (1+1))))
      (ae_of_all _ fun t => ?_)
    unfold G
    rw [Real.norm_eq_abs]
    split
    · rw [abs_of_pos (exp_pos _)]
      exact le_max_left _ _
    · rw [abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
      refine le_max_of_le_right (mul_le_mul (exp_le_exp.mpr (scoreAt_bound π μ z F hb u t.1))
        (exp_le_exp.mpr ?_) (exp_pos _).le (exp_pos _).le)
      unfold B
      refine (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
        (add_le_add (hb _) (abs_directPrediction_le μ z F hb _))) (abs_nonneg _)
  have he (ζ : DirectNoise X Ω n) :
      wealth π μ z F f u a (Slice.past z F (k+1) ζ) = G (P ζ,ζ.2 k) := by
    unfold wealth G
    rw [show crossed π μ z F f u a (Slice.past z F (k+1) ζ) = (P ζ ∈ C) from
      propext (crossed_succ π μ z F f u a k ζ)]
    by_cases hh : P ζ ∈ C
    · simp only [ite_eq_left hh]
    simp only [ite_eq_right hh]
    rw [← Real.exp_add]
    congr 1
    unfold L P B Y
    rw [scoreAt_past, scoreAt_past, source_succ, recordSum_succ,
      show eventBirth z F n k ζ = freshBirth z F (Slice.past z F k ζ).2 (ζ.2 k) from rfl]
    ring
  simp_rw [he]
  change (∫ ζ, G (P ζ,ζ.2 k) ∂directLaw π μ n) ≤
    (∫ ζ, wealth π μ z F f u a (P ζ) ∂directLaw π μ n)
  rw [← integral_map hmap.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hP.aemeasurable hw.aestronglyMeasurable,
    Slice.past_fresh π μ hz hF n k, integral_prod _ hi]
  refine integral_mono hi.integral_prod_left (wealth_integrable π μ hz hF hf hb u a η) fun p => ?_
  by_cases hp : p ∈ C
  · simp only [G,ite_eq_left hp,integral_const,probReal_univ,one_smul]
    unfold wealth
    split
    · exact le_rfl
    · exact exp_le_exp.mpr (Or.resolve_left hp ‹_›)
  · have hs : ¬ crossed π μ z F f u a p := fun h => hp (.inl h)
    simp only [G,ite_eq_right hp,integral_const_mul,wealth,ite_eq_right hs]
    exact mul_le_of_le_one_right (exp_pos _).le
      (ht (fun e => Y (p,e)) (hy.comp measurable_prodMk_left) (fun _ => hb _))

/-- A single signed tilt covers every event through k, including the
initial cloud. The square sum is the realised historical sum. -/
theorem source_crossing (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (n k : ℕ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {u : ℝ} (hu : |u| ≤ 1/2) (a : ℝ) :
    (directLaw π μ n).real {ζ | ∃ j ≤ k, a ≤ u * source π μ z F f j ζ -
      u^2 * recordSum z (fun x => f x ^ 2) (Slice.past z F j ζ)} ≤ exp (-a) := by
  let W (i : ℕ) (ζ : DirectNoise X Ω n) := wealth π μ z F f u a (Slice.past z F i ζ)
  have he : (∫ ζ, W k ζ ∂directLaw π μ n) ≤ 1 := by
    induction k with
    | zero =>
      have hn (p : Slice.Past X n 0) : ¬ crossed π μ z F f u a p :=
        fun ⟨i,_⟩ => Fin.elim0 i
      simp only [W,wealth,ite_eq_right (hn _),scoreAt_past]
      exact tilted_zero π μ z F n hf hb hu
    | succ k ih =>
      exact (wealth_step π μ hz hF n k hf hb u a
        (fun _ hg hg' => tilted_mean_le (directEventLaw μ n) hg hg' hu)).trans ih
  have hp := Slice.measurable_past hz hF n k
  have hprob : IsProbabilityMeasure ((directLaw π μ n).map (Slice.past z F k)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hi : Integrable (W k) (directLaw π μ n) :=
    (wealth_integrable π μ hz hF hf hb u a ((directLaw π μ n).map (Slice.past z F k))).comp_measurable hp
  have hn (ζ) : 0 ≤ W k ζ := by unfold W wealth; split <;> exact (exp_pos _).le
  rw [Real.exp_neg, ← one_div, le_div_iff₀' (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (s₂ := {ζ | exp a ≤ W k ζ}) ?_)
    (exp_pos _).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (exp a)).trans he)
  rintro ζ ⟨j,hj,h⟩
  change exp a ≤ W k ζ
  unfold W wealth
  split
  · exact le_rfl
  next hno =>
    rw [exp_le_exp,scoreAt_past]
    rcases hj.lt_or_eq with hl|rfl
    · have h' : a ≤ scoreAt π μ z F f u (Slice.past z F j ζ) := by
        rw [scoreAt_past]; exact h
      exact (hno ⟨⟨j,hl⟩,h'⟩).elim
    · exact h

end ParticleReview.Growing
