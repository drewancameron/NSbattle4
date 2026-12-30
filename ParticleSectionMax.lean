module

public import ParticlePoolLimit

/-! # A maximal inequality for nested strict sections

Include the seed itself in the maximum. Rational strict cuts suffice even
with atoms, since a strict prefix is exhausted from below. A tied seed is
also covered if the section has no atom at the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace ParticleReview.Pool

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) [IsProbabilityMeasure μ] {z f : X → ℝ} {B : ℝ}

def prefixValue (z : X → ℝ) (a : ℝ) (f : X → ℝ) (x : X) :=
  if z x < a then sectionMean μ z a f x else f x

/-- Supremum over rational strict prefixes containing the seed, including
the seed value as a fallback on every prefix of zero mass. -/
def sectionMax (z : X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  max (f x) (⨆ q : ℚ, prefixValue μ z q f x)

omit [IsProbabilityMeasure μ] in
theorem measurable_sectionMax (Q : Kernel W X) (hz : Measurable z) (hf : Measurable f) :
    Measurable (fun t : X × W => sectionMax (Q t.2) z f t.1) := by
  exact (hf.comp measurable_fst).max (Measurable.iSup fun q : ℚ =>
    Measurable.ite (measurableSet_lt (hz.comp measurable_fst) measurable_const)
      (measurable_sectionMean Q hz hf q) (hf.comp measurable_fst))

omit [IsProbabilityMeasure μ] in
theorem sectionMax_measurable (hz : Measurable z) (hf : Measurable f) :
    Measurable (sectionMax μ z f) :=
  (measurable_sectionMax (Kernel.const Unit μ) hz hf).comp
    (measurable_id.prodMk (measurable_const (a := ())))

omit [IsProbabilityMeasure μ] in
theorem le_sectionMax (z f : X → ℝ) (x : X) : f x ≤ sectionMax μ z f x :=
  le_max_left _ _

private theorem prefix_le (hz : Measurable z) (hb : ∀ x, |f x| ≤ B) (x : X) (q : ℚ) :
    prefixValue μ z q f x ≤ B := by
  unfold prefixValue
  split
  · exact (le_abs_self _).trans (abs_sectionMean_le μ hz hb q x)
  · exact (le_abs_self _).trans (hb _)

theorem sectionMax_le (hz : Measurable z) (hb : ∀ x, |f x| ≤ B) (x : X) :
    sectionMax μ z f x ≤ B :=
  max_le ((le_abs_self _).trans (hb _)) (ciSup_le (prefix_le μ hz hb x))

private theorem prefix_integral (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (a t : ℝ) (x : X) :
    (∫ y in {y | z y < a}, f y - t ∂μ) =
      mass μ z a * (sectionMean μ z a f x - t) := by
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have h : mass μ z a = μ.real {y | z y < a} := integral_indicator_one hs
  rw [integral_sub hi.integrableOn (integrable_const _), setIntegral_const,
    smul_eq_mul, ← h, mul_sub]
  congr 1
  rw [sectionMean]
  split
  next h0 =>
    rw [h0, zero_mul]
    exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp (h.symm.trans h0))
  next h0 =>
    rw [mul_div_cancel₀ _ h0, ← integral_indicator hs]
    rfl

/-- A strict superlevel set satisfies the localised weak (1,1) inequality.
The contribution on the part covered only by the seed is nonnegative. -/
theorem sectionMax_weak (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (t : ℝ) :
    0 ≤ ∫ x in {x | t < sectionMax μ z f x}, f x - t ∂μ := by
  let I := {q : ℚ // 0 < ∫ y in {y | z y < (q:ℝ)}, f y - t ∂μ}
  let s (q : I) := {y | z y < (q.val:ℝ)}
  let A := ⋃ q, s q
  let E := {x | t < sectionMax μ z f x}
  have hA : MeasurableSet A := MeasurableSet.iUnion fun q =>
    measurableSet_lt hz measurable_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const (sectionMax_measurable μ hz hf)
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hj : Integrable (fun x => f x - t) μ := hi.sub (integrable_const t)
  have hpos : 0 ≤ ∫ y in A, f y - t ∂μ := by
    cases isEmpty_or_nonempty I with
    | inl h => simp [A]
    | inr h =>
      refine ge_of_tendsto (tendsto_setIntegral_of_monotone (s := s)
        (fun _ => measurableSet_lt hz measurable_const) ?_ hj.integrableOn)
          (Eventually.of_forall fun q => q.property.le)
      exact fun p q h y hx => lt_of_lt_of_le (show z y < (p.val:ℝ) from hx) (Rat.cast_le.mpr (show p.val ≤ q.val from h))
  have hsub : A ⊆ E := by
    intro x hx
    obtain ⟨q,hx⟩ := mem_iUnion.mp hx
    have hq := q.property
    rw [prefix_integral μ hz hf hb _ _ x] at hq
    have hm : 0 ≤ mass μ z q.val := integral_nonneg fun y => by split <;> simp
    have hl := sub_pos.mp (pos_of_mul_pos_right hq hm)
    have hu := le_ciSup (f := fun r : ℚ => prefixValue μ z r f x)
      ⟨B,forall_mem_range.mpr (prefix_le μ hz hb x)⟩ q.val
    rw [prefixValue, ite_eq_left (show z x < (q.val:ℝ) from hx)] at hu
    exact hl.trans_le (hu.trans (le_max_right _ _))
  change 0 ≤ ∫ y in E, f y - t ∂μ
  rw [← sdiff_union_of_subset hsub, setIntegral_union disjoint_sdiff_left hA
    hj.integrableOn hj.integrableOn]
  refine add_nonneg (setIntegral_nonneg (hE.diff hA) fun x hx => ?_) hpos
  by_contra! hn
  have hx' : t < max (f x) (⨆ q : ℚ, prefixValue μ z q f x) := hx.1
  obtain ⟨q,hq⟩ := (lt_ciSup_iff ⟨B,forall_mem_range.mpr (prefix_le μ hz hb x)⟩).mp
    ((lt_max_iff.mp hx').resolve_left (not_lt.mpr (sub_neg.mp hn).le))
  unfold prefixValue at hq
  split at hq
  next h =>
    have hm : 0 < mass μ z q := by
      refine lt_of_le_of_ne (integral_nonneg fun y => by split <;> simp) ?_
      intro he
      simp [sectionMean,he.symm] at hq
      linarith
    exact hx.2 (mem_iUnion.mpr ⟨⟨q,by rw [prefix_integral μ hz hf hb _ _ x]
                                      exact mul_pos hm (sub_pos.mpr hq)⟩,h⟩)
  next => linarith

/-- Interior seeds need no atomlessness. At equality only the conditional
rank atom at this one cut is relevant. -/
theorem sectionMean_le_sectionMax (hz : Measurable z) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) {a : ℝ} {x : X} (hx : z x ≤ a)
    (ha : z x = a → μ {y | z y = a} = 0) :
    sectionMean μ z a f x ≤ sectionMax μ z f x := by
  let t := sectionMax μ z f x
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hj : Integrable (fun y => f y - t) μ := hi.sub (integrable_const t)
  have hr (q : ℚ) (hq : z x < (q:ℝ)) : (∫ y in {y | z y < (q:ℝ)}, f y - t ∂μ) ≤ 0 := by
    have hu := le_ciSup (f := fun r : ℚ => prefixValue μ z r f x)
      ⟨B,forall_mem_range.mpr (prefix_le μ hz hb x)⟩ q
    rw [prefixValue,ite_eq_left hq] at hu
    rw [prefix_integral μ hz hf hb _ _ x]
    exact mul_nonpos_of_nonneg_of_nonpos (integral_nonneg fun y => by split <;> simp)
      (sub_nonpos.mpr (hu.trans (le_max_right _ _)))
  suffices he : (∫ y in {y | z y < a}, f y - t ∂μ) ≤ 0 by
    by_cases hm : mass μ z a = 0
    · rw [sectionMean,ite_eq_left hm]; exact le_sectionMax _ _ _ _
    have hp : 0 < mass μ z a :=
      lt_of_le_of_ne (integral_nonneg fun y => by split <;> simp) (Ne.symm hm)
    rw [prefix_integral μ hz hf hb _ _ x] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he hp)
  rcases hx.eq_or_lt with hx|hx
  · obtain ⟨q,hq,hu,ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a
    let s (n : ℕ) := {y | z y < (q n:ℝ)}
    have hs : Antitone s := fun _ _ h y hy =>
      lt_of_lt_of_le (show z y < _ from hy) (Rat.cast_le.mpr (hq.antitone h))
    have hset : {y | z y < a} =ᵐ[μ] ⋂ n, s n := by
      have hn : ∀ᵐ y ∂μ, z y ≠ a := ae_iff.mpr (by simpa using ha hx)
      filter_upwards [hn] with y hy
      simp only [Set.mem_iInter, s, mem_ofPred_eq, eq_iff_iff]
      exact ⟨fun h n => h.trans (hu n),fun h =>
        lt_of_le_of_ne (ge_of_tendsto ht (Eventually.of_forall fun n => (h n).le)) hy⟩
    rw [setIntegral_congr_set hset]
    exact le_of_tendsto (tendsto_setIntegral_of_antitone
      (fun _ => measurableSet_lt hz measurable_const) hs ⟨0,hj.integrableOn⟩)
      (Eventually.of_forall fun n => hr _ (hx.trans_lt (hu n)))
  · obtain ⟨q,hq,hu,ht⟩ := Real.exists_seq_rat_strictMono_tendsto a
    let s (n : ℕ) := {y | z y < (q n:ℝ)}
    have hs : Monotone s := fun _ _ h y hy =>
      lt_of_lt_of_le (show z y < _ from hy) (Rat.cast_le.mpr (hq.monotone h))
    have hset : {y | z y < a} = ⋃ n, s n := by
      ext y
      simp only [Set.mem_iUnion, s, mem_ofPred_eq]
      exact ⟨fun h => (ht.eventually (lt_mem_nhds h)).exists,
        fun ⟨n,h⟩ => h.trans (hu n)⟩
    rw [hset]
    exact le_of_tendsto (tendsto_setIntegral_of_monotone
      (fun _ => measurableSet_lt hz measurable_const) hs hj.integrableOn)
      ((ht.eventually (lt_mem_nhds hx)).mono fun _ h => hr _ h)

end ParticleReview.Pool
