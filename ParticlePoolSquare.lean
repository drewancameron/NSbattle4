module

public import ParticlePoolRegular
public import ParticleMenuProduct

/-! # A continuum of conditional rank distributions on the square

Retain the first coordinate x. Fold the second coordinate y into the
lower half if y < x, and into the upper half if x < y. On the diagonal
leave y unchanged. Central reflection exchanges the two ranks in each
antipodal pair, so the overall rank stays uniform. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Pool.Square

def rank (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Ioo (0:ℝ) 1 then
    if p.2 < p.1 then min p.2 (1-p.2)
    else if p.1 < p.2 then max p.2 (1-p.2) else p.2
  else 0

theorem measurable_rank : Measurable rank := by
  refine Measurable.ite (measurable_snd measurableSet_Ioo)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
        measurable_snd)) measurable_const

private theorem rank_cases (p : ℝ × ℝ) (h : p.2 ∈ Ioo (0:ℝ) 1) :
    rank p = p.2 ∨ rank p = 1-p.2 := by
  rw [rank, ite_eq_left h]
  split
  · exact min_choice _ _
  split
  · exact max_choice _ _
  exact Or.inl rfl

theorem rank_mem_co (p : ℝ × ℝ) : rank p ∈ Ico (0:ℝ) 1 := by
  by_cases h : p.2 ∈ Ioo (0:ℝ) 1
  · rcases rank_cases p h with e|e
    · exact e.symm ▸ (show p.2 ∈ Ico (0:ℝ) 1 from ⟨h.1.le,h.2⟩)
    · rw [e]
      exact ⟨sub_nonneg.mpr h.2.le, sub_lt_self _ h.1⟩
  · simp [rank,h]

theorem rank_mem (p : ℝ × ℝ) : rank p ∈ Icc (0:ℝ) 1 :=
  Ico_subset_Icc_self (rank_mem_co p)

private theorem flip_law : MeasurePreserving (fun x : ℝ => 1-x) unitDraw unitDraw := by
  have hf : Measurable (fun x : ℝ => 1-x) := by fun_prop
  have hu : (fun x : ℝ => 1-x) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have he := Measure.restrict_map (μ := volume) hf (measurableSet_Ioo (a := 0) (b := 1))
  rw [hu, (volume.measurePreserving_sub_left 1).map_eq] at he
  exact ⟨hf,he.symm⟩

private theorem pair (f : ℝ → ℝ) (x y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    f (rank (x,y)) + f (rank (1-x,1-y)) = f y + f (1-y) := by
  have ht : 1-y ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
  simp only [rank, ite_eq_left hy, ite_eq_left ht, sub_sub_cancel,
    sub_lt_sub_iff_left]
  rcases lt_trichotomy y x with h|h|h
  · simp only [h, ite_true, h.not_gt, ite_false, max_comm (1-y) y]
    rcases le_total y (1-y) with k|k
    · rw [min_eq_left k,max_eq_right k]
    · rw [min_eq_right k,max_eq_left k,add_comm]
  · simp [h]
  · simp only [h, ite_true, h.not_gt, ite_false, min_comm (1-y) y]
    rcases le_total y (1-y) with k|k
    · rw [min_eq_left k,max_eq_right k,add_comm]
    · rw [min_eq_right k,max_eq_left k]

private theorem ae_open : ∀ᵐ y ∂unitDraw, y ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem map_rank : (unitDraw.prod unitDraw).map rank = unitDraw := by
  let π := unitDraw.prod unitDraw
  let T := Prod.map (fun x : ℝ => 1-x) (fun y : ℝ => 1-y)
  have ht : MeasurePreserving T π π := flip_law.prod flip_law
  ext A hA
  rw [Measure.map_apply measurable_rank hA]
  let f := A.indicator (1 : ℝ → ℝ)
  have h (u : ℝ × ℝ → ℝ) (hu : Measurable u) :
      (∫ p, f (u p) + f ((u ∘ T) p) ∂π) = π.real (u ⁻¹' A) + π.real (u ⁻¹' A) := by
    have hi (v : ℝ × ℝ → ℝ) (hv : Measurable v) :
        Integrable (fun p => f (v p)) π :=
      (integrable_const (1:ℝ)).indicator (hv hA)
    rw [integral_add (hi u hu) (hi (u ∘ T) (hu.comp ht.measurable))]
    have he (v : ℝ × ℝ → ℝ) (hv : Measurable v) :
        (∫ p, f (v p) ∂π) = π.real (v ⁻¹' A) := integral_indicator_one (hv hA)
    rw [he u hu, he (u ∘ T) (hu.comp ht.measurable), preimage_comp, measureReal_def,
      measureReal_def, ht.measure_preimage (hu hA).nullMeasurableSet]
  have he := (h rank measurable_rank).symm.trans
    ((integral_congr_ae (μ := π) (f := fun p => f (rank p) + f (rank (T p)))
      (g := fun p => f p.2 + f (T p).2) (by
        filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae ae_open] with p hp
        exact pair f p.1 p.2 hp)).trans (h Prod.snd measurable_snd))
  have hs : π (Prod.snd ⁻¹' A) = unitDraw A :=
    measurePreserving_snd.measure_preimage hA.nullMeasurableSet
  simp only [measureReal_def,hs] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π _) (measure_ne_top unitDraw _)).mp
    (by linarith only [he])

private theorem law (p : ℝ × ℝ) (a : ℝ) :
    mass (Menu.redrawSnd unitDraw p) rank a =
      unitDraw.real ((fun y => rank (p.1,y)) ⁻¹' Iio a) := by
  have h : mass (Menu.redrawSnd unitDraw p) rank a =
      (Menu.redrawSnd unitDraw p).real (rank ⁻¹' Iio a) := by
    simpa [mass, indicator] using integral_indicator_one
      (μ := Menu.redrawSnd unitDraw p) (measurable_rank (measurableSet_Iio (a := a)))
  rw [h, measureReal_def, Menu.redrawSnd_apply _ p (measurable_rank measurableSet_Iio)]
  rfl

private theorem strip_bound (x a b : ℝ) (hab : a ≤ b) :
    unitDraw.real ((fun y => rank (x,y)) ⁻¹' Ico a b) ≤ 2 * (b-a) := by
  let A := Ico a b
  let S := (fun y => rank (x,y)) ⁻¹' A
  let T := fun y : ℝ => 1-y
  have h : S ≤ᵐ[unitDraw] A ∪ T ⁻¹' A := by
    filter_upwards [ae_open] with y hy
    intro h
    change rank (x,y) ∈ A at h
    rcases rank_cases (x,y) hy with he|he
    · rw [he] at h
      exact Or.inl h
    · rw [he] at h
      exact Or.inr h
  have hp : unitDraw.real A ≤ b-a := by
    apply (ENNReal.toReal_mono (a := unitDraw A) (b := volume A)
      (by simp [A,Real.volume_Ico]) (Measure.restrict_le_self _)).trans_eq
    simp [A, Real.volume_Ico, hab]
  have he : unitDraw.real (T ⁻¹' A) = unitDraw.real A := congrArg ENNReal.toReal
    (flip_law.measure_preimage measurableSet_Ico.nullMeasurableSet)
  have hle : unitDraw.real S ≤ unitDraw.real (A ∪ T ⁻¹' A) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  refine hle.trans ((measureReal_union_le A _).trans ?_)
  rw [he, two_mul]
  exact add_le_add hp hp

theorem lipschitz (p : ℝ × ℝ) (a b : ℝ) :
    |mass (Menu.redrawSnd unitDraw p) rank a - mass (Menu.redrawSnd unitDraw p) rank b| ≤
      2 * |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge h)
  rw [law,law,abs_of_nonneg (sub_nonneg.mpr (measureReal_mono
    (preimage_mono (Iio_subset_Iio h)))), abs_of_nonneg (sub_nonneg.mpr h)]
  have hm : Measurable (fun y => rank (p.1,y)) := measurable_rank.comp measurable_prodMk_left
  rw [← measureReal_sdiff (preimage_mono (Iio_subset_Iio h)) (hm measurableSet_Iio),
    ← preimage_sdiff, show Iio a \ Iio b = Ico b a by ext; simp]
  exact strip_bound _ _ _ h

def representation {m : ℕ} (hm : 0 < m) :
    Representation (Menu.redrawSnd unitDraw) m rank 1 := by
  refine regular_representation hm measurable_rank ?_ (fun _ => ae_of_all _ rank_mem_co)
    (by norm_num : (0:ℝ) < 2) lipschitz
  intro p
  have he (q : ℝ × ℝ) : Menu.redrawSnd unitDraw q = unitDraw.map (Prod.mk q.1) := by
    rw [Menu.redrawSnd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod]
  have h : ∀ᵐ q ∂Menu.redrawSnd unitDraw p, q.1 = p.1 := by
    rw [he p]
    exact ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_const) |>.mpr (ae_of_all _ fun _ => rfl)
  filter_upwards [h] with q hq
  rw [he q, he p, hq]



/-- One cut already detects a continuum of distinct conditional laws. -/
theorem half_mass (p : ℝ × ℝ) (hp : p.1 ∈ Icc (0:ℝ) 1) :
    mass (Menu.redrawSnd unitDraw p) rank (1/2) = p.1 := by
  rw [law]
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have he : ((fun y => rank (p.1,y)) ⁻¹' Iio (1/2)) =ᵐ[unitDraw] Iio p.1 := by
    have hn (c : ℝ) : ∀ᵐ y ∂unitDraw, y ≠ c := by
      rw [ae_iff]; simp
    filter_upwards [ae_open, hn p.1, hn (1/2)] with y hy h1 h2
    apply propext
    simp only [mem_preimage, mem_Iio, rank, ite_eq_left hy]
    rcases lt_or_gt_of_ne h1 with h|h
    · simp only [h, ite_true, min_lt_iff, iff_true]
      rcases lt_or_gt_of_ne h2 with hh|hh
      · exact Or.inl hh
      · exact Or.inr (by linarith)
    · simp only [h.not_gt, ite_false, h, ite_true, max_lt_iff, iff_false]
      rintro ⟨h₁,h₂⟩
      linarith
  rw [measureReal_congr he, measureReal_def, Mix.coin_true ⟨p.1,hp⟩,
    ENNReal.toReal_ofReal hp.1]

/-- No prescribed countable list of conditional probabilities suffices
at the half cut, even after discarding a prior-null set of seeds. -/
theorem half_avoids {S : Set ℝ} (hs : S.Countable) :
    ∀ᵐ p ∂unitDraw.prod unitDraw, mass (Menu.redrawSnd unitDraw p) rank (1/2) ∉ S := by
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hn := measure_eq_zero_iff_ae_notMem.mp (hs.measure_zero unitDraw)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_open.and hn)] with p hp
  rw [half_mass p ⟨hp.1.1.le,hp.1.2.le⟩]
  exact hp.2

theorem no_finite_fibres (r : ℕ) :
    IsEmpty (Fibres (Menu.redrawSnd unitDraw) rank r) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨p,hp⟩ := (half_avoids (countable_range (s.q (1/2)))).exists
  exact hp ⟨s.index p, (s.law _ p).symm⟩

end ParticleReview.Pool.Square
