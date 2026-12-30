module

public import ParticleSharedSubpower
public import ParticleSharedInverse

/-! # A large seed atom on small sections of the folded square

At the half cut every finite pool has a positive area of strictly
eligible seeds with a return probability above one quarter. The exact
redraw has no return atom there. On the same rectangle the average
reciprocal mass exceeds the pool size. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Shared.Square
open Pool.Square (rank measurable_rank)

private theorem singleton_bound (x y : ℝ × ℝ) :
    |({x} : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ ({x} : Set (ℝ × ℝ)) <;> simp [h]

private theorem section_atom (w : Aux) (x : ℝ × ℝ)
    (hp : 0 < Pool.mass (Q w) rank (1/2)) :
    Pool.sectionMean (Q w) rank (1/2) (indicator {x} 1) x = 0 := by
  have hn : Q w {x} = 0 := by
    refine measure_mono_null (t := rank ⁻¹' {rank x}) (singleton_subset_iff.mpr rfl) ?_
    rw [← Measure.map_apply measurable_rank (measurableSet_singleton _),measure_singleton]
  rw [Pool.sectionMean,ite_eq_right hp.ne']
  have h : ∀ᵐ y ∂Q w, y ∉ ({x} : Set (ℝ × ℝ)) := measure_eq_zero_iff_ae_notMem.mp hn
  have he : (∫ y, if rank y < 1/2 then ({x} : Set (ℝ × ℝ)).indicator
      (1 : ℝ × ℝ → ℝ) y else 0 ∂Q w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with y hy
    simp only [indicator_of_notMem hy,ite_self,Pi.zero_apply]
  rw [he,zero_div]

private theorem pool_atom (m : ℕ) (w : Aux) (x : ℝ × ℝ)
    (hp : 0 < Pool.mass (Q w) rank (1/2)) :
    Pool.op (Q w) m rank (1/2) (indicator {x} 1) x =
      Pool.hold m (Pool.mass (Q w) rank (1/2)) := by
  have hm : Measurable (indicator {x} (1 : ℝ × ℝ → ℝ)) :=
    measurable_const.indicator (measurableSet_singleton x)
  have h := Pool.op_bias (Q w) m measurable_rank hm (singleton_bound x) (1/2) x
  simpa only [section_atom w x hp,sub_zero,indicator_of_mem (mem_singleton x),
    Pi.one_apply,mul_one] using h

/-- Both transition probabilities at the seed, before integrating over seeds. -/
theorem seed_atoms (m : ℕ) (x : ℝ × ℝ) (hx : x.1 ∈ Ioc (0:ℝ) 1) :
    Pool.step D Q m rank (1/2) (indicator {x} 1) x =
      (Pool.hold m (1/2) + Pool.hold m x.1) / 2 ∧
    Pool.sectionStep D Q rank (1/2) (indicator {x} 1) x = 0 := by
  have hf := mass_inl () (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)
  have hr := mass_inr ⟨hx.1.le,hx.2⟩
  have hp := (show (0:ℝ) < 1/2 by norm_num).trans_eq hf.symm
  have hq := hx.1.trans_eq hr.symm
  rw [Pool.step,Pool.sectionStep,integral_D,integral_D,pool_atom _ _ _ hp,pool_atom _ _ _ hq,
    section_atom _ _ hp,section_atom _ _ hq,hf,hr]
  simp

private theorem box_mass {u : ℝ} (hu : 0 < u) (hu1 : 2*u ≤ 1) :
    prior.real (Ioo u (2*u) ×ˢ Ioo 0 u) = u^2 := by
  rw [measureReal_prod_prod,unitDraw,measureReal_restrict_apply' measurableSet_Ioo,
    measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo hu.le hu1),
    inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl (by linarith : u ≤ 1)),
    Real.volume_real_Ioo_of_le (by linarith),Real.volume_real_Ioo_of_le hu.le]
  ring

/-- A rectangle of area 1/(16(m+1)²) witnesses both failures. The
singleton test is allowed to depend on the seed. -/
theorem gap_area (m : ℕ) :
    (1/(4*((m:ℝ)+1)))^2 ≤ prior.real {x | rank x < 1/2 ∧
      1/4 < Pool.step D Q m rank (1/2) (indicator {x} 1) x ∧
      Pool.sectionStep D Q rank (1/2) (indicator {x} 1) x = 0 ∧
      (m:ℝ) < ∫ w, (Pool.mass (Q w) rank (1/2))⁻¹ ∂D x} := by
  let u := 1/(4*((m:ℝ)+1))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1/4 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
  refine (box_mass hu (by linarith)).symm.trans_le (measureReal_mono ?_)
  intro x hx
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hx
  have hx' : x.1 ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨he,hs⟩ := seed_atoms m x hx'
  have ht : 2*((m:ℝ)+1)*x.1 < 1 := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right h2 (by positivity : 0 < 2*((m:ℝ)+1))).trans_eq
      (by unfold u; field_simp; ring)
  refine ⟨?_,?_,hs,?_⟩
  · rw [rank,ite_eq_left (show x.2 ∈ Ioo (0:ℝ) 1 from ⟨h3,by linarith⟩),
      ite_eq_left (show x.2 < x.1 by linarith)]
    exact (min_le_left _ _).trans_lt (by linarith)
  · have hl := (Pool.hold_bounds m (Ioc_subset_Icc_self hx')).1
    have hh := (hold_mem m (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)).1
    have hk := one_add_mul_le_pow (show -2 ≤ -x.1 by linarith) m
    rw [← sub_eq_add_neg] at hk
    rw [he]
    linarith
  · have hi : 2*((m:ℝ)+1) < x.1⁻¹ := by
      rw [← one_div,lt_div_iff₀ hx'.1]
      exact ht
    rw [integral_D,mass_inl () ⟨by norm_num,by norm_num⟩,mass_inr ⟨hx'.1.le,hx'.2⟩]
    linarith

private theorem positive_area {A : Set (ℝ × ℝ)} {u : ℝ} (hu : 0 < u)
    (h : u ≤ prior.real A) : 0 < prior A := by
  apply pos_of_ne_zero
  intro he
  rw [measureReal_def,he,ENNReal.toReal_zero] at h
  exact hu.not_ge h

theorem no_inverse : ¬ Shared.InverseBound D Q rank := by
  intro h
  obtain ⟨C,_,hc⟩ := h (1/2) (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt C
  have ha := positive_area (by positivity) (gap_area m)
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero ha.ne'
  exact (hm.trans hx.2.2.2).not_ge (hc _ ⟨le_rfl,by norm_num⟩ x).2

theorem pointwise_gap (m : ℕ) : 0 < prior {x | rank x < 1/2 ∧
    1/4 < Pool.step D Q m rank (1/2) (indicator {x} 1) x ∧
    Pool.sectionStep D Q rank (1/2) (indicator {x} 1) x = 0} :=
  lt_of_lt_of_le (positive_area (by positivity) (gap_area m))
    (measure_mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩)

private theorem return_probability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ × ℝ} (hF : Measurable F) (x : ℝ × ℝ) :
    μ.real {e | F e = x} = ∫ e, indicator {x} (1 : ℝ × ℝ → ℝ) (F e) ∂μ := by
  have hs := hF (measurableSet_singleton x)
  exact (integral_indicator_one hs).symm

/-- Return probabilities under the actual random inputs to both implementations. -/
theorem implementation_gap (m : ℕ) : 0 < prior {x | rank x < 1/2 ∧
    1/4 < (unitDraw.prod (Pool.blockLaw prior m)).real {e | pool m (1/2) x e = x} ∧
    (unitDraw.prod unitDraw).real
      {e | exactDraw implementation.d implementation.G (1/2) x e = x} = 0} := by
  refine lt_of_lt_of_le (pointwise_gap m) (measure_mono ?_)
  intro x hx
  have hf : Measurable (indicator {x} (1 : ℝ × ℝ → ℝ)) :=
    measurable_const.indicator (measurableSet_singleton x)
  have hp : Measurable (pool m (1/2) x) := (measurable_pool m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have he := measurable_exactDraw_right implementation.md implementation.mG (1/2) x
  refine ⟨hx.1,?_,?_⟩
  · rw [return_probability _ hp x,pool_law _ _ _ hf (singleton_bound x)]
    exact hx.2.1
  · rw [return_probability _ he x,exactDraw_law measurable_rank implementation.md
      implementation.aux implementation.mG implementation.redraw _ _ hf (singleton_bound x)]
    exact hx.2.2

end ParticleReview.Shared.Square
