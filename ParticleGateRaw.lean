module

public import ParticleGateCovariance
public import ParticleMixFallback

/-! # Unregularized covariance shape and its zero-trace fallback

For any positive trace, the increment over the identity is the full
covariance divided by its trace. At zero trace the matrix is the
identity. The fitting map is Borel on all five-vectors of moments. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Gate
open Menu Mix.Covariance

variable {m : Fin 5 → ℝ}

def rawShape (m : Fin 5 → ℝ) : Shape :=
  ![clip (diagX m / trace m), clip (diagY m / trace m), raw m]

def identityShape : Shape :=
  ![⟨0,le_rfl,zero_le_one⟩,⟨0,le_rfl,zero_le_one⟩,⟨1/2,by constructor <;> norm_num⟩]

private theorem clip_continuous : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem measurable_rawShape : Measurable rawShape := by
  have hd : Measurable trace := by unfold trace; fun_prop
  have hx : Measurable diagX := by unfold diagX; fun_prop
  have hy : Measurable diagY := by unfold diagY; fun_prop
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact clip_continuous.measurable.comp (hx.div hd)
  · exact clip_continuous.measurable.comp (hy.div hd)
  · exact measurable_raw

theorem continuousAt_rawShape (h : trace m ≠ 0) : ContinuousAt rawShape m := by
  have hd : Continuous trace := by unfold trace; fun_prop
  have hx : Continuous diagX := by unfold diagX; fun_prop
  have hy : Continuous diagY := by unfold diagY; fun_prop
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact clip_continuous.continuousAt.comp (hx.continuousAt.div hd.continuousAt h)
  · exact clip_continuous.continuousAt.comp (hy.continuousAt.div hd.continuousAt h)
  · exact continuousAt_raw h

theorem rawShape_zero (h : trace m = 0) : rawShape m = identityShape := by
  funext i
  apply Subtype.ext
  fin_cases i
  · change (clip (diagX m / trace m) : ℝ) = 0
    simp [clip,h]
  · change (clip (diagY m / trace m) : ℝ) = 0
    simp [clip,h]
  · exact raw_zero h

theorem identityShape_form (u v : ℝ) : form identityShape u v = u ^ 2 + v ^ 2 := by
  change (1 + (0:ℝ)) * u ^ 2 + (1 + 0) * v ^ 2 + 2 * (1/2 - 1/2) * u * v = _
  ring

/-- Division by zero in the displayed coordinates gives zero. On valid
moments no clipping changes the result, including at a rank-one matrix. -/
theorem Valid.raw_entries (hm : Valid m) :
    (rawShape m 0 : ℝ) = diagX m / trace m ∧
    (rawShape m 1 : ℝ) = diagY m / trace m ∧
    (rawShape m 2 : ℝ) - 1/2 = cross m / trace m := by
  rcases hm.trace_nonneg.eq_or_lt with hz | hp
  · rw [rawShape_zero hz.symm,← hz,div_zero,div_zero,div_zero]
    exact ⟨rfl,rfl,sub_self _⟩
  have hc {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ trace m) : (clip (a / trace m) : ℝ) = a / trace m := by
    simp only [clip,min_eq_right ((div_le_one hp).mpr hb),max_eq_right (div_nonneg ha hp.le)]
  refine ⟨hc hm.diag.1 (le_add_of_nonneg_right hm.diag.2),
    hc hm.diag.2 (le_add_of_nonneg_left hm.diag.1),?_⟩
  have h : 2 * |cross m| ≤ trace m := by
    have he := hm.denom_eq 0
    simpa only [denom,zero_add,max_eq_left_iff] using he
  have hb : |cross m / trace m| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  change max 0 (min 1 (1/2 + cross m / trace m)) - 1/2 = _
  rw [min_eq_right (by linarith only [hu] : 1/2 + cross m / trace m ≤ 1),
    max_eq_right (by linarith only [hl]),add_sub_cancel_left]

theorem Valid.raw_form_eq (hm : Valid m) (u v : ℝ) :
    form (rawShape m) u v = u ^ 2 + v ^ 2 + covForm m u v / trace m := by
  obtain ⟨hx,hy,hc⟩ := hm.raw_entries
  rw [form,hx,hy,hc,covForm]
  ring

theorem Valid.raw_spectral (hm : Valid m) (u v : ℝ) :
    u ^ 2 + v ^ 2 ≤ form (rawShape m) u v ∧
    form (rawShape m) u v ≤ 2 * (u ^ 2 + v ^ 2) := by
  rw [hm.raw_form_eq]
  refine ⟨le_add_of_nonneg_right (div_nonneg (hm u v) hm.trace_nonneg),?_⟩
  rw [two_mul]
  apply add_le_add_right
  rcases hm.trace_nonneg.eq_or_lt with hz | hp
  · rw [← hz,div_zero]
    positivity
  rw [div_le_iff₀ hp]
  have hor := hm v (-u)
  change _ ≤ _ * (diagX m + diagY m)
  unfold covForm at hor ⊢
  linarith only [hor]

/-- The whole cloud is constant in both coordinates. Hence any choice of
one victim leaves exactly zero trace among the survivors. -/
theorem physical_trace_zero {E : Type*} {n : ℕ} {a b : ℝ} (z x y : E → ℝ)
    (X : Label n → E) (o : OrderCode n) (h : ∀ j, x (X j) = a ∧ y (X j) = b) :
    trace (fun i => physicalMean z (features x y i) X o) = 0 := by
  change physicalSpread z x X o + physicalSpread z y X o = 0
  have hx (j) := (h j).1
  have hy (j) := (h j).2
  simp only [physicalSpread,physicalMean,hx,hy,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  ring

end ParticleReview.Gate
