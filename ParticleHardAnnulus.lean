module

public import ParticleGateBall
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # An annulus estimate uniform in the fitted matrix

On a centered displacement square, scaling by 1−η maps the sublevel
at 1+η strictly inside the sublevel at 1−η for 0<η<1. The scaled set
and the closed annulus are disjoint. The argument uses homogeneity and
the area of the box, so it also covers degenerate quadratic forms. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace ParticleReview.Hard

def box : Set (ℝ × ℝ) := Icc ((-1:ℝ),(-1:ℝ)) (1,1)

theorem box_volume : volume.real box = 4 := by
  rw [Measure.real,box,Icc_prod_eq,Measure.volume_eq_prod,Measure.prod_prod,
    ENNReal.toReal_mul,Real.volume_Icc]
  norm_num

theorem box_finite : volume box ≠ ⊤ :=
  isCompact_Icc.measure_lt_top.ne

private theorem box_scale {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {x : ℝ × ℝ} (hx : x ∈ box) : t • x ∈ box := by
  have h {a : ℝ} (ha : -1 ≤ a) (hb : a ≤ 1) : -1 ≤ t * a ∧ t * a ≤ 1 :=
    ⟨by linarith only [ht',mul_le_mul_of_nonneg_left ha ht],
      by linarith only [ht',mul_le_mul_of_nonneg_left hb ht]⟩
  obtain ⟨ha,hb⟩ := h hx.1.1 hx.2.1
  obtain ⟨hc,hd⟩ := h hx.1.2 hx.2.2
  exact ⟨⟨ha,hc⟩,⟨hb,hd⟩⟩

private theorem box_scale_volume (S : Set (ℝ × ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (t • S) = t^2 * volume.real S := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [Measure.real,Measure.addHaar_smul_of_nonneg (volume : Measure (ℝ × ℝ)) ht,Module.finrank_prod,
    Module.finrank_self,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

variable {f : ℝ × ℝ → ℝ} {η : ℝ}

private theorem annulus_positive (hf : Continuous f)
    (hh : ∀ t : ℝ, ∀ x, f (t • x) = t^2*f x) (hη : 0 < η) :
    volume.real {x | x ∈ box ∧ |f x - 1| ≤ η} ≤ 8 * η := by
  let A := {x | x ∈ box ∧ |f x - 1| ≤ η}
  have ha : A ⊆ box := fun _ h => h.1
  by_cases h : 1 ≤ η
  · exact (measureReal_mono ha box_finite).trans (by rw [box_volume]; linarith only [h])
  have ht : 0 < 1 - η := sub_pos.mpr (not_le.mp h)
  let S := {x | x ∈ box ∧ f x ≤ 1 + η}
  have hsb : S ⊆ box := fun _ hx => hx.1
  have hs : volume S ≠ ⊤ := measure_ne_top_of_subset hsb box_finite
  have has : A ⊆ S := fun x hx => ⟨hx.1,by linarith only [(abs_le.mp hx.2).2]⟩
  have hm : MeasurableSet A := measurableSet_Icc.inter
    (measurableSet_le (continuous_abs.comp (hf.sub continuous_const)).measurable measurable_const)
  have hsub : (1 - η) • S ⊆ S \ A := by
    rintro _ ⟨x,hx,rfl⟩
    have hu : f ((1 - η) • x) < 1 - η := by
      rw [hh]
      refine (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)).trans_lt ?_
      linarith only [mul_pos ht (sq_pos_of_pos hη)]
    exact ⟨⟨box_scale ht.le (sub_le_self _ hη.le) hx.1,by linarith only [hu,hη]⟩,
      fun he => by linarith only [hu,(abs_le.mp he.2).1]⟩
  have hl := measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hs)
  rw [box_scale_volume S ht.le,measureReal_sdiff has hm hs] at hl
  have hb := measureReal_mono hsb box_finite
  rw [box_volume] at hb
  change volume.real A ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left hb hη.le,
    mul_nonneg (sq_nonneg η) (measureReal_nonneg (μ := volume) (s := S))]

/-- Uniform closed annulus estimate. In particular the boundary has
area zero, even when the quadratic form is singular. -/
theorem annulus_volume_eight (hf : Continuous f)
    (hh : ∀ t : ℝ, ∀ x, f (t • x) = t^2*f x) (hη : 0 ≤ η) :
    volume.real {x | x ∈ box ∧ |f x - 1| ≤ η} ≤ 8 * η := by
  rcases hη.eq_or_lt with rfl | ht
  · let A := {x | x ∈ box ∧ |f x - 1| ≤ 0}
    change volume.real A ≤ _
    by_contra! h
    rw [mul_zero] at h
    let δ := volume.real A / 16
    have hd : 0 < δ := by unfold δ; positivity
    have ha : A ⊆ {x | x ∈ box ∧ |f x - 1| ≤ δ} := fun _ hx => ⟨hx.1,hx.2.trans hd.le⟩
    have h₁ := measureReal_mono ha (measure_ne_top_of_subset (fun _ hx => hx.1) box_finite)
    have h₂ := annulus_positive hf hh hd
    unfold δ at h₂ h₁
    linarith only [h,h₁,h₂]
  exact annulus_positive hf hh ht

theorem annulus_volume (hf : Continuous f)
    (hh : ∀ t : ℝ, ∀ x, f (t • x) = t^2*f x) (hη : 0 ≤ η) :
    volume.real {x | x ∈ box ∧ |f x - 1| ≤ η} ≤ 16 * η :=
  (annulus_volume_eight hf hh hη).trans (by linarith only [hη])

end ParticleReview.Hard
