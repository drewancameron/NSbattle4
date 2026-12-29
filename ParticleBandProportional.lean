module

public import ParticleBandNear
import all ParticleBandPass

/-! # Strict deficits at proportional cuts

For a fixed fraction u of the crossing rank the prefix source has denominator
√(Nur). Multiplying it by √u gives a common denominator for all coordinates.
The comparison is on the original row and holds before projecting. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

namespace BandNear
variable {X Y Z W : ℕ → ∀ n, Noise M.toSamplerData n → ℝ}

theorem const_mul (h : BandNear M X Y) (c : ℝ) :
    BandNear M (fun J n ω => c * X J n ω) (fun J n ω => c * Y J n ω) := by
  intro ε he
  have hp : 0 < |c| + 1 := by positivity
  filter_upwards [h _ (div_pos he hp)] with J hJ
  filter_upwards [hJ] with n hn
  refine (measureReal_mono ?_).trans (hn.trans (div_le_self he.le (by simp)))
  intro ω hω
  simp only [mem_ofPred_eq,← mul_sub,abs_mul] at hω ⊢
  rw [div_le_iff₀' hp]
  exact hω.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

theorem add (h : BandNear M X Y) (g : BandNear M Z W) :
    BandNear M (fun J n ω => X J n ω + Z J n ω) (fun J n ω => Y J n ω + W J n ω) := by
  intro ε he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with J hJ gJ
  filter_upwards [hJ,gJ] with n hn gn
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hn gn).trans_eq (add_halves ε)))
  intro ω hω
  simp only [mem_ofPred_eq,mem_union,add_sub_add_comm] at hω ⊢
  by_contra! h'
  exact hω.not_gt ((abs_add_le ..).trans_lt ((add_lt_add h'.1 h'.2).trans_eq (add_halves ε)))

theorem sum {ι : Type*} (s : Finset ι) {U V : ι → ℕ → ∀ n, Noise M.toSamplerData n → ℝ}
    (h : ∀ i, BandNear M (U i) (V i)) :
    BandNear M (fun J n ω => ∑ i ∈ s, U i J n ω) (fun J n ω => ∑ i ∈ s, V i J n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    simp [he.not_ge, he.le]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end BandNear

variable (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

/-- The damping at J is the only remaining scale correction after multiplying
by √u. The terminal index may lie arbitrarily far beyond the prefix. -/
theorem band_proportional_source (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    BandNear M (fun _ n ω => bandDeficit M δ t n ω (u * r (t n)))
      (fun J n ω => sqrt u * bandSource M x (u * r (t n)) J n ω) := by
  let a n := u * r (t n)
  have ha (n) : a n ∈ Ioc (0:ℝ) (2 * r (t n)) :=
    ⟨mul_pos hu.1 (exp_pos _), mul_le_mul_of_nonneg_right (hu.2.trans (by norm_num)) (exp_pos _).le⟩
  have h₀ : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using (band_rank_zero M hδ hd ht).const_mul u
  have hs : Tendsto (fun n => population n * a n) atTop atTop :=
    ((band_rank_large M hδ hd hbig ht).atTop_mul_const hu.1).congr fun n => by unfold a; ring
  refine BandNear.trans ?_ ((band_source_near M hx h₀ hs).const_mul (sqrt u))
  intro ε he
  obtain ⟨B,hB,h⟩ := band_total M hδ hd hbig ht (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp (band_damping_one M x) _ (div_pos (half_pos he) hB),
    band_late_increment M hδ hd hbig ht (half_pos he) (half_pos he)] with J hα hJ
  rw [Real.dist_eq, abs_sub_comm] at hα
  filter_upwards [hJ,h,gaussian_late_stop M hδ hd J] with n hl hb hk
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add (hl _ (ha n)) (hb _ (ha n))).trans_eq (add_halves ε)))
  intro ω hω
  refine or_iff_not_imp_left.mpr fun h' => ?_
  have hh := lt_of_not_ge (fun hbad => h' ⟨_,hk ω,hbad⟩)
  have hr : 0 < r (t n) := exp_pos _
  have hu' : 0 < sqrt u := sqrt_pos.mpr hu.1
  simp only [mem_ofPred_eq,bandDeficit,bandDiscounted] at hω
  rw [band_normalization_eq M x J n (t n) _ (ha n).1,
    show a n / r (t n) = u from mul_div_cancel_right₀ _ hr.ne',
    ← mul_assoc, mul_div_cancel₀ _ hu'.ne'] at hω
  exact ⟨completed n J,le_of_not_gt fun hg => hω.not_gt
    (compare_discount (bandWidth_pos ..) hB hα hh hg)⟩

end ParticleReview.Shrinking
