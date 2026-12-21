module

public import RefreshXiCovariance
public import BackwardTime
public import BorelBirthBracket
public import RefreshSchedule

/-! # Uniform time regularity of the ordered response (G2T.33)

A change in the starting time only removes an initial part of the first
simplex coordinate. This argument does not require spatial continuity. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Uniform in position, the response is Lipschitz in its starting time for
each fixed terminal time. Its spatial test may be discontinuous. -/
theorem abs_backward_sub_le {t : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {s u : ℝ} (hs : s ∈ Icc 0 t) (hu : u ∈ Icc 0 t) (x : Point d) :
    |refreshBackward M S.moves s t f x - refreshBackward M S.moves u t f x| ≤ (2*C*Real.exp (2*t)) * |s-u| := by
  wlog hsu : s ≤ u generalizing s u
  · rw [abs_sub_comm, abs_sub_comm s u]
    exact this hu hs (le_of_not_ge hsu)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb x)
  have hreg := refreshBackwardRegular_of_model M S.moves S.markov_moves t
  have reg {v} (hv : v ∈ Icc 0 t) := hreg f hf ⟨C,hb⟩ v t hv.1 hv.2 le_rfl
  let term (v : ℝ) (k : ℕ) := refreshBackwardTerm M S.moves t f k v x
  have hsum {v} (hv : v ∈ Icc 0 t) : Summable (term v) := (reg hv).2.2.2.1 x
  have hdiff : Summable (fun k => term s k - term u k) := (hsum hs).sub (hsum hu)
  let B (k : ℕ) := (2*C*(u-s)) * ((2*t)^k / k.factorial)
  have hB : Summable B := (Real.summable_pow_div_factorial _).mul_left _
  have hterm (k : ℕ) : |term s (k+1) - term u (k+1)| ≤ B k := by
    have hsub : timeSimplex (k+1) u t ⊆ timeSimplex (k+1) s t :=
      fun v hv => ⟨hv.1,fun i => ⟨hsu.trans_lt (hv.2 i).1,(hv.2 i).2⟩⟩
    change |(∫ v in timeSimplex (k+1) s t, refreshOrderedResponse M S.moves v f x) -
      ∫ v in timeSimplex (k+1) u t, refreshOrderedResponse M S.moves v f x| ≤ _
    rw [← setIntegral_sdiff (measurableSet_timeSimplex _ _ _) ((reg hs).2.2.1 k x) hsub]
    have hbnd := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := timeSimplex (k+1) s t \ timeSimplex (k+1) u t) (f := fun v => refreshOrderedResponse M S.moves v f x)
      ((measure_mono sdiff_subset).trans_lt (timeSimplex_volume_lt_top (k+1) s t))
      (fun v hv => abs_refreshOrderedResponse_le M S.moves S.markov_moves hs.1 hv.1 hb x)
    apply hbnd.trans
    apply (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_sdiff_le k hsu hs.2) (by positivity : 0 ≤ 2^(k+1)*C)).trans
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_self t hs.1) k
    calc
      _ ≤ 2^(k+1)*C*((u-s)*(t^k/k.factorial)) := by gcongr
      _ = B k := by dsimp [B]; rw [mul_pow]; ring
  change |(∑' k, term s k) - ∑' k, term u k| ≤ _
  rw [← (hsum hs).tsum_sub (hsum hu), hdiff.tsum_eq_zero_add]
  change |(f x - f x) + _| ≤ _
  rw [sub_self, zero_add, abs_of_nonpos (sub_nonpos.mpr hsu)]
  apply (tsum_of_norm_bounded (f := fun k => term s (k+1) - term u (k+1)) hB.hasSum hterm).trans_eq
  dsimp only [B]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  ring

/-- The ordered backward response is constant in the starting time after its
terminal time. Consequently the same test curve has a uniform modulus on a
common horizon when individual birth sums have different terminal times. -/
theorem backward_testCurve_on_horizon
    {H : ℝ} (t : ClockInterval H) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∀ s ∈ Icc 0 H, Measurable (refreshBackward M S.moves s t f)) ∧
    (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |refreshBackward M S.moves s t f x| ≤ B) ∧
    UniformTimeTest H (fun s => refreshBackward M S.moves s t f) := by
  have reg := refreshBackwardRegular_of_model M S.moves S.markov_moves (t : ℝ)
  obtain ⟨B,hB⟩ := (reg f hf bf 0 t le_rfl t.2.1 le_rfl).2.1
  have hF s (hs : s ∈ Icc 0 (t:ℝ)) := (reg f hf bf s t hs.1 hs.2 le_rfl).1
  obtain ⟨C,hC⟩ := bf
  have hC0 := (abs_nonneg _).trans (hC 0)
  have hu : UniformTimeTest t (fun s => refreshBackward M S.moves s t f) :=
    uniformTimeTest_of_lipschitz (K := 2*C*Real.exp (2*t)) (by positivity)
      (fun _ hs _ hv x => S.abs_backward_sub_le hf hC hs hv x)
  have he (s : ℝ) : refreshBackward M S.moves s t f = refreshBackward M S.moves (min s t) t f := by
    rcases le_total s (t : ℝ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, refreshBackward_eq_of_le M S.moves h, refreshBackward_eq_of_le M S.moves le_rfl]
  have hmin (s : ℝ) (hs : s ∈ Icc 0 H) : min s (t:ℝ) ∈ Icc 0 (t:ℝ) :=
    ⟨le_min hs.1 t.2.1, min_le_right ..⟩
  refine ⟨fun s hs => he s ▸ hF _ (hmin s hs),
    ⟨B, fun s hs => he s ▸ hB _ (hmin s hs)⟩, ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,huδ⟩ := hu ε hε
  refine ⟨δ,hδ,fun s hs v hv hd x => ?_⟩
  change |refreshBackward M S.moves s t f x - refreshBackward M S.moves v t f x| ≤ ε
  rw [he s, he v]
  apply huδ _ (hmin s hs) _ (hmin v hv) _ x
  apply lt_of_le_of_lt _ hd
  simpa [Real.dist_eq] using abs_min_sub_min_le_max s (t:ℝ) v (t:ℝ)

end NestedSampling.RefreshSchedule
