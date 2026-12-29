module

public import ParticleFloorChain
public import ParticleFloorBin
public import ParticleFloorBrackets
public import ParticleFloorFamily
public import ParticleFloorCutoff
public import ParticleFloorCutBound

/-! # From finite-family estimates to fixed-horizon moment bounds

The stride depends on the fractional exponent at the requested order.
The final bounds are uniform in the row index and in all depths of
the orbit recursion. The covariance floor stays fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
open scoped MatrixOrder
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} (S : AdaptiveRule M) {H θ m : ℝ} {p : ℕ}

theorem floor_source_uniform {P : Type} (W : FloorWalkFamily M P) [NeZero a]
    (hH : 0 ≤ H) (hp : 0 < p) (E : S.FloorFamilyBounds H θ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin a → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
        MemLp (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2 := by
  obtain ⟨s,hs,hθ⟩ := floor_stride_exists E.theta.1
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let c := localizedChainConstant p E.K (2*E.K) 1
  have hc : 0 ≤ c := by unfold c localizedChainConstant; have := E.pos; positivity
  let w := W.entropyConstant a * ((s:ℝ)+1)
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le (W.one_le_entropyConstant a) (by simp)
  refine ⟨c * (1+R) * w, by positivity, ?_⟩
  intro F hF hb k n
  let v := w*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := (Real.sqrt_le_iff).mpr ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  let C (j : ℕ) := W.Template a k (wordDyadicRadius ((j+1)*s))
  have hlog (j : ℕ) : log (Fintype.card (C j):ℝ) ≤ v*((j:ℝ)+1) := by
    refine (W.wordTemplate_log_card a k _ (Nat.pos_of_ne_zero (NeZero.ne a))).trans ?_
    push_cast
    unfold v w
    have he := W.one_le_entropyConstant a
    nlinarith only [show 0 ≤ W.entropyConstant a * ((k:ℝ)+1)^2 * j by positivity]
  have prop := W.wordOrbitTest_properties hF hb (k := k)
  obtain ⟨hm,hh⟩ := S.floor_source_chain E
    (W.fullWordSourceBrackets F k hF hb) n hp hH hs hθ (Nat.clog 2 (n+2))
    (fun i => (prop i).1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    (S.measurable_floorWordOrbitSource W hF hb k n hH)
  have hstart : localizedChainStart n 1 = 0 := Nat.eq_zero_of_le_zero
    (Nat.find_min' _ (.inr (by norm_num)))
  have hraw := localizedChainRaw_le n p (fun j => Fintype.card (C j)) hv E.pos.le
    (by have := E.pos; positivity : 0 ≤ 2*E.K) zero_le_one zero_le_one le_rfl
    (fun _ => Fintype.card_pos) hlog
  rw [hstart] at hraw
  refine ⟨hm, (hh.trans hraw).trans ?_⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  change c*(sqrt v + v*sourceRho n) ≤ _
  calc
    _ ≤ c*(v + v*R) := mul_le_mul_of_nonneg_left
      (add_le_add hsv (mul_le_mul_of_nonneg_left (hR (mem_range_self n)) hv')) hc
    _ = _ := by dsimp [v]; ring

theorem floor_selects (hm : 0 < m) (hS : InGaussianFloor M S m) :
    S.FloorSelects (floorGaussianWalkFamily M hm) H := by
  intro n k _ X o
  obtain ⟨B,hB,h⟩ := hS (k := k) X o
  exact ⟨⟨B,hB⟩, h.trans (floorGaussianWalkFamily_schedule M hm ⟨B,hB⟩).symm⟩

theorem floor_cutoff_moments (hm : 0 < m) (hS : InGaussianFloor M S m)
    (hH : 0 ≤ H) (hp : 0 < p) (E : S.FloorFamilyBounds H θ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨_,ha⟩ := S.floor_atom_uniform E
  obtain ⟨_,hb,hs⟩ := S.floor_source_uniform (a := 1) (floorGaussianWalkFamily M hm) hH hp E
  exact S.floorScaledCurrentCutoff_moments_order _ (S.floor_selects hm hS) p hp hH ha hb hs

theorem floor_recordCut_moments (hm : 0 < m) (hS : InGaussianFloor M S m)
    (hH : 0 ≤ H) (hp : 0 < p) (E : S.FloorFamilyBounds H θ p)
    (F : Fin a → RecordCutTest d) (i : Fin a) :
    ∃ C : ℝ, ∀ n,
      let X := supError H (fun ω t => S.recordCutValue F n ω t i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨_,ha⟩ := S.floor_atom_uniform E
  obtain ⟨_,hb,hs⟩ := S.floor_source_uniform (a := 2) (floorGaussianWalkFamily M hm) hH hp E
  exact S.floorRecordCut_sup_moment_order _ (S.floor_selects hm hS) F hH i p hp ha hb hs

end ParticleReview.AdaptiveRule
