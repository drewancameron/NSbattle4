module

public import ParticleTimeSeparationBlocks
public import ParticleTimeTravelProject

/-! # One large deficit on a short block

A positive certificate in (5) is a convex combination of individual
deficits and zero. To find a witness we can therefore argue by
contradiction, projecting the chain under the hypothesis that every
individual deficit is small. We use the estimate in one lower dimension
at sixteen times the travel ratio.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking.SeparationChain
variable {d : ℕ} (C : SeparationChain (d+1)) {L B θ γ : ℝ}

/-- The nearly coplanar part of a first complete block, or the whole
final incomplete block, keeps at least half the mass unless the final
term alone is a witness. -/
private theorem thin_part {a b : ℕ} (hab : a < b)
    (hshort : ¬ C.complete a b θ ∨ ¬ C.complete a (b-1) θ)
    (hγ : γ ≤ 1/2) (hM : 0 < C.mass a b)
    (hn : ¬ C.witness a b (γ * C.mass a b)) :
    ∃ k, a < k ∧ k ≤ b ∧ ¬ C.complete a k θ ∧ C.mass a b / 2 ≤ C.mass a k := by
  rcases hshort with h|h
  · exact ⟨b,hab,le_rfl,h,by linarith only [hM]⟩
  have hi : b-1 ∈ Ico a b := mem_Ico.mpr (by omega)
  have hlast : C.u (b-1) < C.mass a b/2 := by
    by_contra! hu
    apply hn
    refine ⟨b-1,hi,by linarith only [hu,hM],b-1,hi,?_⟩
    rw [sub_self,inner_zero_right,zero_add]
    linarith only [hu,mul_le_mul_of_nonneg_right hγ hM.le]
  have heq : C.mass a (b-1) + C.u (b-1) = C.mass a b := by
    unfold mass
    rw [← sum_Ico_succ_top (show a ≤ b-1 by omega),Nat.sub_add_cancel (by omega)]
  have hk : a < b-1 := by
    by_contra! h'
    have hz : C.mass a (b-1) = 0 := by simp [mass,show b-1 = a by omega]
    linarith only [hz,heq,hlast,hM]
  exact ⟨b-1,hk,by omega,h,by linarith only [heq,hlast]⟩

theorem shortWitness_of_project
    (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hθ : θ = (128*L*B)⁻¹) (hγ : γ = (8*B)⁻¹)
    (hη : C.η ≤ θ)
    (ih : ∀ P : SeparationChain d, P.η ≤ B⁻¹ →
      P.t P.r-P.t P.l ≤ 16*L*P.mass P.l P.r → P.mass P.l P.r ≤ B*P.H) :
    C.shortWitness L θ γ := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hb0 : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < θ := by rw [hθ]; positivity
  have hg : 0 < γ := by rw [hγ]; positivity
  have ht' : θ ≤ 1/2 := by
    rw [hθ,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [one_le_mul_of_one_le_of_one_le hL hB]
  have hg' : γ ≤ 1/2 := by
    rw [hγ,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hB]
  intro a b ha hab hb hshort hM hT
  by_contra hn
  obtain ⟨k,hak,hkb,hthin,hhalf⟩ := C.thin_part hab hshort hg' hM hn
  unfold complete at hthin
  push Not at hthin
  have hbound (i : ℕ) (hi : i ∈ Ico a k) (hu : 0 < C.u i)
      (p : ℕ) (hp : p ∈ Ico a k) :
      ⟪C.n i,C.x p-C.x i⟫ + C.u i ≤ γ*C.mass a b := by
    have hs := Ico_subset_Ico (le_refl a) hkb
    exact le_of_not_gt fun h => hn ⟨i,hs hi,hu,p,hs hp,h.le⟩
  obtain ⟨P,hηP,hHP,htP,hmP⟩ := C.project ha hak (hkb.trans hb) ht ht'
    (mul_nonneg hg.le hM.le) hthin hbound
  have he : P.η ≤ B⁻¹ := by
    have h : 4*θ ≤ B⁻¹ := by
      rw [hθ]
      field_simp
      linarith only [hL]
    linarith only [hηP,hη,h]
  have hTk' : C.t k - C.t a ≤ 8*L*C.mass a b :=
    (sub_le_sub_right (C.mono hkb) (C.t a)).trans hT
  have hp := ih P he (by
    rw [htP,hmP]
    linarith only [hTk',mul_le_mul_of_nonneg_left hhalf hl.le])
  rw [hmP,hHP] at hp
  have heq : B * (2 * (γ*C.mass a b + θ*(8*L*C.mass a b))) = 3/8*C.mass a b := by
    rw [hγ,hθ]
    field_simp
    ring
  have hup := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hTk' ht.le) hb0.le
  linarith only [hM,hhalf,hup,heq,hp]

end ParticleReview.Shrinking.SeparationChain
