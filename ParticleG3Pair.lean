module

public import ParticleG3Recursion
public import ParticleG3Gram

/-! # G3. Fixed-pair consistency with both slots chosen independently -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t u H A B : ℝ} {U V : ℝ → Point d → ℝ} {D E X Y : G3Array M}

private theorem terminal_pair (ht : t ≤ H) (hu : u ≤ H)
    (h : G3Slot S t U D X) (g : G3Slot S u V E Y) (hy : G3Observed S H Y B) :
    FamilySmall M (fun n ω => g3Gram X Y n ω t u -
      (∑ a, g3Path S U D n (completed n t) a ω * g3Path S V E n (completed n u) a ω) /
        population n) := by
  have hl (n : ℕ) {s : ℝ} (hs : s ≤ H) : completed n s ≤ completed n H :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hs (by unfold population; positivity))
  have h₁ := h.terminal H ht (fun n => Y n (completed n u)) B hy.pos
    (fun n => hy.meas _ _ (hl n hu)) (fun n a ω => (hy.bound n _ (hl n hu) a ω).trans
      (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω (hl n hu)) hy.pos))
  obtain ⟨C,hC,hc⟩ := h.path_bound
  have h₂ := g.terminal H hu (fun n => g3Path S U D n (completed n t)) C hC
    (fun n a => (h.path_meas n _ le_rfl a).mono ((completedFiltration M.toSamplerData n).le _) le_rfl)
    (fun n a ω => (hc n _ le_rfl a ω).trans (mul_le_mul_of_nonneg_left
      (familyRecordCount_mono S n a ω (hl n ht)) hC))
  apply (h₁.add h₂).congr
  intro n ω
  rw [g3Gram,← add_div,← sub_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact congrArg (· / population n) (Finset.sum_congr rfl fun a _ => by ring)

/-- Both slots may be completed marked totals. A cut and a total use
exactly the same common-birth product, including at the earlier endpoint. -/
theorem g3Gram_fixed (hrev : S.Reversible) (ht : t ≤ H) (hu : u ≤ H)
    (h : G3Slot S t U D X) (g : G3Slot S u V E Y) (hy : G3Observed S H Y B) :
    FamilySmall M (fun n ω => g3Gram X Y n ω t u -
      generalDrivingCov M t (U 0) U u (V 0) V) := by
  apply (((terminal_pair S ht hu h g hy).add (g3Path_product S h g)).add
    (g3Product_small S hrev h.time g.time h.regular g.regular)).congr
  intro n ω
  rw [sub_add_sub_cancel,sub_add_sub_cancel]

end ParticleReview
