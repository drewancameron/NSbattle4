module

public import ParticleAdaptivePair
public import RefreshDifferenceClass

/-! # A prior L¹ neighborhood of the diagonal for two adaptive words

Use the actual prior integral in G4.29 to define the difference class.
This permits arbitrary changes in masses and walks, even at the same
letter. A common inflow preserves membership by strict stationarity.
The open inequality ensures that independent approximations from below
eventually remain in the class, including at strict boundary atoms. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.WalkFamily
variable {d m k : ℕ} {M : Model d} {P : Type} (W : WalkFamily M P) {ε : ℝ}

abbrev LocalIndex (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) :=
  {z : WalkOrbitIndex P m (k+1) × WalkOrbitIndex P m (k+1) //
    (∫ x, |W.wordOrbitTest F z.1 x - W.wordOrbitTest F z.2 x| ∂M.prior) < 2*ε^2}

theorem localIndex_nonempty [NeZero m] (F : Fin m → Point d → ℝ) (k : ℕ) (hε : 0 < ε) :
    Nonempty (W.LocalIndex F k ε) := by
  let z : WalkOrbitIndex P m (k+1) := ⟨0,[],Nat.zero_le _⟩
  exact ⟨(z,z), by simp only [sub_self,abs_zero,integral_zero]; positivity⟩

def localTest (F : Fin m → Point d → ℝ) (z : W.LocalIndex F k ε) : Point d → ℝ :=
  fun x => W.wordOrbitTest F z.val.1 x - W.wordOrbitTest F z.val.2 x

variable {F : Fin m → Point d → ℝ}
variable (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
include hf hb

theorem localTest_properties (z : W.LocalIndex F k ε) :
    Measurable (W.localTest F z) ∧ ∀ x, |W.localTest F z x| ≤ 2 := by
  obtain ⟨hl,bl⟩ := W.wordOrbitTest_properties hf hb z.val.1
  obtain ⟨hr,br⟩ := W.wordOrbitTest_properties hf hb z.val.2
  exact ⟨hl.sub hr,fun x => (abs_sub ..).trans ((add_le_add (bl x) (br x)).trans (by norm_num))⟩

theorem localTest_prepend (z : W.LocalIndex F k ε) (p : P) (a : Icc (0:ℝ) 1) :
    ∃ y : W.LocalIndex F (k+1) ε, W.localTest F y =
      cutTest M a (refreshProduct M (W.schedule p).moves a (W.localTest F z)) := by
  let add (u : WalkOrbitIndex P m (k+1)) : WalkOrbitIndex P m (k+1+1) :=
    ⟨u.1,(p,.inflow a) :: u.2.val,Nat.succ_le_succ u.2.property⟩
  obtain ⟨hl,bl⟩ := W.wordOrbitTest_properties hf hb z.val.1
  obtain ⟨hr,br⟩ := W.wordOrbitTest_properties hf hb z.val.2
  have he : refreshWordTest M (W.schedule p).moves (W.localTest F z) [.inflow a] =
      fun x => W.wordOrbitTest F (add z.val.1) x - W.wordOrbitTest F (add z.val.2) x :=
    (W.schedule p).wordOp_sub (.inflow a) hl hr bl br
  obtain ⟨hm,hb'⟩ := W.localTest_properties hf hb z
  have h := (W.schedule p).integral_abs_wordOp_le (W.reversible p) (.inflow a) hm hb'
  rw [he] at h
  exact ⟨⟨(add z.val.1, add z.val.2),h.trans_lt z.property⟩,he.symm⟩

theorem lpNorm_half_localTest (hε : 0 < ε) (z : W.LocalIndex F k ε) :
    lpNorm (fun x => W.localTest F z x / 2) 2 M.prior ≤ ε := by
  let g := W.localTest F z
  obtain ⟨hm,h⟩ := W.localTest_properties hf hb z
  have hi : Integrable g M.prior :=
    .of_bound hm.aestronglyMeasurable 2 (ae_of_all _ h)
  apply (sq_le_sq₀ lpNorm_nonneg hε.le).mp
  rw [lpNorm_two_sq_eq_integral_sq _ (hm.div_const 2)]
  calc
    _ ≤ ∫ x, |g x|/2 ∂M.prior := integral_mono_of_nonneg
      (ae_of_all _ fun x => sq_nonneg _) (hi.abs.div_const _) (ae_of_all _ fun x => by
        change (g x/2)^2 ≤ |g x|/2
        rw [← sq_abs, abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hh : |g x| ≤ 2 := h x
        nlinarith [abs_nonneg (g x)])
    _ = (∫ x, |g x| ∂M.prior)/2 := integral_div _ _
    _ ≤ _ := (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr z.property.le

theorem localTest_determined (k : ℕ) (_hε : 0 < ε) :
    ∃ Q : Set (W.LocalIndex F k ε), Q.Countable ∧ ∀ z : W.LocalIndex F k ε, ∃ u : ℕ → Q, ∀ x,
      Tendsto (fun j => W.localTest F (u j).val x) atTop (𝓝 (W.localTest F z x)) := by
  let I := WalkGridIndex W.rank m (k+1)
  let D := fun u : I × I => (W.decode u.1,W.decode u.2)
  let Q : Set (W.LocalIndex F k ε) := Subtype.val ⁻¹' range D
  refine ⟨Q,(countable_range D).preimage Subtype.val_injective,fun z => ?_⟩
  obtain ⟨u,hu⟩ := W.pointwise_approx hf hb z.val.1
  obtain ⟨v,hv⟩ := W.pointwise_approx hf hb z.val.2
  let g j x := W.wordOrbitTest F (W.decode (u j)) x - W.wordOrbitTest F (W.decode (v j)) x
  have h j := W.wordOrbitTest_properties hf hb (W.decode (u j))
  have h' j := W.wordOrbitTest_properties hf hb (W.decode (v j))
  have hi : Tendsto (fun j => ∫ x, |g j x| ∂M.prior) atTop (𝓝 (∫ x, |W.localTest F z x| ∂M.prior)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1+1)
      (fun j => ((h j).1.sub (h' j).1).norm.aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub ..).trans (add_le_add ((h j).2 x) ((h' j).2 x)))
      (ae_of_all _ fun x => ((hu x).sub (hv x)).abs)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hi.eventually_lt_const z.property)
  exact ⟨fun j => ⟨⟨D (u (j+L),v (j+L)),hL _ (Nat.le_add_left L j)⟩,mem_range_self _⟩,
    fun x => ((hu x).sub (hv x)).comp (tendsto_add_atTop_nat L)⟩

omit hf hb in
/-- Opposite bracket endpoints for the half differences (G4.30). -/
def localBrackets (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (fun z : W.LocalIndex F k ε => fun x => W.localTest F z x / 2)
      (W.PairTemplate m k) := by
  let A := W.fullWordSourceBrackets F (k+1) hf hb
  refine ⟨fun ℓ b => (A.bracket ℓ b.1).halfSub (A.bracket ℓ b.2),
    fun ℓ z => (A.select ℓ z.val.1, A.select ℓ z.val.2), ?_, ?_⟩
  · intro ℓ z x
    obtain ⟨hl,hu⟩ := A.covers ℓ z.val.1 x
    obtain ⟨hl',hu'⟩ := A.covers ℓ z.val.2 x
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub hl hu') (by norm_num),
      div_le_div_of_nonneg_right (sub_le_sub hu hl') (by norm_num)⟩
  · intro ℓ b
    exact (WordBracket.halfSub_width M _ _).trans (by
      linarith only [A.width_le ℓ b.1,A.width_le ℓ b.2])

end ParticleReview.WalkFamily
