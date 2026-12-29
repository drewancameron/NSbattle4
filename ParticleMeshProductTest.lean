module

public import ParticleMeshProduct
public import ParticleMeshProductCross

/-! # Finite products of tests with negligible pairwise cross variation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking.MeshTest
variable {d : ℕ} {D : SamplerData d} {H : ℝ} {ι : Type} [DecidableEq ι]

def unit (D : SamplerData d) (H : ℝ) : MeshTest D H where
  value _ _ _ := 1
  adapted _ _ := measurable_const
  bound _ _ _ := le_of_eq (norm_one)
  drift := by simp [meshDrift]
  variation := by simp [meshVariation]
  factor _ _ := 1
  measurable _ := measurable_const
  contract _ _ := le_of_eq (norm_one)
  rare := ⟨0, by simp⟩
  coeff _ := 1
  coeff_le _ := le_of_eq (norm_one)
  initial _ _ := by simp

def SmallCross (T S : MeshTest D H) : Prop :=
  Tendsto (fun n => ∑ k ∈ Finset.range (completed n H), ∫ ω,
    ‖(T.value n (k+1) - T.value n k) ω‖ * ‖(S.value n (k+1) - S.value n k) ω‖
      ∂runLaw D n) atTop (𝓝 0)

theorem SmallCross.symm {T S : MeshTest D H} (h : T.SmallCross S) : S.SmallCross T := by
  unfold SmallCross at *
  simpa only [mul_comm] using h

theorem product (T : ι → MeshTest D H) (c : ι → ℂ)
    (hc : ∀ i, Tendsto (T i).centre atTop (𝓝 (c i)))
    (hp : ∀ i j, i ≠ j → (T i).SmallCross (T j))
    (hd : ∀ i j, i ≠ j → ∀ n x, (T i).factor n x = 1 ∨ (T j).factor n x = 1)
    (s : Finset ι) :
    ∃ A : MeshTest D H, (∀ n k ω, A.value n k ω = ∏ i ∈ s, (T i).value n k ω) ∧
      (∀ n x, A.factor n x = ∏ i ∈ s, (T i).factor n x) ∧
      Tendsto A.centre atTop (𝓝 (∏ i ∈ s, c i)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨unit D H, by simp [unit], by simp [unit], ?_⟩
    change Tendsto (fun n => (unit D H).centre n) _ _
    simp [centre, unit]
  | @insert j s hj ih =>
    obtain ⟨A,hv,hf,ha⟩ := ih
    have hb : A.SmallCross (T j) := by
      unfold SmallCross
      simp only [Pi.sub_apply,hv]
      exact mesh_product_cross D H s T (T j) fun i hi =>
        hp i j (fun h => hj (h ▸ hi))
    have he : ∀ᶠ n in atTop, ∀ x, A.factor n x = 1 ∨ (T j).factor n x = 1 := by
      refine Eventually.of_forall fun n x => or_iff_not_imp_right.mpr fun h => ?_
      rw [hf]
      exact Finset.prod_eq_one fun i hi => (hd i j (fun e => hj (e ▸ hi)) n x).resolve_right h
    refine ⟨A.mul (T j) hb, ?_, ?_, ?_⟩
    · intro n k ω
      rw [Finset.prod_insert hj, mul_comm, ← hv]
      rfl
    · intro n x
      rw [Finset.prod_insert hj, mul_comm, ← hf]
      rfl
    rw [Finset.prod_insert hj, mul_comm]
    simpa only [sub_add_cancel,zero_add] using (A.centre_mul (T j) hb he).add (ha.mul (hc j))

end ParticleReview.Shrinking.MeshTest
