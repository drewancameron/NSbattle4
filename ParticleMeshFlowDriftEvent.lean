module

public import ParticleMeshFlowDriftStep
public import ParticleMeshFlowBase
import RefreshGaussianRows

/-! # Conditional drift at one mesh event

Include the fresh permutation in the conditioning field. The history
count at the beginning of the event is measurable there. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {x : Point d} {l a t B ε : ℝ} {J n k : ℕ}

private theorem flow_difference {u v l i : ℝ} (hi : i = 0 ∨ i = 1) :
    exp (-(v+i*l)) - exp (-u) =
      exp (-v)*(1-exp (-(u-v))) - exp (-v)*(1-exp (-l))*i := by
  have h : exp (-v) * exp (-(u-v)) = exp (-u) := by
    rw [← exp_add]; congr 1; ring
  rcases hi with hi|hi
  · rw [hi,zero_mul,add_zero,mul_zero,sub_zero,mul_sub,mul_one,h]
  rw [hi,one_mul,neg_add,exp_add]
  linarith only [h]

/-- A single majorant controls both error terms uniformly on the prefix.
The last two summands of the variation bound telescope over the events. -/
theorem meshFlow_event (hl : ∀ s, 0 ≤ meshLog M x J t s)
    (hi : ∀ s ≤ (J:ℝ), 0 ≤ meshImm M x (a-l) J t s)
    (hk : k < completed n J) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hs : ∀ c : ℝ, 0 ≤ c →
      let s := (k:ℝ) / population n
      let v := ((k:ℝ)+1) / population n
      let z := meshCost M x (a-l) J t s c - meshCost M x (a-l) J t v c
      let w := (rareHolding M s x * c + (a-l) * exp s * (1 - rareHolding M s x)) / population n
      let D := 1 - exp (-meshLog M x J t v)
      z ∈ Icc 0 (B*(1+c)/population n) ∧ |z - D*w| ≤ ε*(1+c)/population n)
    {U : Noise M.toSamplerData n → ℝ}
    (hu : ∀ ω, 1 + (meshHistoryCount M l a n ω k : ℝ) ≤ U ω) :
    let L := meshIntervalFlow M x l a J t n
    let μ := runLaw M.toSamplerData n
    let N := population n
    (∀ ω, ‖(L (k+1) - L k) ω‖ ≤ (B/N)*U ω +
      ((meshHistoryCount M l a n ω (k+1) : ℝ) - meshHistoryCount M l a n ω k)) ∧
    (∀ᵐ ω ∂μ, ‖μ[L (k+1) - L k | deletionSigma M.toSamplerData n k] ω‖ ≤
      ((B/N)^2+ε/N)*(U ω)^2 +
        |meshCellPrediction M l a n ω k - meshHistoryRate M x l a n ω k|) := by
  intro L μ N
  let S := RefreshSchedule.gaussian M
  let s := (k:ℝ)/N
  let v := ((k:ℝ)+1)/N
  let c := fun ω => (meshHistoryCount M l a n ω k : ℝ)
  let g := meshCell M l a n
  let I := fun ω => g (S.birth n ω (k+1))
  let D := 1-exp (-meshLog M x J t v)
  let P := fun ω => meshCellPrediction M l a n ω k
  let w := fun ω => meshHistoryRate M x l a n ω k
  let u := fun r ω => meshCost M x (a-l) J t r (c ω)
  let z := fun ω => u s ω - u v ω
  let A := fun ω => exp (-u v ω)
  have hn : 0 < N := by unfold N population; positivity
  have hv : v ≤ J := (div_le_iff₀' hn).mpr (by
    have hh := (Nat.cast_le.mpr hk : ((k+1:ℕ):ℝ) ≤ (completed n J:ℝ))
    push_cast at hh
    exact hh.trans (Nat.floor_le (by positivity)))
  have hs' : s ≤ J := (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    hn.le).trans hv
  have hc : Measurable[deletionSigma M.toSamplerData n k] c :=
    (meshHistory_adapted M l a n k).mono (completed_le_deletionSigma M.toSamplerData n k) le_rfl
  have hm (r) : Measurable[deletionSigma M.toSamplerData n k] (u r) := measurable_const.add (hc.mul_const _)
  have hA : Measurable[deletionSigma M.toSamplerData n k] A := (hm v).neg.exp
  have hz : Measurable[deletionSigma M.toSamplerData n k] z := (hm s).sub (hm v)
  have hcn (ω) : 0 ≤ c ω := Nat.cast_nonneg _
  have bA (ω) : A ω ∈ Icc (0:ℝ) 1 :=
    ⟨exp_nonneg _,exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (hi v hv) (mul_nonneg (hcn ω) (hl v))))⟩
  have bD : D ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (hl v))),sub_le_self _ (exp_nonneg _)⟩
  have step (ω) : z ω ∈ Icc 0 (B*(1+c ω)/N) ∧ |z ω - D*w ω| ≤ ε*(1+c ω)/N := by
    exact hs (c ω) (hcn ω)
  have hgm := meshCell_measurable M l a n
  have hgb := meshCell_bound M l a n
  have hI : Integrable I μ := (S.borelBirthLaw n k g hgm ⟨_,hgb⟩).2.1
  have bI (ω) : I ω = 0 ∨ I ω = 1 := by unfold I g meshCell; split <;> simp
  have hP : μ[I | deletionSigma M.toSamplerData n k] =ᵐ[μ] P := S.condExp_birth n k g hgm ⟨_,hgb⟩
  have hΔ (ω) : (L (k+1)-L k) ω =
      ((A ω * (1-exp (-z ω)) - A ω*D*I ω : ℝ) : ℂ) := by
    have hnext : (meshHistoryCount M l a n ω (k+1) : ℝ) = c ω + I ω := by
      unfold I S
      rw [RefreshSchedule.gaussian_birth]
      exact meshHistoryCount_succ M l a n ω k
    simp only [Pi.sub_apply,L,meshIntervalFlow,Nat.cast_add,Nat.cast_one,
      hnext,← Complex.ofReal_sub]
    rw [min_eq_left hv,min_eq_left hs']
    have hcost : meshCost M x (a-l) J t v (c ω + I ω) =
        u v ω + I ω * meshLog M x J t v := by unfold u meshCost; ring
    change ((exp (-meshCost M x (a-l) J t v (c ω + I ω)) - exp (-u s ω) : ℝ) : ℂ) = _
    rw [hcost,flow_difference (bI ω)]
  have hF := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have ht := mesh_affine_step (μ := μ) (m := deletionSigma M.toSamplerData n k) hF hA hz bA (fun ω => (step ω).1.1) bD hI
    (fun ω => by rcases bI ω with h|h <;> simp [h]) hP hΔ
  have bu (ω) : 1+c ω ≤ U ω ^ 2 := by
    have h : 1+c ω ≤ U ω := hu ω
    nlinarith only [h,hcn ω,sq_nonneg (U ω-1)]
  have bz (ω) : z ω ≤ B/N*U ω := (step ω).1.2.trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu ω) hB) hn.le).trans_eq
      (by ring))
  constructor
  · intro ω
    rw [meshHistoryCount_succ,add_sub_cancel_left,← RefreshSchedule.gaussian_birth]
    apply (ht.1 ω).trans
    exact add_le_add (bz ω) le_rfl
  filter_upwards [ht.2] with ω hω
  apply (hω (w ω)).trans
  rw [add_mul,← mul_pow]
  exact add_le_add (add_le_add (pow_le_pow_left₀ (step ω).1.1 (bz ω) 2)
    ((step ω).2.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bu ω) he) hn.le).trans_eq (by ring)))) le_rfl

/-- A linear upper bound for one pathwise increment. For disjoint cells
the product of the two birth indicators is identically zero. -/
theorem meshFlow_variation_event (hl : ∀ s, 0 ≤ meshLog M x J t s)
    (hi : ∀ s ≤ (J:ℝ), 0 ≤ meshImm M x (a-l) J t s)
    (hs : MeshFlowStep M x (a-l) J t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ k < completed n J, ∀ ω,
      ‖(meshIntervalFlow M x l a J t n (k+1) - meshIntervalFlow M x l a J t n k) ω‖ ≤
        (B/population n)*(1+(meshHistoryCount M l a n ω k : ℝ)) +
          meshCell M l a n (birth M.toSamplerData n ω (k+1)) := by
  obtain ⟨B,hB,hb⟩ := hs
  refine ⟨B,hB,?_⟩
  filter_upwards [hb 1 zero_lt_one] with n hn
  intro k hk ω
  have h := (meshFlow_event hl hi hk hB zero_le_one (hn k hk)
    (U := fun ν => 1+(meshHistoryCount M l a n ν k : ℝ)) (fun _ => le_rfl)).1 ω
  rw [meshHistoryCount_succ,add_sub_cancel_left] at h
  exact h

end ParticleReview.Shrinking
