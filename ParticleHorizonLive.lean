module

public import ParticleHorizonRecord
public import ParticleLiveMoments

/-! # Live means on growing horizons

Two strict cuts at the last completed grid time suffice for the live
error. The same record supremum handles both cuts, uniformly over all
times including the first and last partially completed cells. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The same exponential rate as for the record bounds the root-scaled
live mean with the supremum inside each positive integer moment. -/
theorem horizon_live (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H →
      ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
        let X := supError H (fun ω t => sqrt (population n) *
          (S.liveMean n ω (completed n t) f - fluidLiveMean M t f))
        MemLp X p (runLaw M.toSamplerData n) ∧
          lpNorm X p (runLaw M.toSamplerData n) ≤ A * exp (recordExponent M * H) * max 1 C := by
  obtain ⟨W,hW,hw⟩ := horizon_word S (m := 2) hrev p hp
  refine ⟨2*(4*W+1),by positivity,?_⟩
  intro H hH n f hf C hC X
  let K := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hb (x) : |f x| ≤ K := (hC x).trans (le_max_right ..)
  let G := fun (i : Fin 2) (x : Point d) => if i = 0 then f x / K else (1:ℝ)
  have hG (i) : Measurable (G i) := by
    by_cases h : i = 0
    · simp only [G,h,ite_true]
      exact hf.div_const _
    · simp only [G,h,ite_false]
      exact measurable_const
  have bG (i x) : |G i x| ≤ 1 := by
    unfold G
    split
    · rw [abs_div,abs_of_pos hK,div_le_one hK]
      exact hb x
    · simp
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord G 1 n ω t
  let Z := (2*K) • (U + fun _ => (1:ℝ))
  have hu := hw hH G hG bG 1 n
  have hz : MemLp Z p μ := (hu.1.add (memLp_const _)).const_smul _
  have hN : 0 < N := by unfold N population; positivity
  have hsqrt : 1 ≤ sqrt N := by
    rw [Real.one_le_sqrt]
    unfold N population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd (ω) : ‖X ω‖ ≤ Z ω := by
    have hx : 0 ≤ X ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hx]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    apply ciSup_le
    intro s
    apply (live_le_grid_cuts S n ω s.2.1 hf hb).trans
    let u := (completed n s:ℝ)/N
    have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le s.2.1))
    have ht : u ∈ Icc 0 H := ⟨by unfold u; positivity, hus.trans s.2.2⟩
    let a : Icc (0:ℝ) 1 := ⟨r u,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)⟩
    have hrec (i : Fin 2) : |S.centeredRecord n ω u (cutTest M (r u) (G i))| ≤ U ω :=
      (S.le_wordOrbitRecord hG bG ω ht.1 (⟨i,[.cut a],le_rfl⟩ : WordOrbitIndex 2 1)).trans
        (le_ciSup (f := fun t : ClockInterval H => S.wordOrbitRecord G 1 n ω t)
          ⟨_,forall_mem_range.mpr fun t => (S.wordOrbitRecord_bounds hG bG 1 n ω t.2).2⟩ ⟨u,ht⟩)
    have he : cutTest M (r u) f = fun x => K * cutTest M (r u) (G 0) x := by
      funext x
      by_cases h : M.mass x < r u <;> simp [cutTest,h,G,mul_div_cancel₀ _ hK.ne']
    have h0 : |S.centeredRecord n ω u (cutTest M (r u) f)| ≤ K * U ω := by
      rw [he,S.centeredRecord_mul,abs_mul,abs_of_pos hK]
      exact mul_le_mul_of_nonneg_left (hrec 0) hK.le
    have h1 : |S.centeredRecord n ω u (cutTest M (r u) (fun _ => 1))| ≤ U ω := hrec 1
    have hsmall : 2*K/sqrt N ≤ 2*K := div_le_self (by positivity) hsqrt
    apply le_trans (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hK.le)) hsmall)
    change K*U ω + K*U ω + 2*K ≤ 2*K*(U ω+1)
    exact le_of_eq (by ring)
  obtain ⟨_,hm⟩ := live_sup_moment_order_borel S hrev hH p hp C
  refine ⟨(hm hf hC n).1,(lpNorm_mono_real hz hd).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  have hExp := one_le_exp_iff.mpr (mul_nonneg (recordExponent_pos M).le hH)
  unfold Z
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 2*K)]
  apply (mul_le_mul_of_nonneg_left ((lpNorm_add_le hu.1 hp').trans
    (add_le_add hu.2 (show lpNorm (fun _ => (1:ℝ)) p μ ≤ exp (recordExponent M*H)
      from by simpa [hp.ne'] using hExp))) (by positivity)).trans_eq
  unfold K
  push_cast
  ring

end ParticleReview.Shrinking
