module

public import ParticleReports
import MovingCutMeasurability
import LocalPhysicalDriftLimit
import FluidTrim

/-! # Uniform moments of scheduled live means for bounded Borel tests

At a completed event, compare the strict historical cut with the multiset
of live particles. Either all live labels pass the cut or every passing
historical label is still live. The discrepancy for a signed mark is
therefore bounded by the envelope times the discrepancy in the count.
This also handles ties on the physical boundary. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The strict-cut historical record and live cloud at a completed event are
nested, counting each occurrence separately. -/
theorem live_record_cut_bound (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.liveMean n ω k f - S.recordMean n ω k (cutTest M a f)| ≤
      C * |1 - S.recordMean n ω k (cutTest M a (fun _ => 1))| := by
  let N := population n
  let X := S.live n ω k
  let Y := fun j => S.deleted n ω (j+1)
  let g := cutTest M a f
  let h := cutTest M a (fun _ => 1)
  have hN : 0 < N := by unfold N population; positivity
  have hC := (abs_nonneg _).trans (hb 0)
  have one : S.liveMean n ω k (fun _ => 1) = 1 := by
    simp [RefreshSchedule.liveMean, Label]
    positivity
  have aux {ι : Type} (F G : ι → ℝ) (I : Finset ι) (hFG : ∀ j, |F j| ≤ C * G j) :
      |(∑ j ∈ I, F j) / N| ≤ C * |(∑ j ∈ I, G j) / N| := by
    rw [abs_div, abs_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (fun j _ => hFG j)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hC
  rw [S.recordMean_eq_liveMean_add_deleted, S.recordMean_eq_liveMean_add_deleted]
  by_cases hq : S.currentMass n ω k < a
  · have hpass (l : Point d → ℝ) :
        S.liveMean n ω k (cutTest M a l) = S.liveMean n ω k l := by
      unfold RefreshSchedule.liveMean
      exact congrArg (· / ((n:ℝ)+2)) (Finset.sum_congr rfl fun i _ =>
        ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt hq))
    rw [hpass, hpass, one, sub_add_cancel_left, sub_add_cancel_left, abs_neg, abs_neg]
    apply aux (fun j => g (Y j)) (fun j => h (Y j)) (Finset.range k)
    intro j
    by_cases h' : M.mass (Y j) < a <;> simp [g, h, cutTest, h', hb]
  · have hfail (l : Point d → ℝ) :
        (∑ j ∈ Finset.range k, cutTest M a l (S.deleted n ω (j+1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
      exact ((le_of_not_gt hq).trans ((S.antitone_currentMass n ω (Finset.mem_range.mp hj).le).trans_eq
        (S.mass_deleted_succ n ω j).symm)).not_gt
    rw [hfail, hfail, zero_div, add_zero, add_zero]
    nth_rw 1 [← one]
    unfold RefreshSchedule.liveMean
    rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply aux (fun i => f (X i) - g (X i)) (fun i => 1 - h (X i)) Finset.univ
    intro i
    by_cases h' : M.mass (X i) < a <;> simp [g, h, cutTest, h', hb]

/-- The live fluctuation at s needs only the marked and unmarked deterministic
cuts at the preceding grid time and the movement of the fluid centre. -/
theorem live_le_grid_cuts (n : ℕ) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : 0 ≤ s) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let k := completed n s
    let u := (k:ℝ) / population n
    |sqrt (population n) * (S.liveMean n ω k f - fluidLiveMean M s f)| ≤
      |S.centeredRecord n ω u (cutTest M (r u) f)| +
        C * |S.centeredRecord n ω u (cutTest M (r u) (fun _ => 1))| +
        2*C / sqrt (population n) := by
  intro k u
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hC := (abs_nonneg _).trans (hb 0)
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hN.le
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs))
  have hmesh : s-u ≤ 1/N := by
    change s-(k:ℝ)/N ≤ 1/N
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have heq : population n * u = k := by unfold u; exact mul_div_cancel₀ _ hN.ne'
  have hrec (l : Point d → ℝ) : S.recordAt n ω u l = S.recordMean n ω k l := by
    simp [RefreshSchedule.recordAt, completed, heq]
  have ht := (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf hb)
    (sqrt_nonneg N)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  simp only [RefreshSchedule.centeredRecord, hrec, fluidRecordMean_cutTest, fluidLiveMean_one M hu,
    abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (fluidLiveMean M u f) _) (sqrt_nonneg _)).trans
  rw [mul_add]
  apply add_le_add _ ht
  have h := (abs_sub_le (S.liveMean n ω k f) (S.recordMean n ω k (cutTest M (r u) f))
    (fluidLiveMean M u f)).trans (add_le_add (live_record_cut_bound S n ω k (r u) hb) le_rfl)
  rw [abs_sub_comm 1] at h
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg (population n))).trans_eq (by ring)

/-- G5.63–64 for any ordered prior-reversible schedule, simultaneously
in all observation times and with a constant uniform over bounded Borel marks. -/
theorem live_sup_moment_order_borel (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (p : ℕ) (hp : 0 < p) (C : ℝ) :
    ∃ A : ℝ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ C) → ∀ n,
      let X := supError H (fun ω t => sqrt (population n) *
        (S.liveMean n ω (completed n t) f - fluidLiveMean M t f))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ A := by
  let K := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨W,_,hw⟩ := S.wordOrbitRecord_uniform_order_all (m := 2) hrev p hp hH
  refine ⟨2*K*(W*((1:ℕ)+1:ℝ)^2 + 1), ?_⟩
  intro f hf hC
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
  intro n X
  let N := population n
  let μ := runLaw M.toSamplerData n
  let U := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord G 1 n ω t
  let Z := (2*K) • (U + fun _ => (1:ℝ))
  have hu := hw G hG bG 1 n
  have hz : MemLp Z p μ := (hu.1.add (memLp_const _)).const_smul _
  have hN : 0 < N := by unfold N population; positivity
  have hsqrt : 1 ≤ sqrt N := by
    rw [Real.one_le_sqrt]
    unfold N population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound (ω) (s : ClockInterval H) : |sqrt (population n) *
      (S.liveMean n ω (completed n s) f - fluidLiveMean M s f)| ≤ Z ω := by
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
  have hm : Measurable X := by
    apply measurable_supError_of_right hH
    · intro t _
      have hl : Measurable (fun ω => S.liveMean n ω (completed n t) f) :=
        (Finset.measurable_fun_sum _ (fun i _ =>
          hf.comp ((measurable_pi_apply i).comp (S.measurable_live n _)))).div_const _
      exact (hl.sub_const (fluidLiveMean M t f)).const_mul _
    · intro ω t _
      have hl : Tendsto (fun s => S.liveMean n ω (completed n s) f)
          (𝓝[≥] t) (𝓝 (S.liveMean n ω (completed n t) f)) :=
        tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun _ hs =>
          congrArg (fun k => S.liveMean n ω k f) hs.symm)
      exact (hl.sub (continuous_fluidLiveMean_borel M hf hb).continuousWithinAt.tendsto).const_mul _
    · exact fun ω => ⟨Z ω,fun s hs => hbound ω ⟨s,hs⟩⟩
  have hd (ω) : ‖X ω‖ ≤ Z ω := by
    have hx : 0 ≤ X ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hx]
    let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    exact ciSup_le (hbound ω)
  refine ⟨hz.mono' hm.aestronglyMeasurable (ae_of_all _ hd), (lpNorm_mono_real hz hd).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  unfold Z
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 2*K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (lpNorm_add_le hu.1 hp').trans (add_le_add hu.2 (by simp [hp.ne']))

end ParticleReview
