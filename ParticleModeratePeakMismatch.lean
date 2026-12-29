module

public import ParticleModeratePeakKernel
public import ParticleLateCriticalRegion
public import RefreshCutoffMoments
import StoppingCrossing

/-! # Summing the cutoff change over the fixed prefix

Every disagreeing event lies within the grid error of its target
rank. All live means of nonnegative terms are bounded by a single
historical record at the end of the prefix.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking.Peak
open ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {n j : ℕ} {H a η : ℝ}

private theorem width {q : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ i < j, |q i - remainingWeight n i| ≤ L) (b : ℝ) :
    (∑ i ∈ Finset.range j, eventWeight n (i+1) * disagree (q i) (remainingWeight n i) b)
      ≤ 2*L+1/population n := by
  let v := remainingWeight n
  let m := 1/population n
  let l := b-L-m
  let u := b+L
  let G := fun i => min u (max l (v i))
  have hm : 0 ≤ m := by unfold m population; positivity
  have hlu : l ≤ u := by unfold l u; linarith
  have hs (i) (hi : i ∈ Finset.range j) :
      eventWeight n (i+1) * disagree (q i) (v i) b ≤ G i - G (i+1) := by
    have hv : v (i+1) ≤ v i := weight_anti n (Nat.le_succ _)
    have hm' : v i-v (i+1) ≤ m := eventWeight_succ_le_mesh n i
    have hh : |q i-v i| ≤ L := hq _ (Finset.mem_range.mp hi)
    unfold disagree
    split
    · rename_i hf
      obtain ⟨hp,hr⟩ := abs_le.mp hh
      have hu : v i ≤ u := by
        unfold u
        rcases min_le_iff.mp hf.1 with h|h <;> linarith
      have hl : l ≤ v (i+1) := by
        unfold l
        rcases lt_max_iff.mp hf.2 with h|h <;> linarith
      simp only [G,max_eq_right hl,max_eq_right (hl.trans hv),min_eq_right hu,
        min_eq_right (hv.trans hu),mul_one]
      exact le_rfl
    · rw [mul_zero]
      exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl hv))
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_range_sub']
  have h1 : G 0 ≤ u := min_le_left ..
  have h2 : l ≤ G j := le_min hlu (le_max_left ..)
  change G 0 - G j ≤ 2*L + m
  unfold u at h1
  unfold l at h2
  linarith

private theorem record_sum (ω : Noise M.toSamplerData n) (j : ℕ)
    (w : ℕ → ℝ) (g : ℕ → Point d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ Finset.range j, w i * |S.liveMean n ω i (g i)|) ≤
      S.recordMean n ω j (fun x => ∑ i ∈ Finset.range j, w i * |g i x|) := by
  have hp : 0 < population n := by unfold population; positivity
  let f := fun i x => w i * |g i x|
  have hn (i) : 0 ≤ f i := fun _ => mul_nonneg (hw i) (abs_nonneg _)
  have hu (i) (hi : i ∈ Finset.range j) :
      w i * |S.liveMean n ω i (g i)| ≤ S.recordMean n ω j (f i) := by
    apply le_trans _ (S.monotone_recordMean n ω (hn i) (Finset.mem_range.mp hi).le)
    change _ ≤ S.recordMean n ω i (f i)
    rw [S.recordMean_eq_liveMean_add_deleted]
    refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg
      fun k _ => hn i (S.deleted n ω (k+1))) hp.le))
    unfold RefreshSchedule.liveMean f
    rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),← Finset.mul_sum,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..)
      (hw i)) (by positivity)
  apply (Finset.sum_le_sum hu).trans_eq
  simp only [RefreshSchedule.recordMean,RefreshSchedule.liveMean,Finset.sum_add_distrib,
    ← Finset.sum_div,f]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.range j) (t := Finset.range j)]

private theorem record_upper (ω : Noise M.toSamplerData n) (hH : 0 ≤ H)
    (hj : j ≤ completed n H) {g : Point d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hq : a ≤ S.currentMass n ω j)
    (hr : S.liveMean n ω j (rankMark M a) ≤ η)
    (hg : ∀ x, g x ≤ L*(rankMark M a x+a)) :
    S.recordMean n ω j g ≤ L*(η+(1+H)*a) := by
  let R := rankMark M a
  have hp : 0 < population n := by unfold population; positivity
  have hJ : (j:ℝ)/population n ≤ H := (div_le_iff₀' hp).mpr ((Nat.cast_le.mpr hj).trans
    (Nat.floor_le (mul_nonneg hp.le hH)))
  have he : S.recordMean n ω j R ≤ η := by
    rw [(before_cut hq (g := rankMark M a) (fun _ hx => ite_eq_right hx.not_gt)).2]
    exact hr
  have hl : S.recordMean n ω j g ≤ S.recordMean n ω j (fun x => L*(R x+a)) :=
    add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hg _) hp.le)
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hg _) hp.le)
  apply hl.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add he
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hJ) ha)) hL)
  simp only [RefreshSchedule.recordMean,RefreshSchedule.liveMean,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,
    Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,population]
  apply le_of_eq
  field_simp
  ring

def cutoffCost (f : Point d → ℝ) (n j : ℕ) (ω : Noise M.toSamplerData n) :=
  ∑ i ∈ Finset.range j, eventWeight n (i+1) *
    |S.liveMean n ω i (fun x => replacementTest M (S.currentMass n ω i) f x -
      replacementTest M (remainingWeight n i) f x)|

theorem cutoff_cost_bound (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n j : ℕ} {a η : ℝ} {ω : Noise M.toSamplerData n},
      j ≤ completed n H → a ∈ Icc (0:ℝ) 1 → a ≤ η → a ≤ remainingWeight n j →
      a ≤ S.currentMass n ω j → S.liveMean n ω j (rankMark M a) ≤ η →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a ≤ M.mass x → f x = 0) →
      sqrt (population n) * cutoffCost S f n j ω ≤
        B*η*(2*S.scaledCurrentCutoffGrid n H ω+1) := by
  obtain ⟨C,hC,hc⟩ := kernel_sum M
  refine ⟨C*(2+H),by positivity,?_⟩
  intro n j a η ω hj ha hae hv hq hr f hf bf hs
  let q := S.currentMass n ω
  let v := remainingWeight n
  let w := fun i => eventWeight n (i+1)
  let g := fun i x => replacementTest M (q i) f x - replacementTest M (v i) f x
  let G := S.scaledCurrentCutoffGrid n H ω
  let R := sqrt (population n)
  let L := 2*(G/R)+1/population n
  have hp : 0 < population n := by unfold population; positivity
  have hR : 0 < R := by unfold R; positivity
  have hG : 0 ≤ G := S.scaledCurrentCutoffGrid_nonneg ..
  have hL : 0 ≤ L := by unfold L; positivity
  have hw (i) : 0 ≤ w i := (eventWeight_succ_pos ..).le
  have hqv (i) (hi : i < j) : |q i-v i| ≤ G/R := by
    have ht : (i:ℝ)/population n ∈ Icc 0 H := ⟨by positivity,(div_le_iff₀' hp).mpr
      ((Nat.cast_le.mpr (hi.le.trans hj)).trans (Nat.floor_le (mul_nonneg hp.le hH)))⟩
    simpa only [completed_grid] using S.currentMass_sub_remainingWeight_le_grid n ω ht
  have h := hc ha hL hf bf hs hw
    (fun i hi => hq.trans (S.antitone_currentMass n ω (le_of_lt hi)))
    (fun i hi => hv.trans (weight_anti n (le_of_lt hi))) (width (by positivity) hqv)
  have hU := (record_sum S ω j w g hw).trans
    (record_upper S ω hH hj (by positivity) ha.1 hq hr h)
  have he : R * L ≤ 2*G+1 := by
    have hh : R ≤ population n := Real.sqrt_le_self_iff.mpr
      (Or.inr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]))
    unfold L
    rw [mul_add,mul_left_comm R,mul_div_cancel₀ _ hR.ne',mul_one_div]
    exact add_le_add le_rfl ((div_le_one hp).mpr hh)
  have he' : η+(1+H)*a ≤ (2+H)*η := by
    linarith only [mul_le_mul_of_nonneg_left hae (by positivity : 0 ≤ 1+H)]
  have ha' := ha.1
  have hη := ha'.trans hae
  refine (mul_le_mul_of_nonneg_left hU hR.le).trans ?_
  change R * (C * L * _) ≤ C * _ * η * (2 * G + 1)
  calc
    _ = C*(R*L)*(η+(1+H)*a) := by ring
    _ ≤ C*(2*G+1)*((2+H)*η) := by gcongr
    _ = _ := by ring

end ParticleReview.Shrinking.Peak
