module

public import ParticleLateFamilyImmigrant
public import ParticleLateEntry
import RefreshGaussianRows

/-! # Accumulating visits to a rare Gaussian rank cut

An early visit is counted once, regardless of future descendants.
For the later arrivals use the aggregate founder bound. The split
index leaves time for at most the target amount of expected growth.
The resulting estimate controls historical counts and hence also
live occupancy, simultaneously through any deterministic event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a ε : ℝ} {n j k : ℕ}

private theorem unvisited_record (S : RefreshSchedule M) (ω : Noise M.toSamplerData n)
    (h : ∀ l ≤ j, ∀ i, a ≤ M.mass (S.live n ω l i)) (i : Label n) :
    familyRecord S n j i ω (rankMark M a) = 0 := by
  have he (l) (hl : l ≤ j) (u) : rankMark M a (S.live n ω l u) = 0 :=
    ite_eq_right (h l hl u).not_gt
  rw [familyRecord_eq_live_add_deleted,familyLive]
  have hd (l) (hl : l ∈ Finset.range j) : rankMark M a (S.deleted n ω (l+1)) = 0 :=
    he l (Finset.mem_range.mp hl).le (victimLabel S n l ω)
  rw [Finset.sum_eq_zero (s := Finset.range j) (fun l hl => by rw [hd l hl,mul_zero])]
  simp [he j le_rfl]

private theorem delayed_records (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n j k : ℕ), j ≤ k → ∀ {a ε : ℝ}, 0 < a → a ≤ r 1 → 0 < ε →
      (runLaw M.toSamplerData n).real {ω | ∃ l ≤ k,
        ε ≤ (RefreshSchedule.gaussian M).recordMean n ω l (rankMark M a)} ≤
      (population n + j*C)*a + C*a*exp (((k:ℝ)-j)/(n+1))/ε := by
  obtain ⟨B,hB,hb⟩ := gaussian_peak_visit_bound M
  obtain ⟨D,hD,hd⟩ := gaussian_family_immigrant_fraction M
  let C := max B D
  refine ⟨C,hB.trans (le_max_left ..),?_⟩
  intro n j k hj a ε ha ha' hε
  let S := RefreshSchedule.gaussian M
  let g := rankMark M a
  have hN : 0 < population n := by unfold population; positivity
  have hq : 1 ≤ -log a := by
    have h := Real.log_le_log ha ha'
    rw [r,log_exp] at h
    linarith
  have he := hb _ hq n j
  rw [show r (-log a) = a by rw [r,neg_neg,exp_log ha]] at he
  have hu := hd n j k hj (show a ∈ Icc (0:ℝ) 1 from
    ⟨ha.le,ha'.trans (exp_le_one_iff.mpr (by norm_num))⟩) hε
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add he hu).trans ?_))
  · rintro ω ⟨l,hl,hw⟩
    by_cases hh : ∃ m ≤ j, ∃ i, M.mass (live M.toSamplerData n ω m i) < a
    · exact Or.inl hh
    push Not at hh
    have hz := unvisited_record S (a := a) (j := j) ω (fun m hm i => by
      rw [show S.live n ω m = _ from RefreshSchedule.gaussian_live M n ω m]
      exact hh m hm i)
    right
    change population n * ε ≤ ∑ i, if familyRecord S n j i ω (rankMark M a) = 0
      then familyRecord S n k i ω (rankMark M a) else 0
    simp only [hz,ite_true]
    change ε ≤ S.recordMean n ω l g at hw
    rw [← sum_familyRecord,le_div_iff₀' hN] at hw
    exact hw.trans (Finset.sum_le_sum fun i _ =>
      Founder.record_mono S (rankMark_nonneg M a) n i ω hl)
  · exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) _) ha.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) ha.le) (exp_pos _).le) hε.le)

private theorem rare_split (n k : ℕ) (hε : ε ≤ 1) (he : 1 ≤ population n * ε) :
    let L := max 0 ((k:ℝ) / population n - log (population n * ε))
    ∃ j ≤ k, (j:ℝ) ≤ population n * (L+2) ∧
      exp (((k:ℝ)-j)/(n+1)) ≤ population n * ε := by
  intro L
  let u := log (population n * ε)
  let m := ⌈population n * (L+1)⌉₊
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hN
  have hL : 0 ≤ L := le_max_left ..
  have h1 : (m:ℝ) ≤ population n * (L+2) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ population n * (L+1))
    unfold m
    linarith
  refine ⟨min k m,min_le_left ..,(Nat.cast_le.mpr (min_le_right k m)).trans h1,?_⟩
  rcases le_total k m with hk|hk
  · simpa only [min_eq_left hk,sub_self,zero_div,exp_zero] using he
  rw [min_eq_right hk,← Real.le_log_iff_exp_le (zero_lt_one.trans_le he),
    div_le_iff₀ (by positivity)]
  have hk' : (k:ℝ) ≤ population n * (L + u) := by
    rw [← div_le_iff₀' hp,← sub_le_iff_le_add]
    exact le_max_right ..
  have hu : u ≤ population n := (log_le_sub_one_of_pos (zero_lt_one.trans_le he)).trans
    ((sub_le_self _ zero_le_one).trans (mul_le_of_le_one_right hp.le hε))
  have hm : population n * (L+1) ≤ (m:ℝ) := Nat.le_ceil _
  change _ ≤ u * _
  unfold population at hk' hu hm
  linarith only [hk',hu,hm]

/-- An arbitrary deterministic event, a strict cut of mass at most
exp(−1), and an arbitrary positive target fraction at most one.
The historical count includes the initial labels. -/
theorem gaussian_rare_records (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n k : ℕ) {a ε : ℝ}, a ∈ Icc (0:ℝ) (r 1) → ε ∈ Ioc (0:ℝ) 1 →
      (runLaw M.toSamplerData n).real {ω | ∃ l ≤ k,
        ε ≤ (RefreshSchedule.gaussian M).recordMean n ω l (rankMark M a)} ≤
      D * (population n * a * (1 + max 0 ((k:ℝ) / population n - log (population n * ε)))) := by
  obtain ⟨C,hC,h⟩ := delayed_records M
  obtain ⟨B,hB,hb⟩ := gaussian_peak_visit_bound M
  refine ⟨1+3*C+B,by positivity,?_⟩
  intro n k a ε ha hε
  let S := RefreshSchedule.gaussian M
  let L := max 0 ((k:ℝ) / population n - log (population n * ε))
  have hL : 0 ≤ L := le_max_left ..
  have hN : 0 < population n := by unfold population; positivity
  have he := hε.1
  have hn := ha.1
  let F := {ω | ∃ l ≤ k, ε ≤ S.recordMean n ω l (rankMark M a)}
  have hf (ω) (hw : ω ∈ F) : ∃ m ≤ k, ∃ i, M.mass (live M.toSamplerData n ω m i) < a := by
    obtain ⟨l,hl,hω⟩ := hw
    by_contra! hh
    have hz := unvisited_record S (a := a) (j := l) ω (fun m hm i => by
      rw [show S.live n ω m = _ from RefreshSchedule.gaussian_live M n ω m]
      exact hh m (hm.trans hl) i)
    rw [← sum_familyRecord,Finset.sum_eq_zero (fun i _ => hz i),zero_div] at hω
    exact he.not_ge hω
  rcases hn.eq_or_lt with ha0|ha0
  · subst a
    have hz : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ω hw
      obtain ⟨_,_,_,hh⟩ := hf ω hw
      exact ENNReal.toReal_nonneg.not_gt hh
    change (runLaw M.toSamplerData n).real F ≤ _
    simp [hz]
  rcases le_total 1 (population n*ε) with h1|h1
  · obtain ⟨j,hj,hj',hu⟩ := rare_split n k hε.2 h1
    refine (h n j k hj ha0 ha.2 he).trans ?_
    have hh : C*a*exp (((k:ℝ)-j)/(n+1))/ε ≤ C*a*population n :=
      (div_le_iff₀ he).mpr ((mul_le_mul_of_nonneg_left hu
        (mul_nonneg hC hn)).trans_eq (mul_assoc ..).symm)
    apply (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_right hj' hC) _) hn) hh).trans
    change _ ≤ (1+3*C+B)*(population n*a*(1+L))
    have ht : 0 ≤ B * (population n*a*(1+L)) := by positivity
    linarith only [ht,show 0 ≤ population n*a*L by positivity,
      show 0 ≤ C*population n*a*L by positivity]
  · have hq : 1 ≤ -log a := by
      have h' := Real.log_le_log ha0 ha.2
      rw [r,log_exp] at h'
      linarith
    have hv := hb _ hq n k
    rw [show r (-log a) = a by rw [r,neg_neg,exp_log ha0]] at hv
    refine (measureReal_mono hf).trans (hv.trans ?_)
    have hk : (k:ℝ) ≤ population n * L := by
      rw [← div_le_iff₀' hN]
      refine le_trans ?_ (le_max_right (0:ℝ) ((k:ℝ) / population n - log (population n * ε)))
      linarith only [log_nonpos (mul_nonneg hN.le he.le) h1]
    change _ ≤ (1+3*C+B)*(population n*a*(1+L))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hB) hn,
      show 0 ≤ 3*C*(population n*a*(1+L)) by positivity,
      show 0 ≤ population n*a*L by positivity,show 0 ≤ B*population n*a by positivity]

end ParticleReview.Shrinking
