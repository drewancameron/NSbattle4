module

public import ParticleOccupancyReciprocalCount
public import ParticleOccupancyScale
public import ParticleLateFamilyImmigrant

/-! # Late entry into a strict cut below the population mesh

An empty strict cut at time R has no earlier records from any founder.
The immigrant estimate then bounds all later arrivals, including their
descendants. Up to the comparison time for the first physical hit, at
most log N plus a fixed amount of time remains for copying. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n j k : ℕ} {a ε : ℝ}

private theorem empty_records {ω : Noise M.toSamplerData n}
    (h : strictCount M a n ω j = 0) (i : Label n) :
    familyRecord (.gaussian M) n j i ω (rankMark M a) = 0 := by
  let S := RefreshSchedule.gaussian M
  have hN : 0 < population n := by unfold population; positivity
  have hq : a ≤ S.currentMass n ω j := by
    rw [show S.currentMass n ω j = _ from RefreshSchedule.gaussian_currentMass M n ω j]
    exact le_of_not_gt fun h' => hN.ne (h.symm.trans (strictCount_full h'))
  have hr := (Small.before_cut hq (g := rankMark M a)
    (fun _ hx => ite_eq_right hx.not_gt)).2
  rw [← sum_familyRecord,show S.liveMean n ω j (rankMark M a) =
    strictCount M a n ω j / population n by
    rw [show S.liveMean n ω j _ = _ from RefreshSchedule.gaussian_liveMean M n ω j _]; rfl,
    h,zero_div,div_eq_zero_iff] at hr
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Founder.record_nonneg S (rankMark_nonneg M a) n j u ω)).mp
      (hr.resolve_right hN.ne') i (Finset.mem_univ _)

/-- For an initially empty cut at deterministic index j, a single bound
controls every later live count through deterministic index k. -/
theorem fine_immigrant (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n j k : ℕ), j ≤ k → ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      ∀ {ε : ℝ}, 0 < ε →
      (runLaw M.toSamplerData n).real {ω | strictCount M a n ω j = 0 ∧
        ε ≤ strictCount M a n ω k / population n} ≤
      D*a*exp (((k:ℝ)-j)/(n+1)) / ε := by
  obtain ⟨D,hD,h⟩ := gaussian_family_immigrant_fraction M
  refine ⟨D,hD,?_⟩
  intro n j k hjk a ha ε he
  refine (measureReal_mono ?_).trans (h n j k hjk ha he)
  rintro ω ⟨hz,hω⟩
  have hN : 0 < population n := by unfold population; positivity
  simp only [mem_ofPred_eq,empty_records hz,ite_true]
  rw [← le_div_iff₀' hN,sum_familyRecord,RefreshSchedule.recordMean_eq_liveMean_add_deleted,
    RefreshSchedule.gaussian_liveMean]
  exact hω.trans (le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) hN.le))

private theorem late_growth (n : ℕ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    let j := completed n R
    let k := completed n (R + log (population n) + B)
    j ≤ k ∧ exp (((k:ℝ)-j)/(n+1)) ≤ population n * exp (2+2*B) := by
  intro j k
  have hp : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn := zero_lt_one.trans_le hp
  have hl := log_nonneg hp
  have hj : population n * R < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : (k:ℝ) ≤ population n * (R + log (population n) + B) := Nat.floor_le (by positivity)
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left
    (show R ≤ R + log (population n) + B by linarith only [hl,hB]) hn.le),?_⟩
  conv_rhs => lhs; rw [← exp_log hn]
  rw [← exp_add,exp_le_exp,div_le_iff₀ (by positivity)]
  have ht := log_le_sub_one_of_pos hn
  unfold population at hj hk ht ⊢
  linarith only [hj,hk,ht,Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hB]

/-- The failure bound is uniform over all sufficiently small positive
tolerances and all scaled cuts of rank at most one. -/
theorem fine_late_bound (M : Model d) :
    ∃ B η : ℝ, 0 ≤ B ∧ 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ {ρ a ε : ℝ}, ρ ∈ Ioo (0:ℝ) η → 0 ≤ a → a ≤ population n * occupancyScale n ρ → 0 < ε →
      let R := occupancyScale n ρ
      let u := a / (population n * R)
      (runLaw M.toSamplerData n).real {ω | strictCount M u n ω (completed n R) = 0 ∧
        ε ≤ strictCount M u n ω (stopIndex M.toSamplerData n ω ρ) / population n} ≤
          C / sqrt (population n)^p + B * a / (ε * R) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨D,hD,himm⟩ := fine_immigrant M
  obtain ⟨η,hη,h⟩ := uniform_bound S (RefreshSchedule.gaussian_reversible M) one_pos
  let B := |log M.evidence|
  have hB : 0 ≤ B := abs_nonneg _
  refine ⟨D * exp (2+2*B),η,by positivity,hη,fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with n hn
  intro ρ a ε hρ ha hau he R u
  let j := completed n R
  let k := completed n (R + log (population n) + B)
  have hN : 0 < population n := by unfold population; positivity
  have hR : 0 < R := occupancyScale_pos n ρ
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha (mul_pos hN hR).le,(div_le_one (mul_pos hN hR)).mpr hau⟩
  obtain ⟨hjk,hk⟩ := late_growth n hR.le hB
  have hupper : D*u*exp (((k:ℝ)-j)/(n+1))/ε ≤ D * exp (2+2*B) * a / (ε*R) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk
      (mul_nonneg hD hu.1)) he.le).trans_eq ?_
    unfold u
    field_simp
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add hn ((himm n j k hjk hu he).trans hupper)))
  rintro ω ⟨hz,hω⟩
  by_cases hstop : stopIndex M.toSamplerData n ω ρ ≤ k
  · exact Or.inr ⟨hz,hω.trans (div_le_div_of_nonneg_right (strictCount_mono M u n ω hstop) hN.le)⟩
  refine Or.inl ⟨ρ,hρ.1,hρ.2,Or.inr (Or.inl ?_)⟩
  rw [show S.stopIndex n ω ρ = _ from RefreshSchedule.gaussian_stopIndex M n ω ρ]
  have htime : R + log (population n) + B <
      (stopIndex M.toSamplerData n ω ρ:ℝ) / population n :=
    lt_of_not_ge fun hle => hstop (Nat.le_floor ((div_le_iff₀' hN).mp hle))
  have hs : 1 + (-log ρ - log (population n)) ≤ R := by
    unfold R
    rw [occupancyScale_log n hρ.1,one_div,log_inv]
    exact add_le_add le_rfl (le_max_right ..)
  refine le_trans ?_ (le_abs_self _)
  unfold B at htime
  linarith only [hs,htime,neg_le_abs (log M.evidence)]

theorem fine_late (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      strictCount M (a / (population n * occupancyScale n (δ n))) n ω
        (completed n (occupancyScale n (δ n))) = 0 ∧
      ε ≤ strictCount M (a / (population n * occupancyScale n (δ n))) n ω
        (stopIndex M.toSamplerData n ω (δ n)) / population n}) atTop (𝓝 0) := by
  obtain ⟨B,η,_,hη,h⟩ := fine_late_bound M
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hh := ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C).add
    (((occupancyScale_tendsto hδ hr).const_mul_atTop he).const_div_atTop (B*a))
  rw [add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hh
  filter_upwards [hc,(mesh_tolerance_zero hr).eventually_lt_const hη,hN.eventually_ge_atTop a]
    with n hn hs hu
  simpa only [pow_one,Function.comp_apply] using
    hn ⟨hδ n,hs⟩ ha.le (hu.trans (population_le_occupancyNorm n _)) he

end ParticleReview.Shrinking
