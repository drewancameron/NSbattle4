module

public import CutoffDynamics
public import InitialCutoff
public import ParticleObservableLLN

/-! # Initial spacings and the actual cutoff processes (G2T.17–18) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace NestedSampling
variable {d : ℕ}

/-- Largest spacing with both 0 and 1 adjoined, expressed via empty open intervals
so no sorting or tie convention is needed. -/
def initialSpacing (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  sSup {r : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ y ≤ 1 ∧ x ≤ y ∧
    (∀ i, M.mass (ω.1 i) ∉ Ioo x y) ∧ r = y - x}

/-- An original label below the revealed threshold has survived every deletion. -/
theorem live_eq_initial_of_mass_lt_revealed (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (i : Label n)
    (hi : M.mass (ω.1 i) < revealedMass M n ω k) :
    live M.toSamplerData n ω k i = ω.1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (hi.trans_le (antitone_revealedMass M n ω (Nat.le_succ k)))
    have hne : i ≠ victim M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 := by
      intro he
      have heq : live M.toSamplerData n ω k i = deleted M.toSamplerData n ω (k+1) := by
        rw [he]
        rfl
      rw [← h, heq] at hi
      exact (lt_irrefl _) hi
    simp only [live, Function.update_of_ne hne, h]

/-- G2T.17 simultaneously covers the initial gap to 1 and every subsequent
drop between adjacent live maxima, on every run. -/
theorem revealed_sub_current_le_initialSpacing (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    revealedMass M n ω k - currentMass M n ω k ∈ Icc 0 (initialSpacing M n ω) := by
  have hle : currentMass M n ω k ≤ revealedMass M n ω k := by
    rw [← ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]
    exact antitone_revealedMass M n ω (Nat.le_succ k)
  refine ⟨sub_nonneg.mpr hle, le_csSup ⟨1, ?_⟩
    ⟨_, _, measureReal_nonneg.trans (mass_live_le_currentMass M n ω k 0),
      antitone_revealedMass M n ω (Nat.zero_le k), hle, ?_, rfl⟩⟩
  · rintro _ ⟨x, y, hx, hy, -, -, rfl⟩
    exact (sub_le_self y hx).trans hy
  · intro i hi
    have h := mass_live_le_currentMass M n ω k i
    rw [live_eq_initial_of_mass_lt_revealed M n ω k i hi.2] at h
    exact hi.1.not_ge h

/-- Exact one-cell shift of the completed processes, including the first grid point. -/
theorem revealedMass_completed_shift (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) : revealedMass M n ω (completed n t) =
      if t < 1 / population n then 1 else currentMass M n ω (completed n (t - 1 / population n)) := by
  have hp : 0 < population n := by unfold population; positivity
  split
  · rename_i h
    rw [completed, Nat.floor_eq_zero.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp h)]
    rfl
  · rename_i h
    have ht := mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_gt h))
    have he : completed n t = completed n (t - 1 / population n) + 1 := by
      unfold completed
      rw [← Nat.floor_add_one ht, mul_sub, mul_one_div, div_self hp.ne', sub_add_cancel]
    rw [he, ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]

/-- A gap of length a immediately below one specified initial label. -/
private def belowLabel (M : Model d) (n : ℕ) (a : ℝ) (i : Label n) :
    Set (Noise M.toSamplerData n) :=
  {ω | a < M.mass (ω.1 i) ∧ ∀ j : Fin (n+1),
    M.mass (ω.1 (i.succAbove j)) ∉ Ioo (M.mass (ω.1 i) - a) (M.mass (ω.1 i))}

/-- Split off the selected initial label. Conditional on its mass u > a, the
other N-1 labels miss (u-a,u) with probability (1-a)^(N-1). -/
private theorem belowLabel_prob (M : Model d) (n : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1)
    (i : Label n) :
    (runLaw M.toSamplerData n).real (belowLabel M n a i) = (1 - a) ^ (n+2) := by
  let S : Set (Point d × (Fin (n+1) → Point d)) :=
    {p | a < M.mass p.1 ∧ ∀ j, M.mass (p.2 j) ∉ Ioo (M.mass p.1 - a) (M.mass p.1)}
  have hS : MeasurableSet S := by
    have h : Measurable (fun p : Point d × (Fin (n+1) → Point d) => M.mass p.1) :=
      M.measurable_mass.comp measurable_fst
    change MeasurableSet ({p : Point d × (Fin (n+1) → Point d) | a < M.mass p.1} ∩
      {p | ∀ j, M.mass (p.2 j) ∉ Ioo (M.mass p.1 - a) (M.mass p.1)})
    refine (measurableSet_lt measurable_const h).inter ?_
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hj : Measurable (fun p : Point d × (Fin (n+1) → Point d) => M.mass (p.2 j)) :=
      M.measurable_mass.comp ((measurable_pi_apply j).comp measurable_snd)
    exact ((measurableSet_lt (h.sub_const a) hj).inter (measurableSet_lt hj h)).compl
  have hp : MeasurePreserving (fun ω : Noise M.toSamplerData n =>
      MeasurableEquiv.piFinSuccAbove (fun _ => Point d) i ω.1)
      (runLaw M.toSamplerData n)
      (M.prior.prod (Measure.pi fun _ : Fin (n+1) => M.prior)) := by
    unfold runLaw
    exact (measurePreserving_piFinSuccAbove (fun _ => M.prior) i).comp measurePreserving_fst
  have he : runLaw M.toSamplerData n (belowLabel M n a i) =
      (M.prior.prod (Measure.pi fun _ : Fin (n+1) => M.prior)) S :=
    hp.measure_preimage hS.nullMeasurableSet
  let A := M.mass ⁻¹' Ioi a
  have hA : MeasurableSet A := M.measurable_mass measurableSet_Ioi
  have hAprob : M.prior A = ENNReal.ofReal (1-a) := by
    unfold A
    rw [← Measure.map_apply M.measurable_mass measurableSet_Ioi, M.map_mass,
      Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioo, max_eq_left ha.1, Real.volume_Ioo]
  rw [measureReal_def, he, Measure.prod_apply hS]
  have hf (x : Point d) : (Measure.pi fun _ : Fin (n+1) => M.prior) (Prod.mk x ⁻¹' S) =
      A.indicator (fun _ => ENNReal.ofReal (1-a) ^ (n+1)) x := by
    by_cases hx : a < M.mass x
    · rw [indicator_of_mem (show x ∈ A from hx)]
      let B := M.mass ⁻¹' Ioo (M.mass x - a) (M.mass x)
      have hB : M.prior B = ENNReal.ofReal a := by
        unfold B
        rw [← Measure.map_apply M.measurable_mass measurableSet_Ioo, M.map_mass,
          Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo (sub_nonneg.mpr hx.le) (M.mass_lt_one x).le),
          Real.volume_Ioo, sub_sub_cancel]
      have hpre : Prod.mk x ⁻¹' S = univ.pi (fun _ : Fin (n+1) => Bᶜ) := by
        ext y
        simp [S, hx, Set.mem_pi, B]
      rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        measure_compl (M.measurable_mass measurableSet_Ioo) (measure_ne_top _ _),
        hB, measure_univ, ENNReal.ofReal_sub _ ha.1, ENNReal.ofReal_one]
    · rw [indicator_of_notMem (show x ∉ A from hx)]
      simp [S, hx, Set.preimage]
  simp_rw [hf]
  rw [lintegral_indicator_const hA, hAprob, ← pow_succ, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

/-- G2T.18, with both extreme spacings included. An empty interval either
extends to 1 or extends up to its first original label on the right. -/
theorem initialSpacing_tail (M : Model d) (n : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | a < initialSpacing M n ω} ≤
      (population n + 1) * (1-a) ^ (n+2) := by
  classical
  let E : Set (Noise M.toSamplerData n) := {ω | currentMass M n ω 0 < 1-a}
  have hsub : {ω | a < initialSpacing M n ω} ⊆ E ∪ ⋃ i, belowLabel M n a i := by
    intro ω hω
    by_contra h
    change a < initialSpacing M n ω at hω
    apply hω.not_ge
    unfold initialSpacing
    apply csSup_le
    · exact ⟨0, 0, 0, le_rfl, zero_le_one, le_rfl, by simp, by simp⟩
    rintro _ ⟨x, y, hx, hy, -, hgap, rfl⟩
    by_contra! hwide
    apply h
    let s := Finset.univ.filter (fun i : Label n => y ≤ M.mass (ω.1 i))
    by_cases hs : s.Nonempty
    · right
      obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i => M.mass (ω.1 i)) hs
      have hi' := (Finset.mem_filter.mp hi).2
      refine mem_iUnion.mpr ⟨i, by linarith, ?_⟩
      intro j hj
      have hlt : M.mass (ω.1 (i.succAbove j)) < y :=
        lt_of_not_ge fun hge => hj.2.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
      exact hgap _ ⟨lt_trans (by linarith : x < M.mass (ω.1 i) - a) hj.1, hlt⟩
    · left
      change currentMass M n ω 0 < 1-a
      rw [currentMass, Finset.sup'_lt_iff]
      intro i _
      have hlt : M.mass (ω.1 i) < y :=
        lt_of_not_ge fun hge => hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
      have hle := le_of_not_gt fun hgt => hgap i ⟨hgt, hlt⟩
      change M.mass (ω.1 i) < 1-a
      linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add le_rfl (measureReal_iUnion_fintype_le _)).trans ?_))
  have hE : (runLaw M.toSamplerData n).real E = (1-a) ^ (n+2) :=
    runLaw_real_currentMass_zero_lt M n ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
  simp only [hE, belowLabel_prob M n ha, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, population, Nat.cast_add, Nat.cast_ofNat]
  exact le_of_eq (by ring)

/-- G2T.18 at fluctuation scale under the actual row laws. -/
theorem initialSpacing_root_tendsto (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ Real.sqrt (population n) * initialSpacing M n ω}) atTop (𝓝 0) := by
  let s (n : ℕ) := Real.sqrt (population n)
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  have hlim : Tendsto (fun n => 2 * (s n ^ 2 * Real.exp (-b * s n))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hs
    simpa [Function.comp_def, Real.rpow_two] using h.const_mul (2 : ℝ)
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hs.eventually (eventually_ge_atTop b)] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hs' : 0 < s n := hb.trans_le hn
  have hs2 : s n ^ 2 = population n := Real.sq_sqrt hN.le
  have ha : b / s n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hs').mpr hn⟩
  have hsub : {ω | ε ≤ Real.sqrt (population n) * initialSpacing M n ω} ⊆
      {ω | b / s n < initialSpacing M n ω} := by
    intro ω hω
    exact (div_lt_iff₀' hs').mpr ((half_lt_self hε).trans_le hω)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (μ := runLaw M.toSamplerData n)]
  apply ENNReal.ofReal_le_ofReal
  refine (initialSpacing_tail M n ha).trans ?_
  have hpow : (1-b / s n)^(n+2) ≤ Real.exp (-b * s n) := by
    have he : 1-b / s n ≤ Real.exp (-(b / s n)) := by
      linarith [Real.add_one_le_exp (-(b / s n))]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr ha.2) he (n+2)).trans_eq ?_
    rw [← Real.exp_nat_mul, show ((n+2 : ℕ) : ℝ) = population n by simp [population],
      ← hs2]
    congr 1
    field_simp
  rw [← mul_assoc]
  have hcoef : population n + 1 ≤ 2 * s n ^ 2 := by
    rw [hs2]
    unfold population
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact mul_le_mul hcoef hpow (pow_nonneg (sub_nonneg.mpr ha.2) _) (by positivity)

/-- G2T.17–18 for physical time. The same estimate works over all horizons
at once, including the initial interval before any event. -/
theorem current_revealed_root_uniform (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ℝ, 0 ≤ t ∧
      ε ≤ Real.sqrt (population n) *
        |currentMass M n ω (completed n t) - revealedMass M n ω (completed n t)|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (initialSpacing_root_tendsto M hε) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t, -, ht⟩
  have h := revealed_sub_current_le_initialSpacing M n ω (completed n t)
  rw [abs_sub_comm, abs_of_nonneg h.1] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _))


/-- G2T following (18). On any fixed horizon, localize with the actual cutoff
LLN at half the deterministic floor. No logarithmic moment bound is needed. -/
theorem current_revealed_clock_root_uniform (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ Real.sqrt (population n) *
        |(-Real.log (currentMass M n ω (completed n t))) -
          (-Real.log (revealedMass M n ω (completed n t)))|})
      atTop (𝓝 0) := by
  let b := r H / 2
  have hb : 0 < b := half_pos (Real.exp_pos _)
  let A (n : ℕ) : Set (Noise M.toSamplerData n) := {ω | ∃ t : ClockInterval H,
    b ≤ |r t - currentMass M n ω (completed n t)|}
  have hA : Tendsto (fun n => runLaw M.toSamplerData n (A n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (particleObservableLLN M hH 0 hb) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    rintro ω ⟨t, ht⟩
    exact ⟨t, Or.inl ht⟩
  have hlim := hA.add (initialSpacing_root_tendsto M (mul_pos hε hb))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) ?_
  intro n
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro ω ⟨t, ht⟩
  by_cases he : ω ∈ A n
  · exact Or.inl he
  right
  let x := currentMass M n ω (completed n t)
  let y := revealedMass M n ω (completed n t)
  have hfloor : r t - x < b := lt_of_le_of_lt (le_abs_self _)
    (lt_of_not_ge fun h => he ⟨t, h⟩)
  have hbx : b ≤ x := by
    have hr : r H ≤ r t := Real.exp_le_exp.mpr (neg_le_neg t.2.2)
    unfold b at *
    linarith
  have hx : 0 < x := hb.trans_le hbx
  have hgap : y-x ∈ Icc 0 (initialSpacing M n ω) :=
    revealed_sub_current_le_initialSpacing M n ω _
  have hxy := sub_nonneg.mp hgap.1
  have hy := hx.trans_le hxy
  have hlog : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxy)
  have hprod : (Real.log y - Real.log x) * x ≤ y - x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h hx.le
    rwa [sub_mul (y / x), div_mul_cancel₀ _ hx.ne', one_mul] at h'
  change ε ≤ Real.sqrt (population n) * |(-Real.log x) - (-Real.log y)| at ht
  rw [neg_sub_neg, abs_of_nonneg hlog] at ht
  refine (mul_le_mul_of_nonneg_right ht hb.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hbx hlog).trans (hprod.trans hgap.2)) (Real.sqrt_nonneg _)


/-- The spacing is measurable already on the primitive row sigma field.
Rational subintervals suffice to witness every strict positive tail. -/
theorem measurable_initialSpacing (M : Model d) (n : ℕ) :
    Measurable (initialSpacing M n) := by
  refine measurable_of_Ioi fun a => ?_
  let B (p q : ℚ) : Set (Noise M.toSamplerData n) :=
    {ω | (0 ≤ (p : ℝ) ∧ (q : ℝ) ≤ 1 ∧ (p : ℝ) ≤ q ∧ a < (q : ℝ) - p) ∧
      ∀ i, M.mass (ω.1 i) ∉ Ioo (p : ℝ) q}
  have he : initialSpacing M n ⁻¹' Ioi a = ⋃ p : ℚ, ⋃ q : ℚ, B p q := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_iUnion]
    constructor
    · intro ha
      by_cases hneg : a < 0
      · exact ⟨0, 0, by simp [B, hneg]; exact fun _ h => h.le⟩
      by_contra h
      apply ha.not_ge
      unfold initialSpacing
      refine csSup_le ⟨0, 0, 0, le_rfl, zero_le_one, le_rfl, by simp, by simp⟩ ?_
      rintro _ ⟨x, y, hx, hy, -, hgap, rfl⟩
      by_contra! hwide
      obtain ⟨p, hxp, hp⟩ := exists_rat_btwn (show x < y-a by linarith)
      obtain ⟨q, hpq, hqy⟩ := exists_rat_btwn (show (p : ℝ) + a < y by linarith)
      apply h
      refine ⟨p, q, ⟨hx.trans hxp.le, hqy.le.trans hy, by linarith, by linarith⟩, ?_⟩
      exact fun i hi => hgap i (Ioo_subset_Ioo hxp.le hqy.le hi)
    · rintro ⟨p, q, ⟨hp, hq, hpq, ha⟩, hgap⟩
      refine ha.trans_le (le_csSup (s := {r : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ y ≤ 1 ∧ x ≤ y ∧
        (∀ i, M.mass (ω.1 i) ∉ Ioo x y) ∧ r = y - x}) ⟨1, ?_⟩
        ⟨p, q, hp, hq, hpq, hgap, rfl⟩)
      rintro _ ⟨x, y, hx, hy, -, -, rfl⟩
      exact (sub_le_self _ hx).trans hy
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  apply MeasurableSet.iUnion
  intro q
  unfold B
  rw [ofPred_and, ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => ?_)
  exact ((M.measurable_mass.comp ((measurable_pi_apply i).comp measurable_fst))
    measurableSet_Ioo).compl


private theorem completed_sub_polygon_le {n : ℕ} {H t C : ℝ} (ht : t ∈ Icc 0 H)
    (f : ℕ → ℝ) (hf : Antitone f) (hstep : ∀ k, f k - f (k+1) ≤ C) :
    |f (completed n t) -
      polygon H (n+2) (fun s (_ : Unit) => f (completed n s)) t ()| ≤ C := by
  by_cases hlast : H = 0 ∨ t = H
  · simp only [polygon, ite_eq_left hlast, sub_self, abs_zero]
    exact (sub_nonneg.mpr (hf (Nat.le_succ 0))).trans (hstep 0)
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  let k := completed n t
  let a : ℝ := k / N
  let b : ℝ := min H (((k : ℝ) + 1) / N)
  have hat : a ≤ t := (div_le_iff₀ hN).mpr (by
    simpa [k, completed, N, mul_comm] using Nat.floor_le (mul_nonneg hN.le ht.1))
  have htb : t < b := lt_min (lt_of_le_of_ne ht.2 (fun h => hlast (Or.inr h)))
    ((lt_div_iff₀ hN).mpr (by simpa [k, completed, N, mul_comm] using Nat.lt_floor_add_one (N*t)))
  let θ := (t-a) / (b-a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr (hat.trans htb.le))
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr (hat.trans_lt htb))).mpr (by linarith)
  have ha : completed n a = k := by
    change ⌊N * (k / N)⌋₊ = _
    rw [mul_div_cancel₀ _ hN.ne', Nat.floor_natCast]
  have hb : completed n b ≤ k+1 := by
    refine (Nat.floor_mono (mul_le_mul_of_nonneg_left (min_le_right H ((k+1 : ℝ) / N)) hN.le)).trans ?_
    rw [mul_div_cancel₀ _ hN.ne', ← Nat.cast_succ, Nat.floor_natCast]
  have hgap : 0 ≤ f k - f (completed n b) :=
    sub_nonneg.mpr (hf (Nat.floor_mono (mul_le_mul_of_nonneg_left htb.le hN.le)))
  simp only [polygon, ite_eq_right hlast, show ((n+2 : ℕ) : ℝ) = N by simp [N, population]]
  change |f k - ((1-θ) * f (completed n a) + θ * f (completed n b))| ≤ C
  rw [ha, show f k - ((1-θ) * f k + θ * f (completed n b)) =
    θ * (f k - f (completed n b)) by ring, abs_of_nonneg (mul_nonneg hθ0 hgap)]
  exact (mul_le_of_le_one_left hgap hθ1).trans
    ((sub_le_sub_left (hf hb) _).trans (hstep k))

/-- G2T following (18). Both completed cutoffs agree at root-N scale with
their actual polygon interpolants, including a shortened final cell. -/
theorem cutoff_polygon_root_uniform (M : Model d) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      let gap := fun f : ℕ → ℝ => Real.sqrt (population n) *
        |f (completed n t) - polygon H (n+2) (fun s (_ : Unit) => f (completed n s)) t ()|
      ε ≤ gap (currentMass M n ω) ∨ ε ≤ gap (revealedMass M n ω)})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (initialSpacing_root_tendsto M hε) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t, ht | ht⟩
  · refine ht.trans (mul_le_mul_of_nonneg_left
      (completed_sub_polygon_le t.2 _ (antitone_currentMass M n ω) ?_) (Real.sqrt_nonneg _))
    intro k
    have h := (revealed_sub_current_le_initialSpacing M n ω (k+1)).2
    rwa [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt] at h
  · refine ht.trans (mul_le_mul_of_nonneg_left
      (completed_sub_polygon_le t.2 _ (antitone_revealedMass M n ω) ?_) (Real.sqrt_nonneg _))
    intro k
    rw [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]
    exact (revealed_sub_current_le_initialSpacing M n ω k).2

end NestedSampling
