module

public import ParticleTimeTravelMotionRecord
public import ParticleTimeTravelMotionTest
public import ParticleRareHistory

/-! # Visits to a target with small direct acceptance at the start

Estimate (4) follows directly from the minimum of the bounded tests
for all possible starting parents and a sum over birth records. No
choice of the future ancestry or future deletion cuts is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

set_option maxHeartbeats 600000 in
/-- The target can depend on the completed history at event j. The
small direct acceptance hypothesis only concerns sites that can supply
the next parent for some order and seed code. -/
theorem time_motion_visit :
    ∃ C c b : ℝ, 0 < C ∧ 0 < c ∧ 0 < b ∧
    ∀ (R η : ℝ), 0 ≤ R → 0 ≤ η → ∀ (n j k : ℕ) (B : Noise M.toSamplerData n → Set (Point d)),
    MeasurableSet[(completedFiltration M.toSamplerData n j).prod inferInstance]
      {p : Noise M.toSamplerData n × Point d | p.2 ∈ B p.1} →
    ∀ (A : Set (Noise M.toSamplerData n)), MeasurableSet[completedFiltration M.toSamplerData n j] A →
    (∀ ω ∈ A, ∀ (o : OrderCode n) (a : Fin (n+1)),
      let X := live M.toSamplerData n ω j
      let r := X ((victim M.toSamplerData X o).succAbove a)
      r ∉ B ω ∧ timeTravelAccept M r (B ω) ≤ η) →
    (runLaw M.toSamplerData n).real (A ∩ {ω | ∃ i < k, birth M.toSamplerData n ω (j+i+1) ∈ B ω}) ≤
      2 * population n * exp (C * k / population n) *
        (exp (-R) + c * exp (b * R^2) * η) * (runLaw M.toSamplerData n).real A := by
  obtain ⟨c,b,hc,hb,hn⟩ := time_motion_near M
  have hc' := zero_lt_one.trans_le (timeMotionFactor_ge_one M)
  refine ⟨2 * timeMotionFactor M ^ M.T,c,b,by positivity,hc,hb,?_⟩
  intro R η hR hη n j k B hB A hA he
  let D := M.toSamplerData
  let X := fun ω => live D n ω j
  let r := fun ω (i : OrderCode n × Fin (n+1)) => X ω ((victim D (X ω) i.1).succAbove i.2)
  let q := exp (-R) + c * exp (b * R^2) * η
  let f := fun ω => timeMotionTest M (B ω) q (r ω)
  have hq : exp (-R) ≤ q := le_add_of_nonneg_right (by positivity)
  have hp := (exp_pos _).le.trans hq
  have hr (i) : Measurable[completedFiltration D n j] (fun ω => r ω i) := by
    have hx := Rare.live_completed D n j
    have hv := (measurable_victim D n).comp (hx.prodMk (measurable_const (a := i.1)))
    have ha := (measurable_of_countable (fun v : Label n => v.succAbove i.2)).comp hv
    exact (measurable_from_prod_countable_left (f := fun p : (Label n → Point d) × Label n =>
      p.1 p.2) measurable_pi_apply).comp (hx.prodMk ha)
  have hf : Measurable[(completedFiltration D n j).prod inferInstance]
      (fun p : Noise D n × Point d => f p.1 p.2) := by
    let : MeasurableSpace (Noise D n) := completedFiltration D n j
    exact measurable_timeMotionTest M (Ω := Noise D n × Point d)
      (ι := OrderCode n × Fin (n+1)) (A := fun p => B p.1) (r := fun p => r p.1)
      (x := Prod.snd) q hB (fun i => (hr i).comp measurable_fst) measurable_snd
  have h0 (ω x) : f ω x ∈ Icc (0:ℝ) 1 := timeMotionTest_mem M (r ω) hp x
  have hs (ω) (hw : ω ∈ A) (o : OrderCode n) (a : Fin (n+1)) :
      f ω (r ω (o,a)) ≤ 2*q := timeMotionTest_root M (r ω) (o,a) (he ω hw o a).1 q
  have hd (ω) (hw : ω ∈ A) (s : ℝ) (x : Point d) :
      replacementTest M s (f ω) x ≤ timeMotionFactor M ^ M.T * f ω x := by
    have hm : MeasurableSet (B ω) := hB.preimage (measurable_const.prodMk measurable_id)
    refine time_motion_test M (r ω) hm hq (fun i y => ?_) s x
    refine (hn R hR (r ω i) y _ hm).trans (mul_le_mul_of_nonneg_left ?_
      (add_nonneg zero_le_one (div_nonneg (M.p_pos _).le (M.p_pos _).le)))
    exact (mul_le_mul_of_nonneg_left (he ω hw i.1 i.2).2 (by positivity)).trans
      (le_add_of_nonneg_left (exp_pos _).le)
  have hv := time_motion_record M n j f hf h0 (by positivity : 0 ≤ 2*q)
    (pow_nonneg hc'.le M.T) A hA hs hd k
  refine (measureReal_mono ?_).trans (hv.trans_eq ?_)
  · rintro ω ⟨hw,i,hi,hy⟩
    exact ⟨hw,i,hi,timeMotionTest_target M (r ω) hy q⟩
  unfold q
  ring

end ParticleReview.Shrinking
