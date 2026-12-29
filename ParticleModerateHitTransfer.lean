module

public import ParticleModerateHitIncrement

/-! # Strict inversion from record tightness and coarse drift control

For each desired exponential cost choose the width of the deterministic
right window from one tail of the unit record. A good increment over that
window both certifies clearance before the cap and bounds the discrepancy
from the negative of the centered record. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {b H : ℝ} {h : ℕ → ℝ}

theorem hit_transfer (hh : Scale h) (hb : 0 ≤ b) (hH : b < H)
    (hz : ∀ L : ℝ, 0 < L → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | A * h n ≤
        |centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))|} ≤ exp (-L * h n ^ 2))
    (hc : ∀ δ : ℝ, 0 < δ → Negligible (runLaw M.toSamplerData) h (fun n => {ω |
      ∃ t ∈ Icc 0 H, δ * sqrt (population n) ≤
        |recordPredictiveDrift M H n ω t (cutTest M (r b) (fun _ => 1))|})) :
    Negligible (runLaw M.toSamplerData) h
      (fun n => {ω | hit (.gaussian M) H b n ω = completed n H}) ∧
    Equivalent (runLaw M.toSamplerData) h
      (fun n ω => sqrt (population n) * (hitTime (.gaussian M) H b n ω - b))
      (fun n ω => -centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) := by
  let g := cutTest M (r b) (fun _ => 1)
  let E := fun n => {ω | hit (.gaussian M) H b n ω = completed n H}
  let X := fun n ω => sqrt (population n) * (hitTime (.gaussian M) H b n ω - b)
  let Z := fun n ω => centeredRecord M n ω b g
  suffices hboth : ∀ ε : ℝ, 0 < ε → Negligible (runLaw M.toSamplerData) h
      (fun n => E n ∪ {ω | ε * h n ≤ |X n ω - -Z n ω|}) by
    exact ⟨(hboth 1 one_pos).mono (Eventually.of_forall fun _ _ hω => Or.inl hω),
      fun ε hε => (hboth ε hε).mono (Eventually.of_forall fun _ _ hω => Or.inr hω)⟩
  intro ε hε L hL
  obtain ⟨A,hA,ha⟩ := hz (L+1) (by linarith)
  have hw : 0 < A + ε := add_pos hA hε
  obtain ⟨hg,bg⟩ := hit_mark M b
  have hu := record_right_lower_tail M hh hb hH hw hg bg hc hε
  filter_upwards [ha,hu (L+1) (by linarith),hitRight_window hh hb hH hw,
    hh.absorb (by linarith : -(L+1) < -L) 2] with n hn hinc hwin hcost
  rw [two_mul] at hcost
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hinc).trans hcost))
  intro ω hω
  by_contra hbad
  have hs : A * h n + ε * h n ≤ sqrt (population n) * (hitRight b (A+ε) h n - b) := by
    rw [hitRight_scale,add_mul]
  have hl : - (A * h n) ≤ Z n ω :=
    (abs_lt.mp (lt_of_not_ge fun h' => hbad (Or.inl h') : |Z n ω| < A*h n)).1.le
  have hstep : Z n ω - centeredRecord M n ω (hitRight b (A+ε) h n) g < ε * h n :=
    lt_of_not_ge fun h' => hbad (Or.inr h')
  obtain ⟨hj,he⟩ := hit_inversion_bound M hb hwin.1 n ω hwin.2.2 hs hl hstep
  rcases hω with hω|hω
  · exact hj.ne hω
  change ε * h n ≤ |X n ω - -Z n ω| at hω
  rw [sub_neg_eq_add] at hω
  exact he.not_ge hω

end ParticleReview.Moderate
