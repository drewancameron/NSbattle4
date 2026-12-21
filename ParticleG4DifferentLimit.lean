module
public import ParticleG4Different
public import ParticleFamilyEstimate
public import ParticleMomentTransfer

/-! # G4. Expansion after conditioning on different founders

The Gram with unit tests gives the probability of the excluded pairs.
The exact difference of the two marginal products removes all bias terms
without assuming a rate for either mean. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  (T : ∀ n, Noise M.toSamplerData n → ℝ) {t C D V : ℝ} {f g : Point d → ℝ}

private theorem expectation {X : ∀ n, Noise M.toSamplerData n → ℝ} {a : ℝ}
    (h : RowL2 M (fun n ω => X n ω - a)) :
    (∀ n, MemLp (X n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, X n ω ∂runLaw M.toSamplerData n) atTop (𝓝 a) := by
  have hi (n) : MemLp (X n) 2 (runLaw M.toSamplerData n) := by
    simpa only [Pi.add_def,sub_add_cancel] using (h.1 n).add (memLp_const a)
  have hl := h.tendsto_cross (Y := fun _ _ => 1) (fun _ => memLp_const _)
    (c := 1) (by simp)
  refine ⟨hi, ?_⟩
  simpa only [mul_one,integral_sub ((hi _).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_add_cancel,zero_add] using hl.add_const a

private theorem pop_limit : Tendsto population atTop atTop :=
  tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop

theorem differentMass_limit {a : ℝ}
    (hu : RowL2 M (fun n ω => pairGram S T (fun _ => 1) (fun _ => 1) n ω - a)) :
    Tendsto (differentMass S T) atTop (𝓝 1) := by
  obtain ⟨hi,hl⟩ := expectation (X := pairGram S T (fun _ => 1) (fun _ => 1)) hu
  have h := (hl.div_atTop pop_limit).const_sub 1
  rw [sub_zero] at h
  exact h.congr fun n => (differentMass_eq S T ((hi n).integrable (by norm_num))).symm

private theorem ratio (N x y c p q z w m : ℝ) (hN : 0 < N) (hm : m ≠ 0) (he : m = 1 - w/N) :
    N * ((c + x*y - z/N) / m - ((x-p/N)/m) * ((y-q/N)/m)) =
      (N*c*m - z + x*q + y*p - x*y*w + (z*w - p*q)/N) / m^2 := by
  subst m
  field_simp
  ring

/-- The raw marked Gram target after centring the two tests by their
deterministic constrained means. -/
def centeredCutEntry (t : ℝ) (f g : Point d → ℝ) :=
  let x := fluidLiveMean M t f
  let y := fluidLiveMean M t g
  let e : Point d → ℝ := fun _ => 1
  cutCovariance S t f t g - x * cutCovariance S t e t g -
    y * cutCovariance S t f t e + x*y * cutCovariance S t e t e

theorem differentCov_limit (ht : 0 ≤ t)
    (hx : RowL2 M (fun n ω => pairLive S T f n ω - fluidLiveMean M t f))
    (hy : RowL2 M (fun n ω => pairLive S T g n ω - fluidLiveMean M t g))
    (hz : RowL2 M (fun n ω => pairGram S T f g n ω - markedGramTarget S t f t g))
    (hp : RowL2 M (fun n ω => pairGram S T f (fun _ => 1) n ω -
      markedGramTarget S t f t (fun _ => 1)))
    (hq : RowL2 M (fun n ω => pairGram S T (fun _ => 1) g n ω -
      markedGramTarget S t (fun _ => 1) t g))
    (hw : RowL2 M (fun n ω => pairGram S T (fun _ => 1) (fun _ => 1) n ω -
      markedGramTarget S t (fun _ => 1) t (fun _ => 1)))
    (hv : Tendsto (fun n => population n *
      covariance (pairLive S T f n) (pairLive S T g n) (runLaw M.toSamplerData n)) atTop (𝓝 V)) :
    Tendsto (fun n => population n * differentCov S T f g n) atTop
      (𝓝 (V - centeredCutEntry S t f g)) := by
  let e : Point d → ℝ := fun _ => 1
  obtain ⟨ix,lx⟩ := expectation (X := pairLive S T f) hx
  obtain ⟨iy,ly⟩ := expectation (X := pairLive S T g) hy
  obtain ⟨iz,lz⟩ := expectation (X := pairGram S T f g) hz
  obtain ⟨ip,lp⟩ := expectation (X := pairGram S T f e) hp
  obtain ⟨iq,lq⟩ := expectation (X := pairGram S T e g) hq
  obtain ⟨iw,lw⟩ := expectation (X := pairGram S T e e) hw
  have lm := differentMass_limit S T hw
  have lr := ((lz.mul lw).sub (lp.mul lq)).div_atTop pop_limit
  have h := ((((((hv.mul lm).sub lz).add (lx.mul lq)).add (ly.mul lp)).sub
    ((lx.mul ly).mul lw)).add lr).div (lm.pow 2) (by norm_num)
  have he : V - centeredCutEntry S t f g =
      (V*1 - markedGramTarget S t f t g +
        fluidLiveMean M t f * markedGramTarget S t e t g +
        fluidLiveMean M t g * markedGramTarget S t f t e -
        fluidLiveMean M t f * fluidLiveMean M t g * markedGramTarget S t e t e + 0) / 1^2 := by
    simp only [centeredCutEntry,cutCovariance,markedGramTarget,e,fluidLiveMean_one M ht]
    ring
  rw [he]
  apply h.congr'
  filter_upwards [lm.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with n hn
  rw [differentCov,differentMoment_eq S T (ix n) (iy n) ((iz n).integrable (by norm_num)),
    differentMoment_right_one S T (ix n) ((ip n).integrable (by norm_num)),
    differentMoment_left_one S T (iy n) ((iq n).integrable (by norm_num))]
  exact (ratio _ _ _ _ _ _ _ _ _ (by unfold population; positivity) hn
    (differentMass_eq S T ((iw n).integrable (by norm_num)))).symm

end ParticleReview
