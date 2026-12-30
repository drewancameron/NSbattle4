module

public import ParticleMixKernel
public import ParticleMenuStop

/-! # Tracking a vector of physical proposal parameters

A joint lift with a common stable set supplies the coupling. The family
estimate compares entire strict walks, uniformly over the seed and cut.
At almost every positive time it suffices to track the deterministic
parameter in the finite product metric under the native law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z L : E → ℝ} {K : (Fin r → Mix.Weight) → Fin M.T → Kernel E E}
    (D : Lift M π z K)

include D in
theorem vector_measurable_rank : Measurable z := by
  let p : Fin r → Mix.Weight := fun _ => ⟨0,le_rfl,zero_le_one⟩
  rw [← D.rank_eq p]
  exact (D.presentation p).measurable_rank

/-- The next parameter uses the fresh order at event k+1, before choosing
the parent. The previous k events have already updated the target cloud. -/
def nextVector (C : Selector E (Fin r → Mix.Weight)) (n : ℕ) (ζ : TargetNoise M E n)
    (k : ℕ) : Fin r → Mix.Weight :=
  C.c n k (D.targetLive C n ζ k) (ζ.2 k).1

def TracksVector (C : Selector E (Fin r → Mix.Weight)) (i : ℝ → Fin r → Mix.Weight) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
    {ζ | ε ≤ dist (D.nextVector C n ζ (completed n s)) (i s)}) atTop (𝓝 0)

theorem clock_tracksVector {i : ℝ → Fin r → Mix.Weight} (hi : Continuous i) :
    D.TracksVector (clock E i) i := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  intro ε hε
  have ht := (hi.tendsto s).comp (grid_tendsto (le_of_lt hs))
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  change dist (i ((completed n s : ℝ) / population n)) (i s) < ε at hn
  simp [nextVector,clock,hn.not_ge]

variable [IsProbabilityMeasure π] in
abbrev VectorStopped (L : E → ℝ) (i : ℝ → Fin r → Mix.Weight) (δ t : ℝ) : Prop :=
  D.Stopped L i δ t (fun C => D.TracksVector C i)

section Comparison
variable [IsProbabilityMeasure π]

def VectorInference (L : E → ℝ) : Prop :=
  ∀ {i : ℝ → Fin r → Mix.Weight}, Measurable i → D.TracksVector (clock E i) i →
    ∀ {δ : ℝ}, 0 < δ → ∃ t, D.VectorStopped L i δ t

structure VectorComparison (L : E → ℝ) (C : Selector E (Fin r → Mix.Weight))
    (i : ℝ → Fin r → Mix.Weight) : Prop where
  continuous : Continuous i
  fitted : D.TracksVector C i
  reference : D.TracksVector (clock E i) i
  stopped : ∀ {δ : ℝ}, 0 < δ → ∃ t, D.VectorStopped L i δ t

variable {D} in
theorem VectorInference.continuous (h : D.VectorInference L) {i : ℝ → Fin r → Mix.Weight}
    (hi : Continuous i) : ∀ {δ : ℝ}, 0 < δ → ∃ t, D.VectorStopped L i δ t :=
  h hi.measurable (D.clock_tracksVector hi)

end Comparison

variable [D.Joint]

/-- The same walk family covers every selector, independently of the
choice of features, link function, horizon and tolerance. -/
class LipschitzFamily where
  W : WalkFamily M (Fin r → Mix.Weight)
  schedule : W.schedule = D.schedule
  bound : ℝ
  pos : 0 < bound
  close : ∀ p q ε, bound * dist p q < ε → W.Close p q ε
  envelope : ∀ C H, (D.rule C).Envelope H
  measurable_draw : ∀ j, Measurable (fun q : (Fin r → Mix.Weight) × Point d × Point d × ℝ =>
    (D.schedule q.1).draw j q.2.1 q.2.2)

variable [F : D.LipschitzFamily]

theorem vector_selects (C : Selector E (Fin r → Mix.Weight)) (H : ℝ) :
    (D.rule C).Selects F.W H := by
  intro n k _ X o
  refine ⟨C.c n k (D.encode ∘ X) o,?_⟩
  rw [F.schedule]
  rfl

instance vectorControlled : D.Controlled where
  moments C H hH :=
    (D.rule C).menu_recordCut_moments F.W (F.envelope C H) (D.vector_selects C H) hH

def vectorOracle (i : ℝ → Fin r → Mix.Weight) (hi : Measurable i) : MenuOracle M where
  schedule s := D.schedule (i s)
  measurable_draw j := (F.measurable_draw j).comp ((hi.comp measurable_fst).prodMk measurable_snd)

variable [D.Stable] [MeasurableEq E]

omit [D.LipschitzFamily] in
theorem vector_prob_eq (C : Selector E (Fin r → Mix.Weight)) (n k : ℕ)
    (p : Fin r → Mix.Weight) (ε : ℝ) :
    runLaw M.toSamplerData n
      {ω | ε ≤ dist (C.c n k (D.encode ∘ (D.rule C).live n ω k) (ω.2 k).1) p} =
    targetLaw M π n {ζ | ε ≤ dist (D.nextVector C n ζ k) p} := by
  have hm : Measurable (fun ζ : TargetNoise M E n => D.nextVector C n ζ k) :=
    (C.measurable n k).comp ((D.measurable_targetLive C n k).prodMk
      ((measurable_pi_apply k).comp measurable_snd).fst)
  refine D.transfer_measure C (measurableSet_le measurable_const (hm.dist measurable_const)) ?_
  intro ω h
  simp only [mem_ofPred_eq,nextVector,h.live]
  rfl

section Tracking
variable {D} {C : Selector E (Fin r → Mix.Weight)} {i : ℝ → Fin r → Mix.Weight}

theorem TracksVector.tracks (h : D.TracksVector C i) (hi : Measurable i) (H : ℝ) :
    (D.rule C).Tracks F.W (D.vectorOracle i hi) H := by
  have ha := ae_mono (Measure.restrict_mono (show Ioo (0:ℝ) H ⊆ Ioi 0 from fun _ hx => hx.1)
    (le_refl (volume : Measure ℝ))) h
  filter_upwards [ha] with s hs
  refine ⟨i s,by rw [F.schedule]; rfl,fun ε hε => ?_⟩
  have hp := hs _ (div_pos hε F.pos)
  simp_rw [← D.vector_prob_eq C] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra hbad
  apply hω
  rw [F.schedule]
  exact ⟨_,rfl,F.close _ _ ε ((lt_div_iff₀' F.pos).mp (not_le.mp hbad))⟩

theorem TracksVector.follows (h : D.TracksVector C i) (hi : Measurable i) :
    (D.rule C).Follows (D.vectorOracle i hi) :=
  fun H _ => ⟨_,F.W,F.envelope C H,D.vector_selects C H,h.tracks hi H⟩

end Tracking

theorem vector_common_of_reference {i : ℝ → Fin r → Mix.Weight}
    (hi : Measurable i) (href : D.TracksVector (clock E i) i) :
    D.Common (fun C => D.TracksVector C i) :=
  ⟨D.vectorOracle i hi,⟨clock E i,href⟩,fun _ h => h.follows hi⟩

theorem vector_common {i : ℝ → Fin r → Mix.Weight} (hi : Continuous i) :
    D.Common (fun C => D.TracksVector C i) :=
  D.vector_common_of_reference hi.measurable (D.clock_tracksVector hi)

theorem vectorInference [IsProbabilityMeasure π] (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    {B a : ℝ} (hb : ∀ y, |L y| ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < a) : D.VectorInference L := by
  intro i hi href δ hδ
  exact D.stopped_of_common D.vector_measurable_rank hL h0 hb ha ha1 hs i
    (D.vector_common_of_reference hi href) hδ

end ParticleReview.Menu.Lift
