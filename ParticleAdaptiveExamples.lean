module

public import ParticleAdaptivePrior
public import ParticleTwinPeaksCuts
public import ParticleCurvedRidge

/-! # Fixed-mass adaptive stops for two peaks and a curved ridge

One smooth encoding serves every positive scale. The tolerance is chosen
from the fluid mass before choosing the scale or the raw rule. The laws
concern the first strict completed payoff hit on that auxiliary row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
namespace ParticleReview
open Conull Plateau

variable {m : ℕ} {M : Model 2} {G : Set (Point 2)} {a κ δ : ℝ}

/-- Realize any interior fluid mass by a positive fixed tolerance, using
the same reporting map and payoff at every adaptive scale. -/
theorem Conull.ScoreEncoding.adaptive_at_mass {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {L : E → ℝ} {e : Point 2 → E}
    (h : ScoreEncoding M π L e G) (g : PositivePayoff 2) (hg : g.value = L ∘ e)
    (ha : 0 < a) (hb : a < 1) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, ∀ {κ : ℝ}, 0 < κ →
      AdaptivePriorStop M π L e g κ hδ (-Real.log a) := by
  obtain ⟨δ,hδ,ht,heq⟩ := g.crossing_at_mass M ha hb
  refine ⟨δ,hδ,?_⟩
  intro κ hκ
  obtain ⟨s,stop⟩ := adaptivePriorStop_of_map h.measurable_encode h.map_prior g hg
    h.measurable_score hκ hδ
  exact (stop.unique _ ht heq).symm ▸ stop

namespace TwinPeaks
variable {e : Point 2 → ℝ}

/-- The same two-peak representation works at all interior masses, including
those where the strict score cut changes its number of components. -/
theorem adaptive_masses (hm : 0 < m) :
    ∃ (e : Point 2 → ℝ) (G : Set (Point 2))
      (h : ScoreEncoding (witness m hm) unitDraw score e G),
      ∀ {a : ℝ}, 0 < a → a < 1 → ∃ δ : ℝ, ∃ hδ : 0 < δ, ∀ {κ : ℝ}, 0 < κ →
        AdaptivePriorStop (witness m hm) unitDraw score e (payoff h) κ hδ (-Real.log a) := by
  obtain ⟨e,G,h⟩ := exists_scoreEncoding unitDraw measurable_score hm
  exact ⟨e,G,h,fun ha hb => h.adaptive_at_mass (payoff h) rfl ha hb⟩

/-- Five fixed masses on a single encoding. -/
theorem adaptive_examples (hm : 0 < m) :
    ∃ (e : Point 2 → ℝ) (G : Set (Point 2))
      (h : ScoreEncoding (witness m hm) unitDraw score e G),
      ∀ {a : ℝ}, a ∈ ({31/32,15/16,3/4,1/4,3/16} : Set ℝ) →
      ∃ δ : ℝ, ∃ hδ : 0 < δ, ∀ {κ : ℝ}, 0 < κ →
        AdaptivePriorStop (witness m hm) unitDraw score e (payoff h) κ hδ (-Real.log a) := by
  obtain ⟨e,G,h,all⟩ := adaptive_masses hm
  refine ⟨e,G,h,?_⟩
  intro a ha
  simp only [mem_insert_iff,mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact all (by norm_num) (by norm_num)

/-- The posterior probability of the right component of the level-four
cut can be reported at any of these stops, even after that component has
disappeared from the fluid cut. The estimand uses the entire prior. -/
theorem adaptive_rightMark {h : ScoreEncoding M unitDraw score e G} {hδ : 0 < δ} {t : ℝ}
    (stop : AdaptivePriorStop M unitDraw score e (payoff h) κ hδ t) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedPosterior (payoff h) (rightMark ∘ e) n ω ((payoff h).adaptiveIndex A hδ n ω) -
          (∫ y, score y * rightMark y ∂unitDraw) / (∫ y, score y ∂unitDraw)))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) :=
  stop.posterior rightMark_measurable ⟨1,rightMark_bound⟩

end TwinPeaks

namespace CurvedRidge
variable {e : Point 2 → ℝ × ℝ}

/-- Adaptive laws in auxiliary coordinates for the square prior at every positive tolerance. -/
theorem adaptive_atomless (hm : 0 < m) :
    ∃ (e : Point 2 → ℝ × ℝ) (G : Set (Point 2)),
      ScoreEncoding (witness m hm) prior score e G ∧
      AdaptivePriorLaws (witness m hm) prior score e :=
  adaptiveAtomlessPriorCLT prior measurable_score score_pos score_bound hm

def payoff (h : ScoreEncoding M prior score e G) : PositivePayoff 2 where
  value := score ∘ e
  measurable := measurable_score.comp h.measurable_encode
  pos x := score_pos (e x)
  bound := 2
  bounded x := by rw [Function.comp_apply, abs_of_pos (score_pos _)]; exact score_le _

/-- The strict rank cut at the band's prior mass picks out exactly that
band up to a prior-null boundary. -/
theorem ae_band (h : ScoreEncoding M prior score e G) (w : ℝ) :
    ∀ᵐ x ∂M.prior, M.mass x < prior.real (band w) ↔ e x ∈ band w := by
  let c := 1 + Real.exp (-(64*w))
  have he : RandomRank.above prior score c = prior.real (band w) := by
    rw [RandomRank.above,cut_band]
  have hn : ∀ᵐ x ∂M.prior, M.mass x ≠ prior.real (band w) := by
    simp only [ae_iff,not_not]
    change M.prior (M.mass ⁻¹' {prior.real (band w)}) = 0
    rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton _), M.map_mass]
    exact measure_singleton _
  filter_upwards [hn,h.ae_rank] with x hx hr
  have hmem : e x ∈ band w ↔ c < score (e x) := by rw [← cut_band]; rfl
  rw [hmem]
  rw [← hr,← he] at hx ⊢
  exact ⟨fun hlt => lt_of_not_ge fun hn => hlt.not_ge (RandomRank.above_antitone _ _ hn),
    fun hlt => lt_of_le_of_ne (RandomRank.above_antitone _ _ hlt.le) hx⟩

/-- All positive half-widths below one half give interior masses and
hence positive stopping times on the same representation. -/
theorem adaptive_bands (hm : 0 < m) :
    ∃ (e : Point 2 → ℝ × ℝ) (G : Set (Point 2))
      (h : ScoreEncoding (witness m hm) prior score e G),
      ∀ {w : ℝ}, 0 < w → w < 1/2 → ∃ δ : ℝ, ∃ hδ : 0 < δ, ∀ {κ : ℝ}, 0 < κ →
        AdaptivePriorStop (witness m hm) prior score e (payoff h) κ hδ
          (-Real.log (prior.real (band w))) := by
  obtain ⟨e,G,h,_⟩ := adaptive_atomless hm
  refine ⟨e,G,h,?_⟩
  intro w hw hu
  obtain ⟨hlo,hhi⟩ := prior_real_band hw.le (by linarith)
  exact h.adaptive_at_mass (payoff h) rfl (hw.trans_le hlo) (hhi.trans_lt (by linarith))

/-- At half-width 1/128 the true band mass lies between 1/128 and
1/64. The crossing uses the true mass throughout. -/
theorem adaptive_thin (hm : 0 < m) :
    let a := prior.real (band (1/128))
    a ∈ Icc (1/128) (1/64) ∧
    ∃ (e : Point 2 → ℝ × ℝ) (G : Set (Point 2))
      (h : ScoreEncoding (witness m hm) prior score e G),
      (∀ᵐ x ∂(witness m hm).prior, (witness m hm).mass x < a ↔ e x ∈ band (1/128)) ∧
      ∃ δ : ℝ, ∃ hδ : 0 < δ, ∀ {κ : ℝ}, 0 < κ →
        AdaptivePriorStop (witness m hm) prior score e (payoff h) κ hδ (-Real.log a) := by
  intro a
  obtain ⟨e,G,h,all⟩ := adaptive_bands hm
  obtain ⟨hl,hu⟩ := prior_real_band (w := 1/128) (by norm_num) (by norm_num)
  exact ⟨⟨hl,hu.trans_eq (by norm_num)⟩,e,G,h,ae_band h _,all (by norm_num) (by norm_num)⟩

end CurvedRidge
end ParticleReview
