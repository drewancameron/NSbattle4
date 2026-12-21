module

public import ParticleG4Recursion
public import ParticleG4Product
public import ParticleG4Terminal
public import ParticleG4Upgrade
public import ParticleG4Uniform

/-! # G4. The empirical split distribution for one terminal cloud

At the reset each slot receives its own label. The row law, positions and
future survivor draws are unchanged. Ordered distinct terminal pairs have
weight 1/(N−1), so the limit is the integral of both split orientations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {l t C D : ℝ} {f g : Point d → ℝ}

/-- The reset Gram includes the diagonal, which is independent of the reset. -/
theorem resetGram_limit (hrev : S.Reversible) (hl : 0 ≤ l) (hlt : l ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => resetGram S n ω l t f g -
      (splitIntegral S l t f g + fluidLiveMean M t (fun x => f x * g x))) := by
  have ht := hl.trans hlt
  obtain ⟨h,he⟩ := familyCurve_cut S ht hf bf (le_max_left _ (2*D*Real.exp (2*t)))
  obtain ⟨k,ke⟩ := familyCurve_cut S ht hg bg (le_max_right (2*C*Real.exp (2*t)) _)
  have ha := FamilySmall.of_limit (M := M)
    (resetTerminal_integrable S hrev ht hlt hf hg bf bg)
    (resetTerminal_limit S hrev ht hlt hf hg bf bg)
  have hb := resetPair_small S hrev hlt h k
  have hc := splitProductRow_small S hrev hl hlt hf hg bf bg
  have hs : FamilySmall M (fun n ω => resetGram S n ω l t f g -
      (splitIntegral S l t f g + fluidLiveMean M t (fun x => f x * g x))) := by
    apply ((ha.add hb).add hc).congr
    intro n ω
    rw [he,ke,sub_add_sub_cancel,sub_add_sub_cancel,add_comm (fluidLiveMean ..)]
  apply resetGram_rowL2 S hrev ht hf hg bf bg
  apply hs.tendsto
  obtain ⟨Z,hZ,_,hdom⟩ := hs
  intro n
  refine (hZ n).mono' ?_ (ae_of_all _ (hdom n))
  exact (((Finset.measurable_fun_sum _ fun a _ => (measurable_resetLive S n _ _ a hf).mul
    (measurable_resetLive S n _ _ a hg)).div_const _).sub_const _).aestronglyMeasurable

theorem splitPairs_fixed (hrev : S.Reversible) (hl : 0 ≤ l) (hlt : l ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => splitPairs S n ω l t f g - splitIntegral S l t f g) :=
  splitPairs_of_resetGram S hrev (hl.trans hlt) hf hg bf bg
    (resetGram_limit S hrev hl hlt hf hg bf bg)

/-- G4 on the original rows. The terminal time is fixed. The supremum over
all reset times, including both endpoints, is inside the row L² norm. -/
theorem splitTimeGenealogy (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformRowL2 M t (fun n ω l => splitPairs S n ω l t f g - splitIntegral S l t f g) :=
  splitPairs_uniform S hrev ht hf hg bf bg
    (fun _ hl => splitPairs_fixed S hrev hl.1 hl.2 hf hg bf bg)
    (fun _ hl => splitPairs_fixed S hrev hl.1 hl.2 measurable_const measurable_const
      (fun _ => le_of_eq abs_one) (fun _ => le_of_eq abs_one))

/-- Direct squared-supremum form, with integrability on every row. -/
theorem splitTimeGenealogy_integral (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let E n := supError t (fun ω l => splitPairs S n ω l t f g - splitIntegral S l t f g)
    (∀ n, Integrable (fun ω => (E n ω)^2) (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => ∫ ω, (E n ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) :=
  (splitTimeGenealogy S hrev ht hf hg bf bg).2.integral_sq

end ParticleReview
