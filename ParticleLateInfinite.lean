module

public import ParticleLateLaw

/-! # The infinite deletion sum and finite observations on the same row

Root-population equivalence holds in L² at every late index.
A finite family fit through the strict stop studentizes the infinite
total at every deterministic positive tolerance tending to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}
open ProbabilityTheory

theorem LateApprox.root_gap {S : RefreshSchedule M}
    {Y Z : ∀ n, Noise M.toSamplerData n → ℝ}
    (hY : LateApprox S f Y) (hZ : LateApprox S f Z)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => lpNorm (fun ω => Real.sqrt (population n) * (Y n ω - Z n ω))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le lpNorm_nonneg,?_⟩
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨l,hl,hk⟩ := ((hY.2.2 _ he).and (hZ.2.2 _ he)).exists
  filter_upwards [hl,hk] with n hn hn'
  have ht : MemLp (totalAt S l f n) 2 (runLaw M.toSamplerData n) :=
    MemLp.of_bound (measurable_totalAt S l hf n).aestronglyMeasurable B
      (ae_of_all _ fun ω => abs_gridTotal S bf n ω _)
  have hy := L2Cap.of_norm (((hY.2.1 n).sub ht).const_mul (Real.sqrt (population n))) hn
  have hz := L2Cap.of_norm (((hZ.2.1 n).sub ht).const_mul (Real.sqrt (population n))) hn'
  apply lt_of_le_of_lt _ (show ε/4+ε/4 < ε by linarith)
  apply (hy.add hz).lp
  intro ω
  simp only [Pi.sub_apply,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [abs_sub_comm (Z n ω)]
  exact abs_sub_le ..

variable (M) {δ : ℕ → ℝ} {k : EventRule M}

theorem infinite_mark_gap (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    Tendsto (fun n => lpNorm (fun ω => Real.sqrt (population n) *
      (infiniteTotal (.gaussian M) f n ω - markedTotal M n ω (k n ω) f))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have h := gaussian_uniformLate M hf bf
  simpa only [gaussian_gridTotal] using (h.infinite hf bf).root_gap (h.index hf bf hm hl) hf bf

theorem infinite_evidence_approx :
    LateApprox (.gaussian M) M.likelihood (infiniteTotal (.gaussian M) M.likelihood) := by
  have hf := (EvidenceBounds.likelihood M).meas
  have bf (x) := (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)
  exact (gaussian_uniformLate M hf bf).infinite hf bf

theorem infinite_evidence_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let Z := infiniteTotal (.gaussian M) M.likelihood
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
    let se := fun n ω => g3EvidenceSE M n (K n ω) ω
    let w := fun n => variance (Z n) (runLaw M.toSamplerData n)
    Tendsto (fun n => lpNorm (fun ω => Real.sqrt (population n) *
      (Z n ω - stoppedTotal M (hδ n) n ω)) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Z n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    Tendsto (fun n => population n * w n) atTop (𝓝 (lateVariance M)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(V n ω / population n) / w n - 1|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω => (Z n ω - M.evidence) / se n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω => Z n ω * (Real.log (Z n ω) - Real.log M.evidence) / se n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro Z K V se w
  have hm n : Measurable (K n) := measurable_stopIndex ..
  have hl := gaussian_late_stop M hδ hd
  have h := infinite_evidence_approx M
  refine ⟨?_,h.evidence.1,h.evidence.2.2,h.evidence_ratio hl,
    h.evidence_pivot hm hl,h.evidence_logPivot hm hl⟩
  have he (n) (ω : Noise M.toSamplerData n) : stoppedTotal M (hδ n) n ω = evidenceAt M K n ω :=
    Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
      (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
  simp_rw [he]
  exact h.root_gap (gaussian_late_evidence M hm hl) (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))

end ParticleReview.Shrinking
