module

public import ParticleMeshJointLaplace
public import ParticleMeshBirthPrefix

/-! # Laplace transforms of rank counts on an interval

The interval [l,a) uses the difference of two completed mesh totals.
The tail comparison holds at one fixed measurable late index, which may
depend on the future. Each endpoint has its own discounted tail bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {l a t : ℝ}

/-- The real Laplace transform of the discounted total on [l,a),
embedded in the scalar field of the characteristic function. -/
def meshIntervalLaplace (l a t : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℂ :=
  Real.exp (-t * (meshTotal M a n ω k - meshTotal M l n ω k))

/-- Monotonicity in the rank holds on every stream and at every event,
including ties at either rank. -/
theorem meshTotal_mono (hla : l ≤ a) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    meshTotal M l n ω k ≤ meshTotal M a n ω k := by
  have hn : 0 < population n := by unfold population; positivity
  have hr (x : Point d) :
      rankMark M (l / population n) x ≤ rankMark M (a / population n) x := by
    have hd := div_le_div_of_nonneg_right hla hn.le
    unfold rankMark cutTest
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le hd) h2
    · exact zero_le_one
    · exact le_rfl
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hr _) (eventWeight_succ_pos ..).le)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun _ _ => hr _) hn.le) (Real.exp_nonneg _))) hn.le

theorem measurable_meshIntervalLaplace (l a t : ℝ) (n : ℕ) {K : Noise M.toSamplerData n → ℕ}
    (hm : Measurable K) : Measurable (fun ω => meshIntervalLaplace M l a t n ω (K ω)) := by
  have h (b : ℝ) :=
    (measurable_from_prod_countable_left
      (f := fun z : Noise M.toSamplerData n × ℕ => meshTotal M b n z.1 z.2)
      (measurable_meshTotal M b n)).comp (measurable_id.prodMk hm)
  exact Complex.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp (((h a).sub (h l)).const_mul _))

theorem meshIntervalLaplace_le (hla : l ≤ a) (ht : 0 ≤ t) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) : ‖meshIntervalLaplace M l a t n ω k‖ ≤ 1 := by
  rw [meshIntervalLaplace, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (sub_nonneg.mpr (meshTotal_mono M hla n ω k)))

variable {K : ∀ n, Noise M.toSamplerData n → ℕ}

/-- Population limit after fixing a sufficiently late prefix, at one
measurable late index on each row. The two endpoint totals are
controlled separately by the discounted tail estimate. -/
theorem meshIntervalLaplace_tail (hl : 0 ≤ l) (hla : l ≤ a) (ht : 0 ≤ t)
    (hm : ∀ n, Measurable (K n))
    (hlate : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n j ≤ K n ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
      (∫ ω, ‖meshIntervalLaplace M l a t n ω (K n ω) -
        meshIntervalLaplace M l a t n ω (completed n j)‖ ∂runLaw M.toSamplerData n) ≤ ε := by
  have hp : 0 < t + 1 := by positivity
  have he : 0 < ε / 3 := by positivity
  have hη : 0 < ε / 6 := by positivity
  obtain ⟨δ, hδ, hkey⟩ : ∃ δ : ℝ, 0 < δ ∧ (t + 1) * (2 * δ) = ε / 3 :=
    ⟨ε / 3 / (t + 1) / 2, by positivity, by field_simp⟩
  filter_upwards [meshTotal_tail M hl hδ hη, meshTotal_tail M (hl.trans hla) hδ hη]
    with j hjl hja
  filter_upwards [hjl, hja, hlate j] with n hnl hna hk
  have h := mesh_bounded_L1 (μ := runLaw M.toSamplerData n)
    (measurable_meshIntervalLaplace M l a t n (hm n))
    (measurable_meshIntervalLaplace M l a t n (measurable_const (a := completed n j)))
    (fun ω => meshIntervalLaplace_le M hla ht n ω _)
    (fun ω => meshIntervalLaplace_le M hla ht n ω _) he
  have hsub : {ω | ε / 3 ≤ ‖meshIntervalLaplace M l a t n ω (K n ω) -
        meshIntervalLaplace M l a t n ω (completed n j)‖} ⊆
      {ω | ∃ k ≥ completed n j, δ ≤ |meshTotal M l n ω k -
        meshTotal M l n ω (completed n j)|} ∪
      {ω | ∃ k ≥ completed n j, δ ≤ |meshTotal M a n ω k -
        meshTotal M a n ω (completed n j)|} := by
    intro ω hw
    have hw' : ε / 3 ≤ ‖meshIntervalLaplace M l a t n ω (K n ω) -
        meshIntervalLaplace M l a t n ω (completed n j)‖ := hw
    by_contra hc
    have h1 : |meshTotal M l n ω (K n ω) - meshTotal M l n ω (completed n j)| < δ :=
      lt_of_not_ge fun h' => hc (Or.inl ⟨K n ω, hk ω, h'⟩)
    have h2 : |meshTotal M a n ω (K n ω) - meshTotal M a n ω (completed n j)| < δ :=
      lt_of_not_ge fun h' => hc (Or.inr ⟨K n ω, hk ω, h'⟩)
    rw [meshIntervalLaplace, meshIntervalLaplace, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hw'
    have hlip := mesh_exp_lipschitz ht
      (sub_nonneg.mpr (meshTotal_mono M hla n ω (K n ω)))
      (sub_nonneg.mpr (meshTotal_mono M hla n ω (completed n j)))
    have habs : |(meshTotal M a n ω (K n ω) - meshTotal M l n ω (K n ω)) -
        (meshTotal M a n ω (completed n j) - meshTotal M l n ω (completed n j))| ≤
        |meshTotal M a n ω (K n ω) - meshTotal M a n ω (completed n j)| +
        |meshTotal M l n ω (K n ω) - meshTotal M l n ω (completed n j)| := by
      rw [show (meshTotal M a n ω (K n ω) - meshTotal M l n ω (K n ω)) -
        (meshTotal M a n ω (completed n j) - meshTotal M l n ω (completed n j)) =
        (meshTotal M a n ω (K n ω) - meshTotal M a n ω (completed n j)) -
        (meshTotal M l n ω (K n ω) - meshTotal M l n ω (completed n j)) by ring]
      exact abs_sub _ _
    have hlt : ε / 3 < ε / 3 :=
      calc ε / 3 ≤ t * _ := hw'.trans hlip
        _ ≤ (t + 1) * _ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
        _ < (t + 1) * (2 * δ) := mul_lt_mul_of_pos_left (by linarith only [habs, h1, h2]) hp
        _ = ε / 3 := hkey
    exact lt_irrefl _ hlt
  have hu := (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hnl hna))
  linarith only [h, hu]

end ParticleReview.Shrinking
