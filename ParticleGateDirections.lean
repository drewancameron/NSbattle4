module

public import ParticleGateBall

/-! # Separating the supports of two tapered proposals

Testing the two axes and both diagonals inside the open displacement
square identifies all three entries. On a diagonal the threshold might
lie outside the square, but the opposite diagonal is then sufficient.
The separating point lies strictly away from both boundaries. -/

@[expose] public section
noncomputable section
open Set
namespace ParticleReview.Gate

private def level (p : Shape) (u v : ℝ) := 2 * form p u v - (u ^ 2 + v ^ 2)

private theorem level_scale (p : Shape) (u v t : ℝ) :
    level p (t * u) (t * v) = level p u v * t ^ 2 := by
  unfold level form
  ring

private theorem radial {p q : Shape} {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : level p u v < level q u v) (hq : 1 < level q u v) :
    ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ 0 < (ballChance p a b : ℝ) ∧ 1 < level q a b := by
  obtain ⟨c,hc,hcq⟩ := exists_between (max_lt h hq)
  obtain ⟨hpc,hc₁⟩ := max_lt_iff.mp hc
  have hmem : 1 ∈ Ioo (c * (0:ℝ) ^ 2) (c * (1:ℝ) ^ 2) := by
    simpa using hc₁
  have hf : Continuous (fun t : ℝ => c * t ^ 2) := by fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn hmem
  have ht₂ : 0 < t ^ 2 := pow_pos ht.1 _
  have bound {x : ℝ} (hx : |x| ≤ 1) : |t * x| < 1 := by
    rw [abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_right ht.1.le hx).trans_lt ht.2
  refine ⟨_,_,bound hu,bound hv,(ball_pos _ _ _).mpr ?_,?_⟩
  · change level p (t * u) (t * v) < 1
    rw [level_scale]
    exact (mul_lt_mul_of_pos_right hpc ht₂).trans_eq he
  · rw [level_scale]
    exact he.symm.trans_lt (mul_lt_mul_of_pos_right hcq ht₂)

/-- An interior displacement is accepted with positive probability
for exactly one shape and lies strictly outside the other ellipsoid. -/
theorem separates {p q : Shape} (hne : p ≠ q) :
    ∃ u v : ℝ, |u| < 1 ∧ |v| < 1 ∧
      ((0 < (ballChance p u v : ℝ) ∧ 1 < 2 * form q u v - (u^2+v^2)) ∨
       (0 < (ballChance q u v : ℝ) ∧ 1 < 2 * form p u v - (u^2+v^2))) := by
  by_contra h
  have same (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      level p u v = level q u v ∨ (level p u v ≤ 1 ∧ level q u v ≤ 1) := by
    rcases lt_trichotomy (level p u v) (level q u v) with hp | he | hq
    · by_cases hl : level q u v ≤ 1
      · exact Or.inr ⟨hp.le.trans hl,hl⟩
      obtain ⟨a,b,ha,hb,hsep⟩ := radial hu hv hp (not_le.mp hl)
      exact (h ⟨a,b,ha,hb,Or.inl hsep⟩).elim
    · exact Or.inl he
    · by_cases hl : level p u v ≤ 1
      · exact Or.inr ⟨hl,hq.le.trans hl⟩
      obtain ⟨a,b,ha,hb,hsep⟩ := radial hu hv hq (not_le.mp hl)
      exact (h ⟨a,b,ha,hb,Or.inr hsep⟩).elim
  have hx : (p 0 : ℝ) = (q 0 : ℝ) := by
    have ha := same 1 0 (by norm_num) (by norm_num)
    unfold level form at ha
    rcases ha with he | ⟨hp,hq⟩
    · linarith only [he]
    · linarith only [hp,hq,(p 0).2.1,(q 0).2.1]
  have hy : (p 1 : ℝ) = (q 1 : ℝ) := by
    have ha := same 0 1 (by norm_num) (by norm_num)
    unfold level form at ha
    rcases ha with he | ⟨hp,hq⟩
    · linarith only [he]
    · linarith only [hp,hq,(p 1).2.1,(q 1).2.1]
  have hc : (p 2 : ℝ) = (q 2 : ℝ) := by
    have ha := same 1 1 (by norm_num) (by norm_num)
    have hb := same 1 (-1) (by norm_num) (by norm_num)
    unfold level form at ha hb
    rcases ha with he | ⟨hp,_⟩
    · linarith only [he,hx,hy]
    rcases hb with he | ⟨hq,_⟩
    · linarith only [he,hx,hy]
    · linarith only [hp,hq,(p 0).2.1,(p 1).2.1]
  apply hne
  funext i
  apply Subtype.ext
  fin_cases i
  · exact hx
  · exact hy
  · exact hc

open Mix.Covariance

/-- At fixed positive ridge, the shape determines the covariance,
including its scale. The coordinate means need not agree. -/
theorem Valid.shape_injective {m n : Fin 5 → ℝ} (hm : Valid m) (hn : Valid n)
    {τ : ℝ} (hτ : 0 < τ) (heq : shape hτ m = shape hτ n) :
    diagX m = diagX n ∧ diagY m = diagY n ∧ cross m = cross n := by
  obtain ⟨hx,hy,hc⟩ := hm.entries hτ
  obtain ⟨hx',hy',hc'⟩ := hn.entries hτ
  rw [heq] at hx hy hc
  have h₁ := hx.symm.trans hx'
  have h₂ := hy.symm.trans hy'
  have h₃ := hc.symm.trans hc'
  have ha := (add_pos_of_pos_of_nonneg hτ hm.trace_nonneg).ne'
  have hb := (add_pos_of_pos_of_nonneg hτ hn.trace_nonneg).ne'
  have ht : trace m = trace n := by
    have hh := congrArg₂ (· + ·) h₁ h₂
    rw [← add_div,← add_div,div_eq_div_iff ha hb] at hh
    change trace m * (τ + trace n) = trace n * (τ + trace m) at hh
    apply mul_left_cancel₀ hτ.ne'
    linarith only [hh]
  rw [ht] at h₁ h₂ h₃
  exact ⟨(div_left_inj' hb).mp h₁,(div_left_inj' hb).mp h₂,(div_left_inj' hb).mp h₃⟩

end ParticleReview.Gate
