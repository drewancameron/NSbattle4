module

public import ParticleLocationMatrix

/-! # Determinant and level bounds on the parameter cube

The determinant changes by at most five times the parameter distance.
The level is even and homogeneous of degree two. Its sublevel at one
quarter lies in the displacement square, where the level changes by at
most twenty times the parameter distance. -/

@[expose] public section
noncomputable section
open Set
namespace ParticleReview.Location
open Gate

theorem coord_lip (p q : Shape) (i : Fin 3) : |(p i : ℝ) - (q i : ℝ)| ≤ dist p q := by
  simpa only [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist p q i

theorem det_lip (p q : Shape) : |det p - det q| ≤ 5 * dist p q := by
  have hd : (0:ℝ) ≤ dist p q := dist_nonneg
  obtain ⟨ha,ha'⟩ := a_bounds q
  obtain ⟨hb,hb'⟩ := b_bounds p
  obtain ⟨hp,hp'⟩ := abs_le.mp (c_bound p)
  obtain ⟨hq,hq'⟩ := abs_le.mp (c_bound q)
  have h₀ : |((p 0 : ℝ) - (q 0 : ℝ)) * b p| ≤ dist p q * 2 := by
    rw [abs_mul]
    exact mul_le_mul (coord_lip p q 0) (abs_le.mpr ⟨by linarith only [hb],hb'⟩)
      (abs_nonneg _) hd
  have h₁ : |a q * ((p 1 : ℝ) - (q 1 : ℝ))| ≤ 2 * dist p q := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [ha],ha'⟩) (coord_lip p q 1)
      (abs_nonneg _) zero_le_two
  have h₂ : |((p 2 : ℝ) - (q 2 : ℝ)) * (c p + c q)| ≤ dist p q * 1 := by
    rw [abs_mul]
    exact mul_le_mul (coord_lip p q 2)
      (abs_le.mpr ⟨by linarith only [hp,hq],by linarith only [hp',hq']⟩) (abs_nonneg _) hd
  rw [show det p - det q = ((p 0 : ℝ) - (q 0 : ℝ)) * b p + a q * ((p 1 : ℝ) - (q 1 : ℝ)) -
    ((p 2 : ℝ) - (q 2 : ℝ)) * (c p + c q) by unfold det a b c; ring]
  obtain ⟨l₀,u₀⟩ := abs_le.mp h₀
  obtain ⟨l₁,u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂,u₂⟩ := abs_le.mp h₂
  rw [abs_le]
  constructor <;> linarith only [l₀,u₀,l₁,u₁,l₂,u₂]

theorem level_neg (p : Shape) (x : ℝ × ℝ) : level p (-x) = level p x := by
  simp only [level,mul,Prod.fst_neg,Prod.snd_neg]
  ring

theorem level_smul (p : Shape) (t : ℝ) (x : ℝ × ℝ) :
    level p (t • x) = t^2 * level p x := by
  simp only [level,mul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- The diagonal entry dominates on the coordinate of larger magnitude. -/
private theorem large_coord {α γ u v : ℝ} (hα : 1 ≤ α) (hγ : |γ| ≤ 1/2) (hv : |v| ≤ |u|)
    (h : (α * u + γ * v) ^ 2 < 1/4) : |u| < 1 := by
  have h₁ := abs_add_le (α * u + γ * v) (-(γ * v))
  rw [abs_neg,add_neg_cancel_right,abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans hα)] at h₁
  have h₂ : |γ| * |v| ≤ 1/2 * |u| := mul_le_mul hγ hv (abs_nonneg _) (by norm_num)
  have h₃ : 1 * |u| ≤ α * |u| := mul_le_mul_of_nonneg_right hα (abs_nonneg _)
  by_contra hn
  have h₄ : (1/2 : ℝ) ≤ |α * u + γ * v| := by linarith only [h₁,h₂,h₃,not_lt.mp hn]
  have h₅ := pow_le_pow_left₀ (by norm_num) h₄ 2
  rw [sq_abs] at h₅
  linarith only [h,h₅]

theorem level_box (p : Shape) {x : ℝ × ℝ} (h : level p x < 1/4) : x ∈ Hard.box := by
  unfold level mul at h
  have hx : |x.1| < 1 ∧ |x.2| < 1 := by
    rcases le_total |x.2| |x.1| with hv | hv
    · have hu := large_coord (a_bounds p).1 (c_bound p) hv
        (by linarith only [h,sq_nonneg (c p * x.1 + b p * x.2)])
      exact ⟨hu,hv.trans_lt hu⟩
    · have hu := large_coord (b_bounds p).1 (c_bound p) hv
        (by linarith only [h,sq_nonneg (a p * x.1 + c p * x.2)])
      exact ⟨hv.trans_lt hu,hu⟩
  obtain ⟨l₁,u₁⟩ := abs_lt.mp hx.1
  obtain ⟨l₂,u₂⟩ := abs_lt.mp hx.2
  exact ⟨⟨l₁.le,l₂.le⟩,⟨u₁.le,u₂.le⟩⟩

private theorem pair_bound {A B u v r s : ℝ} (hA : |A| ≤ r) (hB : |B| ≤ s)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |A * u + B * v| ≤ r + s := by
  have h₁ : |A * u| ≤ r * 1 := by
    rw [abs_mul]
    exact mul_le_mul hA hu (abs_nonneg _) ((abs_nonneg _).trans hA)
  have h₂ : |B * v| ≤ s * 1 := by
    rw [abs_mul]
    exact mul_le_mul hB hv (abs_nonneg _) ((abs_nonneg _).trans hB)
  linarith only [abs_add_le (A * u) (B * v),h₁,h₂]

private theorem square_lip {α α' γ γ' u v d : ℝ} (hα : |α - α'| ≤ d) (hγ : |γ - γ'| ≤ d)
    (hα' : |α + α'| ≤ 4) (hγ' : |γ + γ'| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(α * u + γ * v) ^ 2 - (α' * u + γ' * v) ^ 2| ≤ 10 * d := by
  have h₁ := pair_bound hα hγ hu hv
  have h₂ := pair_bound hα' hγ' hu hv
  rw [show (α * u + γ * v) ^ 2 - (α' * u + γ' * v) ^ 2 =
    ((α - α') * u + (γ - γ') * v) * ((α + α') * u + (γ + γ') * v) by ring,abs_mul]
  linarith only [mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)]

theorem level_lip (p q : Shape) {x : ℝ × ℝ} (hx : x ∈ Hard.box) :
    |level p x - level q x| ≤ 20 * dist p q := by
  have hu : |x.1| ≤ 1 := abs_le.mpr ⟨hx.1.1,hx.2.1⟩
  have hv : |x.2| ≤ 1 := abs_le.mpr ⟨hx.1.2,hx.2.2⟩
  have ha : |a p - a q| ≤ dist p q := by
    rw [show a p - a q = (p 0 : ℝ) - (q 0 : ℝ) by unfold a; ring]
    exact coord_lip p q 0
  have hb : |b p - b q| ≤ dist p q := by
    rw [show b p - b q = (p 1 : ℝ) - (q 1 : ℝ) by unfold b; ring]
    exact coord_lip p q 1
  have hc : |c p - c q| ≤ dist p q := by
    rw [show c p - c q = (p 2 : ℝ) - (q 2 : ℝ) by unfold c; ring]
    exact coord_lip p q 2
  have ha' : |a p + a q| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [(a_bounds p).1,(a_bounds p).2,(a_bounds q).1,(a_bounds q).2]
  have hb' : |b p + b q| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [(b_bounds p).1,(b_bounds p).2,(b_bounds q).1,(b_bounds q).2]
  have hc' : |c p + c q| ≤ 1 := by
    obtain ⟨hp,hp'⟩ := abs_le.mp (c_bound p)
    obtain ⟨hq,hq'⟩ := abs_le.mp (c_bound q)
    rw [abs_le]
    constructor <;> linarith only [hp,hp',hq,hq']
  obtain ⟨l₁,u₁⟩ := abs_le.mp (square_lip ha hc ha' hc' hu hv)
  obtain ⟨l₂,u₂⟩ := abs_le.mp (square_lip hb hc hb' hc' hv hu)
  unfold level mul
  rw [abs_le]
  constructor <;> linarith only [l₁,u₁,l₂,u₂]

end ParticleReview.Location
