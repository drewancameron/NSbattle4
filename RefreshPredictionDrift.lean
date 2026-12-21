module

public import RefreshBirth
public import RefreshRecords

/-! # Predictive drift and the single removed label

Use the order revealed at event k+1. Every other label contributes the
ordered conditional mean from its actual position, including all ties. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- G2T.60 assigns zero drift at a final grid point, where no cell remains. -/
def recordPredictiveDrift (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (f : Point d → ℝ) : ℝ :=
  if s = H ∧ population n * H = completed n H then 0
  else Real.sqrt (population n) * (survivorRefreshMean M S.moves
    (S.live n ω (completed n s)) (ω.2 (completed n s)).1 f - fluidLiveMean M s f)

theorem abs_survivorRefreshMean_le {n : ℕ} (X : Label n → Point d) (o : OrderCode n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |survivorRefreshMean M S.moves X o f| ≤ C := by
  unfold survivorRefreshMean
  dsimp only
  rw [abs_div, abs_of_pos (by positivity : 0 < (n+1:ℝ)), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun _ _ => abs_refreshProduct_le M S.moves S.markov_moves _ hb _)).trans
  simp [mul_comm]

theorem survivorRefreshMean_eq_liveMean_sub_deleted (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (f : Point d → ℝ) :
    let z := S.deleted n ω (k+1)
    let g := refreshProduct M S.moves (S.currentMass n ω k) f
    survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f =
      (population n * S.liveMean n ω k g - g z) / (n+1:ℝ) := by
  rw [← S.mass_deleted_succ n ω k]
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  let g := refreshProduct M S.moves (M.mass (X i)) f
  change (∑ a, g (X (i.succAbove a))) / (n + 1 : ℝ) =
    ((n + 2 : ℝ) * ((∑ j, g (X j)) / (n + 2 : ℝ)) - g (X i)) / (n + 1 : ℝ)
  rw [mul_div_cancel₀ _ (by positivity), Fin.sum_univ_succAbove (fun j => g (X j)) i, add_sub_cancel_left]

/-- G3.35 on every noise stream. Only the Markov bound is needed here. -/
theorem abs_survivorRefreshMean_sub_liveProduct (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f -
      S.liveMean n ω k (refreshProduct M S.moves (S.currentMass n ω k) f)| ≤
      2*C/population n := by
  let z := S.deleted n ω (k+1)
  let g := refreshProduct M S.moves (S.currentMass n ω k) f
  let P := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  let L := S.liveMean n ω k g
  have hsum : P = (population n * L - g z)/(n+1:ℝ) :=
    S.survivorRefreshMean_eq_liveMean_sub_deleted n ω k f
  have he : (P-L)*population n = P-g z := by
    have h := (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mp hsum
    dsimp only [population] at h ⊢
    linarith only [h]
  change |P-L| ≤ _
  have hN : 0 < population n := by unfold population; positivity
  rw [le_div_iff₀ hN, ← abs_of_pos hN, ← abs_mul, he]
  have hP : |P| ≤ C := S.abs_survivorRefreshMean_le _ _ hb
  have hg : |g z| ≤ C := abs_refreshProduct_le M S.moves S.markov_moves _ hb z
  exact (abs_sub _ _).trans (by change |P|+|g z| ≤ _; linarith only [hP,hg])

end NestedSampling.RefreshSchedule
