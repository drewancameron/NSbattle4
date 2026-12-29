module

public import ParticlePlateauSimulatorFormula
public import ParticlePlateauUpdate
public import ParticlePlateauEvidence

/-! # Finite examples with persistent coordinates

The three bins have equal prior mass. The first two have the same score,
and the last one has score zero. An identity state transition illustrates
both the strict comparison and repeated rejections. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Plateau.Example
open Weights
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M}

def one : Weights 1 where
  p _ := 1
  pos _ := zero_lt_one
  total := by simp

theorem one_exact (P : RankPresentation S (Fin 1 × U)) (g : Fin 1 → ℝ)
    (H : ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M (Fin 1 × U) n) :
    one.error P H g n ζ = 0 := by
  have he : g = fun _ => g 0 := funext fun i => congrArg g (Subsingleton.elim i 0)
  rw [he, one.error_constant]

def thirds : Weights 3 where
  p _ := 1 / 3
  pos _ := by norm_num
  total := by norm_num [Fin.sum_univ_three]

def score (i : Fin 3) : ℝ := if i < 2 then 1 else 0

def start : U := ⟨0,le_rfl,zero_lt_one⟩

theorem edges : thirds.left 1 = 1 / 3 ∧ thirds.left 2 = 2 / 3 := by
  simp only [left, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [thirds]

theorem decode_edges :
    thirds.decode (1 / 3) = (1,start) ∧ thirds.decode (2 / 3) = (2,start) := by
  have h1 : thirds.rank (1,start) = 1 / 3 := by simp [rank, start, edges.1]
  have h2 : thirds.rank (2,start) = 2 / 3 := by simp [rank, start, edges.2]
  exact ⟨h1 ▸ thirds.decode_rank (1,start), h2 ▸ thirds.decode_rank (2,start)⟩

theorem score_tie : score 0 = score 1 ∧ score 1 = 1 ∧ score 2 = 0 := by
  norm_num [score]

theorem jumps : jump score 0 = 0 ∧ jump score 1 = 1 := by
  change score 0 - score 1 = 0 ∧ score 1 - score 2 = 1
  simp [score_tie.1, score_tie.2.1, score_tie.2.2]

theorem score_cut (x : Fin 3 × U) :
    score x.1 = if thirds.rank x < 2 / 3 then 1 else 0 := by
  have h := thirds.payoff_decomposition score x
  rw [Fin.sum_univ_two, jumps.1, jumps.2] at h
  change score x.1 = score 2 + (0 * _ + 1 * (if thirds.rank x < thirds.left 2 then 1 else 0)) at h
  simpa only [score_tie.2.2, edges.2, zero_mul, zero_add, one_mul] using h

def quarter : U := ⟨1/4,by norm_num,by norm_num⟩
def half : U := ⟨1/2,by norm_num,by norm_num⟩

/-- Every attempt is at the victim rank and every rejection retains the
seed's quarter-coordinate. With the next state's left endpoint as victim,
the very same proposal is accepted despite the equal scores. -/
theorem identity_walk (M : Model d) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S (Fin 3 × U)),
      P.Realizes thirds.prior thirds.comparison (fun _ => (Transition.identity thirds).kernel) ∧
      (∀ i : Fin M.T, P.draw i (0,quarter) (0,half) = (0,half)) ∧
      P.walk (P.likelihood (0,half)) (0,quarter) (fun _ => (0,half)) = (0,quarter) ∧
      ∀ i : Fin M.T, P.step i (P.likelihood (1,start)) (0,quarter) (0,half) = (0,half) := by
  obtain ⟨S,P,_,h,hD⟩ := thirds.exists_rowSimulator M (fun _ => Transition.identity thirds)
  have hd (i : Fin M.T) : P.draw i (0,quarter) (0,half) = (0,half) := by
    rw [hD]
    exact Transition.sampleRow_identity thirds 0 half
  refine ⟨S,P,h,hd,thirds.walk_rejected P h.2.1 _ _ _ (fun i => by rw [hd]),fun i => ?_⟩
  have hlt : thirds.rank (0,half) < thirds.rank (1,start) :=
    ((thirds.rank_lt_left_iff (0,half) 1).mpr (by decide)).trans_le
      (thirds.rank_bin (1,start)).1
  rw [thirds.step_rank P h.2.1, hd, ite_eq_left hlt]

end ParticleReview.Plateau.Example
