module

public import WordContraction
public import ComparisonSimplex
public import ShellConsequences

/-! # The physical test span under deterministic generators (G4.7 and G4.40) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m : ℕ}

/-- G4.7 as an extensional space of everywhere-defined physical tests. -/
def physicalWordSpan (M : Model d) (F : Fin m → Point d → ℝ) : Submodule ℝ (Point d → ℝ) :=
  Submodule.span ℝ {g | ∃ i w, g = wordTest M (F i) w}

/-- Finite sums of finite words on bounded Borel leaves are bounded and Borel. -/
theorem physicalWordSpan_measurable_bound (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) :
    Measurable g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C := by
  refine Submodule.span_induction (p := fun f _ => Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i,w,rfl⟩
    obtain ⟨C,b⟩ := bF i
    obtain ⟨hm,hb⟩ := wordTest_measurable_bound M (hF i) b w
    exact ⟨hm,C,hb⟩
  · exact ⟨measurable_const,0,fun _ => by simp⟩
  · rintro f g _ _ ⟨hf,B,b⟩ ⟨hg,C,c⟩
    exact ⟨hf.add hg,B+C,fun x => (abs_add_le ..).trans (add_le_add (b x) (c x))⟩
  · rintro a f _ ⟨hf,B,b⟩
    exact ⟨hf.const_mul _,|a| * B,fun x => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (b x) (abs_nonneg _))⟩

theorem wordOp_smul (M : Model d) (op : WordOp) (c : ℝ) (f : Point d → ℝ) :
    wordTest M (c • f) [op] = c • wordTest M f [op] := by
  have h (a : ℝ) (k : ℕ) : (attemptTest M a)^[k] (c • f) = c • ((attemptTest M a)^[k] f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih]
      funext x
      simp only [Pi.smul_apply,smul_eq_mul,attemptTest_eq_integral,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun e => by dsimp [attemptPayoff]; ring)
  funext x
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [wordTest,cutTest,h]
  | inflow a => by_cases hx : M.mass x < a <;> simp [wordTest,cutTest,hx,replacementTest,h]

theorem wordOp_add (M : Model d) (op : WordOp) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C) :
    wordTest M (f+g) [op] = wordTest M f [op] + wordTest M g [op] := by
  have hn : wordTest M (-g) [op] = -wordTest M g [op] := by
    simpa only [neg_one_smul] using wordOp_smul M op (-1) g
  have h := wordOp_sub M op hf hg.neg hb (fun x => (abs_neg (g x)).trans_le (hc x))
  change wordTest M (fun x => f x + g x) [op] = fun x => wordTest M f [op] x + wordTest M g [op] x
  simpa only [Pi.neg_apply,sub_neg_eq_add,hn] using h

/-- Prepending either physical letter preserves the span, with the same
strict values even when the new parameter coincides with a previous cut. -/
theorem wordOp_mem_physicalWordSpan (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (op : WordOp) {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) :
    wordTest M g [op] ∈ physicalWordSpan M F := by
  refine Submodule.span_induction (p := fun f _ => wordTest M f [op] ∈ physicalWordSpan M F) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i,w,rfl⟩
    apply Submodule.subset_span
    exact ⟨i,op::w,by cases op <;> rfl⟩
  · have h := wordOp_smul M op 0 (0 : Point d → ℝ)
    simp only [zero_smul] at h
    rw [h]; exact (physicalWordSpan M F).zero_mem
  · intro f g hf hg hp hq
    obtain ⟨fm,B,b⟩ := physicalWordSpan_measurable_bound M hF bF hf
    obtain ⟨gm,C,c⟩ := physicalWordSpan_measurable_bound M hF bF hg
    rw [wordOp_add M op fm gm b c]
    exact (physicalWordSpan M F).add_mem hp hq
  · intro a f _ hp
    rw [wordOp_smul]
    exact (physicalWordSpan M F).smul_mem a hp

private def generatorMass (s : ℝ) (hs : 0 ≤ s) : Icc (0:ℝ) 1 :=
  ⟨r s,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩

private theorem generator_eq_word_sub (M : Model d) {s : ℝ} (hs : 0 < s) (g : Point d → ℝ) :
    backwardGenerator M s g = wordTest M g [.inflow (generatorMass s hs.le)] -
      tau M (r s) g • wordTest M (fun _ => 1) [.cut (generatorMass s hs.le)] := by
  funext x
  by_cases h : M.mass x < r s <;> simp [backwardGenerator,hs.ne',wordTest,cutTest,generatorMass,h]

/-- Every nonnegative-time generator preserves the physical span. At time zero
the generator is zero and the identity requires no surface trace at one. -/
theorem backwardGenerator_mem_physicalWordSpan (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) {s : ℝ} (hs : 0 ≤ s)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) :
    backwardGenerator M s g ∈ physicalWordSpan M F := by
  rcases hs.eq_or_lt with he | hp
  · simp [← he,backwardGenerator,show (fun _ : Point d => (0:ℝ)) = 0 from rfl]
  rw [generator_eq_word_sub M hp]
  have hone : (fun _ : Point d => (1:ℝ)) ∈ physicalWordSpan M F :=
    Submodule.subset_span ⟨i₁,[],h₁.symm⟩
  exact (physicalWordSpan M F).sub_mem (wordOp_mem_physicalWordSpan M hF bF _ hg)
    ((physicalWordSpan M F).smul_mem _ (wordOp_mem_physicalWordSpan M hF bF _ hone))

/-- G4.40 extensional closure for every deterministic tuple. The input may
include coincidences and zero times; strict ordering is only needed for integration. -/
theorem orderedResponse_mem_physicalWordSpan (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) :
    orderedResponse M u g ∈ physicalWordSpan M F := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    have he : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    rw [he,orderedResponse_cons]
    exact backwardGenerator_mem_physicalWordSpan M hF bF i₁ h₁ (hu 0)
      (ih (Fin.tail u) (fun i => hu i.succ))

/-- A fixed G4.7 expansion, with an upper bound on depth and coefficient variation
and an allowed set of mass cutoffs. Equality is pointwise as physical functions. -/
def HasPhysicalWordExpansion (M : Model d) (F : Fin m → Point d → ℝ) (S : Set ℝ)
    (depth : ℕ) (B : ℝ) (g : Point d → ℝ) : Prop :=
  ∃ (p : ℕ) (j : Fin p → Fin m) (w : Fin p → List WordOp) (c : Fin p → ℝ),
    (∀ i, (w i).length ≤ depth) ∧ (∀ i op, op ∈ w i → (op.cutoff : ℝ) ∈ S) ∧
    (∑ i, |c i|) ≤ B ∧ g = ∑ i, c i • wordTest M (F (j i)) (w i)

private theorem wordOp_zero (M : Model d) (op : WordOp) : wordTest M 0 [op] = 0 := by
  simpa only [zero_smul] using wordOp_smul M op 0 (0 : Point d → ℝ)

private theorem wordOp_finsetSum {ι : Type*} (M : Model d) (op : WordOp) (I : Finset ι)
    (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i)) (b : ι → ℝ)
    (hb : ∀ i x, |f i x| ≤ b i) :
    wordTest M (∑ i ∈ I, f i) [op] = ∑ i ∈ I, wordTest M (f i) [op] := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using wordOp_zero M op
  | insert i s hi ih =>
    have hm : Measurable (∑ j ∈ s, f j) := by
      rw [show (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x from funext fun x => Finset.sum_apply ..]
      exact Finset.measurable_fun_sum _ (fun j _ => hf j)
    have hc (x) : |(∑ j ∈ s, f j) x| ≤ ∑ j ∈ s, b j := by
      rw [Finset.sum_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hb j x)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,wordOp_add M op (hf i) hm (hb i) hc,ih]

private theorem wordExpansion_step (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) {s : ℝ} (hs : 0 ≤ s) {S : Set ℝ}
    (hsS : r s ∈ S) {depth : ℕ} {B : ℝ} {g : Point d → ℝ}
    (hg : HasPhysicalWordExpansion M F S depth B g) :
    HasPhysicalWordExpansion M F S (depth+1) (2*B) (backwardGenerator M s g) := by
  obtain ⟨p,j,w,c,hw,hwS,hc,he⟩ := hg
  have hB : 0 ≤ B := (Finset.sum_nonneg (fun i _ => abs_nonneg (c i))).trans hc
  rcases hs.eq_or_lt with h | hs
  · refine ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),by simpa using (show 0 ≤ 2*B by positivity),?_⟩
    simp [← h,backwardGenerator,show (fun _ : Point d => (0:ℝ)) = 0 from rfl]
  let a := generatorMass s hs.le
  let op := WordOp.inflow a
  let E (i : Fin p) := wordTest M (F (j i)) (w i)
  have hE i := wordTest_measurable_bound M (hF (j i)) (bF (j i)) (w i)
  have heB (i : Fin p) (x) : |(c i • E i) x| ≤ |c i| := by
    exact (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left ((hE i).2 x) (abs_nonneg _)).trans_eq (mul_one _))
  have bg (x) : |g x| ≤ B := by
    rw [he,Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => heB i x).trans hc)
  have bt : |tau M (r s) g| ≤ B := abs_tau_le_of_unit M
    (surface_unit_of_model M _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩) bg
  let w' : Fin (p+1) → List WordOp := Fin.cons ([WordOp.cut a]) (fun i => op :: w i)
  let j' : Fin (p+1) → Fin m := Fin.cons i₁ j
  let c' : Fin (p+1) → ℝ := Fin.cons (-tau M (r s) g) c
  refine ⟨p+1,j',w',c',?_,?_,?_,?_⟩
  · exact Fin.cases (Nat.succ_le_succ (Nat.zero_le _)) (fun i => Nat.succ_le_succ (hw i))
  · refine Fin.cases ?_ ?_
    · intro v hv
      have hv' : v = WordOp.cut a := List.mem_singleton.mp hv
      exact hv' ▸ hsS
    · intro i v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact hsS
      · exact hwS i _ h
  · rw [Fin.sum_univ_succ]
    change |-tau M (r s) g| + ∑ i, |c i| ≤ 2*B
    rw [abs_neg]; linarith only [bt,hc]
  · have hsum : wordTest M g [op] = ∑ i, c i • wordTest M (F (j i)) (op::w i) := by
      rw [he,wordOp_finsetSum M op _ (fun i => c i • E i)
        (fun i => (hE i).1.const_mul _) (fun i => |c i|) heB]
      exact Finset.sum_congr rfl (fun i _ => wordOp_smul M op (c i) (E i))
    rw [generator_eq_word_sub M hs,Fin.sum_univ_succ]
    change wordTest M g [op] - tau M (r s) g • wordTest M (fun _ => 1) [.cut a] =
      -tau M (r s) g • wordTest M (F i₁) [.cut a] + ∑ i, c i • wordTest M (F (j i)) (op :: w i)
    rw [h₁,hsum,neg_smul]
    abel

/-- G4.40 with the explicit coefficient variation and depth. The only additional
cutoff locations allowed are the generator masses r(uᵢ), even at coincident tuples. -/
theorem orderedResponse_hasPhysicalWordExpansion (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i)
    {S : Set ℝ} {depth : ℕ} {B : ℝ} {g : Point d → ℝ} (hg : HasPhysicalWordExpansion M F S depth B g) :
    HasPhysicalWordExpansion M F (S ∪ range (fun i => r (u i))) (depth+k) (2^k*B) (orderedResponse M u g) := by
  suffices h : ∀ (q : ℕ) (v : Fin q → ℝ) (hv : ∀ i, 0 ≤ v i) (A : Set ℝ), S ⊆ A →
      (∀ i, r (v i) ∈ A) → HasPhysicalWordExpansion M F A (depth+q) (2^q*B) (orderedResponse M v g) from
    h k u hu _ subset_union_left (fun i => Or.inr ⟨i,rfl⟩)
  intro q
  induction q with
  | zero =>
    intro v _ A hS _
    obtain ⟨p,j,w,c,hw,hcut,hc,he⟩ := hg
    simpa only [orderedResponse,List.finRange_zero,List.foldr_nil,Nat.add_zero,pow_zero,one_mul] using
      (show HasPhysicalWordExpansion M F A depth B g from
        ⟨p,j,w,c,hw,fun i op hop => hS (hcut i op hop),hc,he⟩)
  | succ q ih =>
    intro v hv A hS ha
    have h := ih (Fin.tail v) (fun i => hv i.succ) A hS (fun i => ha i.succ)
    have step := wordExpansion_step M hF bF i₁ h₁ (hv 0) (ha 0) h
    have he : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [he,orderedResponse_cons]
    simpa only [Nat.add_assoc,pow_succ',mul_assoc] using step

/-- The envelope of a composition is controlled directly by the envelope of its
input for every nonnegative tuple, including tuples with zero entries. -/
theorem abs_orderedResponse_le_nonnegative_times (M : Model d) {k : ℕ} (u : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ u i) {f : Point d → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : Point d) :
    |orderedResponse M u f x| ≤ 2^k*C := by
  induction k generalizing x with
  | zero => simpa [orderedResponse] using hC x
  | succ k ih =>
    have hb := ih (Fin.tail u) (fun i => hu i.succ)
    have he : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    rw [he,orderedResponse_cons,pow_succ',mul_assoc]
    rcases (hu 0).eq_or_lt with h | h
    · have hc := (abs_nonneg _).trans (hC x)
      simp only [backwardGenerator,h.symm,ite_true,abs_zero]
      positivity
    · exact abs_backwardGenerator_le M _ hb (abs_tau_le_of_unit M (surface_unit_of_model M _
        ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)⟩) hb) x

/-- A zero-time generator annihilates the whole fixed physical composition,
including when it is an inner letter. -/
theorem orderedResponse_eq_zero_of_time_zero (M : Model d) {k : ℕ} (u : Fin k → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hz : ∃ i, u i = 0) (f : Point d → ℝ) :
    orderedResponse M u f = 0 := by
  induction k with
  | zero => obtain ⟨i,_⟩ := hz; exact Fin.elim0 i
  | succ k ih =>
    have he : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    rw [he,orderedResponse_cons]
    by_cases h : u 0 = 0
    · simp [backwardGenerator,h,show (fun _ : Point d => (0:ℝ)) = 0 from rfl]
    · obtain ⟨i,hi⟩ := hz
      have ht : ∃ j, Fin.tail u j = 0 := by
        cases i using Fin.cases with
        | zero => exact (h hi).elim
        | succ i => exact ⟨i,hi⟩
      rw [ih (Fin.tail u) (fun j => hu j.succ) ht, generator_eq_word_sub M (lt_of_le_of_ne (hu 0) (Ne.symm h)),
        wordOp_zero]
      simp [tau]

/-- Fixing a representation of a member of G4.7 supplies a finite set of cutoff
locations, a finite depth, and a finite coefficient variation for G4.40. -/
theorem mem_physicalWordSpan_iff_hasPhysicalWordExpansion (M : Model d)
    {F : Fin m → Point d → ℝ} {g : Point d → ℝ} :
    g ∈ physicalWordSpan M F ↔ ∃ (S : Finset ℝ) (depth : ℕ) (B : ℝ),
      HasPhysicalWordExpansion M F S depth B g := by
  classical
  constructor
  · intro hg
    let v (p : Fin m × List WordOp) := wordTest M (F p.1) p.2
    have hs : {f | ∃ i w, f = wordTest M (F i) w} = range v := by
      ext f
      constructor
      · rintro ⟨i,w,rfl⟩; exact ⟨(i,w),rfl⟩
      · rintro ⟨⟨i,w⟩,rfl⟩; exact ⟨i,w,rfl⟩
    unfold physicalWordSpan at hg
    rw [hs] at hg
    obtain ⟨l,hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    let e := (Fintype.equivFin ↥l.support).symm
    let j (i : Fin (Fintype.card ↥l.support)) := (e i).val.1
    let w (i : Fin (Fintype.card ↥l.support)) := (e i).val.2
    let c (i : Fin (Fintype.card ↥l.support)) := l (e i)
    let S := Finset.univ.biUnion (fun i => (w i).toFinset.image (fun op => (op.cutoff:ℝ)))
    refine ⟨S,Finset.univ.sup (fun i => (w i).length), ∑ i, |c i|,
      _,j,w,c,fun i => Finset.le_sup (f := fun i => (w i).length) (Finset.mem_univ i),?_,le_rfl,?_⟩
    · intro i op hop
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨op,List.mem_toFinset.mpr hop,rfl⟩⟩
    · rw [← hl]
      change (∑ i ∈ l.support, l i • v i) = ∑ i, l (e i) • v (e i)
      rw [e.sum_comp (fun i => l i.val • v i.val)]
      exact (Finset.sum_coe_sort l.support (fun i => l i • v i)).symm
  · rintro ⟨S,depth,B,p,j,w,c,_,_,_,rfl⟩
    exact (physicalWordSpan M F).sum_mem fun i _ => (physicalWordSpan M F).smul_mem _
      (Submodule.subset_span ⟨j i,w i,rfl⟩)

end NestedSampling
