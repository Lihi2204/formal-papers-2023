module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arroyuelo, Adrián Gómez-Brandón,
   Gonzalo Navarro, "Evaluating Regular Path Queries on Compressed Adjacency Matrices",
   arXiv:2307.14930, https://arxiv.org/abs/2307.14930. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14930.BooleanMatrix

/-!
# Restricted Closure Iterations and Fused Closure-Product Algorithms

Formalizes the restricted transitive-closure algorithms of Section 4.5 (`main.tex:272-279`),
closure non-inheritance counterexamples (`main.tex:313`), and fused closure-product iterations
of Section 4.6 (`main.tex:315`) from Arroyuelo, Gómez-Brandón, and Navarro
(*Evaluating Regular Path Queries on Compressed Adjacency Matrices*, `arXiv:2307.14930`).

## Main definitions

* `leftClosureStep`, `rightClosureStep`: linear accumulation steps `S ↦ S + A × S` and
  `S ↦ S + S × B`.
* `colTransClosureIter`, `colReflTransClosureIter`, `rowTransClosureIter`,
  `rowReflTransClosureIter`: row- and column-restricted closure iterations (`main.tex:273-279`).
* `fusedLeftTransColIter`, `fusedLeftReflTransColIter`, `fusedRightTransRowIter`,
  `fusedRightReflTransRowIter`: fused iterations for `A⁺ × B⟨c⟩`, `A* × B⟨c⟩`,
  `⟨r⟩A × B⁺`, and `⟨r⟩A × B*` (`main.tex:315`).

## Main results

* `exists_cellRestrict_bReflTransClosure_ne`, `exists_cellRestrict_bTransClosure_ne`:
  counterexamples proving closures do not inherit cell restrictions (`main.tex:313`).
* Exact partial-sum invariants, row/column sparsity invariants, `|V|`-step termination,
  and fixed-point early-exit soundness for all restricted and fused closure algorithms.
-/

public section

namespace Papers.arxiv_2307_14930

/-- Closures do NOT inherit cell restrictions (`main.tex:313`):
there exists a 3-vertex matrix `A` with `⟨0⟩A*⟨2⟩ ≠ (⟨0⟩A⟨2⟩)*`. -/
public theorem exists_cellRestrict_bReflTransClosure_ne :
    ∃ (A : BoolMatrix (Fin 3)) (r c : Fin 3),
      cellRestrict r c (bReflTransClosure A) ≠ bReflTransClosure (cellRestrict r c A) := by
  let A : BoolMatrix (Fin 3) :=
    Matrix.of fun i j ↦ (i == 0 && j == 1) || (i == 1 && j == 2)
  refine ⟨A, 0, 2, ?_⟩
  intro hEq
  have hL : cellRestrict 0 2 (bReflTransClosure A) 0 2 = true := by
    rw [cellRestrict_eq_true_iff, bReflTransClosure_eq_true_iff_reflTransGen]
    refine ⟨rfl, ?_, rfl⟩
    have h01 : toRel A 0 1 := by rw [toRel_iff]; decide
    have h12 : toRel A 1 2 := by rw [toRel_iff]; decide
    exact (Relation.ReflTransGen.single h01).trans (Relation.ReflTransGen.single h12)
  have hR : bReflTransClosure (cellRestrict 0 2 A) 0 2 = false := by
    apply Bool.eq_false_of_not_eq_true
    rw [bReflTransClosure_eq_true_iff_reflTransGen]
    intro h
    have hzero : cellRestrict 0 2 A = bZero := by
      rw [boolMatrix_ext_iff]
      intro i j
      simp only [cellRestrict_eq_true_iff, bZero_apply, Bool.false_eq_true, iff_false, not_and]
      rintro rfl hA rfl
      simp [A] at hA
    rw [hzero] at h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h02 | ht
    · exact absurd h02 (by decide)
    · rcases Relation.TransGen.head'_iff.mp ht with ⟨m, hm, _⟩
      rw [toRel_iff, bZero_apply] at hm
      exact absurd hm (by decide)
  rw [hEq] at hL
  exact absurd (hL.symm.trans hR) (by decide)

/-- Positive closures do NOT inherit cell restrictions (`main.tex:313`):
there exists a 3-vertex matrix `A` with `⟨0⟩A⁺⟨2⟩ ≠ (⟨0⟩A⟨2⟩)⁺`. -/
public theorem exists_cellRestrict_bTransClosure_ne :
    ∃ (A : BoolMatrix (Fin 3)) (r c : Fin 3),
      cellRestrict r c (bTransClosure A) ≠ bTransClosure (cellRestrict r c A) := by
  let A : BoolMatrix (Fin 3) :=
    Matrix.of fun i j ↦ (i == 0 && j == 1) || (i == 1 && j == 2)
  refine ⟨A, 0, 2, ?_⟩
  intro hEq
  have hL : cellRestrict 0 2 (bTransClosure A) 0 2 = true := by
    rw [cellRestrict_eq_true_iff, bTransClosure_eq_true_iff_transGen]
    refine ⟨rfl, ?_, rfl⟩
    have h01 : toRel A 0 1 := by rw [toRel_iff]; decide
    have h12 : toRel A 1 2 := by rw [toRel_iff]; decide
    exact (Relation.TransGen.single h01).trans (Relation.TransGen.single h12)
  have hR : bTransClosure (cellRestrict 0 2 A) 0 2 = false := by
    apply Bool.eq_false_of_not_eq_true
    rw [bTransClosure_eq_true_iff_transGen]
    intro ht
    rcases Relation.TransGen.head'_iff.mp ht with ⟨m, hm, _⟩
    rw [toRel_iff, cellRestrict_eq_true_iff] at hm
    rcases hm with ⟨_, hA, rfl⟩
    simp [A] at hA
  rw [hEq] at hL
  exact absurd (hL.symm.trans hR) (by decide)

section RestrictedClosureIters

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One left-multiplication accumulation step `S ↦ S + A × S` used by column-restricted and
fused left-closure iterations (`main.tex:274, 315`). -/
public def leftClosureStep (A S : BoolMatrix V) : BoolMatrix V :=
  bAdd S (bMul A S)

/-- One right-multiplication accumulation step `S ↦ S + S × B` used by row-restricted and
fused right-closure iterations (`main.tex:275, 315`). -/
public def rightClosureStep (B S : BoolMatrix V) : BoolMatrix V :=
  bAdd S (bMul S B)

/-- Exact partial-sum formula for `k` iterations of `S ↦ S + A × S`:
`(leftClosureStep A)^[k] S₀ = (∑_{j=0}^k A^j) × S₀`. -/
public theorem iterate_leftClosureStep_eq (A S₀ : BoolMatrix V) (k : ℕ) :
    (leftClosureStep A)^[k] S₀ =
      bMul (bFinsetSum (Finset.Icc 0 k) (bPow A)) S₀ := by
  induction k with
  | zero =>
    rw [boolMatrix_ext_iff]
    intro i j
    simp [bMul_eq_true_iff, bFinsetSum_eq_true_iff, bId_eq_true_iff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, leftClosureStep]
    rw [boolMatrix_ext_iff]
    intro i j
    simp only [bAdd_eq_true_iff, bMul_eq_true_iff, bFinsetSum_eq_true_iff]
    constructor
    · rintro (⟨u, ⟨m, hm, hpow⟩, hS⟩ | ⟨w, hA, u, ⟨m, hm, hpow⟩, hS⟩)
      · rw [Finset.mem_Icc] at hm
        exact ⟨u, ⟨m, Finset.mem_Icc.mpr ⟨hm.1, Nat.le_succ_of_le hm.2⟩, hpow⟩, hS⟩
      · rw [Finset.mem_Icc] at hm
        refine ⟨u, ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.succ_le_succ hm.2⟩, ?_⟩, hS⟩
        rw [bPow_succ', bMul_eq_true_iff]
        exact ⟨w, hA, hpow⟩
    · rintro ⟨u, ⟨m, hm, hpow⟩, hS⟩
      rw [Finset.mem_Icc] at hm
      cases m with
      | zero =>
        exact Or.inl ⟨u, ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, hpow⟩, hS⟩
      | succ m' =>
        rw [bPow_succ', bMul_eq_true_iff] at hpow
        rcases hpow with ⟨w, hA, hpow'⟩
        exact Or.inr ⟨w, hA, u, ⟨m', Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hpow'⟩, hS⟩

/-- Exact partial-sum formula for `k` iterations of `S ↦ S + S × B`:
`(rightClosureStep B)^[k] S₀ = S₀ × (∑_{j=0}^k B^j)`. -/
public theorem iterate_rightClosureStep_eq (B S₀ : BoolMatrix V) (k : ℕ) :
    (rightClosureStep B)^[k] S₀ =
      bMul S₀ (bFinsetSum (Finset.Icc 0 k) (bPow B)) := by
  induction k with
  | zero =>
    rw [boolMatrix_ext_iff]
    intro i j
    simp [bMul_eq_true_iff, bFinsetSum_eq_true_iff, bId_eq_true_iff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rightClosureStep]
    rw [boolMatrix_ext_iff]
    intro i j
    simp only [bAdd_eq_true_iff, bMul_eq_true_iff, bFinsetSum_eq_true_iff]
    constructor
    · rintro (⟨u, hS, ⟨m, hm, hpow⟩⟩ | ⟨w, ⟨u, hS, ⟨m, hm, hpow⟩⟩, hB⟩)
      · rw [Finset.mem_Icc] at hm
        exact ⟨u, hS, ⟨m, Finset.mem_Icc.mpr ⟨hm.1, Nat.le_succ_of_le hm.2⟩, hpow⟩⟩
      · rw [Finset.mem_Icc] at hm
        refine ⟨u, hS, ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.succ_le_succ hm.2⟩, ?_⟩⟩
        rw [bPow_succ, bMul_eq_true_iff]
        exact ⟨w, hpow, hB⟩
    · rintro ⟨u, hS, ⟨m, hm, hpow⟩⟩
      rw [Finset.mem_Icc] at hm
      cases m with
      | zero =>
        exact Or.inl ⟨u, hS, ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, hpow⟩⟩
      | succ m' =>
        rw [bPow_succ, bMul_eq_true_iff] at hpow
        rcases hpow with ⟨w, hpow', hB⟩
        exact Or.inr ⟨w, ⟨u, hS, ⟨m', Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hpow'⟩⟩, hB⟩

/-- For any `k ≥ |V|`, `∑_{j=0}^k A^j = A*`. -/
public theorem bFinsetSum_zero_eq_bReflTransClosure (A : BoolMatrix V) {k : ℕ}
    (hk : Fintype.card V ≤ k) :
    bFinsetSum (Finset.Icc 0 k) (bPow A) = bReflTransClosure A := by
  rw [boolMatrix_ext_iff]
  intro i j
  rw [bFinsetSum_eq_true_iff, bReflTransClosure_eq_bAdd, bAdd_eq_true_iff, bId_eq_true_iff]
  constructor
  · rintro ⟨m, _, hpow⟩
    cases m with
    | zero =>
      rw [bPow_zero, bId_eq_true_iff] at hpow
      exact Or.inl hpow
    | succ m' =>
      exact Or.inr (bPow_le_bTransClosure A (Nat.succ_pos m') i j hpow)
  · rintro (rfl | hT)
    · exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, by simp [bId_eq_true_iff]⟩
    · rw [bTransClosure_eq_bFinsetSum, bFinsetSum_eq_true_iff] at hT
      rcases hT with ⟨m, hm, hpow⟩
      rw [Finset.mem_Icc] at hm
      exact ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans hm.2 hk⟩, hpow⟩

/-- Fixed-point characterization for `leftClosureStep`: if `S + A × S = S` and `S₀ ≤ S`,
then `A* × S₀ ≤ S`. -/
public theorem bMul_bReflTransClosure_le_of_leftFixed {A S₀ S : BoolMatrix V}
    (h0 : bLe S₀ S) (hfix : leftClosureStep A S = S) :
    bLe (bMul (bReflTransClosure A) S₀) S := by
  intro i j h
  rw [bMul_eq_true_iff] at h
  rcases h with ⟨k, hstar, hS0⟩
  rw [bReflTransClosure_eq_true_iff_reflTransGen] at hstar
  have hstep : bLe (bMul A S) S := by
    rw [bLe_iff_bAdd_eq_right, bAdd_comm]
    exact hfix
  induction hstar using Relation.ReflTransGen.head_induction_on with
  | refl => exact h0 _ _ hS0
  | head hA _ ih =>
    apply hstep
    rw [bMul_eq_true_iff]
    exact ⟨_, hA, ih⟩

/-- Fixed-point characterization for `rightClosureStep`: if `S + S × B = S` and `S₀ ≤ S`,
then `S₀ × B* ≤ S`. -/
public theorem bMul_bReflTransClosure_le_of_rightFixed {B S₀ S : BoolMatrix V}
    (h0 : bLe S₀ S) (hfix : rightClosureStep B S = S) :
    bLe (bMul S₀ (bReflTransClosure B)) S := by
  intro i j h
  rw [bMul_eq_true_iff] at h
  rcases h with ⟨k, hS0, hstar⟩
  rw [bReflTransClosure_eq_true_iff_reflTransGen] at hstar
  have hstep : bLe (bMul S B) S := by
    rw [bLe_iff_bAdd_eq_right, bAdd_comm]
    exact hfix
  induction hstar with
  | refl => exact h0 _ _ hS0
  | tail _ hB ih =>
    apply hstep
    rw [bMul_eq_true_iff]
    exact ⟨_, ih, hB⟩

/-- Column-restricted positive closure iteration for `A⁺⟨c⟩` (Section 4.5, `main.tex:273-274`). -/
public def colTransClosureIter (A : BoolMatrix V) (c : V) (k : ℕ) : BoolMatrix V :=
  (leftClosureStep A)^[k] (colRestrict c (bAdd bZero A))

/-- Column-restricted reflexive-transitive closure iteration for `A*⟨c⟩`
(Section 4.5, `main.tex:274`). -/
public def colReflTransClosureIter (A : BoolMatrix V) (c : V) (k : ℕ) : BoolMatrix V :=
  (leftClosureStep A)^[k] (colRestrict c (bAdd bId A))

/-- Row-restricted positive closure iteration for `⟨r⟩A⁺` (Section 4.5, `main.tex:275`). -/
public def rowTransClosureIter (A : BoolMatrix V) (r : V) (k : ℕ) : BoolMatrix V :=
  (rightClosureStep A)^[k] (rowRestrict r (bAdd A bZero))

/-- Row-restricted reflexive-transitive closure iteration for `⟨r⟩A*`
(Section 4.5, `main.tex:275`). -/
public def rowReflTransClosureIter (A : BoolMatrix V) (r : V) (k : ℕ) : BoolMatrix V :=
  (rightClosureStep A)^[k] (rowRestrict r (bAdd bId A))

/-- Column sparsity invariant: every iterate of `colTransClosureIter` has nonzero entries
only in column `c` (`main.tex:274`). -/
public theorem colTransClosureIter_colRestrict (A : BoolMatrix V) (c : V) (k : ℕ) :
    colRestrict c (colTransClosureIter A c k) = colTransClosureIter A c k := by
  rw [colTransClosureIter, iterate_leftClosureStep_eq, colRestrict_bMul, colRestrict_idem]

/-- Column sparsity invariant for `colReflTransClosureIter` (`main.tex:274`). -/
public theorem colReflTransClosureIter_colRestrict (A : BoolMatrix V) (c : V) (k : ℕ) :
    colRestrict c (colReflTransClosureIter A c k) = colReflTransClosureIter A c k := by
  rw [colReflTransClosureIter, iterate_leftClosureStep_eq, colRestrict_bMul, colRestrict_idem]

/-- Row sparsity invariant for `rowTransClosureIter` (`main.tex:275`). -/
public theorem rowTransClosureIter_rowRestrict (A : BoolMatrix V) (r : V) (k : ℕ) :
    rowRestrict r (rowTransClosureIter A r k) = rowTransClosureIter A r k := by
  rw [rowTransClosureIter, iterate_rightClosureStep_eq, rowRestrict_bMul, rowRestrict_idem]

/-- Row sparsity invariant for `rowReflTransClosureIter` (`main.tex:275`). -/
public theorem rowReflTransClosureIter_rowRestrict (A : BoolMatrix V) (r : V) (k : ℕ) :
    rowRestrict r (rowReflTransClosureIter A r k) = rowReflTransClosureIter A r k := by
  rw [rowReflTransClosureIter, iterate_rightClosureStep_eq, rowRestrict_bMul, rowRestrict_idem]

/-- Correctness and `|V|`-iteration termination of column-restricted positive closure
(`main.tex:273-277`). -/
public theorem colTransClosureIter_eq_colRestrict_bTransClosure (A : BoolMatrix V) (c : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    colTransClosureIter A c k = colRestrict c (bTransClosure A) := by
  rw [colTransClosureIter, bZero_bAdd, iterate_leftClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure A hk, ← colRestrict_bMul,
    ← bTransClosure_eq_bMul_bReflTransClosure]

/-- Early fixed-point soundness of `colTransClosureIter` (`main.tex:274`). -/
public theorem colTransClosureIter_eq_of_fixed (A : BoolMatrix V) (c : V) (k : ℕ)
    (hfix : leftClosureStep A (colTransClosureIter A c k) = colTransClosureIter A c k) :
    colTransClosureIter A c k = colRestrict c (bTransClosure A) := by
  apply bLe_antisymm
  · rw [colTransClosureIter, bZero_bAdd, iterate_leftClosureStep_eq, ← colRestrict_bMul]
    intro i j h
    rw [colRestrict_eq_true_iff] at h ⊢
    refine ⟨?_, h.2⟩
    rw [bMul_eq_true_iff] at h
    rcases h.1 with ⟨u, hsum, hA⟩
    rw [bFinsetSum_eq_true_iff] at hsum
    rcases hsum with ⟨m, _, hpow⟩
    have hpow' : bPow A (m + 1) i j = true := by
      rw [bPow_succ, bMul_eq_true_iff]
      exact ⟨u, hpow, hA⟩
    exact bPow_le_bTransClosure A (Nat.succ_pos m) i j hpow'
  · rw [bTransClosure_eq_bMul_bReflTransClosure, colRestrict_bMul]
    apply bMul_bReflTransClosure_le_of_leftFixed _ hfix
    rw [colTransClosureIter, bZero_bAdd, iterate_leftClosureStep_eq]
    intro i j h
    rw [bMul_eq_true_iff]
    exact ⟨i, (bFinsetSum_eq_true_iff _ _ _ _).mpr
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, by simp [bId_eq_true_iff]⟩, h⟩

/-- Correctness and `|V|`-iteration termination of column-restricted reflexive-transitive closure
(`main.tex:274, 277`). -/
public theorem colReflTransClosureIter_eq_colRestrict_bReflTransClosure (A : BoolMatrix V) (c : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    colReflTransClosureIter A c k = colRestrict c (bReflTransClosure A) := by
  rw [colReflTransClosureIter, iterate_leftClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure A hk, ← colRestrict_bMul, bMul_bAdd, bMul_bId,
    ← bTransClosure_eq_bMul_bReflTransClosure]
  have hle : bLe (bTransClosure A) (bReflTransClosure A) := by
    intro i j h
    rw [bReflTransClosure_eq_bAdd, bAdd_eq_true_iff]
    exact Or.inr h
  rw [bAdd_comm, bLe_iff_bAdd_eq_right.mp hle]

/-- Correctness and `|V|`-iteration termination of row-restricted positive closure
(`main.tex:275, 277`). -/
public theorem rowTransClosureIter_eq_rowRestrict_bTransClosure (A : BoolMatrix V) (r : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    rowTransClosureIter A r k = rowRestrict r (bTransClosure A) := by
  rw [rowTransClosureIter, bAdd_bZero, iterate_rightClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure A hk, ← rowRestrict_bMul,
    ← bTransClosure_eq_bMul_left_bReflTransClosure]

/-- Early fixed-point soundness of `rowTransClosureIter` (`main.tex:275`). -/
public theorem rowTransClosureIter_eq_of_fixed (A : BoolMatrix V) (r : V) (k : ℕ)
    (hfix : rightClosureStep A (rowTransClosureIter A r k) = rowTransClosureIter A r k) :
    rowTransClosureIter A r k = rowRestrict r (bTransClosure A) := by
  apply bLe_antisymm
  · rw [rowTransClosureIter, bAdd_bZero, iterate_rightClosureStep_eq, ← rowRestrict_bMul]
    intro i j h
    rw [rowRestrict_eq_true_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [bMul_eq_true_iff] at h
    rcases h.2 with ⟨u, hA, hsum⟩
    rw [bFinsetSum_eq_true_iff] at hsum
    rcases hsum with ⟨m, _, hpow⟩
    have hpow' : bPow A (m + 1) i j = true := by
      rw [bPow_succ', bMul_eq_true_iff]
      exact ⟨u, hA, hpow⟩
    exact bPow_le_bTransClosure A (Nat.succ_pos m) i j hpow'
  · rw [bTransClosure_eq_bMul_left_bReflTransClosure, rowRestrict_bMul]
    apply bMul_bReflTransClosure_le_of_rightFixed _ hfix
    rw [rowTransClosureIter, bAdd_bZero, iterate_rightClosureStep_eq]
    intro i j h
    rw [bMul_eq_true_iff]
    exact ⟨j, h, (bFinsetSum_eq_true_iff _ _ _ _).mpr
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩, by simp [bId_eq_true_iff]⟩⟩

/-- Correctness and `|V|`-iteration termination of row-restricted reflexive-transitive closure
(`main.tex:275, 277`). -/
public theorem rowReflTransClosureIter_eq_rowRestrict_bReflTransClosure (A : BoolMatrix V) (r : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    rowReflTransClosureIter A r k = rowRestrict r (bReflTransClosure A) := by
  rw [rowReflTransClosureIter, iterate_rightClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure A hk, ← rowRestrict_bMul, bAdd_bMul, bId_bMul,
    ← bTransClosure_eq_bMul_left_bReflTransClosure]
  have hle : bLe (bTransClosure A) (bReflTransClosure A) := by
    intro i j h
    rw [bReflTransClosure_eq_bAdd, bAdd_eq_true_iff]
    exact Or.inr h
  rw [bAdd_comm, bLe_iff_bAdd_eq_right.mp hle]

/-- Early cell-exit soundness (`main.tex:279`): if entry `(r, c)` becomes `true` at any step
`k` of `colTransClosureIter`, then `(A⁺) r c = true`. -/
public theorem bTransClosure_of_colTransClosureIter_cell (A : BoolMatrix V) (r c : V) (k : ℕ)
    (h : colTransClosureIter A c k r c = true) : bTransClosure A r c = true := by
  rw [colTransClosureIter, bZero_bAdd, iterate_leftClosureStep_eq, ← colRestrict_bMul,
    colRestrict_eq_true_iff, bMul_eq_true_iff] at h
  rcases h.1 with ⟨u, hsum, hA⟩
  rw [bFinsetSum_eq_true_iff] at hsum
  rcases hsum with ⟨m, _, hpow⟩
  have hpow' : bPow A (m + 1) r c = true := by
    rw [bPow_succ, bMul_eq_true_iff]
    exact ⟨u, hpow, hA⟩
  exact bPow_le_bTransClosure A (Nat.succ_pos m) r c hpow'

/-- Fused iteration for `A⁺ × B⟨c⟩` starting from `S₀ = A × B⟨c⟩`
(Section 4.6, `main.tex:315`). -/
public def fusedLeftTransColIter (A B : BoolMatrix V) (c : V) (k : ℕ) : BoolMatrix V :=
  (leftClosureStep A)^[k] (bMul A (colRestrict c B))

/-- Fused iteration for `A* × B⟨c⟩` starting from `S₀ = (E + B)⟨c⟩`
(Section 4.6, `main.tex:315`). -/
public def fusedLeftReflTransColIter (A B : BoolMatrix V) (c : V) (k : ℕ) : BoolMatrix V :=
  (leftClosureStep A)^[k] (colRestrict c (bAdd bZero B))

/-- Fused iteration for `⟨r⟩A × B⁺` starting from `S₀ = (⟨r⟩A) × B`
(Section 4.6, `main.tex:315`). -/
public def fusedRightTransRowIter (A B : BoolMatrix V) (r : V) (k : ℕ) : BoolMatrix V :=
  (rightClosureStep B)^[k] (bMul (rowRestrict r A) B)

/-- Fused iteration for `⟨r⟩A × B*` starting from `S₀ = ⟨r⟩(A + E)`
(Section 4.6, `main.tex:315`). -/
public def fusedRightReflTransRowIter (A B : BoolMatrix V) (r : V) (k : ℕ) : BoolMatrix V :=
  (rightClosureStep B)^[k] (rowRestrict r (bAdd A bZero))

/-- Sparsity invariant for `fusedLeftTransColIter`: nonzero entries stay in column `c`. -/
public theorem fusedLeftTransColIter_colRestrict (A B : BoolMatrix V) (c : V) (k : ℕ) :
    colRestrict c (fusedLeftTransColIter A B c k) = fusedLeftTransColIter A B c k := by
  rw [fusedLeftTransColIter, iterate_leftClosureStep_eq, colRestrict_bMul, colRestrict_bMul,
    colRestrict_idem]

/-- Correctness of the fused iteration for `A⁺ × B⟨c⟩` (`main.tex:315`). -/
public theorem fusedLeftTransColIter_eq (A B : BoolMatrix V) (c : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    fusedLeftTransColIter A B c k = colRestrict c (bMul (bTransClosure A) B) := by
  rw [fusedLeftTransColIter, iterate_leftClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure A hk, ← bMul_assoc,
    ← bTransClosure_eq_bMul_bReflTransClosure, colRestrict_bMul]

/-- Correctness of the fused iteration for `A* × B⟨c⟩` (`main.tex:315`). -/
public theorem fusedLeftReflTransColIter_eq (A B : BoolMatrix V) (c : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    fusedLeftReflTransColIter A B c k = colRestrict c (bMul (bReflTransClosure A) B) := by
  rw [fusedLeftReflTransColIter, bZero_bAdd, iterate_leftClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure A hk, colRestrict_bMul]

/-- Correctness of the fused iteration for `⟨r⟩A × B⁺` (`main.tex:315`). -/
public theorem fusedRightTransRowIter_eq (A B : BoolMatrix V) (r : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    fusedRightTransRowIter A B r k = rowRestrict r (bMul A (bTransClosure B)) := by
  rw [fusedRightTransRowIter, iterate_rightClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure B hk, bMul_assoc,
    ← bTransClosure_eq_bMul_left_bReflTransClosure, rowRestrict_bMul]

/-- Correctness of the fused iteration for `⟨r⟩A × B*` (`main.tex:315`). -/
public theorem fusedRightReflTransRowIter_eq (A B : BoolMatrix V) (r : V)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    fusedRightReflTransRowIter A B r k = rowRestrict r (bMul A (bReflTransClosure B)) := by
  rw [fusedRightReflTransRowIter, bAdd_bZero, iterate_rightClosureStep_eq,
    bFinsetSum_zero_eq_bReflTransClosure B hk, rowRestrict_bMul]

end RestrictedClosureIters

end Papers.arxiv_2307_14930
