module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v1), https://arxiv.org/abs/2303.09398v1.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2303_09398.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# General Results on Cycle Matrices, Asymmetry, and Determinants

This module formalizes Section 2 Part 1 (`sec_gen_results.tex`,
lines 25--89) of Arpan Kanrar and Saikat Panja, *Cycle matrices: A combinatorial approach to the
solutions of Quantum Yang-Baxter Equations* (`arXiv:2303.09398v1`), scoped inside
`Papers.arxiv_2303_09398`:

- **Non-emptiness and strict off-diagonal asymmetry**: non-emptiness of `CycleMatrix n`
  (`instNonemptyCycleMatrix`, `cycleMatrix_nonempty`), strict off-diagonal distinctness
  $M_{i,j} \neq M_{j,i}$ (`CycleMatrix.entry_ne_of_ne`, `CycleMatrix.intMatrix_entry_ne_of_ne`),
  and exact symmetry characterization $M \text{ symmetric} \iff n \le 1$
  (`CycleMatrix.not_isSymm_toMatrix`, `CycleMatrix.not_isSymm_intMatrix`,
  `CycleMatrix.isSymm_toMatrix_of_le_one`, `CycleMatrix.isSymm_intMatrix_of_le_one`,
  `CycleMatrix.isSymm_toMatrix_iff`, `CycleMatrix.isSymm_intMatrix_iff`).
- **Intransitive polynomial determinants and indecomposability criterion**: vanishing of
  $\det(X_{g_i(j)}) = 0$ in $R[x_1, \ldots, x_n]$ over any commutative ring $R$ when
  $G \le \mathfrak{S}_n$ acts intransitively (`det_mvPolynomial_eq_zero_of_not_isPretransitive`,
  `exists_intransitive_subgroup_det_zero`), vanishing of polynomial and integer determinants for
  non-indecomposable and decomposable cycle matrices
  (`CycleMatrix.det_mvPolynomial_eq_zero_of_not_isIndecomposable`,
  `CycleMatrix.det_intMatrix_eq_zero_of_not_isIndecomposable`,
  `CycleMatrix.det_intMatrix_eq_zero_of_isDecomposable`), and the sufficient condition
  $\det(M) \neq 0 \implies \text{indecomposable}$ for $0 < n$
  (`CycleMatrix.isIndecomposable_of_det_ne_zero`,
  `CycleMatrix.isIndecomposable_of_det_mvPolynomial_ne_zero`).
- **$8 \times 8$ determinant benchmarks**: the singular indecomposable $8 \times 8$ witness
  `exampleEightDetZero` ($\det = 0$, refuting the converse of the determinant criterion) and the
  nonsingular indecomposable $8 \times 8$ witness `exampleEightDetNonzero` ($\det = -147456$).

## Source correspondence

- Existence of cycle matrices with prescribed diagonal (`sec_gen_results.tex`,
  lines 25--39): `CycleMatrix.exists_diagPerm_eq` (in `Basic.lean`), `instNonemptyCycleMatrix`,
  `cycleMatrix_nonempty`.
- Off-diagonal asymmetry and non-symmetry (`sec_gen_results.tex`, lines 40--51):
  `CycleMatrix.entry_ne_of_ne`, `CycleMatrix.intMatrix_entry_ne_of_ne`,
  `CycleMatrix.not_isSymm_toMatrix`, `CycleMatrix.not_isSymm_intMatrix`,
  `CycleMatrix.isSymm_toMatrix_of_le_one`, `CycleMatrix.isSymm_intMatrix_of_le_one`,
  `CycleMatrix.isSymm_toMatrix_iff`, `CycleMatrix.isSymm_intMatrix_iff`.
- Intransitive polynomial determinant vanishing (`sec_gen_results.tex`,
  lines 52--57): `det_mvPolynomial_eq_zero_of_not_isPretransitive`,
  `exists_intransitive_subgroup_det_zero`,
  `CycleMatrix.det_mvPolynomial_eq_zero_of_not_isIndecomposable`.
- Determinant criterion for indecomposability and $8 \times 8$ benchmarks (`sec_gen_results.tex`,
  lines 58--89): `CycleMatrix.det_intMatrix_eq_zero_of_not_isIndecomposable`,
  `CycleMatrix.det_intMatrix_eq_zero_of_isDecomposable`,
  `CycleMatrix.isIndecomposable_of_det_ne_zero`,
  `CycleMatrix.isIndecomposable_of_det_mvPolynomial_ne_zero`, `exampleEightDetZero`,
  `det_intMatrix_exampleEightDetZero`, `isIndecomposable_exampleEightDetZero`,
  `exists_isIndecomposable_and_det_eq_zero`, `exampleEightDetNonzero`,
  `det_intMatrix_exampleEightDetNonzero`, `isIndecomposable_exampleEightDetNonzero`,
  `exists_isIndecomposable_and_det_ne_zero`.

## Formalization Notes

- Sharp size guards are explicit: non-symmetry (`CycleMatrix.not_isSymm_toMatrix`,
  `CycleMatrix.not_isSymm_intMatrix`) holds iff $2 \le n$ (`CycleMatrix.isSymm_toMatrix_iff`), and
  the nonzero-determinant indecomposability criterion
  (`CycleMatrix.isIndecomposable_of_det_ne_zero`) requires $0 < n$ (since the empty $0 \times 0$
  matrix has $\det = 1 \neq 0$ while indecomposability requires nonemptiness).
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

/-! ### Existence and Strict Off-Diagonal Asymmetry -/

section ExistenceAndAsymmetry

/-- For every $n \in \mathbb{N}$, the type `CycleMatrix n` of $n \times n$ cycle matrices is
nonempty. -/
instance instNonemptyCycleMatrix (n : ℕ) : Nonempty (CycleMatrix n) :=
  ⟨CycleMatrix.trivial n⟩

/-- For every $n \in \mathbb{N}$, the finite set `Finset.univ` of all $n \times n$ cycle matrices is
nonempty. -/
theorem cycleMatrix_nonempty (n : ℕ) : (Finset.univ : Finset (CycleMatrix n)).Nonempty :=
  ⟨CycleMatrix.trivial n, Finset.mem_univ _⟩

namespace CycleMatrix

/-- Every cycle matrix `M : CycleMatrix n` is strictly asymmetric off the diagonal: for any
$i \neq j$ in `Fin n`, $M_{i,j} \neq M_{j,i}$. -/
theorem entry_ne_of_ne {n : ℕ} (M : CycleMatrix n) {i j : Fin n} (hij : i ≠ j) :
    M i j ≠ M j i := by
  intro h
  have hcyc : M (M i j) (M i i) = M (M i j) (M j j) :=
    calc
      M (M i j) (M i i) = M (M j i) (M j i) := M.cycle_eq i j i
      _ = M (M i j) (M i j) := by rw [h]
      _ = M (M j i) (M j j) := (M.cycle_eq j i j).symm
      _ = M (M i j) (M j j) := by rw [← h]
  exact hij (M.bijective_diag.1 ((M.bijective_row (M i j)).1 hcyc))

/-- In the $1$-indexed integer representation `M.intMatrix` of a cycle matrix `M`, off-diagonal
transpose entries are always distinct: $M^{\mathbb{Z}}_{i,j} \neq M^{\mathbb{Z}}_{j,i}$ for
$i \neq j$. -/
theorem intMatrix_entry_ne_of_ne {n : ℕ} (M : CycleMatrix n) {i j : Fin n} (hij : i ≠ j) :
    M.intMatrix i j ≠ M.intMatrix j i := by
  rw [intMatrix_apply, intMatrix_apply]
  exact fun h ↦ M.entry_ne_of_ne hij (Fin.ext (Int.ofNat.inj (add_right_cancel h)))

/-- For $2 \le n$, the underlying `Fin n`-valued matrix `M.toMatrix` of any cycle matrix
`M : CycleMatrix n` is not symmetric. -/
theorem not_isSymm_toMatrix {n : ℕ} (hn : 2 ≤ n) (M : CycleMatrix n) :
    ¬ M.toMatrix.IsSymm := by
  intro hsymm
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ Nat.zero_ne_one (congr_arg Fin.val h)
  exact M.entry_ne_of_ne hij (congr_fun (congr_fun hsymm i) j).symm

/-- For $2 \le n$, the $1$-indexed integer matrix `M.intMatrix` of any cycle matrix
`M : CycleMatrix n` is not symmetric. -/
theorem not_isSymm_intMatrix {n : ℕ} (hn : 2 ≤ n) (M : CycleMatrix n) :
    ¬ M.intMatrix.IsSymm := by
  intro hsymm
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ Nat.zero_ne_one (congr_arg Fin.val h)
  exact M.intMatrix_entry_ne_of_ne hij (congr_fun (congr_fun hsymm i) j).symm

/-- Sharpness of $2 \le n$ in `CycleMatrix.not_isSymm_toMatrix`: for $n \le 1$, every cycle matrix
`M : CycleMatrix n` has symmetric `M.toMatrix`. -/
theorem isSymm_toMatrix_of_le_one {n : ℕ} (hn : n ≤ 1) (M : CycleMatrix n) :
    M.toMatrix.IsSymm :=
  Matrix.ext fun i j ↦ by
    calc
      M.toMatrix.transpose i j = M.toMatrix j i := rfl
      _ = M.toMatrix i j := by rw [show i = j from Fin.ext (by omega)]

/-- Sharpness of $2 \le n$ in `CycleMatrix.not_isSymm_intMatrix`: for $n \le 1$, every cycle matrix
`M : CycleMatrix n` has symmetric `M.intMatrix`. -/
theorem isSymm_intMatrix_of_le_one {n : ℕ} (hn : n ≤ 1) (M : CycleMatrix n) :
    M.intMatrix.IsSymm :=
  Matrix.ext fun i j ↦ by
    calc
      M.intMatrix.transpose i j = M.intMatrix j i := rfl
      _ = M.intMatrix i j := by rw [show i = j from Fin.ext (by omega)]

/-- Exact characterization of symmetry for `M.toMatrix`: a cycle matrix `M : CycleMatrix n` has
symmetric underlying matrix if and only if $n \le 1$. -/
theorem isSymm_toMatrix_iff {n : ℕ} (M : CycleMatrix n) : M.toMatrix.IsSymm ↔ n ≤ 1 :=
  ⟨fun h ↦ by by_contra hn; exact M.not_isSymm_toMatrix (by omega) h,
    fun hn ↦ M.isSymm_toMatrix_of_le_one hn⟩

/-- Exact characterization of symmetry for `M.intMatrix`: a cycle matrix `M : CycleMatrix n` has
symmetric $1$-indexed integer matrix if and only if $n \le 1$. -/
theorem isSymm_intMatrix_iff {n : ℕ} (M : CycleMatrix n) : M.intMatrix.IsSymm ↔ n ≤ 1 :=
  ⟨fun h ↦ by by_contra hn; exact M.not_isSymm_intMatrix (by omega) h,
    fun hn ↦ M.isSymm_intMatrix_of_le_one hn⟩

end CycleMatrix

end ExistenceAndAsymmetry

/-! ### Intransitive Permutation Determinants and Indecomposability Criterion -/

section IntransitiveDeterminant

private lemma sum_orbit_mvPolynomial_X_eq {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n)
    (O : Finset (Fin n)) (hO : ∀ a : Fin n, a ∈ O ↔ a ∈ MulAction.orbit G x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) :
    ∑ j ∈ O, MvPolynomial.X (R := ℤ) (σ j) = ∑ j ∈ O, MvPolynomial.X (R := ℤ) j := by
  refine Finset.sum_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [hO] at hj ⊢
    obtain ⟨γ, rfl⟩ := hj
    exact ⟨⟨σ, hσ⟩ * γ, mul_smul ⟨σ, hσ⟩ γ x⟩
  · intro b hb
    rw [hO] at hb
    obtain ⟨γ, rfl⟩ := hb
    refine ⟨σ.symm (γ • x), (hO _).mpr ⟨⟨σ, hσ⟩⁻¹ * γ, ?_⟩, σ.apply_symm_apply _⟩
    dsimp only
    rw [mul_smul]
    rfl

private theorem det_mvPolynomial_int_eq_zero_of_not_isPretransitive {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ¬ MulAction.IsPretransitive G (Fin n))
    (g : Fin n → Equiv.Perm (Fin n)) (hg : ∀ i : Fin n, g i ∈ G) :
    (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := ℤ) (g i j)).det = 0 := by
  classical
  have hex : ∃ x₁ x₂ : Fin n, ∀ γ : G, γ • x₁ ≠ x₂ := by
    by_contra hall; push Not at hall; exact hG ⟨hall⟩
  obtain ⟨x₁, x₂, hno⟩ := hex
  let O₁ : Finset (Fin n) := Finset.univ.filter fun a ↦ a ∈ MulAction.orbit G x₁
  let O₂ : Finset (Fin n) := Finset.univ.filter fun a ↦ a ∈ MulAction.orbit G x₂
  have hO₁ : ∀ a : Fin n, a ∈ O₁ ↔ a ∈ MulAction.orbit G x₁ := fun a ↦ by
    simp only [O₁, Finset.mem_filter, Finset.mem_univ, true_and]
  have hO₂ : ∀ a : Fin n, a ∈ O₂ ↔ a ∈ MulAction.orbit G x₂ := fun a ↦ by
    simp only [O₂, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx₁ : x₁ ∈ O₁ := (hO₁ x₁).mpr (MulAction.mem_orbit_self x₁)
  have hx₂ : x₂ ∈ O₂ := (hO₂ x₂).mpr (MulAction.mem_orbit_self x₂)
  have hdisj : Disjoint O₁ O₂ := Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
    obtain ⟨γ₁, rfl⟩ := (hO₁ a).mp ha₁
    obtain ⟨γ₂, hγ₂⟩ := (hO₂ (γ₁ • x₁)).mp ha₂
    exact hno (γ₂⁻¹ * γ₁) (by rw [mul_smul, ← hγ₂, inv_smul_smul])
  let s₁ : MvPolynomial (Fin n) ℤ := ∑ j ∈ O₁, MvPolynomial.X j
  let s₂ : MvPolynomial (Fin n) ℤ := ∑ j ∈ O₂, MvPolynomial.X j
  have hs₂ : s₂ ≠ 0 := fun hs₂0 ↦ by
    have heval := congr_arg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℤ))) hs₂0
    simp only [s₂, map_sum, MvPolynomial.eval_X, Finset.sum_const, nsmul_eq_mul, mul_one,
      map_zero] at heval
    exact absurd (Int.ofNat_eq_zero.mp heval) (Finset.card_pos.mpr ⟨x₂, hx₂⟩).ne'
  let v : Fin n → MvPolynomial (Fin n) ℤ :=
    fun j ↦ if j ∈ O₁ then s₂ else if j ∈ O₂ then -s₁ else 0
  have hv : v ≠ 0 := fun hv0 ↦ by
    have hvx₁ : v x₁ = 0 := congr_fun hv0 x₁
    simp only [v, hx₁, ↓reduceIte] at hvx₁
    exact hs₂ hvx₁
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (g i j)
  have hmul : A.mulVec v = 0 := funext fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, v]
    let f : Fin n → MvPolynomial (Fin n) ℤ :=
      fun j ↦ MvPolynomial.X (R := ℤ) (g i j) *
        (if j ∈ O₁ then s₂ else if j ∈ O₂ then -s₁ else 0)
    have hsplit : (∑ j : Fin n, f j) = (∑ j ∈ O₁, f j) + (∑ j ∈ O₂, f j) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      rw [Finset.mem_union, not_or] at hj
      simp only [f, hj.1, hj.2, ↓reduceIte, mul_zero]
    have h₁ : ∑ j ∈ O₁, f j = s₁ * s₂ := by
      have hcongr : ∑ j ∈ O₁, f j = ∑ j ∈ O₁, MvPolynomial.X (R := ℤ) (g i j) * s₂ :=
        Finset.sum_congr rfl fun j hj ↦ by simp only [f, hj, ↓reduceIte]
      rw [hcongr, ← Finset.sum_mul, sum_orbit_mvPolynomial_X_eq G x₁ O₁ hO₁ (hg i)]
    have h₂ : ∑ j ∈ O₂, f j = s₂ * (-s₁) := by
      have hcongr : ∑ j ∈ O₂, f j = ∑ j ∈ O₂, MvPolynomial.X (R := ℤ) (g i j) * (-s₁) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj₁ : j ∉ O₁ := Finset.disjoint_right.mp hdisj hj
          simp only [f, hj₁, hj, ↓reduceIte]
      rw [hcongr, ← Finset.sum_mul, sum_orbit_mvPolynomial_X_eq G x₂ O₂ hO₂ (hg i)]
    change ∑ j : Fin n, f j = 0
    rw [hsplit, h₁, h₂, mul_neg, mul_comm s₂ s₁, add_neg_cancel]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩

/-- Let $R$ be a commutative ring with unity. If a subgroup $G \le \mathrm{Sym}(\mathrm{Fin}\,n)$
does not act pretransitively on `Fin n`, then any $n \times n$ matrix over
$\mathrm{MvPolynomial}\,(\mathrm{Fin}\,n)\,R$ whose rows are given by elements $g_i \in G$ via
$(i, j) \mapsto X_{g_i(j)}$ has determinant $0$. -/
theorem det_mvPolynomial_eq_zero_of_not_isPretransitive {n : ℕ} (R : Type*) [CommRing R]
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ¬ MulAction.IsPretransitive G (Fin n))
    (g : Fin n → Equiv.Perm (Fin n)) (hg : ∀ i : Fin n, g i ∈ G) :
    (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := R) (g i j)).det = 0 := by
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    MvPolynomial.map (Int.castRingHom R)
  have hmap :
      φ.mapMatrix (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := ℤ) (g i j)) =
        Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := R) (g i j) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, φ, MvPolynomial.map_X]
  rw [← hmap, ← RingHom.map_det, det_mvPolynomial_int_eq_zero_of_not_isPretransitive G hG g hg,
    map_zero]

/-- Unconditional non-vacuity witness for `det_mvPolynomial_eq_zero_of_not_isPretransitive` on
`Fin 2` over `ℤ`: the trivial subgroup `⊥ ≤ Equiv.Perm (Fin 2)` acts intransitively on `Fin 2`,
and the row family `fun _ ↦ 1` has determinant $0$ in `MvPolynomial (Fin 2) ℤ`. -/
theorem exists_intransitive_subgroup_det_zero :
    ∃ (G : Subgroup (Equiv.Perm (Fin 2))) (g : Fin 2 → Equiv.Perm (Fin 2)),
      ¬ MulAction.IsPretransitive G (Fin 2) ∧ (∀ i : Fin 2, g i ∈ G) ∧
        (Matrix.of fun i j : Fin 2 ↦ MvPolynomial.X (R := ℤ) (g i j)).det = 0 := by
  have hnot : ¬ MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) := by
    intro hpre
    obtain ⟨⟨γ, hγ⟩, h01⟩ := hpre.exists_smul_eq (0 : Fin 2) 1
    rw [Subgroup.mem_bot] at hγ
    subst hγ
    change (0 : Fin 2) = 1 at h01
    exact absurd h01 (by decide)
  have hg : ∀ i : Fin 2, (1 : Equiv.Perm (Fin 2)) ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2))) :=
    fun _ ↦ Subgroup.one_mem ⊥
  exact ⟨⊥, fun _ ↦ 1, hnot, hg,
    det_mvPolynomial_eq_zero_of_not_isPretransitive ℤ ⊥ hnot (fun _ ↦ 1) hg⟩

namespace CycleMatrix

/-- For $0 < n$ and any commutative ring $R$, if a cycle matrix `M : CycleMatrix n` is not
indecomposable, then the polynomial matrix $(X_{M_{i,j}})$ in $R[x_1, \ldots, x_n]$ has determinant
$0$. -/
theorem det_mvPolynomial_eq_zero_of_not_isIndecomposable {n : ℕ} (hn : 0 < n) (R : Type*)
    [CommRing R] (M : CycleMatrix n) (hM : ¬ M.IsIndecomposable) :
    (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := R) (M i j)).det = 0 := by
  have hnotpre : ¬ MulAction.IsPretransitive M.permGroup (Fin n) := fun hpre ↦
    hM ((isIndecomposable_iff M).mpr
      ((@CycleSet.isIndecomposable_iff (Fin n) M.toCycleSet).mpr ⟨⟨⟨0, hn⟩⟩, hpre⟩))
  exact det_mvPolynomial_eq_zero_of_not_isPretransitive R M.permGroup hnotpre M.rowPerm
    M.rowPerm_mem_permGroup

/-- For $0 < n$, if a cycle matrix `M : CycleMatrix n` is not indecomposable, then its $1$-indexed
integer matrix `M.intMatrix` has determinant $0$. -/
theorem det_intMatrix_eq_zero_of_not_isIndecomposable {n : ℕ} (hn : 0 < n) (M : CycleMatrix n)
    (hM : ¬ M.IsIndecomposable) : M.intMatrix.det = 0 := by
  let ev : MvPolynomial (Fin n) ℤ →+* ℤ :=
    MvPolynomial.eval (fun j : Fin n ↦ ((j : ℕ) : ℤ) + 1)
  have hmap :
      ev.mapMatrix (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := ℤ) (M i j)) = M.intMatrix := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ev,
      MvPolynomial.eval_X, intMatrix_apply]
  rw [← hmap, ← RingHom.map_det, det_mvPolynomial_eq_zero_of_not_isIndecomposable hn ℤ M hM,
    map_zero]

/-- Every decomposable cycle matrix `M : CycleMatrix n` has singular $1$-indexed integer matrix:
`M.intMatrix.det = 0`. -/
theorem det_intMatrix_eq_zero_of_isDecomposable {n : ℕ} (M : CycleMatrix n)
    (hM : M.IsDecomposable) : M.intMatrix.det = 0 := by
  obtain ⟨_, _, ⟨x₀, _⟩, _⟩ := (isDecomposable_iff M).mp hM
  have hn : 0 < n := Nat.zero_lt_of_lt x₀.isLt
  exact M.det_intMatrix_eq_zero_of_not_isIndecomposable hn
    ((M.isDecomposable_iff_not_isIndecomposable hn).mp hM)

/-- For $0 < n$, any cycle matrix `M : CycleMatrix n` whose $1$-indexed integer matrix has nonzero
determinant is indecomposable. -/
theorem isIndecomposable_of_det_ne_zero {n : ℕ} (hn : 0 < n) (M : CycleMatrix n)
    (hdet : M.intMatrix.det ≠ 0) : M.IsIndecomposable := by
  by_contra hM
  exact hdet (M.det_intMatrix_eq_zero_of_not_isIndecomposable hn hM)

/-- For $0 < n$ and any commutative ring $R$, any cycle matrix `M : CycleMatrix n` whose
polynomial matrix $(X_{M_{i,j}})$ in $R[x_1, \ldots, x_n]$ has nonzero determinant is
indecomposable. -/
theorem isIndecomposable_of_det_mvPolynomial_ne_zero {n : ℕ} (hn : 0 < n) (R : Type*)
    [CommRing R] (M : CycleMatrix n)
    (hdet : (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (R := R) (M i j)).det ≠ 0) :
    M.IsIndecomposable := by
  by_contra hM
  exact hdet (M.det_mvPolynomial_eq_zero_of_not_isIndecomposable hn R hM)

/-- Non-vacuity witness for `CycleMatrix.det_intMatrix_eq_zero_of_isDecomposable`: the trivial
$2 \times 2$ cycle matrix `CycleMatrix.trivial 2` is decomposable and has determinant $0$. -/
theorem exists_isDecomposable_and_det_eq_zero :
    ∃ M : CycleMatrix 2, M.IsDecomposable ∧ M.intMatrix.det = 0 := by
  have hnot : ¬ (trivial 2).IsIndecomposable := by
    intro hind
    let _ : CycleSet (Fin 2) := (trivial 2).toCycleSet
    rw [isIndecomposable_iff, CycleSet.isIndecomposable_iff, ← permGroup_def] at hind
    obtain ⟨⟨g, hg⟩, h01⟩ := hind.2.exists_smul_eq (0 : Fin 2) 1
    have hbot : (trivial 2).permGroup = ⊥ := by
      rw [permGroup_def, CycleSet.permGroup_def, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨i, rfl⟩
      ext x
      rfl
    rw [hbot, Subgroup.mem_bot] at hg
    subst hg
    change (0 : Fin 2) = 1 at h01
    exact absurd h01 (by decide)
  have hdec : (trivial 2).IsDecomposable :=
    ((trivial 2).isDecomposable_iff_not_isIndecomposable (by decide)).mpr hnot
  exact ⟨trivial 2, hdec, (trivial 2).det_intMatrix_eq_zero_of_isDecomposable hdec⟩

end CycleMatrix

end IntransitiveDeterminant

/-! ### Explicit $8 \times 8$ Indecomposable Determinant Benchmarks -/

section EightByEightExamples

private lemma isCycleMatrix_eight_of_checks (A : Matrix (Fin 8) (Fin 8) (Fin 8))
    (hrow : ∀ i : Fin 8, Function.Injective (A i))
    (hcyc : ∀ i j k : Fin 8, A (A i j) (A i k) = A (A j i) (A j k))
    (hdiag : Function.Injective (fun i : Fin 8 ↦ A i i)) :
    IsCycleMatrix A :=
  (isCycleMatrix_iff_explicit A).mpr
    ⟨fun i ↦ Finite.injective_iff_bijective.mp (hrow i), hcyc,
      Finite.injective_iff_bijective.mp hdiag⟩

/-- Concrete $8 \times 8$ indecomposable cycle matrix whose $1$-indexed integer matrix is singular
($\det = 0$), demonstrating that the converse of `CycleMatrix.isIndecomposable_of_det_ne_zero` does
not hold. -/
@[expose, nolint defsWithUnderscore]
def exampleEightDetZero : CycleMatrix 8 where
  toMatrix := Matrix.of
    ![![3, 6, 1, 0, 5, 4, 7, 2], ![7, 0, 3, 2, 1, 6, 5, 4],
      ![3, 2, 1, 4, 5, 0, 7, 6], ![1, 0, 5, 2, 7, 6, 3, 4],
      ![1, 4, 3, 2, 7, 6, 5, 0], ![3, 2, 7, 0, 5, 4, 1, 6],
      ![1, 0, 3, 6, 7, 2, 5, 4], ![5, 2, 1, 0, 3, 4, 7, 6]]
  isCycleMatrix' := by
    refine isCycleMatrix_eight_of_checks _ (fun i ↦ ?_) (fun i ↦ ?_) (by decide)
    · fin_cases i <;> decide
    · fin_cases i <;> decide

lemma exampleEightDetZero_def :
    exampleEightDetZero.toMatrix = Matrix.of
      ![![3, 6, 1, 0, 5, 4, 7, 2], ![7, 0, 3, 2, 1, 6, 5, 4],
        ![3, 2, 1, 4, 5, 0, 7, 6], ![1, 0, 5, 2, 7, 6, 3, 4],
        ![1, 4, 3, 2, 7, 6, 5, 0], ![3, 2, 7, 0, 5, 4, 1, 6],
        ![1, 0, 3, 6, 7, 2, 5, 4], ![5, 2, 1, 0, 3, 4, 7, 6]] := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleEightDetZero`. -/
theorem exampleEightDetZero_intMatrix_eq :
    exampleEightDetZero.intMatrix = Matrix.of
      ![![4, 7, 2, 1, 6, 5, 8, 3], ![8, 1, 4, 3, 2, 7, 6, 5],
        ![4, 3, 2, 5, 6, 1, 8, 7], ![2, 1, 6, 3, 8, 7, 4, 5],
        ![2, 5, 4, 3, 8, 7, 6, 1], ![4, 3, 8, 1, 6, 5, 2, 7],
        ![2, 1, 4, 7, 8, 3, 6, 5], ![6, 3, 2, 1, 4, 5, 8, 7]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The $1$-indexed integer matrix of `exampleEightDetZero` has determinant $0$. -/
theorem det_intMatrix_exampleEightDetZero : exampleEightDetZero.intMatrix.det = 0 := by
  let v : Fin 8 → ℤ := ![-1, 0, 1, 0, -1, 0, 1, 0]
  have hv : v ≠ 0 := fun h ↦ absurd (congr_fun h 0) (by decide)
  have hmul : exampleEightDetZero.intMatrix.mulVec v = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Pi.zero_apply]
    fin_cases i <;> decide
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩

/-- The singular $8 \times 8$ cycle matrix `exampleEightDetZero` is indecomposable. -/
theorem isIndecomposable_exampleEightDetZero : exampleEightDetZero.IsIndecomposable := by
  rw [CycleMatrix.isIndecomposable_iff,
    @CycleSet.isIndecomposable_iff (Fin 8) exampleEightDetZero.toCycleSet,
    ← CycleMatrix.permGroup_def]
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  have hreach : ∀ b : Fin 8, ∃ g : exampleEightDetZero.permGroup, g • (0 : Fin 8) = b := fun b ↦ by
    let ρ : Fin 8 → exampleEightDetZero.permGroup := fun r ↦
      ⟨exampleEightDetZero.rowPerm r, exampleEightDetZero.rowPerm_mem_permGroup r⟩
    have hstep1 : ∀ r b : Fin 8, exampleEightDetZero r 0 = b → (ρ r) • (0 : Fin 8) = b :=
      fun r _ h ↦ h
    have hstep2 : ∀ r₁ r₂ b : Fin 8,
        exampleEightDetZero r₂ (exampleEightDetZero r₁ 0) = b →
          (ρ r₂ * ρ r₁) • (0 : Fin 8) = b :=
      fun r₁ r₂ _ h ↦ by rw [mul_smul]; exact h
    fin_cases b
    · exact ⟨1, rfl⟩
    · exact ⟨ρ 3, hstep1 3 1 (by decide)⟩
    · exact ⟨ρ 1 * ρ 0, hstep2 0 1 2 (by decide)⟩
    · exact ⟨ρ 0, hstep1 0 3 (by decide)⟩
    · exact ⟨ρ 2 * ρ 0, hstep2 0 2 4 (by decide)⟩
    · exact ⟨ρ 7, hstep1 7 5 (by decide)⟩
    · exact ⟨ρ 6 * ρ 0, hstep2 0 6 6 (by decide)⟩
    · exact ⟨ρ 1, hstep1 1 7 (by decide)⟩
  obtain ⟨gx, rfl⟩ := hreach x
  obtain ⟨gy, rfl⟩ := hreach y
  exact ⟨gy * gx⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- Counterexample to the converse of `CycleMatrix.isIndecomposable_of_det_ne_zero`: there exists an
$8 \times 8$ indecomposable cycle matrix whose $1$-indexed integer matrix has determinant $0$. -/
theorem exists_isIndecomposable_and_det_eq_zero :
    ∃ M : CycleMatrix 8, M.IsIndecomposable ∧ M.intMatrix.det = 0 :=
  ⟨exampleEightDetZero, isIndecomposable_exampleEightDetZero, det_intMatrix_exampleEightDetZero⟩

/-- Concrete $8 \times 8$ cycle matrix whose $1$-indexed integer matrix has determinant $-147456$,
illustrating `CycleMatrix.isIndecomposable_of_det_ne_zero`. -/
@[expose, nolint defsWithUnderscore]
def exampleEightDetNonzero : CycleMatrix 8 where
  toMatrix := Matrix.of
    ![![3, 7, 6, 0, 4, 5, 2, 1], ![6, 0, 3, 7, 2, 1, 4, 5],
      ![4, 2, 1, 5, 0, 3, 6, 7], ![1, 5, 4, 2, 6, 7, 0, 3],
      ![2, 5, 4, 1, 7, 6, 0, 3], ![0, 7, 6, 3, 5, 4, 2, 1],
      ![6, 3, 0, 7, 2, 1, 5, 4], ![4, 1, 2, 5, 0, 3, 7, 6]]
  isCycleMatrix' := by
    refine isCycleMatrix_eight_of_checks _ (fun i ↦ ?_) (fun i ↦ ?_) (by decide)
    · fin_cases i <;> decide
    · fin_cases i <;> decide

lemma exampleEightDetNonzero_def :
    exampleEightDetNonzero.toMatrix = Matrix.of
      ![![3, 7, 6, 0, 4, 5, 2, 1], ![6, 0, 3, 7, 2, 1, 4, 5],
        ![4, 2, 1, 5, 0, 3, 6, 7], ![1, 5, 4, 2, 6, 7, 0, 3],
        ![2, 5, 4, 1, 7, 6, 0, 3], ![0, 7, 6, 3, 5, 4, 2, 1],
        ![6, 3, 0, 7, 2, 1, 5, 4], ![4, 1, 2, 5, 0, 3, 7, 6]] := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleEightDetNonzero`. -/
theorem exampleEightDetNonzero_intMatrix_eq :
    exampleEightDetNonzero.intMatrix = Matrix.of
      ![![4, 8, 7, 1, 5, 6, 3, 2], ![7, 1, 4, 8, 3, 2, 5, 6],
        ![5, 3, 2, 6, 1, 4, 7, 8], ![2, 6, 5, 3, 7, 8, 1, 4],
        ![3, 6, 5, 2, 8, 7, 1, 4], ![1, 8, 7, 4, 6, 5, 3, 2],
        ![7, 4, 1, 8, 3, 2, 6, 5], ![5, 2, 3, 6, 1, 4, 8, 7]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def exampleEightElimLeft : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![-7, 4, 0, 0, 0, 0, 0, 0],
      ![-4, -7, 13, 0, 0, 0, 0, 0], ![-8, 1, 1, 10, 0, 0, 0, 0],
      ![-17, 1, -5, -11, 36, 0, 0, 0], ![-14, -1, 5, -82, 57, 31, 0, 0],
      ![77, 34, -170, 247, -237, -67, 84, 0], ![77, -85, -527, 247, -237, -67, 203, 357]]

private def exampleEightElimUpper : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![4, 8, 7, 1, 5, 6, 3, 2], ![0, -52, -33, 25, -23, -34, -1, 10],
      ![0, 0, -30, 18, -28, 14, 44, 54], ![0, 0, 0, 36, 34, 38, -2, 38],
      ![0, 0, 0, 0, 124, 44, -56, 32], ![0, 0, 0, 0, 0, -168, 56, -32],
      ![0, 0, 0, 0, 0, 0, -476, -676], ![0, 0, 0, 0, 0, 0, 0, -1152]]

/-- The $1$-indexed integer matrix of `exampleEightDetNonzero` has determinant $-147456$. -/
theorem det_intMatrix_exampleEightDetNonzero :
    exampleEightDetNonzero.intMatrix.det = -147456 := by
  have hmul : exampleEightElimLeft * exampleEightDetNonzero.intMatrix = exampleEightElimUpper := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_eight]
    fin_cases i <;> fin_cases j <;> decide
  have hlow : exampleEightElimLeft.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hupp : exampleEightElimUpper.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hdetP : exampleEightElimLeft.det = 17402636160 := by
    rw [Matrix.det_of_isLowerTriangular exampleEightElimLeft hlow, Fin.prod_univ_eight]; decide
  have hdetU : exampleEightElimUpper.det = 17402636160 * (-147456) := by
    rw [Matrix.det_of_isUpperTriangular hupp, Fin.prod_univ_eight]; decide
  have hdetMul : exampleEightElimLeft.det * exampleEightDetNonzero.intMatrix.det =
      exampleEightElimUpper.det := by rw [← Matrix.det_mul, hmul]
  rw [hdetP, hdetU] at hdetMul
  exact mul_left_cancel₀ (by decide : (17402636160 : ℤ) ≠ 0) hdetMul

/-- The $8 \times 8$ cycle matrix `exampleEightDetNonzero` is indecomposable. -/
theorem isIndecomposable_exampleEightDetNonzero : exampleEightDetNonzero.IsIndecomposable :=
  exampleEightDetNonzero.isIndecomposable_of_det_ne_zero (by decide) <| by
    rw [det_intMatrix_exampleEightDetNonzero]; decide

/-- Non-vacuity witness for `CycleMatrix.isIndecomposable_of_det_ne_zero`: `exampleEightDetNonzero`
is an $8 \times 8$ indecomposable cycle matrix with nonzero integer determinant. -/
theorem exists_isIndecomposable_and_det_ne_zero :
    ∃ M : CycleMatrix 8, M.IsIndecomposable ∧ M.intMatrix.det ≠ 0 :=
  ⟨exampleEightDetNonzero, isIndecomposable_exampleEightDetNonzero, by
    rw [det_intMatrix_exampleEightDetNonzero]; decide⟩

end EightByEightExamples

end Papers.arxiv_2303_09398
