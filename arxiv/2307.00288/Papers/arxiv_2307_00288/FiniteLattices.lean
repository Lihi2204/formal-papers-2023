module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Spectral.BandOperator.Finite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite Bogoyavlensky Lattices, Finite Lax Pairs, and Moment Evolution

General theory of finite Bogoyavlensky lattices with open-end boundary conditions
(`arXiv:2307.00288`, Section 4): finite Lax pairs `(L1_N, A1_N)` and `(L2_N, A2_N)`, exact finite
Lax commutator identities, finite moment sequences, sparsity, leading moment evaluations, and finite
moment evolution ODEs.

## Main declarations

- **Finite Bogoyavlensky Lattices**: `probFinRhs`, `sumbFinRhs`, `IsProbFinSol`, `IsSumbFinSol`.
- **Finite Lax Pairs and Commutators**: `matL1Fin`, `matA1Fin`, `matL2Fin`, `matA2Fin`,
  `isFiniteBandMatrix_matL1Fin`, `isFiniteBandMatrix_matL2Fin`, `commutator_matL1Fin`,
  `commutator_matL2Fin`, `hasDerivWithinAt_matL1Fin_iff`, `hasDerivWithinAt_matL2Fin_iff`.
- **Finite Moments, Sparsity, Leading Moments, and Moment Evolution**: `momentSeqL1Fin`,
  `momentL1Fin`, `momentSeqL2Fin`, `momentL2Fin`, `matL1Fin_pow_apply_eq_zero_of_mod_ne`,
  `momentL1Fin_eq_zero_of_mod_ne`, `matL2Fin_pow_apply_eq_zero_of_mod_ne`,
  `momentL2Fin_eq_zero_of_mod_ne`, `momentL1Fin_self`, `momentL1Fin_p_add_one`, `momentL2Fin_self`,
  `momentL2Fin_add_p_add_one`, `hasDerivWithinAt_momentL1Fin`, `hasDerivWithinAt_momentL2Fin`.

## Source correspondence

Corresponds to `main.tex` (`lines 911–1050`):
- `\eqref{probf}`, `\eqref{sumbf}`: `probFinRhs`, `sumbFinRhs`, `IsProbFinSol`, `IsSumbFinSol`.
- Finite Lax pairs `L1_N`, `L2_N` (`lines 926–955`): `matL1Fin`, `matA1Fin`, `matL2Fin`,
  `matA2Fin`, `isFiniteBandMatrix_matL1Fin`, `isFiniteBandMatrix_matL2Fin`, `commutator_matL1Fin`,
  `commutator_matL2Fin`.
- Finite moments and evolution (`lines 1012–1050`): `momentSeqL1Fin`, `momentL1Fin`,
  `momentSeqL2Fin`, `momentL2Fin`, `momentL1Fin_eq_zero_of_mod_ne`, `momentL2Fin_eq_zero_of_mod_ne`,
  `momentL1Fin_self`, `momentL1Fin_p_add_one`, `momentL2Fin_self`, `momentL2Fin_add_p_add_one`,
  `hasDerivWithinAt_momentL1Fin`, `hasDerivWithinAt_momentL2Fin`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2307_00288

/-! ### Finite Bogoyavlensky Lattice Vector Fields and Solutions -/

section FiniteLatticeRHS

/-- Right-hand side of the finite multiplicative Bogoyavlensky lattice of order `p` on sites
`0, ..., N` with open-end boundary conditions `a_l = 0` for `l < 0` and `l > N`. -/
def probFinRhs (p N : ℕ) (a : Fin (N + 1) → ℂ) (i : Fin (N + 1)) : ℂ :=
  a i * ((if h : i.1 + p ≤ N then ∏ j : Fin p, a ⟨i.1 + j.1 + 1, by omega⟩ else 0) -
    (if h : p ≤ i.1 then ∏ j : Fin p, a ⟨i.1 - (j.1 + 1), by omega⟩ else 0))

theorem probFinRhs_def (p N : ℕ) (a : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    probFinRhs p N a i =
      a i * ((if h : i.1 + p ≤ N then ∏ j : Fin p, a ⟨i.1 + j.1 + 1, by omega⟩ else 0) -
        (if h : p ≤ i.1 then ∏ j : Fin p, a ⟨i.1 - (j.1 + 1), by omega⟩ else 0)) := by rfl

@[simp, grind =] theorem probFinRhs_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    probFinRhs p N a i =
      a i * ((if h : i.1 + p ≤ N then ∏ j : Fin p, a ⟨i.1 + j.1 + 1, by omega⟩ else 0) -
        (if h : p ≤ i.1 then ∏ j : Fin p, a ⟨i.1 - (j.1 + 1), by omega⟩ else 0)) := by rfl

/-- Right-hand side of the finite additive Bogoyavlensky lattice of order `p` on sites
`0, ..., N` with open-end boundary conditions `b_l = 0` for `l < 0` and `l > N`. -/
def sumbFinRhs (p N : ℕ) (b : Fin (N + 1) → ℂ) (i : Fin (N + 1)) : ℂ :=
  b i * ((∑ j : Fin (min p (N - i.1)), b ⟨i.1 + j.1 + 1, by omega⟩) -
    (∑ j : Fin (min p i.1), b ⟨i.1 - (j.1 + 1), by omega⟩))

theorem sumbFinRhs_def (p N : ℕ) (b : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    sumbFinRhs p N b i =
      b i * ((∑ j : Fin (min p (N - i.1)), b ⟨i.1 + j.1 + 1, by omega⟩) -
        (∑ j : Fin (min p i.1), b ⟨i.1 - (j.1 + 1), by omega⟩)) := by rfl

@[simp, grind =] theorem sumbFinRhs_apply (p N : ℕ) (b : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    sumbFinRhs p N b i =
      b i * ((∑ j : Fin (min p (N - i.1)), b ⟨i.1 + j.1 + 1, by omega⟩) -
        (∑ j : Fin (min p i.1), b ⟨i.1 - (j.1 + 1), by omega⟩)) := by rfl

/-- Solution predicate for the finite multiplicative Bogoyavlensky lattice of order `p` on
`Fin (N + 1)` over a time set `s : Set ℝ`. -/
def IsProbFinSol (p N : ℕ) (a : ℝ → Fin (N + 1) → ℂ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, ∀ i, a t i ≠ 0) ∧
    (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probFinRhs p N (a t) i) s t)

theorem isProbFinSol_def (p N : ℕ) (a : ℝ → Fin (N + 1) → ℂ) (s : Set ℝ) :
    IsProbFinSol p N a s =
      ((∀ t ∈ s, ∀ i, a t i ≠ 0) ∧
        (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probFinRhs p N (a t) i) s t)) := by rfl

@[simp, grind =] theorem isProbFinSol_iff {p N : ℕ} {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} :
    IsProbFinSol p N a s ↔
      (∀ t ∈ s, ∀ i, a t i ≠ 0) ∧
        (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probFinRhs p N (a t) i) s t) := Iff.rfl

theorem IsProbFinSol.ne_zero {p N : ℕ} {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol p N a s) {t : ℝ} (ht : t ∈ s) (i : Fin (N + 1)) : a t i ≠ 0 :=
  ha.1 t ht i

theorem IsProbFinSol.hasDerivWithinAt {p N : ℕ} {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol p N a s) {t : ℝ} (ht : t ∈ s) (i : Fin (N + 1)) :
    HasDerivWithinAt (fun τ ↦ a τ i) (probFinRhs p N (a t) i) s t := ha.2 t ht i

/-- Solution predicate for the finite additive Bogoyavlensky lattice of order `p` on `Fin (N + 1)`
over a time set `s : Set ℝ`. -/
def IsSumbFinSol (p N : ℕ) (b : ℝ → Fin (N + 1) → ℂ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, ∀ i, b t i ≠ 0) ∧
    (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbFinRhs p N (b t) i) s t)

theorem isSumbFinSol_def (p N : ℕ) (b : ℝ → Fin (N + 1) → ℂ) (s : Set ℝ) :
    IsSumbFinSol p N b s =
      ((∀ t ∈ s, ∀ i, b t i ≠ 0) ∧
        (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbFinRhs p N (b t) i) s t)) := by rfl

@[simp, grind =] theorem isSumbFinSol_iff {p N : ℕ} {b : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} :
    IsSumbFinSol p N b s ↔
      (∀ t ∈ s, ∀ i, b t i ≠ 0) ∧
        (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbFinRhs p N (b t) i) s t) := Iff.rfl

theorem IsSumbFinSol.ne_zero {p N : ℕ} {b : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ}
    (hb : IsSumbFinSol p N b s) {t : ℝ} (ht : t ∈ s) (i : Fin (N + 1)) : b t i ≠ 0 :=
  hb.1 t ht i

theorem IsSumbFinSol.hasDerivWithinAt {p N : ℕ} {b : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ}
    (hb : IsSumbFinSol p N b s) {t : ℝ} (ht : t ∈ s) (i : Fin (N + 1)) :
    HasDerivWithinAt (fun τ ↦ b τ i) (sumbFinRhs p N (b t) i) s t := hb.2 t ht i

end FiniteLatticeRHS

/-! ### Finite Lax Pairs `(L1_N, A1_N)` and `(L2_N, A2_N)` -/

section FiniteLaxPairs

/-- Finite Lax matrix `L1_N` of order `N + 2` for the finite multiplicative Bogoyavlensky lattice
of order `p`. -/
def matL1Fin (p N : ℕ) (a : Fin (N + 1) → ℂ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + p then 1 else if h : i.1 = j.1 + 1 then a ⟨j.1, by omega⟩ else 0

theorem matL1Fin_def (p N : ℕ) (a : Fin (N + 1) → ℂ) :
    matL1Fin p N a = Matrix.of fun i j ↦
      if j.1 = i.1 + p then 1 else if h : i.1 = j.1 + 1 then a ⟨j.1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem matL1Fin_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (i j : Fin (N + 2)) :
    matL1Fin p N a i j =
      if j.1 = i.1 + p then 1 else if h : i.1 = j.1 + 1 then a ⟨j.1, by omega⟩ else 0 := by rfl

/-- Finite Lax companion matrix `A1_N` of order `N + 2` for the finite multiplicative Bogoyavlensky
lattice of order `p`. -/
def matA1Fin (p N : ℕ) (a : Fin (N + 1) → ℂ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.of fun i j ↦
    if h : i.1 = j.1 + p + 1 then ∏ s : Fin (p + 1), a ⟨j.1 + s.1, by omega⟩ else 0

theorem matA1Fin_def (p N : ℕ) (a : Fin (N + 1) → ℂ) :
    matA1Fin p N a = Matrix.of fun i j ↦
      if h : i.1 = j.1 + p + 1 then ∏ s : Fin (p + 1), a ⟨j.1 + s.1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem matA1Fin_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (i j : Fin (N + 2)) :
    matA1Fin p N a i j =
      if h : i.1 = j.1 + p + 1 then ∏ s : Fin (p + 1), a ⟨j.1 + s.1, by omega⟩ else 0 := by rfl

/-- Finite Lax matrix `L2_N` of order `N + p + 1` for the finite additive Bogoyavlensky lattice of
order `p`. -/
def matL2Fin (p N : ℕ) (b : Fin (N + 1) → ℂ) : Matrix (Fin (N + p + 1)) (Fin (N + p + 1)) ℂ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then 1 else if h : i.1 = j.1 + p then b ⟨j.1, by omega⟩ else 0

theorem matL2Fin_def (p N : ℕ) (b : Fin (N + 1) → ℂ) :
    matL2Fin p N b = Matrix.of fun i j ↦
      if j.1 = i.1 + 1 then 1 else if h : i.1 = j.1 + p then b ⟨j.1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem matL2Fin_apply (p N : ℕ) (b : Fin (N + 1) → ℂ) (i j : Fin (N + p + 1)) :
    matL2Fin p N b i j =
      if j.1 = i.1 + 1 then 1 else if h : i.1 = j.1 + p then b ⟨j.1, by omega⟩ else 0 := by rfl

/-- Finite Lax companion matrix `A2_N` of order `N + p + 1` for the finite additive Bogoyavlensky
lattice of order `p`. -/
def matA2Fin (p N : ℕ) (b : Fin (N + 1) → ℂ) : Matrix (Fin (N + p + 1)) (Fin (N + p + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      -(∑ u ∈ Finset.range (p + 1), if h : u ≤ i.1 ∧ i.1 - u ≤ N then b ⟨i.1 - u, by omega⟩ else 0)
    else if j.1 = i.1 + p + 1 then -1 else 0

theorem matA2Fin_def (p N : ℕ) (b : Fin (N + 1) → ℂ) :
    matA2Fin p N b = Matrix.of fun i j ↦
      if i = j then
        -(∑ u ∈ Finset.range (p + 1),
          if h : u ≤ i.1 ∧ i.1 - u ≤ N then b ⟨i.1 - u, by omega⟩ else 0)
      else if j.1 = i.1 + p + 1 then -1 else 0 := by rfl

@[simp, grind =] theorem matA2Fin_apply (p N : ℕ) (b : Fin (N + 1) → ℂ) (i j : Fin (N + p + 1)) :
    matA2Fin p N b i j =
      if i = j then
        -(∑ u ∈ Finset.range (p + 1),
          if h : u ≤ i.1 ∧ i.1 - u ≤ N then b ⟨i.1 - u, by omega⟩ else 0)
      else if j.1 = i.1 + p + 1 then -1 else 0 := by rfl

private lemma matL1Fin_eq_zero {p N : ℕ} {a : Fin (N + 1) → ℂ} {i j : Fin (N + 2)}
    (h1 : j.1 ≠ i.1 + p) (h2 : i.1 ≠ j.1 + 1) : matL1Fin p N a i j = 0 := by
  simp only [matL1Fin_apply, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma matA1Fin_eq_zero {p N : ℕ} {a : Fin (N + 1) → ℂ} {i j : Fin (N + 2)}
    (h : i.1 ≠ j.1 + p + 1) : matA1Fin p N a i j = 0 := by
  simp only [matA1Fin_apply, h, ↓reduceDIte]

private lemma matL2Fin_eq_zero {p N : ℕ} {b : Fin (N + 1) → ℂ} {i j : Fin (N + p + 1)}
    (h1 : j.1 ≠ i.1 + 1) (h2 : i.1 ≠ j.1 + p) : matL2Fin p N b i j = 0 := by
  simp only [matL2Fin_apply, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma matA2Fin_eq_zero {p N : ℕ} {b : Fin (N + 1) → ℂ} {i j : Fin (N + p + 1)}
    (h1 : i ≠ j) (h2 : j.1 ≠ i.1 + p + 1) : matA2Fin p N b i j = 0 := by
  simp only [matA2Fin_apply, h1, h2, ↓reduceIte]

/-- For `1 ≤ p`, `2 * p - 1 ≤ N`, and nowhere-vanishing `a`, `matL1Fin p N a` is a finite
`(p, 1)`-band matrix of order `N + 2`. -/
theorem isFiniteBandMatrix_matL1Fin {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) :
    BandOperator.IsFiniteBandMatrix p 1 (N + 2) (matL1Fin p N a) := by
  rw [BandOperator.isFiniteBandMatrix_iff]
  refine ⟨hp, le_refl 1, by omega, by omega,
    fun i k hik ↦ matL1Fin_eq_zero (by omega) (by omega),
    fun i k hik ↦ matL1Fin_eq_zero (by omega) (by omega),
    fun i hi ↦ by simp [matL1Fin_apply],
    fun i hi ↦ ?_⟩
  simp only [matL1Fin_apply, show i ≠ i + 1 + p by omega, ↓reduceIte, ↓reduceDIte]
  exact ha ⟨i, by omega⟩

/-- For `1 ≤ p` and nowhere-vanishing `b`, `matL2Fin p N b` is a finite `(1, p)`-band matrix of
order `N + p + 1`. -/
theorem isFiniteBandMatrix_matL2Fin {p N : ℕ} (hp : 1 ≤ p) {b : Fin (N + 1) → ℂ}
    (hb : ∀ i, b i ≠ 0) :
    BandOperator.IsFiniteBandMatrix 1 p (N + p + 1) (matL2Fin p N b) := by
  rw [BandOperator.isFiniteBandMatrix_iff]
  refine ⟨le_refl 1, hp, by omega, by omega,
    fun i k hik ↦ matL2Fin_eq_zero (by omega) (by omega),
    fun i k hik ↦ matL2Fin_eq_zero (by omega) (by omega),
    fun i hi ↦ by simp [matL2Fin_apply],
    fun i hi ↦ ?_⟩
  simp only [matL2Fin_apply, show i ≠ i + p + 1 by omega, ↓reduceIte, ↓reduceDIte]
  exact hb ⟨i, by omega⟩

private lemma prod_fin_succ_right {p N j : ℕ} (h : j + p ≤ N) (a : Fin (N + 1) → ℂ) :
    ∏ s : Fin (p + 1), a ⟨j + s.1, by omega⟩ =
      a ⟨j, by omega⟩ * ∏ u : Fin p, a ⟨j + u.1 + 1, by omega⟩ := by
  rw [Fin.prod_univ_succ]
  exact congrArg (a ⟨j, by omega⟩ * ·)
    (Finset.prod_congr rfl fun u _ ↦ congrArg a (Fin.ext (by simp [Nat.add_assoc])))

private lemma prod_fin_succ_left {p N j : ℕ} (h1 : p ≤ j) (h2 : j ≤ N) (a : Fin (N + 1) → ℂ) :
    ∏ s : Fin (p + 1), a ⟨j - p + s.1, by omega⟩ =
      a ⟨j, by omega⟩ * ∏ u : Fin p, a ⟨j - (u.1 + 1), by omega⟩ := by
  rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
  · congr 1; ext; dsimp; omega
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun s ↦ ?_
    congr 1; ext; simp [Fin.revPerm]; omega

private lemma matL1Fin_mul_matA1Fin_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (i j : Fin (N + 2)) :
    (matL1Fin p N a * matA1Fin p N a) i j =
      if h : i.1 = j.1 + 1 ∧ j.1 + p ≤ N then
        a ⟨j.1, by omega⟩ * ∏ u : Fin p, a ⟨j.1 + u.1 + 1, by omega⟩
      else if h2 : i.1 = j.1 + p + 2 then
        ∏ s : Fin (p + 2), a ⟨j.1 + s.1, by omega⟩
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j.1 + p ≤ N
  · rw [Finset.sum_eq_single (⟨j.1 + p + 1, by omega⟩ : Fin (N + 2))]
    · rw [matA1Fin_apply, dite_eq_left rfl]
      by_cases h1 : i.1 = j.1 + 1
      · simp only [h1, hj, and_self, ↓reduceDIte, matL1Fin_apply,
          show j.1 + p + 1 = j.1 + 1 + p by omega, ↓reduceIte, one_mul]
        exact prod_fin_succ_right hj a
      · simp only [h1, false_and, ↓reduceDIte]
        by_cases h2 : i.1 = j.1 + p + 2
        · have hne : (⟨j.1 + p + 1, by omega⟩ : Fin (N + 2)).1 ≠ i.1 + p := by dsimp; omega
          have heq : i.1 = (⟨j.1 + p + 1, by omega⟩ : Fin (N + 2)).1 + 1 := by dsimp; omega
          rw [dite_eq_left h2, matL1Fin_apply, ite_eq_right hne, dite_eq_left heq]
          conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
          refine congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp; omega))) ?_
          exact Finset.prod_congr rfl fun _ _ ↦ rfl
        · have hL0 : matL1Fin p N a i ⟨j.1 + p + 1, by omega⟩ = 0 :=
            matL1Fin_eq_zero (by dsimp; omega) (by dsimp; omega)
          rw [dite_eq_right h2, hL0, zero_mul]
    · intro k _ hk; rw [matA1Fin_eq_zero (fun h ↦ hk (Fin.ext h)), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Finset.sum_eq_zero fun k _ ↦ by rw [matA1Fin_eq_zero (by omega), mul_zero]]
    simp only [hj, and_false, ↓reduceDIte, show i.1 ≠ j.1 + p + 2 by omega]

private lemma matA1Fin_mul_matL1Fin_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (i j : Fin (N + 2)) :
    (matA1Fin p N a * matL1Fin p N a) i j =
      if h : i.1 = j.1 + 1 ∧ p ≤ j.1 then
        a ⟨j.1, by omega⟩ * ∏ u : Fin p, a ⟨j.1 - (u.1 + 1), by omega⟩
      else if h2 : i.1 = j.1 + p + 2 then
        ∏ s : Fin (p + 2), a ⟨j.1 + s.1, by omega⟩
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : p + 1 ≤ i.1
  · rw [Finset.sum_eq_single (⟨i.1 - (p + 1), by omega⟩ : Fin (N + 2))]
    · rw [matA1Fin_apply, dite_eq_left (by dsimp; omega)]
      by_cases h1 : i.1 = j.1 + 1 ∧ p ≤ j.1
      · have heq1 : j.1 = (⟨i.1 - (p + 1), by omega⟩ : Fin (N + 2)).1 + p := by dsimp; omega
        rw [dite_eq_left h1, matL1Fin_apply, ite_eq_left heq1, mul_one]
        have heq : ∏ s : Fin (p + 1), a ⟨i.1 - (p + 1) + s.1, by omega⟩ =
            ∏ s : Fin (p + 1), a ⟨j.1 - p + s.1, by omega⟩ :=
          Finset.prod_congr rfl fun s _ ↦ by congr 1; ext; dsimp; omega
        rw [heq]; exact prod_fin_succ_left h1.2 (by omega) a
      · rw [dite_eq_right h1]
        by_cases h2 : i.1 = j.1 + p + 2
        · have hne : j.1 ≠ (⟨i.1 - (p + 1), by omega⟩ : Fin (N + 2)).1 + p := by dsimp; omega
          have heq2 : (⟨i.1 - (p + 1), by omega⟩ : Fin (N + 2)).1 = j.1 + 1 := by dsimp; omega
          rw [dite_eq_left h2, matL1Fin_apply, ite_eq_right hne, dite_eq_left heq2, mul_comm]
          conv_rhs => rw [Fin.prod_univ_succ]
          refine congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp))) ?_
          exact Finset.prod_congr rfl fun s _ ↦ congrArg a (Fin.ext (by simp; omega))
        · have hL0 : matL1Fin p N a ⟨i.1 - (p + 1), by omega⟩ j = 0 :=
            matL1Fin_eq_zero (by dsimp; omega) (by dsimp; omega)
          rw [dite_eq_right h2, hL0, mul_zero]
    · intro k _ hk; rw [matA1Fin_eq_zero (fun h ↦ hk (Fin.ext (by dsimp; omega))), zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Finset.sum_eq_zero fun k _ ↦ by rw [matA1Fin_eq_zero (by omega), zero_mul]]
    simp only [show ¬(i.1 = j.1 + 1 ∧ p ≤ j.1) by omega, show i.1 ≠ j.1 + p + 2 by omega,
      ↓reduceDIte]

/-- Exact finite Lax commutator identity for `(matL1Fin p N a, matA1Fin p N a)`. -/
theorem commutator_matL1Fin (p N : ℕ) (a : Fin (N + 1) → ℂ) (i j : Fin (N + 2)) :
    (matL1Fin p N a * matA1Fin p N a - matA1Fin p N a * matL1Fin p N a) i j =
      if h : i.1 = j.1 + 1 then probFinRhs p N a ⟨j.1, by omega⟩ else 0 := by
  rw [Matrix.sub_apply, matL1Fin_mul_matA1Fin_apply, matA1Fin_mul_matL1Fin_apply]
  by_cases h1 : i.1 = j.1 + 1
  · simp only [h1, true_and, ↓reduceDIte, probFinRhs_apply, show j.1 + 1 ≠ j.1 + p + 2 by omega]
    by_cases hR : j.1 + p ≤ N <;> by_cases hL : p ≤ j.1 <;>
      simp only [hR, hL, ↓reduceDIte] <;> ring
  · by_cases h2 : i.1 = j.1 + p + 2
    · rw [dite_eq_right (fun h ↦ h1 h.1), dite_eq_left h2,
        dite_eq_right (fun h ↦ h1 h.1), dite_eq_right h1, sub_self]
    · simp [h1, h2]

private def extFin (N : ℕ) (b : Fin (N + 1) → ℂ) (k : ℕ) : ℂ :=
  if hk : k ≤ N then b ⟨k, by omega⟩ else 0

private lemma matA2Fin_diag (p N : ℕ) (b : Fin (N + 1) → ℂ) (k : Fin (N + p + 1)) :
    matA2Fin p N b k k = -(∑ l ∈ Finset.Icc (k.1 - p) k.1, extFin N b l) := by
  simp only [matA2Fin_apply, ↓reduceIte]; congr 1
  have h1 : (∑ u ∈ Finset.range (p + 1),
      if h : u ≤ k.1 ∧ k.1 - u ≤ N then b ⟨k.1 - u, by omega⟩ else 0) =
      ∑ u ∈ Finset.range (min (p + 1) (k.1 + 1)), extFin N b (k.1 - u) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.mem_range] at hu
      simp only [extFin, show u ≤ k.1 by omega, true_and]
    · intro u hu hnot; simp only [Finset.mem_range] at hu hnot
      simp only [show ¬(u ≤ k.1 ∧ k.1 - u ≤ N) by omega, ↓reduceDIte]
  rw [h1]
  exact Finset.sum_bij (fun u _ ↦ k.1 - u)
    (fun u hu ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hu; omega))
    (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_range] at hu₁ hu₂; omega)
    (fun l hl ↦ ⟨k.1 - l, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega),
      by rw [Finset.mem_Icc] at hl; omega⟩) (fun _ _ ↦ rfl)

private lemma sum_Icc_succ_sub_fin (p : ℕ) (f : ℕ → ℂ) (i : ℕ) :
    (∑ l ∈ Finset.Icc (i - p) i, f l) + f (i + 1) - (∑ l ∈ Finset.Icc (i + 1 - p) (i + 1), f l) -
      (if p ≤ i then f (i - p) else 0) = 0 := by
  by_cases hp : p ≤ i
  · have hL : ∑ l ∈ Finset.Icc (i - p) (i + 1), f l =
        f (i + 1) + ∑ l ∈ Finset.Icc (i - p) i, f l := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
    have hR : ∑ l ∈ Finset.Icc (i - p) (i + 1), f l =
        f (i - p) + ∑ l ∈ Finset.Icc (i + 1 - p) (i + 1), f l := by
      rw [show i + 1 - p = (i - p) + 1 by omega,
        ← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
    simp only [hp, ↓reduceIte]; linear_combination -hL + hR
  · have h1 : i - p = 0 := Nat.sub_eq_zero_of_le (by omega)
    have h2 : i + 1 - p = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hR : ∑ l ∈ Finset.Icc 0 (i + 1), f l = f (i + 1) + ∑ l ∈ Finset.Icc 0 i, f l := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.zero_le _), Finset.sum_insert (by simp)]
    simp only [hp, ↓reduceIte, h1, h2, hR]; ring

private lemma matL2Fin_mul_matA2Fin_apply (p N : ℕ) (b : Fin (N + 1) → ℂ)
    (i j : Fin (N + p + 1)) :
    (matL2Fin p N b * matA2Fin p N b) i j =
      (if h1 : i.1 + 1 < N + p + 1 then matA2Fin p N b ⟨i.1 + 1, h1⟩ j else 0) +
      (if h2 : p ≤ i.1 then
        b ⟨i.1 - p, by omega⟩ * matA2Fin p N b ⟨i.1 - p, by omega⟩ j else 0) := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ s : Fin (N + p + 1), matL2Fin p N b i s * matA2Fin p N b s j =
      (if s.1 = i.1 + 1 then matA2Fin p N b s j else 0) +
      (if h : i.1 = s.1 + p then b ⟨s.1, by omega⟩ * matA2Fin p N b s j else 0) := fun s ↦ by
    by_cases h1 : s.1 = i.1 + 1
    · have h2 : ¬(i.1 = s.1 + p) := by omega
      rw [matL2Fin_apply, ite_eq_left h1, one_mul, ite_eq_left h1, dite_eq_right h2, add_zero]
    · by_cases h2 : i.1 = s.1 + p
      · rw [matL2Fin_apply, ite_eq_right h1, dite_eq_left h2, ite_eq_right h1, zero_add,
          dite_eq_left h2]
      · rw [matL2Fin_eq_zero h1 h2, zero_mul, ite_eq_right h1, dite_eq_right h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
  · by_cases h1 : i.1 + 1 < N + p + 1
    · rw [Finset.sum_eq_single (⟨i.1 + 1, h1⟩ : Fin (N + p + 1))]
      · rw [dite_eq_left h1, ite_eq_left rfl]
      · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h))]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [dite_eq_right h1]
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right (by omega)
  · by_cases h2 : p ≤ i.1
    · rw [Finset.sum_eq_single (⟨i.1 - p, by omega⟩ : Fin (N + p + 1))]
      · have heq : i.1 = (⟨i.1 - p, by omega⟩ : Fin (N + p + 1)).1 + p := by dsimp; omega
        rw [dite_eq_left h2, dite_eq_left heq]
      · intro s _ hs
        rw [dite_eq_right (fun h ↦ hs (Fin.ext (by dsimp; omega)))]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [dite_eq_right h2]
      exact Finset.sum_eq_zero fun s _ ↦ dite_eq_right (by omega)

private lemma matA2Fin_mul_matL2Fin_apply (p N : ℕ) (b : Fin (N + 1) → ℂ)
    (i j : Fin (N + p + 1)) :
    (matA2Fin p N b * matL2Fin p N b) i j =
      matA2Fin p N b i i * matL2Fin p N b i j -
      (if h3 : i.1 + p + 1 < N + p + 1 then matL2Fin p N b ⟨i.1 + p + 1, h3⟩ j else 0) := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ s : Fin (N + p + 1), matA2Fin p N b i s * matL2Fin p N b s j =
      (if s = i then matA2Fin p N b i i * matL2Fin p N b i j else 0) +
      (if s.1 = i.1 + p + 1 then -matL2Fin p N b s j else 0) := fun s ↦ by
    by_cases h1 : s = i
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (show s.1 ≠ s.1 + p + 1 by omega), add_zero]
    · by_cases h2 : s.1 = i.1 + p + 1
      · rw [matA2Fin_apply, ite_eq_right (Ne.symm h1), ite_eq_left h2, neg_one_mul,
          ite_eq_right h1, zero_add, ite_eq_left h2]
      · rw [matA2Fin_eq_zero (Ne.symm h1) h2, zero_mul, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hsum : ∑ s : Fin (N + p + 1), matA2Fin p N b i s * matL2Fin p N b s j =
      (∑ s : Fin (N + p + 1), if s = i then matA2Fin p N b i i * matL2Fin p N b i j else 0) +
      (∑ s : Fin (N + p + 1), if s.1 = i.1 + p + 1 then -matL2Fin p N b s j else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ hsplit s
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [sub_eq_add_neg]; congr 1
  by_cases h3 : i.1 + p + 1 < N + p + 1
  · rw [Finset.sum_eq_single (⟨i.1 + p + 1, h3⟩ : Fin (N + p + 1))]
    · rw [ite_eq_left rfl, dite_eq_left h3]
    · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h))]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [dite_eq_right h3, neg_zero]
    exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right (by omega)

private lemma sum_Icc_extFin_right (p N j : ℕ) (hj : j ≤ N) (b : Fin (N + 1) → ℂ) :
    ∑ l ∈ Finset.Icc j (j + p), extFin N b l =
      b ⟨j, by omega⟩ + ∑ u : Fin (min p (N - j)), b ⟨j + u.1 + 1, by omega⟩ := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
  simp only [extFin, hj, ↓reduceDIte]; congr 1
  have hsub : Finset.Icc (j + 1) (j + min p (N - j)) ⊆ Finset.Icc (j + 1) (j + p) :=
    Finset.Icc_subset_Icc_right (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun l _ ↦ (⟨l - j - 1, by
        have := Finset.mem_Icc.mp ‹_›; omega⟩ : Fin (min p (N - j))))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        rw [Finset.mem_Icc] at hl₁ hl₂; have := congrArg Fin.val h; dsimp at this; omega)
      (fun u _ ↦ ⟨j + u.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; simp only [show l ≤ N by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega)
  · intro l hl hnot; rw [Finset.mem_Icc] at hl hnot
    simp [show ¬(l ≤ N) by omega]

private lemma sum_Icc_extFin_left (p N j : ℕ) (hj : j ≤ N) (b : Fin (N + 1) → ℂ) :
    ∑ l ∈ Finset.Icc (j - p) j, extFin N b l =
      (∑ u : Fin (min p j), b ⟨j - (u.1 + 1), by omega⟩) + b ⟨j, by omega⟩ := by
  by_cases hj0 : j = 0
  · subst hj0; simp [extFin]
  · have hIcc : Finset.Icc (j - p) j = Finset.Icc (j - p) (j - 1 + 1) := by
      rw [show j - 1 + 1 = j by omega]
    rw [hIcc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp),
      show j - 1 + 1 = j by omega, add_comm]
    simp only [extFin, hj, ↓reduceDIte]; congr 1
    refine Finset.sum_bij (fun l _ ↦ (⟨j - l - 1, by
        have := Finset.mem_Icc.mp ‹_›; omega⟩ : Fin (min p j)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        rw [Finset.mem_Icc] at hl₁ hl₂; have := congrArg Fin.val h; dsimp at this; omega)
      (fun u _ ↦ ⟨j - (u.1 + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; simp only [show l ≤ N by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega)

/-- Exact finite Lax commutator identity for `(matL2Fin p N b, matA2Fin p N b)`. -/
theorem commutator_matL2Fin (p N : ℕ) (b : Fin (N + 1) → ℂ) (i j : Fin (N + p + 1)) :
    (matL2Fin p N b * matA2Fin p N b - matA2Fin p N b * matL2Fin p N b) i j =
      if h : i.1 = j.1 + p then sumbFinRhs p N b ⟨j.1, by omega⟩ else 0 := by
  rw [Matrix.sub_apply, matL2Fin_mul_matA2Fin_apply, matA2Fin_mul_matL2Fin_apply]
  by_cases hj1 : j.1 = i.1 + 1
  · have h1 : i.1 + 1 < N + p + 1 := by omega
    have hjeq : (⟨i.1 + 1, h1⟩ : Fin (N + p + 1)) = j := Fin.ext hj1.symm
    have hLij : matL2Fin p N b i j = 1 := by simp [matL2Fin_apply, hj1]
    have h1eq : (if h1' : i.1 + 1 < N + p + 1 then matA2Fin p N b ⟨i.1 + 1, h1'⟩ j else 0) =
        matA2Fin p N b j j := by
      rw [dite_eq_left h1, hjeq]
    have h3eq : (if h3 : i.1 + p + 1 < N + p + 1 then
        matL2Fin p N b ⟨i.1 + p + 1, h3⟩ j else 0) = extFin N b (i.1 + 1) := by
      by_cases h3 : i.1 + p + 1 < N + p + 1
      · have heq1 : j.1 ≠ (⟨i.1 + p + 1, h3⟩ : Fin (N + p + 1)).1 + 1 := by dsimp; omega
        have heq2 : (⟨i.1 + p + 1, h3⟩ : Fin (N + p + 1)).1 = j.1 + p := by dsimp; omega
        rw [dite_eq_left h3, matL2Fin_apply, ite_eq_right heq1, dite_eq_left heq2,
          extFin, dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right h3, extFin, dite_eq_right (by omega)]
    have h2eq : (if h2 : p ≤ i.1 then b ⟨i.1 - p, by omega⟩ *
        matA2Fin p N b ⟨i.1 - p, by omega⟩ j else 0) =
        -(if p ≤ i.1 then extFin N b (i.1 - p) else 0) := by
      by_cases h2 : p ≤ i.1
      · have hne : (⟨i.1 - p, by omega⟩ : Fin (N + p + 1)) ≠ j := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have heq : j.1 = (⟨i.1 - p, by omega⟩ : Fin (N + p + 1)).1 + p + 1 := by dsimp; omega
        rw [dite_eq_left h2, ite_eq_left h2, matA2Fin_apply, ite_eq_right hne,
          ite_eq_left heq, extFin, dite_eq_left (by omega)]
        ring
      · rw [dite_eq_right h2, ite_eq_right h2, neg_zero]
    rw [h1eq, h2eq, h3eq, hLij, mul_one, matA2Fin_diag, matA2Fin_diag,
      dite_eq_right (show ¬(i.1 = j.1 + p) by omega), hj1]
    linear_combination sum_Icc_succ_sub_fin p (extFin N b) i.1
  · by_cases hj2 : j.1 = i.1 + p + 2
    · have h1 : i.1 + 1 < N + p + 1 := by omega
      have h3 : i.1 + p + 1 < N + p + 1 := by omega
      have hne1 : (⟨i.1 + 1, h1⟩ : Fin (N + p + 1)) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have ha1 : matA2Fin p N b ⟨i.1 + 1, h1⟩ j = -1 := by
        simp [matA2Fin_apply, hne1, show j.1 = i.1 + 1 + p + 1 by omega]
      have ha2 : ∀ h2 : p ≤ i.1, matA2Fin p N b ⟨i.1 - p, by omega⟩ j = 0 := fun h2 ↦
        matA2Fin_eq_zero (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (by dsimp; omega)
      have hl1 : matL2Fin p N b i j = 0 := matL2Fin_eq_zero hj1 (by omega)
      have hl2 : matL2Fin p N b ⟨i.1 + p + 1, h3⟩ j = 1 := by
        simp [matL2Fin_apply, show j.1 = i.1 + p + 1 + 1 by omega]
      have hterm1 : (if h1' : i.1 + 1 < N + p + 1 then
          matA2Fin p N b ⟨i.1 + 1, h1'⟩ j else 0) = -1 := by
        rw [dite_eq_left h1, ha1]
      have hterm2 : (if h2 : p ≤ i.1 then
          b ⟨i.1 - p, by omega⟩ * matA2Fin p N b ⟨i.1 - p, by omega⟩ j else 0) = 0 := by
        split_ifs with h2
        · rw [ha2 h2, mul_zero]
        · rfl
      have hterm3 : (if h3' : i.1 + p + 1 < N + p + 1 then
          matL2Fin p N b ⟨i.1 + p + 1, h3'⟩ j else 0) = 1 := by
        rw [dite_eq_left h3, hl2]
      rw [hterm1, hterm2, hterm3, hl1, mul_zero,
        dite_eq_right (show ¬(i.1 = j.1 + p) by omega)]
      ring
    · by_cases hij : i.1 = j.1 + p
      · have h2 : p ≤ i.1 := by omega
        have hsub : (⟨i.1 - p, by omega⟩ : Fin (N + p + 1)) = j := Fin.ext (by dsimp; omega)
        have ha1 : ∀ h1 : i.1 + 1 < N + p + 1, matA2Fin p N b ⟨i.1 + 1, h1⟩ j = 0 := fun h1 ↦
          matA2Fin_eq_zero (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h ↦ by dsimp at h; omega)
        have hl1 : matL2Fin p N b i j = b ⟨j.1, by omega⟩ := by
          rw [matL2Fin_apply, ite_eq_right hj1, dite_eq_left hij]
        have hl3 : ∀ h3 : i.1 + p + 1 < N + p + 1, matL2Fin p N b ⟨i.1 + p + 1, h3⟩ j = 0 :=
          fun h3 ↦ matL2Fin_eq_zero (fun h ↦ by dsimp at h; omega) (fun h ↦ by dsimp at h; omega)
        have hsum1 : (if h1 : i.1 + 1 < N + p + 1 then matA2Fin p N b ⟨i.1 + 1, h1⟩ j else 0) = 0 :=
          by split_ifs with h1
             · exact ha1 h1
             · rfl
        have hsum3 : (if h3 : i.1 + p + 1 < N + p + 1 then
            matL2Fin p N b ⟨i.1 + p + 1, h3⟩ j else 0) = 0 :=
          by split_ifs with h3
             · exact hl3 h3
             · rfl
        have hterm2 : (if h2' : p ≤ i.1 then
            b ⟨i.1 - p, by omega⟩ * matA2Fin p N b ⟨i.1 - p, by omega⟩ j else 0) =
            b ⟨j.1, by omega⟩ * matA2Fin p N b j j := by
          rw [dite_eq_left h2]
          have hbeq : (⟨i.1 - p, by omega⟩ : Fin (N + 1)) = ⟨j.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hbeq, hsub]
        rw [hsum1, hsum3, hterm2, hl1, matA2Fin_diag, matA2Fin_diag, dite_eq_left hij,
          show i.1 = j.1 + p from hij, Nat.add_sub_cancel,
          sum_Icc_extFin_right p N j.1 (by omega) b,
          sum_Icc_extFin_left p N j.1 (by omega) b, sumbFinRhs_apply]
        ring
      · have hsum1 : (if h1 : i.1 + 1 < N + p + 1 then matA2Fin p N b ⟨i.1 + 1, h1⟩ j else 0) = 0 :=
          by split_ifs with h1
             · exact matA2Fin_eq_zero
                 (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
                 (fun h ↦ by dsimp at h; omega)
             · rfl
        have hsum2 : (if h2 : p ≤ i.1 then b ⟨i.1 - p, by omega⟩ *
            matA2Fin p N b ⟨i.1 - p, by omega⟩ j else 0) = 0 :=
          by split_ifs with h2
             · rw [matA2Fin_eq_zero
                 (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
                 (fun h ↦ by dsimp at h; omega), mul_zero]
             · rfl
        have hsum3 : (if h3 : i.1 + p + 1 < N + p + 1 then
            matL2Fin p N b ⟨i.1 + p + 1, h3⟩ j else 0) = 0 :=
          by split_ifs with h3
             · exact matL2Fin_eq_zero (fun h ↦ by dsimp at h; omega) (fun h ↦ by dsimp at h; omega)
             · rfl
        rw [hsum1, hsum2, hsum3, matL2Fin_eq_zero hj1 hij, mul_zero, sub_zero, add_zero, sub_zero,
          dite_eq_right hij]

/-- Entrywise Lax equation for `matL1Fin` is equivalent to the finite multiplicative lattice ODE. -/
theorem hasDerivWithinAt_matL1Fin_iff (p N : ℕ) (a : ℝ → Fin (N + 1) → ℂ) (s : Set ℝ) (t : ℝ) :
    (∀ i j, HasDerivWithinAt (fun τ ↦ matL1Fin p N (a τ) i j)
      ((matL1Fin p N (a t) * matA1Fin p N (a t) - matA1Fin p N (a t) * matL1Fin p N (a t)) i j)
      s t) ↔
      ∀ j : Fin (N + 1), HasDerivWithinAt (fun τ ↦ a τ j) (probFinRhs p N (a t) j) s t := by
  simp_rw [commutator_matL1Fin]
  refine ⟨fun h j ↦ ?_, fun h i j ↦ ?_⟩
  · have hj := h ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩
    simp only [↓reduceDIte] at hj
    have hfun : (fun τ ↦ matL1Fin p N (a τ) ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩) =
        fun τ ↦ a τ j := funext fun τ ↦ by
      simp [matL1Fin_apply, show j.1 ≠ j.1 + 1 + p by omega]
    rwa [hfun] at hj
  · by_cases h1 : j.1 = i.1 + p
    · have hfun : (fun τ ↦ matL1Fin p N (a τ) i j) = fun _ ↦ 1 :=
        funext fun τ ↦ by rw [matL1Fin_apply, ite_eq_left h1]
      rw [hfun, dite_eq_right (show ¬(i.1 = j.1 + 1) by omega)]
      exact hasDerivWithinAt_const t s 1
    · by_cases h2 : i.1 = j.1 + 1
      · have hfun : (fun τ ↦ matL1Fin p N (a τ) i j) = fun τ ↦ a τ ⟨j.1, by omega⟩ :=
          funext fun τ ↦ by rw [matL1Fin_apply, ite_eq_right h1, dite_eq_left h2]
        rw [hfun, dite_eq_left h2]
        exact h ⟨j.1, by omega⟩
      · have hfun : (fun τ ↦ matL1Fin p N (a τ) i j) = fun _ ↦ 0 :=
          funext fun τ ↦ matL1Fin_eq_zero h1 h2
        rw [hfun, dite_eq_right h2]
        exact hasDerivWithinAt_const t s 0

/-- Entrywise Lax equation for `matL2Fin` is equivalent to the finite additive lattice ODE. -/
theorem hasDerivWithinAt_matL2Fin_iff (p N : ℕ) (b : ℝ → Fin (N + 1) → ℂ) (s : Set ℝ) (t : ℝ) :
    (∀ i j, HasDerivWithinAt (fun τ ↦ matL2Fin p N (b τ) i j)
      ((matL2Fin p N (b t) * matA2Fin p N (b t) - matA2Fin p N (b t) * matL2Fin p N (b t)) i j)
      s t) ↔
      ∀ j : Fin (N + 1), HasDerivWithinAt (fun τ ↦ b τ j) (sumbFinRhs p N (b t) j) s t := by
  simp_rw [commutator_matL2Fin]
  refine ⟨fun h j ↦ ?_, fun h i j ↦ ?_⟩
  · have hj := h ⟨j.1 + p, by omega⟩ ⟨j.1, by omega⟩
    simp only [↓reduceDIte] at hj
    have hfun : (fun τ ↦ matL2Fin p N (b τ) ⟨j.1 + p, by omega⟩ ⟨j.1, by omega⟩) =
        fun τ ↦ b τ j := funext fun τ ↦ by
      simp [matL2Fin_apply, show j.1 ≠ j.1 + p + 1 by omega]
    rwa [hfun] at hj
  · by_cases h1 : j.1 = i.1 + 1
    · have hfun : (fun τ ↦ matL2Fin p N (b τ) i j) = fun _ ↦ 1 :=
        funext fun τ ↦ by rw [matL2Fin_apply, ite_eq_left h1]
      rw [hfun, dite_eq_right (show ¬(i.1 = j.1 + p) by omega)]
      exact hasDerivWithinAt_const t s 1
    · by_cases h2 : i.1 = j.1 + p
      · have hfun : (fun τ ↦ matL2Fin p N (b τ) i j) = fun τ ↦ b τ ⟨j.1, by omega⟩ :=
          funext fun τ ↦ by rw [matL2Fin_apply, ite_eq_right h1, dite_eq_left h2]
        rw [hfun, dite_eq_left h2]
        exact h ⟨j.1, by omega⟩
      · have hfun : (fun τ ↦ matL2Fin p N (b τ) i j) = fun _ ↦ 0 :=
          funext fun τ ↦ matL2Fin_eq_zero h1 h2
        rw [hfun, dite_eq_right h2]
        exact hasDerivWithinAt_const t s 0

end FiniteLaxPairs

/-! ### Finite Moments, Sparsity, Leading Moments, and Moment Evolution -/

section FiniteMomentsAndEvolution

/-- Full 3-argument finite moment family of `matL1Fin p N a` for use with
`BandOperator.hankelMatrix` and `BandOperator.hankelDet`. -/
def momentSeqL1Fin (p N : ℕ) (a : Fin (N + 1) → ℂ) : ℕ → ℕ → ℕ → ℂ :=
  BandOperator.finMoment (matL1Fin p N a)

theorem momentSeqL1Fin_def (p N : ℕ) (a : Fin (N + 1) → ℂ) :
    momentSeqL1Fin p N a = BandOperator.finMoment (matL1Fin p N a) := by rfl

@[simp, grind =] theorem momentSeqL1Fin_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (k m n : ℕ) :
    momentSeqL1Fin p N a k m n = BandOperator.finMoment (matL1Fin p N a) k m n := by rfl

/-- The `k`-th finite moment `S_k^{m+1} = (L1_N ^ k)_{m, 0}` (0-based `m`). -/
def momentL1Fin (p N : ℕ) (a : Fin (N + 1) → ℂ) (k m : ℕ) : ℂ :=
  BandOperator.finMoment (matL1Fin p N a) k m 0

theorem momentL1Fin_def (p N : ℕ) (a : Fin (N + 1) → ℂ) (k m : ℕ) :
    momentL1Fin p N a k m = BandOperator.finMoment (matL1Fin p N a) k m 0 := by rfl

@[simp, grind =] theorem momentL1Fin_of_lt (p N : ℕ) (a : Fin (N + 1) → ℂ) (k : ℕ) {m : ℕ}
    (hm : m < N + 2) :
    momentL1Fin p N a k m = (matL1Fin p N a ^ k) ⟨m, hm⟩ ⟨0, by omega⟩ :=
  BandOperator.finMoment_of_lt (matL1Fin p N a) k hm (by omega)

/-- Full 3-argument finite moment family of `matL2Fin p N b` for use with
`BandOperator.hankelMatrix` and `BandOperator.hankelDet`. -/
def momentSeqL2Fin (p N : ℕ) (b : Fin (N + 1) → ℂ) : ℕ → ℕ → ℕ → ℂ :=
  BandOperator.finMoment (matL2Fin p N b)

theorem momentSeqL2Fin_def (p N : ℕ) (b : Fin (N + 1) → ℂ) :
    momentSeqL2Fin p N b = BandOperator.finMoment (matL2Fin p N b) := by rfl

@[simp, grind =] theorem momentSeqL2Fin_apply (p N : ℕ) (b : Fin (N + 1) → ℂ) (k m n : ℕ) :
    momentSeqL2Fin p N b k m n = BandOperator.finMoment (matL2Fin p N b) k m n := by rfl

/-- The `k`-th finite moment `\tilde S_k^{n+1} = (L2_N ^ k)_{0, n}` (0-based `n`). -/
def momentL2Fin (p N : ℕ) (b : Fin (N + 1) → ℂ) (k n : ℕ) : ℂ :=
  BandOperator.finMoment (matL2Fin p N b) k 0 n

theorem momentL2Fin_def (p N : ℕ) (b : Fin (N + 1) → ℂ) (k n : ℕ) :
    momentL2Fin p N b k n = BandOperator.finMoment (matL2Fin p N b) k 0 n := by rfl

@[simp, grind =] theorem momentL2Fin_of_lt (p N : ℕ) (b : Fin (N + 1) → ℂ) (k : ℕ) {n : ℕ}
    (hn : n < N + p + 1) :
    momentL2Fin p N b k n = (matL2Fin p N b ^ k) ⟨0, by omega⟩ ⟨n, hn⟩ :=
  BandOperator.finMoment_of_lt (matL2Fin p N b) k (by omega) hn

/-- Sparsity of powers of `matL1Fin p N a`: `(L1_N ^ k) i j = 0` unless `j + k ≡ i (mod p + 1)`. -/
theorem matL1Fin_pow_apply_eq_zero_of_mod_ne (p N : ℕ) (a : Fin (N + 1) → ℂ)
    {k : ℕ} {i j : Fin (N + 2)} (hk : (j.1 + k) % (p + 1) ≠ i.1 % (p + 1)) :
    (matL1Fin p N a ^ k) i j = 0 := by
  induction k generalizing j with
  | zero => rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ hk (by simp [h])
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs1 : j.1 = s.1 + p
    · rw [ih (by rwa [show (s.1 + k) % (p + 1) = (j.1 + (k + 1)) % (p + 1) by
        rw [show j.1 + (k + 1) = (s.1 + k) + (p + 1) by omega, Nat.add_mod_right]]), zero_mul]
    · by_cases hs2 : s.1 = j.1 + 1
      · rw [ih (by rwa [show s.1 + k = j.1 + (k + 1) by omega]), zero_mul]
      · rw [matL1Fin_eq_zero hs1 hs2, mul_zero]

/-- Finite moment sparsity for `L1_N`: for `m < p`, `momentL1Fin p N a k m = 0` unless
`k ≡ m (mod p + 1)`. -/
theorem momentL1Fin_eq_zero_of_mod_ne {p N : ℕ} (a : Fin (N + 1) → ℂ) {k m : ℕ} (hm : m < p)
    (hk : k % (p + 1) ≠ m) : momentL1Fin p N a k m = 0 := by
  rw [momentL1Fin_def, BandOperator.finMoment_def]
  split_ifs with hmL h0
  · exact matL1Fin_pow_apply_eq_zero_of_mod_ne p N a
      (by rwa [zero_add, Nat.mod_eq_of_lt (lt_trans hm (Nat.lt_succ_self p))])
  · rfl
  · rfl

/-- Sparsity of powers of `matL2Fin p N b`: `(L2_N ^ k) i j = 0` unless `i + k ≡ j (mod p + 1)`. -/
theorem matL2Fin_pow_apply_eq_zero_of_mod_ne (p N : ℕ) (b : Fin (N + 1) → ℂ)
    {k : ℕ} {i j : Fin (N + p + 1)} (hk : (i.1 + k) % (p + 1) ≠ j.1 % (p + 1)) :
    (matL2Fin p N b ^ k) i j = 0 := by
  induction k generalizing i with
  | zero => rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ hk (by simp [h])
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs1 : s.1 = i.1 + 1
    · rw [ih (by rwa [show s.1 + k = i.1 + (k + 1) by omega]), mul_zero]
    · by_cases hs2 : i.1 = s.1 + p
      · rw [ih (by rwa [show (s.1 + k) % (p + 1) = (i.1 + (k + 1)) % (p + 1) by
          rw [show i.1 + (k + 1) = (s.1 + k) + (p + 1) by omega, Nat.add_mod_right]]), mul_zero]
      · rw [matL2Fin_eq_zero hs1 hs2, zero_mul]

/-- Finite moment sparsity for `L2_N`: for `n < p`, `momentL2Fin p N b k n = 0` unless
`k ≡ n (mod p + 1)`. -/
theorem momentL2Fin_eq_zero_of_mod_ne {p N : ℕ} (b : Fin (N + 1) → ℂ) {k n : ℕ} (hn : n < p)
    (hk : k % (p + 1) ≠ n) : momentL2Fin p N b k n = 0 := by
  rw [momentL2Fin_def, BandOperator.finMoment_def]
  split_ifs with h0 hnL
  · exact matL2Fin_pow_apply_eq_zero_of_mod_ne p N b
      (by rwa [zero_add, Nat.mod_eq_of_lt (lt_trans hn (Nat.lt_succ_self p))])
  · rfl
  · rfl

private lemma matL1Fin_pow_col_step {p N : ℕ} (a : Fin (N + 1) → ℂ) (k : ℕ) (i : Fin (N + 2))
    {j : ℕ} (hj : j < p) (hjN : j + 1 < N + 2) :
    (matL1Fin p N a ^ (k + 1)) i ⟨j, by omega⟩ =
      (matL1Fin p N a ^ k) i ⟨j + 1, hjN⟩ * a ⟨j, by omega⟩ := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨j + 1, hjN⟩ : Fin (N + 2))]
  · simp [matL1Fin_apply, show j ≠ j + 1 + p by omega]
  · intro s _ hs
    have hs1 : s.1 ≠ j + 1 := fun h ↦ hs (Fin.ext h)
    have hs2 : j ≠ s.1 + p := by omega
    rw [matL1Fin_eq_zero hs2 hs1, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma matL1Fin_pow_col_chain {p N : ℕ} (a : Fin (N + 1) → ℂ) (k : ℕ) (i : Fin (N + 2)) :
    ∀ (d : ℕ) (_hd : d ≤ p) (hdN : d < N + 2) (_hdN1 : d ≤ N + 1),
      (matL1Fin p N a ^ (k + d)) i ⟨0, by omega⟩ =
        (matL1Fin p N a ^ k) i ⟨d, hdN⟩ * ∏ s : Fin d, a ⟨s.1, by omega⟩
  | 0, _, _, _ => by simp
  | d + 1, hd, hdN, hdN1 => by
    have hdN' : d < N + 2 := by omega
    have hdN1' : d ≤ N + 1 := by omega
    have hstep := @matL1Fin_pow_col_chain p N a (k + 1) i d (by omega) hdN' hdN1'
    rw [show k + (d + 1) = (k + 1) + d by omega, hstep,
      matL1Fin_pow_col_step a k i (by omega) hdN, Fin.prod_univ_castSucc]
    have hprod_eq : ∏ s : Fin d, a ⟨s.1, by omega⟩ =
        ∏ x : Fin d, a ⟨(Fin.castSucc x).1, by omega⟩ :=
      Finset.prod_congr rfl fun _ _ ↦ rfl
    have hlast : a ⟨(Fin.last d).1, by omega⟩ = a ⟨d, by omega⟩ := rfl
    rw [hlast, ← hprod_eq]; ring

/-- Finite leading diagonal moment for `L1_N`: for `m < p`,
`momentL1Fin p N a m m = ∏ s : Fin m, a ⟨s.1, _⟩`. -/
theorem momentL1Fin_self {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N) (a : Fin (N + 1) → ℂ)
    {m : ℕ} (hm : m < p) :
    momentL1Fin p N a m m = ∏ s : Fin m, a ⟨s.1, by omega⟩ := by
  have hmN : m < N + 2 := by omega
  have hmN1 : m ≤ N + 1 := by omega
  rw [momentL1Fin_of_lt p N a m hmN]
  have h := @matL1Fin_pow_col_chain p N a 0 ⟨m, hmN⟩ m (by omega) hmN hmN1
  rw [zero_add] at h
  rw [h, pow_zero]
  have hone : (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) ⟨m, hmN⟩ ⟨m, hmN⟩ = 1 :=
    Matrix.one_apply_eq (⟨m, hmN⟩ : Fin (N + 2))
  rw [hone, one_mul]

/-- Finite `(p + 1)`-st `(0, 0)` moment for `L1_N`:
`momentL1Fin p N a (p + 1) 0 = ∏ s : Fin p, a ⟨s.1, _⟩`. -/
theorem momentL1Fin_p_add_one {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N) (a : Fin (N + 1) → ℂ) :
    momentL1Fin p N a (p + 1) 0 = ∏ s : Fin p, a ⟨s.1, by omega⟩ := by
  rw [momentL1Fin_of_lt p N a (p + 1) (by omega)]
  have h := @matL1Fin_pow_col_chain p N a 1 ⟨0, by omega⟩ p (le_refl p) (by omega) (by omega)
  have heq : (⟨p, by omega⟩ : Fin (N + 2)).1 = (⟨0, by omega⟩ : Fin (N + 2)).1 + p := by
    dsimp; omega
  rw [show p + 1 = 1 + p by omega, h, pow_one, matL1Fin_apply, ite_eq_left heq, one_mul]

private lemma matL2Fin_pow_row_step {p N : ℕ} (b : Fin (N + 1) → ℂ) (k : ℕ) {i : ℕ} (hi : i < p)
    (j : Fin (N + p + 1)) :
    (matL2Fin p N b ^ (k + 1)) ⟨i, by omega⟩ j = (matL2Fin p N b ^ k) ⟨i + 1, by omega⟩ j := by
  rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (N + p + 1))]
  · simp [matL2Fin_apply]
  · intro s _ hs
    have hs1 : s.1 ≠ i + 1 := fun h ↦ hs (Fin.ext h)
    have hs2 : i ≠ s.1 + p := by omega
    rw [matL2Fin_eq_zero hs1 hs2, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma matL2Fin_pow_row_chain {p N : ℕ} (b : Fin (N + 1) → ℂ) (k : ℕ) (j : Fin (N + p + 1)) :
    ∀ (d : ℕ) (hd : d ≤ p),
      (matL2Fin p N b ^ (k + d)) ⟨0, by omega⟩ j = (matL2Fin p N b ^ k) ⟨d, by omega⟩ j
  | 0, _ => by simp
  | d + 1, hd => by
    rw [show k + (d + 1) = (k + 1) + d by omega, matL2Fin_pow_row_chain b (k + 1) j d (by omega),
      matL2Fin_pow_row_step b k (by omega) j]

private lemma matL2Fin_pow_eq_zero_of_lt {p N : ℕ} (b : Fin (N + 1) → ℂ) :
    ∀ (k : ℕ) (s : Fin (N + p + 1)), k < s.1 → (matL2Fin p N b ^ k) ⟨0, by omega⟩ s = 0
  | 0, s, hks => by
    rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
  | k + 1, s, hks => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu1 : s.1 = u.1 + 1
    · rw [matL2Fin_pow_eq_zero_of_lt b k u (by omega), zero_mul]
    · by_cases hu2 : u.1 = s.1 + p
      · rw [matL2Fin_pow_eq_zero_of_lt b k u (by omega), zero_mul]
      · rw [matL2Fin_eq_zero hu1 hu2, mul_zero]

private lemma matL2Fin_pow_superdiag {p N : ℕ} (b : Fin (N + 1) → ℂ) :
    ∀ (k : ℕ) (hk : k < N + p + 1), (matL2Fin p N b ^ k) ⟨0, by omega⟩ ⟨k, hk⟩ = 1
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (N + p + 1))]
    · rw [matL2Fin_pow_superdiag b k (by omega), one_mul]; simp [matL2Fin_apply]
    · intro s _ hs
      by_cases hs1 : k + 1 = s.1 + 1
      · exact False.elim (hs (Fin.ext (by dsimp; omega)))
      · by_cases hs2 : s.1 = k + 1 + p
        · rw [matL2Fin_pow_eq_zero_of_lt b k s (by omega), zero_mul]
        · rw [matL2Fin_eq_zero hs1 hs2, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Finite leading superdiagonal moment for `L2_N`: for `n < p`, `momentL2Fin p N b n n = 1`. -/
theorem momentL2Fin_self {p N : ℕ} (b : Fin (N + 1) → ℂ) {n : ℕ} (hn : n < p) :
    momentL2Fin p N b n n = 1 := by
  rw [momentL2Fin_of_lt p N b n (by omega)]
  exact matL2Fin_pow_superdiag b n (by omega)

/-- Finite sub-leading moment for `L2_N`: for `n < p`,
`momentL2Fin p N b (n + p + 1) n = ∑ l : Fin (n + 1), b ⟨l.1, _⟩`. -/
theorem momentL2Fin_add_p_add_one {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    (b : Fin (N + 1) → ℂ) {n : ℕ} (hn : n < p) :
    momentL2Fin p N b (n + p + 1) n = ∑ l : Fin (n + 1), b ⟨l.1, by omega⟩ := by
  rw [momentL2Fin_of_lt p N b (n + p + 1) (by omega)]
  induction n with
  | zero =>
    rw [zero_add, pow_succ, Matrix.mul_apply,
      Finset.sum_eq_single (⟨p, by omega⟩ : Fin (N + p + 1))]
    · have hne : (⟨0, by omega⟩ : Fin (N + p + 1)).1 ≠
          (⟨p, by omega⟩ : Fin (N + p + 1)).1 + 1 := by dsimp; omega
      have heq : (⟨p, by omega⟩ : Fin (N + p + 1)).1 =
          (⟨0, by omega⟩ : Fin (N + p + 1)).1 + p := by dsimp; omega
      rw [matL2Fin_pow_superdiag b p (by omega), one_mul, matL2Fin_apply,
        ite_eq_right hne, dite_eq_left heq]
      simp
    · intro s _ hs
      have hs1 : (0 : ℕ) ≠ s.1 + 1 := by omega
      have hs2 : s.1 ≠ 0 + p := fun h ↦ hs (Fin.ext (by dsimp; omega))
      rw [matL2Fin_eq_zero hs1 hs2, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  | succ k ih =>
    rw [show k + 1 + p + 1 = (k + p + 1) + 1 by omega, pow_succ, Matrix.mul_apply]
    have hsplit : ∀ s : Fin (N + p + 1),
        (matL2Fin p N b ^ (k + p + 1)) ⟨0, by omega⟩ s * matL2Fin p N b s ⟨k + 1, by omega⟩ =
        (if s.1 = k then (matL2Fin p N b ^ (k + p + 1)) ⟨0, by omega⟩ s else 0) +
        (if s.1 = k + 1 + p then
          (matL2Fin p N b ^ (k + p + 1)) ⟨0, by omega⟩ s * b ⟨k + 1, by omega⟩ else 0) :=
      fun s ↦ by
        by_cases h1 : s.1 = k
        · have h2 : ¬(s.1 = k + 1 + p) := by omega
          have hk1 : k + 1 = s.1 + 1 := by omega
          rw [matL2Fin_apply, ite_eq_left hk1, mul_one, ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : s.1 = k + 1 + p
          · have hk1 : k + 1 ≠ s.1 + 1 := by omega
            have hs_eq : s.1 = (⟨k + 1, by omega⟩ : Fin (N + p + 1)).1 + p := by dsimp; omega
            rw [matL2Fin_apply, ite_eq_right hk1, dite_eq_left hs_eq,
              ite_eq_right h1, zero_add, ite_eq_left h2]
          · have hs1 : k + 1 ≠ s.1 + 1 := fun h ↦ h1 (by omega)
            rw [matL2Fin_eq_zero hs1 h2, mul_zero, ite_eq_right h1, ite_eq_right h2, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (N + p + 1)),
      Finset.sum_eq_single (⟨k + 1 + p, by omega⟩ : Fin (N + p + 1))]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ih (by omega)]
      have hsum_succ : ∑ l : Fin (k + 2), b ⟨l.1, by omega⟩ =
          (∑ l : Fin (k + 1), b ⟨l.1, by omega⟩) + b ⟨k + 1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        have hcast : ∑ i : Fin (k + 1), b ⟨(Fin.castSucc i).1, by omega⟩ =
            ∑ l : Fin (k + 1), b ⟨l.1, by omega⟩ := Finset.sum_congr rfl fun _ _ ↦ rfl
        have hlast : b ⟨(Fin.last (k + 1)).1, by omega⟩ = b ⟨k + 1, by omega⟩ := rfl
        rw [hcast, hlast]
      rw [hsum_succ, show (⟨k + 1 + p, by omega⟩ : Fin (N + p + 1)) =
          ⟨k + p + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        matL2Fin_pow_superdiag b (k + p + 1) (by omega), one_mul]
    · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma hasDerivWithinAt_mat_pow_of_lax {n : ℕ} {L A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {s : Set ℝ} {t : ℝ}
    (hL : ∀ i j, HasDerivWithinAt (fun τ ↦ L τ i j) ((L t * A t - A t * L t) i j) s t) :
    ∀ k i j, HasDerivWithinAt (fun τ ↦ (L τ ^ k) i j)
      (((L t ^ k) * A t - A t * (L t ^ k)) i j) s t
  | 0, i, j => by
    simp only [pow_zero, one_mul, mul_one, sub_self]; exact hasDerivWithinAt_const t s _
  | k + 1, i, j => by
    have hmul : ∀ τ, (L τ ^ (k + 1)) i j = ∑ r : Fin n, (L τ ^ k) i r * L τ r j := fun τ ↦ by
      rw [pow_succ, Matrix.mul_apply]
    simp_rw [hmul]
    have hsum : HasDerivWithinAt (fun τ ↦ ∑ r : Fin n, (L τ ^ k) i r * L τ r j)
        (∑ r : Fin n, (((L t ^ k) * A t - A t * (L t ^ k)) i r * L t r j +
          (L t ^ k) i r * (L t * A t - A t * L t) r j)) s t :=
      HasDerivWithinAt.fun_sum fun r _ ↦
        (hasDerivWithinAt_mat_pow_of_lax hL k i r).mul (hL r j)
    convert hsum using 1
    have h1 : (L t ^ (k + 1) * A t - A t * L t ^ (k + 1)) i j =
        ((L t ^ k * A t - A t * L t ^ k) * L t + L t ^ k * (L t * A t - A t * L t)) i j := by
      have hmat : L t ^ (k + 1) * A t - A t * L t ^ (k + 1) =
          (L t ^ k * A t - A t * L t ^ k) * L t + L t ^ k * (L t * A t - A t * L t) := by
        simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [hmat]
    rw [h1, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

private lemma matL1Fin_pow_commutator_m_zero {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    (a : Fin (N + 1) → ℂ) (k : ℕ) {m : ℕ} (hm : m < p) :
    ((matL1Fin p N a ^ k) * matA1Fin p N a - matA1Fin p N a * (matL1Fin p N a ^ k))
        ⟨m, by omega⟩ ⟨0, by omega⟩ =
      momentL1Fin p N a (k + p + 1) m -
        momentL1Fin p N a (p + 1) 0 * momentL1Fin p N a k m := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hright : ∑ s : Fin (N + 2),
      matA1Fin p N a ⟨m, by omega⟩ s * (matL1Fin p N a ^ k) s ⟨0, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      have hne : m ≠ s.1 + p + 1 := by omega
      rw [matA1Fin_eq_zero hne, zero_mul]
  rw [hright, sub_zero, Finset.sum_eq_single (⟨p + 1, by omega⟩ : Fin (N + 2))]
  · have hA_cond : (⟨p + 1, by omega⟩ : Fin (N + 2)).1 =
        (⟨0, by omega⟩ : Fin (N + 2)).1 + p + 1 := by dsimp; omega
    rw [matA1Fin_apply, dite_eq_left hA_cond]
    have hchain := @matL1Fin_pow_col_chain p N a (k + 1) ⟨m, by omega⟩ p (le_refl p)
      (by omega) (by omega)
    have hcolp : (matL1Fin p N a ^ (k + 1)) ⟨m, by omega⟩ ⟨p, by omega⟩ =
        (matL1Fin p N a ^ k) ⟨m, by omega⟩ ⟨0, by omega⟩ +
          (matL1Fin p N a ^ k) ⟨m, by omega⟩ ⟨p + 1, by omega⟩ * a ⟨p, by omega⟩ := by
      rw [pow_succ, Matrix.mul_apply]
      have hsp : ∀ s : Fin (N + 2),
          (matL1Fin p N a ^ k) ⟨m, by omega⟩ s * matL1Fin p N a s ⟨p, by omega⟩ =
          (if s.1 = 0 then (matL1Fin p N a ^ k) ⟨m, by omega⟩ s else 0) +
          (if s.1 = p + 1 then
            (matL1Fin p N a ^ k) ⟨m, by omega⟩ s * a ⟨p, by omega⟩ else 0) := fun s ↦ by
        by_cases h0 : s.1 = 0
        · have h1 : ¬(s.1 = p + 1) := by omega
          have hp0 : p = s.1 + p := by omega
          rw [matL1Fin_apply, ite_eq_left hp0, mul_one, ite_eq_left h0, ite_eq_right h1, add_zero]
        · by_cases h1 : s.1 = p + 1
          · have hp0 : p ≠ s.1 + p := by omega
            rw [matL1Fin_apply, ite_eq_right hp0, dite_eq_left h1, ite_eq_right h0, zero_add,
              ite_eq_left h1]
          · have hp0 : p ≠ s.1 + p := fun h ↦ h0 (by omega)
            rw [matL1Fin_eq_zero hp0 h1, mul_zero, ite_eq_right h0, ite_eq_right h1, add_zero]
      simp_rw [hsp, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N + 2)),
        Finset.sum_eq_single (⟨p + 1, by omega⟩ : Fin (N + 2))]
      · rw [ite_eq_left rfl, ite_eq_left rfl]
      · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [momentL1Fin_of_lt p N a (k + p + 1) (by omega),
      momentL1Fin_of_lt p N a k (by omega), momentL1Fin_p_add_one hp hN a,
      show k + p + 1 = (k + 1) + p by omega, hchain, hcolp, Fin.prod_univ_castSucc]
    have hlast : a ⟨(⟨0, by omega⟩ : Fin (N + 2)).1 + (Fin.last p).1, by omega⟩ =
        a ⟨p, by omega⟩ := by congr 1; ext; simp
    have hprod1 : ∏ s : Fin p, a ⟨s.1, by omega⟩ =
        ∏ x : Fin p, a ⟨(⟨0, by omega⟩ : Fin (N + 2)).1 + (Fin.castSucc x).1, by omega⟩ :=
      Finset.prod_congr rfl fun _ _ ↦ by congr 1; ext; simp
    rw [hlast, ← hprod1]
    ring
  · intro s _ hs
    have hne : s.1 ≠ (⟨0, by omega⟩ : Fin (N + 2)).1 + p + 1 := fun h ↦ by
      apply hs; apply Fin.ext; dsimp at h ⊢; omega
    rw [matA1Fin_eq_zero hne, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma matL2Fin_pow_commutator_zero_n {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    (b : Fin (N + 1) → ℂ) (k : ℕ) {n : ℕ} (hn : n < p) :
    ((matL2Fin p N b ^ k) * matA2Fin p N b - matA2Fin p N b * (matL2Fin p N b ^ k))
        ⟨0, by omega⟩ ⟨n, by omega⟩ =
      momentL2Fin p N b (k + p + 1) n -
        momentL2Fin p N b (n + p + 1) n * momentL2Fin p N b k n := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hleft : ∑ s : Fin (N + p + 1),
      (matL2Fin p N b ^ k) ⟨0, by omega⟩ s * matA2Fin p N b s ⟨n, by omega⟩ =
      -(∑ l : Fin (n + 1), b ⟨l.1, by omega⟩) *
        (matL2Fin p N b ^ k) ⟨0, by omega⟩ ⟨n, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (N + p + 1))]
    · rw [matA2Fin_diag, show n - p = 0 by omega, mul_comm]; congr 1; congr 1
      refine Finset.sum_bij (fun l _ ↦ (⟨l, by
          have hmem := Finset.mem_Icc.mp ‹_›; dsimp at hmem; omega⟩ : Fin (n + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l₁ _ l₂ _ h ↦ congrArg Fin.val h)
        (fun l _ ↦ ⟨l.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by dsimp; omega⟩, Fin.ext rfl⟩)
        (fun l hl ↦ by
          rw [Finset.mem_Icc] at hl; dsimp at hl
          have hlN : l ≤ N := by omega
          rw [extFin, dite_eq_left hlN])
    · intro s _ hs
      have hne : n ≠ s.1 + p + 1 := by omega
      rw [matA2Fin_eq_zero hs hne, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hright : ∑ s : Fin (N + p + 1),
      matA2Fin p N b ⟨0, by omega⟩ s * (matL2Fin p N b ^ k) s ⟨n, by omega⟩ =
      -b ⟨0, by omega⟩ * (matL2Fin p N b ^ k) ⟨0, by omega⟩ ⟨n, by omega⟩ -
        (matL2Fin p N b ^ k) ⟨p + 1, by omega⟩ ⟨n, by omega⟩ := by
    have ha_diag0 : matA2Fin p N b ⟨0, by omega⟩ ⟨0, by omega⟩ = -b ⟨0, by omega⟩ := by
      rw [matA2Fin_diag]; simp [extFin]
    have hsp : ∀ s : Fin (N + p + 1),
        matA2Fin p N b ⟨0, by omega⟩ s * (matL2Fin p N b ^ k) s ⟨n, by omega⟩ =
        (if s.1 = 0 then -b ⟨0, by omega⟩ * (matL2Fin p N b ^ k) s ⟨n, by omega⟩ else 0) +
        (if s.1 = p + 1 then -(matL2Fin p N b ^ k) s ⟨n, by omega⟩ else 0) := fun s ↦ by
      by_cases h0 : s.1 = 0
      · have hs0 : s = ⟨0, by omega⟩ := Fin.ext h0
        rw [hs0, ha_diag0, ite_eq_left rfl, ite_eq_right (by dsimp; omega), add_zero]
      · by_cases h1 : s.1 = p + 1
        · have hne : (⟨0, by omega⟩ : Fin (N + p + 1)) ≠ s :=
            fun h ↦ h0 (congrArg Fin.val h).symm
          have ha1 : matA2Fin p N b ⟨0, by omega⟩ s = -1 := by
            rw [matA2Fin_apply, ite_eq_right hne, ite_eq_left (by dsimp; omega)]
          rw [ha1, neg_one_mul, ite_eq_right h0, zero_add, ite_eq_left h1]
        · have hne : (⟨0, by omega⟩ : Fin (N + p + 1)) ≠ s :=
            fun h ↦ h0 (congrArg Fin.val h).symm
          have hne2 : s.1 ≠ (⟨0, by omega⟩ : Fin (N + p + 1)).1 + p + 1 := by dsimp; omega
          rw [matA2Fin_eq_zero hne hne2, zero_mul, ite_eq_right h0, ite_eq_right h1, add_zero]
    simp_rw [hsp, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N + p + 1)),
      Finset.sum_eq_single (⟨p + 1, by omega⟩ : Fin (N + p + 1))]
    · rw [ite_eq_left rfl, ite_eq_left rfl, sub_eq_add_neg]
    · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hchain := matL2Fin_pow_row_chain b (k + 1) ⟨n, by omega⟩ p (le_refl p)
  have hrowp : (matL2Fin p N b ^ (k + 1)) ⟨p, by omega⟩ ⟨n, by omega⟩ =
      (matL2Fin p N b ^ k) ⟨p + 1, by omega⟩ ⟨n, by omega⟩ +
        b ⟨0, by omega⟩ * (matL2Fin p N b ^ k) ⟨0, by omega⟩ ⟨n, by omega⟩ := by
    rw [pow_succ', Matrix.mul_apply]
    have hsp : ∀ s : Fin (N + p + 1),
        matL2Fin p N b ⟨p, by omega⟩ s * (matL2Fin p N b ^ k) s ⟨n, by omega⟩ =
        (if s.1 = p + 1 then (matL2Fin p N b ^ k) s ⟨n, by omega⟩ else 0) +
        (if s.1 = 0 then b ⟨0, by omega⟩ * (matL2Fin p N b ^ k) s ⟨n, by omega⟩ else 0) :=
      fun s ↦ by
        by_cases h1 : s.1 = p + 1
        · rw [matL2Fin_apply, ite_eq_left (by dsimp; omega), one_mul,
            ite_eq_left h1, ite_eq_right (by omega), add_zero]
        · by_cases h0 : s.1 = 0
          · have hp0 : (⟨p, by omega⟩ : Fin (N + p + 1)).1 = s.1 + p := by dsimp; omega
            rw [matL2Fin_apply, ite_eq_right (by dsimp; omega), dite_eq_left hp0,
              ite_eq_right h1, zero_add, ite_eq_left h0]
            congr 2; exact Fin.ext h0
          · have hp0 : p ≠ s.1 + p := fun h ↦ h0 (by omega)
            rw [matL2Fin_eq_zero h1 hp0, zero_mul, ite_eq_right h1, ite_eq_right h0, add_zero]
    simp_rw [hsp, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (⟨p + 1, by omega⟩ : Fin (N + p + 1)),
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N + p + 1))]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
    · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro s _ hs; exact ite_eq_right (fun h ↦ hs (Fin.ext h))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hleft, hright, momentL2Fin_of_lt p N b (k + p + 1) (by omega),
    momentL2Fin_of_lt p N b k (by omega), momentL2Fin_add_p_add_one hp hN b hn,
    show k + p + 1 = (k + 1) + p by omega, hchain, hrowp]
  ring

/-- Finite moment evolution ODE for `L1_N`:
`d/dt S_k^{m+1} = S_{k + p + 1}^{m+1} - S_{p + 1}^1 * S_k^{m+1}` for `m < p`. -/
theorem hasDerivWithinAt_momentL1Fin {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (ha : IsProbFinSol p N a s) {t : ℝ} (ht : t ∈ s)
    (k : ℕ) {m : ℕ} (hm : m < p) :
    HasDerivWithinAt (fun τ ↦ momentL1Fin p N (a τ) k m)
      (momentL1Fin p N (a t) (k + p + 1) m -
        momentL1Fin p N (a t) (p + 1) 0 * momentL1Fin p N (a t) k m) s t := by
  let L : ℝ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ := fun τ ↦ matL1Fin p N (a τ)
  let A : ℝ → Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ := fun τ ↦ matA1Fin p N (a τ)
  have hL : ∀ i j, HasDerivWithinAt (fun τ ↦ L τ i j) ((L t * A t - A t * L t) i j) s t :=
    (hasDerivWithinAt_matL1Fin_iff p N a s t).mpr (ha.hasDerivWithinAt ht)
  have hpow := hasDerivWithinAt_mat_pow_of_lax hL k ⟨m, by omega⟩ ⟨0, by omega⟩
  have hcomm : ((L t ^ k) * A t - A t * (L t ^ k)) ⟨m, by omega⟩ ⟨0, by omega⟩ =
      momentL1Fin p N (a t) (k + p + 1) m -
        momentL1Fin p N (a t) (p + 1) 0 * momentL1Fin p N (a t) k m :=
    matL1Fin_pow_commutator_m_zero hp hN (a t) k hm
  exact (hpow.congr (fun τ _ ↦ momentL1Fin_of_lt p N (a τ) k (by omega))
    (momentL1Fin_of_lt p N (a t) k (by omega))).congr_deriv hcomm

/-- Finite moment evolution ODE for `L2_N`:
`d/dt \tilde S_k^{n+1} = \tilde S_{k + p + 1}^{n+1} - \tilde S_{n + p + 1}^{n+1} * \tilde S_k^{n+1}`
for `n < p`. -/
theorem hasDerivWithinAt_momentL2Fin {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {b : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (hb : IsSumbFinSol p N b s) {t : ℝ} (ht : t ∈ s)
    (k : ℕ) {n : ℕ} (hn : n < p) :
    HasDerivWithinAt (fun τ ↦ momentL2Fin p N (b τ) k n)
      (momentL2Fin p N (b t) (k + p + 1) n -
        momentL2Fin p N (b t) (n + p + 1) n * momentL2Fin p N (b t) k n) s t := by
  let L : ℝ → Matrix (Fin (N + p + 1)) (Fin (N + p + 1)) ℂ := fun τ ↦ matL2Fin p N (b τ)
  let A : ℝ → Matrix (Fin (N + p + 1)) (Fin (N + p + 1)) ℂ := fun τ ↦ matA2Fin p N (b τ)
  have hL : ∀ i j, HasDerivWithinAt (fun τ ↦ L τ i j) ((L t * A t - A t * L t) i j) s t :=
    (hasDerivWithinAt_matL2Fin_iff p N b s t).mpr (hb.hasDerivWithinAt ht)
  have hpow := hasDerivWithinAt_mat_pow_of_lax hL k ⟨0, by omega⟩ ⟨n, by omega⟩
  have hcomm : ((L t ^ k) * A t - A t * (L t ^ k)) ⟨0, by omega⟩ ⟨n, by omega⟩ =
      momentL2Fin p N (b t) (k + p + 1) n -
        momentL2Fin p N (b t) (n + p + 1) n * momentL2Fin p N (b t) k n :=
    matL2Fin_pow_commutator_zero_n hp hN (b t) k hn
  exact (hpow.congr (fun τ _ ↦ momentL2Fin_of_lt p N (b τ) k (by omega))
    (momentL2Fin_of_lt p N (b t) k (by omega))).congr_deriv hcomm

end FiniteMomentsAndEvolution

end Papers.arxiv_2307_00288
