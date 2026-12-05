module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Spectral.BandOperator.Basic
public import PaperLib.Analysis.Spectral.BandOperator.Factorization
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Bogoyavlensky Lattices, Infinite Lax Pairs, Moments, and Resolvent Lax Equation

Core definitions and algebraic/spectral foundations for the semi-infinite and bi-infinite
Bogoyavlensky lattices (`arXiv:2307.00288`, Sections 2–3), built over the $(r, q)$-band operator
framework in `PaperLib.Analysis.Spectral.BandOperator`.

## Main declarations

- **Bogoyavlensky Lattice Vector Fields and Solutions**: `probRhs`, `sumbRhs`, `probRhsInt`,
  `sumbRhsInt`, `IsProbSol`, `isProbSol_iff_memℓp`, `IsSumbSol`, `isSumbSol_iff_memℓp`.
- **Infinite Lax Pairs and Commutator Identities**: `matL1`, `matA1`, `matL2`, `matA2`,
  `isBandMatrix_matL1`, `isBandMatrix_matL2`, `isBanded_matL1`, `isBanded_matA1`, `isBanded_matL2`,
  `isBanded_matA2`, `isBoundedBanded_matL1`, `isBoundedBanded_matA1`, `isBoundedBanded_matL2`,
  `isBoundedBanded_matA2`, `cfL1`, `cfA1`, `cfL2`, `cfA2`, `commutator_cfL1_cfA1`,
  `commutator_cfL2_cfA2`, `hasDerivWithinAt_matL1_iff`, `hasDerivWithinAt_matL2_iff`.
- **Moments, Sparsity, Hankel Determinant Formulas, and Leading Moments**: `momentL1`, `momentL2`,
  `cfL1_pow_apply_eq_zero_of_mod_ne`, `momentL1_eq_zero_of_mod_ne`,
  `cfL2_pow_apply_eq_zero_of_mod_ne`, `momentL2_eq_zero_of_mod_ne`, `lemma1_hankelDet_lt_q`,
  `lemma1_hankelDet_add_q`, `hankelDet_momentL1_eq_prod`, `a_eq_hankelDetExt_ratio_L1`,
  `a_eq_hankelDet_ratio_L1`, `a_zero_eq_hankelDet_L1`, `hankelDet_momentL2_lt_q`,
  `hankelDet_momentL2_eq_prod`, `b_eq_hankelDetExt_ratio_L2`, `b_eq_hankelDet_ratio_L2`,
  `b_zero_eq_hankelDet_L2`, `momentL1_zero_zero`, `momentL1_self`, `momentL1_r_add_one`,
  `momentL2_self`, `momentL2_add_q_add_one`.
- **Resolvent Lax Equation**: `hasDerivWithinAt_resolvent_of_lax`,
  `hasDerivWithinAt_resolventCLM_of_lax`, `hasDerivWithinAt_resolventCLM_of_lax_of_norm_lt`,
  `hasDerivWithinAt_weylSolution_of_lax`.

## Source correspondence

Corresponds to `main.tex` (`lines 150–480`, `645–755`):
- `\eqref{prob}`, `\eqref{sumb}`: `probRhs`, `sumbRhs`, `IsProbSol`, `IsSumbSol`.
- `\eqref{probinf}`: `probRhsInt`, `sumbRhsInt`.
- `\eqref{probl}`–`\eqref{sumba}`: `matL1`, `matA1`, `matL2`, `matA2`, `cfL1`, `cfA1`, `cfL2`,
  `cfA2`, `commutator_cfL1_cfA1`, `commutator_cfL2_cfA2`.
- `\eqref{sL1}`, `\eqref{sL2}`, `\eqref{sparl1}`, `\eqref{sparl2}`: `momentL1`, `momentL2`,
  `momentL1_eq_zero_of_mod_ne`, `momentL2_eq_zero_of_mod_ne`.
- `\label{lemdet}`, `\eqref{detform}`, `\eqref{dela}`, `\eqref{abdet}`: `lemma1_hankelDet_lt_q`,
  `lemma1_hankelDet_add_q`, `hankelDet_momentL1_eq_prod`, `a_eq_hankelDet_ratio_L1`,
  `hankelDet_momentL2_eq_prod`, `b_eq_hankelDet_ratio_L2`.
- `\label{lemmom}`, `\eqref{moml1l2}`: `momentL1_zero_zero`, `momentL1_self`,
  `momentL1_r_add_one`, `momentL2_self`, `momentL2_add_q_add_one`.
- `\eqref{laxres}`: `hasDerivWithinAt_resolvent_of_lax`,
  `hasDerivWithinAt_resolventCLM_of_lax`, `hasDerivWithinAt_weylSolution_of_lax`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00288

/-! ### Bogoyavlensky Lattice Vector Fields and Solution Predicates -/

section LatticeRHS

/-- Right-hand side of the semi-infinite multiplicative Bogoyavlensky lattice at site `i : ℕ`,
incorporating the boundary convention `a_l = 0` for `l < 0`. -/
def probRhs (r : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ :=
  a i * ((∏ j ∈ Finset.Icc 1 r, a (i + j)) -
    if r ≤ i then ∏ j ∈ Finset.Icc 1 r, a (i - j) else 0)

theorem probRhs_def (r : ℕ) (a : ℕ → ℂ) (i : ℕ) : probRhs r a i = a i *
    ((∏ j ∈ Finset.Icc 1 r, a (i + j)) -
      if r ≤ i then ∏ j ∈ Finset.Icc 1 r, a (i - j) else 0) := by rfl
@[simp, grind =] theorem probRhs_apply (r : ℕ) (a : ℕ → ℂ) (i : ℕ) : probRhs r a i = a i *
    ((∏ j ∈ Finset.Icc 1 r, a (i + j)) -
      if r ≤ i then ∏ j ∈ Finset.Icc 1 r, a (i - j) else 0) := by rfl

/-- Right-hand side of the semi-infinite additive Bogoyavlensky lattice at site `i : ℕ`,
incorporating the boundary convention `b_l = 0` for `l < 0`. -/
def sumbRhs (q : ℕ) (b : ℕ → ℂ) (i : ℕ) : ℂ :=
  b i * ((∑ j ∈ Finset.Icc 1 q, b (i + j)) - ∑ j ∈ Finset.Icc 1 (min q i), b (i - j))
theorem sumbRhs_def (q : ℕ) (b : ℕ → ℂ) (i : ℕ) : sumbRhs q b i = b i *
    ((∑ j ∈ Finset.Icc 1 q, b (i + j)) - ∑ j ∈ Finset.Icc 1 (min q i), b (i - j)) := by rfl
@[simp, grind =] theorem sumbRhs_apply (q : ℕ) (b : ℕ → ℂ) (i : ℕ) : sumbRhs q b i = b i *
    ((∑ j ∈ Finset.Icc 1 q, b (i + j)) - ∑ j ∈ Finset.Icc 1 (min q i), b (i - j)) := by rfl

/-- Right-hand side of the bi-infinite multiplicative Bogoyavlensky lattice on `ℤ → ℂ` at site
`i : ℤ`. -/
def probRhsInt (p : ℕ) (a : ℤ → ℂ) (i : ℤ) : ℂ :=
  a i * ((∏ j ∈ Finset.Icc 1 p, a (i + j)) - ∏ j ∈ Finset.Icc 1 p, a (i - j))
theorem probRhsInt_def (p : ℕ) (a : ℤ → ℂ) (i : ℤ) : probRhsInt p a i =
    a i * ((∏ j ∈ Finset.Icc 1 p, a (i + j)) - ∏ j ∈ Finset.Icc 1 p, a (i - j)) := by rfl
@[simp, grind =] theorem probRhsInt_apply (p : ℕ) (a : ℤ → ℂ) (i : ℤ) : probRhsInt p a i =
    a i * ((∏ j ∈ Finset.Icc 1 p, a (i + j)) - ∏ j ∈ Finset.Icc 1 p, a (i - j)) := by rfl

/-- Right-hand side of the bi-infinite additive Bogoyavlensky lattice on `ℤ → ℂ` at site
`i : ℤ`. -/
def sumbRhsInt (p : ℕ) (b : ℤ → ℂ) (i : ℤ) : ℂ :=
  b i * ((∑ j ∈ Finset.Icc 1 p, b (i + j)) - ∑ j ∈ Finset.Icc 1 p, b (i - j))
theorem sumbRhsInt_def (p : ℕ) (b : ℤ → ℂ) (i : ℤ) : sumbRhsInt p b i =
    b i * ((∑ j ∈ Finset.Icc 1 p, b (i + j)) - ∑ j ∈ Finset.Icc 1 p, b (i - j)) := by rfl
@[simp, grind =] theorem sumbRhsInt_apply (p : ℕ) (b : ℤ → ℂ) (i : ℤ) : sumbRhsInt p b i =
    b i * ((∑ j ∈ Finset.Icc 1 p, b (i + j)) - ∑ j ∈ Finset.Icc 1 p, b (i - j)) := by rfl

private lemma memℓp_top_iff_exists_norm_le {α : Type*} (x : α → ℂ) :
    Memℓp x ⊤ ↔ ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C := by
  rw [memℓp_infty_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun i ↦ hC ⟨i, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩⟩

/-- Solution predicate for the semi-infinite multiplicative Bogoyavlensky lattice of order `r` on a
time set `s : Set ℝ`: nowhere-vanishing, `ℓ^∞`-bounded at each `t ∈ s`, and satisfying the ODE
`a_i'(t) = probRhs r (a t) i` within `s` at every `t ∈ s` and `i : ℕ`. -/
def IsProbSol (r : ℕ) (a : ℝ → ℕ → ℂ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, ∀ i, a t i ≠ 0) ∧ (∀ t ∈ s, ∃ C : ℝ, ∀ i, ‖a t i‖ ≤ C) ∧
  (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (a t) i) s t)

theorem isProbSol_def (r : ℕ) (a : ℝ → ℕ → ℂ) (s : Set ℝ) : IsProbSol r a s =
    ((∀ t ∈ s, ∀ i, a t i ≠ 0) ∧ (∀ t ∈ s, ∃ C : ℝ, ∀ i, ‖a t i‖ ≤ C) ∧
      (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (a t) i) s t)) := by rfl
@[simp, grind =] theorem isProbSol_iff {r : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} :
    IsProbSol r a s ↔ (∀ t ∈ s, ∀ i, a t i ≠ 0) ∧ (∀ t ∈ s, ∃ C : ℝ, ∀ i, ‖a t i‖ ≤ C) ∧
      (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (a t) i) s t) := Iff.rfl
theorem IsProbSol.ne_zero {r : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} (ha : IsProbSol r a s)
    {t : ℝ} (ht : t ∈ s) (i : ℕ) : a t i ≠ 0 := ha.1 t ht i
theorem IsProbSol.bounded {r : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} (ha : IsProbSol r a s)
    {t : ℝ} (ht : t ∈ s) : ∃ C : ℝ, ∀ i, ‖a t i‖ ≤ C := ha.2.1 t ht
theorem IsProbSol.memℓp {r : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} (ha : IsProbSol r a s)
    {t : ℝ} (ht : t ∈ s) : Memℓp (a t) ⊤ :=
  (memℓp_top_iff_exists_norm_le (a t)).mpr (ha.bounded ht)
theorem IsProbSol.hasDerivWithinAt {r : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} (ha : IsProbSol r a s)
    {t : ℝ} (ht : t ∈ s) (i : ℕ) :
    HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (a t) i) s t := ha.2.2 t ht i

/-- Equivalent characterization of `IsProbSol` using `Memℓp (a t) ⊤`. -/
theorem isProbSol_iff_memℓp {r : ℕ} {a : ℝ → ℕ → ℂ} {s : Set ℝ} :
    IsProbSol r a s ↔ (∀ t ∈ s, ∀ i, a t i ≠ 0) ∧ (∀ t ∈ s, Memℓp (a t) ⊤) ∧
      (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ a τ i) (probRhs r (a t) i) s t) := by
  simp only [isProbSol_iff, memℓp_top_iff_exists_norm_le]

/-- Solution predicate for the semi-infinite additive Bogoyavlensky lattice of order `q` on a
time set `s : Set ℝ`: nowhere-vanishing, `ℓ^∞`-bounded at each `t ∈ s`, and satisfying the ODE
`b_i'(t) = sumbRhs q (b t) i` within `s` at every `t ∈ s` and `i : ℕ`. -/
def IsSumbSol (q : ℕ) (b : ℝ → ℕ → ℂ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, ∀ i, b t i ≠ 0) ∧ (∀ t ∈ s, ∃ C : ℝ, ∀ i, ‖b t i‖ ≤ C) ∧
  (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (b t) i) s t)
theorem isSumbSol_def (q : ℕ) (b : ℝ → ℕ → ℂ) (s : Set ℝ) : IsSumbSol q b s =
    ((∀ t ∈ s, ∀ i, b t i ≠ 0) ∧ (∀ t ∈ s, ∃ C : ℝ, ∀ i, ‖b t i‖ ≤ C) ∧
      (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (b t) i) s t)) := by rfl
@[simp, grind =] theorem isSumbSol_iff {q : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} :
    IsSumbSol q b s ↔ (∀ t ∈ s, ∀ i, b t i ≠ 0) ∧ (∀ t ∈ s, ∃ C : ℝ, ∀ i, ‖b t i‖ ≤ C) ∧
      (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (b t) i) s t) := Iff.rfl
theorem IsSumbSol.ne_zero {q : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} (hb : IsSumbSol q b s)
    {t : ℝ} (ht : t ∈ s) (i : ℕ) : b t i ≠ 0 := hb.1 t ht i
theorem IsSumbSol.bounded {q : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} (hb : IsSumbSol q b s)
    {t : ℝ} (ht : t ∈ s) : ∃ C : ℝ, ∀ i, ‖b t i‖ ≤ C := hb.2.1 t ht
theorem IsSumbSol.memℓp {q : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} (hb : IsSumbSol q b s)
    {t : ℝ} (ht : t ∈ s) : Memℓp (b t) ⊤ :=
  (memℓp_top_iff_exists_norm_le (b t)).mpr (hb.bounded ht)
theorem IsSumbSol.hasDerivWithinAt {q : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} (hb : IsSumbSol q b s)
    {t : ℝ} (ht : t ∈ s) (i : ℕ) :
    HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (b t) i) s t := hb.2.2 t ht i

/-- Equivalent characterization of `IsSumbSol` using `Memℓp (b t) ⊤`. -/
theorem isSumbSol_iff_memℓp {q : ℕ} {b : ℝ → ℕ → ℂ} {s : Set ℝ} :
    IsSumbSol q b s ↔ (∀ t ∈ s, ∀ i, b t i ≠ 0) ∧ (∀ t ∈ s, Memℓp (b t) ⊤) ∧
      (∀ t ∈ s, ∀ i, HasDerivWithinAt (fun τ ↦ b τ i) (sumbRhs q (b t) i) s t) := by
  simp only [isSumbSol_iff, memℓp_top_iff_exists_norm_le]

end LatticeRHS

/-! ### Infinite Lax Pairs `(L1, A1)` and `(L2, A2)` -/

section LaxPairs

/-- Lax matrix `L1` for the semi-infinite multiplicative Bogoyavlensky lattice of order `r`. -/
def matL1 (r : ℕ) (a : ℕ → ℂ) : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦ if j = i + r then 1 else if i = j + 1 then a j else 0
theorem matL1_def (r : ℕ) (a : ℕ → ℂ) : matL1 r a =
    Matrix.of fun i j ↦ if j = i + r then 1 else if i = j + 1 then a j else 0 := by rfl
@[simp, grind =] theorem matL1_apply (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    matL1 r a i j = if j = i + r then 1 else if i = j + 1 then a j else 0 := by rfl

/-- Lax matrix `A1` for the semi-infinite multiplicative Bogoyavlensky lattice of order `r`. -/
def matA1 (r : ℕ) (a : ℕ → ℂ) : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦ if i = j + r + 1 then ∏ s ∈ Finset.range (r + 1), a (j + s) else 0
theorem matA1_def (r : ℕ) (a : ℕ → ℂ) : matA1 r a = Matrix.of
    fun i j ↦ if i = j + r + 1 then ∏ s ∈ Finset.range (r + 1), a (j + s) else 0 := by rfl
@[simp, grind =] theorem matA1_apply (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    matA1 r a i j = if i = j + r + 1 then ∏ s ∈ Finset.range (r + 1), a (j + s) else 0 := by rfl

/-- Lax matrix `L2` for the semi-infinite additive Bogoyavlensky lattice of order `q`. -/
def matL2 (q : ℕ) (b : ℕ → ℂ) : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else if i = j + q then b j else 0
theorem matL2_def (q : ℕ) (b : ℕ → ℂ) : matL2 q b =
    Matrix.of fun i j ↦ if j = i + 1 then 1 else if i = j + q then b j else 0 := by rfl
@[simp, grind =] theorem matL2_apply (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) :
    matL2 q b i j = if j = i + 1 then 1 else if i = j + q then b j else 0 := by rfl

/-- Lax matrix `A2` for the semi-infinite additive Bogoyavlensky lattice of order `q`. -/
def matA2 (q : ℕ) (b : ℕ → ℂ) : Matrix ℕ ℕ ℂ :=
  Matrix.of fun i j ↦
    if i = j then -(∑ u ∈ Finset.range (min (q + 1) (i + 1)), b (i - u))
    else if j = i + q + 1 then -1 else 0
theorem matA2_def (q : ℕ) (b : ℕ → ℂ) :
    matA2 q b = Matrix.of fun i j ↦
      if i = j then -(∑ u ∈ Finset.range (min (q + 1) (i + 1)), b (i - u))
      else if j = i + q + 1 then -1 else 0 := by rfl
@[simp, grind =] theorem matA2_apply (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) :
    matA2 q b i j =
      if i = j then -(∑ u ∈ Finset.range (min (q + 1) (i + 1)), b (i - u))
      else if j = i + q + 1 then -1 else 0 := by rfl

private lemma matL1_subdiag (r : ℕ) (a : ℕ → ℂ) (j : ℕ) : matL1 r a (j + 1) j = a j := by
  simp only [matL1_apply]; split_ifs <;> first | omega | rfl
private lemma matL1_eq_zero {r : ℕ} {a : ℕ → ℂ} {i j : ℕ} (h1 : j ≠ i + r) (h2 : i ≠ j + 1) :
    matL1 r a i j = 0 := by simp only [matL1_apply]; split_ifs <;> first | contradiction | rfl
private lemma matA1_eq_zero {r : ℕ} {a : ℕ → ℂ} {i j : ℕ} (h : i ≠ j + r + 1) :
    matA1 r a i j = 0 := by simp only [matA1_apply]; split_ifs <;> first | contradiction | rfl
private lemma matL2_subdiag (q : ℕ) (b : ℕ → ℂ) (j : ℕ) : matL2 q b (j + q) j = b j := by
  simp only [matL2_apply]; split_ifs <;> first | omega | rfl
private lemma matL2_eq_zero {q : ℕ} {b : ℕ → ℂ} {i j : ℕ} (h1 : j ≠ i + 1) (h2 : i ≠ j + q) :
    matL2 q b i j = 0 := by simp only [matL2_apply]; split_ifs <;> first | contradiction | rfl
private lemma matA2_superdiag (q : ℕ) (b : ℕ → ℂ) (i : ℕ) : matA2 q b i (i + q + 1) = -1 := by
  simp only [matA2_apply]; split_ifs <;> first | omega | rfl
private lemma matA2_eq_zero {q : ℕ} {b : ℕ → ℂ} {i j : ℕ} (h1 : i ≠ j) (h2 : j ≠ i + q + 1) :
    matA2 q b i j = 0 := by simp only [matA2_apply]; split_ifs <;> first | contradiction | rfl

/-- `matL1 r a` is `(r, 1)`-banded. -/
theorem isBanded_matL1 (r : ℕ) (a : ℕ → ℂ) : BandOperator.IsBanded r 1 (matL1 r a) :=
  BandOperator.isBanded_iff.mpr ⟨fun _ _ _ ↦ matL1_eq_zero (by omega) (by omega),
    fun _ _ _ ↦ matL1_eq_zero (by omega) (by omega)⟩
/-- `matA1 r a` is `(0, r + 1)`-banded. -/
theorem isBanded_matA1 (r : ℕ) (a : ℕ → ℂ) : BandOperator.IsBanded 0 (r + 1) (matA1 r a) :=
  BandOperator.isBanded_iff.mpr
    ⟨fun _ _ _ ↦ matA1_eq_zero (by omega), fun _ _ _ ↦ matA1_eq_zero (by omega)⟩
/-- `matL2 q b` is `(1, q)`-banded. -/
theorem isBanded_matL2 (q : ℕ) (b : ℕ → ℂ) : BandOperator.IsBanded 1 q (matL2 q b) :=
  BandOperator.isBanded_iff.mpr ⟨fun _ _ _ ↦ matL2_eq_zero (by omega) (by omega),
    fun _ _ _ ↦ matL2_eq_zero (by omega) (by omega)⟩
/-- `matA2 q b` is `(q + 1, 0)`-banded. -/
theorem isBanded_matA2 (q : ℕ) (b : ℕ → ℂ) : BandOperator.IsBanded (q + 1) 0 (matA2 q b) :=
  BandOperator.isBanded_iff.mpr ⟨fun _ _ _ ↦ matA2_eq_zero (by omega) (by omega),
    fun _ _ _ ↦ matA2_eq_zero (by omega) (by omega)⟩
/-- For `1 ≤ r` and nowhere-vanishing `a`, `matL1 r a` is a normalized `(r, 1)`-band matrix. -/
theorem isBandMatrix_matL1 {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) :
    BandOperator.IsBandMatrix r 1 (matL1 r a) :=
  BandOperator.isBandMatrix_iff.mpr ⟨hr, le_refl 1, isBanded_matL1 r a, fun i ↦ by simp,
    fun i ↦ by rw [matL1_subdiag]; exact ha i⟩
/-- For `1 ≤ q` and nowhere-vanishing `b`, `matL2 q b` is a normalized `(1, q)`-band matrix. -/
theorem isBandMatrix_matL2 {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) :
    BandOperator.IsBandMatrix 1 q (matL2 q b) :=
  BandOperator.isBandMatrix_iff.mpr ⟨le_refl 1, hq, isBanded_matL2 q b, fun i ↦ by simp,
    fun i ↦ by rw [matL2_subdiag]; exact hb i⟩

/-- Entrywise bounded `a` yields a bounded `(r, 1)`-banded matrix `matL1 r a`. -/
theorem isBoundedBanded_matL1 (r : ℕ) {a : ℕ → ℂ} (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    BandOperator.IsBoundedBanded r 1 (matL1 r a) := by
  obtain ⟨C, hC⟩ := ha
  refine BandOperator.isBoundedBanded_iff.mpr ⟨isBanded_matL1 r a, max C 1, fun i j ↦ ?_⟩
  simp only [matL1_apply]; split_ifs
  · rw [norm_one]; exact le_max_right C 1
  · exact (hC j).trans (le_max_left C 1)
  · rw [norm_zero]; exact le_trans zero_le_one (le_max_right C 1)

/-- Entrywise bounded `a` yields a bounded `(0, r + 1)`-banded matrix `matA1 r a`. -/
theorem isBoundedBanded_matA1 (r : ℕ) {a : ℕ → ℂ} (ha : ∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) :
    BandOperator.IsBoundedBanded 0 (r + 1) (matA1 r a) := by
  obtain ⟨C, hC⟩ := ha
  refine BandOperator.isBoundedBanded_iff.mpr
    ⟨isBanded_matA1 r a, (max C 1) ^ (r + 1), fun i j ↦ ?_⟩
  simp only [matA1_apply]; split_ifs
  · calc ‖∏ s ∈ Finset.range (r + 1), a (j + s)‖
        = ∏ s ∈ Finset.range (r + 1), ‖a (j + s)‖ := norm_prod _ _
      _ ≤ ∏ _s ∈ Finset.range (r + 1), max C 1 := Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) fun s _ ↦ (hC (j + s)).trans (le_max_left C 1)
      _ = (max C 1) ^ (r + 1) := by simp
  · rw [norm_zero]; positivity

/-- Entrywise bounded `b` yields a bounded `(1, q)`-banded matrix `matL2 q b`. -/
theorem isBoundedBanded_matL2 (q : ℕ) {b : ℕ → ℂ} (hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C) :
    BandOperator.IsBoundedBanded 1 q (matL2 q b) := by
  obtain ⟨C, hC⟩ := hb
  refine BandOperator.isBoundedBanded_iff.mpr ⟨isBanded_matL2 q b, max C 1, fun i j ↦ ?_⟩
  simp only [matL2_apply]; split_ifs
  · rw [norm_one]; exact le_max_right C 1
  · exact (hC j).trans (le_max_left C 1)
  · rw [norm_zero]; exact le_trans zero_le_one (le_max_right C 1)

/-- Entrywise bounded `b` yields a bounded `(q + 1, 0)`-banded matrix `matA2 q b`. -/
theorem isBoundedBanded_matA2 (q : ℕ) {b : ℕ → ℂ} (hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C) :
    BandOperator.IsBoundedBanded (q + 1) 0 (matA2 q b) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg (b 0)).trans (hC 0)
  refine BandOperator.isBoundedBanded_iff.mpr
    ⟨isBanded_matA2 q b, (q + 1 : ℝ) * C + 1, fun i j ↦ ?_⟩
  simp only [matA2_apply]; split_ifs
  · rw [norm_neg]
    calc ‖∑ u ∈ Finset.range (min (q + 1) (i + 1)), b (i - u)‖
        ≤ ∑ u ∈ Finset.range (min (q + 1) (i + 1)), ‖b (i - u)‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ Finset.range (min (q + 1) (i + 1)), C := Finset.sum_le_sum fun u _ ↦ hC (i - u)
      _ = ((min (q + 1) (i + 1) : ℕ) : ℝ) * C := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (q + 1 : ℝ) * C := by gcongr; exact_mod_cast min_le_left (q + 1) (i + 1)
      _ ≤ (q + 1 : ℝ) * C + 1 := le_add_of_nonneg_right zero_le_one
  · rw [norm_neg, norm_one]; exact le_add_of_nonneg_left (by positivity)
  · rw [norm_zero]; positivity

/-- Column-finite ring element corresponding to `matL1 r a`. -/
def cfL1 (r : ℕ) (a : ℕ → ℂ) : Matrix.ColFinite ℕ ℂ :=
  BandOperator.toColFinite (matL1 r a) (isBanded_matL1 r a)
theorem cfL1_def (r : ℕ) (a : ℕ → ℂ) : cfL1 r a =
    BandOperator.toColFinite (matL1 r a) (isBanded_matL1 r a) := by rfl
@[simp, grind =] theorem cfL1_apply (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) : cfL1 r a i j = matL1 r a i j :=
  BandOperator.toColFinite_apply (matL1 r a) (isBanded_matL1 r a) i j
/-- Column-finite ring element corresponding to `matA1 r a`. -/
def cfA1 (r : ℕ) (a : ℕ → ℂ) : Matrix.ColFinite ℕ ℂ :=
  BandOperator.toColFinite (matA1 r a) (isBanded_matA1 r a)
theorem cfA1_def (r : ℕ) (a : ℕ → ℂ) : cfA1 r a =
    BandOperator.toColFinite (matA1 r a) (isBanded_matA1 r a) := by rfl
@[simp, grind =] theorem cfA1_apply (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) : cfA1 r a i j = matA1 r a i j :=
  BandOperator.toColFinite_apply (matA1 r a) (isBanded_matA1 r a) i j
/-- Column-finite ring element corresponding to `matL2 q b`. -/
def cfL2 (q : ℕ) (b : ℕ → ℂ) : Matrix.ColFinite ℕ ℂ :=
  BandOperator.toColFinite (matL2 q b) (isBanded_matL2 q b)
theorem cfL2_def (q : ℕ) (b : ℕ → ℂ) : cfL2 q b =
    BandOperator.toColFinite (matL2 q b) (isBanded_matL2 q b) := by rfl
@[simp, grind =] theorem cfL2_apply (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) : cfL2 q b i j = matL2 q b i j :=
  BandOperator.toColFinite_apply (matL2 q b) (isBanded_matL2 q b) i j
/-- Column-finite ring element corresponding to `matA2 q b`. -/
def cfA2 (q : ℕ) (b : ℕ → ℂ) : Matrix.ColFinite ℕ ℂ :=
  BandOperator.toColFinite (matA2 q b) (isBanded_matA2 q b)
theorem cfA2_def (q : ℕ) (b : ℕ → ℂ) : cfA2 q b =
    BandOperator.toColFinite (matA2 q b) (isBanded_matA2 q b) := by rfl
@[simp, grind =] theorem cfA2_apply (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) : cfA2 q b i j = matA2 q b i j :=
  BandOperator.toColFinite_apply (matA2 q b) (isBanded_matA2 q b) i j

private lemma cfL1_mul_cfA1_apply (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    (cfL1 r a * cfA1 r a) i j =
      (if i = j + 1 then ∏ s ∈ Finset.range (r + 1), a (j + s)
       else if i = j + r + 2 then ∏ s ∈ Finset.range (r + 2), a (j + s) else 0) := by
  have hA1 : BandOperator.IsBanded 0 (r + 1) (cfA1 r a).toMatrix := by
    simpa [cfA1_def] using isBanded_matA1 r a
  rw [BandOperator.mul_apply_eq_sum_Icc_right (cfL1 r a) (cfA1 r a) hA1 i j,
    Finset.sum_eq_single (j + r + 1)]
  · rw [cfL1_apply, cfA1_apply]; simp only [matA1_apply, ↓reduceIte]
    by_cases h1 : i = j + 1
    · subst h1; simp only [↓reduceIte]; rw [matL1_apply]
      simp only [show j + r + 1 = j + 1 + r by ring, ↓reduceIte, one_mul]
    · by_cases h2 : i = j + r + 2
      · subst h2; simp only [h1, ↓reduceIte]
        rw [show j + r + 2 = (j + r + 1) + 1 by ring, matL1_subdiag]
        conv_rhs => rw [Finset.prod_range_succ, mul_comm]
        rw [add_assoc]
      · simp only [h1, h2, ↓reduceIte]; rw [matL1_eq_zero (by omega) h2, zero_mul]
  · intro s _ hs; rw [cfA1_apply, matA1_eq_zero hs, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma cfA1_mul_cfL1_apply (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    (cfA1 r a * cfL1 r a) i j =
      (if i = j + 1 ∧ r ≤ j then a j * ∏ u ∈ Finset.Icc 1 r, a (j - u)
       else if i = j + r + 2 then ∏ s ∈ Finset.range (r + 2), a (j + s) else 0) := by
  have hA1 : BandOperator.IsBanded 0 (r + 1) (cfA1 r a).toMatrix := by
    simpa [cfA1_def] using isBanded_matA1 r a
  rw [BandOperator.mul_apply_eq_sum_Icc (cfA1 r a) (cfL1 r a) hA1 i j]
  by_cases hi : r + 1 ≤ i
  · rw [Finset.sum_eq_single (i - (r + 1))]
    · have ha : cfA1 r a i (i - (r + 1)) = ∏ s ∈ Finset.range (r + 1), a (i - (r + 1) + s) := by
        rw [cfA1_apply, matA1_apply]; split_ifs
        · rfl
        · omega
      rw [ha, cfL1_apply]
      by_cases h1 : i = j + 1 ∧ r ≤ j
      · have hsub : i - (r + 1) = j - r := by omega
        rw [hsub]; simp only [h1, and_self, ↓reduceIte]; rw [matL1_apply]
        split_ifs <;> try omega
        rw [mul_one, Finset.prod_range_succ, show j - r + r = j by omega, mul_comm]; congr 1
        exact Finset.prod_bij (fun s _ ↦ r - s)
          (fun s hs ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs; omega))
          (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_range] at hs₁ hs₂; omega)
          (fun u hu ↦ ⟨r - u, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hu; omega),
            by rw [Finset.mem_Icc] at hu; omega⟩)
          (fun s hs ↦ by rw [Finset.mem_range] at hs; congr 1; omega)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = j + r + 2
        · subst h2; simp only [↓reduceIte, show j + r + 2 - (r + 1) = j + 1 by omega, matL1_subdiag]
          conv_rhs => rw [Finset.prod_range_succ', mul_comm]
          simp only [add_zero, add_assoc, add_comm 1]; rw [mul_comm]
        · simp only [h2, ↓reduceIte]; rw [matL1_eq_zero (by omega) (by omega), mul_zero]
    · intro s _ hs; rw [cfA1_apply, matA1_eq_zero (by omega), zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · rw [Finset.sum_eq_zero fun s _ ↦ by rw [cfA1_apply, matA1_eq_zero (by omega), zero_mul]]
    simp only [show ¬(i = j + 1 ∧ r ≤ j) by omega, show i ≠ j + r + 2 by omega, ↓reduceIte]

/-- Exact Lax commutator identity for `(cfL1 r a, cfA1 r a)`:
`(cfL1 r a * cfA1 r a - cfA1 r a * cfL1 r a) i j = if i = j + 1 then probRhs r a j else 0`. -/
theorem commutator_cfL1_cfA1 (r : ℕ) (a : ℕ → ℂ) (i j : ℕ) :
    (cfL1 r a * cfA1 r a - cfA1 r a * cfL1 r a) i j =
      if i = j + 1 then probRhs r a j else 0 := by
  rw [Matrix.ColFinite.sub_apply, cfL1_mul_cfA1_apply, cfA1_mul_cfL1_apply]
  by_cases h1 : i = j + 1
  · subst h1
    have hprod : ∏ s ∈ Finset.range (r + 1), a (j + s) =
        a j * ∏ u ∈ Finset.Icc 1 r, a (j + u) := by
      rw [Finset.prod_range_succ', add_zero, mul_comm]; congr 1
      exact Finset.prod_bij (fun s _ ↦ s + 1)
        (fun s hs ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun u hu ↦ ⟨u - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hu; omega),
          by rw [Finset.mem_Icc] at hu; omega⟩) (fun _ _ ↦ rfl)
    by_cases hr : r ≤ j
    · simp only [↓reduceIte, hr, and_self, probRhs_apply, hprod, mul_sub]
    · simp only [↓reduceIte, hr, and_false, show j + 1 ≠ j + r + 2 by omega, probRhs_apply, hprod,
        sub_zero]
  · by_cases h2 : i = j + r + 2
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma sum_matA2_eq_Icc (q : ℕ) (b : ℕ → ℂ) (k : ℕ) :
    ∑ u ∈ Finset.range (min (q + 1) (k + 1)), b (k - u) = ∑ l ∈ Finset.Icc (k - q) k, b l :=
  Finset.sum_bij (fun u _ ↦ k - u)
    (fun u hu ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hu; omega))
    (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_range] at hu₁ hu₂; omega)
    (fun l hl ↦ ⟨k - l, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega),
      by rw [Finset.mem_Icc] at hl; omega⟩) (fun _ _ ↦ rfl)

private lemma cfL2_mul_cfA2_apply (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) :
    (cfL2 q b * cfA2 q b) i j =
      cfA2 q b (i + 1) j + if q ≤ i then b (i - q) * cfA2 q b (i - q) j else 0 := by
  have hL2 : BandOperator.IsBanded 1 q (cfL2 q b).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 q b
  rw [BandOperator.mul_apply_eq_sum_Icc (cfL2 q b) (cfA2 q b) hL2 i j]
  by_cases hq : q ≤ i
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i + 1 ∈ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : i - q ∈ _)]
    have hrest : ∑ s ∈ (Finset.Icc (i - q) (i + 1)).erase (i + 1) |>.erase (i - q),
        cfL2 q b i s * cfA2 q b s j = 0 := Finset.sum_eq_zero fun s hs ↦ by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hs
      rw [cfL2_apply, matL2_eq_zero (by omega) (by omega), zero_mul]
    have hl2 : cfL2 q b i (i - q) = b (i - q) := by
      rw [cfL2_apply, matL2_apply]; split_ifs <;> first | omega | rfl
    rw [hrest, add_zero, show cfL2 q b i (i + 1) = 1 by simp, one_mul, hl2]
    simp only [hq, ↓reduceIte]
  · rw [Finset.sum_eq_single (i + 1)]
    · simp only [hq, ↓reduceIte, add_zero, cfL2_apply, matL2_apply, ↓reduceIte, one_mul]
    · intro s hs hne; rw [Finset.mem_Icc] at hs; rw [cfL2_apply, matL2_eq_zero hne (by omega),
        zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma cfA2_mul_cfL2_apply (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) :
    (cfA2 q b * cfL2 q b) i j = cfA2 q b i i * cfL2 q b i j - cfL2 q b (i + q + 1) j := by
  have hA2 : BandOperator.IsBanded (q + 1) 0 (cfA2 q b).toMatrix := by
    simpa [cfA2_def] using isBanded_matA2 q b
  rw [BandOperator.mul_apply_eq_sum_Icc (cfA2 q b) (cfL2 q b) hA2 i j,
    ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i ∈ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : i + q + 1 ∈ _)]
  have hrest : ∑ s ∈ (Finset.Icc (i - 0) (i + (q + 1))).erase i |>.erase (i + q + 1),
      cfA2 q b i s * cfL2 q b s j = 0 := Finset.sum_eq_zero fun s hs ↦ by
    simp only [Finset.mem_erase, Finset.mem_Icc] at hs
    rw [cfA2_apply, matA2_eq_zero (by omega) (by omega), zero_mul]
  rw [hrest, add_zero, show cfA2 q b i (i + q + 1) = -1 by rw [cfA2_apply, matA2_superdiag]]; ring

private lemma cfA2_diag (q : ℕ) (b : ℕ → ℂ) (k : ℕ) :
    cfA2 q b k k = -(∑ l ∈ Finset.Icc (k - q) k, b l) := by
  rw [cfA2_apply, matA2_apply]; simp only [↓reduceIte, sum_matA2_eq_Icc]

private lemma sum_Icc_succ_sub (q : ℕ) (b : ℕ → ℂ) (i : ℕ) :
    (∑ l ∈ Finset.Icc (i - q) i, b l) + b (i + 1) - (∑ l ∈ Finset.Icc (i + 1 - q) (i + 1), b l) -
      (if q ≤ i then b (i - q) else 0) = 0 := by
  by_cases hq : q ≤ i
  · have hL : ∑ l ∈ Finset.Icc (i - q) (i + 1), b l =
        b (i + 1) + ∑ l ∈ Finset.Icc (i - q) i, b l := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
    have hR : ∑ l ∈ Finset.Icc (i - q) (i + 1), b l =
        b (i - q) + ∑ l ∈ Finset.Icc (i + 1 - q) (i + 1), b l := by
      rw [show i + 1 - q = (i - q) + 1 by omega,
        ← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
    simp only [hq, ↓reduceIte]; linear_combination -hL + hR
  · have h1 : i - q = 0 := Nat.sub_eq_zero_of_le (by omega)
    have h2 : i + 1 - q = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hR : ∑ l ∈ Finset.Icc 0 (i + 1), b l = b (i + 1) + ∑ l ∈ Finset.Icc 0 i, b l := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.zero_le _), Finset.sum_insert (by simp)]
    simp only [hq, ↓reduceIte, h1, h2, hR]; ring

private lemma sum_Icc_add_one (q j : ℕ) (b : ℕ → ℂ) :
    ∑ l ∈ Finset.Icc j (j + q), b l = b j + ∑ u ∈ Finset.Icc 1 q, b (j + u) := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]; congr 1
  exact Finset.sum_bij (fun l _ ↦ l - j)
    (fun l hl ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega))
    (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
    (fun u hu ↦ ⟨j + u, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hu; omega), by omega⟩)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; congr 1; omega)

private lemma sum_Icc_sub_one (q j : ℕ) (b : ℕ → ℂ) :
    ∑ l ∈ Finset.Icc (j - q) j, b l = (∑ u ∈ Finset.Icc 1 (min q j), b (j - u)) + b j := by
  by_cases hj0 : j = 0
  · subst hj0; simp
  · have hIcc : Finset.Icc (j - q) j = Finset.Icc (j - q) (j - 1 + 1) := by
      rw [show j - 1 + 1 = j by omega]
    rw [hIcc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), show j - 1 + 1 = j by omega, add_comm]; congr 1
    exact Finset.sum_bij (fun l _ ↦ j - l)
      (fun l hl ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega))
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun u hu ↦ ⟨j - u, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hu; omega),
        by rw [Finset.mem_Icc] at hu; omega⟩)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; congr 1; omega)

/-- Exact Lax commutator identity for `(cfL2 q b, cfA2 q b)`:
`(cfL2 q b * cfA2 q b - cfA2 q b * cfL2 q b) i j = if i = j + q then sumbRhs q b j else 0`. -/
theorem commutator_cfL2_cfA2 (q : ℕ) (b : ℕ → ℂ) (i j : ℕ) :
    (cfL2 q b * cfA2 q b - cfA2 q b * cfL2 q b) i j =
      if i = j + q then sumbRhs q b j else 0 := by
  rw [Matrix.ColFinite.sub_apply, cfL2_mul_cfA2_apply, cfA2_mul_cfL2_apply]
  by_cases hj1 : j = i + 1
  · subst hj1
    have hl2 : cfL2 q b (i + q + 1) (i + 1) = b (i + 1) := by
      rw [cfL2_apply, show i + q + 1 = (i + 1) + q by ring, matL2_subdiag]
    rw [cfA2_diag, cfA2_diag, show cfL2 q b i (i + 1) = 1 by simp, hl2]
    by_cases hq : q ≤ i
    · have ha2 : cfA2 q b (i - q) (i + 1) = -1 := by
        rw [cfA2_apply, show i + 1 = (i - q) + q + 1 by omega, matA2_superdiag]
      have h0 := sum_Icc_succ_sub q b i; simp only [hq, ↓reduceIte] at h0
      simp only [hq, ↓reduceIte, ha2, show i ≠ i + 1 + q by omega]; linear_combination h0
    · have h0 := sum_Icc_succ_sub q b i; simp only [hq, ↓reduceIte] at h0
      simp only [hq, ↓reduceIte, show i ≠ i + 1 + q by omega]; linear_combination h0
  · by_cases hj2 : j = i + q + 2
    · subst hj2
      have ha1 : cfA2 q b (i + 1) (i + q + 2) = -1 := by
        rw [cfA2_apply, show i + q + 2 = (i + 1) + q + 1 by ring, matA2_superdiag]
      have hl1 : cfL2 q b i (i + q + 2) = 0 := by
        rw [cfL2_apply, matL2_eq_zero (by omega) (by omega)]
      have hl2 : cfL2 q b (i + q + 1) (i + q + 2) = 1 := by simp
      have ha2 : q ≤ i → cfA2 q b (i - q) (i + q + 2) = 0 := fun _ ↦ by
        rw [cfA2_apply, matA2_eq_zero (by omega) (by omega)]
      by_cases hq : q ≤ i <;> simp [hq, ha1, hl1, hl2, ha2, show i ≠ i + q + 2 + q by omega]
    · by_cases hij : i = j + q
      · subst hij
        have hq : q ≤ j + q := Nat.le_add_left q j
        have ha1 : cfA2 q b (j + q + 1) j = 0 := by
          rw [cfA2_apply, matA2_eq_zero (by omega) (by omega)]
        have hl1 : cfL2 q b (j + q) j = b j := by rw [cfL2_apply, matL2_subdiag]
        have hl2 : cfL2 q b (j + q + q + 1) j = 0 := by
          rw [cfL2_apply, matL2_eq_zero (by omega) (by omega)]
        rw [show j + q - q = j by omega, cfA2_diag, cfA2_diag, show j + q - q = j by omega,
          sum_Icc_add_one, sum_Icc_sub_one]
        simp only [↓reduceIte, hq, ha1, hl1, hl2, sumbRhs_apply]; ring
      · have ha1 : cfA2 q b (i + 1) j = 0 := by
          rw [cfA2_apply, matA2_eq_zero (by omega) (by omega)]
        have hl1 : cfL2 q b i j = 0 := by rw [cfL2_apply, matL2_eq_zero hj1 hij]
        have hl2 : cfL2 q b (i + q + 1) j = 0 := by
          rw [cfL2_apply, matL2_eq_zero (by omega) (by omega)]
        have ha2 : q ≤ i → cfA2 q b (i - q) j = 0 := fun _ ↦ by
          rw [cfA2_apply, matA2_eq_zero (by omega) (by omega)]
        by_cases hq : q ≤ i <;> simp [hq, hij, ha1, hl1, hl2, ha2]

/-- Entrywise differentiability of `matL1 r (a τ)` satisfying the Lax equation with `cfA1` is
equivalent to the Bogoyavlensky lattice ODE `probRhs r (a t)` at every site `j : ℕ`. -/
theorem hasDerivWithinAt_matL1_iff (r : ℕ) (a : ℝ → ℕ → ℂ) (s : Set ℝ) (t : ℝ) :
    (∀ i j, HasDerivWithinAt (fun τ ↦ matL1 r (a τ) i j)
      ((cfL1 r (a t) * cfA1 r (a t) - cfA1 r (a t) * cfL1 r (a t)) i j) s t) ↔
      ∀ j, HasDerivWithinAt (fun τ ↦ a τ j) (probRhs r (a t) j) s t := by
  simp_rw [commutator_cfL1_cfA1]
  refine ⟨fun h j ↦ ?_, fun h i j ↦ ?_⟩
  · have hj := h (j + 1) j; simp only [↓reduceIte] at hj
    rwa [show (fun τ ↦ matL1 r (a τ) (j + 1) j) = fun τ ↦ a τ j from
      funext fun τ ↦ matL1_subdiag r (a τ) j] at hj
  · by_cases h1 : j = i + r
    · subst h1; simp [matL1_apply, show i ≠ i + r + 1 by omega, hasDerivWithinAt_const]
    · by_cases h2 : i = j + 1
      · subst h2
        simpa only [show (fun τ ↦ matL1 r (a τ) (j + 1) j) = fun τ ↦ a τ j from
          funext fun τ ↦ matL1_subdiag r (a τ) j, ↓reduceIte] using h j
      · simp [h1, h2, hasDerivWithinAt_const]

/-- Entrywise differentiability of `matL2 q (b τ)` satisfying the Lax equation with `cfA2` is
equivalent to the additive Bogoyavlensky lattice ODE `sumbRhs q (b t)` at every site `j : ℕ`. -/
theorem hasDerivWithinAt_matL2_iff (q : ℕ) (b : ℝ → ℕ → ℂ) (s : Set ℝ) (t : ℝ) :
    (∀ i j, HasDerivWithinAt (fun τ ↦ matL2 q (b τ) i j)
      ((cfL2 q (b t) * cfA2 q (b t) - cfA2 q (b t) * cfL2 q (b t)) i j) s t) ↔
      ∀ j, HasDerivWithinAt (fun τ ↦ b τ j) (sumbRhs q (b t) j) s t := by
  simp_rw [commutator_cfL2_cfA2]
  refine ⟨fun h j ↦ ?_, fun h i j ↦ ?_⟩
  · have hj := h (j + q) j; simp only [↓reduceIte] at hj
    rwa [show (fun τ ↦ matL2 q (b τ) (j + q) j) = fun τ ↦ b τ j from
      funext fun τ ↦ matL2_subdiag q (b τ) j] at hj
  · by_cases h1 : j = i + 1
    · subst h1; simp [matL2_apply, show i ≠ i + 1 + q by omega, hasDerivWithinAt_const]
    · by_cases h2 : i = j + q
      · subst h2
        simpa only [show (fun τ ↦ matL2 q (b τ) (j + q) j) = fun τ ↦ b τ j from
          funext fun τ ↦ matL2_subdiag q (b τ) j, ↓reduceIte] using h j
      · simp [h1, h2, hasDerivWithinAt_const]

end LaxPairs

/-! ### Moments, Sparsity, Generalized Hankel Determinants, and Leading Moments -/

section MomentsAndHankel

/-- The `k`-th moment `S_k^{m+1, 1} = (cfL1 r a ^ k) m 0` of `L1` (0-based `m`). -/
def momentL1 (r : ℕ) (a : ℕ → ℂ) (k m : ℕ) : ℂ := BandOperator.moment (cfL1 r a) k m 0
theorem momentL1_def (r : ℕ) (a : ℕ → ℂ) (k m : ℕ) :
    momentL1 r a k m = BandOperator.moment (cfL1 r a) k m 0 := by rfl
@[simp, grind =] theorem momentL1_apply (r : ℕ) (a : ℕ → ℂ) (k m : ℕ) :
    momentL1 r a k m = (cfL1 r a ^ k) m 0 := BandOperator.moment_apply (cfL1 r a) k m 0

/-- The `k`-th moment `S_k^{1, n+1} = (cfL2 q b ^ k) 0 n` of `L2` (0-based `n`). -/
def momentL2 (q : ℕ) (b : ℕ → ℂ) (k n : ℕ) : ℂ := BandOperator.moment (cfL2 q b) k 0 n
theorem momentL2_def (q : ℕ) (b : ℕ → ℂ) (k n : ℕ) :
    momentL2 q b k n = BandOperator.moment (cfL2 q b) k 0 n := by rfl
@[simp, grind =] theorem momentL2_apply (q : ℕ) (b : ℕ → ℂ) (k n : ℕ) :
    momentL2 q b k n = (cfL2 q b ^ k) 0 n := BandOperator.moment_apply (cfL2 q b) k 0 n

/-- Sparsity of matrix powers of `cfL1 r a`: entry `(i, j)` of `(cfL1 r a) ^ k` vanishes whenever
`(j + k) % (r + 1) ≠ i % (r + 1)`. -/
theorem cfL1_pow_apply_eq_zero_of_mod_ne (r : ℕ) (a : ℕ → ℂ) {k i j : ℕ}
    (hk : (j + k) % (r + 1) ≠ i % (r + 1)) : (cfL1 r a ^ k) i j = 0 := by
  have hL1 : BandOperator.IsBanded r 1 (cfL1 r a).toMatrix := by
    simpa [cfL1_def] using isBanded_matL1 r a
  induction k generalizing j with
  | zero => rw [pow_zero]; exact Matrix.ColFinite.one_apply_ne fun h ↦ hk (by simp [h])
  | succ k ih =>
    rw [pow_succ, BandOperator.mul_apply_eq_sum_Icc_right (cfL1 r a ^ k) (cfL1 r a) hL1 i j]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs1 : j = s + r
    · rw [ih (by rwa [show (s + k) % (r + 1) = (j + (k + 1)) % (r + 1) by
        rw [show j + (k + 1) = (s + k) + (r + 1) by omega, Nat.add_mod_right]]), zero_mul]
    · by_cases hs2 : s = j + 1
      · rw [ih (by rwa [show s + k = j + (k + 1) by omega]), zero_mul]
      · rw [cfL1_apply, matL1_eq_zero hs1 hs2, mul_zero]

/-- Moment sparsity for `L1`: for `m < r`, `momentL1 r a k m = 0` unless `k ≡ m (mod r + 1)`. -/
theorem momentL1_eq_zero_of_mod_ne {r : ℕ} (a : ℕ → ℂ) {k m : ℕ} (hm : m < r)
    (hk : k % (r + 1) ≠ m) : momentL1 r a k m = 0 := by
  rw [momentL1_apply]
  exact cfL1_pow_apply_eq_zero_of_mod_ne r a
    (by rwa [zero_add, Nat.mod_eq_of_lt (lt_trans hm (Nat.lt_succ_self r))])

/-- Sparsity of matrix powers of `cfL2 q b`: entry `(i, j)` of `(cfL2 q b) ^ k` vanishes whenever
`(i + k) % (q + 1) ≠ j % (q + 1)`. -/
theorem cfL2_pow_apply_eq_zero_of_mod_ne (q : ℕ) (b : ℕ → ℂ) {k i j : ℕ}
    (hk : (i + k) % (q + 1) ≠ j % (q + 1)) : (cfL2 q b ^ k) i j = 0 := by
  have hL2 : BandOperator.IsBanded 1 q (cfL2 q b).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 q b
  induction k generalizing i with
  | zero => rw [pow_zero]; exact Matrix.ColFinite.one_apply_ne fun h ↦ hk (by simp [h])
  | succ k ih =>
    rw [pow_succ', BandOperator.mul_apply_eq_sum_Icc (cfL2 q b) (cfL2 q b ^ k) hL2 i j]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs1 : s = i + 1
    · rw [ih (by rwa [show s + k = i + (k + 1) by omega]), mul_zero]
    · by_cases hs2 : i = s + q
      · rw [ih (by rwa [show (s + k) % (q + 1) = (i + (k + 1)) % (q + 1) by
          rw [show i + (k + 1) = (s + k) + (q + 1) by omega, Nat.add_mod_right]]), mul_zero]
      · rw [cfL2_apply, matL2_eq_zero hs1 hs2, zero_mul]

/-- Moment sparsity for `L2`: for `n < q`, `momentL2 q b k n = 0` unless `k ≡ n (mod q + 1)`. -/
theorem momentL2_eq_zero_of_mod_ne {q : ℕ} (b : ℕ → ℂ) {k n : ℕ} (hn : n < q)
    (hk : k % (q + 1) ≠ n) : momentL2 q b k n = 0 := by
  rw [momentL2_apply]
  exact cfL2_pow_apply_eq_zero_of_mod_ne q b
    (by rwa [zero_add, Nat.mod_eq_of_lt (lt_trans hn (Nat.lt_succ_self q))])

/-- Generalized Hankel determinants `Δ_k` equal `1` for `k < q` for any normalized `(r, q)`-band
matrix. -/
theorem lemma1_hankelDet_lt_q {R : Type*} [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : BandOperator.IsBandMatrix r q M) {k : ℕ} (hkq : k < q) :
    BandOperator.hankelDet r q (BandOperator.moment (BandOperator.toColFinite M hM.isBanded)) k =
      1 :=
  BandOperator.hankelDet_moment_lt_q hM hkq

/-- Block-grouped product formula for `Δ_{i + q}` in terms of the extreme subdiagonal entries of a
normalized `(r, q)`-band matrix. -/
theorem lemma1_hankelDet_add_q {R : Type*} [CommRing R] {r q : ℕ} {M : Matrix ℕ ℕ R}
    (hM : BandOperator.IsBandMatrix r q M) (i : ℕ) :
    let h := (i + q) / q
    BandOperator.hankelDet r q
        (BandOperator.moment (BandOperator.toColFinite M hM.isBanded)) (i + q) =
      (∏ t ∈ Finset.Ico 1 h,
        (∏ s ∈ Finset.Icc (i + 1 - t * q) (i - (t - 1) * q), M (s + q) s) ^ t) *
        (∏ s ∈ Finset.range (i + 1 - (h - 1) * q), M (s + q) s) ^ h :=
  BandOperator.hankelDet_moment_add_q_eq_block_prod hM i

private lemma hankelDet_momentL1_eq {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) (k : ℕ) :
    BandOperator.hankelDet r 1 (fun l m _ ↦ momentL1 r a l m) k = BandOperator.hankelDet r 1
      (BandOperator.moment (BandOperator.toColFinite (matL1 r a)
        (isBandMatrix_matL1 hr ha).isBanded)) k := by
  have hcf : BandOperator.toColFinite (matL1 r a) (isBandMatrix_matL1 hr ha).isBanded =
      cfL1 r a := by ext i j; rw [BandOperator.toColFinite_apply, cfL1_apply]
  rw [BandOperator.hankelDet_def, BandOperator.hankelDet_def]; congr 1; ext i j
  simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.mod_one,
    momentL1_def, hcf]

private lemma hankelDetExt_momentL1_eq {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) :
    ∀ k, BandOperator.hankelDetExt r 1 (fun l m _ ↦ momentL1 r a l m) k =
      BandOperator.hankelDetExt r 1 (BandOperator.moment (BandOperator.toColFinite (matL1 r a)
        (isBandMatrix_matL1 hr ha).isBanded)) k
  | 0 => by simp only [BandOperator.hankelDetExt_zero]
  | k + 1 => by
      simp only [BandOperator.hankelDetExt_succ]; exact hankelDet_momentL1_eq hr ha k

private lemma hankelDet_momentL2_eq {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) (k : ℕ) :
    BandOperator.hankelDet 1 q (fun l _ n ↦ momentL2 q b l n) k = BandOperator.hankelDet 1 q
      (BandOperator.moment (BandOperator.toColFinite (matL2 q b)
        (isBandMatrix_matL2 hq hb).isBanded)) k := by
  have hcf : BandOperator.toColFinite (matL2 q b) (isBandMatrix_matL2 hq hb).isBanded =
      cfL2 q b := by ext i j; rw [BandOperator.toColFinite_apply, cfL2_apply]
  rw [BandOperator.hankelDet_def, BandOperator.hankelDet_def]; congr 1; ext i j
  simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.mod_one,
    momentL2_def, hcf]

private lemma hankelDetExt_momentL2_eq {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) :
    ∀ k, BandOperator.hankelDetExt 1 q (fun l _ n ↦ momentL2 q b l n) k =
      BandOperator.hankelDetExt 1 q (BandOperator.moment (BandOperator.toColFinite (matL2 q b)
        (isBandMatrix_matL2 hq hb).isBanded)) k
  | 0 => by simp only [BandOperator.hankelDetExt_zero]
  | k + 1 => by
      simp only [BandOperator.hankelDetExt_succ]; exact hankelDet_momentL2_eq hq hb k

/-- Exact Hankel determinant formula for `L1`: `Δ_k = ∏ s ∈ Finset.range k, a s ^ (k - s)`. -/
theorem hankelDet_momentL1_eq_prod {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) (k : ℕ) :
    BandOperator.hankelDet r 1 (fun l m _ ↦ momentL1 r a l m) k =
      ∏ s ∈ Finset.range k, a s ^ (k - s) := by
  rw [hankelDet_momentL1_eq hr ha k, BandOperator.hankelDet_moment_q_one (isBandMatrix_matL1 hr ha)]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [matL1_subdiag]
/-- Determinant reconstruction of `a i` from the moments of `L1` for all `i : ℕ` using
`hankelDetExt` for `Δ_{i-1}`. -/
theorem a_eq_hankelDetExt_ratio_L1 {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) (i : ℕ) :
    let S := fun l m (_ : ℕ) ↦ momentL1 r a l m
    a i = BandOperator.hankelDet r 1 S (i + 1) * BandOperator.hankelDetExt r 1 S i /
      (BandOperator.hankelDet r 1 S i ^ 2) := by
  intro S; have h := BandOperator.subdiag_eq_hankelDet_div (isBandMatrix_matL1 hr ha) i
  dsimp only at h
  rw [matL1_subdiag, ← hankelDet_momentL1_eq hr ha (i + 1), ← hankelDet_momentL1_eq hr ha i,
    ← hankelDetExt_momentL1_eq hr ha i, ← hankelDetExt_momentL1_eq hr ha (i + 1)] at h
  simpa only [S, BandOperator.hankelDetExt_succ, sq] using h
/-- Determinant reconstruction of `a i` from the moments of `L1` for `1 ≤ i`:
`a i = Δ_{i+1} * Δ_{i-1} / Δ_i ^ 2`. -/
theorem a_eq_hankelDet_ratio_L1 {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0)
    {i : ℕ} (hi : 1 ≤ i) :
    let S := fun l m (_ : ℕ) ↦ momentL1 r a l m
    a i = BandOperator.hankelDet r 1 S (i + 1) * BandOperator.hankelDet r 1 S (i - 1) /
      (BandOperator.hankelDet r 1 S i ^ 2) := by
  intro S; have h := a_eq_hankelDetExt_ratio_L1 hr ha i; dsimp only at h
  have hext : BandOperator.hankelDetExt r 1 S i = BandOperator.hankelDet r 1 S (i - 1) := by
    conv_lhs => arg 4; rw [show i = (i - 1) + 1 by omega]
    exact BandOperator.hankelDetExt_succ r 1 S (i - 1)
  simpa only [S, hext] using h
/-- Base determinant reconstruction for `L1`: `a 0 = Δ_1`. -/
theorem a_zero_eq_hankelDet_L1 {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℂ} (ha : ∀ i, a i ≠ 0) :
    a 0 = BandOperator.hankelDet r 1 (fun l m _ ↦ momentL1 r a l m) 1 := by
  have h := BandOperator.subdiag_zero_eq_hankelDet (isBandMatrix_matL1 hr ha)
  rwa [matL1_subdiag, ← hankelDet_momentL1_eq hr ha 1] at h
/-- Leading generalized Hankel determinants for `L2`: `Δ_k = 1` for `k < q`. -/
theorem hankelDet_momentL2_lt_q {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0)
    {k : ℕ} (hkq : k < q) : BandOperator.hankelDet 1 q (fun l _ n ↦ momentL2 q b l n) k = 1 := by
  rw [hankelDet_momentL2_eq hq hb k]
  exact BandOperator.hankelDet_moment_lt_q (isBandMatrix_matL2 hq hb) hkq
/-- Exact Hankel determinant formula for `L2`:
`Δ_{i + q} = ∏ s ∈ Finset.range (i + 1), b s ^ (1 + (i - s) / q)`. -/
theorem hankelDet_momentL2_eq_prod {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) (i : ℕ) :
    BandOperator.hankelDet 1 q (fun l _ n ↦ momentL2 q b l n) (i + q) =
      ∏ s ∈ Finset.range (i + 1), b s ^ (1 + (i - s) / q) := by
  rw [hankelDet_momentL2_eq hq hb (i + q),
    BandOperator.hankelDet_moment_add_q_eq_prod (isBandMatrix_matL2 hq hb) i]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [matL2_subdiag]
/-- Determinant reconstruction of `b i` from the moments of `L2` for all `i : ℕ` using
`hankelDetExt` for `Δ_{i-1}` and `Δ_{i+q-1}`. -/
theorem b_eq_hankelDetExt_ratio_L2 {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) (i : ℕ) :
    let S := fun l (_ : ℕ) n ↦ momentL2 q b l n
    b i = BandOperator.hankelDet 1 q S (i + q) * BandOperator.hankelDetExt 1 q S i /
      (BandOperator.hankelDetExt 1 q S (i + q) * BandOperator.hankelDet 1 q S i) := by
  intro S; have h := BandOperator.subdiag_eq_hankelDet_div (isBandMatrix_matL2 hq hb) i
  dsimp only at h
  rwa [matL2_subdiag, ← hankelDet_momentL2_eq hq hb (i + q), ← hankelDet_momentL2_eq hq hb i,
    ← hankelDetExt_momentL2_eq hq hb i, ← hankelDetExt_momentL2_eq hq hb (i + q)] at h
/-- Determinant reconstruction of `b i` from the moments of `L2` for `1 ≤ i`:
`b i = Δ_{i+q} * Δ_{i-1} / (Δ_{i+q-1} * Δ_i)`. -/
theorem b_eq_hankelDet_ratio_L2 {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0)
    {i : ℕ} (hi : 1 ≤ i) :
    let S := fun l (_ : ℕ) n ↦ momentL2 q b l n
    b i = BandOperator.hankelDet 1 q S (i + q) * BandOperator.hankelDet 1 q S (i - 1) /
      (BandOperator.hankelDet 1 q S (i + q - 1) * BandOperator.hankelDet 1 q S i) := by
  intro S; have h := BandOperator.subdiag_eq_hankelDet_div_of_pos (isBandMatrix_matL2 hq hb) hi
  dsimp only at h
  rwa [matL2_subdiag, ← hankelDet_momentL2_eq hq hb (i + q), ← hankelDet_momentL2_eq hq hb (i - 1),
    ← hankelDet_momentL2_eq hq hb (i + q - 1), ← hankelDet_momentL2_eq hq hb i] at h
/-- Base determinant reconstruction for `L2`: `b 0 = Δ_q`. -/
theorem b_zero_eq_hankelDet_L2 {q : ℕ} (hq : 1 ≤ q) {b : ℕ → ℂ} (hb : ∀ i, b i ≠ 0) :
    b 0 = BandOperator.hankelDet 1 q (fun l _ n ↦ momentL2 q b l n) q := by
  have h := BandOperator.subdiag_zero_eq_hankelDet (isBandMatrix_matL2 hq hb)
  rwa [show matL2 q b q 0 = b 0 by simp, ← hankelDet_momentL2_eq hq hb q] at h
/-- Normalization of the zeroth moment `S_0^{1, 1} = 1` for `L1`. -/
theorem momentL1_zero_zero (r : ℕ) (a : ℕ → ℂ) : momentL1 r a 0 0 = 1 := by simp [momentL1_apply]

private lemma cfL1_pow_subdiag (r : ℕ) (a : ℕ → ℂ) (j k : ℕ) :
    (cfL1 r a ^ k) (j + k) j = ∏ s ∈ Finset.range k, a (j + s) := by
  have hL1 : BandOperator.IsBanded r 1 (cfL1 r a).toMatrix := by
    simpa [cfL1_def] using isBanded_matL1 r a
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, BandOperator.mul_apply_eq_sum_Icc_right (cfL1 r a ^ k) (cfL1 r a) hL1,
      Finset.sum_eq_single (j + 1)]
    · rw [show j + (k + 1) = (j + 1) + k by ring, ih (j + 1), cfL1_apply, matL1_subdiag,
        Finset.prod_range_succ']; simp [add_assoc, add_comm 1]
    · intro s hs hne; rw [Finset.mem_Icc] at hs
      have hpow := (BandOperator.isBanded_pow hL1 k).apply_eq_zero_of_lower
        (by have : s < j + 1 := lt_of_le_of_ne hs.2 hne; omega : s + k * 1 < j + (k + 1))
      rw [Matrix.ColFinite.toMatrix_apply] at hpow; rw [hpow, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- Leading diagonal moment formula for `L1`: `S_{m}^{m+1, 1} = ∏ s ∈ Finset.range m, a s`. -/
theorem momentL1_self (r : ℕ) (a : ℕ → ℂ) (m : ℕ) :
    momentL1 r a m m = ∏ s ∈ Finset.range m, a s := by
  rw [momentL1_apply]; simpa only [zero_add] using cfL1_pow_subdiag r a 0 m

/-- First nonzero `(1, 1)` moment of `L1` beyond `k = 0`:
`S_{r+1}^{1, 1} = ∏ s ∈ Finset.range r, a s`. -/
theorem momentL1_r_add_one (r : ℕ) (a : ℕ → ℂ) :
    momentL1 r a (r + 1) 0 = ∏ s ∈ Finset.range r, a s := by
  have hL1 : BandOperator.IsBanded r 1 (cfL1 r a).toMatrix := by
    simpa [cfL1_def] using isBanded_matL1 r a
  rw [momentL1_apply, pow_succ', BandOperator.mul_apply_eq_sum_Icc (cfL1 r a) (cfL1 r a ^ r) hL1,
    Finset.sum_eq_single r]
  · rw [show cfL1 r a 0 r = 1 by simp, one_mul]
    simpa only [zero_add] using cfL1_pow_subdiag r a 0 r
  · intro s _ hs; rw [cfL1_apply, matL1_eq_zero (by omega) (by omega), zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma cfL2_pow_superdiag (q : ℕ) (b : ℕ → ℂ) (i k : ℕ) : (cfL2 q b ^ k) i (i + k) = 1 := by
  have hL2 : BandOperator.IsBanded 1 q (cfL2 q b).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 q b
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, BandOperator.mul_apply_eq_sum_Icc (cfL2 q b ^ k) (cfL2 q b)
      (BandOperator.isBanded_pow hL2 k), Finset.sum_eq_single (i + k)]
    · rw [ih, one_mul, show i + (k + 1) = i + k + 1 by ring]; simp
    · intro s hs hne; rw [Finset.mem_Icc] at hs
      have hlt : s + 1 < i + (k + 1) := by
        have hle : s ≤ i + k := by simpa using hs.2
        have : s < i + k := lt_of_le_of_ne hle hne; omega
      have h0 : cfL2 q b s (i + (k + 1)) = 0 := by
        simpa [cfL2_apply] using (isBanded_matL2 q b).apply_eq_zero_of_upper hlt
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- Leading superdiagonal moment formula for `L2`: `S_n^{1, n+1} = 1`. -/
theorem momentL2_self (q : ℕ) (b : ℕ → ℂ) (n : ℕ) : momentL2 q b n n = 1 := by
  rw [momentL2_apply]; simpa only [zero_add] using cfL2_pow_superdiag q b 0 n

/-- First sub-leading moment formula for `L2`:
`S_{n + q + 1}^{1, n + 1} = ∑ l ∈ Finset.range (n + 1), b l`. -/
theorem momentL2_add_q_add_one (q : ℕ) (b : ℕ → ℂ) (n : ℕ) :
    momentL2 q b (n + q + 1) n = ∑ l ∈ Finset.range (n + 1), b l := by
  have hL2 : BandOperator.IsBanded 1 q (cfL2 q b).toMatrix := by
    simpa [cfL2_def] using isBanded_matL2 q b
  rw [momentL2_apply]
  induction n with
  | zero =>
    rw [zero_add, pow_succ, BandOperator.mul_apply_eq_sum_Icc_right (cfL2 q b ^ q) (cfL2 q b) hL2,
      Finset.sum_eq_single q]
    · have hq0 : cfL2 q b q 0 = b 0 := by
        rw [cfL2_apply]; simpa only [zero_add] using matL2_subdiag q b 0
      rw [hq0, show (cfL2 q b ^ q) 0 q = 1 by simpa using cfL2_pow_superdiag q b 0 q,
        one_mul, Finset.range_one, Finset.sum_singleton]
    · intro s _ hs; rw [cfL2_apply, matL2_eq_zero (by omega) (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  | succ k ih =>
    rw [show k + 1 + q + 1 = (k + q + 1) + 1 by ring, pow_succ,
      BandOperator.mul_apply_eq_sum_Icc_right (cfL2 q b ^ (k + q + 1)) (cfL2 q b) hL2,
      ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : k ∈ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : k + 1 + q ∈ _)]
    have hrest : ∑ s ∈ (Finset.Icc (k + 1 - 1) (k + 1 + q)).erase k |>.erase (k + 1 + q),
        (cfL2 q b ^ (k + q + 1)) 0 s * cfL2 q b s (k + 1) = 0 := Finset.sum_eq_zero fun s hs ↦ by
      simp only [Finset.mem_erase, Finset.mem_Icc] at hs
      rw [cfL2_apply, matL2_eq_zero (by omega) (by omega), mul_zero]
    have hsup : (cfL2 q b ^ (k + q + 1)) 0 (k + 1 + q) = 1 := by
      simpa only [zero_add, add_assoc, add_comm q 1] using cfL2_pow_superdiag q b 0 (k + q + 1)
    rw [hrest, add_zero, show cfL2 q b k (k + 1) = 1 by simp, mul_one,
      show cfL2 q b (k + 1 + q) (k + 1) = b (k + 1) by rw [cfL2_apply, matL2_subdiag], ih, hsup,
      one_mul]; symm; exact Finset.sum_range_succ b (k + 1)

end MomentsAndHankel

/-! ### Resolvent Lax Equation -/

section ResolventLax

/-- In any complete normed `ℂ`-algebra `𝒜`, if `L A : ℝ → 𝒜` satisfy the Lax derivative equation
`HasDerivWithinAt L (L t * A t - A t * L t) s t` and `algebraMap ℂ 𝒜 z - L t` is a unit, then
the resolvent `R τ = Ring.inverse (algebraMap ℂ 𝒜 z - L τ)` satisfies the resolvent Lax equation
`HasDerivWithinAt R (R t * A t - A t * R t) s t`. -/
theorem hasDerivWithinAt_resolvent_of_lax {𝒜 : Type*} [NormedRing 𝒜] [NormedSpace ℝ 𝒜]
    [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] {L A : ℝ → 𝒜} {z : ℂ} {s : Set ℝ} {t : ℝ}
    (hL : HasDerivWithinAt L (L t * A t - A t * L t) s t) (hu : IsUnit (algebraMap ℂ 𝒜 z - L t)) :
    HasDerivWithinAt (fun τ ↦ Ring.inverse (algebraMap ℂ 𝒜 z - L τ))
      (Ring.inverse (algebraMap ℂ 𝒜 z - L t) * A t -
        A t * Ring.inverse (algebraMap ℂ 𝒜 z - L t)) s t := by
  let u : 𝒜ˣ := hu.unit; let R : 𝒜 := Ring.inverse (algebraMap ℂ 𝒜 z - L t)
  have hu_eq : (u : 𝒜) = algebraMap ℂ 𝒜 z - L t := hu.unit_spec
  have hR_eq : (↑u⁻¹ : 𝒜) = R := by
    change (↑u⁻¹ : 𝒜) = Ring.inverse (u : 𝒜); rw [Ring.inverse_unit u]
  have H₁ : HasFDerivAt (Ring.inverse : 𝒜 → 𝒜)
      ((-ContinuousLinearMap.mulLeftRight ℂ 𝒜 R R).restrictScalars ℝ) (algebraMap ℂ 𝒜 z - L t) := by
    have hinv := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).restrictScalars ℝ; rwa [hu_eq, hR_eq] at hinv
  have Hcomp := H₁.comp_hasDerivWithinAt t (hL.const_sub (algebraMap ℂ 𝒜 z))
  have hval : ((-ContinuousLinearMap.mulLeftRight ℂ 𝒜 R R).restrictScalars ℝ)
      (-(L t * A t - A t * L t)) = R * A t - A t * R := by
    have hneg : ((-ContinuousLinearMap.mulLeftRight ℂ 𝒜 R R).restrictScalars ℝ)
        (-(L t * A t - A t * L t)) = R * (L t * A t - A t * L t) * R := by
      simp only [ContinuousLinearMap.coe_restrictScalars', map_neg]
      change -(-(R * (L t * A t - A t * L t) * R)) = _; exact neg_neg _
    rw [hneg, show L t = algebraMap ℂ 𝒜 z - (u : 𝒜) by rw [hu_eq, sub_sub_cancel]]
    calc R * ((algebraMap ℂ 𝒜 z - (u : 𝒜)) * A t - A t * (algebraMap ℂ 𝒜 z - (u : 𝒜))) * R
        = R * (A t * (u : 𝒜) - (u : 𝒜) * A t) * R := by
          congr 2; rw [sub_mul, mul_sub, Algebra.commutes z (A t)]; abel
      _ = R * A t * ((u : 𝒜) * R) - (R * (u : 𝒜)) * A t * R := by
          rw [mul_sub, sub_mul]; simp only [mul_assoc]
      _ = R * A t - A t * R := by
          rw [show (u : 𝒜) * R = 1 by rw [← hR_eq]; exact Units.mul_inv u,
            show R * (u : 𝒜) = 1 by rw [← hR_eq]; exact Units.inv_mul u, mul_one, one_mul]
  rwa [hval] at Hcomp

/-- Resolvent Lax equation specialized to `BandOperator.resolventCLM` on `ℓ²(ℕ; ℂ)`. -/
theorem hasDerivWithinAt_resolventCLM_of_lax
    {L A : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} {z : ℂ} {s : Set ℝ} {t : ℝ}
    (hL : HasDerivWithinAt L (L t * A t - A t * L t) s t)
    (hu : IsUnit (z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - L t)) :
    HasDerivWithinAt (fun τ ↦ BandOperator.resolventCLM (L τ) z)
      (BandOperator.resolventCLM (L t) z * A t - A t * BandOperator.resolventCLM (L t) z) s t := by
  have halg : algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) z =
      z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    Algebra.algebraMap_eq_smul_one z
  have hu' : IsUnit (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) z - L t) := by
    convert hu using 1
  simpa only [BandOperator.resolventCLM_def, halg] using hasDerivWithinAt_resolvent_of_lax hL hu'
/-- Resolvent Lax equation on `ℓ²(ℕ; ℂ)` for `‖L t‖ < ‖z‖`. -/
theorem hasDerivWithinAt_resolventCLM_of_lax_of_norm_lt
    {L A : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} {z : ℂ} {s : Set ℝ} {t : ℝ}
    (hL : HasDerivWithinAt L (L t * A t - A t * L t) s t) (hz : ‖L t‖ < ‖z‖) :
    HasDerivWithinAt (fun τ ↦ BandOperator.resolventCLM (L τ) z)
      (BandOperator.resolventCLM (L t) z * A t - A t * BandOperator.resolventCLM (L t) z) s t :=
  hasDerivWithinAt_resolventCLM_of_lax hL (BandOperator.isUnit_smul_one_sub_of_norm_lt hz)
/-- Coordinatewise Weyl solution Lax equation on `ℓ²(ℕ; ℂ)`. -/
theorem hasDerivWithinAt_weylSolution_of_lax
    {L A : ℝ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} {z : ℂ} {s : Set ℝ} {t : ℝ}
    (hL : HasDerivWithinAt L (L t * A t - A t * L t) s t)
    (hu : IsUnit (z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - L t))
    (n i : ℕ) :
    HasDerivWithinAt (fun τ ↦ BandOperator.weylSolution (L τ) z n i)
      (((BandOperator.resolventCLM (L t) z * A t - A t * BandOperator.resolventCLM (L t) z)
        (lp.single 2 n 1)) i) s t := by
  let evalOp : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) →L[ℝ] ℂ :=
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1))).restrictScalars ℝ
  have hcomp := evalOp.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_resolventCLM_of_lax hL hu)
  have hfn : (evalOp ∘ fun τ ↦ BandOperator.resolventCLM (L τ) z) =
      fun τ ↦ BandOperator.weylSolution (L τ) z n i := funext fun τ ↦ by
    simp only [Function.comp_apply, evalOp, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply,
      BandOperator.weylSolution_def]; rfl
  rw [hfn] at hcomp; exact hcomp

end ResolventLax
end Papers.arxiv_2307_00288
