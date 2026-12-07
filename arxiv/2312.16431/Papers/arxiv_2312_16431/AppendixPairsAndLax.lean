module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2312_16431.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B (B.1–B.3): $(n, L)$-Pairs, Lax Compatibility, and $(1, L)$-Pair Reductions

Formalization of Appendix B intro and subsections B.1–B.3 (`\label{section:conjecture}`,
`\eqref{eqns:Weyl_phi}`) of Nobutaka Nakazono,
*"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `nlPairCond_one_iff_oneLPairCond`, `tableNLOrder`, `tableNLParamCount`,
  `tableNL_shift_right_two`, `tableNL_shift_down_two`, `tableNLOrder_degeneration`,
  `tableNL_known_entries`: $(1, L)$-pair equivalence and Table B.1 order/parameter arithmetic.
- `laxMatI`, `laxMat0`, `lax_compatibility_ij`, `lax_compatibility_0k`, `lax_compatibility_iff`,
  `shiftOpT0`, `shiftOpTI`, `shiftOpTx`, `spectralX`, `Tx_spectral_shift`, `Tx_invariance_pair`,
  `txMonodromyMatrix`, `Tx_lax_matrix_structure`: Lax compatibility and $T_x$ monodromy structure.
- `oneLPairCond_even_iff_1d`, `evenX`, `evenY`, `evenT`, `evenPair_x_eq`, `evenPair_x_mul_x_eq`,
  `evenPair_y_eq`, `evenPair_t_shift`, `evenPair_source_formula_counterexample`: even $(1, 2h)$-pair
  reduction and $\mathbb{C}$-counterexample to the unadjusted exponent formulas in
  `arXiv:2312.16431v3` (lines 1752, 1757).
- `oneLPairCond_odd_iff_1d`, `oddX`, `oddY`, `oddC`, `oddT`, `oddPair_x_eq`,
  `oddPair_x_shifted_eq`, `oddPair_y_eq`, `oddPair_t_shift`: odd $(1, 2h+1)$-pair reduction.

## Source correspondence

- Appendix B intro (`\eqref{eqns:ABS_U}`–`\eqref{eqn:D4_cond}`):
  `nlPairCond_one_iff_oneLPairCond`.
- Appendix B.1: `tableNLOrder`, `tableNLParamCount`, `tableNLOrder_odd_one`,
  `tableNLParamCount_odd_one`, `tableNL_shift_right_two`, `tableNL_shift_down_two`,
  `tableNLOrder_degeneration`, `tableNL_known_entries`.
- Appendix B.2 (`\eqref{eqns:Weyl_phi}`–`T_x(\phi)`): `laxMatI`, `laxMat0`,
  `lax_compatibility_ij`, `lax_compatibility_0k`, `lax_compatibility_iff`, `shiftOpT0`,
  `shiftOpTI`, `shiftOpTx`, `spectralX`, `Tx_spectral_shift`, `Tx_invariance_pair`,
  `txSpatialPoint`, `txMonodromyMatrix`, `Tx_lax_matrix_structure`.
- Appendix B.3 (`\label{subequation:(1,L)}`, `\eqref{eqn:D4_cond_2}`–`\eqref{eqn:Okubo_2}`):
  `oneLPairCond_even_iff_1d`, `evenX`, `evenY`, `evenT`, `evenPair_x_eq`, `evenPair_x_mul_x_eq`,
  `evenPair_y_eq`, `evenPair_t_shift`, `evenPair_source_formula_counterexample`,
  `oneLPairCond_odd_iff_1d`, `oddX`, `oddY`, `oddC`, `oddT`, `oddPair_x_eq`,
  `oddPair_x_shifted_eq`, `oddPair_y_eq`, `oddPair_t_shift`.

## Formalization Notes

- Appendix B.3.1 (`arXiv:2312.16431v3`, lines 1752 and 1757): expanding the $(2h - 1)$-factor
  product $p^3 \alpha^{(1)}(0)^2 \kappa(l)^2 \prod_{k=1}^{2h-1} (-p^2 \alpha^{(1)}(0)^2
  \kappa(l+k)^2 (y_{l+k}+1)/y_{l+k}^2)$ yields the prefactor
  $-p^{4h+1} \alpha^{(1)}(0)^{4h} \prod_{k=0}^{2h-1} \kappa(l+k)^2$ (`evenT`), rather than the
  printed prefactors $+p^{4h+3} \alpha^{(1)}(0)^{4h+2}$ and $+q^{4h+3} \alpha^{(1)}(0)^{4h+2}$
  with $q = p^2$; see `evenPair_y_eq`, `evenPair_t_shift`, and
  `evenPair_source_formula_counterexample`.
-/

public section

namespace Papers.arxiv_2312_16431

section PairsAndTable

private lemma nlSystemEqs_iff {K : Type*} [Field K] (n : ℕ) (U : (Fin n → ℤ) → ℤ → K)
    (α : Fin n → ℤ → K) (κ : ℤ → K) (lam₀ : K) : NLSystemEqs n U α κ lam₀ ↔
      (∀ (l : Fin n → ℤ) (l₀ : ℤ) (i j : Fin n), i < j → altLambda lam₀ (l₀ + ∑ m, l m) ^ 2 *
          (U (Function.update (Function.update l i (l i + 1)) j (l j + 1)) l₀ / U l l₀) =
        (α i (l i) * U (Function.update l i (l i + 1)) l₀ -
          α j (l j) * U (Function.update l j (l j + 1)) l₀) /
        (α j (l j) * U (Function.update l i (l i + 1)) l₀ -
          α i (l i) * U (Function.update l j (l j + 1)) l₀)) ∧
      (∀ (l : Fin n → ℤ) (l₀ : ℤ) (k : Fin n), U (Function.update l k (l k + 1)) (l₀ + 1) / U l l₀ +
        altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l k (l k + 1)) l₀) +
        α k (l k) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m) = 0) := Iff.rfl
private lemma nlPairCond_iff {K : Type*} [Field K] (n L : ℕ) (U : (Fin n → ℤ) → ℤ → K)
    (α : Fin n → ℤ → K) (κ : ℤ → K) (lam₀ : K) : NLPairCond n L U α κ lam₀ ↔
      NLSystemEqs n U α κ lam₀ ∧ ∀ l l₀, U (fun i ↦ l i + 1) (l₀ + L) = U l l₀ := Iff.rfl
private lemma oneLPairCond_iff {K : Type*} [Field K] (L : ℕ) (U : ℤ → ℤ → K)
    (α₁ κ : ℤ → K) (lam₀ : K) : OneLPairCond L U α₁ κ lam₀ ↔
      (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + 1) / U l₁ l₀ +
        altLambda lam₀ (l₀ + l₁) ^ 4 * (U l₁ (l₀ + 1) / U (l₁ + 1) l₀) +
        α₁ l₁ * κ l₀ * altLambda lam₀ (l₀ + l₁) = 0) ∧
      (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + L) = U l₁ l₀) := Iff.rfl

/-- Equivalence between $(1, L)$-pairs as `NLPairCond 1 L` and as `OneLPairCond L`. -/
theorem nlPairCond_one_iff_oneLPairCond {K : Type*} [Field K] (L : ℕ)
    (U : (Fin 1 → ℤ) → ℤ → K) (α : Fin 1 → ℤ → K) (κ : ℤ → K) (lam₀ : K) :
    NLPairCond 1 L U α κ lam₀ ↔ OneLPairCond L (fun l₁ l₀ ↦ U (fun _ ↦ l₁) l₀) (α 0) κ lam₀ := by
  rw [nlPairCond_iff, nlSystemEqs_iff, oneLPairCond_iff]
  have hfin : ∀ l : Fin 1 → ℤ, (fun _ : Fin 1 ↦ l 0) = l := fun l ↦ by ext i; fin_cases i; rfl
  have hupd : ∀ l : Fin 1 → ℤ, Function.update l 0 (l 0 + 1) = fun _ ↦ l 0 + 1 := fun l ↦ by
    ext i; fin_cases i; simp
  refine ⟨fun ⟨⟨_, h0k⟩, hper⟩ ↦ ⟨fun l₁ l₀ ↦ by simpa [hupd] using h0k (fun _ ↦ l₁) l₀ 0,
      fun l₁ l₀ ↦ by simpa using hper (fun _ ↦ l₁) l₀⟩, fun ⟨hD4, hper⟩ ↦
      ⟨⟨fun _ _ i j hij ↦ ?_, fun l l₀ k ↦ ?_⟩, fun l l₀ ↦ ?_⟩⟩
  · fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ hij)
  · fin_cases k; simp only [Fin.zero_eta]; rw [hupd, ← hfin l]; simpa using hD4 (l 0) l₀
  · rw [← hfin l]; simpa using hper (l 0) l₀

/-- Order $2 \lfloor (n + L - 1) / 2 \rfloor$ of the Painlev\'e-type $q$-O$\Delta$E for a
non-linearizable $(n, L)$-pair ($n \ge 1$, $n + L \ge 3$). -/
def tableNLOrder (n L : ℕ) : ℕ := 2 * ((n + L - 1) / 2)

/-- Parameter count (including independent variable, excluding shift parameter) of the
Painlev\'e-type $q$-O$\Delta$E associated with a non-linearizable $(n, L)$-pair. -/
def tableNLParamCount (n L : ℕ) : ℕ := if Even L then 2 * (n / 2) + 1 else 2 * ((n + 1) / 2)

/-- Order $2N$ of the $q$-O$\Delta$E obtained from the $(2N + 1, 1)$-pair ($N \ge 1$). -/
theorem tableNLOrder_odd_one (N : ℕ) : tableNLOrder (2 * N + 1) 1 = 2 * N := by
  simp only [tableNLOrder]; omega

/-- Parameter count $2N + 2$ of $q\mathrm{P}^{(2N)}(A_4^{(1)})$ from the $(2N + 1, 1)$-pair. -/
theorem tableNLParamCount_odd_one (N : ℕ) : tableNLParamCount (2 * N + 1) 1 = 2 * N + 2 := by
  have h1 : ¬ Even (1 : ℕ) := by decide
  simp only [tableNLParamCount, h1, ↓reduceIte]; omega

/-- Shifting $(n, L) \mapsto (n + 2, L)$ increases both the order and parameter count by $2$. -/
theorem tableNL_shift_right_two (n L : ℕ) (hn : 1 ≤ n) :
    tableNLOrder (n + 2) L = tableNLOrder n L + 2 ∧
    tableNLParamCount (n + 2) L = tableNLParamCount n L + 2 := by
  refine ⟨by simp only [tableNLOrder]; omega, ?_⟩
  by_cases hL : Even L <;> simp only [tableNLParamCount, hL, ↓reduceIte] <;> omega

/-- Shifting $(n, L) \mapsto (n, L + 2)$ increases the order by $2$ and preserves parameters. -/
theorem tableNL_shift_down_two (n L : ℕ) (hn : 1 ≤ n) :
    tableNLOrder n (L + 2) = tableNLOrder n L + 2 ∧
    tableNLParamCount n (L + 2) = tableNLParamCount n L := by
  refine ⟨by simp only [tableNLOrder]; omega, ?_⟩
  have hpar : Even (L + 2) ↔ Even L := by simp [Nat.even_add]
  by_cases hL : Even L <;> simp [tableNLParamCount, hL, hpar]

/-- Diagonal degeneration $(n, L) \mapsto (n - 1, L + 1)$ ($n \ge 1$) preserves the order. -/
theorem tableNLOrder_degeneration (n L : ℕ) (hn : 1 ≤ n) :
    tableNLOrder (n - 1) (L + 1) = tableNLOrder n L := by simp only [tableNLOrder]; omega

/-- Representative values of `(tableNLOrder n L, tableNLParamCount n L)` for $1 \le n \le 6$. -/
theorem tableNL_known_entries :
    (tableNLOrder 3 0, tableNLParamCount 3 0) = (2, 3) ∧
    (tableNLOrder 4 0, tableNLParamCount 4 0) = (2, 5) ∧
    (tableNLOrder 2 1, tableNLParamCount 2 1) = (2, 2) ∧
    (tableNLOrder 3 1, tableNLParamCount 3 1) = (2, 4) ∧
    (tableNLOrder 1 2, tableNLParamCount 1 2) = (2, 1) ∧
    (tableNLOrder 2 2, tableNLParamCount 2 2) = (2, 3) ∧
    (tableNLOrder 1 3, tableNLParamCount 1 3) = (2, 2) ∧
    (tableNLOrder 6 5, tableNLParamCount 6 5) = (10, 6) := by decide

end PairsAndTable

section LaxAndSpectralShift

variable {K : Type*} [Field K]

/-- Spatial $2 \times 2$ Lax matrix $M_i(l, l_0)$ in lattice direction $i \in \{1, \dots, n\}$. -/
def laxMatI {n : ℕ} (α : Fin n → ℤ → K) (lam₀ μ : K) (U : (Fin n → ℤ) → ℤ → K)
    (i : Fin n) (l : Fin n → ℤ) (l₀ : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  let ui := U (Function.update l i (l i + 1)) l₀; let u := U l l₀
  let lam := altLambda lam₀ (l₀ + ∑ m, l m)
  Matrix.of ![![μ * ui / (α i (l i) * u), -(ui ^ 2) / lam],
              ![lam / u ^ 2, -(μ * ui / (α i (l i) * u))]]

/-- Auxiliary $2 \times 2$ Lax matrix $M_0(l, l_0)$ in lattice direction $0$. -/
def laxMat0 {n : ℕ} (κ : ℤ → K) (lam₀ μ : K) (U : (Fin n → ℤ) → ℤ → K)
    (l : Fin n → ℤ) (l₀ : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  let u0 := U l (l₀ + 1); let u := U l l₀; let lam := altLambda lam₀ (l₀ + ∑ m, l m)
  Matrix.of ![![-(μ * κ l₀ * u0 / u), -(lam ^ 2 * u0 ^ 2)], ![1 / (lam ^ 2 * u ^ 2), 0]]

private lemma sum_update_add_one {n : ℕ} (l : Fin n → ℤ) (i : Fin n) :
    (∑ m, Function.update l i (l i + 1) m) = (∑ m, l m) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i) l (l i + 1), Finset.sdiff_singleton_eq_erase]
  linarith [Finset.add_sum_erase Finset.univ l (Finset.mem_univ i)]

/-- Zero-curvature compatibility $M_j(T_i) M_i = M_i(T_j) M_j$ for all $\mu$ holds if and only
if the $(i, j)$ lattice modified KdV equation holds. -/
theorem lax_compatibility_ij {n : ℕ} (α : Fin n → ℤ → K) (lam₀ : K)
    (U : (Fin n → ℤ) → ℤ → K) (l : Fin n → ℤ) (l₀ : ℤ) {i j : Fin n} (hij : i ≠ j)
    (hlam : lam₀ ≠ 0) (hαi : α i (l i) ≠ 0) (hαj : α j (l j) ≠ 0) (hu : U l l₀ ≠ 0)
    (hui : U (Function.update l i (l i + 1)) l₀ ≠ 0)
    (huj : U (Function.update l j (l j + 1)) l₀ ≠ 0)
    (hden : α j (l j) * U (Function.update l i (l i + 1)) l₀ -
      α i (l i) * U (Function.update l j (l j + 1)) l₀ ≠ 0) :
    (∀ μ : K, laxMatI α lam₀ μ U j (Function.update l i (l i + 1)) l₀ * laxMatI α lam₀ μ U i l l₀ =
        laxMatI α lam₀ μ U i (Function.update l j (l j + 1)) l₀ * laxMatI α lam₀ μ U j l l₀) ↔
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 2 *
          (U (Function.update (Function.update l i (l i + 1)) j (l j + 1)) l₀ / U l l₀) =
        (α i (l i) * U (Function.update l i (l i + 1)) l₀ -
          α j (l j) * U (Function.update l j (l j + 1)) l₀) /
        (α j (l j) * U (Function.update l i (l i + 1)) l₀ -
          α i (l i) * U (Function.update l j (l j + 1)) l₀) := by
  have hcomm := Function.update_comm hij.symm (l j + 1) (l i + 1) l
  have hsi : l₀ + ∑ m, Function.update l i (l i + 1) m = (l₀ + ∑ m, l m) + 1 := by
    rw [sum_update_add_one]; ring
  have hsj : l₀ + ∑ m, Function.update l j (l j + 1) m = (l₀ + ∑ m, l m) + 1 := by
    rw [sum_update_add_one]; ring
  have hlam' : altLambda lam₀ (l₀ + ∑ m, l m) ≠ 0 := altLambda_ne_zero hlam _
  constructor
  · intro hmat; have h10 := congr_fun₂ (hmat 1) 1 0
    simp only [laxMatI, Function.update_of_ne hij.symm, Function.update_of_ne hij, hcomm,
      hsi, hsj, altLambda_add_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    field_simp at h10; rw [eq_div_iff hden]; field_simp; linear_combination h10
  · intro heq μ
    have hpoly : altLambda lam₀ (l₀ + ∑ m, l m) ^ 2 *
        U (Function.update (Function.update l i (l i + 1)) j (l j + 1)) l₀ *
        (α j (l j) * U (Function.update l i (l i + 1)) l₀ -
          α i (l i) * U (Function.update l j (l j + 1)) l₀) =
        U l l₀ * (α i (l i) * U (Function.update l i (l i + 1)) l₀ -
          α j (l j) * U (Function.update l j (l j + 1)) l₀) := by
      rw [eq_div_iff hden] at heq; field_simp at heq; linear_combination heq
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [laxMatI, Function.update_of_ne hij.symm, Function.update_of_ne hij, hcomm,
        hsi, hsj, altLambda_add_one, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · field_simp
    · field_simp; linear_combination μ *
        U (Function.update (Function.update l i (l i + 1)) j (l j + 1)) l₀ * hpoly
    · field_simp; linear_combination μ * hpoly
    · field_simp

/-- Zero-curvature compatibility $M_0(T_k) M_k = M_k(T_0) M_0$ for all $\mu$ holds if and only
if the $(0, k)$ Boll $D_4$ ($H^6$) lattice equation holds. -/
theorem lax_compatibility_0k {n : ℕ} (α : Fin n → ℤ → K) (κ : ℤ → K) (lam₀ : K)
    (U : (Fin n → ℤ) → ℤ → K) (l : Fin n → ℤ) (l₀ : ℤ) (k : Fin n)
    (hlam : lam₀ ≠ 0) (hαk : α k (l k) ≠ 0)
    (hu : U l l₀ ≠ 0) (hu0 : U l (l₀ + 1) ≠ 0) (huk : U (Function.update l k (l k + 1)) l₀ ≠ 0) :
    (∀ μ : K, laxMat0 κ lam₀ μ U (Function.update l k (l k + 1)) l₀ * laxMatI α lam₀ μ U k l l₀ =
        laxMatI α lam₀ μ U k l (l₀ + 1) * laxMat0 κ lam₀ μ U l l₀) ↔
      U (Function.update l k (l k + 1)) (l₀ + 1) / U l l₀ +
        altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 *
          (U l (l₀ + 1) / U (Function.update l k (l k + 1)) l₀) +
        α k (l k) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m) = 0 := by
  have hsk : l₀ + ∑ m, Function.update l k (l k + 1) m = (l₀ + ∑ m, l m) + 1 := by
    rw [sum_update_add_one]; ring
  have hs0 : l₀ + 1 + ∑ m, l m = (l₀ + ∑ m, l m) + 1 := by ring
  have hlam' : altLambda lam₀ (l₀ + ∑ m, l m) ≠ 0 := altLambda_ne_zero hlam _
  constructor
  · intro hmat; have h10 := congr_fun₂ (hmat 1) 1 0
    simp only [laxMat0, laxMatI, hsk, hs0, altLambda_add_one, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    field_simp at h10 ⊢; linear_combination h10
  · intro heq μ
    have hpoly : U (Function.update l k (l k + 1)) (l₀ + 1) * U (Function.update l k (l k + 1)) l₀ +
        altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * U l (l₀ + 1) * U l l₀ + α k (l k) * κ l₀ *
          altLambda lam₀ (l₀ + ∑ m, l m) * U l l₀ * U (Function.update l k (l k + 1)) l₀ = 0 := by
      field_simp at heq; linear_combination heq
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [laxMat0, laxMatI, hsk, hs0, altLambda_add_one, Fin.zero_eta, Fin.mk_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · field_simp
    · field_simp; linear_combination μ * U (Function.update l k (l k + 1)) (l₀ + 1) * hpoly
    · field_simp; linear_combination μ * hpoly
    · field_simp; ring

/-- Global equivalence between zero-curvature Lax compatibility and `NLSystemEqs`. -/
theorem lax_compatibility_iff {n : ℕ} (α : Fin n → ℤ → K) (κ : ℤ → K) (lam₀ : K)
    (U : (Fin n → ℤ) → ℤ → K) (hlam : lam₀ ≠ 0) (hα : ∀ i m, α i m ≠ 0) (hU : ∀ l l₀, U l l₀ ≠ 0)
    (hden : ∀ l l₀ (i j : Fin n), i < j → α j (l j) * U (Function.update l i (l i + 1)) l₀ -
      α i (l i) * U (Function.update l j (l j + 1)) l₀ ≠ 0) :
    ((∀ l l₀ (i j : Fin n), i < j → ∀ μ : K,
        laxMatI α lam₀ μ U j (Function.update l i (l i + 1)) l₀ * laxMatI α lam₀ μ U i l l₀ =
          laxMatI α lam₀ μ U i (Function.update l j (l j + 1)) l₀ * laxMatI α lam₀ μ U j l l₀) ∧
     (∀ l l₀ (k : Fin n) (μ : K),
        laxMat0 κ lam₀ μ U (Function.update l k (l k + 1)) l₀ * laxMatI α lam₀ μ U k l l₀ =
          laxMatI α lam₀ μ U k l (l₀ + 1) * laxMat0 κ lam₀ μ U l l₀)) ↔
      NLSystemEqs n U α κ lam₀ := by
  rw [nlSystemEqs_iff]
  exact ⟨fun ⟨hij, h0k⟩ ↦
      ⟨fun l l₀ i j hlt ↦ (lax_compatibility_ij α lam₀ U l l₀ (ne_of_lt hlt) hlam
          (hα i _) (hα j _) (hU _ _) (hU _ _) (hU _ _) (hden l l₀ i j hlt)).mp (hij l l₀ i j hlt),
        fun l l₀ k ↦ (lax_compatibility_0k α κ lam₀ U l l₀ k hlam (hα k _)
          (hU _ _) (hU _ _) (hU _ _)).mp (h0k l l₀ k)⟩,
    fun ⟨hij, h0k⟩ ↦
      ⟨fun l l₀ i j hlt ↦ (lax_compatibility_ij α lam₀ U l l₀ (ne_of_lt hlt) hlam
          (hα i _) (hα j _) (hU _ _) (hU _ _) (hU _ _) (hden l l₀ i j hlt)).mpr (hij l l₀ i j hlt),
        fun l l₀ k ↦ (lax_compatibility_0k α κ lam₀ U l l₀ k hlam (hα k _)
          (hU _ _) (hU _ _) (hU _ _)).mpr (h0k l l₀ k)⟩⟩

/-- Shift operator $T_0$ on `LaxState K n` advancing direction $l_0 \mapsto l_0 + 1$. -/
def shiftOpT0 {n : ℕ} (s : LaxState K n) : LaxState K n where
  α := s.α; κ := fun l ↦ s.κ (l + 1); lam₀ := s.lam₀⁻¹; μ := s.μ; U := fun l l₀ ↦ s.U l (l₀ + 1)

/-- Shift operator $T_i$ on `LaxState K n` advancing spatial direction $l_i \mapsto l_i + 1$. -/
def shiftOpTI {n : ℕ} (i : Fin n) (s : LaxState K n) : LaxState K n where
  α := Function.update s.α i (fun l ↦ s.α i (l + 1)); κ := s.κ; lam₀ := s.lam₀⁻¹; μ := s.μ
  U := fun l l₀ ↦ s.U (Function.update l i (l i + 1)) l₀

/-- Spectral shift operator $T_x = T_1 T_2 \cdots T_n T_0^L$ on `LaxState K n`. -/
def shiftOpTx {n : ℕ} (L : ℕ) (s : LaxState K n) : LaxState K n where
  α := fun i l ↦ s.α i (l + 1); κ := fun l ↦ s.κ (l + L)
  lam₀ := if Even (n + L) then s.lam₀ else s.lam₀⁻¹; μ := s.μ
  U := fun l l₀ ↦ s.U (fun i ↦ l i + 1) (l₀ + L)

/-- Spectral parameter $x = \mu / \prod_{k=1}^n \alpha^{(k)}(0)^{1/n}$ from $n$-th roots `αRoot`. -/
def spectralX {n : ℕ} (μ : K) (αRoot : Fin n → ℤ → K) : K := μ / ∏ k : Fin n, αRoot k 0

/-- Shifting `αRoot` by $T_x$ scales the spectral parameter by $T_x(x) = q x$. -/
theorem Tx_spectral_shift {n : ℕ} (μ q qRoot : K) (αRoot : Fin n → ℤ → K)
    (hqRoot : qRoot ≠ 0) (hqpow : qRoot ^ n = q)
    (hα0 : ∀ k, αRoot k 0 ≠ 0) (hshift : ∀ k, αRoot k 1 = qRoot⁻¹ * αRoot k 0) :
    spectralX μ (fun k l ↦ αRoot k (l + 1)) = q * spectralX μ αRoot := by
  simp only [spectralX, zero_add]
  have hprod : (∏ k : Fin n, αRoot k 1) = q⁻¹ * ∏ k : Fin n, αRoot k 0 := by
    simp only [hshift, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, hqpow]
  have hP0 : (∏ k : Fin n, αRoot k 0) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hα0 k
  have hq : q ≠ 0 := hqpow ▸ pow_ne_zero n hqRoot
  rw [hprod]; field_simp

/-- Under `NLPairCond n L` and parameter quasi-periodicity, $T_x$ fixes `U`, fixes `lam₀`, and
leaves every product `α_i(l_i) * κ(l_0)` invariant. -/
theorem Tx_invariance_pair {n : ℕ} (L : ℕ) (s : LaxState K n) (q : K) (hq : q ≠ 0)
    (hPair : NLPairCond n L s.U s.α s.κ s.lam₀) (hα : ∀ i l, s.α i (l + 1) = q⁻¹ * s.α i l)
    (hκ : ∀ l₀, s.κ (l₀ + L) = q * s.κ l₀) (hlam : ¬ Even (n + L) → s.lam₀ = 1) :
    (shiftOpTx L s).U = s.U ∧ (shiftOpTx L s).lam₀ = s.lam₀ ∧
    ∀ i l l₀, (shiftOpTx L s).α i l * (shiftOpTx L s).κ l₀ = s.α i l * s.κ l₀ := by
  refine ⟨funext₂ hPair.2, ?_, fun i l l₀ ↦ by simp only [shiftOpTx, hα, hκ]; field_simp⟩
  simp only [shiftOpTx]; split_ifs with hev
  · rfl
  · rw [hlam hev, inv_one]

/-- Spatial lattice coordinate after shifting the first `k` coordinates by $+1$. -/
def txSpatialPoint {n : ℕ} (l : Fin n → ℤ) (k : ℕ) : Fin n → ℤ :=
  fun j ↦ if j.1 < k then l j + 1 else l j

/-- Ordered monodromy matrix transforming $\phi(l, l_0)$ to $T_x(\phi)(l, l_0)$ along
$i = 1, \dots, n$ followed by $L$ steps in direction $0$. -/
def txMonodromyMatrix {n : ℕ} (L : ℕ) (α : Fin n → ℤ → K) (κ : ℤ → K) (lam₀ μ : K)
    (U : (Fin n → ℤ) → ℤ → K) (l : Fin n → ℤ) (l₀ : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  ((List.ofFn fun r : Fin L ↦
      laxMat0 κ lam₀ μ U (fun j ↦ l j + 1) (l₀ + (L - 1 - r.1 : ℕ))).prod) *
  ((List.ofFn fun i : Fin n ↦ let idx : Fin n := ⟨n - 1 - i.1, by omega⟩
      laxMatI α lam₀ μ U idx (txSpatialPoint l idx.1) l₀).prod)

/-- Factorization of `txMonodromyMatrix` in $x = \mu / \prod_m r_m(0)$ into $L$ matrices of form
$\begin{pmatrix} a_0 x & b_0 \\ c_0 & 0 \end{pmatrix}$ and $n$ matrices of form
$\begin{pmatrix} a_i x & b_i \\ c_i & -a_i x \end{pmatrix}$ with $x$-independent entries. -/
theorem Tx_lax_matrix_structure {n : ℕ} (L : ℕ) (α αRoot : Fin n → ℤ → K)
    (κ : ℤ → K) (lam₀ : K) (U : (Fin n → ℤ) → ℤ → K) (l : Fin n → ℤ) (l₀ : ℤ) :
    let P := ∏ m : Fin n, αRoot m 0
    ∃ (a0 b0 c0 : Fin L → K) (ai bi ci : Fin n → K), ∀ x : K,
      txMonodromyMatrix L α κ lam₀ (x * P) U l l₀ =
        ((List.ofFn fun r : Fin L ↦ Matrix.of ![![a0 r * x, b0 r], ![c0 r, 0]]).prod) *
        ((List.ofFn fun i : Fin n ↦
            Matrix.of ![![ai i * x, bi i], ![ci i, -(ai i * x)]]).prod) := by
  intro P
  let idxOf (i : Fin n) : Fin n := ⟨n - 1 - i.1, by omega⟩
  let ptOf (i : Fin n) : Fin n → ℤ := txSpatialPoint l (idxOf i).1
  let l1 : Fin n → ℤ := fun j ↦ l j + 1
  refine ⟨fun r ↦ -(P * κ (l₀ + (L - 1 - r.1 : ℕ)) * U l1 (l₀ + (L - 1 - r.1 : ℕ) + 1) /
        U l1 (l₀ + (L - 1 - r.1 : ℕ))),
    fun r ↦ -(altLambda lam₀ ((l₀ + (L - 1 - r.1 : ℕ)) + ∑ m, l1 m) ^ 2 *
        U l1 (l₀ + (L - 1 - r.1 : ℕ) + 1) ^ 2),
    fun r ↦ 1 / (altLambda lam₀ ((l₀ + (L - 1 - r.1 : ℕ)) + ∑ m, l1 m) ^ 2 *
        U l1 (l₀ + (L - 1 - r.1 : ℕ)) ^ 2),
    fun i ↦ P * U (Function.update (ptOf i) (idxOf i) (ptOf i (idxOf i) + 1)) l₀ /
        (α (idxOf i) (ptOf i (idxOf i)) * U (ptOf i) l₀),
    fun i ↦ -(U (Function.update (ptOf i) (idxOf i) (ptOf i (idxOf i) + 1)) l₀ ^ 2) /
        altLambda lam₀ (l₀ + ∑ m, ptOf i m),
    fun i ↦ altLambda lam₀ (l₀ + ∑ m, ptOf i m) / U (ptOf i) l₀ ^ 2, fun x ↦ ?_⟩
  simp only [txMonodromyMatrix]; congr 1
  · congr 2; funext r; ext u v
    fin_cases u <;> fin_cases v <;>
      simp only [laxMat0, l1, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · congr 2; funext i; ext u v
    fin_cases u <;> fin_cases v <;>
      simp only [laxMatI, idxOf, ptOf, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

end LaxAndSpectralShift

section OneLPairReductions

private lemma quasi_periodic_zpow {K : Type*} [Field K] {L : ℤ} {p : K} {κ : ℤ → K}
    (hp : p ≠ 0) (hκ : ∀ m : ℤ, κ (m + L) = p * κ m) (l n : ℤ) : κ (l + L * n) = p ^ n * κ l := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show l + L * ((i : ℤ) + 1) = (l + L * (i : ℤ)) + L from by ring, hκ, ih,
      zpow_add_one₀ hp]; ring
  | pred i ih =>
    have hstep := hκ (l + L * (-(i : ℤ) - 1))
    rw [show (l + L * (-(i : ℤ) - 1)) + L = l + L * (-(i : ℤ)) from by ring, ih] at hstep
    calc κ (l + L * (-(i : ℤ) - 1)) = p⁻¹ * (p * κ (l + L * (-(i : ℤ) - 1))) := by field_simp
      _ = p ^ (-(i : ℤ) - 1) * κ l := by rw [← hstep, zpow_sub_one₀ hp]; ring
private lemma prod_Icc_one_eq_range {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∏ k ∈ Finset.Icc 1 m, f k) = ∏ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp), Finset.prod_range_succ, ih, mul_comm]
private lemma prod_range_pair {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∏ k ∈ Finset.range m, (f (2 * k) * f (2 * k + 1))) = ∏ j ∈ Finset.range (2 * m), f j := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 from by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
private lemma altLambda_add_two_mul {K : Type*} [Field K] (lam₀ : K) (l : ℤ) (n : ℕ) :
    altLambda lam₀ (l + 2 * (n : ℤ)) = altLambda lam₀ l := by
  have h : Even (l + 2 * (n : ℤ)) ↔ Even l := by simp [Int.even_add]
  simp [altLambda_def, h]
private lemma altLambda_pow_base {K : Type*} [Field K] (lam₀ : K) (m : ℕ) (l : ℤ) :
    altLambda (lam₀ ^ m) l = altLambda lam₀ l ^ m := by
  by_cases hl : Even l <;> simp [altLambda_def, hl, inv_pow]

/-- Reduction of the even $(1, 2h)$-pair via $U(l_1, l_0) = U_1(l_0 - 2 h l_1)$ to the 1D
difference equation `U₁(l + 2h + 1)/U₁(l) + U₁(l + 1)/U₁(l + 2h) + p α₀ κ(l) = 0`. -/
theorem oneLPairCond_even_iff_1d {K : Type*} [Field K] {h : ℕ} {p α₀ : K} {α₁ κ U₁ : ℤ → K}
    (hp : p ≠ 0) (hα : ∀ l₁, α₁ l₁ = p ^ (-l₁) * α₀) (hκ : ∀ l₀, κ (l₀ + 2 * (h : ℤ)) = p * κ l₀) :
    OneLPairCond (2 * h) (fun l₁ l₀ ↦ U₁ (l₀ - 2 * (h : ℤ) * l₁)) α₁ κ 1 ↔
      ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 1) / U₁ l + U₁ (l + 1) / U₁ (l + 2 * (h : ℤ)) +
        p * α₀ * κ l = 0 := by
  rw [oneLPairCond_iff]
  have hparam : ∀ l₁ l : ℤ, α₁ l₁ * κ (l + 2 * (h : ℤ) * (l₁ + 1)) = p * α₀ * κ l := fun l₁ l ↦ by
    rw [hα l₁, quasi_periodic_zpow hp hκ l (l₁ + 1), show p ^ (-l₁) * α₀ * (p ^ (l₁ + 1) * κ l) =
      (p ^ (-l₁) * p ^ (l₁ + 1)) * α₀ * κ l from by ring, ← zpow_add₀ hp,
      show -l₁ + (l₁ + 1) = 1 from by ring, zpow_one]
  constructor
  · rintro ⟨hD4, _⟩ l
    have h0 := hD4 0 (l + 2 * (h : ℤ)); have hp0 := hparam 0 l
    simp only [altLambda_one, one_pow, one_mul, mul_one, zero_add, mul_zero, sub_zero] at h0 hp0
    rw [show l + 2 * (h : ℤ) + 1 - 2 * (h : ℤ) = l + 1 from by ring,
      show l + 2 * (h : ℤ) - 2 * (h : ℤ) = l from by ring, hp0] at h0; linear_combination h0
  · intro h1d; refine ⟨fun l₁ l₀ ↦ ?_, fun l₁ l₀ ↦ by push_cast; congr 1; ring⟩
    let l := l₀ - 2 * (h : ℤ) * (l₁ + 1)
    have hl₀ : κ l₀ = κ (l + 2 * (h : ℤ) * (l₁ + 1)) := congr_arg κ (by dsimp only [l]; ring)
    simp only [altLambda_one, one_pow, one_mul, mul_one]
    rw [show l₀ + 1 - 2 * (h : ℤ) * (l₁ + 1) = l + 1 from by dsimp only [l]; ring,
      show l₀ - 2 * (h : ℤ) * l₁ = l + 2 * (h : ℤ) from by dsimp only [l]; ring,
      show l₀ + 1 - 2 * (h : ℤ) * l₁ = l + 2 * (h : ℤ) + 1 from by dsimp only [l]; ring,
      hl₀, hparam l₁ l]; linear_combination h1d l

/-- Ratio variable $x_l = U_1(l + 1) / U_1(l)$ for the even $(1, 2h)$-pair reduction. -/
def evenX {K : Type*} [Field K] (U₁ : ℤ → K) (l : ℤ) : K := U₁ (l + 1) / U₁ l

/-- Dependent variable $y_l = p \alpha_0 \kappa(l) \prod_{k=1}^{2h-1} x_{l+k}$ for the even
$(1, 2h)$-pair reduction. -/
def evenY {K : Type*} [Field K] (p α₀ : K) (κ U₁ : ℤ → K) (h : ℕ) (l : ℤ) : K :=
  p * α₀ * κ l * ∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)

/-- Time parameter $t_l = -p^{4h+1} \alpha_0^{4h} \prod_{k=0}^{2h-1} \kappa(l + k)^2$ for the
even $(1, 2h)$-pair $q$-O$\Delta$E. -/
def evenT {K : Type*} [Field K] (p α₀ : K) (κ : ℤ → K) (h : ℕ) (l : ℤ) : K :=
  -(p ^ (4 * h + 1) * α₀ ^ (4 * h) * ∏ k ∈ Finset.range (2 * h), κ (l + k) ^ 2)

private lemma prod_evenX_range {K : Type*} [Field K] (U₁ : ℤ → K) (hU : ∀ m, U₁ m ≠ 0)
    (l : ℤ) (n : ℕ) : (∏ k ∈ Finset.range n, evenX U₁ (l + k)) = U₁ (l + n) / U₁ l := by
  induction n with
  | zero => simp [hU l]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, evenX]
    have hm1 := hU (l + m); have hm0 := hU l
    rw [show l + ↑(m + 1) = l + (m : ℤ) + 1 from by push_cast; ring]; field_simp

/-- Ratio equation $x_{l+2h} x_l = -P^{-1}(P^{-1} + p \alpha_0 \kappa(l))$ where
$P = \prod_{k=1}^{2h-1} x_{l+k}$ for the even $(1, 2h)$-pair ($h \ge 1$). -/
theorem evenPair_x_eq {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {p α₀ : K} {κ U₁ : ℤ → K}
    (hU : ∀ m, U₁ m ≠ 0) (h1d : ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 1) / U₁ l +
      U₁ (l + 1) / U₁ (l + 2 * (h : ℤ)) + p * α₀ * κ l = 0) (l : ℤ) :
    evenX U₁ (l + 2 * (h : ℤ)) * evenX U₁ l =
      -(1 / ∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)) *
        ((1 / ∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)) + p * α₀ * κ l) := by
  have hprod : (∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)) =
      U₁ (l + 2 * (h : ℤ)) / U₁ (l + 1) := by
    rw [prod_Icc_one_eq_range, show (∏ j ∈ Finset.range (2 * h - 1), evenX U₁ (l + ↑(j + 1))) =
      ∏ j ∈ Finset.range (2 * h - 1), evenX U₁ ((l + 1) + j) from
        Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring,
      prod_evenX_range U₁ hU (l + 1) (2 * h - 1)]; congr 2; omega
  rw [hprod, evenX, evenX]
  have h0 := h1d l; have hu0 := hU l; have hu1 := hU (l + 1); have hu2h := hU (l + 2 * (h : ℤ))
  field_simp at h0 ⊢; linear_combination h0

/-- Intermediate identity $x_{l+2h} x_l = -p^2 \alpha_0^2 \kappa(l)^2 (y_l + 1) / y_l^2$ for the
even $(1, 2h)$-pair ($h \ge 1$). -/
theorem evenPair_x_mul_x_eq {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {p α₀ : K} {κ U₁ : ℤ → K}
    (hp : p ≠ 0) (hα₀ : α₀ ≠ 0) (hκ : ∀ m, κ m ≠ 0) (hU : ∀ m, U₁ m ≠ 0)
    (h1d : ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 1) / U₁ l + U₁ (l + 1) / U₁ (l + 2 * (h : ℤ)) +
      p * α₀ * κ l = 0) (l : ℤ) :
    evenX U₁ (l + 2 * (h : ℤ)) * evenX U₁ l =
      -(p ^ 2 * α₀ ^ 2 * κ l ^ 2) * (evenY p α₀ κ U₁ h l + 1) / evenY p α₀ κ U₁ h l ^ 2 := by
  rw [evenPair_x_eq hh hU h1d l, evenY]
  set P := ∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ div_ne_zero (hU _) (hU _)
  have hkl := hκ l; field_simp; ring

/-- Higher-order Painlev\'e-type $q$-O$\Delta$E
$y_{l+2h} y_l = t_l \prod_{k=1}^{2h-1} \frac{y_{l+k} + 1}{y_{l+k}^2}$ from the $(1, 2h)$-pair. -/
theorem evenPair_y_eq {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {p α₀ : K} {κ U₁ : ℤ → K}
    (hp : p ≠ 0) (hα₀ : α₀ ≠ 0) (hκ0 : ∀ m, κ m ≠ 0)
    (hκ : ∀ l₀, κ (l₀ + 2 * (h : ℤ)) = p * κ l₀) (hU : ∀ m, U₁ m ≠ 0)
    (h1d : ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 1) / U₁ l + U₁ (l + 1) / U₁ (l + 2 * (h : ℤ)) +
      p * α₀ * κ l = 0) (l : ℤ) :
    evenY p α₀ κ U₁ h (l + 2 * (h : ℤ)) * evenY p α₀ κ U₁ h l =
      evenT p α₀ κ h l * ∏ k ∈ Finset.Icc 1 (2 * h - 1),
        (evenY p α₀ κ U₁ h (l + k) + 1) / evenY p α₀ κ U₁ h (l + k) ^ 2 := by
  let R (k : ℕ) : K := (evenY p α₀ κ U₁ h (l + k) + 1) / evenY p α₀ κ U₁ h (l + k) ^ 2
  have hpair : (∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + 2 * (h : ℤ) + k)) *
      (∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)) =
      ∏ k ∈ Finset.Icc 1 (2 * h - 1), ((-1 : K) * p ^ 2 * α₀ ^ 2 * κ (l + k) ^ 2 * R k) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show l + 2 * (h : ℤ) + (k : ℤ) = (l + k) + 2 * (h : ℤ) from by ring,
      evenPair_x_mul_x_eq hh hp hα₀ hκ0 hU h1d (l + k)]; dsimp only [R]; ring
  have hcard : (Finset.Icc 1 (2 * h - 1)).card = 2 * h - 1 := by simp
  have hsign : (-1 : K) ^ (2 * h - 1) = -1 := by
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 from by omega, pow_add, pow_one, pow_mul]; norm_num
  have hκprod : κ l ^ 2 * (∏ k ∈ Finset.Icc 1 (2 * h - 1), κ (l + k) ^ 2) =
      ∏ k ∈ Finset.range (2 * h), κ (l + k) ^ 2 := by
    rw [prod_Icc_one_eq_range]; obtain ⟨m, hm⟩ : ∃ m, 2 * h = m + 1 := ⟨2 * h - 1, by omega⟩
    rw [show 2 * h - 1 = m from by omega, hm, Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]; rw [mul_comm]
  have hp_exp : p ^ 3 * p ^ (2 * (2 * h - 1)) = p ^ (4 * h + 1) := by rw [← pow_add]; congr 1; omega
  have hα_exp : α₀ ^ 2 * α₀ ^ (2 * (2 * h - 1)) = α₀ ^ (4 * h) := by rw [← pow_add]; congr 1; omega
  change _ = evenT p α₀ κ h l * ∏ k ∈ Finset.Icc 1 (2 * h - 1), R k
  rw [evenY, evenY, hκ l, show p * α₀ * (p * κ l) *
      (∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + 2 * (h : ℤ) + k)) *
      (p * α₀ * κ l * ∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)) =
    p ^ 3 * α₀ ^ 2 * κ l ^ 2 * ((∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + 2 * (h : ℤ) + k)) *
      ∏ k ∈ Finset.Icc 1 (2 * h - 1), evenX U₁ (l + k)) from by ring, hpair]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hsign, ← pow_mul, ← pow_mul, evenT, ← hκprod, ← hp_exp, ← hα_exp]; ring

/-- Multiplicative time evolution $t_l = q^l t_0$ with $q = p^2$ for `evenT` ($h \ge 1$). -/
theorem evenPair_t_shift {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {p α₀ : K} {κ : ℤ → K}
    (hp : p ≠ 0) (hκ : ∀ l₀, κ (l₀ + 2 * (h : ℤ)) = p * κ l₀) (l : ℤ) :
    evenT p α₀ κ h l = (p ^ 2) ^ l * evenT p α₀ κ h 0 := by
  have hstep : ∀ m : ℤ, evenT p α₀ κ h (m + 1) = p ^ 2 * evenT p α₀ κ h m := fun m ↦ by
    obtain ⟨n, hn⟩ : ∃ n, 2 * h = n + 1 := ⟨2 * h - 1, by omega⟩
    simp only [evenT, hn]; rw [Finset.prod_range_succ, Finset.prod_range_succ', Nat.cast_zero,
      add_zero, show (∏ k ∈ Finset.range n, κ (m + 1 + (k : ℤ)) ^ 2) =
        ∏ k ∈ Finset.range n, κ (m + ↑(k + 1)) ^ 2 from
      Finset.prod_congr rfl fun k _ ↦ by congr 2; push_cast; ring,
      show m + 1 + (n : ℤ) = m + 2 * (h : ℤ) from by omega, hκ m]; ring
  simpa using quasi_periodic_zpow (L := 1) (pow_ne_zero 2 hp) hstep 0 l

/-- Nonvanishing counterexamples over $\mathbb{C}$ for $h = 1$ (`OneLPairCond 2`):
(1) a global all-$\mathbb{Z}$ solution (`p = 1, α₁ ≡ 1, κ ≡ -2, U₁ ≡ 1`) with all parameters and
variables nonzero where `evenPair_y_eq` holds (`t_0 = -16`, `y_2 y_0 = 4`) while both unadjusted
source prefactors evaluate to `+16` and give `-4 ≠ 4`; and
(2) for `p = 2, q = 4, α₀ = 1, κ ≡ 1`, `evenT = -32` vs source values `128` and `16384`. -/
theorem evenPair_source_formula_counterexample :
    (∃ (p q α₀ : ℂ) (α₁ κ U₁ : ℤ → ℂ),
      p ≠ 0 ∧ q = p ^ 2 ∧ α₀ ≠ 0 ∧ (∀ l₁, α₁ l₁ ≠ 0 ∧ α₁ l₁ / α₁ (l₁ + 1) = p) ∧
      (∀ l₀, κ l₀ ≠ 0 ∧ κ (l₀ + 2) / κ l₀ = p) ∧
      (∀ l, U₁ l ≠ 0 ∧ evenX U₁ l ≠ 0 ∧ evenY p α₀ κ U₁ 1 l ≠ 0 ∧ evenY p α₀ κ U₁ 1 l + 1 ≠ 0) ∧
      OneLPairCond 2 (fun l₁ l₀ ↦ U₁ (l₀ - 2 * l₁)) α₁ κ 1 ∧
      (∀ l, evenY p α₀ κ U₁ 1 (l + 2) * evenY p α₀ κ U₁ 1 l ≠
          p ^ 7 * α₀ ^ 6 * (∏ k ∈ Finset.range 2, κ (l + k) ^ 2) *
            ((evenY p α₀ κ U₁ 1 (l + 1) + 1) / evenY p α₀ κ U₁ 1 (l + 1) ^ 2) ∧
        evenY p α₀ κ U₁ 1 (l + 2) * evenY p α₀ κ U₁ 1 l ≠
          q ^ 7 * α₀ ^ 6 * (∏ k ∈ Finset.range 2, κ (l + k) ^ 2) *
            ((evenY p α₀ κ U₁ 1 (l + 1) + 1) / evenY p α₀ κ U₁ 1 (l + 1) ^ 2))) ∧
    (evenT (2 : ℂ) 1 (fun _ ↦ 1) 1 0 = -32 ∧
      (2 : ℂ) ^ 7 * (1 : ℂ) ^ 6 * (∏ _k ∈ Finset.range 2, (1 : ℂ) ^ 2) = 128 ∧
      ((2 : ℂ) ^ 2) ^ 7 * (1 : ℂ) ^ 6 * (∏ _k ∈ Finset.range 2, (1 : ℂ) ^ 2) = 16384) := by
  have hIcc : Finset.Icc 1 (2 * 1 - 1) = {1} := rfl
  refine ⟨⟨1, 1, 1, fun _ ↦ 1, fun _ ↦ -2, fun _ ↦ 1, one_ne_zero, by norm_num, one_ne_zero,
    fun _ ↦ ⟨one_ne_zero, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ?_,
    ?_, fun _ ↦ ?_⟩, ?_⟩
  · simp only [evenX, evenY, hIcc, Finset.prod_singleton]; norm_num
  · rw [oneLPairCond_iff]; exact ⟨fun _ _ ↦ by simp only [altLambda_one]; norm_num, fun _ _ ↦ rfl⟩
  · simp only [evenY, hIcc, Finset.prod_singleton, evenX, Finset.prod_range_succ,
      Finset.prod_range_zero]; exact ⟨by norm_num, by norm_num⟩
  · simp only [evenT, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Reduction of the odd $(1, 2h + 1)$-pair via $U(l_1, l_0) = U_1(l_0 - (2h + 1) l_1)$ to
`U₁(l + 2h + 2)/U₁(l) + λ(l)^4 U₁(l + 1)/U₁(l + 2h + 1) + q α₀ κ(l) λ(l)^3 = 0`. -/
theorem oneLPairCond_odd_iff_1d {K : Type*} [Field K] {h : ℕ} {q α₀ lam₀ : K} {α₁ κ U₁ : ℤ → K}
    (hq : q ≠ 0) (hlam : lam₀ ≠ 0) (hα : ∀ l₁, α₁ l₁ = q ^ (-l₁) * α₀)
    (hκ : ∀ l₀, κ (l₀ + (2 * (h : ℤ) + 1)) = q * κ l₀) :
    OneLPairCond (2 * h + 1) (fun l₁ l₀ ↦ U₁ (l₀ - (2 * (h : ℤ) + 1) * l₁)) α₁ κ lam₀ ↔
      ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 2) / U₁ l +
        altLambda lam₀ l ^ 4 * (U₁ (l + 1) / U₁ (l + 2 * (h : ℤ) + 1)) +
        q * α₀ * κ l * altLambda lam₀ l ^ 3 = 0 := by
  rw [oneLPairCond_iff]
  have hparam : ∀ l₁ l : ℤ, α₁ l₁ * κ (l + (2 * (h : ℤ) + 1) * (l₁ + 1)) = q * α₀ * κ l :=
    fun l₁ l ↦ by
      rw [hα l₁, quasi_periodic_zpow hq hκ l (l₁ + 1), show q ^ (-l₁) * α₀ * (q ^ (l₁ + 1) * κ l) =
        (q ^ (-l₁) * q ^ (l₁ + 1)) * α₀ * κ l from by ring, ← zpow_add₀ hq,
        show -l₁ + (l₁ + 1) = 1 from by ring, zpow_one]
  have hpar_lam : ∀ l₁ l : ℤ,
      altLambda lam₀ ((l + (2 * (h : ℤ) + 1) * (l₁ + 1)) + l₁) = (altLambda lam₀ l)⁻¹ :=
    fun l₁ l ↦ by
      rw [show (l + (2 * (h : ℤ) + 1) * (l₁ + 1)) + l₁ =
        (l + 1) + 2 * ((h : ℤ) * (l₁ + 1) + l₁) from by ring]
      have hev : Even ((l + 1) + 2 * ((h : ℤ) * (l₁ + 1) + l₁)) ↔ Even (l + 1) := by
        simp [Int.even_add]
      rw [show altLambda lam₀ ((l + 1) + 2 * ((h : ℤ) * (l₁ + 1) + l₁)) = altLambda lam₀ (l + 1)
        from by simp [altLambda_def, hev], altLambda_add_one]
  constructor
  · rintro ⟨hD4, _⟩ l
    have h0 := hD4 0 (l + (2 * (h : ℤ) + 1)); have hp0 := hparam 0 l; have hl0 := hpar_lam 0 l
    simp only [zero_add, add_zero, mul_zero, sub_zero, mul_one] at h0 hp0 hl0
    rw [show l + (2 * (h : ℤ) + 1) + 1 - (2 * (h : ℤ) + 1) = l + 1 from by ring,
      show l + (2 * (h : ℤ) + 1) - (2 * (h : ℤ) + 1) = l from by ring,
      show l + (2 * (h : ℤ) + 1) + 1 = l + 2 * (h : ℤ) + 2 from by ring,
      hl0, hp0, show l + (2 * (h : ℤ) + 1) = l + 2 * (h : ℤ) + 1 from by ring] at h0
    have hlam_l := altLambda_ne_zero hlam l
    have hmul := congr_arg (fun z ↦ altLambda lam₀ l ^ 4 * z) h0
    field_simp at hmul ⊢; linear_combination hmul
  · intro h1d; refine ⟨fun l₁ l₀ ↦ ?_, fun l₁ l₀ ↦ by push_cast; congr 1; ring⟩
    let l := l₀ - (2 * (h : ℤ) + 1) * (l₁ + 1)
    have hl₀ : l₀ = l + (2 * (h : ℤ) + 1) * (l₁ + 1) := by dsimp only [l]; ring
    have h0 := h1d l; have hlam_l := altLambda_ne_zero hlam l
    have hl₀_lam : altLambda lam₀ (l₀ + l₁) = (altLambda lam₀ l)⁻¹ := hl₀ ▸ hpar_lam l₁ l
    rw [show l₀ + 1 - (2 * (h : ℤ) + 1) * (l₁ + 1) = l + 1 from by dsimp only [l]; ring,
      show l₀ - (2 * (h : ℤ) + 1) * l₁ = l + 2 * (h : ℤ) + 1 from by dsimp only [l]; ring,
      show l₀ + 1 - (2 * (h : ℤ) + 1) * l₁ = l + 2 * (h : ℤ) + 2 from by dsimp only [l]; ring,
      hl₀_lam, congr_arg κ hl₀, hparam l₁ l]
    have hmul : altLambda lam₀ l ^ 4 * (U₁ (l + 1) / U₁ (l + 2 * (h : ℤ) + 1) +
        (altLambda lam₀ l)⁻¹ ^ 4 * (U₁ (l + 2 * (h : ℤ) + 2) / U₁ l) +
        q * α₀ * κ l * (altLambda lam₀ l)⁻¹) = 0 := by rw [← h0]; field_simp; ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hlam_l)

/-- Two-step ratio variable $x_l = U_1(l + 2) / U_1(l)$ for the $(1, 2h + 1)$-pair reduction. -/
def oddX {K : Type*} [Field K] (U₁ : ℤ → K) (l : ℤ) : K := U₁ (l + 2) / U₁ l

/-- Dependent variable $y_l = q \alpha_0 \kappa(l - 1) \lambda(l) \prod_{k=0}^{h-1} x_{l+2k}$ for
the odd $(1, 2h + 1)$-pair reduction. -/
def oddY {K : Type*} [Field K] (q α₀ : K) (κ : ℤ → K) (lam₀ : K) (U₁ : ℤ → K)
    (h : ℕ) (l : ℤ) : K :=
  q * α₀ * κ (l - 1) * altLambda lam₀ l * ∏ k ∈ Finset.range h, oddX U₁ (l + 2 * k)

/-- Parameter $c = \lambda_0^{4h + 1}$ in the odd $(1, 2h + 1)$-pair $q$-O$\Delta$E. -/
def oddC {K : Type*} [Field K] (lam₀ : K) (h : ℕ) : K := lam₀ ^ (4 * h + 1)

/-- Time parameter $t_l = (-1)^h q^{2h} \alpha_0^{2h+1} \prod_{k=0}^{2h} \kappa(l + k)$ for the
odd $(1, 2h + 1)$-pair $q$-O$\Delta$E. -/
def oddT {K : Type*} [Field K] (q α₀ : K) (κ : ℤ → K) (h : ℕ) (l : ℤ) : K :=
  (-1) ^ h * q ^ (2 * h) * α₀ ^ (2 * h + 1) * ∏ k ∈ Finset.range (2 * h + 1), κ (l + k)

private lemma prod_oddX_range {K : Type*} [Field K] (U₁ : ℤ → K) (hU : ∀ m, U₁ m ≠ 0)
    (l : ℤ) (n : ℕ) : (∏ k ∈ Finset.range n, oddX U₁ (l + 2 * k)) = U₁ (l + 2 * n) / U₁ l := by
  induction n with
  | zero => simp [hU l]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, oddX]
    have hm1 := hU (l + 2 * (m : ℤ)); have hm0 := hU l
    rw [show l + 2 * ↑(m + 1) = l + 2 * (m : ℤ) + 2 from by push_cast; ring]; field_simp

/-- Ratio equation for $x_{l+2h} x_l$ in the odd $(1, 2h + 1)$-pair reduction ($h \ge 1$). -/
theorem oddPair_x_eq {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {q α₀ lam₀ : K} {κ U₁ : ℤ → K}
    (hU : ∀ m, U₁ m ≠ 0) (h1d : ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 2) / U₁ l +
      altLambda lam₀ l ^ 4 * (U₁ (l + 1) / U₁ (l + 2 * (h : ℤ) + 1)) +
      q * α₀ * κ l * altLambda lam₀ l ^ 3 = 0) (l : ℤ) :
    oddX U₁ (l + 2 * (h : ℤ)) * oddX U₁ l =
      -(altLambda lam₀ l ^ 3 / ∏ k ∈ Finset.Icc 1 (h - 1), oddX U₁ (l + 2 * k)) *
        (altLambda lam₀ l / (∏ k ∈ Finset.range h, oddX U₁ (l + 2 * k + 1)) + q * α₀ * κ l) := by
  have hp_even : (∏ k ∈ Finset.Icc 1 (h - 1), oddX U₁ (l + 2 * k)) =
      U₁ (l + 2 * (h : ℤ)) / U₁ (l + 2) := by
    rw [prod_Icc_one_eq_range, show (∏ j ∈ Finset.range (h - 1), oddX U₁ (l + 2 * ↑(j + 1))) =
      ∏ j ∈ Finset.range (h - 1), oddX U₁ ((l + 2) + 2 * j) from
        Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring,
      prod_oddX_range U₁ hU (l + 2) (h - 1)]; congr 2; omega
  have hp_odd : (∏ k ∈ Finset.range h, oddX U₁ (l + 2 * k + 1)) =
      U₁ (l + 2 * (h : ℤ) + 1) / U₁ (l + 1) := by
    rw [show (∏ k ∈ Finset.range h, oddX U₁ (l + 2 * k + 1)) =
      ∏ k ∈ Finset.range h, oddX U₁ ((l + 1) + 2 * k) from
        Finset.prod_congr rfl fun k _ ↦ by congr 1; ring,
      prod_oddX_range U₁ hU (l + 1) h]; congr 2; ring
  rw [hp_even, hp_odd, oddX, oddX]
  have h0 := h1d l; have hu0 := hU l; have hu1 := hU (l + 1)
  have hu2 := hU (l + 2); have hu2h := hU (l + 2 * (h : ℤ)); have hu2h1 := hU (l + 2 * (h : ℤ) + 1)
  field_simp at h0 ⊢; linear_combination h0

/-- Shifted identity $x_{l+2h} = -q^2 \alpha_0^2 \kappa(l-1)\kappa(l)\lambda(l)^4 (y_{l+1}+1) /
(y_l y_{l+1})$ for the odd $(1, 2h + 1)$-pair ($h \ge 1$). -/
theorem oddPair_x_shifted_eq {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {q α₀ lam₀ : K}
    {κ U₁ : ℤ → K} (hq : q ≠ 0) (hα₀ : α₀ ≠ 0) (hlam : lam₀ ≠ 0) (hκ : ∀ m, κ m ≠ 0)
    (hU : ∀ m, U₁ m ≠ 0) (h1d : ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 2) / U₁ l +
      altLambda lam₀ l ^ 4 * (U₁ (l + 1) / U₁ (l + 2 * (h : ℤ) + 1)) +
      q * α₀ * κ l * altLambda lam₀ l ^ 3 = 0) (l : ℤ) :
    oddX U₁ (l + 2 * (h : ℤ)) =
      -(q ^ 2 * α₀ ^ 2 * κ (l - 1) * κ l * altLambda lam₀ l ^ 4) *
        (oddY q α₀ κ lam₀ U₁ h (l + 1) + 1) /
        (oddY q α₀ κ lam₀ U₁ h l * oddY q α₀ κ lam₀ U₁ h (l + 1)) := by
  have hx := oddPair_x_eq hh hU h1d l; obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hsplit : oddY q α₀ κ lam₀ U₁ (m + 1) l = q * α₀ * κ (l - 1) * altLambda lam₀ l *
      oddX U₁ l * ∏ k ∈ Finset.Icc 1 (m + 1 - 1), oddX U₁ (l + 2 * k) := by
    rw [oddY, prod_Icc_one_eq_range, Finset.prod_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel]
    rw [show (∏ j ∈ Finset.range m, oddX U₁ (l + 2 * ↑(j + 1))) =
      ∏ j ∈ Finset.range m, oddX U₁ (l + 2 * ((j : ℤ) + 1)) from
        Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl]; ring
  have hy1 : oddY q α₀ κ lam₀ U₁ (m + 1) (l + 1) = q * α₀ * κ l * (altLambda lam₀ l)⁻¹ *
      ∏ k ∈ Finset.range (m + 1), oddX U₁ (l + 2 * k + 1) := by
    rw [oddY, show l + 1 - 1 = l from by ring, altLambda_add_one]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by congr 1; ring
  set P₀ := ∏ k ∈ Finset.Icc 1 (m + 1 - 1), oddX U₁ (l + 2 * k)
  set P₁ := ∏ k ∈ Finset.range (m + 1), oddX U₁ (l + 2 * k + 1)
  have hP₀ : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ div_ne_zero (hU _) (hU _)
  have hP₁ : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ div_ne_zero (hU _) (hU _)
  have hx0 : oddX U₁ l ≠ 0 := div_ne_zero (hU _) (hU _)
  have hlam_l := altLambda_ne_zero hlam l; have hkl := hκ l; have hkl1 := hκ (l - 1)
  rw [hsplit, hy1]; field_simp at hx ⊢; linear_combination hx

/-- Higher-order Painlev\'e-type $q$-O$\Delta$E
$y_{l+2h} y_l = c^{(-1)^l} t_l \frac{\prod_{k=0}^{h-1} (y_{l+2k+1}+1)}{\prod_{k=1}^{2h-1} y_{l+k}}$
from the odd $(1, 2h + 1)$-pair ($h \ge 1$). -/
theorem oddPair_y_eq {K : Type*} [Field K] {h : ℕ} (hh : 1 ≤ h) {q α₀ lam₀ : K} {κ U₁ : ℤ → K}
    (hq : q ≠ 0) (hα₀ : α₀ ≠ 0) (hlam : lam₀ ≠ 0) (hκ0 : ∀ m, κ m ≠ 0)
    (hκ : ∀ l₀, κ (l₀ + (2 * (h : ℤ) + 1)) = q * κ l₀) (hU : ∀ m, U₁ m ≠ 0)
    (h1d : ∀ l : ℤ, U₁ (l + 2 * (h : ℤ) + 2) / U₁ l +
      altLambda lam₀ l ^ 4 * (U₁ (l + 1) / U₁ (l + 2 * (h : ℤ) + 1)) +
      q * α₀ * κ l * altLambda lam₀ l ^ 3 = 0) (l : ℤ) :
    oddY q α₀ κ lam₀ U₁ h (l + 2 * (h : ℤ)) * oddY q α₀ κ lam₀ U₁ h l =
      altLambda (oddC lam₀ h) l * oddT q α₀ κ h l *
        (∏ k ∈ Finset.range h, (oddY q α₀ κ lam₀ U₁ h (l + 2 * k + 1) + 1)) /
        (∏ k ∈ Finset.Icc 1 (2 * h - 1), oddY q α₀ κ lam₀ U₁ h (l + k)) := by
  let Y (m : ℤ) : K := oddY q α₀ κ lam₀ U₁ h m
  let K2 (k : ℕ) : K := κ (l + 2 * k - 1) * κ (l + 2 * k)
  let D2 (k : ℕ) : K := Y (l + 2 * k) * Y (l + 2 * k + 1)
  have hy_nz : ∀ m : ℤ, Y m ≠ 0 := fun m ↦ mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hq hα₀) (hκ0 _)) (altLambda_ne_zero hlam m))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ div_ne_zero (hU _) (hU _))
  have hxprod : (∏ k ∈ Finset.range h, oddX U₁ ((l + 2 * (h : ℤ)) + 2 * k)) =
      ∏ k ∈ Finset.range h, ((-1 : K) * q ^ 2 * α₀ ^ 2 * K2 k * altLambda lam₀ l ^ 4 *
        (Y (l + 2 * k + 1) + 1) / D2 k) := Finset.prod_congr rfl fun k _ ↦ by
    rw [show (l + 2 * (h : ℤ)) + 2 * (k : ℤ) = (l + 2 * (k : ℤ)) + 2 * (h : ℤ) from by ring,
      oddPair_x_shifted_eq hh hq hα₀ hlam hκ0 hU h1d (l + 2 * k), altLambda_add_two_mul lam₀ l k]
    dsimp only [Y, K2, D2]; ring
  have hκprod : q * κ (l + 2 * (h : ℤ) - 1) * (∏ k ∈ Finset.range h, K2 k) =
      ∏ k ∈ Finset.range (2 * h + 1), κ (l + k) := by
    have hp1 : (∏ k ∈ Finset.range h, K2 k) = ∏ j ∈ Finset.range (2 * h), κ (l - 1 + j) := by
      rw [show (∏ k ∈ Finset.range h, K2 k) =
          ∏ k ∈ Finset.range h, (κ (l - 1 + ↑(2 * k)) * κ (l - 1 + ↑(2 * k + 1))) from
        Finset.prod_congr rfl fun k _ ↦ by dsimp only [K2]; push_cast; congr 1 <;> congr 1 <;> ring]
      exact prod_range_pair h (fun j ↦ κ (l - 1 + j))
    have hsplit1 : (∏ j ∈ Finset.range (2 * h), κ (l - 1 + j)) * κ (l + 2 * (h : ℤ) - 1) =
        κ (l - 1) * ∏ j ∈ Finset.range (2 * h), κ (l + j) := by
      rw [show κ (l + 2 * (h : ℤ) - 1) = κ (l - 1 + ↑(2 * h)) from by push_cast; congr 1; ring,
        ← Finset.prod_range_succ, Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by push_cast; congr 1; ring
    have hqκ : q * κ (l - 1) = κ (l + ↑(2 * h)) := by
      have h1 := hκ (l - 1)
      rw [show (l - 1) + (2 * (h : ℤ) + 1) = l + 2 * (h : ℤ) from by ring] at h1
      push_cast; exact h1.symm
    rw [hp1, show q * κ (l + 2 * (h : ℤ) - 1) * ∏ j ∈ Finset.range (2 * h), κ (l - 1 + j) =
      q * ((∏ j ∈ Finset.range (2 * h), κ (l - 1 + j)) * κ (l + 2 * (h : ℤ) - 1)) from by ring,
      hsplit1, ← mul_assoc, hqκ, mul_comm, ← Finset.prod_range_succ]
  have hy_den : (∏ k ∈ Finset.range h, D2 k) =
      Y l * ∏ k ∈ Finset.Icc 1 (2 * h - 1), Y (l + k) := by
    rw [show (∏ k ∈ Finset.range h, D2 k) =
        ∏ k ∈ Finset.range h, (Y (l + ↑(2 * k)) * Y (l + ↑(2 * k + 1))) from
      Finset.prod_congr rfl fun k _ ↦ by dsimp only [D2]; push_cast; rw [add_assoc],
      prod_range_pair h (fun j ↦ Y (l + j)), prod_Icc_one_eq_range]
    obtain ⟨m, hm⟩ : ∃ m, 2 * h = m + 1 := ⟨2 * h - 1, by omega⟩
    rw [show 2 * h - 1 = m from by omega, hm, Finset.prod_range_succ',
      Nat.cast_zero, add_zero, mul_comm]
  change Y (l + 2 * (h : ℤ)) * Y l = altLambda (oddC lam₀ h) l * oddT q α₀ κ h l *
    (∏ k ∈ Finset.range h, (Y (l + 2 * k + 1) + 1)) / (∏ k ∈ Finset.Icc 1 (2 * h - 1), Y (l + k))
  have hy2h : Y (l + 2 * (h : ℤ)) = q * α₀ * κ (l + 2 * (h : ℤ) - 1) * altLambda lam₀ l *
      ∏ k ∈ Finset.range h, oddX U₁ ((l + 2 * (h : ℤ)) + 2 * k) := by
    dsimp only [Y]; rw [oddY, altLambda_add_two_mul]
  rw [hy2h, hxprod, Finset.prod_div_distrib, hy_den]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [oddC, altLambda_pow_base, oddT, ← pow_mul, ← pow_mul, ← pow_mul]
  have hy0_nz := hy_nz l
  have hIcc_nz : (∏ k ∈ Finset.Icc 1 (2 * h - 1), Y (l + k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy_nz _
  have hα_pow : α₀ * α₀ ^ (2 * h) = α₀ ^ (2 * h + 1) := by rw [← pow_succ']
  have hlam_pow : altLambda lam₀ l * altLambda lam₀ l ^ (4 * h) =
      altLambda lam₀ l ^ (4 * h + 1) := by rw [← pow_succ']
  field_simp; rw [← hκprod, ← hα_pow, ← hlam_pow]; ring

/-- Multiplicative time evolution $t_l = q^l t_0$ for `oddT`. -/
theorem oddPair_t_shift {K : Type*} [Field K] {h : ℕ} {q α₀ : K} {κ : ℤ → K}
    (hq : q ≠ 0) (hκ : ∀ l₀, κ (l₀ + (2 * (h : ℤ) + 1)) = q * κ l₀) (l : ℤ) :
    oddT q α₀ κ h l = q ^ l * oddT q α₀ κ h 0 := by
  have hstep : ∀ m : ℤ, oddT q α₀ κ h (m + 1) = q * oddT q α₀ κ h m := fun m ↦ by
    simp only [oddT]; rw [Finset.prod_range_succ, Finset.prod_range_succ', Nat.cast_zero, add_zero,
      show (∏ k ∈ Finset.range (2 * h), κ (m + 1 + (k : ℤ))) =
        ∏ k ∈ Finset.range (2 * h), κ (m + ↑(k + 1)) from
      Finset.prod_congr rfl fun k _ ↦ by push_cast; congr 1; ring,
      show m + 1 + ↑(2 * h) = m + (2 * (h : ℤ) + 1) from by push_cast; ring, hκ m]; ring
  simpa using quasi_periodic_zpow (L := 1) hq hstep 0 l

end OneLPairReductions

end Papers.arxiv_2312_16431
