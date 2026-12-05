module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Bornology.Basic

/-!
# Baxter's TQ-Equation, Transfer Matrices, and Bethe-Ansatz Equivalence

Formalizes the foundational setup of Sergey Sergeev's *Bethe Ansatz and Rogers-Ramanujan-type
identities* (`arXiv:2303.17729v1`): the auxiliary transfer-matrix polynomial $t(x)$ and its dual
$t'(x) = t(x) / (\omega (-x)^N)$, Baxter's $TQ$-equation, the Bethe-Ansatz equations on the
roots of $Q(x)$, the dual Laurent-polynomial equation for $Q'(x) = Q(x) / x^S$, and the
quadratic transfer weights $\gamma(x)$ and $\gamma'(x)$.

## Main declarations

* `Papers.arxiv_2303_17729.IsTransferMatrix`: characterization of a degree-$\le N$ polynomial
  $t(x)$ with prescribed constant term $1 + \omega q^S \xi^N$ and top coefficient
  $(-1)^N (\omega + q^S \xi^N)$.
* `Papers.arxiv_2303_17729.mkTransferPoly`: explicit construction of a transfer-matrix
  polynomial from its $N - 1$ interior coefficients.
* `Papers.arxiv_2303_17729.mkTransferPoly_injective`: injectivity of `mkTransferPoly` on
  interior coefficients $c : \mathrm{Fin}\,(N - 1) \to \mathbb{C}$ for $1 \le N$.
* `Papers.arxiv_2303_17729.BaxterTQEquation`: Baxter's $TQ$-equation
  $t(x) Q(x) = (1 - \xi x)^N Q(q x) + \omega q^S (\xi - x)^N Q(x / q)$.
* `Papers.arxiv_2303_17729.BetheAnsatzEquations`: the Bethe-Ansatz equations
  $(1 - \xi x)^N Q(q x) + \omega q^S (\xi - x)^N Q(x / q) = 0$ on $\{x \mid Q(x) = 0\}$.
* `Papers.arxiv_2303_17729.dualTransfer`: $t'(x) = t(x) / (\omega (-x)^N)$.
* `Papers.arxiv_2303_17729.dualPoly`: $Q'(x) = Q(x) / x^S$.
* `Papers.arxiv_2303_17729.baxterGamma`, `Papers.arxiv_2303_17729.baxterGammaPrime`:
  the coupling functions $\gamma(x)$ and $\gamma'(x)$.
* `Papers.arxiv_2303_17729.baxterTQEquation_implies_isTransferMatrix`: automatic boundary
  structure of $t(x)$ from Baxter's equation when $\deg Q = S$ and $Q(0) = 1$.
* `Papers.arxiv_2303_17729.exists_isTransferMatrix_baxterTQEquation_iff_betheAnsatzEquations`:
  equivalence between solvability of Baxter's $TQ$-equation and the Bethe-Ansatz equations
  for separable polynomials $Q$ of degree $S$ with $Q(0) = 1$.
* `Papers.arxiv_2303_17729.existsUnique_isTransferMatrix_baxterTQEquation_of_betheAnsatzEquations`
  (existence and uniqueness): unique transfer-matrix polynomial $t(x)$ solving Baxter's
  $TQ$-equation for a separable polynomial $Q$ of degree $S$ with $Q(0) = 1$ satisfying the
  Bethe-Ansatz equations.
* `Papers.arxiv_2303_17729.existsUnique_isTransferMatrix_baxterTQEquation_of_betheRoots`:
  degree, normalization, separability, and unique transfer-matrix polynomial $t(x)$ for
  $Q(x) = \prod_{j=0}^{S-1} (1 - x / w_j)$ associated with $S$ pairwise distinct nonzero Bethe
  roots $w_0, \dots, w_{S-1}$.
* `Papers.arxiv_2303_17729.dualBaxterTQEquation_of_baxterTQEquation`: dual $TQ$-equation
  for $Q'(x)$ and $t'(x)$.

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (`\label{TQ1}`), lines 106–108: `BaxterTQEquation`.
  * Eq. (`\label{t}`), lines 110–112: `IsTransferMatrix`, `mkTransferPoly`,
    `isTransferMatrix_mkTransferPoly`, `mkTransferPoly_injective`.
  * Eq. (`\label{BAE}`), lines 119–121: `BetheAnsatzEquations`,
    `exists_isTransferMatrix_baxterTQEquation_iff_betheAnsatzEquations`,
    `existsUnique_isTransferMatrix_baxterTQEquation_of_betheAnsatzEquations`,
    `existsUnique_isTransferMatrix_baxterTQEquation_of_betheRoots`.
  * Eq. (6), lines 134–136: `dualTransfer`.
  * Eq. (9), lines 154–157: `baxterGamma`, `baxterGammaPrime`.
  * Line 192: `dualPoly`, `dualBaxterTQEquation_of_baxterTQEquation`.
-/

public section

namespace Papers.arxiv_2303_17729

open Polynomial

/-! ### Transfer-matrix polynomials and coupling weights -/

/-- A polynomial $t \in \mathbb{C}[X]$ has the auxiliary transfer-matrix form of chain length
$N \ge 1$ and total spin $S$ if $\deg t \le N$, $t(0) = 1 + \omega q^S \xi^N$, and the degree-$N$
coefficient of $t$ equals $(-1)^N (\omega + q^S \xi^N)$. -/
def IsTransferMatrix (N S : ℕ) (q ξ ω : ℂ) (t : Polynomial ℂ) : Prop :=
  1 ≤ N ∧ t.natDegree ≤ N ∧ t.coeff 0 = 1 + ω * q ^ S * ξ ^ N ∧
    t.coeff N = (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)

/-- Definitional characterization of `IsTransferMatrix`. -/
theorem isTransferMatrix_def (N S : ℕ) (q ξ ω : ℂ) (t : Polynomial ℂ) :
    IsTransferMatrix N S q ξ ω t ↔
      1 ≤ N ∧ t.natDegree ≤ N ∧ t.coeff 0 = 1 + ω * q ^ S * ξ ^ N ∧
        t.coeff N = (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) :=
  Iff.rfl

/-- Simp characterization of `IsTransferMatrix`. -/
@[simp, grind =]
theorem isTransferMatrix_iff {N S : ℕ} {q ξ ω : ℂ} {t : Polynomial ℂ} :
    IsTransferMatrix N S q ξ ω t ↔
      1 ≤ N ∧ t.natDegree ≤ N ∧ t.coeff 0 = 1 + ω * q ^ S * ξ ^ N ∧
        t.coeff N = (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) :=
  Iff.rfl

/-- Constructs an explicit transfer-matrix polynomial of chain length $N \ge 1$ and total spin $S$
from its $N - 1$ interior coefficients $c_0, \dots, c_{N-2}$ (for $t_1, \dots, t_{N-1}$). -/
noncomputable def mkTransferPoly (N S : ℕ) (q ξ ω : ℂ) (c : Fin (N - 1) → ℂ) : Polynomial ℂ :=
  C (1 + ω * q ^ S * ξ ^ N) +
    (∑ i : Fin (N - 1), C (c i) * X ^ (i.val + 1)) +
    C ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * X ^ N

/-- Explicit polynomial expansion of `mkTransferPoly`. -/
theorem mkTransferPoly_def (N S : ℕ) (q ξ ω : ℂ) (c : Fin (N - 1) → ℂ) :
    mkTransferPoly N S q ξ ω c =
      C (1 + ω * q ^ S * ξ ^ N) +
        (∑ i : Fin (N - 1), C (c i) * X ^ (i.val + 1)) +
        C ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * X ^ N := by
  rfl

/-- Every `mkTransferPoly` for $1 \le N$ satisfies `IsTransferMatrix`. -/
theorem isTransferMatrix_mkTransferPoly {N S : ℕ} (hN : 1 ≤ N) (q ξ ω : ℂ)
    (c : Fin (N - 1) → ℂ) :
    IsTransferMatrix N S q ξ ω (mkTransferPoly N S q ξ ω c) := by
  have hdeg_sum : (∑ i : Fin (N - 1), C (c i) * X ^ (i.val + 1)).natDegree ≤ N := by
    refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le (c i) (i.val + 1)).trans (by omega)
  have hdeg_top : (C ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * X ^ N).natDegree ≤ N :=
    natDegree_C_mul_X_pow_le _ N
  have hdeg : (mkTransferPoly N S q ξ ω c).natDegree ≤ N := by
    rw [mkTransferPoly_def]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (by rw [natDegree_C]; exact Nat.zero_le N) hdeg_sum)) hdeg_top)
  have hc0 : (mkTransferPoly N S q ξ ω c).coeff 0 = 1 + ω * q ^ S * ξ ^ N := by
    rw [mkTransferPoly_def, coeff_add, coeff_add, coeff_C_zero, finsetSum_coeff]
    have hsum0 : ∑ i : Fin (N - 1), (C (c i) * X ^ (i.val + 1)).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h0
      exact absurd h0 (Nat.succ_ne_zero i.val).symm
    have htop0 : (C ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * X ^ N).coeff 0 = 0 := by
      rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h0
      omega
    rw [hsum0, htop0, add_zero, add_zero]
  have hcN : (mkTransferPoly N S q ξ ω c).coeff N =
      (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) := by
    rw [mkTransferPoly_def, coeff_add, coeff_add, coeff_C,
      ite_eq_right (by omega), zero_add, finsetSum_coeff]
    have hsumN : ∑ i : Fin (N - 1), (C (c i) * X ^ (i.val + 1)).coeff N = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul_X_pow]
      exact ite_eq_right (by omega)
    rw [hsumN, zero_add, coeff_C_mul_X_pow]
    simp
  exact ⟨hN, hdeg, hc0, hcN⟩

/-- Every polynomial satisfying `IsTransferMatrix` arises from `mkTransferPoly` for the interior
coefficients $i \mapsto t.\mathrm{coeff}\,(i + 1)$. -/
theorem eq_mkTransferPoly_of_isTransferMatrix {N S : ℕ} {q ξ ω : ℂ} {t : Polynomial ℂ}
    (ht : IsTransferMatrix N S q ξ ω t) :
    t = mkTransferPoly N S q ξ ω (fun i ↦ t.coeff (i.val + 1)) := by
  rcases ht with ⟨hN, hdeg, hc0, hcN⟩
  ext k
  rw [mkTransferPoly_def, coeff_add, coeff_add, finsetSum_coeff]
  rcases Nat.lt_trichotomy k N with hk_lt | hk_eq | hk_gt
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp only [coeff_C_zero, coeff_C_mul_X_pow]
      have h0N : ¬ (0 = N) := by omega
      have htop0 : (if 0 = N then (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) else 0) = 0 :=
        ite_eq_right h0N
      have hs0 : ∑ x : Fin (N - 1), (if 0 = x.val + 1 then t.coeff (x.val + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right (Nat.succ_ne_zero i.val).symm
      rw [hs0, htop0, add_zero, add_zero, hc0]
    · have hk1 : k - 1 < N - 1 := by omega
      let i₀ : Fin (N - 1) := ⟨k - 1, hk1⟩
      have htop : (C ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * X ^ N).coeff k = 0 := by
        rw [coeff_C_mul_X_pow]
        exact ite_eq_right hk_lt.ne
      have hc_k : (C (1 + ω * q ^ S * ξ ^ N) : Polynomial ℂ).coeff k = 0 := by
        rw [coeff_C]
        exact ite_eq_right hk0
      have hs : ∑ i : Fin (N - 1), (C (t.coeff (i.val + 1)) * X ^ (i.val + 1)).coeff k =
          t.coeff k := by
        rw [Finset.sum_eq_single i₀]
        · rw [coeff_C_mul_X_pow]
          simp [i₀, Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0))]
        · intro i _ hi
          rw [coeff_C_mul_X_pow, ite_eq_right_iff]
          intro heq
          exact False.elim (hi (Fin.ext (by dsimp [i₀]; omega)))
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hc_k, zero_add, hs, htop, add_zero]
  · subst hk_eq
    have hc_N : (C (1 + ω * q ^ S * ξ ^ k) : Polynomial ℂ).coeff k = 0 := by
      rw [coeff_C]
      exact ite_eq_right (by omega)
    have hs : ∑ i : Fin (k - 1), (C (t.coeff (i.val + 1)) * X ^ (i.val + 1)).coeff k = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [coeff_C_mul_X_pow]; exact ite_eq_right (by omega)
    rw [hc_N, zero_add, hs, zero_add, coeff_C_mul_X_pow]
    simp [hcN]
  · have ht_gt : t.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk_gt)
    have hc_gt : (C (1 + ω * q ^ S * ξ ^ N) : Polynomial ℂ).coeff k = 0 := by
      rw [coeff_C]
      exact ite_eq_right (by omega)
    have hs : ∑ i : Fin (N - 1), (C (t.coeff (i.val + 1)) * X ^ (i.val + 1)).coeff k = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [coeff_C_mul_X_pow]; exact ite_eq_right (by omega)
    have htop : (C ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N)) * X ^ N).coeff k = 0 := by
      rw [coeff_C_mul_X_pow]
      exact ite_eq_right hk_gt.ne'
    rw [ht_gt, hc_gt, hs, htop, add_zero, add_zero]

/-- The dual transfer-matrix function $t'(x) = t(x) / (\omega (-x)^N)$. -/
noncomputable def dualTransfer (t : Polynomial ℂ) (ω : ℂ) (N : ℕ) (x : ℂ) : ℂ :=
  t.eval x / (ω * (-x) ^ N)

/-- Defining formula for `dualTransfer`. -/
theorem dualTransfer_def (t : Polynomial ℂ) (ω : ℂ) (N : ℕ) (x : ℂ) :
    dualTransfer t ω N x = t.eval x / (ω * (-x) ^ N) := by
  rfl

/-- Evaluation of `dualTransfer` at $x \in \mathbb{C}$. -/
@[simp, grind =]
theorem dualTransfer_apply (t : Polynomial ℂ) (ω : ℂ) (N : ℕ) (x : ℂ) :
    dualTransfer t ω N x = t.eval x / (ω * (-x) ^ N) := by
  rfl

/-- Clearing the denominator in `dualTransfer`: $\omega (-x)^N t'(x) = t(x)$ whenever
$\omega \ne 0$ and $x \ne 0$. -/
theorem mul_dualTransfer_eq {t : Polynomial ℂ} {ω : ℂ} (hω : ω ≠ 0) (N : ℕ) {x : ℂ}
    (hx : x ≠ 0) :
    ω * (-x) ^ N * dualTransfer t ω N x = t.eval x := by
  rw [dualTransfer_apply, mul_div_cancel₀ _ (mul_ne_zero hω (pow_ne_zero N (neg_ne_zero.mpr hx)))]

/-- Reciprocal-variable polynomial $t_{\mathrm{inv}}(y)$ whose evaluation at $y = x^{-1}$ equals
$t'(x)$ for $x \ne 0$: $t_{\mathrm{inv}}(y) = \omega^{-1} (-1)^N \sum_{k=0}^N t_{N-k} y^k$. -/
noncomputable def dualTransferPoly (t : Polynomial ℂ) (ω : ℂ) (N : ℕ) : Polynomial ℂ :=
  C (ω⁻¹ * (-1 : ℂ) ^ N) * ∑ k ∈ Finset.range (N + 1), C (t.coeff (N - k)) * X ^ k

/-- Defining formula for `dualTransferPoly`. -/
theorem dualTransferPoly_def (t : Polynomial ℂ) (ω : ℂ) (N : ℕ) :
    dualTransferPoly t ω N =
      C (ω⁻¹ * (-1 : ℂ) ^ N) * ∑ k ∈ Finset.range (N + 1), C (t.coeff (N - k)) * X ^ k := by
  rfl

/-- Agreement of `dualTransferPoly t ω N` evaluated at $x^{-1}$ with `dualTransfer t ω N x`
whenever $\deg t \le N$, $\omega \ne 0$, and $x \ne 0$. -/
theorem eval_dualTransferPoly_inv {t : Polynomial ℂ} {N : ℕ} (hdeg : t.natDegree ≤ N) {ω : ℂ}
    (hω : ω ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    (dualTransferPoly t ω N).eval x⁻¹ = dualTransfer t ω N x := by
  rw [dualTransferPoly_def, eval_mul, eval_C, eval_finsetSum]
  have hsum : (∑ k ∈ Finset.range (N + 1), (C (t.coeff (N - k)) * X ^ k).eval x⁻¹) =
      t.eval x / x ^ N := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_div,
      ← Finset.sum_range_reflect (fun k ↦ t.coeff k * x ^ k / x ^ N) (N + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow, show N + 1 - 1 - k = N - k by omega]
    have hkN : x ^ N = x ^ (N - k) * x ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [hkN]
    field_simp [hx]
  rw [hsum, dualTransfer_apply, show (-x) ^ N = (-1 : ℂ) ^ N * x ^ N by rw [neg_eq_neg_one_mul,
    mul_pow]]
  have hs : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  field_simp [hω, pow_ne_zero N hx]
  rw [sq, hs, one_mul]

/-- When `IsTransferMatrix N S q ξ ω t`, the constant term of `dualTransferPoly t ω N` is
$1 + \omega^{-1} q^S \xi^N$. -/
theorem coeff_zero_dualTransferPoly {N S : ℕ} {q ξ ω : ℂ} {t : Polynomial ℂ}
    (ht : IsTransferMatrix N S q ξ ω t) (hω : ω ≠ 0) :
    (dualTransferPoly t ω N).coeff 0 = 1 + ω⁻¹ * q ^ S * ξ ^ N := by
  rw [dualTransferPoly_def, coeff_C_mul, finsetSum_coeff,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by rw [coeff_C_mul_X_pow]; exact ite_eq_right hk.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h),
    coeff_C_mul_X_pow]
  simp only [↓reduceIte, Nat.sub_zero, ht.2.2.2]
  have hs : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc ω⁻¹ * (-1 : ℂ) ^ N * ((-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N))
      = ω⁻¹ * ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) * (ω + q ^ S * ξ ^ N) := by ring
    _ = ω⁻¹ * (ω + q ^ S * ξ ^ N) := by rw [hs, mul_one]
    _ = 1 + ω⁻¹ * q ^ S * ξ ^ N := by field_simp [hω]

/-- The coupling polynomial $\gamma(x) = \omega q^S (1 - \xi x)^N (\xi - q x)^N$. -/
noncomputable def baxterGamma (N S : ℕ) (q ξ ω : ℂ) : Polynomial ℂ :=
  C (ω * q ^ S) * (1 - C ξ * X) ^ N * (C ξ - C q * X) ^ N

/-- Defining formula for `baxterGamma`. -/
theorem baxterGamma_def (N S : ℕ) (q ξ ω : ℂ) :
    baxterGamma N S q ξ ω = C (ω * q ^ S) * (1 - C ξ * X) ^ N * (C ξ - C q * X) ^ N := by
  rfl

/-- Evaluation of `baxterGamma` at $x \in \mathbb{C}$. -/
@[simp, grind =]
theorem eval_baxterGamma (N S : ℕ) (q ξ ω x : ℂ) :
    (baxterGamma N S q ξ ω).eval x = ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N := by
  simp [baxterGamma_def]

/-- Constant term of `baxterGamma`: $\gamma(0) = \omega q^S \xi^N$. -/
@[simp]
theorem coeff_zero_baxterGamma (N S : ℕ) (q ξ ω : ℂ) :
    (baxterGamma N S q ξ ω).coeff 0 = ω * q ^ S * ξ ^ N := by
  rw [coeff_zero_eq_eval_zero, eval_baxterGamma, mul_zero, sub_zero, one_pow, mul_one, mul_zero,
    sub_zero]

/-- Degree bound for `baxterGamma`: $\deg \gamma \le 2 N$. -/
theorem natDegree_baxterGamma_le (N S : ℕ) (q ξ ω : ℂ) :
    (baxterGamma N S q ξ ω).natDegree ≤ 2 * N := by
  rw [baxterGamma_def]
  have h1 : (C (ω * q ^ S) * (1 - C ξ * X) ^ N).natDegree ≤ N := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    have hsub : (1 - C ξ * X : Polynomial ℂ).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        (by rw [natDegree_neg]; exact (natDegree_C_mul_le ξ X).trans (by simp)))
    nlinarith
  have h2 : ((C ξ - C q * X : Polynomial ℂ) ^ N).natDegree ≤ N := by
    refine natDegree_pow_le.trans ?_
    have hsub : (C ξ - C q * X : Polynomial ℂ).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        (by rw [natDegree_neg]; exact (natDegree_C_mul_le q X).trans (by simp)))
    nlinarith
  exact natDegree_mul_le.trans (by omega)

/-- The dual coupling polynomial in $y = x^{-1}$:
$\gamma'(x) = \omega^{-1} q^S (1 - \xi / x)^N (\xi - q / x)^N$. -/
noncomputable def baxterGammaPrime (N S : ℕ) (q ξ ω : ℂ) : Polynomial ℂ :=
  C (ω⁻¹ * q ^ S) * (1 - C ξ * X) ^ N * (C ξ - C q * X) ^ N

/-- Defining formula for `baxterGammaPrime`. -/
theorem baxterGammaPrime_def (N S : ℕ) (q ξ ω : ℂ) :
    baxterGammaPrime N S q ξ ω = C (ω⁻¹ * q ^ S) * (1 - C ξ * X) ^ N * (C ξ - C q * X) ^ N := by
  rfl

/-- Evaluation of `baxterGammaPrime` at $y \in \mathbb{C}$. -/
@[simp, grind =]
theorem eval_baxterGammaPrime (N S : ℕ) (q ξ ω y : ℂ) :
    (baxterGammaPrime N S q ξ ω).eval y =
      ω⁻¹ * q ^ S * (1 - ξ * y) ^ N * (ξ - q * y) ^ N := by
  simp [baxterGammaPrime_def]

/-- Constant term of `baxterGammaPrime`: $\gamma'(0) = \omega^{-1} q^S \xi^N$. -/
@[simp]
theorem coeff_zero_baxterGammaPrime (N S : ℕ) (q ξ ω : ℂ) :
    (baxterGammaPrime N S q ξ ω).coeff 0 = ω⁻¹ * q ^ S * ξ ^ N := by
  rw [coeff_zero_eq_eval_zero, eval_baxterGammaPrime, mul_zero, sub_zero, one_pow, mul_one,
    mul_zero, sub_zero]

/-- Degree bound for `baxterGammaPrime`: $\deg \gamma' \le 2 N$. -/
theorem natDegree_baxterGammaPrime_le (N S : ℕ) (q ξ ω : ℂ) :
    (baxterGammaPrime N S q ξ ω).natDegree ≤ 2 * N := by
  simpa [baxterGammaPrime_def, baxterGamma_def] using natDegree_baxterGamma_le N S q ξ ω⁻¹

/-! ### Baxter's TQ-equation, Bethe-Ansatz equations, and dual Q' -/

/-- **Baxter's $TQ$-equation**:
$t(x) Q(x) = (1 - \xi x)^N Q(q x) + \omega q^S (\xi - x)^N Q(x / q)$ for all $x \in \mathbb{C}$. -/
def BaxterTQEquation (t Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) : Prop :=
  ∀ x : ℂ, t.eval x * Q.eval x =
    (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q)

/-- Definitional characterization of `BaxterTQEquation`. -/
theorem baxterTQEquation_def (t Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) :
    BaxterTQEquation t Q q ξ ω N S ↔
      ∀ x : ℂ, t.eval x * Q.eval x =
        (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q) :=
  Iff.rfl

/-- Simp characterization of `BaxterTQEquation`. -/
@[simp, grind =]
theorem baxterTQEquation_iff {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} :
    BaxterTQEquation t Q q ξ ω N S ↔
      ∀ x : ℂ, t.eval x * Q.eval x =
        (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q) :=
  Iff.rfl

/-- **Bethe-Ansatz equations** on the zeros of $Q(x)$:
$(1 - \xi x)^N Q(q x) + \omega q^S (\xi - x)^N Q(x / q) = 0$ whenever $Q(x) = 0$. -/
def BetheAnsatzEquations (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) : Prop :=
  ∀ x : ℂ, Q.eval x = 0 →
    (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q) = 0

/-- Definitional characterization of `BetheAnsatzEquations`. -/
theorem betheAnsatzEquations_def (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) :
    BetheAnsatzEquations Q q ξ ω N S ↔
      ∀ x : ℂ, Q.eval x = 0 →
        (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q) = 0 :=
  Iff.rfl

/-- Simp characterization of `BetheAnsatzEquations`. -/
@[simp, grind =]
theorem betheAnsatzEquations_iff {Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ} :
    BetheAnsatzEquations Q q ξ ω N S ↔
      ∀ x : ℂ, Q.eval x = 0 →
        (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q) = 0 :=
  Iff.rfl

/-- The dual function $Q'(x) = Q(x) / x^S$. -/
noncomputable def dualPoly (Q : Polynomial ℂ) (S : ℕ) (x : ℂ) : ℂ :=
  Q.eval x / x ^ S

/-- Defining formula for `dualPoly`. -/
theorem dualPoly_def (Q : Polynomial ℂ) (S : ℕ) (x : ℂ) :
    dualPoly Q S x = Q.eval x / x ^ S := by
  rfl

/-- Evaluation of `dualPoly` at $x \in \mathbb{C}$. -/
@[simp, grind =]
theorem dualPoly_apply (Q : Polynomial ℂ) (S : ℕ) (x : ℂ) :
    dualPoly Q S x = Q.eval x / x ^ S := by
  rfl

/-- As $x \to \infty$ (along `Bornology.cobounded ℂ`), $Q'(x) = Q(x) / x^S \to Q.\mathrm{coeff}\; S$
whenever $\deg Q \le S$. -/
theorem tendsto_dualPoly_cobounded {Q : Polynomial ℂ} {S : ℕ} (hdeg : Q.natDegree ≤ S) :
    Filter.Tendsto (dualPoly Q S) (Bornology.cobounded ℂ) (nhds (Q.coeff S)) := by
  have hev : ∀ᶠ x : ℂ in Bornology.cobounded ℂ,
      dualPoly Q S x = Q.coeff S +
        ∑ j ∈ Finset.range S, Q.coeff j * (x⁻¹) ^ (S - j) := by
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with x hx
    rw [dualPoly_apply, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
      add_div, add_comm, mul_div_cancel_right₀ _ (pow_ne_zero S hx), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : x ^ S = x ^ j * x ^ (S - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsub, inv_pow]
    field_simp [hx]
  have hinv : Filter.Tendsto (fun x : ℂ ↦ x⁻¹) (Bornology.cobounded ℂ) (nhds 0) :=
    Filter.tendsto_inv₀_cobounded
  have hsum_terms : Filter.Tendsto
      (fun x : ℂ ↦ ∑ j ∈ Finset.range S, Q.coeff j * (x⁻¹) ^ (S - j))
      (Bornology.cobounded ℂ) (nhds (∑ _j ∈ Finset.range S, (0 : ℂ))) := by
    refine tendsto_finsetSum (Finset.range S) fun j hj ↦ ?_
    have hpos : S - j ≠ 0 := by
      rw [Finset.mem_range] at hj
      omega
    simpa [zero_pow hpos] using tendsto_const_nhds.mul (hinv.pow (S - j))
  rw [Finset.sum_const_zero] at hsum_terms
  have hsum : Filter.Tendsto
      (fun x : ℂ ↦ Q.coeff S + ∑ j ∈ Finset.range S, Q.coeff j * (x⁻¹) ^ (S - j))
      (Bornology.cobounded ℂ) (nhds (Q.coeff S)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsum_terms
  exact hsum.congr' (hev.mono fun _ h ↦ h.symm)

private noncomputable def rhsBaxterPoly (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) :
    Polynomial ℂ :=
  (1 - C ξ * X) ^ N * Q.comp (C q * X) +
    C (ω * q ^ S) * (C ξ - X) ^ N * Q.comp (C q⁻¹ * X)

private lemma eval_rhsBaxterPoly (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ) (x : ℂ) :
    (rhsBaxterPoly Q q ξ ω N S).eval x =
      (1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q) := by
  simp [rhsBaxterPoly, div_eq_mul_inv, mul_comm x q⁻¹]

private lemma natDegree_rhsBaxterPoly_le (Q : Polynomial ℂ) (q ξ ω : ℂ) (N S : ℕ)
    (hQdeg : Q.natDegree = S) :
    (rhsBaxterPoly Q q ξ ω N S).natDegree ≤ N + S := by
  rw [rhsBaxterPoly]
  have hdeg1 : ((1 - C ξ * X : Polynomial ℂ) ^ N * Q.comp (C q * X)).natDegree ≤ N + S := by
    refine natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine natDegree_pow_le.trans ?_
      have hs : (1 - C ξ * X : Polynomial ℂ).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (natDegree_add_le _ _).trans (max_le (by simp)
          (by rw [natDegree_neg]; exact (natDegree_C_mul_le ξ X).trans (by simp)))
      nlinarith
    · refine natDegree_comp_le.trans ?_
      rw [hQdeg]
      have hcx : (C q * X : Polynomial ℂ).natDegree ≤ 1 :=
        (natDegree_C_mul_le q X).trans (by simp)
      nlinarith
  have hdeg2 : (C (ω * q ^ S) * (C ξ - X) ^ N * Q.comp (C q⁻¹ * X)).natDegree ≤ N + S := by
    refine natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      have hs : (C ξ - X : Polynomial ℂ).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      nlinarith
    · refine natDegree_comp_le.trans ?_
      rw [hQdeg]
      have hcx : (C q⁻¹ * X : Polynomial ℂ).natDegree ≤ 1 :=
        (natDegree_C_mul_le q⁻¹ X).trans (by simp)
      nlinarith
  exact (natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)

private lemma coeff_add_rhsBaxterPoly {Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq : q ≠ 0) (hQdeg : Q.natDegree = S) :
    (rhsBaxterPoly Q q ξ ω N S).coeff (N + S) =
      (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) * Q.coeff S := by
  have h1 : ((1 - C ξ * X : Polynomial ℂ) ^ N).coeff N = (-ξ) ^ N := by
    have hlin : (1 - C ξ * X : Polynomial ℂ) = C (-ξ) * X + C 1 := by
      simp [sub_eq_add_neg, add_comm]
    rw [hlin]
    have hdeg1 : (C (-ξ) * X + C 1 : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le (-ξ) X).trans (by simp)) (by simp))
    have hc : (C (-ξ) * X + C 1 : Polynomial ℂ).coeff 1 = -ξ := by
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      simp
    have hpow := coeff_pow_of_natDegree_le hdeg1 (m := N)
    rw [mul_one, hc] at hpow
    exact hpow
  have h1_deg : ((1 - C ξ * X : Polynomial ℂ) ^ N).natDegree ≤ N := by
    refine natDegree_pow_le.trans ?_
    have hs : (1 - C ξ * X : Polynomial ℂ).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        (by rw [natDegree_neg]; exact (natDegree_C_mul_le ξ X).trans (by simp)))
    nlinarith
  have hcomp_deg : ∀ c : ℂ, (Q.comp (C c * X)).natDegree ≤ S := fun c ↦ by
    refine natDegree_comp_le.trans ?_
    rw [hQdeg]
    have hcx : (C c * X : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_C_mul_le c X).trans (by simp)
    nlinarith
  have hcomp_coeff : ∀ c : ℂ, (Q.comp (C c * X)).coeff S = Q.coeff S * c ^ S := fun c ↦ by
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [map_zero, zero_mul, comp_zero, coeff_C]
      rcases eq_or_ne S 0 with rfl | hS
      · rw [← coeff_zero_eq_eval_zero]
        simp
      · rw [ite_eq_right hS, zero_pow hS, mul_zero]
    · have hcx_deg : (C c * X : Polynomial ℂ).natDegree = 1 := natDegree_C_mul_X c hc
      have hcx_ne : (C c * X : Polynomial ℂ).natDegree ≠ 0 := by omega
      have hdeg_eq : (Q.comp (C c * X)).natDegree = S := by
        rw [natDegree_comp, hQdeg, hcx_deg, mul_one]
      have hlc := leadingCoeff_comp hcx_ne (p := Q)
      rw [leadingCoeff, leadingCoeff, hdeg_eq, hQdeg, leadingCoeff_C_mul_X] at hlc
      exact hlc
  have h2_coeff : (C (ω * q ^ S) * (C ξ - X) ^ N).coeff N = ω * q ^ S * (-1 : ℂ) ^ N := by
    have hlin : (C ξ - X : Polynomial ℂ) = C (-1 : ℂ) * X + C ξ := by
      simp [sub_eq_add_neg, add_comm]
    rw [coeff_C_mul, hlin]
    have hdeg1 : (C (-1 : ℂ) * X + C ξ : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le (-1 : ℂ) X).trans (by simp))
        (by simp))
    have hc : (C (-1 : ℂ) * X + C ξ : Polynomial ℂ).coeff 1 = -1 := by
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      simp
    have hpow := coeff_pow_of_natDegree_le hdeg1 (m := N)
    rw [mul_one, hc] at hpow
    rw [hpow]
  have h2_deg : (C (ω * q ^ S) * (C ξ - X) ^ N).natDegree ≤ N := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have hs : (C ξ - X : Polynomial ℂ).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    nlinarith
  have hm1 := coeff_mul_add_eq_of_natDegree_le h1_deg (hcomp_deg q)
  have hm2 := coeff_mul_add_eq_of_natDegree_le h2_deg (hcomp_deg q⁻¹)
  rw [h1, hcomp_coeff q] at hm1
  rw [h2_coeff, hcomp_coeff q⁻¹] at hm2
  rw [rhsBaxterPoly, coeff_add, hm1, hm2]
  have hqS : q ^ S * (q⁻¹) ^ S = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  calc (-ξ) ^ N * (Q.coeff S * q ^ S) + ω * q ^ S * (-1 : ℂ) ^ N * (Q.coeff S * (q⁻¹) ^ S)
      = (-1 : ℂ) ^ N * (q ^ S * ξ ^ N) * Q.coeff S +
          (-1 : ℂ) ^ N * ω * (q ^ S * (q⁻¹) ^ S) * Q.coeff S := by
        rw [neg_eq_neg_one_mul ξ, mul_pow]; ring
    _ = (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) * Q.coeff S := by
        rw [hqS]; ring

/-- If $Q \in \mathbb{C}[X]$ has $\deg Q = S$ and $Q(0) = 1$, and $t \in \mathbb{C}[X]$ solves
Baxter's $TQ$-equation for chain length $N \ge 1$ ($q \ne 0$), then $t$ automatically satisfies
`IsTransferMatrix N S q ξ ω t`. -/
theorem baxterTQEquation_implies_isTransferMatrix {N S : ℕ} (hN : 1 ≤ N) {q ξ ω : ℂ}
    (hq : q ≠ 0) {t Q : Polynomial ℂ} (hQdeg : Q.natDegree = S) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) :
    IsTransferMatrix N S q ξ ω t := by
  have hpoly : t * Q = rhsBaxterPoly Q q ξ ω N S := by
    apply Polynomial.funext
    intro x
    rw [eval_mul, eval_rhsBaxterPoly, hTQ x]
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
  have ht_deg : t.natDegree ≤ N := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hmul_deg := natDegree_mul ht0 hQne
      rw [hpoly, hQdeg] at hmul_deg
      have hrhs := natDegree_rhsBaxterPoly_le Q q ξ ω N S hQdeg
      omega
  have hc0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N := by
    have h0 := hTQ 0
    simp only [mul_zero, zero_div, hQ0, mul_one, sub_zero, one_pow,
      ← coeff_zero_eq_eval_zero t] at h0
    exact h0
  have hcN : t.coeff N = (-1 : ℂ) ^ N * (ω + q ^ S * ξ ^ N) := by
    have hm := coeff_mul_add_eq_of_natDegree_le ht_deg hQdeg.le
    rw [hpoly, coeff_add_rhsBaxterPoly hq hQdeg] at hm
    have hQS : Q.coeff S ≠ 0 := by
      rw [← hQdeg, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hQne
    exact mul_right_cancel₀ hQS hm.symm
  exact ⟨hN, ht_deg, hc0, hcN⟩

/-- Equivalence between solvability of Baxter's $TQ$-equation (`BaxterTQEquation`) for some
transfer-matrix polynomial $t$ and the Bethe-Ansatz equations (`BetheAnsatzEquations`) on a
separable polynomial $Q \in \mathbb{C}[X]$ of degree $S$ with $Q(0) = 1$. -/
theorem exists_isTransferMatrix_baxterTQEquation_iff_betheAnsatzEquations {N S : ℕ}
    (hN : 1 ≤ N) {q ξ ω : ℂ} (hq : q ≠ 0) {Q : Polynomial ℂ} (hQdeg : Q.natDegree = S)
    (hQ0 : Q.eval 0 = 1) (hsep : Q.Separable) :
    (∃ t : Polynomial ℂ, IsTransferMatrix N S q ξ ω t ∧ BaxterTQEquation t Q q ξ ω N S) ↔
      BetheAnsatzEquations Q q ξ ω N S := by
  constructor
  · rintro ⟨t, _, hTQ⟩ x hx
    have h := hTQ x
    rw [hx, mul_zero] at h
    exact h.symm
  · intro hBAE
    have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
    have hsplits : Q.Splits := IsAlgClosed.splits Q
    have hdvd : Q ∣ rhsBaxterPoly Q q ξ ω N S := by
      by_cases hr0 : rhsBaxterPoly Q q ξ ω N S = 0
      · rw [hr0]
        exact dvd_zero Q
      · refine hsplits.dvd_of_roots_le_roots hQne ?_
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a ∈ Q.roots
        · have hnodup : Q.roots.Nodup := Polynomial.nodup_roots hsep
          rw [Multiset.count_eq_one_of_mem hnodup ha]
          rw [mem_roots hQne, IsRoot.def] at ha
          have hroot : (rhsBaxterPoly Q q ξ ω N S).IsRoot a := by
            rw [IsRoot.def, eval_rhsBaxterPoly]
            exact hBAE a ha
          rw [count_roots]
          exact Nat.succ_le_of_lt ((rootMultiplicity_pos hr0).mpr hroot)
        · rw [Multiset.count_eq_zero_of_notMem ha]
          exact Nat.zero_le _
    obtain ⟨t, ht_eq⟩ := hdvd
    have hTQ : BaxterTQEquation t Q q ξ ω N S := fun x ↦ by
      have hev := congrArg (eval x) ht_eq
      rw [eval_rhsBaxterPoly, eval_mul, mul_comm (Q.eval x) (t.eval x)] at hev
      exact hev.symm
    exact ⟨t, baxterTQEquation_implies_isTransferMatrix hN hq hQdeg hQ0 hTQ, hTQ⟩

/-- Dual form of Baxter's $TQ$-equation for $Q'(x) = Q(x) / x^S$ and
$t'(x) = t(x) / (\omega (-x)^N)$ on $x \ne 0$:
$t'(x) Q'(x) = (1 - \xi / x)^N Q'(x / q) + \omega^{-1} q^S (\xi - 1 / x)^N Q'(q x)$. -/
theorem dualBaxterTQEquation_of_baxterTQEquation {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq : q ≠ 0) (hω : ω ≠ 0) (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) :
    dualTransfer t ω N x * dualPoly Q S x =
      (1 - ξ / x) ^ N * dualPoly Q S (x / q) +
        ω⁻¹ * q ^ S * (ξ - 1 / x) ^ N * dualPoly Q S (q * x) := by
  have h1 := hTQ x
  rw [dualTransfer_apply, dualPoly_apply, dualPoly_apply, dualPoly_apply]
  have hfac1 : (1 - ξ * x) ^ N / (-x) ^ N = (ξ - 1 / x) ^ N := by
    rw [← div_pow]
    congr 1
    field_simp [hx]
    ring
  have hfac2 : (ξ - x) ^ N / (-x) ^ N = (1 - ξ / x) ^ N := by
    rw [← div_pow]
    congr 1
    field_simp [hx]
    ring
  calc t.eval x / (ω * (-x) ^ N) * (Q.eval x / x ^ S)
      = (t.eval x * Q.eval x) / (ω * (-x) ^ N * x ^ S) := by ring
    _ = ((1 - ξ * x) ^ N * Q.eval (q * x) + ω * q ^ S * (ξ - x) ^ N * Q.eval (x / q)) /
          (ω * (-x) ^ N * x ^ S) := by rw [h1]
    _ = (1 - ξ / x) ^ N * (Q.eval (x / q) / (x / q) ^ S) +
          ω⁻¹ * q ^ S * (ξ - 1 / x) ^ N * (Q.eval (q * x) / (q * x) ^ S) := by
        rw [← hfac1, ← hfac2, mul_pow, div_pow]
        have hxS : x ^ S ≠ 0 := pow_ne_zero S hx
        have hqS0 : q ^ S ≠ 0 := pow_ne_zero S hq
        have hnxN : (-x) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hx)
        field_simp [hq, hω, hxS, hqS0, hnxN]
        ring

/-- Existence and uniqueness of the auxiliary transfer-matrix polynomial $t(x)$ solving
Baxter's $TQ$-equation (`BaxterTQEquation`) for a separable polynomial $Q \in \mathbb{C}[X]$
of degree $S$ with $Q(0) = 1$ satisfying the Bethe-Ansatz equations (`BetheAnsatzEquations`). -/
theorem existsUnique_isTransferMatrix_baxterTQEquation_of_betheAnsatzEquations {N S : ℕ}
    (hN : 1 ≤ N) {q ξ ω : ℂ} (hq : q ≠ 0) {Q : Polynomial ℂ} (hQdeg : Q.natDegree = S)
    (hQ0 : Q.eval 0 = 1) (hsep : Q.Separable) (hBAE : BetheAnsatzEquations Q q ξ ω N S) :
    ∃! t : Polynomial ℂ, IsTransferMatrix N S q ξ ω t ∧ BaxterTQEquation t Q q ξ ω N S := by
  obtain ⟨t, ht, hTQ⟩ :=
    (exists_isTransferMatrix_baxterTQEquation_iff_betheAnsatzEquations hN hq hQdeg hQ0 hsep).mpr
      hBAE
  refine ⟨t, ⟨ht, hTQ⟩, fun t' ⟨_, hTQ'⟩ ↦ ?_⟩
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
  have hmul : t' * Q = t * Q := by
    apply Polynomial.funext
    intro x
    rw [eval_mul, eval_mul, hTQ' x, hTQ x]
  exact mul_right_cancel₀ hQne hmul

/-- Injectivity of `mkTransferPoly` on interior coefficients
$c : \mathrm{Fin}\,(N - 1) \to \mathbb{C}$ for $1 \le N$. -/
theorem mkTransferPoly_injective {N S : ℕ} (hN : 1 ≤ N) (q ξ ω : ℂ) :
    Function.Injective (mkTransferPoly N S q ξ ω) := by
  intro c₁ c₂ hc
  ext i
  have hcoeff : ∀ c : Fin (N - 1) → ℂ,
      (mkTransferPoly N S q ξ ω c).coeff (i.val + 1) = c i := by
    intro c
    have hi1 : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
    have hiN : i.val + 1 ≠ N := by omega
    rw [mkTransferPoly_def, coeff_add, coeff_add, coeff_C, ite_eq_right hi1, zero_add,
      finsetSum_coeff]
    have hsum : ∑ j : Fin (N - 1), (C (c j) * X ^ (j.val + 1)).coeff (i.val + 1) = c i := by
      rw [Finset.sum_eq_single i]
      · rw [coeff_C_mul_X_pow]
        simp
      · intro j _ hj
        rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        intro heq
        exact False.elim (hj (Fin.ext (by omega)))
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    rw [hsum, coeff_C_mul_X_pow, ite_eq_right hiN, add_zero]
  rw [← hcoeff c₁, ← hcoeff c₂, hc]

/-- Given chain length $N \ge 1$, $q \ne 0$, and $S$ pairwise distinct nonzero Bethe roots
$w_0, \dots, w_{S-1} \in \mathbb{C} \setminus \{0\}$ solving the $S$-equation Bethe-Ansatz
system `\eqref{BAE}` for $Q(x) = \prod_{j=0}^{S-1} (1 - x / w_j)$, $Q$ has degree $S$,
$Q(0) = 1$, $Q$ is separable, and there exists a unique auxiliary transfer-matrix polynomial
$t(x)$ solving Baxter's $TQ$-equation (`BaxterTQEquation`). -/
theorem existsUnique_isTransferMatrix_baxterTQEquation_of_betheRoots {N S : ℕ} (hN : 1 ≤ N)
    {q ξ ω : ℂ} (hq : q ≠ 0) {w : Fin S → ℂ} (hw_ne : ∀ j : Fin S, w j ≠ 0)
    (hw_inj : Function.Injective w)
    (hBAE_roots :
      let Q : Polynomial ℂ := ∏ j : Fin S, (1 - C (w j)⁻¹ * X)
      ∀ j : Fin S,
        (1 - ξ * w j) ^ N * Q.eval (q * w j) +
          ω * q ^ S * (ξ - w j) ^ N * Q.eval (w j / q) = 0) :
    let Q : Polynomial ℂ := ∏ j : Fin S, (1 - C (w j)⁻¹ * X)
    Q.natDegree = S ∧ Q.eval 0 = 1 ∧ Q.Separable ∧
      ∃! t : Polynomial ℂ, IsTransferMatrix N S q ξ ω t ∧ BaxterTQEquation t Q q ξ ω N S := by
  set Q : Polynomial ℂ := ∏ j : Fin S, (1 - C (w j)⁻¹ * X)
  have hQ0 : Q.eval 0 = 1 := by
    simp [Q, eval_prod]
  have hfac : ∀ j : Fin S, (1 - C (w j)⁻¹ * X : Polynomial ℂ) =
      C (-(w j)⁻¹) * (X - C (w j)) := fun j ↦ by
    have hmul : C (-(w j)⁻¹) * (X - C (w j)) = 1 - C (w j)⁻¹ * X := by
      rw [mul_sub, ← map_mul C, neg_mul, inv_mul_cancel₀ (hw_ne j), map_neg C, map_neg C,
        map_one C]
      ring
    exact hmul.symm
  set c : ℂ := ∏ j : Fin S, -(w j)⁻¹
  have hc_ne : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (inv_ne_zero (hw_ne j))
  have hQ_eq : Q = C c * ∏ j : Fin S, (X - C (w j)) := by
    rw [show Q = ∏ j : Fin S, (C (-(w j)⁻¹) * (X - C (w j))) from
      Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_mul_distrib, ← map_prod]
  have hQdeg : Q.natDegree = S := by
    rw [hQ_eq, natDegree_C_mul hc_ne, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_fin]
  have hsep : Q.Separable := by
    rw [hQ_eq]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit hc_ne))
      (separable_prod_X_sub_C_iff.mpr hw_inj)
  have hBAE : BetheAnsatzEquations Q q ξ ω N S := by
    intro x hx
    rw [show Q = ∏ j : Fin S, (1 - C (w j)⁻¹ * X) from rfl, eval_prod,
      Finset.prod_eq_zero_iff] at hx
    obtain ⟨j, _, hj⟩ := hx
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hj
    have hxw : x = w j := by
      have h1 : (w j)⁻¹ * x = 1 := (sub_eq_zero.mp hj).symm
      calc x = w j * ((w j)⁻¹ * x) := by
            rw [← mul_assoc, mul_inv_cancel₀ (hw_ne j), one_mul]
        _ = w j * 1 := by rw [h1]
        _ = w j := mul_one _
    rw [hxw]
    exact hBAE_roots j
  exact ⟨hQdeg, hQ0, hsep,
    existsUnique_isTransferMatrix_baxterTQEquation_of_betheAnsatzEquations
      hN hq hQdeg hQ0 hsep hBAE⟩

end Papers.arxiv_2303_17729
