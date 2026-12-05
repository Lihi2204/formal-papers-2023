module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03857.LimitLaws
public import Papers.arxiv_2308_03857.Seeds
public import PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Binary $m$-ary Hooking Network Example (`loopedK4Seed`, $m = 2$) and Covariance Appendix

This module formalizes Section 5.4 and the Appendix of Bhutani, Kalpathy, and Mahmoud
(`arXiv:2308.03857v1`, lines
1827--2079), treating the binary (`m = 2`) hooking network grown from `loopedK4Seed` (`K₄` with
two self-loops at vertex `2`, distinct seed degrees `3` and `7`, multiplicities `(3, 1)`, hook
degree `3`, and six distinct admissible degrees `3, 7, 6, 10, 9, 13`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Exact parameters, replacement matrix, Lyapunov covariance `Q₄`, draw covariance `Q_Y`, and
   `6 × 6` degree covariance `Σ₆`**: verifies `θ = 5`, the `4 × 4` replacement matrix `A`,
   `(Aᵀ)⁻¹`, principal eigenvector `v₁ = (12/21, 6/21, 2/21, 1/21)ᵀ`, the corrected limiting
   degree density vector `D* = (1/21) • (30, 15, 10, 5, 2, 1)ᵀ` (summing to `3 = τ₀ - 1`), the
   10 upper-triangular linear equations of Mahmoud's continuous Lyapunov equation, `Q₄`, `Q_Y`,
   and the full `6 × 6` positive semidefinite degree covariance `Σ₆` together with all Appendix
   block entries.
2. **Strong law, `6 × 6` Gaussian CLT, and statement discrepancies**: links plain multigraph vertex
   degree counts `D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10}, D_{n,9}, D_{n,13}` to
   `h.hookingState.degreeVec`, establishes the `6`-dimensional SLLN and Gaussian CLT on
   `hookingNetworkMeasure`, and refutes the unscaled printed limit `(1/21) • (60, 30, 10, 5, 2, 1)ᵀ`
   (lines 1851--1858) and missing-`n` centering (line 1870).
3. **Pathwise Appendix identities, `Fig:extended` witness, and
   disproof (`main.tex:2065`)**: proves every pathwise relation along `NetworkHistory
   loopedK4Seed 2 n`, including `X_{n,1} = 2 D_{n,3} = 2 Y_{n,1} + 4 Y_{n,2} + 4 Y_{n,3} +
   4 Y_{n,4} + 6`, `X_{n,2} = 2 D_{n,7} = 2 Y_{n,1} + 2 Y_{n,3} + 2 Y_{n,4} + 2`, `X_{n,3} =
   D_{n,6} = Y_{n,1} - Y_{n,3}`, `X_{n,4} = D_{n,10} = Y_{n,2} - Y_{n,4}`, `D_{n,9} = Y_{n,3}`,
   `D_{n,13} = Y_{n,4}`, `Yₙ = (Aᵀ)⁻¹ (Xₙ - X₀)`, `X_{n,3} + X_{n,4} = Y_{n,1} + Y_{n,2} -
   Y_{n,3} - Y_{n,4}`, and total-vertex/virtual conservation, constructs an explicit 4-step
   witness matching Figure 3 (`\label{Fig:extended}`, `main.tex:442--657`), and disproves the
   misprinted formula `2 Y_{n,1} + 2 Y_{n,1} + 2 Y_{n,1} + 2` at `main.tex:2065` via an explicit
   `1`-step history.

## Main declarations

* `Papers.arxiv_2308_03857.loopedK4BinaryReplacement`,
  `Papers.arxiv_2308_03857.loopedK4BinaryInvTranspose`,
  `Papers.arxiv_2308_03857.loopedK4BinaryVirtualCov`,
  `Papers.arxiv_2308_03857.loopedK4BinaryDrawCov`,
  `Papers.arxiv_2308_03857.loopedK4BinaryDegreeCov`: explicit rational matrices for Section 5.4
  and the Appendix.
* `Papers.arxiv_2308_03857.loopedK4Binary_lyapunov_ten_equations`,
  `Papers.arxiv_2308_03857.loopedK4Seed_binary_covs`: verification of `θ = 5`, `A`, `(Aᵀ)⁻¹`,
  `v₁`, `D*`, the 10 Lyapunov equations, `Q₄`, `Q_Y`, and `Σ₆`.
* `Papers.arxiv_2308_03857.loopedK4BinaryPlainDegreeCount`,
  `Papers.arxiv_2308_03857.loopedK4Seed_binary_plain_slln_and_clt`,
  `Papers.arxiv_2308_03857.loopedK4Seed_binary_printed_limit_disproof`,
  `Papers.arxiv_2308_03857.loopedK4Seed_binary_clt_uncentered_disproof`: `6 × 6` plain-degree
  SLLN/CLT and discrepancy disproofs for Section 5.4.
* `Papers.arxiv_2308_03857.loopedK4Seed_binary_pathwise_relations`,
  `Papers.arxiv_2308_03857.loopedK4Seed_binary_line2065_disproof`,
  `Papers.arxiv_2308_03857.loopedK4Seed_binary_fig_extended_witness`: Appendix pathwise
  identities, disproof of `main.tex:2065`, and 4-step Figure 3 witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 1.1 (`\label{Fig:extended}`, lines 442--657):
  `loopedK4Seed_binary_fig_extended_witness`.
* Section 5.4 (`\label{Subsec:binary}`, lines 1827--1895): `loopedK4BinaryReplacement`,
  `loopedK4BinaryDegreeCov`, `loopedK4Seed_binary_covs`,
  `loopedK4Seed_binary_plain_slln_and_clt`, `loopedK4Seed_binary_printed_limit_disproof`,
  `loopedK4Seed_binary_clt_uncentered_disproof`.
* Appendix (lines 1903--2079): `loopedK4Binary_lyapunov_ten_equations`,
  `loopedK4BinaryVirtualCov`, `loopedK4BinaryDrawCov`,
  `loopedK4Seed_binary_pathwise_relations`, `loopedK4Seed_binary_line2065_disproof`.

## Formalization notes

Statement discrepancies in `main.tex` (`arXiv:2308.03857v1`), formally refuted and repaired:
1. Section 5.4 (lines 1851--1858 and 1870--1876) omits the `1 / (m - s)` factor on active block
   `s = 0` (printing `(60, 30, 10, 5, 2, 1)/21` instead of `(30, 15, 10, 5, 2, 1)/21`), and line
   1870 omits `n` before the centering mean (`loopedK4Seed_binary_printed_limit_disproof`,
   `loopedK4Seed_binary_clt_uncentered_disproof`).
2. Appendix (line 2065) misprints `X_{n,2} = 2 Y_{n,1} + 2 Y_{n,3} + 2 Y_{n,4} + 2` (correctly
   given at line 2025) as `2 Y_{n,1} + 2 Y_{n,1} + 2 Y_{n,1} + 2`
   (`loopedK4Seed_binary_line2065_disproof`).
-/

public section

namespace Papers.arxiv_2308_03857

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Explicit Section 5.4 Matrices, Index Helpers, and Plain Degree Counts -/

section BinaryDefs

private lemma sum_prod_k4_bin {α : Type*} [AddCommMonoid α]
    (f : Fin 2 × Fin 2 → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ j : Fin 2, f (0, j)) + ∑ j : Fin 2, f (1, j) = _
  simp only [Fin.sum_univ_two]; ac_rfl

private lemma sum_prod6_k4_bin {α : Type*} [AddCommMonoid α]
    (f : Fin 3 × Fin 2 → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) + f (2, 0) + f (2, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  change (∑ j : Fin 2, f (0, j)) + (∑ j : Fin 2, f (1, j)) + ∑ j : Fin 2, f (2, j) = _
  simp only [Fin.sum_univ_two]; ac_rfl

private lemma sum_prod6_k4_state {α : Type*} [AddCommMonoid α]
    (f : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) + f (2, 0) + f (2, 1) := by
  have h : ∑ p : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees, f p =
      ∑ p : Fin 3 × Fin 2, f (p.1, ⟨p.2.val, by
        rw [loopedK4Seed_numDistinctDegrees]; exact p.2.isLt⟩) :=
    Fintype.sum_equiv (Equiv.prodCongr (finCongr rfl)
      (finCongr loopedK4Seed_numDistinctDegrees.symm)) _ _ (fun ⟨_, _⟩ ↦ rfl)
  rw [h, sum_prod6_k4_bin]
  rfl

/-- `4 × 4` replacement matrix `A` for the binary `loopedK4Seed` network (`m = 2`,
`main.tex:1840--1843`), indexed on `Fin 2 × Fin 2` matching `(s, j)`. -/
def loopedK4BinaryReplacement : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q : Fin 2 × Fin 2 ↦
    match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
    | 0, 0 => 2 | 0, 1 => 2 | 0, 2 => 1
    | 1, 0 => 4 | 1, 3 => 1
    | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => -1
    | 3, 0 => 4 | 3, 1 => 2 | 3, 3 => -1
    | _, _ => 0

theorem loopedK4BinaryReplacement_def :
    loopedK4BinaryReplacement = Matrix.of fun p q : Fin 2 × Fin 2 ↦
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => 2 | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 4 | 1, 3 => 1
      | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => -1
      | 3, 0 => 4 | 3, 1 => 2 | 3, 3 => -1
      | _, _ => 0 := by rfl

@[simp]
theorem loopedK4BinaryReplacement_apply (p q : Fin 2 × Fin 2) :
    loopedK4BinaryReplacement p q =
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => 2 | 0, 1 => 2 | 0, 2 => 1
      | 1, 0 => 4 | 1, 3 => 1
      | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => -1
      | 3, 0 => 4 | 3, 1 => 2 | 3, 3 => -1
      | _, _ => 0 := by rfl

/-- Explicit `4 × 4` inverse transpose `(Aᵀ)⁻¹` for the binary `loopedK4Seed` network
(`m = 2`, `main.tex:1978--1990`). -/
noncomputable def loopedK4BinaryInvTranspose : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q : Fin 2 × Fin 2 ↦
    match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
    | 0, 0 => -1 / 10 | 0, 1 => 2 / 5   | 0, 2 => 2 / 5  | 0, 3 => 2 / 5
    | 1, 0 => 1 / 5   | 1, 1 => -3 / 10 | 1, 2 => 1 / 5  | 1, 3 => 1 / 5
    | 2, 0 => -1 / 10 | 2, 1 => 2 / 5   | 2, 2 => -3 / 5 | 2, 3 => 2 / 5
    | 3, 0 => 1 / 5   | 3, 1 => -3 / 10 | 3, 2 => 1 / 5  | 3, 3 => -4 / 5
    | _, _ => 0

theorem loopedK4BinaryInvTranspose_def :
    loopedK4BinaryInvTranspose = Matrix.of fun p q : Fin 2 × Fin 2 ↦
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => -1 / 10 | 0, 1 => 2 / 5   | 0, 2 => 2 / 5  | 0, 3 => 2 / 5
      | 1, 0 => 1 / 5   | 1, 1 => -3 / 10 | 1, 2 => 1 / 5  | 1, 3 => 1 / 5
      | 2, 0 => -1 / 10 | 2, 1 => 2 / 5   | 2, 2 => -3 / 5 | 2, 3 => 2 / 5
      | 3, 0 => 1 / 5   | 3, 1 => -3 / 10 | 3, 2 => 1 / 5  | 3, 3 => -4 / 5
      | _, _ => 0 := by rfl

@[simp]
theorem loopedK4BinaryInvTranspose_apply (p q : Fin 2 × Fin 2) :
    loopedK4BinaryInvTranspose p q =
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => -1 / 10 | 0, 1 => 2 / 5   | 0, 2 => 2 / 5  | 0, 3 => 2 / 5
      | 1, 0 => 1 / 5   | 1, 1 => -3 / 10 | 1, 2 => 1 / 5  | 1, 3 => 1 / 5
      | 2, 0 => -1 / 10 | 2, 1 => 2 / 5   | 2, 2 => -3 / 5 | 2, 3 => 2 / 5
      | 3, 0 => 1 / 5   | 3, 1 => -3 / 10 | 3, 2 => 1 / 5  | 3, 3 => -4 / 5
      | _, _ => 0 := by rfl

/-- `4 × 4` Mahmoud asymptotic covariance `Q₄` of `Xₙ` (`main.tex:1946--1951`). -/
noncomputable def loopedK4BinaryVirtualCov : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (5 / 441 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 2 ↦
    match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
    | 0, 0 => (48 : ℝ) | 0, 1 => -32 | 0, 2 => -27 | 0, 3 => 11
    | 1, 0 => -32      | 1, 1 => 40  | 1, 2 => 11  | 1, 3 => -19
    | 2, 0 => -27      | 2, 1 => 11  | 2, 2 => 20  | 2, 3 => -4
    | 3, 0 => 11       | 3, 1 => -19 | 3, 2 => -4  | 3, 3 => 12
    | _, _ => 0

theorem loopedK4BinaryVirtualCov_def :
    loopedK4BinaryVirtualCov = (5 / 441 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 2 ↦
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => (48 : ℝ) | 0, 1 => -32 | 0, 2 => -27 | 0, 3 => 11
      | 1, 0 => -32      | 1, 1 => 40  | 1, 2 => 11  | 1, 3 => -19
      | 2, 0 => -27      | 2, 1 => 11  | 2, 2 => 20  | 2, 3 => -4
      | 3, 0 => 11       | 3, 1 => -19 | 3, 2 => -4  | 3, 3 => 12
      | _, _ => 0 := by rfl

@[simp]
theorem loopedK4BinaryVirtualCov_apply (p q : Fin 2 × Fin 2) :
    loopedK4BinaryVirtualCov p q = (5 / 441 : ℝ) *
      (match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => (48 : ℝ) | 0, 1 => -32 | 0, 2 => -27 | 0, 3 => 11
        | 1, 0 => -32      | 1, 1 => 40  | 1, 2 => 11  | 1, 3 => -19
        | 2, 0 => -27      | 2, 1 => 11  | 2, 2 => 20  | 2, 3 => -4
        | 3, 0 => 11       | 3, 1 => -19 | 3, 2 => -4  | 3, 3 => 12
        | _, _ => 0) := by
  dsimp only [loopedK4BinaryVirtualCov]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rfl

/-- `4 × 4` asymptotic draw covariance `Q_Y = (Aᵀ)⁻¹ Q₄ ((Aᵀ)⁻¹)ᵀ` (`main.tex:2001--2006`). -/
noncomputable def loopedK4BinaryDrawCov : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (5 / 882 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 2 ↦
    match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
    | 0, 0 => (24 : ℝ) | 0, 1 => -16 | 0, 2 => -3 | 0, 3 => -5
    | 1, 0 => -16      | 1, 1 => 20  | 1, 2 => -5 | 1, 3 => 1
    | 2, 0 => -3       | 2, 1 => -5  | 2, 2 => 10 | 2, 3 => -2
    | 3, 0 => -5       | 3, 1 => 1   | 3, 2 => -2 | 3, 3 => 6
    | _, _ => 0

theorem loopedK4BinaryDrawCov_def :
    loopedK4BinaryDrawCov = (5 / 882 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 2 ↦
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => (24 : ℝ) | 0, 1 => -16 | 0, 2 => -3 | 0, 3 => -5
      | 1, 0 => -16      | 1, 1 => 20  | 1, 2 => -5 | 1, 3 => 1
      | 2, 0 => -3       | 2, 1 => -5  | 2, 2 => 10 | 2, 3 => -2
      | 3, 0 => -5       | 3, 1 => 1   | 3, 2 => -2 | 3, 3 => 6
      | _, _ => 0 := by rfl

@[simp]
theorem loopedK4BinaryDrawCov_apply (p q : Fin 2 × Fin 2) :
    loopedK4BinaryDrawCov p q = (5 / 882 : ℝ) *
      (match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => (24 : ℝ) | 0, 1 => -16 | 0, 2 => -3 | 0, 3 => -5
        | 1, 0 => -16      | 1, 1 => 20  | 1, 2 => -5 | 1, 3 => 1
        | 2, 0 => -3       | 2, 1 => -5  | 2, 2 => 10 | 2, 3 => -2
        | 3, 0 => -5       | 3, 1 => 1   | 3, 2 => -2 | 3, 3 => 6
        | _, _ => 0) := by
  dsimp only [loopedK4BinaryDrawCov]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rfl

/-- `6 × 6` asymptotic degree covariance `Σ₆` for binary `loopedK4Seed` (`main.tex:1887--1894`),
indexed on `Fin 3 × Fin 2` (admissible degrees `3, 7, 6, 10, 9, 13`). -/
noncomputable def loopedK4BinaryDegreeCov : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  (5 / 882 : ℝ) • Matrix.of fun p q : Fin 3 × Fin 2 ↦
    match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
    | 0, 0 => (24 : ℝ) | 0, 1 => -16 | 0, 2 => -27 | 0, 3 => 11  | 0, 4 => 3   | 0, 5 => 5
    | 1, 0 => -16      | 1, 1 => 20  | 1, 2 => 11  | 1, 3 => -19 | 1, 4 => 5   | 1, 5 => -1
    | 2, 0 => -27      | 2, 1 => 11  | 2, 2 => 40  | 2, 3 => -8  | 2, 4 => -13 | 2, 5 => -3
    | 3, 0 => 11       | 3, 1 => -19 | 3, 2 => -8  | 3, 3 => 24  | 3, 4 => -3  | 3, 5 => -5
    | 4, 0 => 3        | 4, 1 => 5   | 4, 2 => -13 | 4, 3 => -3  | 4, 4 => 10  | 4, 5 => -2
    | 5, 0 => 5        | 5, 1 => -1  | 5, 2 => -3  | 5, 3 => -5  | 5, 4 => -2  | 5, 5 => 6
    | _, _ => 0

theorem loopedK4BinaryDegreeCov_def :
    loopedK4BinaryDegreeCov = (5 / 882 : ℝ) • Matrix.of fun p q : Fin 3 × Fin 2 ↦
      match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
      | 0, 0 => (24 : ℝ) | 0, 1 => -16 | 0, 2 => -27 | 0, 3 => 11  | 0, 4 => 3   | 0, 5 => 5
      | 1, 0 => -16      | 1, 1 => 20  | 1, 2 => 11  | 1, 3 => -19 | 1, 4 => 5   | 1, 5 => -1
      | 2, 0 => -27      | 2, 1 => 11  | 2, 2 => 40  | 2, 3 => -8  | 2, 4 => -13 | 2, 5 => -3
      | 3, 0 => 11       | 3, 1 => -19 | 3, 2 => -8  | 3, 3 => 24  | 3, 4 => -3  | 3, 5 => -5
      | 4, 0 => 3        | 4, 1 => 5   | 4, 2 => -13 | 4, 3 => -3  | 4, 4 => 10  | 4, 5 => -2
      | 5, 0 => 5        | 5, 1 => -1  | 5, 2 => -3  | 5, 3 => -5  | 5, 4 => -2  | 5, 5 => 6
      | _, _ => 0 := by rfl

@[simp]
theorem loopedK4BinaryDegreeCov_apply (p q : Fin 3 × Fin 2) :
    loopedK4BinaryDegreeCov p q = (5 / 882 : ℝ) *
      (match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => (24 : ℝ) | 0, 1 => -16 | 0, 2 => -27 | 0, 3 => 11  | 0, 4 => 3   | 0, 5 => 5
        | 1, 0 => -16      | 1, 1 => 20  | 1, 2 => 11  | 1, 3 => -19 | 1, 4 => 5   | 1, 5 => -1
        | 2, 0 => -27      | 2, 1 => 11  | 2, 2 => 40  | 2, 3 => -8  | 2, 4 => -13 | 2, 5 => -3
        | 3, 0 => 11       | 3, 1 => -19 | 3, 2 => -8  | 3, 3 => 24  | 3, 4 => -3  | 3, 5 => -5
        | 4, 0 => 3        | 4, 1 => 5   | 4, 2 => -13 | 4, 3 => -3  | 4, 4 => 10  | 4, 5 => -2
        | 5, 0 => 5        | 5, 1 => -1  | 5, 2 => -3  | 5, 3 => -5  | 5, 4 => -2  | 5, 5 => 6
        | _, _ => 0) := by
  dsimp only [loopedK4BinaryDegreeCov]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rfl

/-- Plain multigraph vertex-degree counts
`(D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10}, D_{n,9}, D_{n,13})` in `h.graph` for `loopedK4Seed`
(`m = 2`). -/
noncomputable def loopedK4BinaryPlainDegreeCount {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n) :
    Fin 6 → ℝ :=
  fun i ↦ ((Finset.univ.filter fun u : NetworkVertex loopedK4Seed n ↦
    h.graph.degree u = (![3, 7, 6, 10, 9, 13] : Fin 6 → ℕ) i).card : ℝ)

theorem loopedK4BinaryPlainDegreeCount_def {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n) :
    loopedK4BinaryPlainDegreeCount h = fun i ↦
      ((Finset.univ.filter fun u : NetworkVertex loopedK4Seed n ↦
        h.graph.degree u = (![3, 7, 6, 10, 9, 13] : Fin 6 → ℕ) i).card : ℝ) := by rfl

@[simp]
theorem loopedK4BinaryPlainDegreeCount_apply {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n)
    (i : Fin 6) :
    loopedK4BinaryPlainDegreeCount h i =
      ((Finset.univ.filter fun u : NetworkVertex loopedK4Seed n ↦
        h.graph.degree u = (![3, 7, 6, 10, 9, 13] : Fin 6 → ℕ) i).card : ℝ) := by rfl

end BinaryDefs

/-! ### 2. Section 5.4 Parameters, Lyapunov Equations, Covariances, and SLLN/CLT -/

section BinaryAsymptotics

private lemma binary_asymptoticVirtualCov_eq {V E : Type*} (S : HookingSeed V E)
    (htau2 : 2 ≤ S.tau0) (hne : ¬ (2 = 1 ∧ S.tau0 = 2))
    (Q : Matrix (Fin 2 × Fin S.numDistinctDegrees) (Fin 2 × Fin S.numDistinctDegrees) ℝ)
    (hrow : ∀ p, ∑ q, Q p q = 0) (hcol : ∀ q, ∑ p, Q p q = 0)
    (hlyap : balanceFactor (R := ℝ) S.mult 2 • Q =
      (replacementMatrix (R := ℝ) S.mult S.hookIdx 2)ᵀ * Q +
        Q * replacementMatrix (R := ℝ) S.mult S.hookIdx 2 +
        balanceFactor (R := ℝ) S.mult 2 • ProbabilityTheory.urnStepCovMatrix
          (replacementMatrix (R := ℝ) S.mult S.hookIdx 2)
          (principalEigenvector S.mult S.hookIdx 2)) :
    asymptoticVirtualCov S 2 (by decide) = Q := by
  rw [asymptoticVirtualCov_def]
  exact (ProbabilityTheory.eq_urnAsymptoticCov_of_lyapunov
    (replacementMatrix (R := ℝ) S.mult S.hookIdx 2) Q
    (replacementMatrix_rowSum S.mult S.hookIdx (by decide))
    (balanceFactor_pos_of_ne S.mult (by decide) (S.tau0_def ▸ htau2) (S.tau0_def ▸ hne))
    (sum_principalEigenvector S.mult S.hookIdx (by decide) (S.tau0_def ▸ htau2))
    (fun _ hz ↦ re_lt_half_balanceFactor_of_aeval_urnZeroSumCLM S htau2 (by decide) hne _ hz)
    hrow hcol hlyap).symm

private lemma loopedK4Binary_stepCov :
    5 • ProbabilityTheory.urnStepCovMatrix loopedK4BinaryReplacement
        (fun p : Fin 2 × Fin 2 ↦
          match 2 * p.1.val + p.2.val with
          | 0 => 12 / 21 | 1 => 6 / 21 | 2 => 2 / 21 | _ => 1 / 21) =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦
        match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => 240 / 49  | 0, 1 => -160 / 49 | 0, 2 => -440 / 147 | 0, 3 => 200 / 147
        | 1, 0 => -160 / 49 | 1, 1 => 200 / 49  | 1, 2 => 200 / 147  | 1, 3 => -320 / 147
        | 2, 0 => -440 / 147 | 2, 1 => 200 / 147 | 2, 2 => 970 / 441 | 2, 3 => -250 / 441
        | 3, 0 => 200 / 147 | 3, 1 => -320 / 147 | 3, 2 => -250 / 441 | 3, 3 => 610 / 441
        | _, _ => 0 := by
  ext ⟨sr, jr⟩ ⟨sc, jc⟩
  fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.smul_apply, ProbabilityTheory.urnStepCovMatrix_def,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply, sum_prod_k4_bin, loopedK4BinaryReplacement_apply, Matrix.of_apply]
      norm_num

/-- Exact verification of the 10 upper-triangular linear equations (`main.tex:1922--1937`) arising
from `Aᵀ Q + Q A + 5 Aᵀ (diag(v₁) - v₁ v₁ᵀ) A - 5 Q = 0` for any symmetric `4 × 4` matrix `Q`
with `(q₁₁, q₁₂, q₁₃, q₁₄, q₂₂, q₂₃, q₂₄, q₃₃, q₃₄, q₄₄)`. -/
theorem loopedK4Binary_lyapunov_ten_equations
    (q11 q12 q13 q14 q22 q23 q24 q33 q34 q44 : ℝ) :
    let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun p q : Fin 2 × Fin 2 ↦
        match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => q11 | 0, 1 => q12 | 0, 2 => q13 | 0, 3 => q14
        | 1, 0 => q12 | 1, 1 => q22 | 1, 2 => q23 | 1, 3 => q24
        | 2, 0 => q13 | 2, 1 => q23 | 2, 2 => q33 | 2, 3 => q34
        | 3, 0 => q14 | 3, 1 => q24 | 3, 2 => q34 | 3, 3 => q44
        | _, _ => 0
    let v1 : Fin 2 × Fin 2 → ℝ := fun p ↦
      match 2 * p.1.val + p.2.val with | 0 => 12 / 21 | 1 => 6 / 21 | 2 => 2 / 21 | _ => 1 / 21
    let R := loopedK4BinaryReplacementᵀ * Q + Q * loopedK4BinaryReplacement +
      5 • ProbabilityTheory.urnStepCovMatrix loopedK4BinaryReplacement v1 - 5 • Q
    R (0, 0) (0, 0) = -q11 + 8 * q12 + 8 * q13 + 8 * q14 + 240 / 49 ∧
      R (0, 0) (0, 1) =
        2 * q11 + 2 * q13 + 2 * q14 - 3 * q12 + 4 * q22 + 4 * q23 + 4 * q24 - 160 / 49 ∧
      R (0, 0) (1, 0) = q11 - 4 * q13 + 4 * q23 + 4 * q33 + 4 * q34 - 440 / 147 ∧
      R (0, 0) (1, 1) = q12 - 4 * q14 + 4 * q24 + 4 * q34 + 4 * q44 + 200 / 147 ∧
      R (0, 1) (0, 1) = 4 * q12 + 4 * q23 + 4 * q24 - 5 * q22 + 200 / 49 ∧
      R (0, 1) (1, 0) = q12 - 6 * q23 + 2 * q13 + 2 * q33 + 2 * q34 + 200 / 147 ∧
      R (0, 1) (1, 1) = q22 - 6 * q24 + 2 * q14 + 2 * q34 + 2 * q44 - 320 / 147 ∧
      R (1, 0) (1, 0) = 2 * q13 - 7 * q33 + 970 / 441 ∧
      R (1, 0) (1, 1) = q23 - 7 * q34 + q14 - 250 / 441 ∧
      R (1, 1) (1, 1) = 2 * q24 - 7 * q44 + 610 / 441 := by
  intro Q v1 R
  have hs' : 5 • ProbabilityTheory.urnStepCovMatrix loopedK4BinaryReplacement v1 =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦
        match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => (240 / 49 : ℝ) | 0, 1 => -160 / 49 | 0, 2 => -440 / 147 | 0, 3 => 200 / 147
        | 1, 0 => -160 / 49      | 1, 1 => 200 / 49  | 1, 2 => 200 / 147  | 1, 3 => -320 / 147
        | 2, 0 => -440 / 147     | 2, 1 => 200 / 147 | 2, 2 => 970 / 441  | 2, 3 => -250 / 441
        | 3, 0 => 200 / 147      | 3, 1 => -320 / 147 | 3, 2 => -250 / 441 | 3, 3 => 610 / 441
        | _, _ => 0 := by
    dsimp only [v1]
    exact loopedK4Binary_stepCov
  have hR : ∀ a b, R a b =
      (loopedK4BinaryReplacementᵀ * Q + Q * loopedK4BinaryReplacement) a b +
        (5 • ProbabilityTheory.urnStepCovMatrix loopedK4BinaryReplacement v1) a b -
        (5 • Q) a b := fun a b ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hR, hs']
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        nsmul_eq_mul, sum_prod_k4_bin, loopedK4BinaryReplacement_apply, Matrix.of_apply, Q,
        Fin.val_zero, Fin.val_one]
      norm_num; ring

private lemma loopedK4Binary_invMulVirtual :
    loopedK4BinaryInvTranspose * loopedK4BinaryVirtualCov =
      (5 / 882 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 2 ↦
        match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => (-48 : ℝ) | 0, 1 => 32  | 0, 2 => 27  | 0, 3 => -11
        | 1, 0 => 32        | 1, 1 => -40 | 1, 2 => -11 | 1, 3 => 19
        | 2, 0 => 6         | 2, 1 => 10  | 2, 2 => -13 | 2, 3 => -3
        | 3, 0 => 10        | 3, 1 => -2  | 3, 2 => -3  | 3, 3 => -5
        | _, _ => 0 := by
  ext ⟨sr, jr⟩ ⟨sc, jc⟩
  fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, sum_prod_k4_bin,
        loopedK4BinaryInvTranspose_apply, loopedK4BinaryVirtualCov_apply, Matrix.of_apply,
        Fin.val_zero, Fin.val_one]
      norm_num

private lemma loopedK4Binary_drawCov_eq :
    loopedK4BinaryInvTranspose * loopedK4BinaryVirtualCov * loopedK4BinaryInvTransposeᵀ =
      loopedK4BinaryDrawCov := by
  rw [loopedK4Binary_invMulVirtual]
  ext ⟨sr, jr⟩ ⟨sc, jc⟩
  fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sum_prod_k4_bin, loopedK4BinaryInvTranspose_apply, loopedK4BinaryDrawCov_apply,
        Matrix.of_apply, Fin.val_zero, Fin.val_one]
      norm_num

private noncomputable def loopedK4BinaryDegreeMap : Matrix (Fin 3 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2) ↦
    match 2 * a.1.val + a.2.val, 2 * b.1.val + b.2.val with
    | 0, 0 => (1 / 2 : ℝ) | 1, 1 => 1 / 2
    | 2, 2 => 1           | 3, 3 => 1
    | 4, 0 => -1 / 10 | 4, 1 => 2 / 5  | 4, 2 => -3 / 5 | 4, 3 => 2 / 5
    | 5, 0 => 1 / 5   | 5, 1 => -3 / 10 | 5, 2 => 1 / 5  | 5, 3 => -4 / 5
    | _, _ => 0

@[simp]
private lemma loopedK4BinaryDegreeMap_apply (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2) :
    loopedK4BinaryDegreeMap a b =
      match 2 * a.1.val + a.2.val, 2 * b.1.val + b.2.val with
      | 0, 0 => (1 / 2 : ℝ) | 1, 1 => 1 / 2
      | 2, 2 => 1           | 3, 3 => 1
      | 4, 0 => -1 / 10 | 4, 1 => 2 / 5  | 4, 2 => -3 / 5 | 4, 3 => 2 / 5
      | 5, 0 => 1 / 5   | 5, 1 => -3 / 10 | 5, 2 => 1 / 5  | 5, 3 => -4 / 5
      | _, _ => 0 := rfl

private lemma loopedK4Binary_degreeMap_eq
    (hAinv : replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
      loopedK4BinaryInvTranspose) :
    (degreeMapMatrix loopedK4Seed 2 : Matrix (Fin 3 × Fin 2) (Fin 2 × Fin 2) ℝ) =
      loopedK4BinaryDegreeMap := by
  have hAinv' : ∀ (b d : ℕ) (hb : b < loopedK4Seed.numDistinctDegrees)
      (hd : d < loopedK4Seed.numDistinctDegrees) (hb2 : b < 2) (hd2 : d < 2)
      (a c : Fin 2), a = 1 →
      replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2
        (a, ⟨b, hb⟩) (c, ⟨d, hd⟩) =
      loopedK4BinaryInvTranspose (1, ⟨b, hb2⟩) (c, ⟨d, hd2⟩) := by
    rintro b d hb hd hb2 hd2 a c rfl
    have h := congrFun (congrFun hAinv (1, ⟨b, hb⟩)) (c, ⟨d, hd⟩)
    refine h.trans rfl
  have hR : ∀ (a : Fin (2 + 1)) (b c d : ℕ)
      (hb : b < loopedK4Seed.numDistinctDegrees) (hd : d < loopedK4Seed.numDistinctDegrees)
      (hb2 : b < 2) (hd2 : d < 2) (hc : c < 2),
      loopedK4BinaryDegreeMap (a, ⟨b, hb⟩) (⟨c, hc⟩, ⟨d, hd⟩) =
      loopedK4BinaryDegreeMap (a, ⟨b, hb2⟩) (⟨c, hc⟩, ⟨d, hd2⟩) :=
    fun _ _ _ _ _ _ _ _ _ ↦ rfl
  refine Matrix.ext fun ⟨sa, ja⟩ ⟨sb, jb⟩ ↦ ?_
  rcases ja with ⟨ja, hja⟩
  rcases sb with ⟨sb, hsb⟩
  rcases jb with ⟨jb, hjb⟩
  have hja2 : ja < 2 := by rw [← loopedK4Seed_numDistinctDegrees]; exact hja
  have hjb2 : jb < 2 := by rw [← loopedK4Seed_numDistinctDegrees]; exact hjb
  rw [degreeMapMatrix_def, Matrix.of_apply]
  refine Eq.trans ?_ (hR _ _ _ _ hja hjb hja2 hjb2 hsb).symm
  fin_cases sa
  · rcases (by omega : ja = 0 ∨ ja = 1) with rfl | rfl <;>
      rcases (by omega : sb = 0 ∨ sb = 1) with rfl | rfl <;>
      rcases (by omega : jb = 0 ∨ jb = 1) with rfl | rfl <;>
      · simp only [Nat.ofNat_pos, ↓reduceDIte, loopedK4BinaryDegreeMap_apply]
        norm_num
  · rcases (by omega : ja = 0 ∨ ja = 1) with rfl | rfl <;>
      rcases (by omega : sb = 0 ∨ sb = 1) with rfl | rfl <;>
      rcases (by omega : jb = 0 ∨ jb = 1) with rfl | rfl <;>
      · simp only [Nat.one_lt_ofNat, ↓reduceDIte, loopedK4BinaryDegreeMap_apply]
        norm_num
  · have hnot : ¬ (2 : ℕ) < 2 := by decide
    have h02 : (0 : ℕ) < 2 := by decide
    rcases (by omega : ja = 0 ∨ ja = 1) with rfl | rfl <;>
      rcases (by omega : sb = 0 ∨ sb = 1) with rfl | rfl <;>
      rcases (by omega : jb = 0 ∨ jb = 1) with rfl | rfl <;>
      · simp only [hnot, h02, ↓reduceDIte]
        refine (hAinv' _ _ hja hjb hja2 hjb2 _ _ rfl).trans ?_
        simp only [loopedK4BinaryInvTranspose_apply, loopedK4BinaryDegreeMap_apply]
        norm_num

private noncomputable def loopedK4BinaryDmMulVirtual : Matrix (Fin 3 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (5 / 882 : ℝ) • Matrix.of fun (p : Fin 3 × Fin 2) (q : Fin 2 × Fin 2) ↦
    match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
    | 0, 0 => (48 : ℝ) | 0, 1 => -32 | 0, 2 => -27 | 0, 3 => 11
    | 1, 0 => -32      | 1, 1 => 40  | 1, 2 => 11  | 1, 3 => -19
    | 2, 0 => -54      | 2, 1 => 22  | 2, 2 => 40  | 2, 3 => -8
    | 3, 0 => 22       | 3, 1 => -38 | 3, 2 => -8  | 3, 3 => 24
    | 4, 0 => 6        | 4, 1 => 10  | 4, 2 => -13 | 4, 3 => -3
    | 5, 0 => 10       | 5, 1 => -2  | 5, 2 => -3  | 5, 3 => -5
    | _, _ => 0

@[simp]
private lemma loopedK4BinaryDmMulVirtual_apply (p : Fin 3 × Fin 2) (q : Fin 2 × Fin 2) :
    loopedK4BinaryDmMulVirtual p q = (5 / 882 : ℝ) *
      (match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
        | 0, 0 => (48 : ℝ) | 0, 1 => -32 | 0, 2 => -27 | 0, 3 => 11
        | 1, 0 => -32      | 1, 1 => 40  | 1, 2 => 11  | 1, 3 => -19
        | 2, 0 => -54      | 2, 1 => 22  | 2, 2 => 40  | 2, 3 => -8
        | 3, 0 => 22       | 3, 1 => -38 | 3, 2 => -8  | 3, 3 => 24
        | 4, 0 => 6        | 4, 1 => 10  | 4, 2 => -13 | 4, 3 => -3
        | 5, 0 => 10       | 5, 1 => -2  | 5, 2 => -3  | 5, 3 => -5
        | _, _ => 0) := rfl

private lemma loopedK4Binary_dmMulVirtual :
    loopedK4BinaryDegreeMap * loopedK4BinaryVirtualCov = loopedK4BinaryDmMulVirtual := by
  ext ⟨sr, jr⟩ ⟨sc, jc⟩
  fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.mul_apply, sum_prod_k4_bin, loopedK4BinaryDegreeMap_apply,
        loopedK4BinaryVirtualCov_apply, loopedK4BinaryDmMulVirtual_apply,
        Fin.val_zero, Fin.val_one]
      norm_num

private lemma loopedK4Binary_degreeCov_row0 (jr : Fin 2) (sc : Fin 3) (jc : Fin 2) :
    (loopedK4BinaryDmMulVirtual * loopedK4BinaryDegreeMapᵀ) (0, jr) (sc, jc) =
      loopedK4BinaryDegreeCov (0, jr) (sc, jc) := by
  fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_prod_k4_bin,
        loopedK4BinaryDmMulVirtual_apply, loopedK4BinaryDegreeMap_apply,
        loopedK4BinaryDegreeCov_apply, Fin.val_zero, Fin.val_one]
      norm_num

private lemma loopedK4Binary_degreeCov_row1 (jr : Fin 2) (sc : Fin 3) (jc : Fin 2) :
    (loopedK4BinaryDmMulVirtual * loopedK4BinaryDegreeMapᵀ) (1, jr) (sc, jc) =
      loopedK4BinaryDegreeCov (1, jr) (sc, jc) := by
  fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_prod_k4_bin,
        loopedK4BinaryDmMulVirtual_apply, loopedK4BinaryDegreeMap_apply,
        loopedK4BinaryDegreeCov_apply, Fin.val_zero, Fin.val_one]
      norm_num

private lemma loopedK4Binary_degreeCov_row2 (jr : Fin 2) (sc : Fin 3) (jc : Fin 2) :
    (loopedK4BinaryDmMulVirtual * loopedK4BinaryDegreeMapᵀ) (2, jr) (sc, jc) =
      loopedK4BinaryDegreeCov (2, jr) (sc, jc) := by
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_prod_k4_bin,
        loopedK4BinaryDmMulVirtual_apply, loopedK4BinaryDegreeMap_apply,
        loopedK4BinaryDegreeCov_apply, Fin.val_zero, Fin.val_one, hv2]
      norm_num

private lemma loopedK4Binary_degreeCov_eq :
    loopedK4BinaryDegreeMap * loopedK4BinaryVirtualCov * loopedK4BinaryDegreeMapᵀ =
      loopedK4BinaryDegreeCov := by
  rw [loopedK4Binary_dmMulVirtual]
  ext ⟨sr, jr⟩ ⟨sc, jc⟩
  fin_cases sr
  · exact loopedK4Binary_degreeCov_row0 jr sc jc
  · exact loopedK4Binary_degreeCov_row1 jr sc jc
  · exact loopedK4Binary_degreeCov_row2 jr sc jc

/-- Exact Section 5.4 and Appendix algebraic & covariance invariants for binary `loopedK4Seed`
(`m = 2`): `θ = 5`, replacement matrix `A`, transposed inverse `(Aᵀ)⁻¹`, `v₁`, `D*` summing to
`3 = τ₀ - 1`, Mahmoud covariance `Q₄`, draw covariance `Q_Y`, full `6 × 6` degree covariance `Σ₆`,
and positive semidefiniteness of `Σ₆` (matching `main.tex:1840--2006`). -/
theorem loopedK4Seed_binary_covs :
    balanceFactor (R := ℝ) loopedK4Seed.mult 2 = 5 ∧
      replacementMatrix (R := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
        loopedK4BinaryReplacement ∧
      replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
        loopedK4BinaryInvTranspose ∧
      principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
        (fun p ↦ match 2 * p.1.val + p.2.val with
          | 0 => 12 / 21 | 1 => 6 / 21 | 2 => 2 / 21 | _ => 1 / 21) ∧
      (∀ p : Fin 3 × Fin 2,
        limitDegreeVec loopedK4Seed 2 p =
          ((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) (finProdFinEquiv p)) ∧
      (∑ p : Fin 3 × Fin 2, limitDegreeVec loopedK4Seed 2 p = 3 ∧
        (3 : ℝ) = (loopedK4Seed.tau0 : ℝ) - 1) ∧
      asymptoticVirtualCov loopedK4Seed 2 (by decide) = loopedK4BinaryVirtualCov ∧
      replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 *
          asymptoticVirtualCov loopedK4Seed 2 (by decide) *
          (replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2)ᵀ =
        loopedK4BinaryDrawCov ∧
      asymptoticDegreeCov loopedK4Seed 2 (by decide) = loopedK4BinaryDegreeCov ∧
      loopedK4BinaryDegreeCov.PosSemidef := by
  have hbal : balanceFactor (R := ℝ) loopedK4Seed.mult 2 = 5 := by
    rw [balanceFactor_def, ← Nat.cast_sum, ← loopedK4Seed.tau0_def, loopedK4Seed_tau0]; norm_num
  have hA : replacementMatrix (R := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
      loopedK4BinaryReplacement := by
    change replacementMatrix (R := ℝ) (![3, 1] : Fin 2 → ℕ) 0 2 = loopedK4BinaryReplacement
    ext ⟨sr, jr⟩ ⟨sc, jc⟩
    fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
      · simp only [replacementMatrix_apply, blockH_apply, blockHPrime_apply,
          loopedK4BinaryReplacement_apply, ↓reduceIte]
        norm_num
  have hAinv : replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
      loopedK4BinaryInvTranspose := by
    change replacementMatrixTransposeInv (F := ℝ) (![3, 1] : Fin 2 → ℕ) 0 2 =
      loopedK4BinaryInvTranspose
    ext ⟨sr, jr⟩ ⟨sc, jc⟩
    fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
      · simp only [replacementMatrixTransposeInv_apply, balanceFactor_def, Fin.sum_univ_two,
          loopedK4BinaryInvTranspose_apply, ↓reduceIte]
        norm_num
  have hv1 : principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 2 =
      (fun p ↦ match 2 * p.1.val + p.2.val with
        | 0 => 12 / 21 | 1 => 6 / 21 | 2 => 2 / 21 | _ => 1 / 21) := by
    change principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 = _
    ext ⟨s, j⟩
    fin_cases s <;> fin_cases j <;>
      · simp [principalEigenvector_apply, topSegment_apply, Fin.sum_univ_two]; norm_num
  have hlim0 : ∀ p : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees,
      limitDegreeVec loopedK4Seed 2 p =
        match p.1.val, p.2.val with
        | 0, 0 => 30 / 21 | 0, 1 => 15 / 21
        | 1, 0 => 10 / 21 | 1, 1 => 5 / 21
        | 2, 0 => 2 / 21  | 2, 1 => 1 / 21
        | _, _ => 0 := by
    rintro ⟨s, j⟩
    refine Fin.lastCases ?_ ?_ s
    · rw [limitDegreeVec_inactive loopedK4Seed (by decide : 0 < 2), hv1]
      fin_cases j <;> simp
    · intro s
      rw [limitDegreeVec_active, hbal, hv1]
      fin_cases s <;> fin_cases j <;> · simp; norm_num
  have hlim : ∀ p : Fin 3 × Fin 2,
      limitDegreeVec loopedK4Seed 2 p =
        ((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) (finProdFinEquiv p) := by
    rintro ⟨s, j⟩
    refine (hlim0 (s, j)).trans ?_
    fin_cases s
    · fin_cases j <;> (simp [finProdFinEquiv]; norm_num)
    · fin_cases j <;> (simp [finProdFinEquiv]; norm_num)
    · fin_cases j
      · simp [finProdFinEquiv]; norm_num
      · simp [finProdFinEquiv]
  have hsum : ∑ p : Fin 3 × Fin 2, limitDegreeVec loopedK4Seed 2 p = 3 ∧
      (3 : ℝ) = (loopedK4Seed.tau0 : ℝ) - 1 := by
    refine ⟨?_, by simp [loopedK4Seed_tau0]; norm_num⟩
    have heq : ∑ p : Fin 3 × Fin 2, limitDegreeVec loopedK4Seed 2 p =
        ∑ p : Fin 3 × Fin 2, ((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) (finProdFinEquiv p) :=
      Finset.sum_congr rfl fun p _ ↦ hlim p
    rw [heq, sum_prod6_k4_bin]
    simp [finProdFinEquiv]; norm_num
  have htau2 : 2 ≤ loopedK4Seed.tau0 := by rw [loopedK4Seed_tau0]; decide
  have hrow : ∀ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, loopedK4BinaryVirtualCov p q = 0 := by
    intro ⟨s, j⟩
    fin_cases s <;> fin_cases j <;> · simp [sum_prod_k4_bin]; norm_num
  have hcol : ∀ q : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2, loopedK4BinaryVirtualCov p q = 0 := by
    intro ⟨t, l⟩
    fin_cases t <;> fin_cases l <;> · simp [sum_prod_k4_bin]; norm_num
  have hQ4 : asymptoticVirtualCov loopedK4Seed 2 (by decide) = loopedK4BinaryVirtualCov := by
    refine binary_asymptoticVirtualCov_eq loopedK4Seed htau2 (by rintro ⟨h, _⟩; cases h)
      loopedK4BinaryVirtualCov hrow hcol ?_
    rw [hbal, hA, hv1]
    change (5 : ℝ) • loopedK4BinaryVirtualCov =
      loopedK4BinaryReplacementᵀ * loopedK4BinaryVirtualCov +
        loopedK4BinaryVirtualCov * loopedK4BinaryReplacement +
        (5 : ℝ) • ProbabilityTheory.urnStepCovMatrix loopedK4BinaryReplacement
          (fun p : Fin 2 × Fin 2 ↦
            match 2 * p.1.val + p.2.val with
            | 0 => 12 / 21 | 1 => 6 / 21 | 2 => 2 / 21 | _ => 1 / 21)
    have h5 : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ, (5 : ℝ) • M = 5 • M :=
      fun M ↦ by ext p q; simp [nsmul_eq_mul]
    have hstep : (5 : ℝ) • ProbabilityTheory.urnStepCovMatrix loopedK4BinaryReplacement
        (fun p : Fin 2 × Fin 2 ↦
          match 2 * p.1.val + p.2.val with
          | 0 => 12 / 21 | 1 => 6 / 21 | 2 => 2 / 21 | _ => 1 / 21) =
        Matrix.of fun p q : Fin 2 × Fin 2 ↦
          match 2 * p.1.val + p.2.val, 2 * q.1.val + q.2.val with
          | 0, 0 => (240 / 49 : ℝ) | 0, 1 => -160 / 49 | 0, 2 => -440 / 147 | 0, 3 => 200 / 147
          | 1, 0 => -160 / 49      | 1, 1 => 200 / 49  | 1, 2 => 200 / 147  | 1, 3 => -320 / 147
          | 2, 0 => -440 / 147     | 2, 1 => 200 / 147 | 2, 2 => 970 / 441  | 2, 3 => -250 / 441
          | 3, 0 => 200 / 147      | 3, 1 => -320 / 147 | 3, 2 => -250 / 441 | 3, 3 => 610 / 441
          | _, _ => 0 := (h5 _).trans loopedK4Binary_stepCov
    rw [h5, hstep]
    ext ⟨sr, jr⟩ ⟨sc, jc⟩
    fin_cases sr <;> fin_cases jr <;> fin_cases sc <;> fin_cases jc <;>
      · simp only [Matrix.smul_apply, nsmul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, sum_prod_k4_bin, loopedK4BinaryReplacement_apply,
          loopedK4BinaryVirtualCov_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one]
        norm_num
  have hQY : replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2 *
      asymptoticVirtualCov loopedK4Seed 2 (by decide) *
      (replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 2)ᵀ =
      loopedK4BinaryDrawCov := by
    rw [hAinv, hQ4]
    exact loopedK4Binary_drawCov_eq
  have hS6 : asymptoticDegreeCov loopedK4Seed 2 (by decide) = loopedK4BinaryDegreeCov := by
    rw [asymptoticDegreeCov_def, hQ4]
    let DM : Matrix (Fin 3 × Fin 2) (Fin 2 × Fin 2) ℝ := degreeMapMatrix loopedK4Seed 2
    change DM * loopedK4BinaryVirtualCov * DMᵀ = loopedK4BinaryDegreeCov
    have hDM : DM = loopedK4BinaryDegreeMap := loopedK4Binary_degreeMap_eq hAinv
    rw [hDM]
    exact loopedK4Binary_degreeCov_eq
  have hpsd : loopedK4BinaryDegreeCov.PosSemidef :=
    hS6 ▸ posSemidef_asymptoticDegreeCov loopedK4Seed htau2 (by decide)
      (by rintro ⟨h, _⟩; cases h)
  exact ⟨hbal, hA, hAinv, hv1, hlim, hsum, hQ4, hQY, hS6, hpsd⟩

/-- Exact verification of every scalar asymptotic variance and covariance entry stated in the
Appendix (`main.tex:1958--1970, 2039--2079`) inside `Σ₆ = asymptoticDegreeCov loopedK4Seed 2`. -/
theorem loopedK4Binary_appendix_cov_entries :
    loopedK4BinaryDegreeCov (0, 0) (0, 0) = 20 / 147 ∧
      loopedK4BinaryDegreeCov (0, 1) (0, 1) = 50 / 441 ∧
      loopedK4BinaryDegreeCov (1, 0) (1, 0) = 100 / 441 ∧
      loopedK4BinaryDegreeCov (1, 1) (1, 1) = 20 / 147 ∧
      loopedK4BinaryDegreeCov (0, 0) (0, 1) = -40 / 441 ∧
      loopedK4BinaryDegreeCov (0, 0) (1, 0) = -15 / 98 ∧
      loopedK4BinaryDegreeCov (0, 0) (1, 1) = 55 / 882 ∧
      loopedK4BinaryDegreeCov (0, 1) (1, 0) = 55 / 882 ∧
      loopedK4BinaryDegreeCov (0, 1) (1, 1) = -95 / 882 ∧
      loopedK4BinaryDegreeCov (1, 0) (1, 1) = -20 / 441 ∧
      loopedK4BinaryDegreeCov (1, 0) (2, 0) = -65 / 882 ∧
      loopedK4BinaryDegreeCov (1, 1) (2, 1) = -25 / 882 ∧
      loopedK4BinaryDegreeCov (0, 0) (2, 1) = 25 / 882 ∧
      loopedK4BinaryDegreeCov (0, 0) (2, 0) = 5 / 294 ∧
      loopedK4BinaryDegreeCov (0, 1) (2, 0) = 25 / 882 ∧
      loopedK4BinaryDegreeCov (0, 1) (2, 1) = -5 / 882 ∧
      loopedK4BinaryDegreeCov (2, 0) (1, 1) = -5 / 294 ∧
      loopedK4BinaryDegreeCov (1, 0) (2, 1) = -5 / 294 ∧
      loopedK4BinaryDegreeCov (2, 0) (2, 0) = 25 / 441 ∧
      loopedK4BinaryDegreeCov (2, 0) (2, 1) = -5 / 441 ∧
      loopedK4BinaryDegreeCov (2, 1) (2, 1) = 5 / 147 := by
  simp; norm_num

/-- Strong law and `6 × 6` multivariate Gaussian CLT for plain multigraph degree counts
`(D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10}, D_{n,9}, D_{n,13})` in the binary `loopedK4Seed` network
(`m = 2`, Section 5.4, `main.tex:1844--1894`). -/
theorem loopedK4Seed_binary_plain_slln_and_clt :
    (∀ {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n) (p : Fin 3 × Fin 2),
      loopedK4BinaryPlainDegreeCount h (finProdFinEquiv p) = h.hookingState.degreeVec p) ∧
    (∀ᵐ ω ∂hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
        (by decide : 0 < 2),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • loopedK4BinaryPlainDegreeCount (ω n)) atTop
        (𝓝 ((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]))) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace loopedK4Seed 2) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun i : Fin 6 ↦
          loopedK4BinaryPlainDegreeCount (ω n) i -
            (n : ℝ) * (((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) i)))
      atTop (id : EuclideanSpace ℝ (Fin 6) → _)
      (fun _ ↦ hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
        (by decide : 0 < 2))
      (multivariateGaussian 0
        (Matrix.reindex finProdFinEquiv finProdFinEquiv loopedK4BinaryDegreeCov)) := by
  have ha00 : loopedK4Seed.admissibleDegree 0 0 = 3 := by
    rw [HookingSeed.admissibleDegree_apply, loopedK4Seed_hookDegree]; decide
  have ha10 : loopedK4Seed.admissibleDegree 1 0 = 7 := by
    rw [HookingSeed.admissibleDegree_apply, loopedK4Seed_hookDegree]; decide
  have ha01 : loopedK4Seed.admissibleDegree 0 1 = 6 := by
    rw [HookingSeed.admissibleDegree_apply, loopedK4Seed_hookDegree]; decide
  have ha11 : loopedK4Seed.admissibleDegree 1 1 = 10 := by
    rw [HookingSeed.admissibleDegree_apply, loopedK4Seed_hookDegree]; decide
  have ha02 : loopedK4Seed.admissibleDegree 0 2 = 9 := by
    rw [HookingSeed.admissibleDegree_apply, loopedK4Seed_hookDegree]; decide
  have ha12 : loopedK4Seed.admissibleDegree 1 2 = 13 := by
    rw [HookingSeed.admissibleDegree_apply, loopedK4Seed_hookDegree]; decide
  have hv1 : ((1 : Fin loopedK4Seed.numDistinctDegrees) : ℕ) = 1 := by decide
  have hw2 : ((2 : Fin (2 + 1)) : ℕ) = 2 := rfl
  have hi3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have hi4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have hi5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  have hvec : ∀ k : Fin 6, (![3, 7, 6, 10, 9, 13] : Fin 6 → ℕ) k =
      match k.val with | 0 => 3 | 1 => 7 | 2 => 6 | 3 => 10 | 4 => 9 | _ => 13 := by
    intro k; fin_cases k <;> rfl
  have hplain : ∀ {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n) (p : Fin 3 × Fin 2),
      loopedK4BinaryPlainDegreeCount h (finProdFinEquiv p) = h.hookingState.degreeVec p := by
    have hraw : ∀ {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n)
        (s : Fin (2 + 1)) (j : Fin loopedK4Seed.numDistinctDegrees),
        loopedK4BinaryPlainDegreeCount h ⟨2 * s.val + j.val, by
          have hs := s.isLt
          have hj : j.val < 2 := loopedK4Seed_numDistinctDegrees ▸ j.isLt
          omega⟩ = h.hookingState.degreeVec (s, j) := by
      intro n h s j
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
      have hj_cases : j = 0 ∨ j = 1 := by
        have hjv : j.val < 2 := loopedK4Seed_numDistinctDegrees ▸ j.isLt
        rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
        · exact Or.inl (Fin.ext hj0)
        · exact Or.inr (Fin.ext hj1)
      rw [loopedK4BinaryPlainDegreeCount_apply, h.card_filter_degree_eq, sum_prod6_k4_state]
      dsimp only
      simp only [Fin.val_zero, Fin.val_one, hw2, ha00, ha10, ha01, ha11, ha02, ha12, hvec]
      rcases hs_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl <;> simp
    intro n h ⟨s, j⟩
    have hj' : (j : ℕ) < loopedK4Seed.numDistinctDegrees := by
      rw [loopedK4Seed_numDistinctDegrees]; exact j.isLt
    have heq : finProdFinEquiv (s, j) =
        ⟨2 * s.val + j.val, by have := s.isLt; have := j.isLt; omega⟩ := by
      fin_cases s <;> fin_cases j <;> rfl
    rw [heq]
    exact hraw h s ⟨j.val, hj'⟩
  let Q : Matrix (Fin 6) (Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees) ℝ :=
    Matrix.of fun i p ↦ if 2 * p.1.val + p.2.val = i.val then 1 else 0
  let P := hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
    (by decide : 0 < 2)
  have htau2 : 2 ≤ loopedK4Seed.tau0 := by rw [loopedK4Seed_tau0]; decide
  have hne : ¬ (2 = 1 ∧ loopedK4Seed.tau0 = 2) := by rintro ⟨h, _⟩; cases h
  have hQ_mul : ∀ (v : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees → ℝ),
      (Q *ᵥ v) 0 = v (0, 0) ∧ (Q *ᵥ v) 1 = v (0, 1) ∧
      (Q *ᵥ v) 2 = v (1, 0) ∧ (Q *ᵥ v) 3 = v (1, 1) ∧
      (Q *ᵥ v) 4 = v (2, 0) ∧ (Q *ᵥ v) 5 = v (2, 1) := by
    intro v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [Matrix.mulVec, dotProduct, sum_prod6_k4_state]
        simp only [Q, Matrix.of_apply, hv1, Fin.val_zero, Fin.val_one, hw2, hi3, hi4, hi5]
        norm_num
  have hplainM : ∀ {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n),
      loopedK4BinaryPlainDegreeCount h = Q *ᵥ h.hookingState.degreeVec := fun h ↦ by
    ext i
    rcases hQ_mul h.hookingState.degreeVec with ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩
    fin_cases i
    · exact (hplain h (0, 0)).trans hq0.symm
    · exact (hplain h (0, 1)).trans hq1.symm
    · exact (hplain h (1, 0)).trans hq2.symm
    · exact (hplain h (1, 1)).trans hq3.symm
    · exact (hplain h (2, 0)).trans hq4.symm
    · exact (hplain h (2, 1)).trans hq5.symm
  have hlim : Q *ᵥ limitDegreeVec loopedK4Seed 2 = (1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1] := by
    ext i
    rcases hQ_mul (limitDegreeVec loopedK4Seed 2) with ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩
    have h00 : limitDegreeVec loopedK4Seed 2 (0, 0) = 30 / 21 :=
      (loopedK4Seed_binary_covs.2.2.2.2.1 (0, 0)).trans (by simp [finProdFinEquiv]; norm_num)
    have h01 : limitDegreeVec loopedK4Seed 2 (0, 1) = 15 / 21 :=
      (loopedK4Seed_binary_covs.2.2.2.2.1 (0, 1)).trans (by simp [finProdFinEquiv]; norm_num)
    have h10 : limitDegreeVec loopedK4Seed 2 (1, 0) = 10 / 21 :=
      (loopedK4Seed_binary_covs.2.2.2.2.1 (1, 0)).trans (by simp [finProdFinEquiv]; norm_num)
    have h11 : limitDegreeVec loopedK4Seed 2 (1, 1) = 5 / 21 :=
      (loopedK4Seed_binary_covs.2.2.2.2.1 (1, 1)).trans (by simp [finProdFinEquiv]; norm_num)
    have h20 : limitDegreeVec loopedK4Seed 2 (2, 0) = 2 / 21 :=
      (loopedK4Seed_binary_covs.2.2.2.2.1 (2, 0)).trans (by simp [finProdFinEquiv]; norm_num)
    have h21 : limitDegreeVec loopedK4Seed 2 (2, 1) = 1 / 21 :=
      (loopedK4Seed_binary_covs.2.2.2.2.1 (2, 1)).trans (by simp [finProdFinEquiv])
    fin_cases i
    · simp [hq0, h00]; norm_num
    · simp [hq1, h01]; norm_num
    · simp [hq2, h10]; norm_num
    · simp [hq3, h11]; norm_num
    · simp [hq4, h20]; norm_num
    · simp [hq5, h21]
  have hcov : Q * asymptoticDegreeCov loopedK4Seed 2 (by decide) * Qᵀ =
      Matrix.reindex finProdFinEquiv finProdFinEquiv loopedK4BinaryDegreeCov := by
    rw [loopedK4Seed_binary_covs.2.2.2.2.2.2.2.2.1]
    ext r c
    let Q' : Matrix (Fin 6) (Fin 3 × Fin 2) ℝ :=
      Matrix.of fun i p ↦ if 2 * p.1.val + p.2.val = i.val then 1 else 0
    have hQ'_eq : ∀ (i : Fin 6) (p : Fin 3 × Fin 2),
        Q' i p = if p = finProdFinEquiv.symm i then 1 else 0 := fun i ⟨s, j⟩ ↦ by
      have hiff : (2 * s.val + j.val = i.val) ↔ ((s, j) = finProdFinEquiv.symm i) := by
        fin_cases i <;> fin_cases s <;> fin_cases j <;> decide
      exact if_congr hiff rfl rfl
    change (Q' * loopedK4BinaryDegreeCov * Q'ᵀ) r c =
      loopedK4BinaryDegreeCov (finProdFinEquiv.symm r) (finProdFinEquiv.symm c)
    rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv.symm c)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv.symm r)]
      · simp [Matrix.transpose_apply, hQ'_eq]
      · intro b _ hb; simp [hQ'_eq, hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro a _ ha; simp [Matrix.transpose_apply, hQ'_eq, ha]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • loopedK4BinaryPlainDegreeCount (ω n))
      atTop (𝓝 ((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1])) := by
    have hcont : Continuous
        (fun v : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees → ℝ ↦ Q *ᵥ v) := by
      have hfun : (fun v : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees → ℝ ↦ Q *ᵥ v) =
          fun v i ↦ ∑ p, Q i p * v p := by
        ext v i; rw [Matrix.mulVec, dotProduct]
      rw [hfun]
      exact continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun _ _ ↦
        continuous_const.mul (continuous_apply _)
    filter_upwards [ae_tendsto_inv_smul_degreeVec loopedK4Seed htau2 (by decide : 0 < 2) hne]
      with ω hω
    have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • loopedK4BinaryPlainDegreeCount (ω n)) =
        fun n : ℕ ↦ Q *ᵥ ((n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) := by
      ext n i
      rw [Pi.smul_apply, smul_eq_mul, hplainM (ω n), Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [heq, ← hlim]
    exact hcont.continuousAt.tendsto.comp hω
  have hZ : HasLaw
      (id : EuclideanSpace ℝ (Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees) → _)
      (multivariateGaussian 0 (asymptoticDegreeCov loopedK4Seed 2 (by decide)))
      (multivariateGaussian 0 (asymptoticDegreeCov loopedK4Seed 2 (by decide))) := HasLaw.id
  have hY : HasLaw (id : EuclideanSpace ℝ (Fin 6) → _)
      (multivariateGaussian 0 (Q * asymptoticDegreeCov loopedK4Seed 2 (by decide) * Qᵀ))
      (multivariateGaussian 0
        (Matrix.reindex finProdFinEquiv finProdFinEquiv loopedK4BinaryDegreeCov)) :=
    ⟨aemeasurable_id, Measure.map_id.trans (congrArg (multivariateGaussian 0) hcov.symm)⟩
  have hfwd := ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    (posSemidef_asymptoticDegreeCov loopedK4Seed htau2 (by decide) hne)
    (tendstoInDistribution_inv_sqrt_sub_degreeVec loopedK4Seed htau2 (by decide) hne)
    hZ (A := fun _ _ ↦ Q) (fun _ ↦ aemeasurable_const)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds) hY
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω : NetworkSampleSpace loopedK4Seed 2 ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun i : Fin 6 ↦
        loopedK4BinaryPlainDegreeCount (ω n) i -
          (n : ℝ) * (((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) i))) P :=
    fun n ↦ ((Measurable.of_discrete (f := fun h : NetworkHistory loopedK4Seed 2 n ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun i : Fin 6 ↦
        loopedK4BinaryPlainDegreeCount h i -
          (n : ℝ) * (((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) i)))).comp
      (measurable_pi_apply n)).aemeasurable
  refine ⟨hplain, hslln, hfwd.congr_ae_eventually_eq hmeas
    (Filter.Eventually.of_forall fun ω ↦ Filter.Eventually.of_forall fun n ↦ ?_)⟩
  ext i
  have heq_i : (Q *ᵥ fun p ↦ (ω n).hookingState.degreeVec p -
      (n : ℝ) * limitDegreeVec loopedK4Seed 2 p) i =
      loopedK4BinaryPlainDegreeCount (ω n) i -
        (n : ℝ) * (((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1]) i) := by
    have h1 := congrFun (hplainM (ω n)) i
    have h2 := congrFun hlim i
    rw [show (fun p ↦ (ω n).hookingState.degreeVec p -
        (n : ℝ) * limitDegreeVec loopedK4Seed 2 p) =
      (ω n).hookingState.degreeVec - (n : ℝ) • limitDegreeVec loopedK4Seed 2 by ext p; rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  have hlin_i : (Q.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
      (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec loopedK4Seed 2 p))) i =
      (Real.sqrt n)⁻¹ * (Q *ᵥ fun p ↦
        (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec loopedK4Seed 2 p) i := by
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]; rfl
  rw [hlin_i, PiLp.smul_apply, smul_eq_mul, heq_i]

/-- Disproof of the printed Section 5.4 limit `(1/21) • ![60, 30, 10, 5, 2, 1]`
(`main.tex:1851--1858`): its coordinates sum to `36 / 7 ≠ 3 = τ₀ - 1`, it disagrees with
`limitDegreeVec loopedK4Seed 2` at degrees `3` and `7`, and `n⁻¹ • loopedK4BinaryPlainDegreeCount`
cannot converge a.s. to it. -/
theorem loopedK4Seed_binary_printed_limit_disproof :
    (∑ i : Fin 6, ((1 / 21 : ℝ) • ![(60 : ℝ), 30, 10, 5, 2, 1]) i = 36 / 7 ∧
      (36 / 7 : ℝ) ≠ (loopedK4Seed.tau0 : ℝ) - 1) ∧
      ((1 / 21 : ℝ) • ![(30 : ℝ), 15, 10, 5, 2, 1]) 0 ≠
        ((1 / 21 : ℝ) • ![(60 : ℝ), 30, 10, 5, 2, 1]) 0 ∧
      ((1 / 21 : ℝ) • ![(30 : ℝ), 15, 10, 5, 2, 1]) 1 ≠
        ((1 / 21 : ℝ) • ![(60 : ℝ), 30, 10, 5, 2, 1]) 1 ∧
      ¬ (∀ᵐ ω ∂hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
          (by decide : 0 < 2),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • loopedK4BinaryPlainDegreeCount (ω n)) atTop
          (𝓝 ((1 / 21 : ℝ) • ![(60 : ℝ), 30, 10, 5, 2, 1]))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · simp [loopedK4Seed_tau0]; norm_num
  · simp
  · simp
  · intro hbad
    obtain ⟨ω, h1, h2⟩ := (loopedK4Seed_binary_plain_slln_and_clt.2.1.and hbad).exists
    have h0 := congrFun (tendsto_nhds_unique h1 h2) 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- Disproof of the uncentered CLT display at `main.tex:1870` (missing factor `n` before
the centering mean): for any constant centering vector `c`, `n⁻¹/² (D_n^plain - c)` cannot
converge in distribution to any probability distribution. -/
theorem loopedK4Seed_binary_clt_uncentered_disproof (c : EuclideanSpace ℝ (Fin 6))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 6)} :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : NetworkSampleSpace loopedK4Seed 2) ↦
          (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (loopedK4BinaryPlainDegreeCount (ω n)) - c))
        atTop Z
        (fun _ ↦ hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
          (by decide : 0 < 2))
        P' := by
  intro hclt
  let P := hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
    (by decide : 0 < 2)
  let Y : ℕ → NetworkSampleSpace loopedK4Seed 2 → EuclideanSpace ℝ (Fin 6) :=
    fun n ω ↦ (n : ℝ)⁻¹ • (WithLp.toLp 2 (loopedK4BinaryPlainDegreeCount (ω n)) - c)
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (Y n ω - 0)) atTop Z
      (fun _ ↦ P) P' := by
    refine hclt.congr_ae_eventually_eq (fun n ↦ ((Measurable.of_discrete
      (f := fun h : NetworkHistory loopedK4Seed 2 n ↦ Real.sqrt n •
        ((n : ℝ)⁻¹ • (WithLp.toLp 2 (loopedK4BinaryPlainDegreeCount h) - c) - 0))).comp
      (measurable_pi_apply n)).aemeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
      calc Real.sqrt n * (n : ℝ)⁻¹
          = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by rw [Real.mul_self_sqrt hnp.le]
        _ = (Real.sqrt n)⁻¹ := by field_simp [hs]
    dsimp only [Y]; rw [sub_zero, smul_smul, hsq]
  let L : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ((1 / 21 : ℝ) • ![30, 15, 10, 5, 2, 1])
  have hL0 : L ≠ 0 := fun h0 ↦ by
    have h00 : L.ofLp 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 0) h0
    simp only [L, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h00
    norm_num at h00
  let ε : ℝ := ‖L‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hL0)
  have hp0 := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt' hε
  simp only [sub_zero] at hp0
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n ↦
    ((Measurable.of_discrete (f := fun h : NetworkHistory loopedK4Seed 2 n ↦
      (n : ℝ)⁻¹ • (WithLp.toLp 2 (loopedK4BinaryPlainDegreeCount h) - c))).comp
      (measurable_pi_apply n)).aemeasurable
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 L) := by
    filter_upwards [loopedK4Seed_binary_plain_slln_and_clt.2.1] with ω hω
    have hto : Tendsto
        (fun n : ℕ ↦ WithLp.toLp 2 ((n : ℝ)⁻¹ • loopedK4BinaryPlainDegreeCount (ω n)))
        atTop (𝓝 L) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).continuousAt.tendsto.comp hω
    have hc0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • c) atTop (𝓝 0) := by
      rw [← zero_smul ℝ c]; exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop.smul_const c
    have heq : (fun n : ℕ ↦ Y n ω) = fun n : ℕ ↦
        WithLp.toLp 2 ((n : ℝ)⁻¹ • loopedK4BinaryPlainDegreeCount (ω n)) - (n : ℝ)⁻¹ • c := by
      ext n i; simp [Y]; ring
    rw [heq]; simpa only [sub_zero] using hto.sub hc0
  have hpL := tendsto_measureReal_dist_ge_of_tendsto_ae hYm hY_ae hε
  simp only [dist_eq_norm] at hpL
  have hsum : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖Y n ω‖} + P.real {ω | ε ≤ ‖Y n ω - L‖})
      atTop (𝓝 0) := by simpa only [add_zero] using hp0.add hpL
  have hge := ge_of_tendsto hsum (Filter.Eventually.of_forall fun n ↦ by
    have huniv : Set.univ ⊆ {ω | ε ≤ ‖Y n ω‖} ∪ {ω | ε ≤ ‖Y n ω - L‖} := fun ω _ ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri : ‖L‖ ≤ ‖Y n ω‖ + ‖Y n ω - L‖ := by
        simpa only [norm_sub_rev (Y n ω) L] using norm_le_norm_add_norm_sub' L (Y n ω)
      dsimp only [ε] at hnot; linarith
    exact (probReal_univ.symm.trans_le (measureReal_mono huniv)).trans (measureReal_union_le _ _))
  norm_num at hge

end BinaryAsymptotics

/-! ### 3. Pathwise Appendix Identities and Line-2065 Disproof -/

section BinaryPathwise

/-- Complete Appendix pathwise identities along any valid history `h : NetworkHistory loopedK4Seed
2 n` (`main.tex:1978--1990, 2010--2079`):
1. `X_{n,1} = 2 D_{n,3} = 2 Y_{n,1} + 4 Y_{n,2} + 4 Y_{n,3} + 4 Y_{n,4} + 6` (`main.tex:2023`),
2. `X_{n,2} = 2 D_{n,7} = 2 Y_{n,1} + 2 Y_{n,3} + 2 Y_{n,4} + 2` (`main.tex:2025`),
3. `X_{n,3} = D_{n,6} = Y_{n,1} - Y_{n,3}` and `X_{n,4} = D_{n,10} = Y_{n,2} - Y_{n,4}`,
4. `D_{n,9} = Y_{n,3}` and `D_{n,13} = Y_{n,4}`,
5. `Xₙ = Aᵀ Yₙ + X₀` and `Yₙ = (Aᵀ)⁻¹ (Xₙ - X₀)`,
6. `X_{n,3} + X_{n,4} = Y_{n,1} + Y_{n,2} - Y_{n,3} - Y_{n,4}` (`main.tex:2074`),
7. Total-vertex conservation `∑ D = 3n + 4` and total-virtual conservation `∑ X = 5n + 8`. -/
theorem loopedK4Seed_binary_pathwise_relations {n : ℕ} (h : NetworkHistory loopedK4Seed 2 n) :
    let X := h.hookingState.virtualVec
    let Y := h.hookingState.drawVec
    let D := loopedK4BinaryPlainDegreeCount h
    (X (0, 0) = 2 * D 0 ∧
        2 * D 0 = 2 * Y (0, 0) + 4 * Y (0, 1) + 4 * Y (1, 0) + 4 * Y (1, 1) + 6) ∧
      (X (0, 1) = 2 * D 1 ∧ 2 * D 1 = 2 * Y (0, 0) + 2 * Y (1, 0) + 2 * Y (1, 1) + 2) ∧
      (X (1, 0) = D 2 ∧ D 2 = Y (0, 0) - Y (1, 0)) ∧
      (X (1, 1) = D 3 ∧ D 3 = Y (0, 1) - Y (1, 1)) ∧
      (D 4 = Y (1, 0) ∧ D 5 = Y (1, 1)) ∧
      (X = (loopedK4BinaryReplacementᵀ *ᵥ Y : Fin 2 × Fin loopedK4Seed.numDistinctDegrees → ℝ) +
          (initialState loopedK4Seed.mult 2).virtualVec ∧
        Y = loopedK4BinaryInvTranspose *ᵥ (X - (initialState loopedK4Seed.mult 2).virtualVec)) ∧
      X (1, 0) + X (1, 1) = Y (0, 0) + Y (0, 1) - Y (1, 0) - Y (1, 1) ∧
      (∑ i : Fin 6, D i = 3 * (n : ℝ) + 4 ∧ ∑ p : Fin 2 × Fin 2, X p = 5 * (n : ℝ) + 8) := by
  intro X Y D
  have hplain := loopedK4Seed_binary_plain_slln_and_clt.1 h
  have hlam : balanceFactor (R := ℝ) loopedK4Seed.mult 2 ≠ 0 := by
    rw [loopedK4Seed_binary_covs.1]; norm_num
  have hbal :
      X = (loopedK4BinaryReplacementᵀ *ᵥ Y : Fin 2 × Fin loopedK4Seed.numDistinctDegrees → ℝ) +
        (initialState loopedK4Seed.mult 2).virtualVec := by
    have hb := h.virtualVec_eq_transpose_mulVec_drawVec_add (by decide : 0 < 2)
    rw [loopedK4Seed_binary_covs.2.1] at hb
    exact hb
  have hinv :
      Y = loopedK4BinaryInvTranspose *ᵥ (X - (initialState loopedK4Seed.mult 2).virtualVec) := by
    have hi := drawVec_eq_inv_mulVec_virtualVec_sub h (by decide : 0 < 2) hlam
    rw [loopedK4Seed_binary_covs.2.2.1] at hi
    exact hi
  have hinit : ∀ s j : Fin 2, (initialState loopedK4Seed.mult 2).virtualVec (s, j) =
      match s.val, j.val with | 0, 0 => 6 | 0, 1 => 2 | _, _ => 0 := fun s j ↦ by
    fin_cases s <;> fin_cases j <;> (rw [initialState_virtualVec]; simp [loopedK4Seed_mult])
    norm_num
  let X' : Fin 2 × Fin 2 → ℝ := X
  let Y' : Fin 2 × Fin 2 → ℝ := Y
  let X0' : Fin 2 × Fin 2 → ℝ := (initialState loopedK4Seed.mult 2).virtualVec
  have hbal2 : X' = loopedK4BinaryReplacementᵀ *ᵥ Y' + X0' := hbal
  have hX'00 : X' (0, 0) = X (0, 0) := rfl
  have hX'01 : X' (0, 1) = X (0, 1) := rfl
  have hX'10 : X' (1, 0) = X (1, 0) := rfl
  have hX'11 : X' (1, 1) = X (1, 1) := rfl
  have hY'00 : Y' (0, 0) = Y (0, 0) := rfl
  have hY'01 : Y' (0, 1) = Y (0, 1) := rfl
  have hY'10 : Y' (1, 0) = Y (1, 0) := rfl
  have hY'11 : Y' (1, 1) = Y (1, 1) := rfl
  have hX0'00 : X0' (0, 0) = 6 := hinit 0 0
  have hX0'01 : X0' (0, 1) = 2 := hinit 0 1
  have hX0'10 : X0' (1, 0) = 0 := hinit 1 0
  have hX0'11 : X0' (1, 1) = 0 := hinit 1 1
  have hX00 : X (0, 0) = 2 * Y (0, 0) + 4 * Y (0, 1) + 4 * Y (1, 0) + 4 * Y (1, 1) + 6 := by
    have h0 := congrFun hbal2 (0, 0)
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, sum_prod_k4_bin,
      hX'00, hX0'00, hY'00, hY'01, hY'10, hY'11] at h0
    simp only [Matrix.transpose_apply, loopedK4BinaryReplacement_apply,
      Fin.val_zero, Fin.val_one] at h0
    linarith
  have hX01 : X (0, 1) = 2 * Y (0, 0) + 2 * Y (1, 0) + 2 * Y (1, 1) + 2 := by
    have h0 := congrFun hbal2 (0, 1)
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, sum_prod_k4_bin,
      hX'01, hX0'01, hY'00, hY'01, hY'10, hY'11] at h0
    simp only [Matrix.transpose_apply, loopedK4BinaryReplacement_apply,
      Fin.val_zero, Fin.val_one] at h0
    norm_num at h0
    linarith
  have hX10 : X (1, 0) = Y (0, 0) - Y (1, 0) := by
    have h0 := congrFun hbal2 (1, 0)
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, sum_prod_k4_bin,
      hX'10, hX0'10, hY'00, hY'01, hY'10, hY'11] at h0
    simp only [Matrix.transpose_apply, loopedK4BinaryReplacement_apply,
      Fin.val_zero, Fin.val_one] at h0
    norm_num at h0
    linarith
  have hX11 : X (1, 1) = Y (0, 1) - Y (1, 1) := by
    have h0 := congrFun hbal2 (1, 1)
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, sum_prod_k4_bin,
      hX'11, hX0'11, hY'00, hY'01, hY'10, hY'11] at h0
    simp only [Matrix.transpose_apply, loopedK4BinaryReplacement_apply,
      Fin.val_zero, Fin.val_one] at h0
    norm_num at h0
    linarith
  have hD0 : X (0, 0) = 2 * D 0 := by
    have hp : D 0 = h.hookingState.degreeVec ((0 : Fin 2).castSucc, 0) := hplain (0, 0)
    rw [hp, HookingState.degreeVec_active,
      show X (0, 0) = h.hookingState.virtualVec (0, 0) from rfl, HookingState.virtualVec_apply]
    norm_num
  have hD1 : X (0, 1) = 2 * D 1 := by
    have hp : D 1 = h.hookingState.degreeVec ((0 : Fin 2).castSucc, 1) := hplain (0, 1)
    rw [hp, HookingState.degreeVec_active,
      show X (0, 1) = h.hookingState.virtualVec (0, 1) from rfl, HookingState.virtualVec_apply]
    norm_num
  have hD2 : X (1, 0) = D 2 := by
    have hp : D 2 = h.hookingState.degreeVec ((1 : Fin 2).castSucc, 0) := hplain (1, 0)
    rw [hp, HookingState.degreeVec_active,
      show X (1, 0) = h.hookingState.virtualVec (1, 0) from rfl, HookingState.virtualVec_apply]
    norm_num
  have hD3 : X (1, 1) = D 3 := by
    have hp : D 3 = h.hookingState.degreeVec ((1 : Fin 2).castSucc, 1) := hplain (1, 1)
    rw [hp, HookingState.degreeVec_active,
      show X (1, 1) = h.hookingState.virtualVec (1, 1) from rfl, HookingState.virtualVec_apply]
    norm_num
  have hsub : (⟨2 - 1, Nat.sub_lt (by decide : 0 < 2) zero_lt_one⟩ : Fin 2) = 1 := by decide
  have hin : ∀ j : Fin loopedK4Seed.numDistinctDegrees,
      h.hookingState.inactiveCount j = h.hookingState.drawCount 1 j := fun j ↦ by
    simpa [hsub] using h.inactiveCount_eq_drawCount (by decide : 0 < 2) j
  have hD4 : D 4 = Y (1, 0) := by
    have hp : D 4 = h.hookingState.degreeVec (Fin.last 2, 0) := hplain (2, 0)
    rw [hp, HookingState.degreeVec_inactive, hin 0]
    exact (HookingState.drawVec_apply h.hookingState (1, 0)).symm
  have hD5 : D 5 = Y (1, 1) := by
    have hp : D 5 = h.hookingState.degreeVec (Fin.last 2, 1) := hplain (2, 1)
    rw [hp, HookingState.degreeVec_inactive, hin 1]
    exact (HookingState.drawVec_apply h.hookingState (1, 1)).symm
  have hsumD : ∑ i : Fin 6, D i = 3 * (n : ℝ) + 4 := by
    have hv := (h.toValidHookingTrajectory (by decide : 0 < 2)).totalVertices_eq
      loopedK4Seed.mult_pos (by decide : 0 < 2) (Fin.last n)
    rw [NetworkHistory.toValidHookingTrajectory_state_last, ← loopedK4Seed.tau0_def,
      loopedK4Seed_tau0] at hv
    have hsum_deg := ValidHookingTrajectory.sum_degreeVec_eq_totalVertices h.hookingState
    rw [hv] at hsum_deg
    have hd0 : D 0 = h.hookingState.degreeVec (0, 0) := hplain (0, 0)
    have hd1 : D 1 = h.hookingState.degreeVec (0, 1) := hplain (0, 1)
    have hd2 : D 2 = h.hookingState.degreeVec (1, 0) := hplain (1, 0)
    have hd3 : D 3 = h.hookingState.degreeVec (1, 1) := hplain (1, 1)
    have hd4 : D 4 = h.hookingState.degreeVec (2, 0) := hplain (2, 0)
    have hd5 : D 5 = h.hookingState.degreeVec (2, 1) := hplain (2, 1)
    have h6 : ∑ i : Fin 6, D i =
        ∑ p : Fin (2 + 1) × Fin loopedK4Seed.numDistinctDegrees,
          h.hookingState.degreeVec p := by
      rw [Fin.sum_univ_six, sum_prod6_k4_state, hd0, hd1, hd2, hd3, hd4, hd5]
    rw [h6]
    exact_mod_cast hsum_deg.trans (by push_cast; ring)
  have hsumX : ∑ p : Fin 2 × Fin 2, X p = 5 * (n : ℝ) + 8 := by
    have hs := h.sum_virtualVec_eq (by decide : 0 < 2)
    rw [loopedK4Seed_binary_covs.1, loopedK4Seed_tau0] at hs
    have heq : ∑ p : Fin 2 × Fin 2, X p =
        ∑ p : Fin 2 × Fin loopedK4Seed.numDistinctDegrees, h.hookingState.virtualVec p :=
      Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin 2))
        (finCongr loopedK4Seed_numDistinctDegrees.symm)) _ _ (fun _ ↦ rfl)
    exact heq.trans (hs.trans (by norm_num))
  exact ⟨⟨hD0, hD0 ▸ hX00⟩, ⟨hD1, hD1 ▸ hX01⟩, ⟨hD2, hD2 ▸ hX10⟩, ⟨hD3, hD3 ▸ hX11⟩,
    ⟨hD4, hD5⟩, ⟨hbal, hinv⟩, by linarith, ⟨hsumD, hsumX⟩⟩

/-- Disproof of the misprinted Appendix equation `X_{n,2} = 2 Y_{n,1} + 2 Y_{n,1} +
2 Y_{n,1} + 2` at `main.tex:2065`: constructs an explicit `1`-step binary `loopedK4Seed` history
`h₁` (latching at vertex `0` of degree `3` with `0` prior recruitments, so color `(0, 0)` is
drawn) with `Y₁ = (1, 0, 0, 0)` and true `X_{1,2} = 4 ≠ 8`. -/
theorem loopedK4Seed_binary_line2065_disproof :
    ∃ h₁ : NetworkHistory loopedK4Seed 2 1,
      h₁.hookingState.drawVec (0, 0) = 1 ∧
      h₁.hookingState.drawVec (0, 1) = 0 ∧
      h₁.hookingState.drawVec (1, 0) = 0 ∧
      h₁.hookingState.drawVec (1, 1) = 0 ∧
      h₁.hookingState.virtualVec (0, 1) = 4 ∧
      h₁.hookingState.virtualVec (0, 1) ≠
        2 * h₁.hookingState.drawVec (0, 0) + 2 * h₁.hookingState.drawVec (0, 0) +
          2 * h₁.hookingState.drawVec (0, 0) + 2 := by
  let s0 : NetworkVertex loopedK4Seed 0 := (0 : Fin 4)
  let h0 : NetworkHistory loopedK4Seed 2 0 := NetworkHistory.init loopedK4Seed 2
  have hv0 : h0.recCount s0 < 2 := by
    rw [NetworkHistory.recCount_init]; decide
  let h₁ : NetworkHistory loopedK4Seed 2 1 := h0.step s0 hv0
  have hst : h₁.hookingState = hookingStep loopedK4Seed.mult loopedK4Seed.hookIdx
      (initialState loopedK4Seed.mult 2) (0, 0) := by
    have hs := h0.hookingState_step (by decide : 0 < 2) s0 hv0
    have h0st : h0.hookingState = initialState loopedK4Seed.mult 2 :=
      NetworkHistory.hookingState_init loopedK4Seed (by decide : 0 < 2)
    have hrec0 : (⟨h0.recCount s0, hv0⟩ : Fin 2) = 0 :=
      Fin.ext (NetworkHistory.recCount_init loopedK4Seed 2 s0)
    have hcls : origClass loopedK4Seed s0 = 0 := by
      rw [origClass_zero]
      exact (HookingSeed.seedDegreeClass_eq_iff loopedK4Seed (0 : Fin 4) 0).mpr
        loopedK4Seed_vertex_degrees.1
    rw [h0st, hrec0, hcls] at hs
    exact hs
  have h01 : (0 : Fin loopedK4Seed.numDistinctDegrees) ≠ 1 := by decide
  have hy00 : h₁.hookingState.drawVec (0, 0) = 1 := by
    rw [HookingState.drawVec_apply, hst, hookingStep_drawCount, initialState_drawCount]
    norm_num
  have hy01 : h₁.hookingState.drawVec (0, 1) = 0 := by
    rw [HookingState.drawVec_apply, hst, hookingStep_drawCount, initialState_drawCount]
    simp [h01.symm]
  have hy10 : h₁.hookingState.drawVec (1, 0) = 0 := by
    rw [HookingState.drawVec_apply, hst, hookingStep_drawCount, initialState_drawCount]
    simp
  have hy11 : h₁.hookingState.drawVec (1, 1) = 0 := by
    rw [HookingState.drawVec_apply, hst, hookingStep_drawCount, initialState_drawCount]
    simp
  have hx01 : h₁.hookingState.virtualVec (0, 1) = 4 := by
    have hrel := (loopedK4Seed_binary_pathwise_relations h₁).2.1
    rw [hrel.1, hrel.2, hy00, hy10, hy11]
    norm_num
  refine ⟨h₁, hy00, hy01, hy10, hy11, hx01, ?_⟩
  rw [hx01, hy00]
  norm_num

/-- Explicit 4-step binary witness realizing Figure 3 (`\label{Fig:extended}`,
`main.tex:442--657`): starting from `loopedK4Seed` (`0 = hook`, `1 = x`, `2 = y`, `3 = z`),
latching twice at `x`, once at `y`, and once at `hook` produces a connected multigraph of `16`
vertices where `hook, x, y, z` have recruitment counts `(1, 2, 1, 0)` and degrees `(6, 9, 10, 3)`,
`Y₄ = (2, 1, 1, 0)`, `X₄ = (18, 8, 1, 1)`, and plain multigraph degree counts across
`(3, 7, 6, 10, 9, 13)` equal `(9, 4, 1, 1, 1, 0)`. -/
theorem loopedK4Seed_binary_fig_extended_witness :
    ∃ h₄ : NetworkHistory loopedK4Seed 2 4,
      let vhook : NetworkVertex loopedK4Seed 4 :=
        Sum.inl (Sum.inl (Sum.inl (Sum.inl ((0 : Fin 4) : NetworkVertex loopedK4Seed 0))))
      let vx : NetworkVertex loopedK4Seed 4 :=
        Sum.inl (Sum.inl (Sum.inl (Sum.inl ((1 : Fin 4) : NetworkVertex loopedK4Seed 0))))
      let vy : NetworkVertex loopedK4Seed 4 :=
        Sum.inl (Sum.inl (Sum.inl (Sum.inl ((2 : Fin 4) : NetworkVertex loopedK4Seed 0))))
      let vz : NetworkVertex loopedK4Seed 4 :=
        Sum.inl (Sum.inl (Sum.inl (Sum.inl ((3 : Fin 4) : NetworkVertex loopedK4Seed 0))))
      h₄.graph.Connected ∧
      (h₄.recCount vhook = 1 ∧ h₄.recCount vx = 2 ∧
        h₄.recCount vy = 1 ∧ h₄.recCount vz = 0) ∧
      (h₄.graph.degree vhook = 6 ∧ h₄.graph.degree vx = 9 ∧
        h₄.graph.degree vy = 10 ∧ h₄.graph.degree vz = 3) ∧
      (h₄.hookingState.drawVec (0, 0) = 2 ∧ h₄.hookingState.drawVec (0, 1) = 1 ∧
        h₄.hookingState.drawVec (1, 0) = 1 ∧ h₄.hookingState.drawVec (1, 1) = 0) ∧
      (h₄.hookingState.virtualVec (0, 0) = 18 ∧ h₄.hookingState.virtualVec (0, 1) = 8 ∧
        h₄.hookingState.virtualVec (1, 0) = 1 ∧ h₄.hookingState.virtualVec (1, 1) = 1) ∧
      (loopedK4BinaryPlainDegreeCount h₄ 0 = 9 ∧ loopedK4BinaryPlainDegreeCount h₄ 1 = 4 ∧
        loopedK4BinaryPlainDegreeCount h₄ 2 = 1 ∧ loopedK4BinaryPlainDegreeCount h₄ 3 = 1 ∧
        loopedK4BinaryPlainDegreeCount h₄ 4 = 1 ∧ loopedK4BinaryPlainDegreeCount h₄ 5 = 0) ∧
      ∑ i : Fin 6, loopedK4BinaryPlainDegreeCount h₄ i = 16 := by
  let s0 : NetworkVertex loopedK4Seed 0 := (0 : Fin 4)
  let s1 : NetworkVertex loopedK4Seed 0 := (1 : Fin 4)
  let s2 : NetworkVertex loopedK4Seed 0 := (2 : Fin 4)
  let s3 : NetworkVertex loopedK4Seed 0 := (3 : Fin 4)
  let u1_0 : NetworkVertex loopedK4Seed 1 := Sum.inl s0
  let u1_1 : NetworkVertex loopedK4Seed 1 := Sum.inl s1
  let u1_2 : NetworkVertex loopedK4Seed 1 := Sum.inl s2
  let u1_3 : NetworkVertex loopedK4Seed 1 := Sum.inl s3
  let u2_0 : NetworkVertex loopedK4Seed 2 := Sum.inl u1_0
  let u2_1 : NetworkVertex loopedK4Seed 2 := Sum.inl u1_1
  let u2_2 : NetworkVertex loopedK4Seed 2 := Sum.inl u1_2
  let u2_3 : NetworkVertex loopedK4Seed 2 := Sum.inl u1_3
  let u3_0 : NetworkVertex loopedK4Seed 3 := Sum.inl u2_0
  let u3_1 : NetworkVertex loopedK4Seed 3 := Sum.inl u2_1
  let u3_2 : NetworkVertex loopedK4Seed 3 := Sum.inl u2_2
  let u3_3 : NetworkVertex loopedK4Seed 3 := Sum.inl u2_3
  let u4_0 : NetworkVertex loopedK4Seed 4 := Sum.inl u3_0
  let u4_1 : NetworkVertex loopedK4Seed 4 := Sum.inl u3_1
  let u4_2 : NetworkVertex loopedK4Seed 4 := Sum.inl u3_2
  let u4_3 : NetworkVertex loopedK4Seed 4 := Sum.inl u3_3
  have hs_ne : ∀ {a b : Fin 4}, a ≠ b →
      (a : NetworkVertex loopedK4Seed 0) ≠ (b : NetworkVertex loopedK4Seed 0) :=
    fun hab h ↦ hab h
  have hu1_01 : u1_0 ≠ u1_1 := mt Sum.inl.inj (hs_ne (by decide : (0 : Fin 4) ≠ 1))
  have hu1_21 : u1_2 ≠ u1_1 := mt Sum.inl.inj (hs_ne (by decide : (2 : Fin 4) ≠ 1))
  have hu1_31 : u1_3 ≠ u1_1 := mt Sum.inl.inj (hs_ne (by decide : (3 : Fin 4) ≠ 1))
  have hu2_02 : u2_0 ≠ u2_2 :=
    mt Sum.inl.inj (mt Sum.inl.inj (hs_ne (by decide : (0 : Fin 4) ≠ 2)))
  have hu2_12 : u2_1 ≠ u2_2 :=
    mt Sum.inl.inj (mt Sum.inl.inj (hs_ne (by decide : (1 : Fin 4) ≠ 2)))
  have hu2_32 : u2_3 ≠ u2_2 :=
    mt Sum.inl.inj (mt Sum.inl.inj (hs_ne (by decide : (3 : Fin 4) ≠ 2)))
  have hu3_10 : u3_1 ≠ u3_0 :=
    mt Sum.inl.inj (mt Sum.inl.inj (mt Sum.inl.inj (hs_ne (by decide : (1 : Fin 4) ≠ 0))))
  have hu3_20 : u3_2 ≠ u3_0 :=
    mt Sum.inl.inj (mt Sum.inl.inj (mt Sum.inl.inj (hs_ne (by decide : (2 : Fin 4) ≠ 0))))
  have hu3_30 : u3_3 ≠ u3_0 :=
    mt Sum.inl.inj (mt Sum.inl.inj (mt Sum.inl.inj (hs_ne (by decide : (3 : Fin 4) ≠ 0))))
  let h0 : NetworkHistory loopedK4Seed 2 0 := NetworkHistory.init loopedK4Seed 2
  have hv1 : h0.recCount s1 < 2 := by rw [NetworkHistory.recCount_init]; decide
  let h1 : NetworkHistory loopedK4Seed 2 1 := h0.step s1 hv1
  have hr1_0 : h1.recCount u1_0 = 0 := by
    change h1.recCount (Sum.inl s0) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ (hs_ne (by decide : (0 : Fin 4) ≠ 1)),
      NetworkHistory.recCount_init]
  have hr1_1 : h1.recCount u1_1 = 1 := by
    change h1.recCount (Sum.inl s1) = 1
    rw [NetworkHistory.recCount_step_latch, NetworkHistory.recCount_init]
  have hr1_2 : h1.recCount u1_2 = 0 := by
    change h1.recCount (Sum.inl s2) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ (hs_ne (by decide : (2 : Fin 4) ≠ 1)),
      NetworkHistory.recCount_init]
  have hr1_3 : h1.recCount u1_3 = 0 := by
    change h1.recCount (Sum.inl s3) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ (hs_ne (by decide : (3 : Fin 4) ≠ 1)),
      NetworkHistory.recCount_init]
  have hv2 : h1.recCount u1_1 < 2 := by rw [hr1_1]; decide
  let h2 : NetworkHistory loopedK4Seed 2 2 := h1.step u1_1 hv2
  have hr2_0 : h2.recCount u2_0 = 0 := by
    change h2.recCount (Sum.inl u1_0) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu1_01, hr1_0]
  have hr2_1 : h2.recCount u2_1 = 2 := by
    change h2.recCount (Sum.inl u1_1) = 2
    rw [NetworkHistory.recCount_step_latch, hr1_1]
  have hr2_2 : h2.recCount u2_2 = 0 := by
    change h2.recCount (Sum.inl u1_2) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu1_21, hr1_2]
  have hr2_3 : h2.recCount u2_3 = 0 := by
    change h2.recCount (Sum.inl u1_3) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu1_31, hr1_3]
  have hv3 : h2.recCount u2_2 < 2 := by rw [hr2_2]; decide
  let h3 : NetworkHistory loopedK4Seed 2 3 := h2.step u2_2 hv3
  have hr3_0 : h3.recCount u3_0 = 0 := by
    change h3.recCount (Sum.inl u2_0) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu2_02, hr2_0]
  have hr3_1 : h3.recCount u3_1 = 2 := by
    change h3.recCount (Sum.inl u2_1) = 2
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu2_12, hr2_1]
  have hr3_2 : h3.recCount u3_2 = 1 := by
    change h3.recCount (Sum.inl u2_2) = 1
    rw [NetworkHistory.recCount_step_latch, hr2_2]
  have hr3_3 : h3.recCount u3_3 = 0 := by
    change h3.recCount (Sum.inl u2_3) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu2_32, hr2_3]
  have hv4 : h3.recCount u3_0 < 2 := by rw [hr3_0]; decide
  let h4 : NetworkHistory loopedK4Seed 2 4 := h3.step u3_0 hv4
  have hr4_0 : h4.recCount u4_0 = 1 := by
    change h4.recCount (Sum.inl u3_0) = 1
    rw [NetworkHistory.recCount_step_latch, hr3_0]
  have hr4_1 : h4.recCount u4_1 = 2 := by
    change h4.recCount (Sum.inl u3_1) = 2
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu3_10, hr3_1]
  have hr4_2 : h4.recCount u4_2 = 1 := by
    change h4.recCount (Sum.inl u3_2) = 1
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu3_20, hr3_2]
  have hr4_3 : h4.recCount u4_3 = 0 := by
    change h4.recCount (Sum.inl u3_3) = 0
    rw [NetworkHistory.recCount_step_inl_of_ne _ hu3_30, hr3_3]
  have hc0 : origClass loopedK4Seed s0 = 0 := by
    rw [origClass_zero]
    exact (HookingSeed.seedDegreeClass_eq_iff loopedK4Seed (0 : Fin 4) 0).mpr
      loopedK4Seed_vertex_degrees.1
  have hc1 : origClass loopedK4Seed s1 = 0 := by
    rw [origClass_zero]
    exact (HookingSeed.seedDegreeClass_eq_iff loopedK4Seed (1 : Fin 4) 0).mpr
      loopedK4Seed_vertex_degrees.2.1
  have hc2 : origClass loopedK4Seed s2 = 1 := by
    rw [origClass_zero]
    exact (HookingSeed.seedDegreeClass_eq_iff loopedK4Seed (2 : Fin 4) 1).mpr
      loopedK4Seed_vertex_degrees.2.2.1
  have hc3 : origClass loopedK4Seed s3 = 0 := by
    rw [origClass_zero]
    exact (HookingSeed.seedDegreeClass_eq_iff loopedK4Seed (3 : Fin 4) 0).mpr
      loopedK4Seed_vertex_degrees.2.2.2
  have hu1_c0 : origClass loopedK4Seed u1_0 = 0 := (origClass_inl loopedK4Seed s0).trans hc0
  have hu1_c1 : origClass loopedK4Seed u1_1 = 0 := (origClass_inl loopedK4Seed s1).trans hc1
  have hu1_c2 : origClass loopedK4Seed u1_2 = 1 := (origClass_inl loopedK4Seed s2).trans hc2
  have hu1_c3 : origClass loopedK4Seed u1_3 = 0 := (origClass_inl loopedK4Seed s3).trans hc3
  have hu2_c0 : origClass loopedK4Seed u2_0 = 0 := (origClass_inl loopedK4Seed u1_0).trans hu1_c0
  have hu2_c1 : origClass loopedK4Seed u2_1 = 0 := (origClass_inl loopedK4Seed u1_1).trans hu1_c1
  have hu2_c2 : origClass loopedK4Seed u2_2 = 1 := (origClass_inl loopedK4Seed u1_2).trans hu1_c2
  have hu2_c3 : origClass loopedK4Seed u2_3 = 0 := (origClass_inl loopedK4Seed u1_3).trans hu1_c3
  have hu3_c0 : origClass loopedK4Seed u3_0 = 0 := (origClass_inl loopedK4Seed u2_0).trans hu2_c0
  have hu3_c1 : origClass loopedK4Seed u3_1 = 0 := (origClass_inl loopedK4Seed u2_1).trans hu2_c1
  have hu3_c2 : origClass loopedK4Seed u3_2 = 1 := (origClass_inl loopedK4Seed u2_2).trans hu2_c2
  have hu3_c3 : origClass loopedK4Seed u3_3 = 0 := (origClass_inl loopedK4Seed u2_3).trans hu2_c3
  have hu4_c0 : origClass loopedK4Seed u4_0 = 0 := (origClass_inl loopedK4Seed u3_0).trans hu3_c0
  have hu4_c1 : origClass loopedK4Seed u4_1 = 0 := (origClass_inl loopedK4Seed u3_1).trans hu3_c1
  have hu4_c2 : origClass loopedK4Seed u4_2 = 1 := (origClass_inl loopedK4Seed u3_2).trans hu3_c2
  have hu4_c3 : origClass loopedK4Seed u4_3 = 0 := (origClass_inl loopedK4Seed u3_3).trans hu3_c3
  have h01 : (0 : Fin loopedK4Seed.numDistinctDegrees) ≠ 1 := by decide
  have hdraw : ∀ (s : Fin 2) (j : Fin loopedK4Seed.numDistinctDegrees), h4.drawCount s j =
      (if s = 0 ∧ j = 0 then 2 else 0) + (if s = 0 ∧ j = 1 then 1 else 0) +
        (if s = 1 ∧ j = 0 then 1 else 0) := by
    intro s j
    have h0r : (⟨h0.recCount s1, hv1⟩ : Fin 2) = 0 :=
      Fin.ext (NetworkHistory.recCount_init loopedK4Seed 2 s1)
    have h1r : (⟨h1.recCount u1_1, hv2⟩ : Fin 2) = 1 := Fin.ext hr1_1
    have h2r : (⟨h2.recCount u2_2, hv3⟩ : Fin 2) = 0 := Fin.ext hr2_2
    have h3r : (⟨h3.recCount u3_0, hv4⟩ : Fin 2) = 0 := Fin.ext hr3_0
    have hd1 : h1.drawCount s j = if s = 0 ∧ j = 0 then 1 else 0 := by
      rw [show h1 = h0.step s1 hv1 from rfl, NetworkHistory.drawCount_step, h0r, hc1,
        show h0 = NetworkHistory.init loopedK4Seed 2 from rfl, NetworkHistory.drawCount_init,
        zero_add]
    have hd2 : h2.drawCount s j =
        (if s = 0 ∧ j = 0 then 1 else 0) + (if s = 1 ∧ j = 0 then 1 else 0) := by
      rw [show h2 = h1.step u1_1 hv2 from rfl, NetworkHistory.drawCount_step, h1r, hu1_c1, hd1]
    have hd3 : h3.drawCount s j =
        (if s = 0 ∧ j = 0 then 1 else 0) + (if s = 1 ∧ j = 0 then 1 else 0) +
          (if s = 0 ∧ j = 1 then 1 else 0) := by
      rw [show h3 = h2.step u2_2 hv3 from rfl, NetworkHistory.drawCount_step, h2r, hu2_c2, hd2]
    rw [show h4 = h3.step u3_0 hv4 from rfl, NetworkHistory.drawCount_step, h3r, hu3_c0, hd3]
    have hj_cases : j = 0 ∨ j = 1 := by
      rcases j with ⟨jv, hjv⟩
      rw [loopedK4Seed_numDistinctDegrees] at hjv
      rcases (by omega : jv = 0 ∨ jv = 1) with rfl | rfl
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Fin.ext rfl)
    fin_cases s <;> rcases hj_cases with rfl | rfl <;> simp [h01, h01.symm]
  have hy00 : h4.hookingState.drawVec (0, 0) = 2 := by
    rw [HookingState.drawVec_apply, NetworkHistory.hookingState_drawCount, hdraw]
    simp [h01]
  have hy01 : h4.hookingState.drawVec (0, 1) = 1 := by
    rw [HookingState.drawVec_apply, NetworkHistory.hookingState_drawCount, hdraw]
    simp [h01.symm]
  have hy10 : h4.hookingState.drawVec (1, 0) = 1 := by
    rw [HookingState.drawVec_apply, NetworkHistory.hookingState_drawCount, hdraw]
    simp [h01]
  have hy11 : h4.hookingState.drawVec (1, 1) = 0 := by
    rw [HookingState.drawVec_apply, NetworkHistory.hookingState_drawCount, hdraw]
    simp [h01.symm]
  have hrel := loopedK4Seed_binary_pathwise_relations h4
  have hx00 : h4.hookingState.virtualVec (0, 0) = 18 := by
    rw [hrel.1.1, hrel.1.2, hy00, hy01, hy10, hy11]; norm_num
  have hx01 : h4.hookingState.virtualVec (0, 1) = 8 := by
    rw [hrel.2.1.1, hrel.2.1.2, hy00, hy10, hy11]; norm_num
  have hx10 : h4.hookingState.virtualVec (1, 0) = 1 := by
    rw [hrel.2.2.1.1, hrel.2.2.1.2, hy00, hy10]; norm_num
  have hx11 : h4.hookingState.virtualVec (1, 1) = 1 := by
    rw [hrel.2.2.2.1.1, hrel.2.2.2.1.2, hy01, hy11]; norm_num
  have hd0 : loopedK4BinaryPlainDegreeCount h4 0 = 9 := by linarith [hrel.1.1, hx00]
  have hd1 : loopedK4BinaryPlainDegreeCount h4 1 = 4 := by linarith [hrel.2.1.1, hx01]
  have hd2 : loopedK4BinaryPlainDegreeCount h4 2 = 1 := by linarith [hrel.2.2.1.1, hx10]
  have hd3 : loopedK4BinaryPlainDegreeCount h4 3 = 1 := by linarith [hrel.2.2.2.1.1, hx11]
  have hd4 : loopedK4BinaryPlainDegreeCount h4 4 = 1 := by rw [hrel.2.2.2.2.1.1, hy10]
  have hd5 : loopedK4BinaryPlainDegreeCount h4 5 = 0 := by rw [hrel.2.2.2.2.1.2, hy11]
  have hsum : ∑ i : Fin 6, loopedK4BinaryPlainDegreeCount h4 i = 16 := by
    rw [hrel.2.2.2.2.2.2.2.1]; norm_num
  have hdeg0 : loopedK4Seed.deg (0 : Fin loopedK4Seed.numDistinctDegrees) = 3 := rfl
  have hdeg1 : loopedK4Seed.deg (1 : Fin loopedK4Seed.numDistinctDegrees) = 7 := rfl
  have hg0 : h4.graph.degree u4_0 = 6 := by
    rw [h4.degree_eq, hu4_c0, hr4_0]
    simp [HookingSeed.admissibleDegree_apply, hdeg0]
  have hg1 : h4.graph.degree u4_1 = 9 := by
    rw [h4.degree_eq, hu4_c1, hr4_1]
    simp [HookingSeed.admissibleDegree_apply, hdeg0]
  have hg2 : h4.graph.degree u4_2 = 10 := by
    rw [h4.degree_eq, hu4_c2, hr4_2]
    simp [HookingSeed.admissibleDegree_apply, hdeg1]
  have hg3 : h4.graph.degree u4_3 = 3 := by
    rw [h4.degree_eq, hu4_c3, hr4_3]
    simp [HookingSeed.admissibleDegree_apply, hdeg0]
  exact ⟨h4, h4.graph_connected, ⟨hr4_0, hr4_1, hr4_2, hr4_3⟩, ⟨hg0, hg1, hg2, hg3⟩,
    ⟨hy00, hy01, hy10, hy11⟩, ⟨hx00, hx01, hx10, hx11⟩, ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩, hsum⟩

end BinaryPathwise

end Papers.arxiv_2308_03857
