module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QLaplacian
public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.Symmetric.HookCharacter
public import Mathlib.Algebra.Polynomial.Coeff
public import Papers.arxiv_2307_15985.PathBijections
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Normalized Immanants, Chan--Lam Coefficients, and Branching Identities

Core definitions and branching identities for `arXiv:2307.15985` (Sections 1--3 and 6):

1. **Normalized immanants and Chan--Lam coefficients**: `normSpechtImmanant`,
   `hookPartitionOfFirst`, `hookNormImm`, `twoRowNormImm`, `twoRowChar`, `alpha`,
   `twoRowAlpha`, `pGenPoly`, `pGenCoeff`, and the zero-row dimension identity
   `spechtChar_twoRow_one` / `twoRowAlpha_zero` (`rem:dim_i-zero-row`).
2. **Tree $q$-Laplacian expansion**: `lem_prelim_part` (`lem:prelim_part`) and `eqn_main`
   (`eqn:main`).
3. **Hook character generating function and closed form**: `spechtChar_hookPartition_one`,
   `sum_hookPartition_twoCyclePerm_mul_pow`, `sum_choose_spechtChar_hookPartition`, and
   `alpha_hookPartition`.
4. **Two-row Murnaghan--Nakayama branching**: `twoRow_spechtChar_oneStep`,
   `twoRowAlpha_add_one` (`lem:murn-naka-based-recur`), rim-hook classification
   `isRimHook_twoRow_add_two_iff`, and 2-step recurrence `twoRow_spechtChar_twoStep`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open PaperLib
open scoped BigOperators

/-! ## 1. Normalized Immanants, Chan--Lam Coefficients, and Generating Polynomials -/

/-- Normalized Specht immanant $\overline{\mathrm{imm}}_\mu(A) =
\mathrm{Imm}^\mu(A) / \chi^\mu(1)$ over a field `R`. -/
noncomputable def normSpechtImmanant {n : ℕ} {R : Type*} [Field R]
    (μ : n.Partition) (A : Matrix (Fin n) (Fin n) R) : R :=
  Matrix.spechtImmanant μ A / (TauCeti.spechtChar μ 1 : R)

/-- Definitional unfolding of `normSpechtImmanant`. -/
theorem normSpechtImmanant_def {n : ℕ} {R : Type*} [Field R]
    (μ : n.Partition) (A : Matrix (Fin n) (Fin n) R) :
    normSpechtImmanant μ A = Matrix.spechtImmanant μ A / (TauCeti.spechtChar μ 1 : R) := (rfl)

/-- Over any characteristic-zero ring `R`, `(TauCeti.spechtChar μ 1 : R)` is nonzero. -/
theorem spechtChar_one_cast_ne_zero {n : ℕ} (R : Type*) [CommRing R] [CharZero R]
    (μ : n.Partition) : (TauCeti.spechtChar μ 1 : R) ≠ 0 :=
  Int.cast_ne_zero.mpr (TauCeti.spechtChar_one_pos μ).ne'

/-- Simultaneous row-and-column permutation invariance of `normSpechtImmanant`. -/
@[simp]
theorem normSpechtImmanant_submatrix_same {n : ℕ} {R : Type*} [Field R]
    (μ : n.Partition) (τ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    normSpechtImmanant μ (A.submatrix τ τ) = normSpechtImmanant μ A := by
  rw [normSpechtImmanant_def, normSpechtImmanant_def, Matrix.spechtImmanant_submatrix_same]

/-- At the one-row partition `(n)`, `normSpechtImmanant` equals the permanent. -/
@[simp]
theorem normSpechtImmanant_indiscrete {n : ℕ} {R : Type*} [Field R]
    (A : Matrix (Fin n) (Fin n) R) :
    normSpechtImmanant (Nat.Partition.indiscrete n) A = A.permanent := by
  rw [normSpechtImmanant_def, Matrix.spechtImmanant_indiscrete, TauCeti.spechtChar_one,
    TauCeti.finrank_spechtModule_indiscrete, Nat.cast_one, Int.cast_one, div_one]

/-- At the one-column partition `(1^n)`, `normSpechtImmanant` equals the determinant. -/
@[simp]
theorem normSpechtImmanant_ones {n : ℕ} {R : Type*} [Field R]
    (A : Matrix (Fin n) (Fin n) R) :
    normSpechtImmanant (TauCeti.Nat.Partition.ones n) A = A.det := by
  rw [normSpechtImmanant_def, Matrix.spechtImmanant_ones, TauCeti.spechtChar_one,
    TauCeti.finrank_spechtModule_ones, Nat.cast_one, Int.cast_one, div_one]

/-- The hook partition $\mathrm{hook}_k = (k, 1^{n-k}) \vdash n$ indexed by the size `k` of the
first part (`1 ≤ k ≤ n`). -/
def hookPartitionOfFirst {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n) : n.Partition :=
  Nat.Partition.hookPartition n (n - k)

/-- Definitional unfolding of `hookPartitionOfFirst`. -/
theorem hookPartitionOfFirst_def {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hookPartitionOfFirst hk1 hkn = Nat.Partition.hookPartition n (n - k) := (rfl)

/-- For `k = 1` (`1 ≤ n`), `hookPartitionOfFirst` is the all-ones partition `(1^n)`. -/
@[simp]
theorem hookPartitionOfFirst_one {n : ℕ} (hn : 1 ≤ n) :
    hookPartitionOfFirst (le_refl 1) hn = TauCeti.Nat.Partition.ones n := by
  rw [hookPartitionOfFirst_def, Nat.Partition.hookPartition_sub_one hn]

/-- For `k = n` (`1 ≤ n`), `hookPartitionOfFirst` is the single-row partition `(n)`. -/
@[simp]
theorem hookPartitionOfFirst_self {n : ℕ} (hn : 1 ≤ n) :
    hookPartitionOfFirst hn (le_refl n) = Nat.Partition.indiscrete n := by
  rw [hookPartitionOfFirst_def, Nat.sub_self, Nat.Partition.hookPartition_zero hn]

/-- Normalized hook immanant $\overline{\mathrm{hook\_imm}}_k(A)$ for `1 ≤ k ≤ n`. -/
noncomputable def hookNormImm {n k : ℕ} {R : Type*} [Field R]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) R) : R :=
  normSpechtImmanant (hookPartitionOfFirst hk1 hkn) A

/-- Definitional unfolding of `hookNormImm`. -/
theorem hookNormImm_def {n k : ℕ} {R : Type*} [Field R]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    hookNormImm hk1 hkn A = normSpechtImmanant (hookPartitionOfFirst hk1 hkn) A := (rfl)

/-- Normalized two-rowed immanant $\overline{\mathrm{TwoRow\_imm}}_k(A)$ indexed by
`(n - k, k) ⊢ n` (`2 * k ≤ n`). -/
noncomputable def twoRowNormImm {n k : ℕ} {R : Type*} [Field R]
    (hk : 2 * k ≤ n) (A : Matrix (Fin n) (Fin n) R) : R :=
  normSpechtImmanant (Nat.Partition.twoRow n k hk) A

/-- Definitional unfolding of `twoRowNormImm`. -/
theorem twoRowNormImm_def {n k : ℕ} {R : Type*} [Field R]
    (hk : 2 * k ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    twoRowNormImm hk A = normSpechtImmanant (Nat.Partition.twoRow n k hk) A := (rfl)

/-- Two-row irreducible character $\mathrm{TwoRow}\_\chi_{n,k}(j)$ evaluated at the canonical
involution `twoCyclePerm n j` of cycle type `(2^j, 1^{n - 2j})`. -/
noncomputable def twoRowChar (n k : ℕ) (hk : 2 * k ≤ n) (j : ℕ) : ℤ :=
  TauCeti.spechtChar (Nat.Partition.twoRow n k hk) (Equiv.Perm.twoCyclePerm n j)

/-- Definitional unfolding of `twoRowChar`. -/
theorem twoRowChar_def (n k : ℕ) (hk : 2 * k ≤ n) (j : ℕ) :
    twoRowChar n k hk j =
      TauCeti.spechtChar (Nat.Partition.twoRow n k hk) (Equiv.Perm.twoCyclePerm n j) := (rfl)

/-- Evaluating `twoRowChar` at `j = 0` yields the Specht dimension $\chi^{(n-k, k)}(\mathrm{id})$.
-/
@[simp]
theorem twoRowChar_zero (n k : ℕ) (hk : 2 * k ≤ n) :
    twoRowChar n k hk 0 = TauCeti.spechtChar (Nat.Partition.twoRow n k hk) 1 := by
  rw [twoRowChar_def, Equiv.Perm.twoCyclePerm_zero]

/-- Chan--Lam character binomial transform
$\alpha_{n,\mu,i} = 2^{-i} \sum_{j=0}^i \binom{i}{j} \chi^\mu(\pi_j)$. -/
noncomputable def alpha {n : ℕ} (μ : n.Partition) (i : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (i + 1),
    (i.choose j : ℚ) * (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : ℚ)) / (2 ^ i : ℚ)

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def {n : ℕ} (μ : n.Partition) (i : ℕ) :
    alpha μ i =
      (∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℚ) * (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : ℚ)) /
      (2 ^ i : ℚ) := (rfl)

/-- At `i = 0`, `alpha μ 0` equals the Specht representation dimension `spechtChar μ 1`. -/
@[simp]
theorem alpha_zero {n : ℕ} (μ : n.Partition) :
    alpha μ 0 = (TauCeti.spechtChar μ 1 : ℚ) := by
  simp [alpha_def]

/-- Binomial sum identity $2^i \alpha_{n,\mu,i} = \sum_{j=0}^i \binom{i}{j} \chi^\mu(\pi_j)$
in `ℚ`. -/
theorem two_pow_mul_alpha {n : ℕ} (μ : n.Partition) (i : ℕ) :
    (2 : ℚ) ^ i * alpha μ i =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℚ) * (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : ℚ) := by
  rw [alpha_def, mul_div_cancel₀ _ (by positivity)]

/-- Cast of `two_pow_mul_alpha` into any characteristic-zero field `R`. -/
theorem two_pow_mul_alpha_cast {n : ℕ} {R : Type*} [Field R] [CharZero R]
    (μ : n.Partition) (i : ℕ) :
    (2 : R) ^ i * (alpha μ i : R) =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : R) * (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : R) := by
  have h := congrArg (Rat.cast : ℚ → R) (two_pow_mul_alpha μ i)
  push_cast at h
  exact h

/-- Two-row Chan--Lam coefficient $\alpha_{n,k,i}$, extended by `0` outside
`0 ≤ k`, `2 * k ≤ n`, `2 * i ≤ n`. -/
noncomputable def twoRowAlpha (n : ℕ) (k : ℤ) (i : ℕ) : ℚ :=
  if h : 0 ≤ k ∧ 2 * k.toNat ≤ n ∧ 2 * i ≤ n then
    alpha (Nat.Partition.twoRow n k.toNat h.2.1) i
  else 0

/-- Definitional unfolding of `twoRowAlpha`. -/
theorem twoRowAlpha_def (n : ℕ) (k : ℤ) (i : ℕ) :
    twoRowAlpha n k i =
      if h : 0 ≤ k ∧ 2 * k.toNat ≤ n ∧ 2 * i ≤ n then
        alpha (Nat.Partition.twoRow n k.toNat h.2.1) i
      else 0 := (rfl)

/-- `twoRowAlpha` vanishes for negative `k`. -/
@[simp]
theorem twoRowAlpha_eq_zero_of_neg {n : ℕ} {k : ℤ} (hk : k < 0) (i : ℕ) :
    twoRowAlpha n k i = 0 := by
  rw [twoRowAlpha_def, dite_eq_right (by omega)]

/-- `twoRowAlpha` vanishes when `n < 2 * k`. -/
@[simp]
theorem twoRowAlpha_eq_zero_of_lt_k {n : ℕ} {k : ℤ} (hk : (n : ℤ) < 2 * k) (i : ℕ) :
    twoRowAlpha n k i = 0 := by
  rw [twoRowAlpha_def, dite_eq_right (by omega)]

/-- `twoRowAlpha` vanishes when `n < 2 * i`. -/
@[simp]
theorem twoRowAlpha_eq_zero_of_lt_i {n : ℕ} (k : ℤ) {i : ℕ} (hi : n < 2 * i) :
    twoRowAlpha n k i = 0 := by
  rw [twoRowAlpha_def, dite_eq_right (by omega)]

/-- Within the valid range `0 ≤ k`, `2 * k ≤ n`, `2 * i ≤ n`, `twoRowAlpha n k i` agrees with
`alpha (Nat.Partition.twoRow n k.toNat hkn) i`. -/
theorem twoRowAlpha_eq_alpha {n : ℕ} {k : ℤ} {i : ℕ}
    (hk0 : 0 ≤ k) (hkn : 2 * k.toNat ≤ n) (hin : 2 * i ≤ n) :
    twoRowAlpha n k i = alpha (Nat.Partition.twoRow n k.toNat hkn) i := by
  rw [twoRowAlpha_def, dite_eq_left ⟨hk0, hkn, hin⟩]

/-- Natural-number index specialization of `twoRowAlpha_eq_alpha`. -/
theorem twoRowAlpha_nat {n k i : ℕ} (hk : 2 * k ≤ n) (hi : 2 * i ≤ n) :
    twoRowAlpha n k i = alpha (Nat.Partition.twoRow n k hk) i := by
  simpa using twoRowAlpha_eq_alpha (Int.natCast_nonneg k) (by simpa using hk) hi

/-- Generating polynomial $p_{n, i}(X) = (1 + X)^{n - 2i} (1 + X + X^2)^i$ (`Section 6`). -/
noncomputable def pGenPoly (n i : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.X) ^ (n - 2 * i) * (1 + Polynomial.X + Polynomial.X ^ 2) ^ i

/-- Definitional unfolding of `pGenPoly`. -/
theorem pGenPoly_def (n i : ℕ) :
    pGenPoly n i =
      (1 + Polynomial.X) ^ (n - 2 * i) * (1 + Polynomial.X + Polynomial.X ^ 2) ^ i := (rfl)

/-- Coefficient $p_{n, i, k}$ of $X^k$ in $p_{n, i}(X)$, extended by `0` for `k < 0`. -/
noncomputable def pGenCoeff (n i : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (pGenPoly n i).coeff k.toNat else 0

/-- Definitional unfolding of `pGenCoeff`. -/
theorem pGenCoeff_def (n i : ℕ) (k : ℤ) :
    pGenCoeff n i k = if 0 ≤ k then (pGenPoly n i).coeff k.toNat else 0 := (rfl)

/-- `pGenCoeff` vanishes at negative exponents. -/
@[simp]
theorem pGenCoeff_of_neg (n i : ℕ) {k : ℤ} (hk : k < 0) : pGenCoeff n i k = 0 := by
  rw [pGenCoeff_def, ite_eq_right (not_le.mpr hk)]

/-- Evaluation of `pGenCoeff` at nonnegative exponents. -/
theorem pGenCoeff_of_nonneg (n i : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    pGenCoeff n i k = (pGenPoly n i).coeff k.toNat := by
  rw [pGenCoeff_def, ite_eq_left hk]

/-- At `i = 0`, `pGenPoly n 0` simplifies to `(1 + Polynomial.X) ^ n`. -/
@[simp]
theorem pGenPoly_zero_right (n : ℕ) : pGenPoly n 0 = (1 + Polynomial.X) ^ n := by
  simp [pGenPoly_def]

/-- At `i = 0`, `pGenCoeff n 0 k` gives the binomial coefficient $\binom{n}{k}$. -/
theorem pGenCoeff_zero_right (n : ℕ) (k : ℤ) :
    pGenCoeff n 0 k = if 0 ≤ k then (n.choose k.toNat : ℤ) else 0 := by
  by_cases hk : 0 ≤ k
  · rw [pGenCoeff_of_nonneg n 0 hk, ite_eq_left hk, pGenPoly_zero_right, add_comm,
      Polynomial.coeff_X_add_one_pow]
  · have hkn : k < 0 := not_le.mp hk
    rw [pGenCoeff_of_neg n 0 hkn, ite_eq_right hk]

/-- Step identity `pGenPoly (n + 1) i = pGenPoly n i * (1 + X)` when `2 * i ≤ n`. -/
theorem pGenPoly_succ_left {n i : ℕ} (hi : 2 * i ≤ n) :
    pGenPoly (n + 1) i = pGenPoly n i * (1 + Polynomial.X) := by
  rw [pGenPoly_def, pGenPoly_def, show n + 1 - 2 * i = (n - 2 * i) + 1 by omega, pow_succ]
  ring

/-- Pascal-type recurrence for `pGenCoeff` in `n` when `2 * i ≤ n`. -/
theorem pGenCoeff_succ_left {n i : ℕ} (hi : 2 * i ≤ n) (k : ℤ) :
    pGenCoeff (n + 1) i k = pGenCoeff n i k + pGenCoeff n i (k - 1) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [pGenCoeff_of_nonneg _ _ hk, pGenPoly_succ_left hi, mul_add, mul_one,
      Polynomial.coeff_add, Int.toNat_natCast, pGenCoeff_of_nonneg _ _ hk, Int.toNat_natCast]
    cases m with
    | zero => simp
    | succ m' =>
      rw [Polynomial.coeff_mul_X,
        pGenCoeff_of_nonneg _ _ (by omega : 0 ≤ ((m' + 1 : ℕ) : ℤ) - 1),
        show (((m' + 1 : ℕ) : ℤ) - 1).toNat = m' by omega]
  · have hkn : k < 0 := not_le.mp hk
    rw [pGenCoeff_of_neg _ _ hkn, pGenCoeff_of_neg _ _ hkn,
      pGenCoeff_of_neg _ _ (by omega : k - 1 < 0), add_zero]

/-- Multiplicative step `pGenPoly (n + 2) (i + 1) = pGenPoly n i * (1 + X + X^2)` (`lem:gen_poly`
part 1). -/
theorem pGenPoly_add_two_succ (n i : ℕ) :
    pGenPoly (n + 2) (i + 1) =
      pGenPoly n i * (1 + Polynomial.X + Polynomial.X ^ 2) := by
  rw [pGenPoly_def, pGenPoly_def, show n + 2 - 2 * (i + 1) = n - 2 * i by omega, pow_succ]
  ring

/-- Three-term recurrence `lem:gen_poly` (1) for `pGenCoeff`. -/
theorem pGenCoeff_add_two_succ (n i : ℕ) (k : ℤ) :
    pGenCoeff (n + 2) (i + 1) k =
      pGenCoeff n i k + pGenCoeff n i (k - 1) + pGenCoeff n i (k - 2) := by
  have hmul : pGenPoly (n + 2) (i + 1) =
      pGenPoly n i + pGenPoly n i * Polynomial.X ^ 1 + pGenPoly n i * Polynomial.X ^ 2 := by
    rw [pGenPoly_add_two_succ]; ring
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [pGenCoeff_of_nonneg _ _ hk, hmul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow', Int.toNat_natCast,
      pGenCoeff_of_nonneg _ _ hk, Int.toNat_natCast]
    rcases m with _ | _ | m'
    · simp
    · simp [pGenCoeff_of_nonneg n i (le_refl 0)]
    · rw [ite_eq_left (by omega : 1 ≤ m' + 2), ite_eq_left (by omega : 2 ≤ m' + 2),
        pGenCoeff_of_nonneg _ _ (by omega : 0 ≤ ((m' + 2 : ℕ) : ℤ) - 1),
        pGenCoeff_of_nonneg _ _ (by omega : 0 ≤ ((m' + 2 : ℕ) : ℤ) - 2),
        show (((m' + 2 : ℕ) : ℤ) - 1).toNat = m' + 2 - 1 by omega,
        show (((m' + 2 : ℕ) : ℤ) - 2).toNat = m' + 2 - 2 by omega]
  · have hkn : k < 0 := not_le.mp hk
    rw [pGenCoeff_of_neg _ _ hkn, pGenCoeff_of_neg _ _ hkn,
      pGenCoeff_of_neg _ _ (by omega : k - 1 < 0),
      pGenCoeff_of_neg _ _ (by omega : k - 2 < 0), add_zero, add_zero]

private lemma choose_pred_le_choose {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    n.choose (k - 1) ≤ n.choose k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk1
  have h := Nat.choose_succ_right_eq n k'
  have hmul : n.choose k' * (k' + 1) ≤ n.choose (k' + 1) * (k' + 1) := by
    rw [h]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k')

/-- **Zero-row Specht dimension formula** (`rem:dim_i-zero-row`):
$\chi^{(n-k, k)}(\mathrm{id}) = \binom{n}{k} - \binom{n}{k-1}$ for `k ≥ 1`, and `1` for `k = 0`. -/
theorem spechtChar_twoRow_one (n k : ℕ) (hk : 2 * k ≤ n) :
    TauCeti.spechtChar (Nat.Partition.twoRow n k hk) 1 =
      if k = 0 then 1 else (n.choose k : ℤ) - (n.choose (k - 1) : ℤ) := by
  rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule,
    card_twoRow_syt_eq_card_NLP, card_NLP n k hk]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [ite_eq_right hk0, ite_eq_right hk0, Int.ofNat_sub (choose_pred_le_choose hk1 hk)]

/-- Closed formula for `twoRowAlpha n k 0` (`rem:dim_i-zero-row`). -/
theorem twoRowAlpha_zero {n : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hkn : 2 * k.toNat ≤ n) :
    twoRowAlpha n k 0 =
      if k = 0 then 1
      else ((n.choose k.toNat : ℤ) - (n.choose (k.toNat - 1) : ℤ) : ℚ) := by
  rw [twoRowAlpha_eq_alpha hk0 hkn (Nat.zero_le n), alpha_zero,
    spechtChar_twoRow_one n k.toNat hkn]
  have hk_eq : k.toNat = 0 ↔ k = 0 := by omega
  by_cases hkz : k = 0
  · subst hkz; simp
  · rw [ite_eq_right (mt hk_eq.mp hkz), ite_eq_right hkz]
    push_cast; rfl

/-- Strict positivity of `twoRowAlpha n k 0` within `0 ≤ k` and `2 * k ≤ n`. -/
theorem twoRowAlpha_zero_pos {n : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hkn : 2 * k.toNat ≤ n) :
    0 < twoRowAlpha n k 0 := by
  rw [twoRowAlpha_eq_alpha hk0 hkn (Nat.zero_le n), alpha_zero]
  exact_mod_cast TauCeti.spechtChar_one_pos (Nat.Partition.twoRow n k.toNat hkn)

/-! ## 2. Tree $q$-Laplacian Immanant Expansions (`lem:prelim_part` and `eqn:main`) -/

/-- **Normalized tree immanant expansion** (`lem:prelim_part`): for any tree `T` on `V`,
bijection `e : V ≃ Fin n`, partition `μ ⊢ n`, and `q : R`,
$\overline{\mathrm{imm}}_\mu(L_q(T)) = \frac{1}{\chi^\mu(1)} \sum_{i=0}^{\lfloor n/2 \rfloor}
a_i^T(q^2)\, 2^i \alpha_{n,\mu,i}$. -/
theorem lem_prelim_part {V R : Type*} [Fintype V] [DecidableEq V] [Field R] [CharZero R]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    (μ : n.Partition) (q : R) :
    normSpechtImmanant μ ((T.qLaplacian q).submatrix e.symm e.symm) =
      (∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          (2 : R) ^ i * (alpha μ i : R)) /
      (TauCeti.spechtChar μ 1 : R) := by
  rw [normSpechtImmanant_def, hT.spechtImmanant_qLaplacian_eq e μ q]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← two_pow_mul_alpha_cast (R := R) μ i, mul_assoc]

/-- Specialization of `lem_prelim_part` to `V = Fin n`. -/
theorem normSpechtImmanant_qLaplacian_eq_fin {n : ℕ} {R : Type*} [Field R] [CharZero R]
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree) (μ : n.Partition) (q : R) :
    normSpechtImmanant μ (T.qLaplacian q) =
      (∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          (2 : R) ^ i * (alpha μ i : R)) /
      (TauCeti.spechtChar μ 1 : R) := by
  simpa using lem_prelim_part hT (Equiv.refl (Fin n)) μ q

/-- **Two-rowed tree immanant expansion** (`eqn:main`): for any tree `T` on `V` and `2 * k ≤ n`,
$\overline{\mathrm{TwoRow\_imm}}_k(L_q(T)) = \frac{1}{\alpha_{n,k,0}}
\sum_{i=0}^{\lfloor n/2 \rfloor} a_i^T(q^2)\, 2^i \alpha_{n,k,i}$. -/
theorem eqn_main {V R : Type*} [Fintype V] [DecidableEq V] [Field R] [CharZero R]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    {k : ℕ} (hk : 2 * k ≤ n) (q : R) :
    twoRowNormImm hk ((T.qLaplacian q).submatrix e.symm e.symm) =
      (∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          (2 : R) ^ i * (twoRowAlpha n k i : R)) /
      (twoRowAlpha n k 0 : R) := by
  rw [twoRowNormImm_def, lem_prelim_part hT e _ q]
  have hden : (twoRowAlpha n k 0 : R) =
      (TauCeti.spechtChar (Nat.Partition.twoRow n k hk) 1 : R) := by
    rw [twoRowAlpha_nat hk (Nat.zero_le n), alpha_zero, Rat.cast_intCast]
  rw [hden]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [twoRowAlpha_nat hk (by omega : 2 * i ≤ n)]

/-- Specialization of `eqn_main` to `V = Fin n`. -/
theorem eqn_main_fin {n : ℕ} {R : Type*} [Field R] [CharZero R]
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (hk : 2 * k ≤ n) (q : R) :
    twoRowNormImm hk (T.qLaplacian q) =
      (∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          (2 : R) ^ i * (twoRowAlpha n k i : R)) /
      (twoRowAlpha n k 0 : R) := by
  simpa using eqn_main hT (Equiv.refl (Fin n)) hk q

/-- Ratio-expanded form of `eqn_main` matching `draft.tex:805`:
$\overline{\mathrm{TwoRow\_imm}}_k(L_q(T)) = \sum_{i=0}^{\lfloor n/2 \rfloor}
a_i^T(q^2)\, 2^i \frac{\alpha_{n,k,i}}{\alpha_{n,k,0}}$. -/
theorem eqn_main_ratio {V R : Type*} [Fintype V] [DecidableEq V] [Field R] [CharZero R]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    {k : ℕ} (hk : 2 * k ≤ n) (q : R) :
    twoRowNormImm hk ((T.qLaplacian q).submatrix e.symm e.symm) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          (2 : R) ^ i * ((twoRowAlpha n k i / twoRowAlpha n k 0 : ℚ) : R) := by
  rw [eqn_main hT e hk q, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Rat.cast_div, mul_div_assoc]

/-- Specialization of `eqn_main_ratio` to `V = Fin n`. -/
theorem eqn_main_ratio_fin {n : ℕ} {R : Type*} [Field R] [CharZero R]
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (hk : 2 * k ≤ n) (q : R) :
    twoRowNormImm hk (T.qLaplacian q) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          (2 : R) ^ i * ((twoRowAlpha n k i / twoRowAlpha n k 0 : ℚ) : R) := by
  simpa using eqn_main_ratio hT (Equiv.refl (Fin n)) hk q

/-! ## 3. Hook Character Generating Function and Closed Form (`thm:hook_imm_ineqs` prep) -/

/-- Specht character on the identity for `Nat.Partition.hookPartition n s` (`s < n`). -/
theorem spechtChar_hookPartition_one {n s : ℕ} (hs : s < n) :
    TauCeti.spechtChar (Nat.Partition.hookPartition n s) 1 = ((n - 1).choose s : ℤ) := by
  rw [TauCeti.spechtChar_one,
    PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition hs]

/-- Specht character on the identity for `hookPartitionOfFirst hk1 hkn`. -/
theorem spechtChar_hookPartitionOfFirst_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    TauCeti.spechtChar (hookPartitionOfFirst hk1 hkn) 1 = ((n - 1).choose (k - 1) : ℤ) := by
  rw [hookPartitionOfFirst_def, spechtChar_hookPartition_one (by omega),
    ← Nat.choose_symm (by omega : n - k ≤ n - 1)]
  congr 2; omega

private lemma twoCyclePartition_add_two_succ_parts {m j : ℕ} (hj : 2 * j ≤ m) :
    (Equiv.Perm.twoCyclePartition (m + 2) (j + 1)).parts =
      2 ::ₘ (Equiv.Perm.twoCyclePartition m j).parts := by
  rw [Equiv.Perm.twoCyclePartition_parts (by omega : 2 * (j + 1) ≤ m + 2),
    Equiv.Perm.twoCyclePartition_parts hj, Multiset.replicate_succ, Multiset.cons_add,
    show m + 2 - 2 * (j + 1) = m - 2 * j by omega]

private lemma isRimHook_hookPartition_add_two_iff {m s : ℕ} (hm : 1 ≤ m) (hs : s < m + 2)
    (τ : m.Partition) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).IsRimHook
        (YoungDiagram.ofPartition τ) ↔
      (s < m ∧ τ = Nat.Partition.hookPartition m s) ∨
        (2 ≤ s ∧ τ = Nat.Partition.hookPartition m (s - 2)) := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)
  set ν := YoungDiagram.ofPartition τ
  have hμ0 : μ.rowLen 0 = m + 2 - s := Nat.Partition.rowLen_ofPartition_hookPartition_zero hs
  have hμpos : ∀ r, 1 ≤ r → μ.rowLen r = if r ≤ s then 1 else 0 :=
    fun r hr ↦ Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hs hr
  constructor
  · intro h
    have hrow1 : ν.rowLen 1 ≤ 1 := by
      have hle := YoungDiagram.rowLen_le_of_le h.le 1
      rw [hμpos 1 le_rfl] at hle
      split_ifs at hle <;> omega
    have hhook := (Nat.Partition.isHook_iff τ).mp
      ((Nat.Partition.isHook_iff_rowLen_one_le_one hm τ).mpr hrow1)
    rcases hhook with ⟨t, ht, rfl⟩
    have hν0 : (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen 0 = m - t :=
      Nat.Partition.rowLen_ofPartition_hookPartition_zero ht
    have hνpos : ∀ r, 1 ≤ r →
        (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen r =
          if r ≤ t then 1 else 0 :=
      fun r hr ↦ Nat.Partition.rowLen_ofPartition_hookPartition_of_pos ht hr
    have hle0 := YoungDiagram.rowLen_le_of_le h.le 0
    change (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen 0 ≤
      μ.rowLen 0 at hle0
    rw [hν0, hμ0] at hle0
    have hts : t ≤ s := by
      by_cases ht0 : t = 0
      · omega
      · have hlet := YoungDiagram.rowLen_le_of_le h.le t
        change (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen t ≤
          μ.rowLen t at hlet
        rw [hνpos t (by omega), ite_eq_left le_rfl, hμpos t (by omega)] at hlet
        by_contra hnot
        rw [ite_eq_right hnot] at hlet
        omega
    rcases (by omega : t = s ∨ s = t + 1 ∨ s = t + 2) with rfl | hst | hst
    · exact Or.inl ⟨ht, rfl⟩
    · exfalso
      have h0lt :
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen 0 < μ.rowLen 0 := by
        rw [hν0, hμ0]; omega
      have hs_lt :
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen s < μ.rowLen s := by
        rw [hνpos s (by omega), hμpos s (by omega), ite_eq_right (by omega),
          ite_eq_left le_rfl]
        exact Nat.one_pos
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · have hs1 : s = 1 := by omega
        subst hs1
        have hstep := h.rowLen_succ 0 h0lt hs_lt
        change μ.rowLen 1 =
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m 0)).rowLen 0 + 1 at hstep
        rw [hμpos 1 le_rfl, ite_eq_left (le_refl 1), hν0, Nat.sub_zero] at hstep
        omega
      · have h1lt :
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition m t)).rowLen 1 <
              μ.rowLen 1 :=
          h.ordConnected.out h0lt hs_lt ⟨by omega, by omega⟩
        rw [hνpos 1 le_rfl, ite_eq_left (by omega : 1 ≤ t), hμpos 1 le_rfl,
          ite_eq_left (by omega : 1 ≤ s)] at h1lt
        exact lt_irrefl 1 h1lt
    · exact Or.inr ⟨by omega, by congr 2; omega⟩
  · rintro (⟨hsm, rfl⟩ | ⟨hs2, rfl⟩)
    · have hν0 : (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)).rowLen 0 = m - s :=
        Nat.Partition.rowLen_ofPartition_hookPartition_zero hsm
      have hνpos : ∀ r, 1 ≤ r →
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)).rowLen r =
            if r ≤ s then 1 else 0 :=
        fun r hr ↦ Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hsm hr
      refine ⟨YoungDiagram.le_of_forall_rowLen_le fun r ↦ ?_, fun heq ↦ ?_,
        ⟨fun a ha b hb c hc ↦ ?_⟩, fun i hi hi' ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos r with rfl | hr
        · rw [hν0, hμ0]; omega
        · rw [hνpos r hr, hμpos r hr]
      · have h0 := congrArg (fun D : YoungDiagram ↦ D.rowLen 0) heq
        change (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)).rowLen 0 =
          μ.rowLen 0 at h0
        rw [hν0, hμ0] at h0; omega
      · have ha0 : a = 0 := by
          by_contra ha_ne
          have hp :
              (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)).rowLen a <
                μ.rowLen a := ha
          rw [hνpos a (Nat.pos_of_ne_zero ha_ne), hμpos a (Nat.pos_of_ne_zero ha_ne)] at hp
          exact lt_irrefl _ hp
        have hb0 : b = 0 := by
          by_contra hb_ne
          have hp :
              (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)).rowLen b <
                μ.rowLen b := hb
          rw [hνpos b (Nat.pos_of_ne_zero hb_ne), hμpos b (Nat.pos_of_ne_zero hb_ne)] at hp
          exact lt_irrefl _ hp
        have hc0 : c = 0 := by obtain ⟨hac, hcb⟩ := Set.mem_Icc.mp hc; omega
        subst hc0
        change (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)).rowLen 0 < μ.rowLen 0
        rw [hν0, hμ0]; omega
      · rw [hνpos (i + 1) (Nat.succ_pos i), hμpos (i + 1) (Nat.succ_pos i)] at hi'
        exact absurd hi' (lt_irrefl _)
    · have hs2lt : s - 2 < m := by omega
      have hν0 :
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))).rowLen 0 =
            m - (s - 2) :=
        Nat.Partition.rowLen_ofPartition_hookPartition_zero hs2lt
      have hνpos : ∀ r, 1 ≤ r →
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))).rowLen r =
            if r ≤ s - 2 then 1 else 0 :=
        fun r hr ↦ Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hs2lt hr
      refine ⟨YoungDiagram.le_of_forall_rowLen_le fun r ↦ ?_, fun heq ↦ ?_,
        ⟨fun a ha b hb c hc ↦ ?_⟩, fun i hi hi' ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos r with rfl | hr
        · rw [hν0, hμ0]; omega
        · rw [hνpos r hr, hμpos r hr]; split_ifs <;> omega
      · have h0 := congrArg (fun D : YoungDiagram ↦ D.rowLen s) heq
        change (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))).rowLen s =
          μ.rowLen s at h0
        rw [hνpos s (by omega), ite_eq_right (by omega), hμpos s (by omega),
          ite_eq_left le_rfl] at h0
        omega
      · have hlt : ∀ r,
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))).rowLen r <
              μ.rowLen r ↔ r = s - 1 ∨ r = s := fun r ↦ by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · rw [hν0, hμ0]; omega
          · rw [hνpos r hr, hμpos r hr]; split_ifs <;> omega
        have ha' := (hlt a).mp ha
        have hb' := (hlt b).mp hb
        obtain ⟨hac, hcb⟩ := Set.mem_Icc.mp hc
        exact (hlt c).mpr (by omega)
      · have hlt : ∀ r,
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))).rowLen r <
              μ.rowLen r ↔ r = s - 1 ∨ r = s := fun r ↦ by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · rw [hν0, hμ0]; omega
          · rw [hνpos r hr, hμpos r hr]; split_ifs <;> omega
        have hi1 := (hlt i).mp hi
        have hi2 := (hlt (i + 1)).mp hi'
        have hi_eq : i = s - 1 := by omega
        subst hi_eq
        change μ.rowLen (s - 1 + 1) =
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))).rowLen (s - 1) + 1
        rw [show s - 1 + 1 = s by omega, hμpos s (by omega), ite_eq_left le_rfl,
          hνpos (s - 1) (by omega), ite_eq_right (by omega)]

private lemma rimHookHeight_hookPartition_add_two_self {m s : ℕ} (hs : s < m) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).rimHookHeight
        (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)) = 0 := by
  have hrows :
      (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).rimHookRows
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m s)) = Finset.Icc 0 0 := by
    ext r
    rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero (d := m + 2) (by omega),
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (d := m) hs]; omega
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos (d := m + 2) (by omega) hr,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos (d := m) hs hr]; omega
  rw [YoungDiagram.rimHookHeight_eq_sub hrows]

private lemma rimHookHeight_hookPartition_add_two_sub_two {m s : ℕ}
    (hs2 : 2 ≤ s) (hs : s < m + 2) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).rimHookHeight
        (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))) = 1 := by
  have hrows :
      (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).rimHookRows
          (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (s - 2))) =
        Finset.Icc (s - 1) s := by
    ext r
    rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero (d := m + 2) hs,
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (d := m) (by omega : s - 2 < m)]
      omega
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos (d := m + 2) hs hr,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos (d := m) (by omega : s - 2 < m) hr]
      split_ifs <;> omega
  rw [YoungDiagram.rimHookHeight_eq_sub hrows]; omega

private lemma spechtChar_hookPartition_twoStep {m j s : ℕ} (hm : 1 ≤ m) (hj : 2 * j ≤ m)
    (hs : s < m + 2) :
    TauCeti.spechtChar (Nat.Partition.hookPartition (m + 2) s)
        (Equiv.Perm.twoCyclePerm (m + 2) (j + 1)) =
      (if s < m then
        TauCeti.spechtChar (Nat.Partition.hookPartition m s) (Equiv.Perm.twoCyclePerm m j)
      else 0) -
      (if 2 ≤ s then
        TauCeti.spechtChar (Nat.Partition.hookPartition m (s - 2)) (Equiv.Perm.twoCyclePerm m j)
      else 0) := by
  classical
  rw [Equiv.Perm.spechtChar_twoCyclePerm_eq_value,
    TauCeti.spechtCharValue_eq_sum_rimHook (Nat.Partition.hookPartition (m + 2) s)
      (Equiv.Perm.twoCyclePartition (m + 2) (j + 1)) (Equiv.Perm.twoCyclePartition m j)
      (twoCyclePartition_add_two_succ_parts hj)]
  simp_rw [← Equiv.Perm.spechtChar_twoCyclePerm_eq_value]
  rw [Finset.sum_filter]
  have hterm : ∀ τ : m.Partition,
      (if (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).IsRimHook
          (YoungDiagram.ofPartition τ) then
        (-1 : ℤ) ^ (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + 2) s)).rimHookHeight
            (YoungDiagram.ofPartition τ) *
          TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j)
      else 0) =
      (if s < m ∧ τ = Nat.Partition.hookPartition m s then
        TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j)
      else 0) +
      (if 2 ≤ s ∧ τ = Nat.Partition.hookPartition m (s - 2) then
        -TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j)
      else 0) := fun τ ↦ by
    rw [isRimHook_hookPartition_add_two_iff hm hs τ]
    by_cases h1 : s < m ∧ τ = Nat.Partition.hookPartition m s <;>
      by_cases h2 : 2 ≤ s ∧ τ = Nat.Partition.hookPartition m (s - 2)
    · exfalso
      have heq := Nat.Partition.hookPartition_injective h1.1 (by omega : s - 2 < m)
        (h1.2.symm.trans h2.2)
      omega
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1), h1.2,
        rimHookHeight_hookPartition_add_two_self h1.1, pow_zero, one_mul, add_zero]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2), h2.2,
        rimHookHeight_hookPartition_add_two_sub_two h2.1 hs, pow_one, zero_add]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : (∑ τ : m.Partition,
      if s < m ∧ τ = Nat.Partition.hookPartition m s then
        TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j)
      else 0) =
      if s < m then
        TauCeti.spechtChar (Nat.Partition.hookPartition m s) (Equiv.Perm.twoCyclePerm m j)
      else 0 := by
    by_cases hsm : s < m
    · simp only [hsm, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hsm]
  have hS2 : (∑ τ : m.Partition,
      if 2 ≤ s ∧ τ = Nat.Partition.hookPartition m (s - 2) then
        -TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j)
      else 0) =
      if 2 ≤ s then
        -TauCeti.spechtChar (Nat.Partition.hookPartition m (s - 2)) (Equiv.Perm.twoCyclePerm m j)
      else 0 := by
    by_cases hs2 : 2 ≤ s
    · simp only [hs2, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hs2]
  rw [hS1, hS2, sub_eq_add_neg]
  congr 1
  by_cases hs2 : 2 ≤ s <;> simp [hs2]

private lemma sum_hookPartition_twoCyclePerm_mul_pow_even {R : Type*} [CommRing R] :
    ∀ (j : ℕ), 1 ≤ j → ∀ (x : R),
      ∑ s ∈ Finset.range (2 * j),
          (TauCeti.spechtChar (Nat.Partition.hookPartition (2 * j) s)
              (Equiv.Perm.twoCyclePerm (2 * j) j) : R) *
            x ^ s =
        (1 - x) ^ j * (1 + x) ^ (j - 1)
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, x => by
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Nat.Partition.hookPartition_zero (by omega),
      Nat.Partition.hookPartition_sub_one (by omega), TauCeti.spechtChar_indiscrete,
      TauCeti.spechtChar_ones, Equiv.Perm.sign_twoCyclePerm (by omega)]
    norm_num; ring
  | j + 2, _, x => by
    set m := 2 * (j + 1)
    have hm1 : 1 ≤ m := by omega
    have hjm : 2 * (j + 1) ≤ m := le_rfl
    have ih := sum_hookPartition_twoCyclePerm_mul_pow_even (j + 1) (by omega) x
    rw [show j + 1 - 1 = j by omega] at ih
    rw [show 2 * (j + 2) = m + 2 by omega]
    have hcongr : ∑ s ∈ Finset.range (m + 2),
        (TauCeti.spechtChar (Nat.Partition.hookPartition (m + 2) s)
            (Equiv.Perm.twoCyclePerm (m + 2) (j + 2)) : R) * x ^ s =
        ∑ s ∈ Finset.range (m + 2),
          ((if s < m then
            (TauCeti.spechtChar (Nat.Partition.hookPartition m s)
              (Equiv.Perm.twoCyclePerm m (j + 1)) : R) else 0) -
          (if 2 ≤ s then
            (TauCeti.spechtChar (Nat.Partition.hookPartition m (s - 2))
              (Equiv.Perm.twoCyclePerm m (j + 1)) : R) else 0)) * x ^ s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' : s < m + 2 := Finset.mem_range.mp hs
      have hstep := spechtChar_hookPartition_twoStep hm1 hjm hs'
      have hcast := congrArg (Int.cast : ℤ → R) hstep
      push_cast at hcast
      rw [hcast]
    rw [hcongr]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ s ∈ Finset.range (m + 2),
        (if s < m then
          (TauCeti.spechtChar (Nat.Partition.hookPartition m s)
            (Equiv.Perm.twoCyclePerm m (j + 1)) : R) else 0) * x ^ s) =
        (1 - x) ^ (j + 1) * (1 + x) ^ j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero, show ¬ m + 1 < m by omega]
      rw [← ih]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [ite_eq_left (Finset.mem_range.mp hs)]
    have h2 : (∑ s ∈ Finset.range (m + 2),
        (if 2 ≤ s then
          (TauCeti.spechtChar (Nat.Partition.hookPartition m (s - 2))
            (Equiv.Perm.twoCyclePerm m (j + 1)) : R) else 0) * x ^ s) =
        x ^ 2 * ((1 - x) ^ (j + 1) * (1 + x) ^ j) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte, zero_mul, add_zero]
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ite_eq_left (by omega : 2 ≤ s + 2)]
      dsimp only [m]
      rw [show (s + 1) + 1 - 2 = s by omega, show (s + 1) + 1 = s + 2 by omega, pow_add]
      ring
    rw [h1, h2]
    calc (1 - x) ^ (j + 1) * (1 + x) ^ j - x ^ 2 * ((1 - x) ^ (j + 1) * (1 + x) ^ j)
      _ = ((1 - x) * (1 + x)) * ((1 - x) ^ (j + 1) * (1 + x) ^ j) := by ring
      _ = (1 - x) ^ (j + 2) * (1 + x) ^ (j + 2 - 1) := by
          rw [show j + 2 - 1 = j + 1 by omega]; ring

/-- **Hook character generating function on two-cycle involutions**: for `1 ≤ n`, `2 * j ≤ n`,
any commutative ring `R`, and `x : R`,
$\sum_{s=0}^{n-1} \chi^{(n-s, 1^s)}(\pi_j) x^s = (1 - x)^j (1 + x)^{n - 1 - j}$. -/
theorem sum_hookPartition_twoCyclePerm_mul_pow {R : Type*} [CommRing R]
    {n j : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ n) (x : R) :
    ∑ s ∈ Finset.range n,
        (TauCeti.spechtChar (Nat.Partition.hookPartition n s) (Equiv.Perm.twoCyclePerm n j) : R) *
          x ^ s =
      (1 - x) ^ j * (1 + x) ^ (n - 1 - j) := by
  rcases eq_or_lt_of_le hj with hjeq | hjlt
  · subst hjeq
    have hj1 : 1 ≤ j := by omega
    rw [sum_hookPartition_twoCyclePerm_mul_pow_even j hj1 x,
      show 2 * j - 1 - j = j - 1 by omega]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
    have hjm : 2 * j ≤ m := by omega
    simp_rw [Equiv.Perm.spechtChar_twoCyclePerm_eq_value,
      Equiv.Perm.twoCyclePartition_succ_eq_adjoinOne hjm]
    rw [Nat.Partition.sum_hookPartition_spechtCharValue_mul_pow m
      (Equiv.Perm.twoCyclePartition m j) x,
      Equiv.Perm.twoCyclePartition_parts hjm, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_replicate,
      Multiset.prod_replicate]
    have hev : (1 : R) - (-x) ^ 2 = (1 - x) * (1 + x) := by ring
    have hod : (1 : R) - (-x) ^ 1 = 1 + x := by ring
    rw [hev, hod, mul_pow, mul_assoc, ← pow_add,
      show m + 1 - 1 - j = j + (m - 2 * j) by omega]

/-- **Binomial transform of hook characters on two-cycle involutions**:
for `1 ≤ n`, `s < n`, and `2 * i ≤ n`,
$\sum_{j=0}^i \binom{i}{j} \chi^{(n - s, 1^s)}(\pi_j) = 2^i \binom{n - 1 - i}{s}$. -/
theorem sum_choose_spechtChar_hookPartition {R : Type*} [CommRing R]
    {n s i : ℕ} (hn : 1 ≤ n) (hs : s < n) (hi : 2 * i ≤ n) :
    ∑ j ∈ Finset.range (i + 1),
        (i.choose j : R) *
          (TauCeti.spechtChar (Nat.Partition.hookPartition n s)
              (Equiv.Perm.twoCyclePerm n j) : R) =
      (2 : R) ^ i * ((n - 1 - i).choose s : R) := by
  have hint :
      ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℤ) *
            TauCeti.spechtChar (Nat.Partition.hookPartition n s) (Equiv.Perm.twoCyclePerm n j) =
        2 ^ i * ((n - 1 - i).choose s : ℤ) := by
    have hin : i ≤ n - 1 := by omega
    have hpoly :
        (∑ s' ∈ Finset.range n,
          (∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℤ) *
              TauCeti.spechtChar (Nat.Partition.hookPartition n s')
                (Equiv.Perm.twoCyclePerm n j)) •
            Polynomial.X ^ s') =
          (2 : Polynomial ℤ) ^ i * (1 + Polynomial.X) ^ (n - 1 - i) := by
      simp_rw [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ j ∈ Finset.range (i + 1), ∑ s' ∈ Finset.range n,
            (i.choose j : Polynomial ℤ) *
              (TauCeti.spechtChar (Nat.Partition.hookPartition n s')
                (Equiv.Perm.twoCyclePerm n j) : Polynomial ℤ) * Polynomial.X ^ s'
        _ = ∑ j ∈ Finset.range (i + 1), (i.choose j : Polynomial ℤ) *
              ∑ s' ∈ Finset.range n,
                (TauCeti.spechtChar (Nat.Partition.hookPartition n s')
                  (Equiv.Perm.twoCyclePerm n j) : Polynomial ℤ) * Polynomial.X ^ s' := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = ∑ j ∈ Finset.range (i + 1), (i.choose j : Polynomial ℤ) *
              ((1 - Polynomial.X) ^ j * (1 + Polynomial.X) ^ (n - 1 - j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
            rw [sum_hookPartition_twoCyclePerm_mul_pow hn hjn Polynomial.X]
        _ = (1 + Polynomial.X) ^ (n - 1 - i) *
              ∑ j ∈ Finset.range (i + 1),
                (1 - Polynomial.X) ^ j * (1 + Polynomial.X) ^ (i - j) *
                  (i.choose j : Polynomial ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show n - 1 - j = (n - 1 - i) + (i - j) by omega, pow_add]
            ring
        _ = (1 + Polynomial.X) ^ (n - 1 - i) * ((1 - Polynomial.X) + (1 + Polynomial.X)) ^ i := by
            rw [add_pow (1 - Polynomial.X) (1 + Polynomial.X) i]
        _ = (2 : Polynomial ℤ) ^ i * (1 + Polynomial.X) ^ (n - 1 - i) := by
            rw [show (1 - Polynomial.X + (1 + Polynomial.X) : Polynomial ℤ) = 2 by ring, mul_comm]
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff s) hpoly
    have hpoly_lhs :
        (∑ s' ∈ Finset.range n,
          ((∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℤ) *
              TauCeti.spechtChar (Nat.Partition.hookPartition n s')
                (Equiv.Perm.twoCyclePerm n j)) • Polynomial.X ^ s')).coeff s =
        ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℤ) *
            TauCeti.spechtChar (Nat.Partition.hookPartition n s)
              (Equiv.Perm.twoCyclePerm n j) := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne; simp [hne.symm]
      · intro hns; exact absurd (Finset.mem_range.mpr hs) hns
    rw [hpoly_lhs, show (2 : Polynomial ℤ) ^ i = Polynomial.C ((2 : ℤ) ^ i) by simp,
      Polynomial.coeff_C_mul, add_comm 1 Polynomial.X, Polynomial.coeff_X_add_one_pow] at hcoeff
    simpa using hcoeff
  have hcast := congrArg (Int.cast : ℤ → R) hint
  push_cast at hcast
  exact hcast

/-- Closed form for `alpha` at hook partitions:
$\alpha_{n, (n - s, 1^s), i} = \binom{n - 1 - i}{s}$ for `1 ≤ n`, `s < n`, `2 * i ≤ n`. -/
theorem alpha_hookPartition {n s i : ℕ} (hn : 1 ≤ n) (hs : s < n) (hi : 2 * i ≤ n) :
    alpha (Nat.Partition.hookPartition n s) i = ((n - 1 - i).choose s : ℚ) := by
  rw [alpha_def, sum_choose_spechtChar_hookPartition (R := ℚ) hn hs hi,
    mul_div_cancel_left₀ _ (by positivity)]

/-- Closed form for `alpha` at `hookPartitionOfFirst hk1 hkn`:
$\alpha_{n, (k, 1^{n-k}), i} = \binom{n - 1 - i}{n - k}$ for `1 ≤ k ≤ n` and `2 * i ≤ n`. -/
theorem alpha_hookPartitionOfFirst {n k i : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hi : 2 * i ≤ n) :
    alpha (hookPartitionOfFirst hk1 hkn) i = ((n - 1 - i).choose (n - k) : ℚ) := by
  rw [hookPartitionOfFirst_def]
  exact alpha_hookPartition (by omega) (by omega) hi

/-! ## 4. Two-Row Murnaghan--Nakayama 1- and 2-Rim-Hook Branching Lemmas -/

private lemma finCastSuccHom_swap (m : ℕ) (a b : Fin m) :
    Equiv.Perm.finCastSuccHom m (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  ext x
  induction x using Fin.lastCases with
  | last =>
    rw [Equiv.Perm.finCastSuccHom_apply_last,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
  | cast i =>
    rw [Equiv.Perm.finCastSuccHom_apply_castSucc, Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]

/-- When `2 * j ≤ m`, `twoCyclePerm (m + 1) j` equals `finCastSuccHom m (twoCyclePerm m j)`. -/
theorem twoCyclePerm_succ_eq_finCastSuccHom {m j : ℕ} (hj : 2 * j ≤ m) :
    Equiv.Perm.twoCyclePerm (m + 1) j =
      Equiv.Perm.finCastSuccHom m (Equiv.Perm.twoCyclePerm m j) := by
  rw [Equiv.Perm.twoCyclePerm_def, Equiv.Perm.twoCyclePerm_def,
    ite_eq_left (by omega : 2 * j ≤ m + 1), ite_eq_left hj, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  rw [List.mem_range] at ht
  have h1 : 2 * t + 1 < m := by omega
  have h2 : 2 * t + 1 < m + 1 := by omega
  rw [Function.comp_def]
  dsimp only
  rw [dite_eq_left h1, dite_eq_left h2, finCastSuccHom_swap]
  rfl

private lemma eq_twoRow_of_colLen_le_two {m : ℕ} {μ : m.Partition}
    (hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 2) :
    ∃ (t : ℕ) (ht : 2 * t ≤ m), μ = Nat.Partition.twoRow m t ht := by
  set t := (YoungDiagram.ofPartition μ).rowLen 1
  have hcard : (YoungDiagram.ofPartition μ).rowLen 0 + t = m := by
    have hc := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition μ) hcol
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hc
    exact hc.symm
  have hanti : t ≤ (YoungDiagram.ofPartition μ).rowLen 0 :=
    (YoungDiagram.ofPartition μ).rowLen_anti 0 1 (Nat.zero_le 1)
  have ht2 : 2 * t ≤ m := by omega
  refine ⟨t, ht2,
    YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun r ↦ ?_))⟩
  rcases r with _ | _ | r
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_one]
  · rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (by omega))]

private lemma ofPartition_twoRow_le_succ_iff {m k t : ℕ} (hk : 2 * k ≤ m + 1) (ht : 2 * t ≤ m) :
    YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht) ≤
        YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 1) k hk) ↔
      t = k ∨ t + 1 = k := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [YoungDiagram.rowLen_ofPartition_twoRow_zero,
      YoungDiagram.rowLen_ofPartition_twoRow_zero] at h0
    rw [YoungDiagram.rowLen_ofPartition_twoRow_one,
      YoungDiagram.rowLen_ofPartition_twoRow_one] at h1
    omega
  · intro h r
    rcases r with _ | _ | r
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_zero,
        YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_one,
        YoungDiagram.rowLen_ofPartition_twoRow_one]; omega
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two,
        YoungDiagram.rowLen_ofPartition_twoRow_add_two]

/-- **One-step two-row branching** (`lem:murn-naka-based-recur` character identity):
for `2 * k ≤ m + 1` and `2 * j ≤ m`,
$\chi^{(m+1-k, k)}(\pi_j) = \chi^{(m-k, k)}(\pi_j) + \chi^{(m-k+1, k-1)}(\pi_j)$. -/
theorem twoRow_spechtChar_oneStep {m k j : ℕ} (hk : 2 * k ≤ m + 1) (hj : 2 * j ≤ m) :
    twoRowChar (m + 1) k hk j =
      (if h1 : 2 * k ≤ m then twoRowChar m k h1 j else 0) +
        (if h2 : 1 ≤ k then twoRowChar m (k - 1) (by omega) j else 0) := by
  classical
  rw [twoRowChar_def, twoCyclePerm_succ_eq_finCastSuccHom hj,
    TauCeti.spechtChar_finCastSuccHom, Finset.sum_filter]
  have hterm : ∀ μ : m.Partition,
      (if YoungDiagram.ofPartition μ ≤
          YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 1) k hk) then
        TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
      else 0) =
      (if h1 : ∃ hk1 : 2 * k ≤ m, μ = Nat.Partition.twoRow m k hk1 then
        TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
      else 0) +
      (if h2 : ∃ hk2 : 1 ≤ k, μ = Nat.Partition.twoRow m (k - 1) (by omega) then
        TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
      else 0) := fun μ ↦ by
    by_cases hle : YoungDiagram.ofPartition μ ≤
        YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 1) k hk)
    · have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 2 :=
        (YoungDiagram.colLen_le_of_le hle 0).trans
          (YoungDiagram.colLen_zero_ofPartition_twoRow_le (m + 1) k hk)
      obtain ⟨t, ht, rfl⟩ := eq_twoRow_of_colLen_le_two hcol
      have hts := (ofPartition_twoRow_le_succ_iff hk ht).mp hle
      rcases hts with rfl | htk
      · have h1 : ∃ hk1 : 2 * t ≤ m,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m t hk1 := ⟨ht, rfl⟩
        have h2 : ¬ ∃ hk2 : 1 ≤ t,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (t - 1) (by omega) := by
          rintro ⟨ht1, heq⟩
          have := Nat.Partition.twoRow_inj heq
          omega
        rw [ite_eq_left hle, dite_eq_left h1, dite_eq_right h2, add_zero]
      · have h1 : ¬ ∃ hk1 : 2 * k ≤ m,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m k hk1 := by
          rintro ⟨hk1, heq⟩
          have := Nat.Partition.twoRow_inj heq
          omega
        have h2 : ∃ hk2 : 1 ≤ k,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 1) (by omega) :=
          ⟨by omega, by congr 1; omega⟩
        rw [ite_eq_left hle, dite_eq_right h1, dite_eq_left h2, zero_add]
    · have h1 : ¬ ∃ hk1 : 2 * k ≤ m, μ = Nat.Partition.twoRow m k hk1 := by
        rintro ⟨hk1, rfl⟩
        exact hle ((ofPartition_twoRow_le_succ_iff hk hk1).mpr (Or.inl rfl))
      have h2 : ¬ ∃ hk2 : 1 ≤ k, μ = Nat.Partition.twoRow m (k - 1) (by omega) := by
        rintro ⟨hk2, rfl⟩
        exact hle ((ofPartition_twoRow_le_succ_iff hk (by omega : 2 * (k - 1) ≤ m)).mpr
          (Or.inr (by omega)))
      rw [ite_eq_right hle, dite_eq_right h1, dite_eq_right h2, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : (∑ μ : m.Partition,
      if h1 : ∃ hk1 : 2 * k ≤ m, μ = Nat.Partition.twoRow m k hk1 then
        TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
      else 0) =
      if h1 : 2 * k ≤ m then twoRowChar m k h1 j else 0 := by
    by_cases h1 : 2 * k ≤ m
    · rw [dite_eq_left h1]
      have hcongr : ∀ μ : m.Partition,
          (if h : ∃ hk1 : 2 * k ≤ m, μ = Nat.Partition.twoRow m k hk1 then
            TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
          else 0) =
          if μ = Nat.Partition.twoRow m k h1 then
            TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
          else 0 := fun μ ↦ by
        by_cases hμ : μ = Nat.Partition.twoRow m k h1
        · rw [ite_eq_left hμ, dite_eq_left ⟨h1, hμ⟩]
        · rw [ite_eq_right hμ, dite_eq_right (fun ⟨_, h⟩ ↦ hμ h)]
      simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, twoRowChar_def]
    · rw [dite_eq_right h1]
      exact Finset.sum_eq_zero fun μ _ ↦ dite_eq_right (fun ⟨hh, _⟩ ↦ h1 hh)
  have hS2 : (∑ μ : m.Partition,
      if h2 : ∃ hk2 : 1 ≤ k, μ = Nat.Partition.twoRow m (k - 1) (by omega) then
        TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
      else 0) =
      if h2 : 1 ≤ k then twoRowChar m (k - 1) (by omega) j else 0 := by
    by_cases h2 : 1 ≤ k
    · rw [dite_eq_left h2]
      have hcongr : ∀ μ : m.Partition,
          (if h : ∃ hk2 : 1 ≤ k, μ = Nat.Partition.twoRow m (k - 1) (by omega) then
            TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
          else 0) =
          if μ = Nat.Partition.twoRow m (k - 1) (by omega) then
            TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm m j)
          else 0 := fun μ ↦ by
        by_cases hμ : μ = Nat.Partition.twoRow m (k - 1) (by omega)
        · rw [ite_eq_left hμ, dite_eq_left ⟨h2, hμ⟩]
        · rw [ite_eq_right hμ, dite_eq_right (fun ⟨_, h⟩ ↦ hμ h)]
      simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, twoRowChar_def]
    · rw [dite_eq_right h2]
      exact Finset.sum_eq_zero fun μ _ ↦ dite_eq_right (fun ⟨hh, _⟩ ↦ h2 hh)
  rw [hS1, hS2]

/-- **One-step two-row $\alpha$ recurrence** (`lem:murn-naka-based-recur`):
for `2 * k ≤ m + 1` and `2 * i ≤ m`,
$\alpha_{m+1, k, i} = \alpha_{m, k, i} + \alpha_{m, k-1, i}$. -/
theorem twoRowAlpha_add_one {m : ℕ} {k : ℤ} {i : ℕ}
    (hk : 2 * k ≤ (m + 1 : ℤ)) (hi : 2 * i ≤ m) :
    twoRowAlpha (m + 1) k i = twoRowAlpha m k i + twoRowAlpha m (k - 1) i := by
  by_cases hk0 : k < 0
  · rw [twoRowAlpha_eq_zero_of_neg hk0, twoRowAlpha_eq_zero_of_neg hk0,
      twoRowAlpha_eq_zero_of_neg (by omega : k - 1 < 0), add_zero]
  · have hkn : 0 ≤ k := not_lt.mp hk0
    obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, (Int.toNat_of_nonneg hkn).symm⟩
    have hk' : 2 * k' ≤ m + 1 := by omega
    rw [twoRowAlpha_nat hk' (by omega : 2 * i ≤ m + 1)]
    have h1 : twoRowAlpha m (k' : ℤ) i =
        if h : 2 * k' ≤ m then alpha (Nat.Partition.twoRow m k' h) i else 0 := by
      by_cases h : 2 * k' ≤ m
      · rw [dite_eq_left h, twoRowAlpha_nat h hi]
      · rw [dite_eq_right h, twoRowAlpha_eq_zero_of_lt_k (by omega)]
    have h2 : twoRowAlpha m ((k' : ℤ) - 1) i =
        if h : 1 ≤ k' then alpha (Nat.Partition.twoRow m (k' - 1) (by omega)) i else 0 := by
      by_cases h : 1 ≤ k'
      · rw [dite_eq_left h, show (k' : ℤ) - 1 = ((k' - 1 : ℕ) : ℤ) by omega,
          twoRowAlpha_nat (by omega) hi]
      · rw [dite_eq_right h, twoRowAlpha_eq_zero_of_neg (by omega)]
    rw [h1, h2, alpha_def,
      show (if h : 2 * k' ≤ m then alpha (Nat.Partition.twoRow m k' h) i else 0) =
        (∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℚ) *
            ((if h : 2 * k' ≤ m then twoRowChar m k' h j else 0 : ℤ) : ℚ)) / (2 ^ i : ℚ) by
        by_cases h : 2 * k' ≤ m <;> simp [h, alpha_def, twoRowChar_def],
      show (if h : 1 ≤ k' then alpha (Nat.Partition.twoRow m (k' - 1) (by omega)) i else 0) =
        (∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℚ) *
            ((if h : 1 ≤ k' then twoRowChar m (k' - 1) (by omega) j else 0 : ℤ) : ℚ)) /
          (2 ^ i : ℚ) by
        by_cases h : 1 ≤ k' <;> simp [h, alpha_def, twoRowChar_def],
      ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hstep := twoRow_spechtChar_oneStep hk' hjm
    rw [twoRowChar_def] at hstep
    rw [hstep]
    push_cast; ring

/-- Classification of size-`2` rim-hook subdiagrams `τ ⊢ m` of a two-row partition
`(m + 2 - k, k) ⊢ m + 2`: `τ = twoRow m t ht` with either `t = k` (height `0`),
`t = k - 1` with `2 * k = m + 2` (height `1`), or `t = k - 2` with `2 ≤ k` (height `0`). -/
theorem isRimHook_twoRow_add_two_iff {m k : ℕ} (hk : 2 * k ≤ m + 2) (τ : m.Partition) :
    (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).IsRimHook
        (YoungDiagram.ofPartition τ) ↔
      ∃ (t : ℕ) (ht : 2 * t ≤ m), t ≤ k ∧ τ = Nat.Partition.twoRow m t ht ∧
        ((t = k) ∨ (t = k - 1 ∧ 1 ≤ k ∧ 2 * k = m + 2) ∨ (t = k - 2 ∧ 2 ≤ k)) := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)
  set ν := YoungDiagram.ofPartition τ
  have hμ0 : μ.rowLen 0 = m + 2 - k := YoungDiagram.rowLen_ofPartition_twoRow_zero (m + 2) k hk
  have hμ1 : μ.rowLen 1 = k := YoungDiagram.rowLen_ofPartition_twoRow_one (m + 2) k hk
  have hμ2 : ∀ r, μ.rowLen (r + 2) = 0 :=
    YoungDiagram.rowLen_ofPartition_twoRow_add_two (m + 2) k hk
  constructor
  · intro h
    have hcol : ν.colLen 0 ≤ 2 :=
      (YoungDiagram.colLen_le_of_le h.le 0).trans
        (YoungDiagram.colLen_zero_ofPartition_twoRow_le (m + 2) k hk)
    obtain ⟨t, ht, rfl⟩ := eq_twoRow_of_colLen_le_two hcol
    have hν0 : (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 = m - t :=
      YoungDiagram.rowLen_ofPartition_twoRow_zero m t ht
    have hν1 : (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 1 = t :=
      YoungDiagram.rowLen_ofPartition_twoRow_one m t ht
    have hle0 := YoungDiagram.rowLen_le_of_le h.le 0
    have hle1 := YoungDiagram.rowLen_le_of_le h.le 1
    change (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 ≤ μ.rowLen 0 at hle0
    change (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 1 ≤ μ.rowLen 1 at hle1
    rw [hν0, hμ0] at hle0
    rw [hν1, hμ1] at hle1
    refine ⟨t, ht, hle1, rfl, ?_⟩
    rcases (by omega : t = k ∨ (t + 1 = k) ∨ (t + 2 = k)) with rfl | h1 | h2
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have h0lt :
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 < μ.rowLen 0 := by
        rw [hν0, hμ0]; omega
      have h1lt :
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 1 < μ.rowLen 1 := by
        rw [hν1, hμ1]; omega
      have hstep := h.rowLen_succ 0 h0lt h1lt
      change μ.rowLen 1 =
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 + 1 at hstep
      rw [hμ1, hν0] at hstep
      omega
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro ⟨t, ht, htk, rfl, hcase⟩
    have hν0 : (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 = m - t :=
      YoungDiagram.rowLen_ofPartition_twoRow_zero m t ht
    have hν1 : (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 1 = t :=
      YoungDiagram.rowLen_ofPartition_twoRow_one m t ht
    have hν2 : ∀ r, (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen (r + 2) = 0 :=
      YoungDiagram.rowLen_ofPartition_twoRow_add_two m t ht
    refine ⟨YoungDiagram.le_of_forall_rowLen_le fun r ↦ ?_, fun heq ↦ ?_,
      ⟨fun a ha b hb c hc ↦ ?_⟩, fun i hi hi' ↦ ?_⟩
    · rcases r with _ | _ | r
      · rw [hν0, hμ0]; omega
      · rw [hν1, hμ1]; omega
      · rw [hν2 r, hμ2 r]
    · have hcard := congrArg YoungDiagram.card heq
      rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hcard
      omega
    · have hlt2 : ∀ r,
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen r < μ.rowLen r →
            r = 0 ∨ r = 1 := fun r hr ↦ by
        rcases r with _ | _ | r
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hν2 r, hμ2 r] at hr; exact absurd hr (lt_irrefl 0)
      have ha' := hlt2 a ha
      have hb' := hlt2 b hb
      obtain ⟨hac, hcb⟩ := Set.mem_Icc.mp hc
      rcases (by omega : c = a ∨ c = b) with rfl | rfl <;> assumption
    · have hi0 : i = 0 := by
        rcases i with _ | _ | i
        · rfl
        · exfalso
          change (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen (1 + 1) <
            μ.rowLen (1 + 1) at hi'
          rw [hν2 0, hμ2 0] at hi'; exact lt_irrefl 0 hi'
        · exfalso
          change (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen (i + 2) <
            μ.rowLen (i + 2) at hi
          rw [hν2 i, hμ2 i] at hi; exact lt_irrefl 0 hi
      subst hi0
      change μ.rowLen 1 = (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 + 1
      change (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 0 < μ.rowLen 0 at hi
      change (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)).rowLen 1 < μ.rowLen 1 at hi'
      rw [hν0, hμ0] at hi
      rw [hν1, hμ1] at hi'
      rcases hcase with rfl | ⟨ht1, hk1, hkm⟩ | ⟨ht2, hk2⟩
      · exact absurd hi' (lt_irrefl _)
      · rw [hμ1, hν0]; omega
      · omega

private lemma rimHookHeight_twoRow_add_two_of_Icc {m k t : ℕ} (a b : ℕ) (hb : b ≤ 1)
    (hk : 2 * k ≤ m + 2) (ht : 2 * t ≤ m)
    (h0 : (0 ∈ Finset.Icc a b) ↔ (m - t < m + 2 - k))
    (h1 : (1 ∈ Finset.Icc a b) ↔ (t < k)) :
    (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).rimHookHeight
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)) = b - a := by
  have hrows :
      (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).rimHookRows
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m t ht)) = Finset.Icc a b := by
    ext r
    rw [YoungDiagram.mem_rimHookRows]
    rcases r with _ | _ | r
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_zero,
        YoungDiagram.rowLen_ofPartition_twoRow_zero, h0]
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_one,
        YoungDiagram.rowLen_ofPartition_twoRow_one, h1]
    · rw [YoungDiagram.rowLen_ofPartition_twoRow_add_two,
        YoungDiagram.rowLen_ofPartition_twoRow_add_two, Finset.mem_Icc]
      omega
  rw [YoungDiagram.rimHookHeight_eq_sub hrows]

/-- Rim-hook height for the `t = k` branch (`rimHookHeight = 0`). -/
theorem rimHookHeight_twoRow_add_two_self {m k : ℕ} (hk : 2 * k ≤ m + 2) (hk' : 2 * k ≤ m) :
    (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).rimHookHeight
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk')) = 0 :=
  rimHookHeight_twoRow_add_two_of_Icc 0 0 (Nat.zero_le 1) hk hk'
    (by rw [Finset.mem_Icc]; omega) (by rw [Finset.mem_Icc]; omega)

/-- Rim-hook height for the `t = k - 1`, `2 * k = m + 2` branch (`rimHookHeight = 1`). -/
theorem rimHookHeight_twoRow_add_two_sub_one {m k : ℕ} (hk : 2 * k ≤ m + 2) (hkm : 2 * k = m + 2)
    (hk' : 2 * (k - 1) ≤ m) :
    (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).rimHookHeight
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m (k - 1) hk')) = 1 :=
  rimHookHeight_twoRow_add_two_of_Icc 0 1 le_rfl hk hk'
    (by rw [Finset.mem_Icc]; omega) (by rw [Finset.mem_Icc]; omega)

/-- Rim-hook height for the `t = k - 2` branch (`rimHookHeight = 0`). -/
theorem rimHookHeight_twoRow_add_two_sub_two {m k : ℕ} (hk : 2 * k ≤ m + 2) (hk2 : 2 ≤ k)
    (hk' : 2 * (k - 2) ≤ m) :
    (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).rimHookHeight
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m (k - 2) hk')) = 0 :=
  rimHookHeight_twoRow_add_two_of_Icc 1 1 le_rfl hk hk'
    (by rw [Finset.mem_Icc]; omega) (by rw [Finset.mem_Icc]; omega)

/-- **Two-step two-row Murnaghan--Nakayama branching**: for `2 * k ≤ m + 2`, `1 ≤ j`, and
`2 * j ≤ m + 2`,
$\chi^{(m+2-k, k)}(\pi_j) = \chi^{(m-k, k)}(\pi_{j-1}) -
\delta_{2k = m+2}\chi^{(m-k+1, k-1)}(\pi_{j-1}) + \chi^{(m-k+2, k-2)}(\pi_{j-1})$. -/
theorem twoRow_spechtChar_twoStep {m k j : ℕ} (hk : 2 * k ≤ m + 2)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ m + 2) :
    twoRowChar (m + 2) k hk j =
      (if h1 : 2 * k ≤ m then twoRowChar m k h1 (j - 1) else 0) -
        (if h2 : 2 * k = m + 2 then twoRowChar m (k - 1) (by omega) (j - 1) else 0) +
        (if h3 : 2 ≤ k then twoRowChar m (k - 2) (by omega) (j - 1) else 0) := by
  classical
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one.mpr hj1
  have hj' : 2 * j' ≤ m := by omega
  rw [twoRowChar_def, Equiv.Perm.spechtChar_twoCyclePerm_eq_value,
    TauCeti.spechtCharValue_eq_sum_rimHook (Nat.Partition.twoRow (m + 2) k hk)
      (Equiv.Perm.twoCyclePartition (m + 2) (j' + 1)) (Equiv.Perm.twoCyclePartition m j')
      (twoCyclePartition_add_two_succ_parts hj')]
  simp_rw [← Equiv.Perm.spechtChar_twoCyclePerm_eq_value, Finset.sum_filter, Nat.add_sub_cancel]
  have hterm : ∀ τ : m.Partition,
      (if (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).IsRimHook
          (YoungDiagram.ofPartition τ) then
        (-1 : ℤ) ^
            (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).rimHookHeight
              (YoungDiagram.ofPartition τ) *
          TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j')
      else 0) =
      (if h1 : ∃ hk1 : 2 * k ≤ m, τ = Nat.Partition.twoRow m k hk1 then
        TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) +
      (if h2 : ∃ hk2 : 2 * k = m + 2, τ = Nat.Partition.twoRow m (k - 1) (by omega) then
        -TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) +
      (if h3 : ∃ hk3 : 2 ≤ k, τ = Nat.Partition.twoRow m (k - 2) (by omega) then
        TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) := fun τ ↦ by
    by_cases hrim : (YoungDiagram.ofPartition (Nat.Partition.twoRow (m + 2) k hk)).IsRimHook
        (YoungDiagram.ofPartition τ)
    · rw [ite_eq_left hrim]
      obtain ⟨t, ht, htk, rfl, hcase⟩ := (isRimHook_twoRow_add_two_iff hk τ).mp hrim
      rcases hcase with rfl | ⟨ht1, hk1, hkm⟩ | ⟨ht2, hk2⟩
      · have h1 : ∃ hk1 : 2 * t ≤ m,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m t hk1 := ⟨ht, rfl⟩
        have h2 : ¬ ∃ hk2 : 2 * t = m + 2,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (t - 1) (by omega) := by
          rintro ⟨hh, _⟩; omega
        have h3 : ¬ ∃ hk3 : 2 ≤ t,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (t - 2) (by omega) := by
          rintro ⟨ht2, heq⟩; have := Nat.Partition.twoRow_inj heq; omega
        rw [dite_eq_left h1, dite_eq_right h2, dite_eq_right h3,
          rimHookHeight_twoRow_add_two_self hk ht, pow_zero, one_mul, add_zero, add_zero]
      · have h1 : ¬ ∃ hk1 : 2 * k ≤ m,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m k hk1 := by
          rintro ⟨hh, _⟩; omega
        have h2 : ∃ hk2 : 2 * k = m + 2,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 1) (by omega) :=
          ⟨hkm, by congr 1⟩
        have h3 : ¬ ∃ hk3 : 2 ≤ k,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 2) (by omega) := by
          rintro ⟨hk2, heq⟩; have := Nat.Partition.twoRow_inj heq; omega
        rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3, zero_add, add_zero,
          show Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 1) (by omega) by
            congr 1,
          rimHookHeight_twoRow_add_two_sub_one hk hkm (by omega), pow_one]
        ring
      · have h1 : ¬ ∃ hk1 : 2 * k ≤ m,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m k hk1 := by
          rintro ⟨hk1, heq⟩; have := Nat.Partition.twoRow_inj heq; omega
        have h2 : ¬ ∃ hk2 : 2 * k = m + 2,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 1) (by omega) := by
          rintro ⟨hh, heq⟩; have := Nat.Partition.twoRow_inj heq; omega
        have h3 : ∃ hk3 : 2 ≤ k,
            Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 2) (by omega) :=
          ⟨hk2, by congr 1⟩
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, add_zero, zero_add,
          show Nat.Partition.twoRow m t ht = Nat.Partition.twoRow m (k - 2) (by omega) by
            congr 1,
          rimHookHeight_twoRow_add_two_sub_two hk hk2 (by omega), pow_zero, one_mul]
    · have h1 : ¬ ∃ hk1 : 2 * k ≤ m, τ = Nat.Partition.twoRow m k hk1 := by
        rintro ⟨hk1, rfl⟩
        exact hrim ((isRimHook_twoRow_add_two_iff hk _).mpr ⟨k, hk1, le_rfl, rfl, Or.inl rfl⟩)
      have h2 : ¬ ∃ hk2 : 2 * k = m + 2, τ = Nat.Partition.twoRow m (k - 1) (by omega) := by
        rintro ⟨hkm, rfl⟩
        exact hrim ((isRimHook_twoRow_add_two_iff hk _).mpr
          ⟨k - 1, by omega, Nat.sub_le k 1, rfl, Or.inr (Or.inl ⟨rfl, by omega, hkm⟩)⟩)
      have h3 : ¬ ∃ hk3 : 2 ≤ k, τ = Nat.Partition.twoRow m (k - 2) (by omega) := by
        rintro ⟨hk2, rfl⟩
        exact hrim ((isRimHook_twoRow_add_two_iff hk _).mpr
          ⟨k - 2, by omega, Nat.sub_le k 2, rfl, Or.inr (Or.inr ⟨rfl, hk2⟩)⟩)
      rw [ite_eq_right hrim, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, add_zero,
        add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : (∑ τ : m.Partition,
      if h1 : ∃ hk1 : 2 * k ≤ m, τ = Nat.Partition.twoRow m k hk1 then
        TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) =
      if h1 : 2 * k ≤ m then twoRowChar m k h1 j' else 0 := by
    by_cases h1 : 2 * k ≤ m
    · rw [dite_eq_left h1]
      have hcongr : ∀ τ : m.Partition,
          (if h : ∃ hk1 : 2 * k ≤ m, τ = Nat.Partition.twoRow m k hk1 then
            TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) =
          if τ = Nat.Partition.twoRow m k h1 then
            TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0 := fun τ ↦ by
        by_cases hτ : τ = Nat.Partition.twoRow m k h1
        · rw [ite_eq_left hτ, dite_eq_left ⟨h1, hτ⟩]
        · rw [ite_eq_right hτ, dite_eq_right (fun ⟨_, h⟩ ↦ hτ h)]
      simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, twoRowChar_def]
    · rw [dite_eq_right h1]
      exact Finset.sum_eq_zero fun τ _ ↦ dite_eq_right (fun ⟨hh, _⟩ ↦ h1 hh)
  have hS2 : (∑ τ : m.Partition,
      if h2 : ∃ hk2 : 2 * k = m + 2, τ = Nat.Partition.twoRow m (k - 1) (by omega) then
        -TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) =
      -if h2 : 2 * k = m + 2 then twoRowChar m (k - 1) (by omega) j' else 0 := by
    by_cases h2 : 2 * k = m + 2
    · rw [dite_eq_left h2]
      have hcongr : ∀ τ : m.Partition,
          (if h : ∃ hk2 : 2 * k = m + 2, τ = Nat.Partition.twoRow m (k - 1) (by omega) then
            -TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) =
          if τ = Nat.Partition.twoRow m (k - 1) (by omega) then
            -TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0 := fun τ ↦ by
        by_cases hτ : τ = Nat.Partition.twoRow m (k - 1) (by omega)
        · rw [ite_eq_left hτ, dite_eq_left ⟨h2, hτ⟩]
        · rw [ite_eq_right hτ, dite_eq_right (fun ⟨_, h⟩ ↦ hτ h)]
      simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, twoRowChar_def]
    · rw [dite_eq_right h2, neg_zero]
      exact Finset.sum_eq_zero fun τ _ ↦ dite_eq_right (fun ⟨hh, _⟩ ↦ h2 hh)
  have hS3 : (∑ τ : m.Partition,
      if h3 : ∃ hk3 : 2 ≤ k, τ = Nat.Partition.twoRow m (k - 2) (by omega) then
        TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) =
      if h3 : 2 ≤ k then twoRowChar m (k - 2) (by omega) j' else 0 := by
    by_cases h3 : 2 ≤ k
    · rw [dite_eq_left h3]
      have hcongr : ∀ τ : m.Partition,
          (if h : ∃ hk3 : 2 ≤ k, τ = Nat.Partition.twoRow m (k - 2) (by omega) then
            TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0) =
          if τ = Nat.Partition.twoRow m (k - 2) (by omega) then
            TauCeti.spechtChar τ (Equiv.Perm.twoCyclePerm m j') else 0 := fun τ ↦ by
        by_cases hτ : τ = Nat.Partition.twoRow m (k - 2) (by omega)
        · rw [ite_eq_left hτ, dite_eq_left ⟨h3, hτ⟩]
        · rw [ite_eq_right hτ, dite_eq_right (fun ⟨_, h⟩ ↦ hτ h)]
      simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, twoRowChar_def]
    · rw [dite_eq_right h3]
      exact Finset.sum_eq_zero fun τ _ ↦ dite_eq_right (fun ⟨hh, _⟩ ↦ h3 hh)
  rw [hS1, hS2, hS3, sub_eq_add_neg]

/-- Specialization of `twoRow_spechtChar_twoStep` to `2 * k ≤ m`. -/
theorem twoRowChar_add_two_of_le {m k j : ℕ} (hk : 2 * k ≤ m)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ m + 2) :
    twoRowChar (m + 2) k (by omega) j =
      twoRowChar m k hk (j - 1) +
        (if h3 : 2 ≤ k then twoRowChar m (k - 2) (by omega) (j - 1) else 0) := by
  rw [twoRow_spechtChar_twoStep (by omega) hj1 hj2, dite_eq_left hk,
    dite_eq_right (by omega : 2 * k ≠ m + 2), sub_zero]

/-- Specialization of `twoRow_spechtChar_twoStep` to `2 * k = m + 1`. -/
theorem twoRowChar_add_two_of_eq_add_one {m k j : ℕ} (hk : 2 * k = m + 1)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ m + 2) :
    twoRowChar (m + 2) k (by omega) j =
      if h3 : 2 ≤ k then twoRowChar m (k - 2) (by omega) (j - 1) else 0 := by
  rw [twoRow_spechtChar_twoStep (by omega) hj1 hj2,
    dite_eq_right (by omega : ¬ 2 * k ≤ m),
    dite_eq_right (by omega : 2 * k ≠ m + 2), sub_zero, zero_add]

/-- Specialization of `twoRow_spechtChar_twoStep` to `2 * k = m + 2`. -/
theorem twoRowChar_add_two_of_eq_add_two {m k j : ℕ} (hk : 2 * k = m + 2)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ m + 2) :
    twoRowChar (m + 2) k (by omega) j =
      (if h3 : 2 ≤ k then twoRowChar m (k - 2) (by omega) (j - 1) else 0) -
        twoRowChar m (k - 1) (by omega) (j - 1) := by
  rw [twoRow_spechtChar_twoStep (by omega) hj1 hj2,
    dite_eq_right (by omega : ¬ 2 * k ≤ m), dite_eq_left hk, zero_sub]
  ring

end Papers.arxiv_2307_15985
