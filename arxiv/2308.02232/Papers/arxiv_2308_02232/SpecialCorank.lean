module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2308_02232.FiniteFieldCorank

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gerth's Markov Chains for Symmetric, Alternating, and Hermitian Matrices

This module formalizes the finite-field matrix models and Gerth's Markov-chain corank
identities from Sections 1.3 and 4.3--4.5 of Xu and Zhu (*Error term in the Cohen-Lenstra
heuristic via random matrix approach*, `arXiv:2308.02232`).

## Main declarations

- `transSym`, `transAlt`, `transAltEven`, `transHer`: Markov transition kernels for symmetric,
  odd-order alternating, even-order alternating, and Hermitian matrices over finite fields, with
  nonnegativity, finite row sums, and `HasSum ... 1` normalizations for `q > 1`.
- `symMatrixSubspace`, `symFinset`, `symCorankProb`, `gerth_sym_corank`: characteristic-free
  symmetric matrix corank distribution and Gerth's theorem via border congruence.
- `altMatrixSubspace`, `altFinset`, `altCorankProb`, `even_rank_of_isAlternating`,
  `gerth_alt_odd_corank`, `gerth_alt_even_corank`: characteristic-free alternating matrix even-rank
  theorem and Gerth's odd/even Markov chain identities via one-step and two-step bordering.
- `herMatrixSet`, `herCorankProb`, `gerth_her_corank`, `gerth_her_corank_fintype`,
  `quadExtConjAlgEquiv`, `quadExtConjRingEquiv`, `gerth_her_corank_of_quadExt`: `σ`-Hermitian
  matrix corank distribution for an involutive non-identity automorphism `σ : E ≃+* E`, Gerth's
  theorem over `𝔽_{q²}` (in all characteristics), and instantiation from an explicit
  odd-characteristic quadratic extension `E = F(θ)`.
- Concrete finite-field checks on `ZMod 2`, `ZMod 3`, and `𝔽₄`.

## Source correspondence

- `Error_term.tex`:
  - Section 1.3 (lines 344--356) and Section 4.3 (lines 936--955): `transSym`,
    `symMatrixSubspace`, `symCorankProb`, `gerth_sym_corank`.
  - Section 4.4 (lines 1066--1097): `transAlt`, `transAltEven`, `altMatrixSubspace`,
    `altCorankProb`, `even_rank_of_isAlternating`, `gerth_alt_odd_corank`, `gerth_alt_even_corank`.
  - Section 4.5 (lines 1188--1208): `transHer`, `herMatrixSet`, `herCorankProb`,
    `gerth_her_corank`, `quadExtConjRingEquiv`, `gerth_her_corank_of_quadExt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open scoped Matrix

/-! ### Section 1: Markov Transition Kernels -/

section TransitionKernels

private lemma one_sub_zpow_neg_pos {q : ℝ} (hq : 1 < q) {k : ℤ} (hk : k < 0) : 0 < 1 - q ^ k := by
  have h1 : q ^ k = (q ^ (-k).toNat)⁻¹ := by
    nth_rw 1 [show k = -((-k).toNat : ℤ) by omega]; rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr (h1 ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega : 0 < (-k).toNat).ne'))

private lemma zpow_sub_eq {q : ℝ} (hq : q ≠ 0) {a b : ℤ} (c : ℤ) (h : a + b = c) :
    q ^ a * q ^ b = q ^ c := by rw [← h, zpow_add₀ hq]

private lemma one_sub_zpow_sub_prod_pos {q : ℝ} (hq : 1 < q) {a b c d : ℤ}
    (h1 : b + d = a) (hb : b < 0) (hd : d < 0) (hq0 : q ≠ 0) :
    0 < 1 - q ^ a - (1 - q ^ b) * (1 - q ^ c) := by
  have hba : q ^ b * q ^ d = q ^ a := zpow_sub_eq hq0 a h1
  rw [show 1 - q ^ a - (1 - q ^ b) * (1 - q ^ c) = q ^ b * (1 - q ^ d) + q ^ c * (1 - q ^ b) by
    linear_combination hba]
  exact add_pos (mul_pos (zpow_pos (by linarith) _) (one_sub_zpow_neg_pos hq hd))
    (mul_pos (zpow_pos (by linarith) _) (one_sub_zpow_neg_pos hq hb))

private lemma tridiag_nonneg (f : ℕ → ℕ → ℝ) (i j : ℕ) (hup : 0 ≤ f i (i + 1))
    (hself : 0 ≤ f i i) (hdn : ∀ k, i = k + 1 → 0 ≤ f (k + 1) k)
    (hzero : j ≠ i + 1 → j ≠ i → i ≠ j + 1 → f i j = 0) : 0 ≤ f i j := by
  by_cases h1 : j = i + 1
  · subst h1; exact hup
  · by_cases h2 : j = i
    · subst h2; exact hself
    · by_cases h3 : i = j + 1
      · subst h3; exact hdn j rfl
      · rw [hzero h1 h2 h3]

private lemma tridiag_sum_range_eq_one (f : ℕ → ℝ) (i : ℕ)
    (hzero_dn : ∀ k j, i = k + 1 → j < k → f j = 0) (hsum0 : i = 0 → f 0 + f 1 = 1)
    (hsumS : ∀ k, i = k + 1 → f k + f (k + 1) + f (k + 2) = 1) :
    ∑ j ∈ Finset.range (i + 2), f j = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  cases i with
  | zero => simp [hsum0 rfl]
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦
      hzero_dn k j rfl (Finset.mem_range.mp hj), zero_add]
    exact hsumS k rfl

private lemma tridiag_hasSum_one (f : ℕ → ℝ) (i : ℕ)
    (hsum : ∑ j ∈ Finset.range (i + 2), f j = 1) (hzero : ∀ j, i + 1 < j → f j = 0) :
    HasSum f 1 := by
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero fun j hj ↦
    hzero j (by rw [Finset.mem_range, not_lt] at hj; omega)

/-- Markov transition kernel `P_sym(i, j)` for symmetric matrices over `𝔽_q`. -/
@[expose] noncomputable def transSym (q : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then q ^ (-(i : ℤ) - 1)
  else if j = i then q ^ (-(i : ℤ)) - q ^ (-(i : ℤ) - 1)
  else if i = j + 1 then 1 - q ^ (-(i : ℤ)) else 0

theorem transSym_def (q : ℝ) (i j : ℕ) : transSym q i j =
    if j = i + 1 then q ^ (-(i : ℤ) - 1)
    else if j = i then q ^ (-(i : ℤ)) - q ^ (-(i : ℤ) - 1)
    else if i = j + 1 then 1 - q ^ (-(i : ℤ)) else 0 := rfl
@[simp] theorem transSym_succ_right (q : ℝ) (i : ℕ) :
    transSym q i (i + 1) = q ^ (-(i : ℤ) - 1) := by simp [transSym_def]
@[simp] theorem transSym_self (q : ℝ) (i : ℕ) :
    transSym q i i = q ^ (-(i : ℤ)) - q ^ (-(i : ℤ) - 1) := by simp [transSym_def]
@[simp] theorem transSym_succ_left (q : ℝ) (j : ℕ) :
    transSym q (j + 1) j = 1 - q ^ (-((j + 1 : ℕ) : ℤ)) := by
  simp [transSym_def, show j ≠ j + 1 + 1 by omega]
theorem transSym_eq_zero_of_lt_succ (q : ℝ) {i j : ℕ} (h : i + 1 < j) : transSym q i j = 0 := by
  rw [transSym_def]; split_ifs <;> first | rfl | omega
theorem transSym_eq_zero_of_succ_lt (q : ℝ) {i j : ℕ} (h : j + 1 < i) : transSym q i j = 0 := by
  rw [transSym_def]; split_ifs <;> first | rfl | omega
theorem transSym_self_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transSym q i i := by
  have hq0 : q ≠ 0 := by linarith
  have hfac : q ^ (-(i : ℤ)) - q ^ (-(i : ℤ) - 1) = q ^ (-(i : ℤ)) * (1 - q ^ (-1 : ℤ)) := by
    rw [mul_sub, mul_one, zpow_sub_eq hq0 (-(i : ℤ) - 1) (by omega)]
  rw [transSym_self, hfac]
  exact mul_pos (zpow_pos (by linarith) _) (one_sub_zpow_neg_pos hq (by omega))
theorem transSym_nonneg {q : ℝ} (hq : 1 < q) (i j : ℕ) : 0 ≤ transSym q i j :=
  tridiag_nonneg (transSym q) i j (by rw [transSym_succ_right]; exact (zpow_pos (by linarith) _).le)
    (transSym_self_pos hq i).le
    (fun _ _ ↦ by rw [transSym_succ_left]; exact (one_sub_zpow_neg_pos hq (by omega)).le)
    (fun h1 h2 h3 ↦ by simp [transSym_def, h1, h2, h3])
theorem sum_transSym_range_eq_one (q : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 2), transSym q i j = 1 :=
  tridiag_sum_range_eq_one (transSym q i) i (fun _ _ _ _ ↦ transSym_eq_zero_of_succ_lt q (by omega))
    (fun hi ↦ by subst hi; simp)
    (fun _ hk ↦ by subst hk; rw [transSym_succ_left, transSym_self, transSym_succ_right]; ring)
theorem hasSum_transSym (q : ℝ) (i : ℕ) : HasSum (transSym q i) 1 :=
  tridiag_hasSum_one (transSym q i) i (sum_transSym_range_eq_one q i)
    (fun _ h ↦ transSym_eq_zero_of_lt_succ q h)
theorem tsum_transSym_eq_one (q : ℝ) (i : ℕ) : ∑' j, transSym q i j = 1 :=
  (hasSum_transSym q i).tsum_eq

/-- Markov transition kernel `P_alt(i, j)` for odd-order alternating matrices over `𝔽_q`. -/
@[expose] noncomputable def transAlt (q : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then q ^ (-4 * (i : ℤ) - 3)
  else if j = i then
    1 - q ^ (-4 * (i : ℤ) - 3) - (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) - 1))
  else if i = j + 1 then (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) - 1)) else 0

theorem transAlt_def (q : ℝ) (i j : ℕ) : transAlt q i j =
    if j = i + 1 then q ^ (-4 * (i : ℤ) - 3)
    else if j = i then
      1 - q ^ (-4 * (i : ℤ) - 3) - (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) - 1))
    else if i = j + 1 then (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) - 1)) else 0 := rfl
@[simp] theorem transAlt_succ_right (q : ℝ) (i : ℕ) :
    transAlt q i (i + 1) = q ^ (-4 * (i : ℤ) - 3) := by simp [transAlt_def]
@[simp] theorem transAlt_self (q : ℝ) (i : ℕ) : transAlt q i i =
    1 - q ^ (-4 * (i : ℤ) - 3) - (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) - 1)) := by
  simp [transAlt_def]
@[simp] theorem transAlt_succ_left (q : ℝ) (j : ℕ) : transAlt q (j + 1) j =
    (1 - q ^ (-2 * ((j + 1 : ℕ) : ℤ))) * (1 - q ^ (-2 * ((j + 1 : ℕ) : ℤ) - 1)) := by
  simp [transAlt_def, show j ≠ j + 1 + 1 by omega]
theorem transAlt_eq_zero_of_lt_succ (q : ℝ) {i j : ℕ} (h : i + 1 < j) : transAlt q i j = 0 := by
  rw [transAlt_def]; split_ifs <;> first | rfl | omega
theorem transAlt_eq_zero_of_succ_lt (q : ℝ) {i j : ℕ} (h : j + 1 < i) : transAlt q i j = 0 := by
  rw [transAlt_def]; split_ifs <;> first | rfl | omega
theorem transAlt_self_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transAlt q i i := by
  rw [transAlt_self]
  cases i with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zpow_zero, sub_self, zero_mul, sub_zero]
    exact one_sub_zpow_neg_pos hq (by omega)
  | succ k =>
    exact one_sub_zpow_sub_prod_pos hq (d := -2 * ((k + 1 : ℕ) : ℤ) - 3)
      (by omega) (by omega) (by omega) (by linarith)
theorem transAlt_nonneg {q : ℝ} (hq : 1 < q) (i j : ℕ) : 0 ≤ transAlt q i j :=
  tridiag_nonneg (transAlt q) i j (by rw [transAlt_succ_right]; exact (zpow_pos (by linarith) _).le)
    (transAlt_self_pos hq i).le (fun _ _ ↦ by
      rw [transAlt_succ_left]
      exact (mul_pos (one_sub_zpow_neg_pos hq (by omega)) (one_sub_zpow_neg_pos hq (by omega))).le)
    (fun h1 h2 h3 ↦ by simp [transAlt_def, h1, h2, h3])
theorem sum_transAlt_range_eq_one (q : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 2), transAlt q i j = 1 :=
  tridiag_sum_range_eq_one (transAlt q i) i (fun _ _ _ _ ↦ transAlt_eq_zero_of_succ_lt q (by omega))
    (fun hi ↦ by subst hi; simp)
    (fun _ hk ↦ by subst hk; rw [transAlt_succ_left, transAlt_self, transAlt_succ_right]; ring)
theorem hasSum_transAlt (q : ℝ) (i : ℕ) : HasSum (transAlt q i) 1 :=
  tridiag_hasSum_one (transAlt q i) i (sum_transAlt_range_eq_one q i)
    (fun _ h ↦ transAlt_eq_zero_of_lt_succ q h)
theorem tsum_transAlt_eq_one (q : ℝ) (i : ℕ) : ∑' j, transAlt q i j = 1 :=
  (hasSum_transAlt q i).tsum_eq

/-- Markov transition kernel `Q_alt(i, j)` for even-order alternating matrices over `𝔽_q`. -/
@[expose] noncomputable def transAltEven (q : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then q ^ (-4 * (i : ℤ) - 1)
  else if j = i then
    1 - q ^ (-4 * (i : ℤ) - 1) - (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) + 1))
  else if i = j + 1 then (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) + 1)) else 0

theorem transAltEven_def (q : ℝ) (i j : ℕ) : transAltEven q i j =
    if j = i + 1 then q ^ (-4 * (i : ℤ) - 1)
    else if j = i then
      1 - q ^ (-4 * (i : ℤ) - 1) - (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) + 1))
    else if i = j + 1 then (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) + 1)) else 0 := rfl
@[simp] theorem transAltEven_succ_right (q : ℝ) (i : ℕ) :
    transAltEven q i (i + 1) = q ^ (-4 * (i : ℤ) - 1) := by simp [transAltEven_def]
@[simp] theorem transAltEven_self (q : ℝ) (i : ℕ) : transAltEven q i i =
    1 - q ^ (-4 * (i : ℤ) - 1) - (1 - q ^ (-2 * (i : ℤ))) * (1 - q ^ (-2 * (i : ℤ) + 1)) := by
  simp [transAltEven_def]
theorem transAltEven_zero_zero (q : ℝ) : transAltEven q 0 0 = 1 - q ^ (-1 : ℤ) := by simp
@[simp] theorem transAltEven_succ_left (q : ℝ) (j : ℕ) : transAltEven q (j + 1) j =
    (1 - q ^ (-2 * ((j + 1 : ℕ) : ℤ))) * (1 - q ^ (-2 * ((j + 1 : ℕ) : ℤ) + 1)) := by
  simp [transAltEven_def, show j ≠ j + 1 + 1 by omega]
theorem transAltEven_eq_zero_of_lt_succ (q : ℝ) {i j : ℕ} (h : i + 1 < j) :
    transAltEven q i j = 0 := by rw [transAltEven_def]; split_ifs <;> first | rfl | omega
theorem transAltEven_eq_zero_of_succ_lt (q : ℝ) {i j : ℕ} (h : j + 1 < i) :
    transAltEven q i j = 0 := by rw [transAltEven_def]; split_ifs <;> first | rfl | omega
theorem transAltEven_self_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transAltEven q i i := by
  rw [transAltEven_self]
  cases i with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zpow_zero, zero_sub, sub_self, zero_mul, sub_zero]
    exact one_sub_zpow_neg_pos hq (by omega)
  | succ k =>
    exact one_sub_zpow_sub_prod_pos hq (d := -2 * ((k + 1 : ℕ) : ℤ) - 1)
      (by omega) (by omega) (by omega) (by linarith)
theorem transAltEven_nonneg {q : ℝ} (hq : 1 < q) (i j : ℕ) : 0 ≤ transAltEven q i j :=
  tridiag_nonneg (transAltEven q) i j
    (by rw [transAltEven_succ_right]; exact (zpow_pos (by linarith) _).le)
    (transAltEven_self_pos hq i).le (fun _ _ ↦ by
      rw [transAltEven_succ_left]
      exact (mul_pos (one_sub_zpow_neg_pos hq (by omega)) (one_sub_zpow_neg_pos hq (by omega))).le)
    (fun h1 h2 h3 ↦ by simp [transAltEven_def, h1, h2, h3])
theorem sum_transAltEven_range_eq_one (q : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 2), transAltEven q i j = 1 :=
  tridiag_sum_range_eq_one (transAltEven q i) i
    (fun _ _ _ _ ↦ transAltEven_eq_zero_of_succ_lt q (by omega)) (fun hi ↦ by subst hi; simp)
    (fun _ hk ↦ by
      subst hk; rw [transAltEven_succ_left, transAltEven_self, transAltEven_succ_right]; ring)
theorem hasSum_transAltEven (q : ℝ) (i : ℕ) : HasSum (transAltEven q i) 1 :=
  tridiag_hasSum_one (transAltEven q i) i (sum_transAltEven_range_eq_one q i)
    (fun _ h ↦ transAltEven_eq_zero_of_lt_succ q h)
theorem tsum_transAltEven_eq_one (q : ℝ) (i : ℕ) : ∑' j, transAltEven q i j = 1 :=
  (hasSum_transAltEven q i).tsum_eq

/-- Markov transition kernel `P_her(i, j)` for Hermitian matrices over `𝔽_{q²}`. -/
@[expose] noncomputable def transHer (q : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then q ^ (-2 * (i : ℤ) - 1)
  else if j = i then q ^ (-2 * (i : ℤ)) * (1 - q ^ (-1 : ℤ))
  else if i = j + 1 then 1 - q ^ (-2 * (i : ℤ)) else 0

theorem transHer_def (q : ℝ) (i j : ℕ) : transHer q i j =
    if j = i + 1 then q ^ (-2 * (i : ℤ) - 1)
    else if j = i then q ^ (-2 * (i : ℤ)) * (1 - q ^ (-1 : ℤ))
    else if i = j + 1 then 1 - q ^ (-2 * (i : ℤ)) else 0 := rfl
@[simp] theorem transHer_succ_right (q : ℝ) (i : ℕ) :
    transHer q i (i + 1) = q ^ (-2 * (i : ℤ) - 1) := by simp [transHer_def]
@[simp] theorem transHer_self (q : ℝ) (i : ℕ) :
    transHer q i i = q ^ (-2 * (i : ℤ)) * (1 - q ^ (-1 : ℤ)) := by simp [transHer_def]
@[simp] theorem transHer_succ_left (q : ℝ) (j : ℕ) :
    transHer q (j + 1) j = 1 - q ^ (-2 * ((j + 1 : ℕ) : ℤ)) := by
  simp [transHer_def, show j ≠ j + 1 + 1 by omega]
theorem transHer_eq_zero_of_lt_succ (q : ℝ) {i j : ℕ} (h : i + 1 < j) : transHer q i j = 0 := by
  rw [transHer_def]; split_ifs <;> first | rfl | omega
theorem transHer_eq_zero_of_succ_lt (q : ℝ) {i j : ℕ} (h : j + 1 < i) : transHer q i j = 0 := by
  rw [transHer_def]; split_ifs <;> first | rfl | omega
theorem transHer_self_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transHer q i i := by
  rw [transHer_self]; exact mul_pos (zpow_pos (by linarith) _) (one_sub_zpow_neg_pos hq (by omega))
theorem transHer_nonneg {q : ℝ} (hq : 1 < q) (i j : ℕ) : 0 ≤ transHer q i j :=
  tridiag_nonneg (transHer q) i j (by rw [transHer_succ_right]; exact (zpow_pos (by linarith) _).le)
    (transHer_self_pos hq i).le
    (fun _ _ ↦ by rw [transHer_succ_left]; exact (one_sub_zpow_neg_pos hq (by omega)).le)
    (fun h1 h2 h3 ↦ by simp [transHer_def, h1, h2, h3])
theorem sum_transHer_range_eq_one (q : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 2), transHer q i j = 1 := by
  refine tridiag_sum_range_eq_one (transHer q i) i
    (fun _ _ _ _ ↦ transHer_eq_zero_of_succ_lt q (by omega)) (fun hi ↦ by subst hi; simp)
    (fun k hk ↦ ?_)
  subst hk; rw [transHer_succ_left, transHer_self, transHer_succ_right]
  by_cases hq : q = 0
  · subst hq; rw [zero_zpow _ (by omega : (-2 * ((k + 1 : ℕ) : ℤ)) ≠ 0),
      zero_zpow _ (by omega : (-2 * ((k + 1 : ℕ) : ℤ) - 1) ≠ 0)]; norm_num
  · have hprod := zpow_sub_eq hq (-2 * ((k + 1 : ℕ) : ℤ) - 1)
      (a := -2 * ((k + 1 : ℕ) : ℤ)) (b := -1) (by omega)
    rw [mul_sub, mul_one, hprod]; ring
theorem hasSum_transHer (q : ℝ) (i : ℕ) : HasSum (transHer q i) 1 :=
  tridiag_hasSum_one (transHer q i) i (sum_transHer_range_eq_one q i)
    (fun _ h ↦ transHer_eq_zero_of_lt_succ q h)
theorem tsum_transHer_eq_one (q : ℝ) (i : ℕ) : ∑' j, transHer q i j = 1 :=
  (hasSum_transHer q i).tsum_eq

end TransitionKernels

/-! ### Section 2: Characteristic-Free Border Matrix Rank and Counting Helpers -/

section BorderRank

private def borderBlocks {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (v : Fin m → R) (w : Fin n → R) (a : R) : Matrix (Fin m ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
  Matrix.fromBlocks M (Matrix.replicateCol (Fin 1) v) (Matrix.replicateRow (Fin 1) w)
    (Matrix.of fun _ _ ↦ a)

private def borderMatrix {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (v w : Fin n → R) (a : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (borderBlocks M v w a)

private lemma borderMatrix_castSucc_castSucc {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (v w : Fin n → R) (a : R) (i j : Fin n) :
    borderMatrix M v w a i.castSucc j.castSucc = M i j := by
  simp [borderMatrix, borderBlocks]
private lemma borderMatrix_castSucc_last {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (v w : Fin n → R) (a : R) (i : Fin n) :
    borderMatrix M v w a i.castSucc (Fin.last n) = v i := by
  simp [borderMatrix, borderBlocks]
private lemma borderMatrix_last_castSucc {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (v w : Fin n → R) (a : R) (j : Fin n) :
    borderMatrix M v w a (Fin.last n) j.castSucc = w j := by
  simp [borderMatrix, borderBlocks]
private lemma borderMatrix_last_last {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (v w : Fin n → R) (a : R) : borderMatrix M v w a (Fin.last n) (Fin.last n) = a := by
  simp [borderMatrix, borderBlocks]

private lemma rank_borderMatrix_eq_borderBlocks {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) (v w : Fin n → F) (a : F) :
    (borderMatrix M v w a).rank = (borderBlocks M v w a).rank := by
  rw [borderMatrix, Matrix.reindex_apply, Matrix.rank_submatrix]

private lemma rank_one_by_one {F : Type*} [Field F] [DecidableEq F] (c : F) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).rank = if c = 0 then 0 else 1 := by
  by_cases hc : c = 0
  · subst hc; simp [show (Matrix.of fun _ _ : Fin 1 ↦ (0 : F)) = 0 from by ext _ _; rfl]
  · simp only [hc, ↓reduceIte]
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero
      (A := Matrix.of fun _ _ : Fin 1 ↦ c) (by simpa [Matrix.det_fin_one] using hc)

private lemma rank_borderBlocks_of_mem {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (M : Matrix (Fin n) (Fin n) F) (u u' : Fin n → F) (a : F) :
    (borderBlocks M (M *ᵥ u) (Mᵀ *ᵥ u') a).rank =
      M.rank + (if a = u' ⬝ᵥ (M *ᵥ u) then 0 else 1) := by
  let L := Matrix.blockLowerShear (-Matrix.replicateRow (Fin 1) u')
  let U := Matrix.blockUpperShear (-Matrix.replicateCol (Fin 1) u)
  have h12 : M * -Matrix.replicateCol (Fin 1) u + Matrix.replicateCol (Fin 1) (M *ᵥ u) = 0 := by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h21 : -Matrix.replicateRow (Fin 1) u' * M + Matrix.replicateRow (Fin 1) (Mᵀ *ᵥ u') = 0 := by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hdot : Matrix.replicateRow (Fin 1) (Mᵀ *ᵥ u') * -Matrix.replicateCol (Fin 1) u +
      Matrix.of (fun _ _ : Fin 1 ↦ a) = Matrix.of fun _ _ : Fin 1 ↦ a - u' ⬝ᵥ (M *ᵥ u) := by
    ext i j
    have htr : (Mᵀ *ᵥ u') ⬝ᵥ u = u' ⬝ᵥ (M *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [htr, sub_eq_add_neg, add_comm]
  have hBU : borderBlocks M (M *ᵥ u) (Mᵀ *ᵥ u') a * U = Matrix.fromBlocks M 0
      (Matrix.replicateRow (Fin 1) (Mᵀ *ᵥ u'))
      (Matrix.of fun _ _ : Fin 1 ↦ a - u' ⬝ᵥ (M *ᵥ u)) := by
    simp only [U, Matrix.blockUpperShear_def, borderBlocks, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_zero, add_zero]; congr 1
  have hLBU : L * (borderBlocks M (M *ᵥ u) (Mᵀ *ᵥ u') a * U) =
      Matrix.fromBlocks M 0 0 (Matrix.of fun _ _ : Fin 1 ↦ a - u' ⬝ᵥ (M *ᵥ u)) := by
    rw [hBU]; simp only [L, Matrix.blockLowerShear_def, Matrix.fromBlocks_multiply, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]; congr 1
  have hr : (borderBlocks M (M *ᵥ u) (Mᵀ *ᵥ u') a).rank =
      (Matrix.fromBlocks M (0 : Matrix (Fin n) (Fin 1) F) (0 : Matrix (Fin 1) (Fin n) F)
        (Matrix.of fun _ _ : Fin 1 ↦ a - u' ⬝ᵥ (M *ᵥ u))).rank := by
    rw [← hLBU, Matrix.rank_mul_eq_right_of_isUnit_det _ _
        (by rw [Matrix.det_blockLowerShear]; exact isUnit_one),
      Matrix.rank_mul_eq_left_of_isUnit_det _ _
        (by rw [Matrix.det_blockUpperShear]; exact isUnit_one)]
  rw [hr, rank_fromBlocks_zero₁₂_zero₂₁, rank_one_by_one]; simp only [sub_eq_zero]

private lemma rank_fromCols_replicateCol_of_notMem {m n : Type*} [Fintype n] {F : Type*}
    [Field F] (A : Matrix m n F) {v : m → F} (hv : v ∉ LinearMap.range A.mulVecLin) :
    (Matrix.fromCols A (Matrix.replicateCol (Fin 1) v)).rank = A.rank + 1 := by
  let B := Matrix.fromCols A (Matrix.replicateCol (Fin 1) v)
  have hrange : LinearMap.range B.mulVecLin =
      LinearMap.range A.mulVecLin ⊔ Submodule.span F {v} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, show B *ᵥ x = A *ᵥ (x ∘ Sum.inl) + x (Sum.inr 0) • v by
        ext i; simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x ∘ Sum.inl, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by ext i; simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨Sum.elim 0 (fun _ ↦ 1), by
        ext i; simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩
  have hdisj : LinearMap.range A.mulVecLin ⊓ Submodule.span F {v} = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hyA, hyS⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using Submodule.smul_mem (LinearMap.range A.mulVecLin) c⁻¹ hyA) hv
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (Submodule.span F {v})
  rw [hdisj, finrank_bot, add_zero,
    finrank_span_singleton (fun h0 ↦ hv (h0 ▸ Submodule.zero_mem _) : v ≠ 0)] at hsup
  rw [Matrix.rank, hrange, hsup, Matrix.rank]

private lemma rank_borderBlocks_of_notMem {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) {v w : Fin n → F} (a : F)
    (hv : v ∉ LinearMap.range M.mulVecLin) (hw : w ∉ LinearMap.range Mᵀ.mulVecLin) :
    (borderBlocks M v w a).rank = M.rank + 2 := by
  let B₁ := Matrix.fromCols M (Matrix.replicateCol (Fin 1) v)
  let z : Fin n ⊕ Fin 1 → F := Sum.elim w (fun _ ↦ a)
  have hz : z ∉ LinearMap.range B₁ᵀ.mulVecLin := by
    rintro ⟨u, hu⟩; apply hw; refine ⟨u, ?_⟩; ext j
    simpa [B₁, z, Matrix.mulVec_transpose, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hu (.inl j)
  have hT : (borderBlocks M v w a)ᵀ = Matrix.fromCols B₁ᵀ (Matrix.replicateCol (Fin 1) z) := by
    ext (i | i) (j | j) <;> simp [borderBlocks, B₁, z]
  rw [← Matrix.rank_transpose, hT, rank_fromCols_replicateCol_of_notMem B₁ᵀ hz,
    Matrix.rank_transpose, rank_fromCols_replicateCol_of_notMem M hv]

private lemma rank_lt_of_notMem_mulVecLin {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) {v : Fin n → F} (hv : v ∉ LinearMap.range M.mulVecLin) :
    M.rank < n := by
  by_contra hge; have hle := M.rank_le_height
  exact hv ((Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank]; omega) :
    LinearMap.range M.mulVecLin = ⊤) ▸ Submodule.mem_top)

private lemma natCard_filter_eq_finset {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : Nat.card {a : α // P a} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_finset_mem_range_mulVecLin {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Matrix (Fin m) (Fin n) F)
    [DecidablePred (fun v : Fin m → F ↦ v ∈ LinearMap.range M.mulVecLin)] :
    (Finset.univ.filter (fun v : Fin m → F ↦ v ∈ LinearMap.range M.mulVecLin)).card =
      Fintype.card F ^ M.rank := by
  rw [← natCard_filter_eq_finset, Matrix.rank, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card]

private lemma card_finset_notMem_range_mulVecLin {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Matrix (Fin m) (Fin n) F)
    [DecidablePred (fun v : Fin m → F ↦ v ∉ LinearMap.range M.mulVecLin)] :
    (Finset.univ.filter (fun v : Fin m → F ↦ v ∉ LinearMap.range M.mulVecLin)).card =
      Fintype.card F ^ m - Fintype.card F ^ M.rank := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → F)))
    (p := fun v ↦ v ∈ LinearMap.range M.mulVecLin)
  rw [card_finset_mem_range_mulVecLin M, show (Finset.univ : Finset (Fin m → F)).card =
    Fintype.card F ^ m by simp] at hsum
  exact by convert Nat.eq_sub_of_add_eq' hsum using 2

private lemma symHer_border_step_count {n m : ℕ} {F K : Type*} [Field F] [Fintype F]
    [Fintype K] [DecidableEq K] (M : Matrix (Fin n) (Fin n) F) (q : ℕ)
    (hqF : Fintype.card F = q ^ m) (hqK : Fintype.card K = q) (hq_pos : 0 < q)
    (hFcard : (Nat.card ((Fin n → F) × K) : ℝ) = (q : ℝ) ^ (m * n + 1))
    (corFn : (Fin n → F) → K → ℕ)
    (hmem : ∀ v, v ∈ LinearMap.range M.mulVecLin →
      ∃ a₀ : K, ∀ a : K, corFn v a = if a = a₀ then corank M + 1 else corank M)
    (hnotMem : ∀ v, v ∉ LinearMap.range M.mulVecLin → ∀ a : K, corFn v a = corank M - 1)
    (P : ℕ → ℕ → ℝ) (k : ℕ)
    (h1 : P (corank M) (corank M + 1) = (q : ℝ) ^ (-(m : ℤ) * (corank M : ℤ) - 1))
    (h2 : P (corank M) (corank M) =
      (q : ℝ) ^ (-(m : ℤ) * (corank M : ℤ)) * (1 - (q : ℝ) ^ (-1 : ℤ)))
    (h3 : 1 ≤ corank M →
      P (corank M) (corank M - 1) = 1 - (q : ℝ) ^ (-(m : ℤ) * (corank M : ℤ)))
    (h0 : k ≠ corank M + 1 → k ≠ corank M → corank M ≠ k + 1 → P (corank M) k = 0) :
    (Nat.card {p : (Fin n → F) × K // corFn p.1 p.2 = k} : ℝ) =
      (Nat.card ((Fin n → F) × K) : ℝ) * P (corank M) k := by
  classical
  rw [natCard_filter_eq_finset, hFcard]
  let c : ℕ := corank M; have hle : M.rank ≤ n := M.rank_le_height
  have hcor : M.rank + c = n := by dsimp [c]; rw [corank_def]; omega
  let S₁ := Finset.univ.filter (fun v : Fin n → F ↦ v ∈ LinearMap.range M.mulVecLin)
  let S₂ := Finset.univ.filter (fun v : Fin n → F ↦ v ∉ LinearMap.range M.mulVecLin)
  have hpart : (Finset.univ.filter (fun p : (Fin n → F) × K ↦ corFn p.1 p.2 = k)).card =
      (∑ v ∈ S₁, (Finset.univ.filter (fun a : K ↦ corFn v a = k)).card) +
        (∑ v ∈ S₂, (Finset.univ.filter (fun a : K ↦ corFn v a = k)).card) := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin n → F ↦ v ∈ LinearMap.range M.mulVecLin)]
  have hS₁ : ∀ v ∈ S₁, ((Finset.univ.filter (fun a : K ↦ corFn v a = k)).card : ℝ) =
      if k = c + 1 then 1 else if k = c then (q : ℝ) - 1 else 0 := by
    intro v hv; obtain ⟨a₀, ha₀⟩ := hmem v (Finset.mem_filter.mp hv).2; simp_rw [ha₀]
    by_cases hk1 : k = c + 1
    · rw [show Finset.univ.filter (fun a : K ↦ (if a = a₀ then c + 1 else c) = k) = {a₀} from by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hk1]
        split_ifs with h <;> simp [h], Finset.card_singleton]; simp [hk1]
    · by_cases hk0 : k = c
      · rw [show Finset.univ.filter (fun a : K ↦ (if a = a₀ then c + 1 else c) = k) =
            Finset.univ.erase a₀ from by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hk0]
          split_ifs with h <;> simp [h, eq_comm], Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hqK, Nat.cast_sub hq_pos]; simp [hk0]
      · rw [show Finset.univ.filter (fun a : K ↦ (if a = a₀ then c + 1 else c) = k) = ∅ from by
          rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; rw [Finset.mem_filter] at ha
          have ha := ha.2; split_ifs at ha <;> [exact hk1 ha.symm; exact hk0 ha.symm]]
        simp [hk1, hk0]
  have hS₂ : ∀ v ∈ S₂, ((Finset.univ.filter (fun a : K ↦ corFn v a = k)).card : ℝ) =
      if c = k + 1 then (q : ℝ) else 0 := by
    intro v hv; have hv' : v ∉ LinearMap.range M.mulVecLin := (Finset.mem_filter.mp hv).2
    have hlt := rank_lt_of_notMem_mulVecLin M hv'; simp_rw [fun a ↦ hnotMem v hv' a]
    by_cases hki : c = k + 1
    · rw [show Finset.univ.filter (fun _ : K ↦ c - 1 = k) = Finset.univ from by ext; simp [hki],
        Finset.card_univ, hqK, ite_eq_left_iff.mpr (fun h ↦ absurd hki h)]
    · rw [show Finset.univ.filter (fun _ : K ↦ corank M - 1 = k) = ∅ from by
        rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; rw [Finset.mem_filter] at ha
        have ha' := ha.2; change corank M ≠ k + 1 at hki; rw [corank_def] at ha' hki; omega]
      simp [hki]
  rw [hpart, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hS₁,
    Finset.sum_congr rfl hS₂, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_finset_mem_range_mulVecLin M, card_finset_notMem_range_mulVecLin M, hqF,
    Nat.cast_sub (Nat.pow_le_pow_right (Nat.pow_pos hq_pos) hle)]
  simp only [Nat.cast_pow, ← pow_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hpow1 : (q : ℝ) ^ (m * M.rank) =
      (q : ℝ) ^ (m * n + 1) * (q : ℝ) ^ (-(m : ℤ) * (c : ℤ) - 1) := by
    rw [← zpow_natCast (q : ℝ) (m * M.rank), show ((m * M.rank : ℕ) : ℤ) =
      ((m * n + 1 : ℕ) : ℤ) + (-(m : ℤ) * c - 1) by push_cast; nlinarith,
      zpow_add₀ hq, zpow_natCast]
  have hpow3 : (q : ℝ) ^ (m * M.rank) * (q : ℝ) =
      (q : ℝ) ^ (m * n + 1) * (q : ℝ) ^ (-(m : ℤ) * (c : ℤ)) := by
    rw [hpow1, mul_assoc, ← zpow_add_one₀ hq, show (-(m : ℤ) * c - 1) + 1 = -(m : ℤ) * c by omega]
  by_cases hk1 : k = c + 1
  · rw [hk1]; simp only [↓reduceIte, show ¬c = c + 1 + 1 by omega, mul_one, mul_zero, add_zero]
    change _ = (q : ℝ) ^ (m * n + 1) * P (corank M) (corank M + 1); rw [h1]; exact hpow1
  · by_cases hk0 : k = c
    · rw [hk0]; simp only [show ¬c = c + 1 by omega, ↓reduceIte, mul_zero, add_zero]
      change _ = (q : ℝ) ^ (m * n + 1) * P (corank M) (corank M)
      rw [h2, mul_sub, mul_one, mul_sub, mul_one, zpow_sub_eq hq (-(m : ℤ) * c - 1)
        (a := -(m : ℤ) * c) (b := -1) (by omega), mul_sub, hpow3, hpow1]
    · by_cases hkc : c = k + 1
      · have h3' := h3 (by omega); rw [show c - 1 = k by omega] at h3'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), ite_eq_right_iff.mpr
            (fun h ↦ absurd h hk0), mul_zero, zero_add,
          ite_eq_left_iff.mpr (fun h ↦ absurd hkc h), h3', sub_mul, ← pow_succ, hpow3,
          mul_sub, mul_one]
      · simp [h0 hk1 hk0 hkc, hk1, hk0, hkc]

private lemma prob_step_of_borderEquiv {n : ℕ} {A B F : Type*} [Finite A] [Finite B] [Finite F]
    (hF_pos : 0 < Nat.card F) (e : B ≃ A × F) (cA : A → ℕ) (cB : B → ℕ) (hcA : ∀ a, cA a ≤ n)
    (K : ℕ → ℕ → ℝ) (hstep : ∀ (a : A) (k : ℕ),
      (Nat.card {f : F // cB (e.symm (a, f)) = k} : ℝ) = (Nat.card F : ℝ) * K (cA a) k)
    (k : ℕ) : (Nat.card {b : B // cB b = k} : ℝ) / (Nat.card B : ℝ) =
      ∑ i ∈ Finset.range (n + 1),
        ((Nat.card {a : A // cA a = i} : ℝ) / (Nat.card A : ℝ)) * K i k := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite F
  simp_rw [natCard_filter_eq_finset, Nat.card_eq_fintype_card] at hF_pos hstep ⊢
  have hBcard : (Fintype.card B : ℝ) = (Fintype.card A : ℝ) * (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod A F)
  have hbij : (Finset.univ.filter (fun b : B ↦ cB b = k)).card =
      (Finset.univ.filter (fun p : A × F ↦ cB (e.symm p) = k)).card :=
    Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ by simpa [e.symm_apply_apply] using hb)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩)
  have hnum : ((Finset.univ.filter (fun b : B ↦ cB b = k)).card : ℝ) =
      (Fintype.card F : ℝ) * ∑ a : A, K (cA a) k := by
    rw [hbij, show (Finset.univ.filter (fun p : A × F ↦ cB (e.symm p) = k)).card =
        ∑ a : A, (Finset.univ.filter (fun f : F ↦ cB (e.symm (a, f)) = k)).card by
      simp only [Finset.card_filter, Fintype.sum_prod_type], Nat.cast_sum]
    simp_rw [hstep, ← Finset.mul_sum]
  have hfib : ∑ a : A, K (cA a) k = ∑ i ∈ Finset.range (n + 1),
      ((Finset.univ.filter (fun a : A ↦ cA a = i)).card : ℝ) * K i k := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun a _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hcA a))) (fun a ↦ K (cA a) k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hnum, hfib, hBcard, mul_comm (Fintype.card A : ℝ),
    mul_div_mul_left _ _ (by exact_mod_cast hF_pos.ne'), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_right_comm]

private lemma corank_prob_base_of_card_one {S : Type*} [Fintype S] (hS : Fintype.card S = 1)
    (c : S → ℕ) (c₀ : ℕ) (hc : ∀ s, c s = c₀) (P : ℕ → ℕ → ℝ) (k : ℕ) :
    (Nat.card {s : S // c s = k} : ℝ) / (Nat.card S : ℝ) =
      if k = c₀ then markovDist P 0 0 else 0 := by
  simp_rw [hc, Nat.card_eq_fintype_card, hS, Nat.cast_one, div_one]
  by_cases hk : k = c₀
  · rw [hk, (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl)).trans hS]
    simp [markovDist_zero]
  · have hemp : IsEmpty {s : S // c₀ = k} := ⟨fun s ↦ hk s.2.symm⟩; simp [hk]

private lemma border_corank_prob_eq_markovDist {S : ℕ → Type*} {F : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, Finite (F n)] (c : ∀ n, S n → ℕ) (hc : ∀ n s, c n s ≤ n)
    (h0 : Fintype.card (S 0) = 1) (hc0 : ∀ s : S 0, c 0 s = 0)
    (hF : ∀ n, 0 < Nat.card (F n)) (e : ∀ n, S (n + 1) ≃ S n × F n) (P : ℕ → ℕ → ℝ)
    (hstep : ∀ n (a : S n) k, (Nat.card {f : F n // c (n + 1) ((e n).symm (a, f)) = k} : ℝ) =
        (Nat.card (F n) : ℝ) * P (c n a) k) (n k : ℕ) :
    (Nat.card {s : S n // c n s = k} : ℝ) / (Nat.card (S n) : ℝ) = markovDist P n k := by
  induction n generalizing k with
  | zero => simpa [markovDist_zero] using corank_prob_base_of_card_one h0 (c 0) 0 hc0 P k
  | succ n ih =>
    rw [prob_step_of_borderEquiv (hF n) (e n) (c n) (c (n + 1)) (hc n) P (hstep n) k,
      markovDist_succ]; exact Finset.sum_congr rfl fun i _ ↦ by rw [ih i]

private lemma filterCorankProb_eq_natCard {n k : ℕ} {F : Type*} [Field F] [Finite F]
    (P : Matrix (Fin n) (Fin n) F → Prop) (S : Finset (Matrix (Fin n) (Fin n) F))
    (hS : ∀ M, M ∈ S ↔ P M) :
    (((S.filter (fun M ↦ corank M = k)).card : ℝ) / (S.card : ℝ)) =
      (Nat.card {M : {M : Matrix (Fin n) (Fin n) F // P M} // corank M.1 = k} : ℝ) /
        (Nat.card {M : Matrix (Fin n) (Fin n) F // P M} : ℝ) := by
  classical
  let _ := Fintype.ofFinite F
  have hnum : (S.filter (fun M ↦ corank M = k)).card =
      Nat.card {M : {M : Matrix (Fin n) (Fin n) F // P M} // corank M.1 = k} := by
    rw [natCard_filter_eq_finset]
    exact Finset.card_bij (fun M hM ↦ ⟨M, (hS M).mp (Finset.mem_filter.mp hM).1⟩)
      (fun _ hM ↦ by simpa using (Finset.mem_filter.mp hM).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun M hM ↦ ⟨M.1, by simp only [Finset.mem_filter, hS]; exact ⟨M.2, by simpa using hM⟩,
        Subtype.ext rfl⟩)
  have hden : S.card = Nat.card {M : Matrix (Fin n) (Fin n) F // P M} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_bij (fun M _ ↦ M) (fun M hM ↦ by simpa [hS] using hM)
      (fun _ _ _ _ h ↦ h) (fun M hM ↦ ⟨M, by simpa [hS] using hM, rfl⟩)
  rw [hnum, hden]

end BorderRank

/-! ### Section 3: Symmetric Matrices over Finite Fields (§4.3) -/

section SymmetricMatrices

/-- The `F`-subspace of `n × n` symmetric matrices over a field `F`. -/
@[expose] def symMatrixSubspace (n : ℕ) (F : Type*) [Field F] :
    Subspace F (Matrix (Fin n) (Fin n) F) where
  carrier := {M | Mᵀ = M}
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq, Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {A} hA := by rw [Set.mem_ofPred_eq, Matrix.transpose_smul, hA]
@[simp, grind =] theorem mem_symMatrixSubspace {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) : M ∈ symMatrixSubspace n F ↔ Mᵀ = M := Iff.rfl
theorem mem_symMatrixSubspace_iff_isSymm {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) : M ∈ symMatrixSubspace n F ↔ M.IsSymm := Iff.rfl

/-- Finset of all `n × n` symmetric matrices over a finite type `F`. -/
noncomputable def symFinset (n : ℕ) (F : Type*) [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) := by
  classical exact Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) F ↦ Mᵀ = M)

@[simp, grind =] theorem mem_symFinset {n : ℕ} {F : Type*} [Fintype F]
    (M : Matrix (Fin n) (Fin n) F) : M ∈ symFinset n F ↔ Mᵀ = M := by classical simp [symFinset]
theorem symFinset_nonempty (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (symFinset n F).Nonempty := ⟨0, (mem_symFinset 0).mpr Matrix.transpose_zero⟩

/-- Uniform probability that an `n × n` symmetric matrix over `F` has corank `k`. -/
@[expose] noncomputable def symCorankProb (n k : ℕ) (F : Type*) [Field F] [Fintype F] : ℝ :=
  (((symFinset n F).filter (fun M ↦ corank M = k)).card : ℝ) / ((symFinset n F).card : ℝ)
theorem symCorankProb_def (n k : ℕ) (F : Type*) [Field F] [Fintype F] : symCorankProb n k F =
    (((symFinset n F).filter (fun M ↦ corank M = k)).card : ℝ) / ((symFinset n F).card : ℝ) := rfl

private lemma isSymm_borderMatrix {n : ℕ} {R : Type*}
    {M : Matrix (Fin n) (Fin n) R} (hM : Mᵀ = M) (v : Fin n → R) (a : R) :
    (borderMatrix M v v a)ᵀ = borderMatrix M v v a := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Matrix.transpose_apply, borderMatrix_last_last, borderMatrix_last_castSucc,
      borderMatrix_castSucc_last, borderMatrix_castSucc_castSucc]
  exact congrFun (congrFun hM _) _

private def symBorderEquiv (n : ℕ) (F : Type*) :
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) F // Bᵀ = B} ≃
      {M : Matrix (Fin n) (Fin n) F // Mᵀ = M} × ((Fin n → F) × F) where
  toFun B :=
    (⟨B.1.submatrix Fin.castSucc Fin.castSucc, by
        ext i j
        simpa [Matrix.transpose_apply] using congrFun (congrFun B.2 i.castSucc) j.castSucc⟩,
      (fun i ↦ B.1 i.castSucc (Fin.last n), B.1 (Fin.last n) (Fin.last n)))
  invFun p := ⟨borderMatrix p.1.1 p.2.1 p.2.1 p.2.2, isSymm_borderMatrix p.1.2 p.2.1 p.2.2⟩
  left_inv B := by
    ext i j
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact borderMatrix_last_last _ _ _ _
      | cast j =>
        exact (borderMatrix_last_castSucc _ _ _ _ j).trans
          (congrFun (congrFun B.2 (Fin.last n)) j.castSucc)
    | cast i => induction j using Fin.lastCases with
      | last => exact borderMatrix_castSucc_last _ _ _ _ i
      | cast j => exact borderMatrix_castSucc_castSucc _ _ _ _ i j
  right_inv p := Prod.ext
    (Subtype.ext (by ext i j; exact borderMatrix_castSucc_castSucc _ _ _ _ i j))
    (Prod.ext (funext fun i ↦ borderMatrix_castSucc_last _ _ _ _ i)
      (borderMatrix_last_last _ _ _ _))

private lemma sym_border_step_count {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : {M : Matrix (Fin n) (Fin n) F // Mᵀ = M}) (k : ℕ) :
    (Nat.card {p : (Fin n → F) × F // corank (borderMatrix M.1 p.1 p.1 p.2) = k} : ℝ) =
      (Nat.card ((Fin n → F) × F) : ℝ) * transSym (Fintype.card F) (corank M.1) k := by
  classical
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hqR_ne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hle : M.1.rank ≤ n := M.1.rank_le_height; have hcor := corank_def M.1
  refine symHer_border_step_count (m := 1) M.1 (Fintype.card F) (pow_one _).symm rfl hq_pos
    (by rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, pow_succ, one_mul])
    (fun v a ↦ corank (borderMatrix M.1 v v a))
    (fun v ⟨u, hu⟩ ↦ ⟨u ⬝ᵥ v, fun a ↦ by
      rw [Matrix.mulVecLin_apply] at hu; rw [corank_def, rank_borderMatrix_eq_borderBlocks, ← hu]
      have hrb := rank_borderBlocks_of_mem M.1 u u a
      rw [M.2] at hrb; rw [hrb, hu]; split_ifs <;> omega⟩)
    (fun v hv a ↦ by
      rw [corank_def, rank_borderMatrix_eq_borderBlocks,
        rank_borderBlocks_of_notMem M.1 a hv (by simpa only [M.2] using hv)]; omega)
    (transSym (Fintype.card F)) k (by simp)
    (by simp only [Nat.cast_one, neg_mul, one_mul]
        rw [transSym_self, mul_sub, mul_one, zpow_sub_eq hqR_ne (-(corank M.1 : ℤ) - 1) (by omega)])
    (fun h ↦ by cases hc : corank M.1 with | zero => omega | succ c' => simp [transSym_succ_left])
    (fun h1 h2 h3 ↦ by simp [transSym_def, h1, h2, h3])

/-- **Gerth's theorem for symmetric matrices over a finite field** (§4.3): in arbitrary
characteristic, `symCorankProb n k F = markovDist (transSym (Fintype.card F)) n k`. -/
theorem gerth_sym_corank (n k : ℕ) (F : Type*) [Field F] [Fintype F] :
    symCorankProb n k F = markovDist (transSym (Fintype.card F)) n k := by
  classical
  rw [symCorankProb_def, filterCorankProb_eq_natCard (fun M : Matrix (Fin n) (Fin n) F ↦ Mᵀ = M)
    (symFinset n F) mem_symFinset]
  exact border_corank_prob_eq_markovDist
    (S := fun m ↦ {M : Matrix (Fin m) (Fin m) F // Mᵀ = M})
    (F := fun m ↦ (Fin m → F) × F) (fun _ M ↦ corank M.1)
    (fun _ M ↦ by rw [corank_def]; exact Nat.sub_le _ _)
    (Fintype.card_eq_one_iff.mpr ⟨⟨0, Matrix.transpose_zero⟩,
      fun M ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩)
    (fun M ↦ by rw [corank_def]; omega)
    (fun m ↦ Nat.card_pos_iff.mpr ⟨⟨(0, 0)⟩, Finite.of_fintype _⟩)
    (fun m ↦ symBorderEquiv m F) (transSym (Fintype.card F))
    (fun m M d ↦ sym_border_step_count M d) n k

end SymmetricMatrices

/-! ### Section 4: Alternating Matrices over Finite Fields (§4.4) -/

section AlternatingMatrices

/-- The `F`-subspace of `n × n` alternating matrices over a field `F`. -/
@[expose] def altMatrixSubspace (n : ℕ) (F : Type*) [Field F] :
    Subspace F (Matrix (Fin n) (Fin n) F) where
  carrier := {M | M.IsAlternating}
  add_mem' {A B} hA hB := Matrix.isAlternating_iff.mpr
    ⟨by rw [Matrix.transpose_add, (Matrix.isAlternating_iff.mp hA).1,
        (Matrix.isAlternating_iff.mp hB).1, neg_add],
      fun i ↦ by simp [(Matrix.isAlternating_iff.mp hA).2 i,
        (Matrix.isAlternating_iff.mp hB).2 i]⟩
  zero_mem' := Matrix.isAlternating_zero
  smul_mem' c {A} hA := Matrix.isAlternating_iff.mpr
    ⟨by rw [Matrix.transpose_smul, (Matrix.isAlternating_iff.mp hA).1, smul_neg],
      fun i ↦ by simp [(Matrix.isAlternating_iff.mp hA).2 i]⟩
@[simp, grind =] theorem mem_altMatrixSubspace {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) : M ∈ altMatrixSubspace n F ↔ M.IsAlternating := Iff.rfl

/-- Finset of all `n × n` alternating matrices over a finite field `F`. -/
noncomputable def altFinset (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) := by
  classical exact Finset.univ.filter (fun M : Matrix (Fin n) (Fin n) F ↦ M.IsAlternating)
@[simp, grind =] theorem mem_altFinset {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Matrix (Fin n) (Fin n) F) : M ∈ altFinset n F ↔ M.IsAlternating := by
  classical simp [altFinset]
theorem altFinset_nonempty (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (altFinset n F).Nonempty := ⟨0, (mem_altFinset 0).mpr Matrix.isAlternating_zero⟩

/-- Uniform probability that an `n × n` alternating matrix over `F` has corank `k`. -/
@[expose] noncomputable def altCorankProb (n k : ℕ) (F : Type*) [Field F] [Fintype F] : ℝ :=
  (((altFinset n F).filter (fun M ↦ corank M = k)).card : ℝ) / ((altFinset n F).card : ℝ)

theorem altCorankProb_def (n k : ℕ) (F : Type*) [Field F] [Fintype F] : altCorankProb n k F =
    (((altFinset n F).filter (fun M ↦ corank M = k)).card : ℝ) / ((altFinset n F).card : ℝ) := rfl

private lemma isAlternating_borderMatrix {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsAlternating) (v : Fin n → R) :
    (borderMatrix M v (-v) 0).IsAlternating := by
  have hM' := Matrix.isAlternating_iff.mp hM
  refine Matrix.isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Pi.neg_apply, borderMatrix_last_last,
        borderMatrix_last_castSucc, borderMatrix_castSucc_last, borderMatrix_castSucc_castSucc,
        neg_zero, neg_neg]
    exact congrFun (congrFun hM'.1 _) _
  · induction i using Fin.lastCases with
    | last => exact borderMatrix_last_last _ _ _ _
    | cast i => rw [borderMatrix_castSucc_castSucc]; exact hM'.2 i

private def altBorderEquiv (n : ℕ) (F : Type*) [Field F] :
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) F // B.IsAlternating} ≃
      {M : Matrix (Fin n) (Fin n) F // M.IsAlternating} × (Fin n → F) where
  toFun B :=
    (⟨B.1.submatrix Fin.castSucc Fin.castSucc, Matrix.isAlternating_iff.mpr
        ⟨by ext i j; simpa [Matrix.transpose_apply] using
            congrFun (congrFun (Matrix.isAlternating_iff.mp B.2).1 i.castSucc) j.castSucc,
          fun i ↦ (Matrix.isAlternating_iff.mp B.2).2 i.castSucc⟩⟩,
      fun i ↦ B.1 i.castSucc (Fin.last n))
  invFun p := ⟨borderMatrix p.1.1 p.2 (-p.2) 0, isAlternating_borderMatrix p.1.2 p.2⟩
  left_inv B := by
    have hB := Matrix.isAlternating_iff.mp B.2; ext i j
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact (borderMatrix_last_last _ _ _ _).trans (hB.2 (Fin.last n)).symm
      | cast j =>
        have h := congrFun (congrFun hB.1 (Fin.last n)) j.castSucc
        rw [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact (borderMatrix_last_castSucc _ _ _ _ j).trans (neg_eq_iff_eq_neg.mpr h)
    | cast i => induction j using Fin.lastCases with
      | last => exact borderMatrix_castSucc_last _ _ _ _ i
      | cast j => exact borderMatrix_castSucc_castSucc _ _ _ _ i j
  right_inv p := Prod.ext
    (Subtype.ext (by ext i j; exact borderMatrix_castSucc_castSucc _ _ _ _ i j))
    (funext fun i ↦ borderMatrix_castSucc_last _ _ _ _ i)

private lemma alt_dot_self_eq_zero {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hM : M.IsAlternating) (u : Fin n → F) :
    u ⬝ᵥ (M *ᵥ u) = 0 := by
  simpa [Matrix.toBilin'_apply'] using Matrix.IsAlternating.isAlt_toBilin' hM u

private lemma neg_notMem_transpose_range_of_alt {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hM : M.IsAlternating) {v : Fin n → F}
    (hv : v ∉ LinearMap.range M.mulVecLin) : -v ∉ LinearMap.range Mᵀ.mulVecLin := by
  rintro ⟨u, hu⟩; apply hv; refine ⟨u, ?_⟩; dsimp only [Matrix.mulVecLin_apply] at hu ⊢
  rw [(Matrix.isAlternating_iff.mp hM).1, Matrix.neg_mulVec, neg_inj] at hu; exact hu

/-- Over an arbitrary field `F` (including characteristic `2`), every alternating matrix has even
rank. -/
theorem even_rank_of_isAlternating {n : ℕ} {F : Type*} [Field F] {M : Matrix (Fin n) (Fin n) F}
    (hM : M.IsAlternating) : Even M.rank := by
  classical
  induction n with
  | zero =>
    rw [show M.rank = 0 from Nat.eq_zero_of_le_zero (by simpa using M.rank_le_height)]
    exact Even.zero
  | succ n ih =>
    let p := (altBorderEquiv n F) ⟨M, hM⟩
    rw [show M = borderMatrix p.1.1 p.2 (-p.2) 0 from
      congrArg Subtype.val ((altBorderEquiv n F).left_inv ⟨M, hM⟩).symm,
      rank_borderMatrix_eq_borderBlocks]
    by_cases hv : p.2 ∈ LinearMap.range p.1.1.mulVecLin
    · obtain ⟨u, hu⟩ := hv; have hu' : p.1.1 *ᵥ u = p.2 := hu
      have hT : p.1.1ᵀ *ᵥ u = -p.2 := by
        rw [(Matrix.isAlternating_iff.mp p.1.2).1, Matrix.neg_mulVec, hu']
      have hr : (borderBlocks p.1.1 p.2 (-p.2) 0).rank = p.1.1.rank := by
        nth_rw 1 [← hu']; rw [← hT, rank_borderBlocks_of_mem, alt_dot_self_eq_zero p.1.2 u]; simp
      rw [hr]; exact ih p.1.2
    · rw [rank_borderBlocks_of_notMem p.1.1 0 hv (neg_notMem_transpose_range_of_alt p.1.2 hv)]
      exact (ih p.1.2).add even_two

private noncomputable def stepAlt (q : ℝ) (c d : ℕ) : ℝ :=
  if d = c + 1 then q ^ (-(c : ℤ)) else if c = d + 1 then 1 - q ^ (-(c : ℤ)) else 0

private lemma stepAlt_succ_right (q : ℝ) (c : ℕ) : stepAlt q c (c + 1) = q ^ (-(c : ℤ)) := by
  simp [stepAlt]
private lemma stepAlt_succ_left (q : ℝ) (d : ℕ) :
    stepAlt q (d + 1) d = 1 - q ^ (-((d + 1 : ℕ) : ℤ)) := by
  simp [stepAlt, show ¬d = d + 1 + 1 by omega]
private lemma stepAlt_eq_zero_of_ne (q : ℝ) {c d : ℕ} (h1 : d ≠ c + 1) (h2 : c ≠ d + 1) :
    stepAlt q c d = 0 := by simp [stepAlt, h1, h2]

private lemma alt_border_step_count {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : {M : Matrix (Fin n) (Fin n) F // M.IsAlternating}) (k : ℕ) :
    (Nat.card {v : Fin n → F // corank (borderMatrix M.1 v (-v) 0) = k} : ℝ) =
      (Nat.card (Fin n → F) : ℝ) * stepAlt (Fintype.card F) (corank M.1) k := by
  classical
  rw [natCard_filter_eq_finset, Nat.card_eq_fintype_card]
  have hM := Matrix.isAlternating_iff.mp M.2
  let q : ℕ := Fintype.card F; have hq_pos : 0 < q := Fintype.card_pos
  have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hle : M.1.rank ≤ n := M.1.rank_le_height
  let c : ℕ := corank M.1; have hc_eq : c = n - M.1.rank := corank_def M.1
  have hcor_fn : ∀ v : Fin n → F, corank (borderMatrix M.1 v (-v) 0) =
      if v ∈ LinearMap.range M.1.mulVecLin then c + 1 else c - 1 := fun v ↦ by
    rw [corank_def, rank_borderMatrix_eq_borderBlocks]
    by_cases hv : v ∈ LinearMap.range M.1.mulVecLin
    · obtain ⟨u, hu⟩ := hv; have hu' : M.1 *ᵥ u = v := hu
      have hT : M.1ᵀ *ᵥ u = -v := by rw [hM.1, Matrix.neg_mulVec, hu']
      have hr : (borderBlocks M.1 v (-v) 0).rank = M.1.rank := by
        nth_rw 1 [← hu']; rw [← hT, rank_borderBlocks_of_mem, alt_dot_self_eq_zero M.2 u]; simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨u, hu⟩ h), hr]; omega
    · have hlt := rank_lt_of_notMem_mulVecLin M.1 hv
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
        rank_borderBlocks_of_notMem M.1 0 hv (neg_notMem_transpose_range_of_alt M.2 hv)]; omega
  rw [show (Fintype.card (Fin n → F) : ℝ) = (q : ℝ) ^ n by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]]
  have hpow1 : ((q : ℝ) ^ M.1.rank) = (q : ℝ) ^ n * (q : ℝ) ^ (-(c : ℤ)) := by
    rw [← zpow_natCast (q : ℝ) M.1.rank, show (M.1.rank : ℤ) = (n : ℤ) + (-(c : ℤ)) by omega,
      zpow_add₀ hqR_ne, zpow_natCast]
  change _ = (q : ℝ) ^ n * stepAlt (q : ℝ) c k
  by_cases h1 : k = c + 1
  · subst h1; rw [show Finset.univ.filter (fun v : Fin n → F ↦
        corank (borderMatrix M.1 v (-v) 0) = c + 1) =
        Finset.univ.filter (fun v : Fin n → F ↦ v ∈ LinearMap.range M.1.mulVecLin) from by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcor_fn v]
      by_cases hv : v ∈ LinearMap.range M.1.mulVecLin <;> simp [hv],
      card_finset_mem_range_mulVecLin M.1, Nat.cast_pow, stepAlt_succ_right]; exact hpow1
  · by_cases h2 : c = k + 1
    · rw [show Finset.univ.filter (fun v : Fin n → F ↦ corank (borderMatrix M.1 v (-v) 0) = k) =
          Finset.univ.filter (fun v : Fin n → F ↦ v ∉ LinearMap.range M.1.mulVecLin) from by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcor_fn v]
        by_cases hv : v ∈ LinearMap.range M.1.mulVecLin
        · simp only [hv, not_true_eq_false, ↓reduceIte, iff_false]; exact fun h ↦ h1 h.symm
        · simp [hv]; omega,
        card_finset_notMem_range_mulVecLin M.1, Nat.cast_sub (Nat.pow_le_pow_right hq_pos hle),
        Nat.cast_pow, Nat.cast_pow, h2, stepAlt_succ_left, mul_sub, mul_one, ← h2, hpow1]
    · rw [show Finset.univ.filter (fun v : Fin n → F ↦ corank (borderMatrix M.1 v (-v) 0) = k) =
          ∅ from by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcor_fn v] at hv
        split_ifs at hv with hmem <;> [exact h1 hv.symm;
          (have hlt := rank_lt_of_notMem_mulVecLin M.1 hmem; omega)],
        Finset.card_empty, Nat.cast_zero, stepAlt_eq_zero_of_ne _ h1 h2, mul_zero]

private lemma altCorankProb_step (m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    altCorankProb (m + 1) k F =
      ∑ c ∈ Finset.range (m + 1), altCorankProb m c F * stepAlt (Fintype.card F) c k := by
  have hstep := prob_step_of_borderEquiv (Nat.card_pos_iff.mpr ⟨⟨0⟩, Finite.of_fintype _⟩)
    (altBorderEquiv m F) (fun M ↦ corank M.1) (fun B ↦ corank B.1)
    (fun M ↦ by rw [corank_def]; exact Nat.sub_le _ _) (stepAlt (Fintype.card F))
    (fun M d ↦ alt_border_step_count M d) k
  simp_rw [altCorankProb_def, filterCorankProb_eq_natCard
    (fun M : Matrix (Fin _) (Fin _) F ↦ M.IsAlternating) _ mem_altFinset]; exact hstep

private lemma gerth_alt_two_step (m : ℕ) (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    altCorankProb (m + 2) d F =
      ∑ c ∈ Finset.range (m + 1), altCorankProb m c F *
        ∑ e ∈ Finset.range (c + 2),
          stepAlt (Fintype.card F) c e * stepAlt (Fintype.card F) e d := by
  have h2 : altCorankProb (m + 2) d F = ∑ e ∈ Finset.range (m + 2),
      (∑ c ∈ Finset.range (m + 1), altCorankProb m c F * stepAlt (Fintype.card F) c e) *
        stepAlt (Fintype.card F) e d := by
    rw [altCorankProb_step (m + 1) d F]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [altCorankProb_step m e F]
  rw [h2]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_le : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun e he hnot ↦ ?_
  rw [Finset.mem_range] at he hnot; rw [stepAlt_eq_zero_of_ne _ (by omega) (by omega), zero_mul]

private lemma sum_stepAlt_mul_stepAlt_odd {q : ℝ} (hq : q ≠ 0) (i j : ℕ) :
    ∑ e ∈ Finset.range (2 * i + 3), stepAlt q (2 * i + 1) e * stepAlt q e (2 * j + 1) =
      transAlt q i j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero
      (fun e he ↦ by rw [stepAlt_eq_zero_of_ne q (by have := Finset.mem_range.mp he; omega)
        (by have := Finset.mem_range.mp he; omega), zero_mul]),
    zero_add, stepAlt_eq_zero_of_ne q (c := 2 * i + 1) (d := 2 * i + 1) (by omega) (by omega),
    zero_mul, add_zero, show 2 * i + 2 = (2 * i + 1) + 1 by omega, stepAlt_succ_right,
    stepAlt_succ_left, show -((2 * i + 1 : ℕ) : ℤ) = -2 * (i : ℤ) - 1 by omega]
  by_cases h1 : j = i + 1
  · subst h1; rw [stepAlt_eq_zero_of_ne q (by omega) (by omega), mul_zero, zero_add,
      show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by omega, stepAlt_succ_right, transAlt_succ_right,
      zpow_sub_eq hq (-4 * (i : ℤ) - 3) (by omega)]
  · by_cases h2 : j = i
    · subst h2; rw [stepAlt_succ_right, show 2 * j + 2 = (2 * j + 1) + 1 by omega,
        stepAlt_succ_left, transAlt_self, show -((2 * j : ℕ) : ℤ) = -2 * (j : ℤ) by omega]
      linear_combination -(zpow_sub_eq hq (-4 * (j : ℤ) - 3)
        (a := -2 * (j : ℤ) - 1) (b := -((2 * j + 1 + 1 : ℕ) : ℤ)) (by omega))
    · by_cases h3 : i = j + 1
      · subst h3; rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, stepAlt_succ_left,
          stepAlt_eq_zero_of_ne q (by omega) (by omega), mul_zero, add_zero, transAlt_succ_left,
          mul_comm, show -((2 * j + 1 + 1 : ℕ) : ℤ) = -2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          show (-2 * ((j + 1 : ℕ) : ℤ) - 1) = -2 * (j : ℤ) - 2 - 1 by push_cast; ring]
      · rw [stepAlt_eq_zero_of_ne q (by omega) (by omega),
          stepAlt_eq_zero_of_ne q (by omega) (by omega), mul_zero, mul_zero, add_zero]
        simp [transAlt_def, h1, h2, h3]

private lemma sum_stepAlt_mul_stepAlt_even {q : ℝ} (hq : q ≠ 0) (i j : ℕ) :
    ∑ e ∈ Finset.range (2 * i + 2), stepAlt q (2 * i) e * stepAlt q e (2 * j) =
      transAltEven q i j := by
  cases i with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      stepAlt_eq_zero_of_ne q (by omega) (by omega), zero_mul, zero_add, stepAlt_succ_right]
    simp only [Nat.mul_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul]
    by_cases hj1 : j = 1
    · subst hj1; simp only [stepAlt, transAltEven]; norm_num
    · by_cases hj0 : j = 0
      · subst hj0; rw [stepAlt_succ_left, transAltEven_zero_zero]; rfl
      · rw [stepAlt_eq_zero_of_ne q (by omega) (by omega)]; simp [transAltEven_def, hj1, hj0]
  | succ k =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero
        (fun e he ↦ by rw [stepAlt_eq_zero_of_ne q (by have := Finset.mem_range.mp he; omega)
          (by have := Finset.mem_range.mp he; omega), zero_mul]),
      zero_add, stepAlt_eq_zero_of_ne q (c := 2 * (k + 1)) (d := 2 * k + 2) (by omega) (by omega),
      zero_mul, add_zero, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, stepAlt_succ_right,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, stepAlt_succ_left,
      show -((2 * k + 1 + 1 : ℕ) : ℤ) = -2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega]
    by_cases h1 : j = k + 2
    · subst h1; rw [stepAlt_eq_zero_of_ne q (by omega) (by omega), mul_zero, zero_add,
        show 2 * (k + 2) = (2 * (k + 1) + 1) + 1 by omega, stepAlt_succ_right,
        transAltEven_succ_right, zpow_sub_eq hq (-4 * ((k + 1 : ℕ) : ℤ) - 1) (by omega)]
    · by_cases h2 : j = k + 1
      · subst h2; nth_rw 1 [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        rw [stepAlt_succ_right, show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by rfl, stepAlt_succ_left,
          transAltEven_self, show -((2 * k + 1 : ℕ) : ℤ) = -2 * ((k + 1 : ℕ) : ℤ) + 1 by omega]
        linear_combination -(zpow_sub_eq hq (-4 * ((k + 1 : ℕ) : ℤ) - 1)
          (a := -2 * ((k + 1 : ℕ) : ℤ)) (b := -((2 * (k + 1) + 1 : ℕ) : ℤ)) (by omega))
      · by_cases h3 : k + 1 = j + 1
        · obtain rfl : j = k := by omega
          rw [show 2 * j + 1 = (2 * j) + 1 by rfl, stepAlt_succ_left,
            stepAlt_eq_zero_of_ne q (by omega) (by omega), mul_zero, add_zero,
            transAltEven_succ_left,
            show -((2 * j + 1 : ℕ) : ℤ) = -2 * ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
        · have hkj : k ≠ j := by omega
          rw [stepAlt_eq_zero_of_ne q (by omega) (by omega),
            stepAlt_eq_zero_of_ne q (by omega) (by omega), mul_zero, mul_zero, add_zero]
          simp [transAltEven_def, h1, h2, hkj]

private lemma altCorankProb_eq_zero_of_odd_sub {n k : ℕ} (F : Type*) [Field F] [Fintype F]
    (hodd : ∀ M : Matrix (Fin n) (Fin n) F, M.IsAlternating → Even M.rank → corank M ≠ k) :
    altCorankProb n k F = 0 := by
  rw [altCorankProb_def]
  have hemp : (altFinset n F).filter (fun M ↦ corank M = k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
    rw [Finset.mem_filter, mem_altFinset] at hM
    exact hodd M hM.1 (even_rank_of_isAlternating hM.1) hM.2
  simp [hemp]

theorem altCorankProb_even_odd_eq_zero (n j : ℕ) (F : Type*) [Field F] [Fintype F] :
    altCorankProb (2 * n) (2 * j + 1) F = 0 :=
  altCorankProb_eq_zero_of_odd_sub F fun M _ ⟨t, ht⟩ hc ↦ by
    have hle := M.rank_le_height; rw [corank_def] at hc; omega

theorem altCorankProb_odd_even_eq_zero (n j : ℕ) (F : Type*) [Field F] [Fintype F] :
    altCorankProb (2 * n + 1) (2 * j) F = 0 :=
  altCorankProb_eq_zero_of_odd_sub F fun M _ ⟨t, ht⟩ hc ↦ by
    have hle := M.rank_le_height; rw [corank_def] at hc; omega

private lemma sum_range_two_mul (n : ℕ) (g : ℕ → ℝ) :
    ∑ c ∈ Finset.range (2 * n), g c = ∑ i ∈ Finset.range n, (g (2 * i) + g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- **Gerth's theorem for odd-order alternating matrices over a finite field** (§4.4): in
arbitrary characteristic, `altCorankProb (2 * n + 1) (2 * j + 1) F` equals
`markovDist (transAlt (Fintype.card F)) n j`. -/
theorem gerth_alt_odd_corank (n j : ℕ) (F : Type*) [Field F] [Fintype F] :
    altCorankProb (2 * n + 1) (2 * j + 1) F = markovDist (transAlt (Fintype.card F)) n j := by
  classical
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  induction n generalizing j with
  | zero =>
    have h0 : ∀ M : {M : Matrix (Fin 1) (Fin 1) F // M.IsAlternating}, M.1 = 0 := fun M ↦ by
      ext a b; obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _; exact (Matrix.isAlternating_iff.mp M.2).2 0
    rw [altCorankProb_def, filterCorankProb_eq_natCard
        (fun M : Matrix (Fin 1) (Fin 1) F ↦ M.IsAlternating) (altFinset 1 F) mem_altFinset,
      corank_prob_base_of_card_one (Fintype.card_eq_one_iff.mpr
          ⟨⟨0, Matrix.isAlternating_zero⟩, fun M ↦ Subtype.ext (h0 M)⟩)
        (fun M ↦ corank M.1) 1 (fun M ↦ by rw [corank_def, h0 M, Matrix.rank_zero])
        (transAlt (Fintype.card F)) (2 * j + 1), markovDist_zero]
    by_cases hj : j = 0 <;> simp [hj]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, gerth_alt_two_step,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega, sum_range_two_mul, markovDist_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [altCorankProb_odd_even_eq_zero, zero_mul, zero_add, ih i,
      show (2 * i + 1) + 2 = 2 * i + 3 by omega, sum_stepAlt_mul_stepAlt_odd hq_ne i j]

/-- **Gerth's theorem for even-order alternating matrices over a finite field** (§4.4): in
arbitrary characteristic, `altCorankProb (2 * n) (2 * j) F` equals
`markovDist (transAltEven (Fintype.card F)) n j`. -/
theorem gerth_alt_even_corank (n j : ℕ) (F : Type*) [Field F] [Fintype F] :
    altCorankProb (2 * n) (2 * j) F = markovDist (transAltEven (Fintype.card F)) n j := by
  classical
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  induction n generalizing j with
  | zero =>
    rw [altCorankProb_def, filterCorankProb_eq_natCard
        (fun M : Matrix (Fin 0) (Fin 0) F ↦ M.IsAlternating) (altFinset 0 F) mem_altFinset,
      corank_prob_base_of_card_one (Fintype.card_eq_one_iff.mpr ⟨⟨0, Matrix.isAlternating_zero⟩,
        fun M ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩) (fun M ↦ corank M.1) 0
        (fun M ↦ by rw [corank_def]; omega) (transAltEven (Fintype.card F)) (2 * j),
      markovDist_zero]
    by_cases hj : j = 0 <;> simp [hj]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, gerth_alt_two_step,
      show ∑ c ∈ Finset.range (2 * n + 1), _ = ∑ c ∈ Finset.range (2 * (n + 1)),
        altCorankProb (2 * n) c F * ∑ e ∈ Finset.range (c + 2),
          stepAlt (Fintype.card F) c e * stepAlt (Fintype.card F) e (2 * j) by
        symm; rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
          altCorankProb_even_odd_eq_zero, zero_mul, add_zero],
      sum_range_two_mul, markovDist_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [altCorankProb_even_odd_eq_zero, zero_mul, add_zero, ih i,
      sum_stepAlt_mul_stepAlt_even hq_ne i j]

end AlternatingMatrices

/-! ### Section 5: Hermitian Matrices over `𝔽_{q²}` (§4.5) -/

section HermitianMatrices

/-- The additive subgroup of `n × n` `σ`-Hermitian matrices over a ring `E`. -/
@[expose] def herMatrixSet (n : ℕ) {E : Type*} [Ring E] (σ : E →+* E) :
    AddSubgroup (Matrix (Fin n) (Fin n) E) := Matrix.hermitianAddSubgroup σ (Fin n)
theorem herMatrixSet_def (n : ℕ) {E : Type*} [Ring E] (σ : E →+* E) :
    herMatrixSet n σ = Matrix.hermitianAddSubgroup σ (Fin n) := rfl
@[simp, grind =] theorem mem_herMatrixSet {n : ℕ} {E : Type*} [Ring E] (σ : E →+* E)
    (M : Matrix (Fin n) (Fin n) E) : M ∈ herMatrixSet n σ ↔ M.IsSigmaHermitian σ := Iff.rfl
theorem herMatrixSet_eq_hermitianSubmodule_toAddSubgroup (n : ℕ) {E : Type*} [Field E]
    (σ : E →+* E) : herMatrixSet n σ = (Matrix.hermitianSubmodule σ (Fin n)).toAddSubgroup := rfl

/-- Uniform probability that an `n × n` `σ`-Hermitian matrix over `E` has corank `k`. -/
@[expose] noncomputable def herCorankProb (n k : ℕ) {E : Type*} [Field E]
    (σ : E ≃+* E) : ℝ :=
  (Nat.card {M : {M : Matrix (Fin n) (Fin n) E // M.IsSigmaHermitian σ.toRingHom} //
      corank M.1 = k} : ℝ) /
    (Nat.card {M : Matrix (Fin n) (Fin n) E // M.IsSigmaHermitian σ.toRingHom} : ℝ)
theorem herCorankProb_def (n k : ℕ) {E : Type*} [Field E] (σ : E ≃+* E) :
    herCorankProb n k σ =
      (Nat.card {M : {M : Matrix (Fin n) (Fin n) E // M.IsSigmaHermitian σ.toRingHom} //
          corank M.1 = k} : ℝ) /
        (Nat.card {M : Matrix (Fin n) (Fin n) E // M.IsSigmaHermitian σ.toRingHom} : ℝ) := rfl

private lemma isSigmaHermitian_borderMatrix {n : ℕ} {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) {M : Matrix (Fin n) (Fin n) E}
    (hM : M.IsSigmaHermitian σ.toRingHom) (v : Fin n → E)
    (a : σ.toRingHom.eqLocusField (RingHom.id E)) :
    (borderMatrix M v (σ ∘ v) (a : E)).IsSigmaHermitian σ.toRingHom := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Matrix.sigmaConjTranspose_apply,
      borderMatrix_last_last, borderMatrix_castSucc_last, borderMatrix_last_castSucc,
      borderMatrix_castSucc_castSucc, Function.comp_apply]
  · exact a.2
  · exact hσ (v _)
  · exact congrFun (congrFun hM _) _

private def herBorderEquiv (n : ℕ) {E : Type*} [Field E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) :
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) E // B.IsSigmaHermitian σ.toRingHom} ≃
      {M : Matrix (Fin n) (Fin n) E // M.IsSigmaHermitian σ.toRingHom} ×
        ((Fin n → E) × σ.toRingHom.eqLocusField (RingHom.id E)) where
  toFun B :=
    (⟨B.1.submatrix Fin.castSucc Fin.castSucc,
        by ext i j; exact congrFun (congrFun B.2 i.castSucc) j.castSucc⟩,
      (fun i ↦ B.1 i.castSucc (Fin.last n),
        ⟨B.1 (Fin.last n) (Fin.last n), congrFun (congrFun B.2 (Fin.last n)) (Fin.last n)⟩))
  invFun p := ⟨borderMatrix p.1.1 p.2.1 (σ ∘ p.2.1) (p.2.2 : E),
    isSigmaHermitian_borderMatrix hσ p.1.2 p.2.1 p.2.2⟩
  left_inv B := by
    ext i j
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact borderMatrix_last_last _ _ _ _
      | cast j =>
        exact (borderMatrix_last_castSucc _ _ _ _ j).trans (by
          simpa [Function.comp_apply] using congrFun (congrFun B.2 (Fin.last n)) j.castSucc)
    | cast i => induction j using Fin.lastCases with
      | last => exact borderMatrix_castSucc_last _ _ _ _ i
      | cast j => exact borderMatrix_castSucc_castSucc _ _ _ _ i j
  right_inv p := Prod.ext
    (Subtype.ext (by ext i j; exact borderMatrix_castSucc_castSucc _ _ _ _ i j))
    (Prod.ext (funext fun i ↦ borderMatrix_castSucc_last _ _ _ _ i)
      (Subtype.ext (borderMatrix_last_last _ _ _ _)))

private lemma eqLocus_natCard_eq {E : Type*} [Field E] (σ : E ≃+* E) :
    Nat.card (σ.toRingHom.eqLocusField (RingHom.id E)) =
      Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- For an involutive non-identity automorphism `σ : E ≃+* E` of a finite field `E`,
`|E| = |K| ^ 2` where `K = RingHom.eqLocus σ.toRingHom (RingHom.id E)`. -/
theorem card_eq_sq_natCard_eqLocus {E : Type*} [Field E] [Fintype E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E) :
    Fintype.card E = Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)) ^ 2 := by
  let hqi : FiniteField.IsQuadraticInvolution σ.toRingHom :=
    ⟨hσ, fun h ↦ hne (RingEquiv.ext (RingHom.congr_fun h))⟩
  rw [← Nat.card_eq_fintype_card, ← eqLocus_natCard_eq σ]
  exact hqi.natCard_eq_natCard_eqLocusField_sq

private lemma her_border_step_count {n : ℕ} {E : Type*} [Field E] [Finite E] {σ : E ≃+* E}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E)
    (M : {M : Matrix (Fin n) (Fin n) E // M.IsSigmaHermitian σ.toRingHom}) (k : ℕ) :
    (Nat.card {p : (Fin n → E) × σ.toRingHom.eqLocusField (RingHom.id E) //
        corank (borderMatrix M.1 p.1 (σ ∘ p.1) (p.2 : E)) = k} : ℝ) =
      (Nat.card ((Fin n → E) × σ.toRingHom.eqLocusField (RingHom.id E)) : ℝ) *
        transHer (Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E))) (corank M.1) k := by
  classical
  let _ := Fintype.ofFinite E; let _ := Fintype.ofFinite (σ.toRingHom.eqLocusField (RingHom.id E))
  have hσ' : Function.Involutive σ.toRingHom := hσ
  let _ : FiniteField.IsQuadraticInvolution σ.toRingHom :=
    ⟨hσ', fun h ↦ hne (RingEquiv.ext (RingHom.congr_fun h))⟩
  let q : ℕ := Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E))
  have hq_pos : 0 < q := by
    change 0 < Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)); rw [← eqLocus_natCard_eq σ]
    exact lt_trans Nat.zero_lt_one
      (FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ.toRingHom))
  have hqE : Fintype.card E = q ^ 2 := card_eq_sq_natCard_eqLocus σ hσ hne
  have hqK : Fintype.card (σ.toRingHom.eqLocusField (RingHom.id E)) = q := by
    rw [← Nat.card_eq_fintype_card, eqLocus_natCard_eq σ]
  have hM_tr : M.1ᵀ = M.1.map σ.toRingHom := by
    ext i j; exact (hσ (M.1 j i)).symm.trans (congrArg σ (congrFun (congrFun M.2 i) j))
  have hle : M.1.rank ≤ n := M.1.rank_le_height; have hcor := corank_def M.1
  refine symHer_border_step_count (m := 2) M.1 q hqE hqK hq_pos
    (by rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      hqE, hqK, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_succ])
    (fun v a ↦ corank (borderMatrix M.1 v (σ ∘ v) (a : E)))
    (fun v ⟨u, hu⟩ ↦ by
      refine ⟨⟨Matrix.hermitianFormEval σ.toRingHom M.1 u,
        Matrix.hermitianFormEval_mem_eqLocusField hσ' M.2 u⟩, fun a ↦ ?_⟩
      have hu' : M.1 *ᵥ u = v := hu
      have hT : M.1ᵀ *ᵥ (σ ∘ u) = σ ∘ v := by
        ext i; rw [hM_tr, Matrix.mulVec, dotProduct, show (∑ j, (M.1.map σ.toRingHom) i j *
            (σ ∘ u) j) = σ ((M.1 *ᵥ u) i) by
          rw [Matrix.mulVec, dotProduct, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.map_apply, map_mul]]
        exact congrArg σ (congrFun hu' i)
      rw [corank_def, rank_borderMatrix_eq_borderBlocks]
      nth_rw 1 [← hu']; rw [← hT, rank_borderBlocks_of_mem]
      by_cases ha : (a : E) = (σ ∘ u) ⬝ᵥ (M.1 *ᵥ u)
      · have ha' : a = ⟨Matrix.hermitianFormEval σ.toRingHom M.1 u,
          Matrix.hermitianFormEval_mem_eqLocusField hσ' M.2 u⟩ :=
          Subtype.ext (ha.trans (by simp [Matrix.hermitianFormEval_def]))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha' h), corank_def]; omega
      · have ha' : a ≠ ⟨Matrix.hermitianFormEval σ.toRingHom M.1 u,
          Matrix.hermitianFormEval_mem_eqLocusField hσ' M.2 u⟩ := fun h ↦
          ha ((congrArg Subtype.val h).trans (by simp [Matrix.hermitianFormEval_def]))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha'), corank_def]; omega)
    (fun v hv a ↦ by
      have hw : σ ∘ v ∉ LinearMap.range M.1ᵀ.mulVecLin := by
        rintro ⟨x, hx⟩; apply hv; refine ⟨σ ∘ x, ?_⟩; ext i
        have hxi := congrArg σ (congrFun hx i)
        dsimp only [Matrix.mulVecLin_apply] at hxi ⊢; simp only [Function.comp_apply] at hxi
        rw [hσ (v i), hM_tr, Matrix.mulVec, dotProduct, map_sum] at hxi
        rw [Matrix.mulVec, dotProduct]
        simpa [Matrix.map_apply, RingEquiv.toRingHom_eq_coe, Function.comp_apply, map_mul,
          fun j ↦ hσ (M.1 i j), hσ _] using hxi
      rw [corank_def, rank_borderMatrix_eq_borderBlocks,
        rank_borderBlocks_of_notMem M.1 (a : E) hv hw]; omega)
    (transHer (q : ℝ)) k (by simp) (by simp)
    (fun h ↦ by cases hc : corank M.1 with | zero => omega | succ c' => simp [transHer_succ_left])
    (fun h1 h2 h3 ↦ by simp [transHer_def, h1, h2, h3])

/-- **Gerth's theorem for Hermitian matrices over `𝔽_{q²}`** (§4.5): for any involutive
non-identity automorphism `σ : E ≃+* E` of a finite field `E`, with fixed subfield
`K = RingHom.eqLocus σ.toRingHom (RingHom.id E)` of size `q = Nat.card K`, `herCorankProb n k σ`
equals `markovDist (transHer q) n k` in arbitrary characteristic. -/
theorem gerth_her_corank (n k : ℕ) {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E) :
    herCorankProb n k σ =
      markovDist (transHer (Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)))) n k := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite (σ.toRingHom.eqLocusField (RingHom.id E))
  rw [herCorankProb_def]
  exact border_corank_prob_eq_markovDist
    (S := fun m ↦ {M : Matrix (Fin m) (Fin m) E // M.IsSigmaHermitian σ.toRingHom})
    (F := fun m ↦ (Fin m → E) × σ.toRingHom.eqLocusField (RingHom.id E))
    (fun _ M ↦ corank M.1) (fun _ M ↦ by rw [corank_def]; exact Nat.sub_le _ _)
    (Fintype.card_eq_one_iff.mpr ⟨⟨0, Matrix.isSigmaHermitian_zero _⟩,
      fun M ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩)
    (fun M ↦ by rw [corank_def]; omega)
    (fun m ↦ Nat.card_pos_iff.mpr ⟨⟨(0, 1)⟩, Finite.of_fintype _⟩)
    (fun m ↦ herBorderEquiv m hσ)
    (transHer (Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E))))
    (fun m M d ↦ her_border_step_count hσ hne M d) n k

/-- `Fintype.card` variant of `gerth_her_corank`. -/
theorem gerth_her_corank_fintype (n k : ℕ) {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E)
    [Fintype (RingHom.eqLocus σ.toRingHom (RingHom.id E))] :
    herCorankProb n k σ =
      markovDist (transHer (Fintype.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)))) n k := by
  rw [← Nat.card_eq_fintype_card]; exact gerth_her_corank n k σ hσ hne

section QuadraticExtension

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma quadExt_linearIndependent (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) : LinearIndependent F ![1, θ] := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hb; apply hθ_not; refine ⟨-(g 0 / g 1), ?_⟩
    have hgb : algebraMap F E (g 1) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective (algebraMap F E))).mpr hb
    exact mul_left_cancel₀ hgb (by
      rw [map_neg, map_div₀, mul_neg, mul_div_cancel₀ _ hgb]
      exact (eq_neg_of_add_eq_zero_right hg).symm)
  have hg0 : g 0 = 0 := by
    rw [hg1, map_zero, zero_mul, add_zero] at hg
    exact (map_eq_zero_iff _ (RingHom.injective (algebraMap F E))).mp hg
  intro i; fin_cases i <;> assumption

private noncomputable def quadExtBasis (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) : Module.Basis (Fin 2) F E :=
  basisOfLinearIndependentOfCardEqFinrank (quadExt_linearIndependent θ hθ_not) (by simp [hfin])

private lemma quadExtBasis_repr_add_mul (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) (a b : F) :
    (quadExtBasis hfin θ hθ_not).repr (algebraMap F E a + algebraMap F E b * θ) =
      Finsupp.single 0 a + Finsupp.single 1 b := by
  let B := quadExtBasis hfin θ hθ_not
  rw [show algebraMap F E a + algebraMap F E b * θ = a • B 0 + b • B 1 by
    simp [B, quadExtBasis, Algebra.smul_def], map_add, map_smul, map_smul, B.repr_self, B.repr_self]
  simp [Finsupp.smul_single]

private lemma quadExt_decomp (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) (x : E) :
    x = algebraMap F E ((quadExtBasis hfin θ hθ_not).repr x 0) +
      algebraMap F E ((quadExtBasis hfin θ hθ_not).repr x 1) * θ := by
  let B := quadExtBasis hfin θ hθ_not; have hsum := B.sum_repr x
  rw [Fin.sum_univ_two] at hsum; simpa [B, quadExtBasis, Algebra.smul_def] using hsum.symm

/-- Conjugation `a + bθ ↦ a - bθ` on a quadratic extension `E / F` with `θ ∉ F` and
`θ ^ 2 ∈ F`, packaged as an `F`-algebra automorphism `E ≃ₐ[F] E`. -/
noncomputable def quadExtConjAlgEquiv (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E))
    (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) : E ≃ₐ[F] E :=
  let B := quadExtBasis hfin θ hθ_not; let d : F := Classical.choose hθ_sq
  have hd : algebraMap F E d = θ ^ 2 := Classical.choose_spec hθ_sq
  let f : E → E := fun x ↦ algebraMap F E (B.repr x 0) - algebraMap F E (B.repr x 1) * θ
  have hf_add_mul : ∀ a b : F, f (algebraMap F E a + algebraMap F E b * θ) =
      algebraMap F E a - algebraMap F E b * θ := fun a b ↦ by
    dsimp [f]; rw [quadExtBasis_repr_add_mul]; simp
  have hinv : Function.Involutive f := fun x ↦ by
    have hx := quadExt_decomp hfin θ hθ_not x
    rw [show f x = algebraMap F E (B.repr x 0) + algebraMap F E (-B.repr x 1) * θ by
      dsimp [f]; simp [map_neg, sub_eq_add_neg], hf_add_mul]
    simpa [map_neg, neg_mul, sub_neg_eq_add] using hx.symm
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_add' := fun x y ↦ by simp only [f, map_add, Finsupp.coe_add, Pi.add_apply]; ring
    map_mul' := fun x y ↦ by
      set a₁ := B.repr x 0; set b₁ := B.repr x 1; set a₂ := B.repr y 0; set b₂ := B.repr y 1
      have hx := quadExt_decomp hfin θ hθ_not x; have hy := quadExt_decomp hfin θ hθ_not y
      rw [show x * y = algebraMap F E (a₁ * a₂ + b₁ * b₂ * d) +
          algebraMap F E (a₁ * b₂ + b₁ * a₂) * θ by
        nth_rw 1 [hx, hy]; simp only [map_add, map_mul, hd]; ring, hf_add_mul,
        show f x = algebraMap F E a₁ - algebraMap F E b₁ * θ by
          nth_rw 1 [hx]; exact hf_add_mul a₁ b₁,
        show f y = algebraMap F E a₂ - algebraMap F E b₂ * θ by
          nth_rw 1 [hy]; exact hf_add_mul a₂ b₂]; simp only [map_add, map_mul, hd]; ring
    commutes' := fun r ↦ by
      nth_rw 1 [show algebraMap F E r = algebraMap F E r + algebraMap F E 0 * θ by simp]
      rw [hf_add_mul]; simp }

/-- Conjugation `a + bθ ↦ a - bθ` as a ring automorphism `E ≃+* E`. -/
noncomputable def quadExtConjRingEquiv (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E))
    (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) : E ≃+* E :=
  (quadExtConjAlgEquiv hfin θ hθ_not hθ_sq).toRingEquiv

theorem quadExtConjRingEquiv_apply_add_mul (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E))
    (a b : F) :
    quadExtConjRingEquiv hfin θ hθ_not hθ_sq (algebraMap F E a + algebraMap F E b * θ) =
      algebraMap F E a - algebraMap F E b * θ := by
  dsimp [quadExtConjRingEquiv, quadExtConjAlgEquiv]; rw [quadExtBasis_repr_add_mul]; simp

theorem quadExtConjRingEquiv_involutive (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) :
    Function.Involutive (quadExtConjRingEquiv hfin θ hθ_not hθ_sq) :=
  fun x ↦ (quadExtConjAlgEquiv hfin θ hθ_not hθ_sq).left_inv x

theorem quadExtConjRingEquiv_ne_refl (h2 : (2 : F) ≠ 0) (hfin : Module.finrank F E = 2) (θ : E)
    (hθ_not : θ ∉ Set.range (algebraMap F E)) (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) :
    quadExtConjRingEquiv hfin θ hθ_not hθ_sq ≠ RingEquiv.refl E := by
  intro heq; have hθ0 : θ ≠ 0 := fun h0 ↦ hθ_not ⟨0, by simp [h0]⟩
  have h1 := quadExtConjRingEquiv_apply_add_mul hfin θ hθ_not hθ_sq 0 1
  simp only [map_zero, map_one, one_mul, zero_add, zero_sub] at h1
  rw [congrFun (congrArg DFunLike.coe heq) θ] at h1
  have h2E : (2 : E) * θ = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h1
  exact (mul_eq_zero.mp (by simpa only [map_ofNat] using h2E :
      algebraMap F E (2 : F) * θ = 0)).elim
    ((map_ne_zero_iff _ (RingHom.injective (algebraMap F E))).mpr h2) hθ0

theorem mem_eqLocus_quadExtConjRingEquiv_iff (h2 : (2 : F) ≠ 0) (hfin : Module.finrank F E = 2)
    (θ : E) (hθ_not : θ ∉ Set.range (algebraMap F E))
    (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) (x : E) :
    x ∈ RingHom.eqLocus (quadExtConjRingEquiv hfin θ hθ_not hθ_sq).toRingHom (RingHom.id E) ↔
      x ∈ Set.range (algebraMap F E) := by
  refine ⟨fun hx ↦ ?_,
    fun ⟨a, ha⟩ ↦ by subst ha; exact (quadExtConjAlgEquiv hfin θ hθ_not hθ_sq).commutes a⟩
  have hθ0 : θ ≠ 0 := fun h0 ↦ hθ_not ⟨0, by simp [h0]⟩
  let a := (quadExtBasis hfin θ hθ_not).repr x 0; let b := (quadExtBasis hfin θ hθ_not).repr x 1
  have hdec : x = algebraMap F E a + algebraMap F E b * θ := quadExt_decomp hfin θ hθ_not x
  have happ := quadExtConjRingEquiv_apply_add_mul hfin θ hθ_not hθ_sq a b
  have hfix : quadExtConjRingEquiv hfin θ hθ_not hθ_sq x = x := hx
  rw [← hdec, hfix] at happ
  have hneg : algebraMap F E b * θ = -(algebraMap F E b * θ) :=
    add_left_cancel (a := algebraMap F E a) (by simpa [sub_eq_add_neg] using hdec.symm.trans happ)
  have h2bθ : algebraMap F E (2 * b) * θ = 0 := by
    rw [map_mul, map_ofNat, mul_assoc, two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  rcases mul_eq_zero.mp h2bθ with h2b | h0
  · exact ⟨a, by simpa [((mul_eq_zero.mp ((map_eq_zero_iff _
      (RingHom.injective (algebraMap F E))).mp h2b)).resolve_left h2)] using hdec.symm⟩
  · exact absurd h0 hθ0

end QuadraticExtension

/-- Gerth's theorem (§4.5) instantiated on the paper's explicit quadratic extension `E = F(θ)`
over a finite field `F` of odd characteristic. -/
theorem gerth_her_corank_of_quadExt (n k : ℕ) {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (h2 : (2 : F) ≠ 0) (hfin : Module.finrank F E = 2)
    (θ : E) (hθ_not : θ ∉ Set.range (algebraMap F E))
    (hθ_sq : θ ^ 2 ∈ Set.range (algebraMap F E)) :
    herCorankProb n k (quadExtConjRingEquiv hfin θ hθ_not hθ_sq) =
      markovDist (transHer (Fintype.card F)) n k := by
  let σ := quadExtConjRingEquiv hfin θ hθ_not hθ_sq
  have heqv : ↥(RingHom.eqLocus σ.toRingHom (RingHom.id E)) ≃ ↥(Set.range (algebraMap F E)) :=
    ⟨fun x ↦ ⟨x.1, (mem_eqLocus_quadExtConjRingEquiv_iff h2 hfin θ hθ_not hθ_sq x.1).mp x.2⟩,
     fun x ↦ ⟨x.1, (mem_eqLocus_quadExtConjRingEquiv_iff h2 hfin θ hθ_not hθ_sq x.1).mpr x.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← show Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)) = Fintype.card F by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr
      (heqv.trans (Equiv.ofInjective (algebraMap F E) (RingHom.injective _)).symm)]
  exact gerth_her_corank n k σ (quadExtConjRingEquiv_involutive hfin θ hθ_not hθ_sq)
    (quadExtConjRingEquiv_ne_refl h2 hfin θ hθ_not hθ_sq)

end HermitianMatrices

/-! ### Section 6: Concrete Finite-Field Verification Witnesses -/

section ConcreteWitnesses

theorem symCorankProb_one_zero_zmod_two : symCorankProb 1 0 (ZMod 2) = 1 / 2 := by
  rw [gerth_sym_corank, markovDist_succ, Finset.sum_range_one, markovDist_zero]
  simp [transSym_self, ZMod.card]; norm_num
private lemma symCorankProb_two_eq (k p : ℕ) [Fact (Nat.Prime p)] : symCorankProb 2 k (ZMod p) =
    transSym p 0 0 * transSym p 0 k + transSym p 0 1 * transSym p 1 k := by
  rw [gerth_sym_corank, markovDist_succ, Finset.sum_range_succ, Finset.sum_range_one,
    markovDist_succ, Finset.sum_range_one, markovDist_succ, Finset.sum_range_one, markovDist_zero,
    ZMod.card]; simp
theorem symCorankProb_two_one_zmod_two : symCorankProb 2 1 (ZMod 2) = 3 / 8 := by
  rw [symCorankProb_two_eq]; simp; norm_num
theorem symCorankProb_two_zero_zmod_three : symCorankProb 2 0 (ZMod 3) = 2 / 3 := by
  rw [symCorankProb_two_eq]; simp; norm_num
private lemma altCorankProb_two_zero_eq (p : ℕ) [Fact (Nat.Prime p)] :
    altCorankProb 2 0 (ZMod p) = 1 - (p : ℝ) ^ (-1 : ℤ) := by
  change altCorankProb (2 * 1) (2 * 0) (ZMod p) = _
  rw [gerth_alt_even_corank, markovDist_succ, Finset.sum_range_one, markovDist_zero]
  simp [ZMod.card]
theorem altCorankProb_two_zero_zmod_two : altCorankProb 2 0 (ZMod 2) = 1 / 2 := by
  rw [altCorankProb_two_zero_eq]; norm_num
theorem altCorankProb_three_one_zmod_two : altCorankProb 3 1 (ZMod 2) = 7 / 8 := by
  change altCorankProb (2 * 1 + 1) (2 * 0 + 1) (ZMod 2) = 7 / 8
  rw [gerth_alt_odd_corank, markovDist_succ, Finset.sum_range_one, markovDist_zero]
  simp [transAlt_self, ZMod.card]; norm_num
theorem altCorankProb_two_zero_zmod_three : altCorankProb 2 0 (ZMod 3) = 2 / 3 := by
  rw [altCorankProb_two_zero_eq]; norm_num

theorem exists_herCorankProb_gf4_witness :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (σ : E ≃+* E),
      Fintype.card E = 4 ∧ Function.Involutive σ ∧ σ ≠ RingEquiv.refl E ∧
      herCorankProb 1 0 σ = 1 / 2 := by
  let E := GaloisField 2 2; let _ : Fintype E := Fintype.ofFinite E
  let f := iterateFrobenius E 2 1
  have hqi : FiniteField.IsQuadraticInvolution f :=
    FiniteField.isQuadraticInvolution_iterateFrobenius (by rw [GaloisField.card 2 2 two_ne_zero])
  let σ : E ≃+* E := RingEquiv.ofBijective f ((Finite.injective_iff_bijective).mp f.injective)
  have hne : σ ≠ RingEquiv.refl E := fun h ↦
    hqi.ne_id (RingHom.ext fun x ↦ congrFun (congrArg DFunLike.coe h) x)
  have hcardE : Fintype.card E = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]; norm_num
  have hq : Nat.card (RingHom.eqLocus σ.toRingHom (RingHom.id E)) = 2 := by
    have h4 := card_eq_sq_natCard_eqLocus σ hqi.involutive hne; rw [hcardE] at h4; nlinarith
  refine ⟨E, inferInstance, inferInstance, σ, hcardE, hqi.involutive, hne, ?_⟩
  rw [gerth_her_corank 1 0 σ hqi.involutive hne, hq, markovDist_succ, Finset.sum_range_one,
    markovDist_zero]; simp [transHer_self]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2308_02232
