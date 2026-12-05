module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shivani Aeri, Rakesh Kumar,
Dumitru Baleanu, and Kottakkaran Sooppy Nisar, "Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models", arXiv:2306.16876 (v1),
https://arxiv.org/abs/2306.16876v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_16876.Wavelets

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Vieta-Lucas Wavelet Operational Matrix of Differentiation

This module formalizes the operational matrix of differentiation for the Vieta-Lucas wavelet
family on `[0, 2)`, its higher-order powers, the worked six-element operational matrix at
`k = 2, M = 3`, differentiation of truncated wavelet series, and polynomial exactness at `k = 1`:

1. **Local `M × M` operational block and global block-diagonal matrix**: `omBlock` (`F`), strict
   lower triangularity and nilpotency `omBlock k M ^ M = 0`, the `(2 ^ (k - 1) * M) ×
   (2 ^ (k - 1) * M)` operational matrix `operationalMatrix` (`D`), block-diagonal compatibility
   with `waveletIndexEquiv` for both `operationalMatrix` and all matrix powers
   `operationalMatrix k M ^ r`, and global nilpotency `operationalMatrix k M ^ M = 0`.
2. **Dyadic breakpoints and first-order operational matrix identities**: the finite breakpoint set
   `dyadicBreakpoints k`, two-sided differentiability `HasDerivAt` and `deriv` away from
   `dyadicBreakpoints k` (and on every open dyadic cell `Set.Ioo (waveletLeft k s)
   (waveletRight k s)`), almost-everywhere derivative identities with respect to Lebesgue measure
   and `waveletMeasure k`, and universal right-hand differentiability `HasDerivWithinAt` and
   `derivWithin` on `Set.Ici ζ` at every `ζ : ℝ` (including `ζ = 0` and all dyadic breakpoints).
3. **Worked `k = 2, M = 3` operational matrix and derivatives**: explicit entrywise formulas for
   `omBlock 2 3` and the `6 × 6` matrix `operationalMatrix 2 3`, together with the six worked
   derivative formulas both off `dyadicBreakpoints 2 = {0, 1, 2}` and as right-hand derivatives on
   `Set.Ici ζ` for all `ζ : ℝ`.
4. **Higher-order operational matrix, series differentiation, and polynomial exactness**:
   `r`-th order derivative identities via matrix powers `operationalMatrix k M ^ r` (where the
   source paper's superscript notation `D^{(m)}` in `\eqref{1st}` denotes the `m`-th matrix power
   `D ^ m`), first- and higher-order differentiation of `dotProduct Λ (waveletVec k M ·)`, and
   exact reproduction of polynomials of degree `< M` on `[0, 2)` at dilation level `k = 1` with
   sharpness at `X ^ M`.

## Main declarations

* Operational matrix block and global block-diagonal matrix:
  `omBlock`, `omBlock_def`, `omBlock_apply`, `omBlock_strictLowerTriangular`,
  `omBlock_pow_eq_zero_of_lt`, `omBlock_pow_self`, `omBlock_pow_eq_zero_of_ge`,
  `operationalMatrix`, `operationalMatrix_def`, `operationalMatrix_waveletIndexEquiv`,
  `operationalMatrix_pow_waveletIndexEquiv`, `operationalMatrix_pow_self`,
  `operationalMatrix_pow_eq_zero_of_ge`.
* Dyadic breakpoints and first-order operational matrix identities:
  `dyadicBreakpoints`, `dyadicBreakpoints_def`, `dyadicBreakpoints_one`, `dyadicBreakpoints_two`,
  `notMem_dyadicBreakpoints_of_mem_Ioo`, `vietaLucasWavelet_eq_shifted_pow`,
  `hasDerivAt_waveletVec_of_notMem_breakpoints`, `deriv_waveletVec_of_notMem_breakpoints`,
  `hasDerivAt_waveletVec_of_mem_Ioo`, `ae_deriv_waveletVec`,
  `ae_deriv_waveletVec_waveletMeasure`, `hasDerivWithinAt_waveletVec_Ici`,
  `derivWithin_waveletVec_Ici`.
* Worked `k = 2, M = 3` operational matrix and derivatives:
  `omBlock_two_three_apply`, `operationalMatrix_two_three_apply`,
  `deriv_waveletVec_two_three_zero`, `deriv_waveletVec_two_three_one`,
  `deriv_waveletVec_two_three_two`, `deriv_waveletVec_two_three_three`,
  `deriv_waveletVec_two_three_four`, `deriv_waveletVec_two_three_five`,
  `derivWithin_waveletVec_two_three_zero_Ici`, `derivWithin_waveletVec_two_three_one_Ici`,
  `derivWithin_waveletVec_two_three_two_Ici`, `derivWithin_waveletVec_two_three_three_Ici`,
  `derivWithin_waveletVec_two_three_four_Ici`, `derivWithin_waveletVec_two_three_five_Ici`.
* Higher-order operational matrix, series differentiation, and polynomial exactness:
  `iteratedDeriv_waveletVec_of_notMem_breakpoints`, `iteratedDerivWithin_waveletVec_Ici`,
  `hasDerivAt_dotProduct_waveletVec`, `hasDerivAt_dotProduct_waveletVec_vecMul`,
  `deriv_dotProduct_waveletVec`, `iteratedDeriv_dotProduct_waveletVec`,
  `hasDerivWithinAt_dotProduct_waveletVec_Ici`, `derivWithin_dotProduct_waveletVec_Ici`,
  `iteratedDerivWithin_dotProduct_waveletVec_Ici`, `waveletCoeffVec_of_eqOn_dotProduct`,
  `eval_eq_dotProduct_waveletCoeffVec_of_natDegree_lt`,
  `exists_waveletExpansion_of_natDegree_lt`, `not_exists_waveletExpansion_X_pow`.

## Source correspondence

* `arXiv:2306.16876v1` (`main.tex`):
  - Section 5 (`\label{sec5}`, lines 363–500):
    - Theorem 5.1 & Eqs. `\label{6b}`–`\label{6d}` (lines 365–438):
      `omBlock`, `operationalMatrix`, `operationalMatrix_waveletIndexEquiv`,
      `dyadicBreakpoints`, `vietaLucasWavelet_eq_shifted_pow`,
      `hasDerivAt_waveletVec_of_notMem_breakpoints`, `deriv_waveletVec_of_notMem_breakpoints`,
      `hasDerivAt_waveletVec_of_mem_Ioo`, `ae_deriv_waveletVec`,
      `ae_deriv_waveletVec_waveletMeasure`, `hasDerivWithinAt_waveletVec_Ici`,
      `derivWithin_waveletVec_Ici`.
    - Worked `k = 2, M = 3` operational matrix `D` and wavelet derivatives (lines 468–492):
      `omBlock_two_three_apply`, `operationalMatrix_two_three_apply`,
      `deriv_waveletVec_two_three_zero` through `deriv_waveletVec_two_three_five`,
      `derivWithin_waveletVec_two_three_zero_Ici` through
      `derivWithin_waveletVec_two_three_five_Ici`.
    - Corollary 5.1 & Eq. `\label{1st}` (lines 494–500, where `D^{(m)}` denotes the `m`-th matrix
      power `D ^ m`):
      `operationalMatrix_pow_waveletIndexEquiv`,
      `iteratedDeriv_waveletVec_of_notMem_breakpoints`,
      `iteratedDerivWithin_waveletVec_Ici`.
  - Section 6 (`\label{sec6}`, Eq. `\label{7e}`, line 523):
    `hasDerivAt_dotProduct_waveletVec`, `hasDerivAt_dotProduct_waveletVec_vecMul`,
    `iteratedDeriv_dotProduct_waveletVec`, `hasDerivWithinAt_dotProduct_waveletVec_Ici`,
    `iteratedDerivWithin_dotProduct_waveletVec_Ici`,
    `eval_eq_dotProduct_waveletCoeffVec_of_natDegree_lt`,
    `exists_waveletExpansion_of_natDegree_lt`.

-/

@[expose] public section

open scoped Polynomial Topology Matrix

namespace Papers.arxiv_2306_16876

/-! ### Part 1: Operational Matrix Block `F` and Block-Diagonal Operational Matrix `D` -/

section OperationalMatrixAlgebra

/-- Local `M × M` operational matrix block `F` of differentiation for Vieta-Lucas wavelets at
dilation level `k`: the `(m, j)` entry is `2 ^ k * m / (√α_m * √α_j)` when `j < m` and `m + j` is
odd, and `0` otherwise. -/
noncomputable def omBlock (k M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m j ↦
    if j.1 < m.1 ∧ Odd (m.1 + j.1) then
      (2 : ℝ) ^ k * (m.1 : ℝ) / (√(vietaLucasAlpha m.1) * √(vietaLucasAlpha j.1))
    else 0

/-- Definitional unfolding of `omBlock`. -/
theorem omBlock_def (k M : ℕ) :
    omBlock k M =
      Matrix.of fun m j ↦
        if j.1 < m.1 ∧ Odd (m.1 + j.1) then
          (2 : ℝ) ^ k * (m.1 : ℝ) / (√(vietaLucasAlpha m.1) * √(vietaLucasAlpha j.1))
        else 0 :=
  rfl

/-- Entrywise evaluation of `omBlock k M`. -/
@[simp, grind =]
theorem omBlock_apply (k M : ℕ) (m j : Fin M) :
    omBlock k M m j =
      if j.1 < m.1 ∧ Odd (m.1 + j.1) then
        (2 : ℝ) ^ k * (m.1 : ℝ) / (√(vietaLucasAlpha m.1) * √(vietaLucasAlpha j.1))
      else 0 :=
  rfl

/-- Strict lower triangularity of `omBlock k M`: all entries on and above the main diagonal
(`m ≤ j`) vanish. -/
theorem omBlock_strictLowerTriangular (k M : ℕ) {m j : Fin M} (h : m ≤ j) :
    omBlock k M m j = 0 := by
  rw [omBlock_apply, ite_eq_right]
  have hle : m.1 ≤ j.1 := Fin.le_def.mp h
  omega

/-- Vanishing band for matrix powers of `omBlock k M`: `(omBlock k M ^ r) m j = 0` whenever
`m.1 < j.1 + r`. -/
theorem omBlock_pow_eq_zero_of_lt (k M r : ℕ) {m j : Fin M} (h : m.1 < j.1 + r) :
    (omBlock k M ^ r) m j = 0 := by
  induction r generalizing m j with
  | zero =>
    have hne : m ≠ j := fun heq ↦ by
      subst heq
      omega
    rw [pow_zero, Matrix.one_apply_ne hne]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hjl : j.1 < l.1
    · rw [ih (m := m) (j := l) (by omega), zero_mul]
    · rw [omBlock_strictLowerTriangular k M (Fin.le_def.mpr (by omega)), mul_zero]

/-- Nilpotency of the local operational block: `omBlock k M ^ M = 0` for all `k, M : ℕ`. -/
@[simp]
theorem omBlock_pow_self (k M : ℕ) : omBlock k M ^ M = 0 := by
  ext m j
  exact omBlock_pow_eq_zero_of_lt k M M (by omega)

/-- Every matrix power `omBlock k M ^ r` of order `M ≤ r` vanishes identically. -/
theorem omBlock_pow_eq_zero_of_ge (k M : ℕ) {r : ℕ} (hr : M ≤ r) : omBlock k M ^ r = 0 := by
  ext m j
  exact omBlock_pow_eq_zero_of_lt k M r (by omega)

/-- Global `(2 ^ (k - 1) * M) × (2 ^ (k - 1) * M)` block-diagonal operational matrix `D` of
differentiation for Vieta-Lucas wavelets, consisting of `2 ^ (k - 1)` diagonal blocks equal to
`omBlock k M`. -/
noncomputable def operationalMatrix (k M : ℕ) :
    Matrix (Fin (2 ^ (k - 1) * M)) (Fin (2 ^ (k - 1) * M)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 / M = j.1 / M then
      omBlock k M
        ⟨i.1 % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i))⟩
        ⟨j.1 % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j))⟩
    else 0

/-- Definitional unfolding of `operationalMatrix`. -/
theorem operationalMatrix_def (k M : ℕ) :
    operationalMatrix k M =
      Matrix.of fun i j ↦
        if i.1 / M = j.1 / M then
          omBlock k M
            ⟨i.1 % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i))⟩
            ⟨j.1 % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j))⟩
        else 0 :=
  rfl

private lemma div_val_waveletIndexEquiv (k M : ℕ) (s : Fin (2 ^ (k - 1))) (m : Fin M) :
    (waveletIndexEquiv k M (s, m)).1 / M = s.1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 m
  rw [val_waveletIndexEquiv, add_comm, mul_comm, Nat.add_mul_div_left _ _ hM,
    Nat.div_eq_of_lt m.2, zero_add]

private lemma mod_val_waveletIndexEquiv (k M : ℕ) (s : Fin (2 ^ (k - 1))) (m : Fin M) :
    (waveletIndexEquiv k M (s, m)).1 % M = m.1 := by
  rw [val_waveletIndexEquiv, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]

/-- Block-diagonal characterization of `operationalMatrix k M` under `waveletIndexEquiv`. -/
@[simp, grind =]
theorem operationalMatrix_waveletIndexEquiv (k M : ℕ)
    (s s' : Fin (2 ^ (k - 1))) (m j : Fin M) :
    operationalMatrix k M (waveletIndexEquiv k M (s, m)) (waveletIndexEquiv k M (s', j)) =
      if s = s' then omBlock k M m j else 0 := by
  rw [operationalMatrix_def, Matrix.of_apply]
  simp only [div_val_waveletIndexEquiv, Fin.ext_iff, mod_val_waveletIndexEquiv, Fin.eta]

/-- Block-diagonal power formula: the `r`-th power `operationalMatrix k M ^ r` has diagonal blocks
`omBlock k M ^ r` and vanishes off the block diagonal. -/
theorem operationalMatrix_pow_waveletIndexEquiv (k M r : ℕ)
    (s s' : Fin (2 ^ (k - 1))) (m j : Fin M) :
    (operationalMatrix k M ^ r) (waveletIndexEquiv k M (s, m)) (waveletIndexEquiv k M (s', j)) =
      if s = s' then (omBlock k M ^ r) m j else 0 := by
  induction r generalizing s s' m j with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hss' : s = s'
    · subst hss'
      simp [Matrix.one_apply]
    · have hne : waveletIndexEquiv k M (s, m) ≠ waveletIndexEquiv k M (s', j) := fun heq ↦
        hss' (Prod.ext_iff.mp ((waveletIndexEquiv k M).injective heq)).1
      simp [hss', Matrix.one_apply_ne hne]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, ← (waveletIndexEquiv k M).sum_comp,
      Fintype.sum_prod_type]
    have hsum :
        (∑ x : Fin (2 ^ (k - 1)), ∑ y : Fin M,
            (operationalMatrix k M ^ n) (waveletIndexEquiv k M (s, m))
              (waveletIndexEquiv k M (x, y)) *
              operationalMatrix k M (waveletIndexEquiv k M (x, y))
                (waveletIndexEquiv k M (s', j))) =
          ∑ x : Fin (2 ^ (k - 1)), ∑ y : Fin M,
            (if s = x then (omBlock k M ^ n) m y else 0) *
              (if x = s' then omBlock k M y j else 0) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [ih, operationalMatrix_waveletIndexEquiv]
    rw [hsum]
    by_cases hss' : s = s'
    · subst hss'
      rw [ite_eq_left rfl, Finset.sum_eq_single s]
      · simp [Matrix.mul_apply]
      · intro s'' _ hs''
        simp [Ne.symm hs'']
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    · rw [ite_eq_right hss']
      refine Finset.sum_eq_zero fun s'' _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hs1 : s = s''
      · subst hs1
        simp [hss']
      · simp [hs1]

/-- Global nilpotency: `operationalMatrix k M ^ M = 0` for all `k, M : ℕ`. -/
@[simp]
theorem operationalMatrix_pow_self (k M : ℕ) : operationalMatrix k M ^ M = 0 := by
  ext i j
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective i
  obtain ⟨⟨s', j'⟩, rfl⟩ := (waveletIndexEquiv k M).surjective j
  rw [operationalMatrix_pow_waveletIndexEquiv, omBlock_pow_self]
  simp

/-- Every power `operationalMatrix k M ^ r` of order `M ≤ r` vanishes identically. -/
theorem operationalMatrix_pow_eq_zero_of_ge (k M : ℕ) {r : ℕ} (hr : M ≤ r) :
    operationalMatrix k M ^ r = 0 := by
  ext i j
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective i
  obtain ⟨⟨s', j'⟩, rfl⟩ := (waveletIndexEquiv k M).surjective j
  rw [operationalMatrix_pow_waveletIndexEquiv, omBlock_pow_eq_zero_of_ge k M hr]
  simp

private lemma operationalMatrix_pow_mulVec_waveletVec_waveletIndexEquiv (k M r : ℕ) (ζ : ℝ)
    (s : Fin (2 ^ (k - 1))) (m : Fin M) :
    ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) (waveletIndexEquiv k M (s, m)) =
      ∑ j : Fin M, (omBlock k M ^ r) m j * vietaLucasWavelet k (s.1 + 1) j.1 ζ := by
  change dotProduct ((operationalMatrix k M ^ r) (waveletIndexEquiv k M (s, m)))
      (waveletVec k M ζ) = _
  rw [dotProduct, ← (waveletIndexEquiv k M).sum_comp, Fintype.sum_prod_type]
  have hsum :
      (∑ x : Fin (2 ^ (k - 1)), ∑ y : Fin M,
          (operationalMatrix k M ^ r) (waveletIndexEquiv k M (s, m))
            (waveletIndexEquiv k M (x, y)) *
            waveletVec k M ζ (waveletIndexEquiv k M (x, y))) =
        ∑ x : Fin (2 ^ (k - 1)), ∑ y : Fin M,
          (if s = x then (omBlock k M ^ r) m y else 0) *
            vietaLucasWavelet k (x.1 + 1) y.1 ζ :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [operationalMatrix_pow_waveletIndexEquiv, waveletVec_waveletIndexEquiv]
  rw [hsum, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    simp [Ne.symm hs']
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private lemma operationalMatrix_mulVec_waveletVec_waveletIndexEquiv (k M : ℕ) (ζ : ℝ)
    (s : Fin (2 ^ (k - 1))) (m : Fin M) :
    (operationalMatrix k M *ᵥ waveletVec k M ζ) (waveletIndexEquiv k M (s, m)) =
      ∑ j : Fin M, omBlock k M m j * vietaLucasWavelet k (s.1 + 1) j.1 ζ := by
  simpa using operationalMatrix_pow_mulVec_waveletVec_waveletIndexEquiv k M 1 ζ s m

end OperationalMatrixAlgebra

/-! ### Part 2: Dyadic Breakpoints and First-Order Operational Matrix Identities -/

section FirstOrderOperationalMatrix

/-- Finite set `{s / 2 ^ (k - 2) | 0 ≤ s ≤ 2 ^ (k - 1)}` of dyadic cell endpoints of the
Vieta-Lucas wavelet partition at dilation level `k`. -/
noncomputable def dyadicBreakpoints (k : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ (k - 1) + 1)).image (fun s : ℕ ↦ (s : ℝ) / (2 : ℝ) ^ ((k : ℤ) - 2))

/-- Definitional unfolding of `dyadicBreakpoints`. -/
theorem dyadicBreakpoints_def (k : ℕ) :
    dyadicBreakpoints k =
      (Finset.range (2 ^ (k - 1) + 1)).image (fun s : ℕ ↦ (s : ℝ) / (2 : ℝ) ^ ((k : ℤ) - 2)) :=
  rfl

/-- At dilation level `k = 1`, `dyadicBreakpoints 1 = {0, 2}` has no interior points in `(0, 2)`. -/
theorem dyadicBreakpoints_one : dyadicBreakpoints 1 = {0, 2} := by
  have hrng : Finset.range (2 ^ (1 - 1) + 1) = {0, 1} := by decide
  rw [dyadicBreakpoints_def, hrng]
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, rfl | rfl, rfl⟩ <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inr rfl, by norm_num⟩

/-- At dilation level `k = 2`, `dyadicBreakpoints 2 = {0, 1, 2}`. -/
theorem dyadicBreakpoints_two : dyadicBreakpoints 2 = {0, 1, 2} := by
  have hrng : Finset.range (2 ^ (2 - 1) + 1) = {0, 1, 2} := by decide
  rw [dyadicBreakpoints_def, hrng]
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, rfl | rfl | rfl, rfl⟩ <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨2, Or.inr (Or.inr rfl), by norm_num⟩

private lemma waveletLeft_mem_dyadicBreakpoints (k : ℕ) (s : Fin (2 ^ (k - 1))) :
    waveletLeft k (s.1 + 1) ∈ dyadicBreakpoints k := by
  rw [dyadicBreakpoints_def, Finset.mem_image]
  refine ⟨s.1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [waveletLeft_eq_div_zpow, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private lemma waveletRight_mem_dyadicBreakpoints (k : ℕ) (s : Fin (2 ^ (k - 1))) :
    waveletRight k (s.1 + 1) ∈ dyadicBreakpoints k := by
  rw [dyadicBreakpoints_def, Finset.mem_image]
  refine ⟨s.1 + 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [waveletRight_eq_div_zpow]

/-- Every point in an open dyadic cell `Set.Ioo (waveletLeft k s) (waveletRight k s)` with `1 ≤ s`
lies outside `dyadicBreakpoints k`. -/
theorem notMem_dyadicBreakpoints_of_mem_Ioo {k s : ℕ} (hs : 1 ≤ s) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo (waveletLeft k s) (waveletRight k s)) :
    ζ ∉ (dyadicBreakpoints k : Set ℝ) := by
  intro hmem
  rw [Finset.mem_coe, dyadicBreakpoints_def, Finset.mem_image] at hmem
  obtain ⟨t, _, rfl⟩ := hmem
  rw [Set.mem_Ioo, waveletLeft_eq_div_zpow, waveletRight_eq_div_zpow] at hζ
  have hzpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℤ) - 2) := by positivity
  have h1 : (s : ℝ) - 1 < (t : ℝ) := (div_lt_div_iff_of_pos_right hzpos).mp hζ.1
  have h2 : (t : ℝ) < (s : ℝ) := (div_lt_div_iff_of_pos_right hzpos).mp hζ.2
  have h1' : ((s - 1 : ℕ) : ℝ) < (t : ℝ) := by rwa [Nat.cast_sub hs, Nat.cast_one]
  have hlt1 : s - 1 < t := Nat.cast_lt.mp h1'
  have hlt2 : t < s := Nat.cast_lt.mp h2
  omega

/-- Natural-exponent shifted Vieta-Lucas evaluation of `vietaLucasWavelet k s m` on
`waveletSupport k s` for `1 ≤ k`:
`vietaLucasWavelet k s m ζ = 2 ^ (k / 2) * √(1 / (2π α_m)) * VL*_m(2 ^ (k - 1) * ζ - 2s + 2)`. -/
theorem vietaLucasWavelet_eq_shifted_pow {k : ℕ} (hk : 1 ≤ k) (s m : ℕ) {ζ : ℝ}
    (hζ : ζ ∈ waveletSupport k s) :
    vietaLucasWavelet k s m ζ =
      (2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m)) *
        (shiftedVietaLucas ℝ m).eval ((2 : ℝ) ^ (k - 1) * ζ - 2 * (s : ℝ) + 2) := by
  rw [vietaLucasWavelet_eq_shifted k s m hζ]
  have hzpow : (2 : ℝ) ^ ((k : ℤ) - 1) = (2 : ℝ) ^ (k - 1) := by
    rw [← Int.ofNat_one, ← Int.ofNat_sub hk, zpow_natCast]
  rw [hzpow]

private noncomputable def waveletPoly (k s m : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m)) *
    (shiftedVietaLucas ℝ m).eval ((2 : ℝ) ^ (k - 1) * x - 2 * (s : ℝ) + 2)

private lemma contDiff_eval_poly (Q : ℝ[X]) : ContDiff ℝ ⊤ (fun u ↦ Q.eval u) := by
  have heval : (fun u ↦ Q.eval u) = fun u ↦ ∑ i ∈ Q.support, Q.coeff i * u ^ i :=
    funext fun u ↦ Q.eval_eq_sum
  rw [heval]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma contDiff_waveletPoly (k s m : ℕ) : ContDiff ℝ ⊤ (waveletPoly k s m) := by
  unfold waveletPoly
  refine contDiff_const.mul ((contDiff_eval_poly (shiftedVietaLucas ℝ m)).comp ?_)
  exact ((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const

private lemma hasDerivAt_waveletPoly {k M : ℕ} (hk : 1 ≤ k) (s : ℕ) (m : Fin M) (x : ℝ) :
    HasDerivAt (waveletPoly k s m.1)
      (∑ j : Fin M, omBlock k M m j * waveletPoly k s j.1 x) x := by
  let g : ℝ → ℝ := fun y ↦ (2 : ℝ) ^ (k - 1) * y - 2 * (s : ℝ) + 2
  have hg : HasDerivAt g ((2 : ℝ) ^ (k - 1)) x := by
    simpa [g] using
      (((hasDerivAt_id x).const_mul ((2 : ℝ) ^ (k - 1))).sub_const (2 * (s : ℝ))).add_const 2
  have hQ : HasDerivAt (fun u ↦ (shiftedVietaLucas ℝ m.1).eval u)
      ((Polynomial.derivative (shiftedVietaLucas ℝ m.1)).eval (g x)) (g x) :=
    (shiftedVietaLucas ℝ m.1).hasDerivAt (g x)
  have hraw : HasDerivAt (waveletPoly k s m.1)
      ((2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m.1)) *
        ((Polynomial.derivative (shiftedVietaLucas ℝ m.1)).eval (g x) * (2 : ℝ) ^ (k - 1))) x :=
    (hQ.comp x hg).const_mul
      ((2 : ℝ) ^ ((k : ℝ) / 2) * √(1 / (2 * Real.pi * vietaLucasAlpha m.1)))
  refine hraw.congr_deriv ?_
  rw [derivative_shiftedVietaLucas_eq_sum_of_lt m.2, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_finsetSum]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  have hsum_fin :
      ∑ j ∈ (Finset.range M).filter (fun j ↦ j < m.1 ∧ Odd (j + m.1)),
          (Polynomial.C ((m.1 : ℝ) / vietaLucasAlpha j) * shiftedVietaLucas ℝ j).eval (g x) =
        ∑ j : Fin M,
          if j.1 < m.1 ∧ Odd (m.1 + j.1) then
            ((m.1 : ℝ) / vietaLucasAlpha j.1) * (shiftedVietaLucas ℝ j.1).eval (g x)
          else 0 := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm j.1 m.1]
    split_ifs <;> simp
  rw [hsum_fin, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hblk := omBlock_apply k M m j
  rw [hblk]
  split_ifs with hj
  · unfold waveletPoly
    have ham : 0 < vietaLucasAlpha m.1 := vietaLucasAlpha_pos m.1
    have haj : 0 < vietaLucasAlpha j.1 := vietaLucasAlpha_pos j.1
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h2pi_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
    have ham_ne : √(vietaLucasAlpha m.1) ≠ 0 := (Real.sqrt_pos.mpr ham).ne'
    have haj_ne : √(vietaLucasAlpha j.1) ≠ 0 := (Real.sqrt_pos.mpr haj).ne'
    rw [Real.sqrt_div zero_le_one, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul h2pi.le, Real.sqrt_mul h2pi.le, ← h2pow]
    field_simp [h2pi_ne, ham_ne, haj_ne, haj.ne']
    rw [Real.sq_sqrt haj.le]
    dsimp only [g]
    ring
  · ring

private lemma iteratedDeriv_waveletPoly {k M : ℕ} (hk : 1 ≤ k) (r s : ℕ) (m : Fin M) (x : ℝ) :
    iteratedDeriv r (waveletPoly k s m.1) x =
      ∑ j : Fin M, (omBlock k M ^ r) m j * waveletPoly k s j.1 x := by
  induction r generalizing m x with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    have hfun : iteratedDeriv n (waveletPoly k s m.1) =
        fun y ↦ ∑ j : Fin M, (omBlock k M ^ n) m j * waveletPoly k s j.1 y :=
      funext (ih m)
    have hderiv : HasDerivAt (fun y ↦ ∑ j : Fin M, (omBlock k M ^ n) m j * waveletPoly k s j.1 y)
        (∑ j : Fin M, (omBlock k M ^ n) m j *
          ∑ l : Fin M, omBlock k M j l * waveletPoly k s l.1 x) x :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_waveletPoly hk s j x).const_mul ((omBlock k M ^ n) m j)
    rw [iteratedDeriv_succ, hfun, hderiv.deriv]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]

private lemma eventuallyEq_nhds_vietaLucasWavelet_of_mem {k : ℕ} (hk : 1 ≤ k)
    (s : Fin (2 ^ (k - 1))) (m : ℕ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ))
    (hmem : ζ ∈ waveletSupport k (s.1 + 1)) :
    vietaLucasWavelet k (s.1 + 1) m =ᶠ[𝓝 ζ] waveletPoly k (s.1 + 1) m := by
  have hneL : ζ ≠ waveletLeft k (s.1 + 1) := fun heq ↦
    hζ (heq ▸ Finset.mem_coe.mpr (waveletLeft_mem_dyadicBreakpoints k s))
  have hmem' : ζ ∈ Set.Ico (waveletLeft k (s.1 + 1)) (waveletRight k (s.1 + 1)) := by
    rwa [← waveletSupport_def]
  have hIoo : ζ ∈ Set.Ioo (waveletLeft k (s.1 + 1)) (waveletRight k (s.1 + 1)) :=
    ⟨lt_of_le_of_ne hmem'.1 hneL.symm, hmem'.2⟩
  filter_upwards [isOpen_Ioo.mem_nhds hIoo] with x hx
  have hx_supp : x ∈ waveletSupport k (s.1 + 1) := by
    rw [waveletSupport_def]
    exact Set.Ioo_subset_Ico_self hx
  exact vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) m hx_supp

private lemma eventuallyEq_nhds_vietaLucasWavelet_of_notMem {k : ℕ}
    (s : Fin (2 ^ (k - 1))) (m : ℕ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ))
    (hnot : ζ ∉ waveletSupport k (s.1 + 1)) :
    vietaLucasWavelet k (s.1 + 1) m =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
  have hneR : ζ ≠ waveletRight k (s.1 + 1) := fun heq ↦
    hζ (heq ▸ Finset.mem_coe.mpr (waveletRight_mem_dyadicBreakpoints k s))
  have hnot_Icc : ζ ∉ Set.Icc (waveletLeft k (s.1 + 1)) (waveletRight k (s.1 + 1)) := by
    intro hIcc
    rcases lt_or_eq_of_le hIcc.2 with hlt | heq
    · exact hnot (by rw [waveletSupport_def]; exact ⟨hIcc.1, hlt⟩)
    · exact hneR heq
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot_Icc] with x hx
  have hx_not : x ∉ waveletSupport k (s.1 + 1) := by
    rw [waveletSupport_def]
    exact fun hIco ↦ hx (Set.Ico_subset_Icc_self hIco)
  exact vietaLucasWavelet_of_notMem hx_not

private lemma eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_mem {k : ℕ} (hk : 1 ≤ k)
    (s : Fin (2 ^ (k - 1))) (m : ℕ) {ζ : ℝ} (hmem : ζ ∈ waveletSupport k (s.1 + 1)) :
    vietaLucasWavelet k (s.1 + 1) m =ᶠ[𝓝[Set.Ici ζ] ζ] waveletPoly k (s.1 + 1) m := by
  have hmem' : ζ ∈ Set.Ico (waveletLeft k (s.1 + 1)) (waveletRight k (s.1 + 1)) := by
    rwa [← waveletSupport_def]
  have hnhds : Set.Ico ζ (waveletRight k (s.1 + 1)) ∈ 𝓝[Set.Ici ζ] ζ := by
    rw [← Set.Ici_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hmem'.2))
  filter_upwards [hnhds] with x hx
  have hx_supp : x ∈ waveletSupport k (s.1 + 1) := by
    rw [waveletSupport_def]
    exact ⟨hmem'.1.trans hx.1, hx.2⟩
  exact vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) m hx_supp

private lemma eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_notMem {k : ℕ}
    (s : Fin (2 ^ (k - 1))) (m : ℕ) {ζ : ℝ} (hnot : ζ ∉ waveletSupport k (s.1 + 1)) :
    vietaLucasWavelet k (s.1 + 1) m =ᶠ[𝓝[Set.Ici ζ] ζ] fun _ ↦ 0 := by
  let a := waveletLeft k (s.1 + 1)
  let b := waveletRight k (s.1 + 1)
  have hnot' : ζ ∉ Set.Ico a b := by rwa [← waveletSupport_def]
  rcases lt_or_ge ζ a with hlt | hge
  · have hnhds : Set.Ico ζ a ∈ 𝓝[Set.Ici ζ] ζ := by
      rw [← Set.Ici_inter_Iio]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))
    filter_upwards [hnhds] with x hx
    have hx_not : x ∉ waveletSupport k (s.1 + 1) := by
      rw [waveletSupport_def, Set.mem_Ico]
      exact fun h ↦ by linarith [hx.2, h.1]
    exact vietaLucasWavelet_of_notMem hx_not
  · have hge_b : b ≤ ζ := not_lt.mp fun hlt_b ↦ hnot' ⟨hge, hlt_b⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_not : x ∉ waveletSupport k (s.1 + 1) := by
      rw [waveletSupport_def, Set.mem_Ico]
      exact fun h ↦ by linarith [hge_b, Set.mem_Ici.mp hx, h.2]
    exact vietaLucasWavelet_of_notMem hx_not

/-- Two-sided operational matrix derivative identity for `waveletVec k M` at every point
`ζ ∉ dyadicBreakpoints k` when `1 ≤ k`. -/
theorem hasDerivAt_waveletVec_of_notMem_breakpoints {k M : ℕ} (hk : 1 ≤ k)
    (idx : Fin (2 ^ (k - 1) * M)) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    HasDerivAt (fun x ↦ waveletVec k M x idx)
      ((operationalMatrix k M *ᵥ waveletVec k M ζ) idx) ζ := by
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective idx
  simp_rw [waveletVec_waveletIndexEquiv, operationalMatrix_mulVec_waveletVec_waveletIndexEquiv]
  by_cases hmem : ζ ∈ waveletSupport k (s.1 + 1)
  · have hd := (hasDerivAt_waveletPoly hk (s.1 + 1) m ζ).congr_of_eventuallyEq
      (eventuallyEq_nhds_vietaLucasWavelet_of_mem hk s m.1 hζ hmem)
    refine hd.congr_deriv (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) j.1 hmem, waveletPoly]
  · have hd := (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_nhds_vietaLucasWavelet_of_notMem s m.1 hζ hmem)
    refine hd.congr_deriv ?_
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [vietaLucasWavelet_of_notMem hmem, mul_zero]

/-- Pointwise evaluation of `deriv (fun x ↦ waveletVec k M x idx) ζ` via `operationalMatrix k M`
for `1 ≤ k` and `ζ ∉ dyadicBreakpoints k`. -/
theorem deriv_waveletVec_of_notMem_breakpoints {k M : ℕ} (hk : 1 ≤ k)
    (idx : Fin (2 ^ (k - 1) * M)) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    deriv (fun x ↦ waveletVec k M x idx) ζ =
      (operationalMatrix k M *ᵥ waveletVec k M ζ) idx :=
  (hasDerivAt_waveletVec_of_notMem_breakpoints hk idx hζ).deriv

/-- On every open dyadic cell `Set.Ioo (waveletLeft k s) (waveletRight k s)` with `1 ≤ k` and
`1 ≤ s`, `waveletVec k M · idx` has derivative `(operationalMatrix k M *ᵥ waveletVec k M ζ) idx`. -/
theorem hasDerivAt_waveletVec_of_mem_Ioo {k M s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (idx : Fin (2 ^ (k - 1) * M)) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ioo (waveletLeft k s) (waveletRight k s)) :
    HasDerivAt (fun x ↦ waveletVec k M x idx)
      ((operationalMatrix k M *ᵥ waveletVec k M ζ) idx) ζ :=
  hasDerivAt_waveletVec_of_notMem_breakpoints hk idx (notMem_dyadicBreakpoints_of_mem_Ioo hs hζ)

/-- Lebesgue-almost-everywhere operational matrix identity for the derivative of `waveletVec k M`
when `1 ≤ k`. -/
theorem ae_deriv_waveletVec (k M : ℕ) (hk : 1 ≤ k) (idx : Fin (2 ^ (k - 1) * M)) :
    ∀ᵐ ζ ∂MeasureTheory.volume,
      deriv (fun x ↦ waveletVec k M x idx) ζ =
        (operationalMatrix k M *ᵥ waveletVec k M ζ) idx := by
  have hnull : MeasureTheory.volume (dyadicBreakpoints k : Set ℝ) = 0 :=
    (dyadicBreakpoints k).finite_toSet.countable.measure_zero MeasureTheory.volume
  filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hnull] with ζ hζ
  exact deriv_waveletVec_of_notMem_breakpoints hk idx hζ

/-- Almost-everywhere operational matrix derivative identity with respect to the weighted measure
`waveletMeasure k` when `1 ≤ k`. -/
theorem ae_deriv_waveletVec_waveletMeasure (k M : ℕ) (hk : 1 ≤ k)
    (idx : Fin (2 ^ (k - 1) * M)) :
    ∀ᵐ ζ ∂waveletMeasure k,
      deriv (fun x ↦ waveletVec k M x idx) ζ =
        (operationalMatrix k M *ᵥ waveletVec k M ζ) idx := by
  rw [waveletMeasure_def]
  exact MeasureTheory.ae_restrict_of_ae
    ((MeasureTheory.withDensity_absolutelyContinuous MeasureTheory.volume _).ae_le
      (ae_deriv_waveletVec k M hk idx))

/-- Universal right-hand operational matrix derivative identity at every `ζ : ℝ` (including `ζ = 0`
and all dyadic breakpoints) when `1 ≤ k`. -/
theorem hasDerivWithinAt_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k)
    (idx : Fin (2 ^ (k - 1) * M)) (ζ : ℝ) :
    HasDerivWithinAt (fun x ↦ waveletVec k M x idx)
      ((operationalMatrix k M *ᵥ waveletVec k M ζ) idx) (Set.Ici ζ) ζ := by
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective idx
  simp_rw [waveletVec_waveletIndexEquiv, operationalMatrix_mulVec_waveletVec_waveletIndexEquiv]
  by_cases hmem : ζ ∈ waveletSupport k (s.1 + 1)
  · have hval : vietaLucasWavelet k (s.1 + 1) m.1 ζ = waveletPoly k (s.1 + 1) m.1 ζ :=
      vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) m.1 hmem
    have hd := ((hasDerivAt_waveletPoly hk (s.1 + 1) m ζ).hasDerivWithinAt).congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_mem hk s m.1 hmem) hval
    refine hd.congr_deriv (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) j.1 hmem, waveletPoly]
  · have hval : vietaLucasWavelet k (s.1 + 1) m.1 ζ = 0 := vietaLucasWavelet_of_notMem hmem
    have hd := (hasDerivWithinAt_const ζ (Set.Ici ζ) (0 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_notMem s m.1 hmem) hval
    refine hd.congr_deriv ?_
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [vietaLucasWavelet_of_notMem hmem, mul_zero]

/-- Right-hand derivative `derivWithin (fun x ↦ waveletVec k M x idx) (Set.Ici ζ) ζ` at every
`ζ : ℝ` when `1 ≤ k`. -/
theorem derivWithin_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k)
    (idx : Fin (2 ^ (k - 1) * M)) (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec k M x idx) (Set.Ici ζ) ζ =
      (operationalMatrix k M *ᵥ waveletVec k M ζ) idx :=
  (hasDerivWithinAt_waveletVec_Ici hk idx ζ).derivWithin
    (uniqueDiffOn_Ici ζ ζ (Set.mem_Ici.mpr le_rfl))

end FirstOrderOperationalMatrix

/-! ### Part 3: Worked `k = 2, M = 3` Operational Matrix and Wavelet Derivatives -/

section WorkedExampleTwoThree

private lemma four_div_sqrt_two : (2 : ℝ) ^ 2 / √2 = 2 * √2 := by
  have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [h2]
  rw [Real.sq_sqrt (by norm_num)]

private lemma ite_odd_three_eight : (if Odd 3 then (2 : ℝ) ^ 2 * 2 else 0) = 8 := by
  rw [ite_eq_left (by decide)]
  norm_num

/-- Explicit entry formula for the `3 × 3` operational block `omBlock 2 3`: `(1, 0) ↦ 2 * √2`,
`(2, 1) ↦ 8`, and `0` elsewhere. -/
theorem omBlock_two_three_apply (m j : Fin 3) :
    omBlock 2 3 m j =
      if m = 1 ∧ j = 0 then 2 * √2
      else if m = 2 ∧ j = 1 then 8
      else 0 := by
  fin_cases m <;> fin_cases j <;>
    simp [Nat.not_odd_iff_even, four_div_sqrt_two, ite_odd_three_eight]

/-- Explicit entry characterization of the worked `6 × 6` operational matrix
`operationalMatrix 2 3`. -/
theorem operationalMatrix_two_three_apply (i j : Fin (2 ^ (2 - 1) * 3)) :
    operationalMatrix 2 3 i j =
      if (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 3) then 2 * √2
      else if (i = 2 ∧ j = 1) ∨ (i = 5 ∧ j = 4) then 8
      else 0 := by
  rw [operationalMatrix_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Nat.not_odd_iff_even, four_div_sqrt_two, ite_odd_three_eight]

private lemma mulVec_operationalMatrix_two_three (ζ : ℝ) :
    (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) 0 = 0 ∧
    (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) 1 = 2 * √2 * waveletVec 2 3 ζ 0 ∧
    (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) 2 = 8 * waveletVec 2 3 ζ 1 ∧
    (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) 3 = 0 ∧
    (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) 4 = 2 * √2 * waveletVec 2 3 ζ 3 ∧
    (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) 5 = 8 * waveletVec 2 3 ζ 4 := by
  have hexp : ∀ idx : Fin (2 ^ (2 - 1) * 3),
      (operationalMatrix 2 3 *ᵥ waveletVec 2 3 ζ) idx =
        ∑ j : Fin 6, operationalMatrix 2 3 idx j * waveletVec 2 3 ζ j := fun _ ↦ rfl
  simp only [hexp, Fin.sum_univ_six, operationalMatrix_two_three_apply]
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩ <;>
    (simp only [Fin.reduceEq, and_self, and_false, false_and, or_false, false_or, ite_true,
      ite_false, zero_mul, add_zero, zero_add])

/-- Derivative of the first worked wavelet `Υ_1` off `dyadicBreakpoints 2`: `0`. -/
theorem deriv_waveletVec_two_three_zero {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints 2 : Set ℝ)) :
    deriv (fun x ↦ waveletVec 2 3 x 0) ζ = 0 := by
  rw [deriv_waveletVec_of_notMem_breakpoints (by decide) 0 hζ,
    (mulVec_operationalMatrix_two_three ζ).1]

/-- Derivative of the second worked wavelet `Υ_2` off `dyadicBreakpoints 2`: `2 * √2 * Υ_1(ζ)`. -/
theorem deriv_waveletVec_two_three_one {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints 2 : Set ℝ)) :
    deriv (fun x ↦ waveletVec 2 3 x 1) ζ = 2 * √2 * waveletVec 2 3 ζ 0 := by
  rw [deriv_waveletVec_of_notMem_breakpoints (by decide) 1 hζ,
    (mulVec_operationalMatrix_two_three ζ).2.1]

/-- Derivative of the third worked wavelet `Υ_3` off `dyadicBreakpoints 2`: `8 * Υ_2(ζ)`. -/
theorem deriv_waveletVec_two_three_two {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints 2 : Set ℝ)) :
    deriv (fun x ↦ waveletVec 2 3 x 2) ζ = 8 * waveletVec 2 3 ζ 1 := by
  rw [deriv_waveletVec_of_notMem_breakpoints (by decide) 2 hζ,
    (mulVec_operationalMatrix_two_three ζ).2.2.1]

/-- Derivative of the fourth worked wavelet `Υ_4` off `dyadicBreakpoints 2`: `0`. -/
theorem deriv_waveletVec_two_three_three {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints 2 : Set ℝ)) :
    deriv (fun x ↦ waveletVec 2 3 x 3) ζ = 0 := by
  rw [deriv_waveletVec_of_notMem_breakpoints (by decide) 3 hζ,
    (mulVec_operationalMatrix_two_three ζ).2.2.2.1]

/-- Derivative of the fifth worked wavelet `Υ_5` off `dyadicBreakpoints 2`: `2 * √2 * Υ_4(ζ)`. -/
theorem deriv_waveletVec_two_three_four {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints 2 : Set ℝ)) :
    deriv (fun x ↦ waveletVec 2 3 x 4) ζ = 2 * √2 * waveletVec 2 3 ζ 3 := by
  rw [deriv_waveletVec_of_notMem_breakpoints (by decide) 4 hζ,
    (mulVec_operationalMatrix_two_three ζ).2.2.2.2.1]

/-- Derivative of the sixth worked wavelet `Υ_6` off `dyadicBreakpoints 2`: `8 * Υ_5(ζ)`. -/
theorem deriv_waveletVec_two_three_five {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints 2 : Set ℝ)) :
    deriv (fun x ↦ waveletVec 2 3 x 5) ζ = 8 * waveletVec 2 3 ζ 4 := by
  rw [deriv_waveletVec_of_notMem_breakpoints (by decide) 5 hζ,
    (mulVec_operationalMatrix_two_three ζ).2.2.2.2.2]

/-- Right-hand derivative of `Υ_1` on `Set.Ici ζ` at every `ζ : ℝ`: `0`. -/
theorem derivWithin_waveletVec_two_three_zero_Ici (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec 2 3 x 0) (Set.Ici ζ) ζ = 0 := by
  rw [derivWithin_waveletVec_Ici (by decide) 0 ζ, (mulVec_operationalMatrix_two_three ζ).1]

/-- Right-hand derivative of `Υ_2` on `Set.Ici ζ` at every `ζ : ℝ`: `2 * √2 * Υ_1(ζ)`. -/
theorem derivWithin_waveletVec_two_three_one_Ici (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec 2 3 x 1) (Set.Ici ζ) ζ = 2 * √2 * waveletVec 2 3 ζ 0 := by
  rw [derivWithin_waveletVec_Ici (by decide) 1 ζ, (mulVec_operationalMatrix_two_three ζ).2.1]

/-- Right-hand derivative of `Υ_3` on `Set.Ici ζ` at every `ζ : ℝ`: `8 * Υ_2(ζ)`. -/
theorem derivWithin_waveletVec_two_three_two_Ici (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec 2 3 x 2) (Set.Ici ζ) ζ = 8 * waveletVec 2 3 ζ 1 := by
  rw [derivWithin_waveletVec_Ici (by decide) 2 ζ, (mulVec_operationalMatrix_two_three ζ).2.2.1]

/-- Right-hand derivative of `Υ_4` on `Set.Ici ζ` at every `ζ : ℝ`: `0`. -/
theorem derivWithin_waveletVec_two_three_three_Ici (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec 2 3 x 3) (Set.Ici ζ) ζ = 0 := by
  rw [derivWithin_waveletVec_Ici (by decide) 3 ζ, (mulVec_operationalMatrix_two_three ζ).2.2.2.1]

/-- Right-hand derivative of `Υ_5` on `Set.Ici ζ` at every `ζ : ℝ`: `2 * √2 * Υ_4(ζ)`. -/
theorem derivWithin_waveletVec_two_three_four_Ici (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec 2 3 x 4) (Set.Ici ζ) ζ = 2 * √2 * waveletVec 2 3 ζ 3 := by
  rw [derivWithin_waveletVec_Ici (by decide) 4 ζ,
    (mulVec_operationalMatrix_two_three ζ).2.2.2.2.1]

/-- Right-hand derivative of `Υ_6` on `Set.Ici ζ` at every `ζ : ℝ`: `8 * Υ_5(ζ)`. -/
theorem derivWithin_waveletVec_two_three_five_Ici (ζ : ℝ) :
    derivWithin (fun x ↦ waveletVec 2 3 x 5) (Set.Ici ζ) ζ = 8 * waveletVec 2 3 ζ 4 := by
  rw [derivWithin_waveletVec_Ici (by decide) 5 ζ,
    (mulVec_operationalMatrix_two_three ζ).2.2.2.2.2]

end WorkedExampleTwoThree

/-! ### Part 4: Higher-Order Operational Matrix, Wavelet Series, and Polynomial Exactness -/

section HigherOrderAndSeries

private lemma contDiffAt_waveletVec_of_notMem_breakpoints {k M : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (idx : Fin (2 ^ (k - 1) * M)) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    ContDiffAt ℝ n (fun x ↦ waveletVec k M x idx) ζ := by
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective idx
  simp_rw [waveletVec_waveletIndexEquiv]
  by_cases hmem : ζ ∈ waveletSupport k (s.1 + 1)
  · exact ((contDiff_waveletPoly k (s.1 + 1) m.1).contDiffAt.of_le
      (by exact_mod_cast le_top)).congr_of_eventuallyEq
      (eventuallyEq_nhds_vietaLucasWavelet_of_mem hk s m.1 hζ hmem)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_nhds_vietaLucasWavelet_of_notMem s m.1 hζ hmem)

private lemma contDiffWithinAt_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (idx : Fin (2 ^ (k - 1) * M)) (ζ : ℝ) :
    ContDiffWithinAt ℝ n (fun x ↦ waveletVec k M x idx) (Set.Ici ζ) ζ := by
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective idx
  simp_rw [waveletVec_waveletIndexEquiv]
  by_cases hmem : ζ ∈ waveletSupport k (s.1 + 1)
  · exact (((contDiff_waveletPoly k (s.1 + 1) m.1).contDiffAt.of_le
      (by exact_mod_cast le_top)).contDiffWithinAt).congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_mem hk s m.1 hmem)
      (vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) m.1 hmem)
  · exact contDiffWithinAt_const.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_notMem s m.1 hmem)
      (vietaLucasWavelet_of_notMem (m := m.1) hmem)

/-- `r`-th order operational matrix identity for `waveletVec k M` at every point
`ζ ∉ dyadicBreakpoints k` when `1 ≤ k`:
`iteratedDeriv r (fun x ↦ waveletVec k M x idx) ζ =
  ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) idx`. -/
theorem iteratedDeriv_waveletVec_of_notMem_breakpoints {k M : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (idx : Fin (2 ^ (k - 1) * M)) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    iteratedDeriv r (fun x ↦ waveletVec k M x idx) ζ =
      ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) idx := by
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective idx
  simp_rw [waveletVec_waveletIndexEquiv,
    operationalMatrix_pow_mulVec_waveletVec_waveletIndexEquiv]
  by_cases hmem : ζ ∈ waveletSupport k (s.1 + 1)
  · rw [(eventuallyEq_nhds_vietaLucasWavelet_of_mem hk s m.1 hζ hmem).iteratedDeriv_eq r,
      iteratedDeriv_waveletPoly hk r (s.1 + 1) m ζ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) j.1 hmem, waveletPoly]
  · rw [(eventuallyEq_nhds_vietaLucasWavelet_of_notMem s m.1 hζ hmem).iteratedDeriv_eq r,
      iteratedDeriv_fun_const_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [vietaLucasWavelet_of_notMem hmem, mul_zero]

/-- Universal right-hand `r`-th order operational matrix identity on `Set.Ici ζ` at every `ζ : ℝ`
(including `ζ = 0` and all dyadic breakpoints) when `1 ≤ k`. -/
theorem iteratedDerivWithin_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (idx : Fin (2 ^ (k - 1) * M)) (ζ : ℝ) :
    iteratedDerivWithin r (fun x ↦ waveletVec k M x idx) (Set.Ici ζ) ζ =
      ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) idx := by
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective idx
  simp_rw [waveletVec_waveletIndexEquiv,
    operationalMatrix_pow_mulVec_waveletVec_waveletIndexEquiv]
  by_cases hmem : ζ ∈ waveletSupport k (s.1 + 1)
  · have hval : vietaLucasWavelet k (s.1 + 1) m.1 ζ = waveletPoly k (s.1 + 1) m.1 ζ :=
      vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) m.1 hmem
    rw [(eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_mem hk s m.1 hmem).iteratedDerivWithin_eq
        hval,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici ζ)
        ((contDiff_waveletPoly k (s.1 + 1) m.1).contDiffAt.of_le (by exact_mod_cast le_top))
        (Set.mem_Ici.mpr le_rfl),
      iteratedDeriv_waveletPoly hk r (s.1 + 1) m ζ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vietaLucasWavelet_eq_shifted_pow hk (s.1 + 1) j.1 hmem, waveletPoly]
  · have hval : vietaLucasWavelet k (s.1 + 1) m.1 ζ = 0 := vietaLucasWavelet_of_notMem hmem
    rw [(eventuallyEq_nhdsWithin_Ici_vietaLucasWavelet_of_notMem s m.1 hmem).iteratedDerivWithin_eq
        hval,
      iteratedDerivWithin_fun_const_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [vietaLucasWavelet_of_notMem hmem, mul_zero]

/-- First derivative of a truncated Vieta-Lucas wavelet expansion `dotProduct Λ (waveletVec k M ·)`
at any `ζ ∉ dyadicBreakpoints k` when `1 ≤ k`. -/
theorem hasDerivAt_dotProduct_waveletVec {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    HasDerivAt (fun x ↦ dotProduct Λ (waveletVec k M x))
      (dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ)) ζ := by
  simp_rw [dotProduct]
  exact HasDerivAt.fun_sum fun idx _ ↦
    (hasDerivAt_waveletVec_of_notMem_breakpoints hk idx hζ).const_mul (Λ idx)

/-- Row-vector form of `hasDerivAt_dotProduct_waveletVec` expressing the derivative as
`dotProduct (Λ ᵥ* operationalMatrix k M) (waveletVec k M ζ)`. -/
theorem hasDerivAt_dotProduct_waveletVec_vecMul {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    HasDerivAt (fun x ↦ dotProduct Λ (waveletVec k M x))
      (dotProduct (Λ ᵥ* operationalMatrix k M) (waveletVec k M ζ)) ζ := by
  rw [← Matrix.dotProduct_mulVec]
  exact hasDerivAt_dotProduct_waveletVec hk Λ hζ

/-- Pointwise evaluation of `deriv (fun x ↦ dotProduct Λ (waveletVec k M x)) ζ` off
`dyadicBreakpoints k` when `1 ≤ k`. -/
theorem deriv_dotProduct_waveletVec {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    deriv (fun x ↦ dotProduct Λ (waveletVec k M x)) ζ =
      dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) :=
  (hasDerivAt_dotProduct_waveletVec hk Λ hζ).deriv

/-- `r`-th iterated derivative of `dotProduct Λ (waveletVec k M ·)` at any
`ζ ∉ dyadicBreakpoints k` when `1 ≤ k`. -/
theorem iteratedDeriv_dotProduct_waveletVec {k M : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) {ζ : ℝ} (hζ : ζ ∉ (dyadicBreakpoints k : Set ℝ)) :
    iteratedDeriv r (fun x ↦ dotProduct Λ (waveletVec k M x)) ζ =
      dotProduct Λ ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) := by
  simp_rw [dotProduct]
  rw [iteratedDeriv_fun_sum fun idx _ ↦
    contDiffAt_const.mul (contDiffAt_waveletVec_of_notMem_breakpoints hk r idx hζ)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_waveletVec_of_notMem_breakpoints hk r idx hζ]

/-- Universal right-hand derivative of `dotProduct Λ (waveletVec k M ·)` on `Set.Ici ζ` at every
`ζ : ℝ` when `1 ≤ k`. -/
theorem hasDerivWithinAt_dotProduct_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    HasDerivWithinAt (fun x ↦ dotProduct Λ (waveletVec k M x))
      (dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ)) (Set.Ici ζ) ζ := by
  simp_rw [dotProduct]
  exact HasDerivWithinAt.fun_sum fun idx _ ↦
    (hasDerivWithinAt_waveletVec_Ici hk idx ζ).const_mul (Λ idx)

/-- Evaluation of `derivWithin (fun x ↦ dotProduct Λ (waveletVec k M x)) (Set.Ici ζ) ζ` at every
`ζ : ℝ` when `1 ≤ k`. -/
theorem derivWithin_dotProduct_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    derivWithin (fun x ↦ dotProduct Λ (waveletVec k M x)) (Set.Ici ζ) ζ =
      dotProduct Λ (operationalMatrix k M *ᵥ waveletVec k M ζ) :=
  (hasDerivWithinAt_dotProduct_waveletVec_Ici hk Λ ζ).derivWithin
    (uniqueDiffOn_Ici ζ ζ (Set.mem_Ici.mpr le_rfl))

/-- Universal right-hand `r`-th iterated derivative of `dotProduct Λ (waveletVec k M ·)` on
`Set.Ici ζ` at every `ζ : ℝ` when `1 ≤ k`. -/
theorem iteratedDerivWithin_dotProduct_waveletVec_Ici {k M : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (Λ : Fin (2 ^ (k - 1) * M) → ℝ) (ζ : ℝ) :
    iteratedDerivWithin r (fun x ↦ dotProduct Λ (waveletVec k M x)) (Set.Ici ζ) ζ =
      dotProduct Λ ((operationalMatrix k M ^ r) *ᵥ waveletVec k M ζ) := by
  simp_rw [dotProduct]
  rw [iteratedDerivWithin_fun_sum (Set.mem_Ici.mpr le_rfl) (uniqueDiffOn_Ici ζ) fun idx _ ↦
    contDiffWithinAt_const.mul (contDiffWithinAt_waveletVec_Ici hk r idx ζ)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_waveletVec_Ici hk r idx ζ]

end HigherOrderAndSeries

/-! ### Part 5: Coefficient Reproduction and Polynomial Exactness at `k = 1` -/

section PolynomialExactness

open MeasureTheory

/-- Orthonormal coefficient recovery: if `Y` agrees on `[0, 2)` with a wavelet linear combination
`dotProduct Λ (waveletVec k M ·)` for `1 ≤ k`, then `waveletCoeffVec k M Y = Λ`. -/
theorem waveletCoeffVec_of_eqOn_dotProduct {k M : ℕ} (hk : 1 ≤ k) {Y : ℝ → ℝ}
    {Λ : Fin (2 ^ (k - 1) * M) → ℝ}
    (hY : ∀ ζ ∈ Set.Ico (0 : ℝ) 2, Y ζ = dotProduct Λ (waveletVec k M ζ)) :
    waveletCoeffVec k M Y = Λ := by
  ext i
  obtain ⟨⟨s, m⟩, rfl⟩ := (waveletIndexEquiv k M).surjective i
  have hs1 : 1 ≤ s.1 + 1 := Nat.le_add_left 1 s.1
  have hs2 : s.1 + 1 ≤ 2 ^ (k - 1) := s.2
  rw [waveletCoeffVec_waveletIndexEquiv, waveletCoeff_eq_integral_waveletMeasure hk hs1 hs2 Y]
  have hfun : (fun ζ ↦ Y ζ * vietaLucasWavelet k (s.1 + 1) m.1 ζ) =
      fun ζ ↦ ∑ j : Fin (2 ^ (k - 1) * M),
        Λ j * (waveletVec k M ζ j * waveletVec k M ζ (waveletIndexEquiv k M (s, m))) := by
    ext ζ
    rw [waveletVec_waveletIndexEquiv]
    by_cases hζ : ζ ∈ Set.Ico (0 : ℝ) 2
    · rw [hY ζ hζ, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    · have hnot : ζ ∉ waveletSupport k (s.1 + 1) :=
        fun hmem ↦ hζ (waveletSupport_subset_Ico hk hs1 hs2 hmem)
      rw [vietaLucasWavelet_of_notMem hnot, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_zero, mul_zero]
  rw [hfun, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_waveletVec_mul_waveletMeasure hk]
    simp
  · intro j _
    obtain ⟨⟨s', m'⟩, rfl⟩ := (waveletIndexEquiv k M).surjective j
    simp_rw [waveletVec_waveletIndexEquiv]
    exact (integrable_mul_vietaLucasWavelet_of_memLp
      (memLp_vietaLucasWavelet k (s'.1 + 1) m'.1)).const_mul (Λ _)

private lemma waveletSupport_one_one : waveletSupport 1 1 = Set.Ico (0 : ℝ) 2 := by
  have hR : waveletRight 1 1 = 2 := waveletRight_two_pow (by decide : 1 ≤ 1)
  rw [waveletSupport_def, waveletLeft_one, hR]

private lemma natDegree_C_mul_X_add_C_le_one (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le

private lemma eval_shiftedVietaLucas_eq_mul_waveletVec_one {M : ℕ} (m : Fin M) {ζ : ℝ}
    (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    (shiftedVietaLucas ℝ m.1).eval ζ =
      (√(2 * Real.pi * vietaLucasAlpha m.1) / (2 : ℝ) ^ ((1 : ℝ) / 2)) *
        waveletVec 1 M ζ (waveletIndexEquiv 1 M (⟨0, by decide⟩, m)) := by
  have hmem : ζ ∈ waveletSupport 1 1 := by rwa [waveletSupport_one_one]
  rw [waveletVec_waveletIndexEquiv, zero_add,
    vietaLucasWavelet_eq_shifted_pow (by decide : 1 ≤ 1) 1 m.1 hmem]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, mul_one, sub_add_cancel]
  have h2_ne : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
  have ha_pos : 0 < 2 * Real.pi * vietaLucasAlpha m.1 :=
    mul_pos (by positivity) (vietaLucasAlpha_pos m.1)
  have hsq_ne : √(2 * Real.pi * vietaLucasAlpha m.1) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [h2_ne, hsq_ne]

private lemma exists_dotProduct_of_finset_sum {M : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ ζ ∈ Set.Ico (0 : ℝ) 2, f i ζ = dotProduct Λ (waveletVec 1 M ζ)) :
    ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ ζ ∈ Set.Ico (0 : ℝ) 2, (∑ i ∈ s, f i ζ) = dotProduct Λ (waveletVec 1 M ζ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun ζ _ ↦ by simp⟩
  | insert a t hat ih =>
    obtain ⟨Λa, hΛa⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨Λt, hΛt⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Λa + Λt, fun ζ hζ ↦ ?_⟩
    rw [Finset.sum_insert hat, hΛa ζ hζ, hΛt ζ hζ, add_dotProduct]

/-- Every polynomial `P : ℝ[X]` of degree `< M` (including `P = 0` for any `M : ℕ`) is reproduced
identically on `[0, 2)` by its `k = 1` Vieta-Lucas wavelet projection
`dotProduct (waveletCoeffVec 1 M (fun x ↦ P.eval x)) (waveletVec 1 M ζ)`. -/
theorem eval_eq_dotProduct_waveletCoeffVec_of_natDegree_lt {M : ℕ} {P : ℝ[X]}
    (hP : P ≠ 0 → P.natDegree < M) {ζ : ℝ} (hζ : ζ ∈ Set.Ico (0 : ℝ) 2) :
    P.eval ζ = dotProduct (waveletCoeffVec 1 M (fun x ↦ P.eval x)) (waveletVec 1 M ζ) := by
  suffices hex : ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ x ∈ Set.Ico (0 : ℝ) 2, P.eval x = dotProduct Λ (waveletVec 1 M x) by
    obtain ⟨Λ, hΛ⟩ := hex
    rw [waveletCoeffVec_of_eqOn_dotProduct (by decide : 1 ≤ 1) hΛ]
    exact hΛ ζ hζ
  by_cases hP0 : P = 0
  · subst hP0
    exact ⟨0, fun x _ ↦ by simp⟩
  have hdegP : P.natDegree < M := hP hP0
  let Q : ℝ[X] := P.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1)
  have hQ_eval : ∀ x : ℝ, P.eval x = Q.eval (2 * x - 2) := fun x ↦ by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    congr 1
    ring
  have hlin_deg : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X + 1).natDegree ≤ 1 := by
    rw [← map_one Polynomial.C]
    exact natDegree_C_mul_X_add_C_le_one (1 / 2) 1
  have hQ_deg : Q.natDegree < M :=
    lt_of_le_of_lt ((Polynomial.natDegree_comp_le).trans
      ((Nat.mul_le_mul_left _ hlin_deg).trans (by omega))) hdegP
  have hQ_sum : ∀ x : ℝ, Q.eval (2 * x - 2) =
      ∑ n ∈ Finset.range M, Q.coeff n * (2 * x - 2) ^ n := fun x ↦
    Polynomial.eval_eq_sum_range' hQ_deg (2 * x - 2)
  have hbasis : ∀ m : Fin M, ∀ c : ℝ, ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ x ∈ Set.Ico (0 : ℝ) 2, c * (shiftedVietaLucas ℝ m.1).eval x =
        dotProduct Λ (waveletVec 1 M x) := by
    intro m c
    let idx0 := waveletIndexEquiv 1 M (⟨0, by decide⟩, m)
    let coeff := c * (√(2 * Real.pi * vietaLucasAlpha m.1) / (2 : ℝ) ^ ((1 : ℝ) / 2))
    refine ⟨fun i ↦ if i = idx0 then coeff else 0, fun x hx ↦ ?_⟩
    rw [eval_shiftedVietaLucas_eq_mul_waveletVec_one m hx, dotProduct, Finset.sum_eq_single idx0]
    · simp only [ite_true]
      dsimp only [coeff, idx0]
      ring
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact absurd (Finset.mem_univ idx0) hmem
  have hmonom : ∀ n ∈ Finset.range M, ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ x ∈ Set.Ico (0 : ℝ) 2, Q.coeff n * (2 * x - 2) ^ n =
        dotProduct Λ (waveletVec 1 M x) := by
    intro n hn
    have hn_lt : n < M := Finset.mem_range.mp hn
    obtain ⟨Λn, hΛn⟩ := exists_dotProduct_of_finset_sum (M := M) (Finset.range (n / 2 + 1))
      (fun j x ↦ Q.coeff n * ((if Even n ∧ j = n / 2 then (1 / 2 : ℝ) else 1) *
        (n.choose j : ℝ)) * (shiftedVietaLucas ℝ (n - 2 * j)).eval x)
      (fun j hj ↦ by
        have hj_lt : j < n / 2 + 1 := Finset.mem_range.mp hj
        exact hbasis ⟨n - 2 * j, by omega⟩ _)
    refine ⟨Λn, fun x hx ↦ ?_⟩
    rw [← hΛn x hx, pow_eq_sum_eval_C n (2 * x - 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n / 2 + 1 := Finset.mem_range.mp hj
    have hcast : (n : ℤ) - 2 * (j : ℤ) = ((n - 2 * j : ℕ) : ℤ) := by omega
    rw [hcast, ← eval_shiftedVietaLucas (n - 2 * j) x]
    ring
  obtain ⟨Λ, hΛ⟩ := exists_dotProduct_of_finset_sum (M := M) (Finset.range M)
    (fun n x ↦ Q.coeff n * (2 * x - 2) ^ n) hmonom
  exact ⟨Λ, fun x hx ↦ by rw [hQ_eval x, hQ_sum x, hΛ x hx]⟩

/-- Existence of an exact `k = 1` Vieta-Lucas wavelet expansion on `[0, 2)` for every polynomial
`P : ℝ[X]` satisfying `P ≠ 0 → P.natDegree < M`. -/
theorem exists_waveletExpansion_of_natDegree_lt {M : ℕ} {P : ℝ[X]}
    (hP : P ≠ 0 → P.natDegree < M) :
    ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ ζ ∈ Set.Ico (0 : ℝ) 2, P.eval ζ = dotProduct Λ (waveletVec 1 M ζ) :=
  ⟨waveletCoeffVec 1 M (fun x ↦ P.eval x),
    fun _ hζ ↦ eval_eq_dotProduct_waveletCoeffVec_of_natDegree_lt hP hζ⟩

/-- Sharpness of the degree bound `P.natDegree < M` in `exists_waveletExpansion_of_natDegree_lt`:
the degree-`M` monomial `X ^ M` admits no exact `k = 1` Vieta-Lucas wavelet expansion of order `M`
on `[0, 2)`. -/
theorem not_exists_waveletExpansion_X_pow (M : ℕ) :
    ¬ ∃ Λ : Fin (2 ^ (1 - 1) * M) → ℝ,
      ∀ ζ ∈ Set.Ico (0 : ℝ) 2, ((Polynomial.X : ℝ[X]) ^ M).eval ζ =
        dotProduct Λ (waveletVec 1 M ζ) := by
  rintro ⟨Λ, hΛ⟩
  let R : ℝ[X] := ∑ idx : Fin (2 ^ (1 - 1) * M),
    Polynomial.C (Λ idx * (2 : ℝ) ^ ((1 : ℝ) / 2) *
      √(1 / (2 * Real.pi * vietaLucasAlpha (idx.1 % M)))) *
      shiftedVietaLucas ℝ (idx.1 % M)
  have hR_eval : ∀ ζ ∈ Set.Ico (0 : ℝ) 2,
      ((Polynomial.X : ℝ[X]) ^ M).eval ζ = R.eval ζ := by
    intro ζ hζ
    rw [hΛ ζ hζ, dotProduct]
    dsimp only [R]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 idx
    have hdiv : idx.1 / M = 0 := Nat.div_eq_of_lt (by simpa using idx.2)
    have hmem : ζ ∈ waveletSupport 1 1 := by rwa [waveletSupport_one_one]
    rw [waveletVec_def, hdiv, zero_add,
      vietaLucasWavelet_eq_shifted_pow (by decide : 1 ≤ 1) 1 (idx.1 % M) hmem]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, mul_one, sub_add_cancel,
      Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hinf : (Set.Ico (0 : ℝ) 2).Infinite := Set.Ico_infinite (by norm_num : (0 : ℝ) < 2)
  have heq : (Polynomial.X : ℝ[X]) ^ M = R :=
    Polynomial.eq_of_infinite_eval_eq ((Polynomial.X : ℝ[X]) ^ M) R
      (hinf.mono fun ζ hζ ↦ hR_eval ζ hζ)
  by_cases hM0 : M = 0
  · subst hM0
    have hR0 : R = 0 := by simp [R]
    rw [pow_zero, hR0] at heq
    exact one_ne_zero heq
  · have hdeg_shifted : ∀ n : ℕ, (shiftedVietaLucas ℝ n).natDegree ≤ n := fun n ↦ by
      rw [shiftedVietaLucas_def]
      have h2 : (2 * Polynomial.X - 2 : ℝ[X]).natDegree ≤ 1 := by
        have heq_lin : (2 * Polynomial.X - 2 : ℝ[X]) =
            Polynomial.C 2 * Polynomial.X + Polynomial.C (-2) := by
          simp [← Polynomial.C_ofNat, sub_eq_add_neg]
        rw [heq_lin]
        exact natDegree_C_mul_X_add_C_le_one 2 (-2)
      refine (Polynomial.natDegree_comp_le).trans ?_
      rw [natDegree_C]
      exact (Nat.mul_le_mul_left n h2).trans (by omega)
    have hR_deg : R.natDegree < M := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hM0, fun idx _ ↦ ?_⟩
      exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans
        (hdeg_shifted (idx.1 % M))) (Nat.mod_lt _ (Nat.pos_of_ne_zero hM0))
    have hXM_deg : ((Polynomial.X : ℝ[X]) ^ M).natDegree = M := Polynomial.natDegree_X_pow M
    rw [heq] at hXM_deg
    omega

end PolynomialExactness

end Papers.arxiv_2306_16876
