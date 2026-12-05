module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngkyu Lee, Jongho Park, Chang-Ock Lee,
   "Balanced Group Convolution: An Improved Group Convolution Based on Approximability
   Estimates", arXiv:2310.12461 (v1), https://arxiv.org/abs/2310.12461v1, DOI:
   https://doi.org/10.1007/s10044-025-01542-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Computational Cost and Parameter Counts of Group Convolution Variants

Formalizes the scalar operation count (`\eqref{cost}`) and parameter-count formulas from
Section 3.3 (`\cref{Sec:cost}`) and Section 4 (`\cref{tab:existing}`) of Lee, Park, and Lee
(`arXiv:2310.12461v1`).

## Main declarations

- `stdConvParams`, `groupConvParams`, `balancedGroupConvParams`: parameter counts of standard,
  group, and balanced group convolutions (`Kmn`, `Kmn/N`, `2Kmn/N`).
- `stdConvOps`, `groupConvOps`, `balancedGroupConvOps`: scalar arithmetic operation counts
  (`KDmn`, `KDmn/N`, `2KDmn/N + Dn`, `\eqref{cost}`).
- `balancedGroupConvOps_eq`: exact identity `2 N m_N n_N K D + n D = 2 K D m n / N + D n`.

## Source correspondence

- `elsarticle-template-harv.tex` (`\label{Sec:cost}`,
  `\eqref{cost}`).
-/

namespace Papers.arxiv_2310_12461

public section

/-- Number of parameters `K * m * n` in a standard convolutional layer operating on `n` channels
and producing `m` channels with `K` parameters per single-channel filter (`\cref{tab:existing}`). -/
def stdConvParams (m n K : ℕ) : ℕ :=
  K * m * n

/-- Number of parameters `N * m_N * n_N * K` in a group convolutional layer with `N` groups of
`n_N` input channels and `m_N` output channels (`\cref{tab:existing}`). -/
def groupConvParams (N mN nN K : ℕ) : ℕ :=
  N * mN * nN * K

/-- Number of parameters `2 * N * m_N * n_N * K` in a balanced group convolutional layer with `N`
groups (`\cref{Sec:Main}.1`, `\cref{tab:existing}`). -/
def balancedGroupConvParams (N mN nN K : ℕ) : ℕ :=
  2 * N * mN * nN * K

/-- Scalar arithmetic operations `K * D * m * n` in a single evaluation of a standard
convolutional layer on spatial channel size `D` (`\cref{Sec:cost}`). -/
def stdConvOps (m n K D : ℕ) : ℕ :=
  K * D * m * n

/-- Scalar arithmetic operations `N * m_N * n_N * K * D` in a single evaluation of a group
convolutional layer on spatial channel size `D` (`\cref{Sec:cost}`). -/
def groupConvOps (N mN nN K D : ℕ) : ℕ :=
  N * mN * nN * K * D

/-- Scalar arithmetic operations `2 * N * m_N * n_N * K * D + (N * n_N) * D` in a single
evaluation of a balanced group convolutional layer (`\eqref{cost}`): `2N` group convolution blocks
plus computing the intergroup mean `\bar{\mathbf{x}}`. -/
def balancedGroupConvOps (N mN nN K D : ℕ) : ℕ :=
  2 * N * mN * nN * K * D + (N * nN) * D

/-- `N` times the parameter count of group convolution equals the parameter count of standard
convolution (`m = N * m_N`, `n = N * n_N`). -/
theorem groupConvParams_mul_groups (N mN nN K : ℕ) :
    N * groupConvParams N mN nN K = stdConvParams (N * mN) (N * nN) K := by
  unfold groupConvParams stdConvParams
  ring

/-- `N` times the parameter count of BGC equals twice the parameter count of standard
convolution (`\cref{Sec:Main}.1`). -/
theorem balancedGroupConvParams_mul_groups (N mN nN K : ℕ) :
    N * balancedGroupConvParams N mN nN K = 2 * stdConvParams (N * mN) (N * nN) K := by
  unfold balancedGroupConvParams stdConvParams
  ring

/-- BGC has exactly twice as many parameters as standard group convolution. -/
theorem balancedGroupConvParams_eq_two_mul_groupConvParams (N mN nN K : ℕ) :
    balancedGroupConvParams N mN nN K = 2 * groupConvParams N mN nN K := by
  unfold balancedGroupConvParams groupConvParams
  ring

/-- Scalar operation count identity for group convolution (`\cref{Sec:cost}`):
`(groupConvOps N mN nN K D : ℝ) = K * D * (N * mN) * (N * nN) / N` for `N ≠ 0`. -/
theorem groupConvOps_eq (N mN nN K D : ℕ) (hN : (N : ℝ) ≠ 0) :
    (groupConvOps N mN nN K D : ℝ) =
      (K : ℝ) * (D : ℝ) * ((N * mN : ℕ) : ℝ) * ((N * nN : ℕ) : ℝ) / (N : ℝ) := by
  unfold groupConvOps
  push_cast
  field_simp [hN]

/-- Scalar operation count identity for balanced group convolution (`\eqref{cost}`):
`2 N m_N n_N K D + n D = 2 K D m n / N + D n` where `m = N * m_N` and `n = N * n_N`. -/
theorem balancedGroupConvOps_eq (N mN nN K D : ℕ) (hN : (N : ℝ) ≠ 0) :
    (balancedGroupConvOps N mN nN K D : ℝ) =
      2 * (K : ℝ) * (D : ℝ) * ((N * mN : ℕ) : ℝ) * ((N * nN : ℕ) : ℝ) / (N : ℝ) +
        (D : ℝ) * ((N * nN : ℕ) : ℝ) := by
  unfold balancedGroupConvOps
  push_cast
  field_simp [hN]

/-- Comparison of BGC and group convolution operation counts (`\cref{Sec:cost}`):
`balancedGroupConvOps N mN nN K D = 2 * groupConvOps N mN nN K D + D * (N * nN)`. -/
theorem balancedGroupConvOps_eq_two_mul_groupConvOps_add (N mN nN K D : ℕ) :
    balancedGroupConvOps N mN nN K D =
      2 * groupConvOps N mN nN K D + D * (N * nN) := by
  unfold balancedGroupConvOps groupConvOps
  ring

end

end Papers.arxiv_2310_12461
