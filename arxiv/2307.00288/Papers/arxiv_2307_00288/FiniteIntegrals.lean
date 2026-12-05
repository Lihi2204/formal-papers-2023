module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_00288.FiniteLattices

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite Inverse-Spectral Rank, First Integrals, and Finite Miura Transformations

Finite inverse-spectral Hankel rank and determinant properties, finite-rank coefficients (FRC)
and first integrals of the finite Bogoyavlensky lattices, characteristic-polynomial
identifications for $L1_N$ and $L2_N$, and direct and inverse finite Miura-like transformations
(`arXiv:2307.00288`, Section 4).

## Main declarations

- **Finite Inverse-Spectral Rank and Determinants**: `hankelDet_momentSeqL1Fin_ne_zero`,
  `rank_leadingSubmatrix_hankelMatrix_momentSeqL1Fin`, `hasFiniteHankelRank_momentSeqL1Fin`,
  `hasFiniteHankelRank_momentSeqL1Fin_iff_rowSpan`,
  `hasFiniteHankelRank_momentSeqL1Fin_iff_rank_le`, `hankelDet_momentSeqL2Fin_ne_zero`,
  `rank_leadingSubmatrix_hankelMatrix_momentSeqL2Fin`, `hasFiniteHankelRank_momentSeqL2Fin`,
  `hasFiniteHankelRank_momentSeqL2Fin_iff_rank_le`.
- **Finite-Rank Coefficients and First Integrals (Theorem 4)**: `frcC`, `frcDAt`, `frcD`,
  `frcCTilde`, `frcDTildeAt`, `frcDTilde`, `eq_frcC_of_recurrence`, `hankelEntry_eq_sum_frcC`,
  `momentL1Fin_eq_sum_frcC`, `eq_frcDAt_of_recurrence`, `hankelEntry_eq_sum_frcDAt`,
  `momentL1Fin_eq_sum_frcDAt`, `momentL1Fin_eq_sum_frcD`, `eq_frcCTilde_of_recurrence`,
  `hankelEntry_eq_sum_frcCTilde`, `momentL2Fin_eq_sum_frcCTilde`, `eq_frcDTildeAt_of_recurrence`,
  `hankelEntry_eq_sum_frcDTildeAt`, `momentL2Fin_eq_sum_frcDTildeAt`,
  `momentL2Fin_eq_sum_frcDTilde`, `theorem4_frcC_hasDerivWithinAt_zero`, `theorem4_frcC_const`,
  `theorem4_frcDAt_hasDerivWithinAt_zero`, `theorem4_frcDAt_const`,
  `theorem4_frcD_hasDerivWithinAt_zero`, `theorem4_frcD_const`,
  `theorem4_frcCTilde_hasDerivWithinAt_zero`, `theorem4_frcCTilde_const`.
- **Characteristic-Polynomial Identification**: `proposition_frcC_eq_neg_charpoly_coeff`,
  `proposition_frcCTilde_eq_neg_charpoly_coeff`.
- **Finite Direct and Inverse Miura Transformations**: `miuraForwardFin`,
  `isSumbFinSol_miuraForwardFin`, `miuraInverseFin`, `miuraInverseFin_of_lt`,
  `miuraInverseFin_of_ge`, `miuraInverseFin_zero_of_lt`, `miuraInverseFin_ne_zero`,
  `miuraForwardFin_miuraInverseFin`, `isProbFinSol_miuraInverseFin`,
  `charpoly_matL1Fin_eq_matL2Fin`, `finite_miura_moment_eq`,
  `finite_miura_converse_moment_eq`, `frcCTilde_eq_frcC_miura`.

## Source correspondence

Corresponds to `main.tex` (`lines 973–1228`):
- Condition `(ii_N)` and `\eqref{delfin}`–`\eqref{allk2}` (`lines 973–1010`):
  `hankelDet_momentSeqL1Fin_ne_zero`, `rank_leadingSubmatrix_hankelMatrix_momentSeqL1Fin`,
  `hasFiniteHankelRank_momentSeqL1Fin`, `hasFiniteHankelRank_momentSeqL1Fin_iff_rowSpan`,
  `hasFiniteHankelRank_momentSeqL1Fin_iff_rank_le`, `hankelDet_momentSeqL2Fin_ne_zero`,
  `rank_leadingSubmatrix_hankelMatrix_momentSeqL2Fin`, `hasFiniteHankelRank_momentSeqL2Fin`,
  `hasFiniteHankelRank_momentSeqL2Fin_iff_rowSpan`,
  `hasFiniteHankelRank_momentSeqL2Fin_iff_rank_le`.
- `\eqref{cs}`–`\eqref{tds}` (`lines 1021–1042`): `frcC`, `frcDAt`, `frcD`, `frcCTilde`,
  `frcDTildeAt`, `frcDTilde`, `momentL1Fin_eq_sum_frcC`, `momentL1Fin_eq_sum_frcDAt`,
  `momentL1Fin_eq_sum_frcD`, `momentL2Fin_eq_sum_frcCTilde`, `momentL2Fin_eq_sum_frcDTildeAt`,
  `momentL2Fin_eq_sum_frcDTilde`.
- `\label{istint}` (Theorem 4, `lines 1053–1146`): `theorem4_frcC_hasDerivWithinAt_zero`,
  `theorem4_frcC_const`, `theorem4_frcDAt_hasDerivWithinAt_zero`, `theorem4_frcDAt_const`,
  `theorem4_frcD_hasDerivWithinAt_zero`, `theorem4_frcD_const`,
  `theorem4_frcCTilde_hasDerivWithinAt_zero`, `theorem4_frcCTilde_const`.
- Characteristic-polynomial Proposition (`lines 1166–1200`):
  `proposition_frcC_eq_neg_charpoly_coeff`, `proposition_frcCTilde_eq_neg_charpoly_coeff`.
- Finite Miura transformation and analog of Theorem 3 (`lines 1216–1228`): `miuraForwardFin`,
  `isSumbFinSol_miuraForwardFin`, `miuraInverseFin`, `miuraForwardFin_miuraInverseFin`,
  `isProbFinSol_miuraInverseFin`, `charpoly_matL1Fin_eq_matL2Fin`, `finite_miura_moment_eq`,
  `finite_miura_converse_moment_eq`, `frcCTilde_eq_frcC_miura`.

## Formalization Notes

- **Multi-residue row/column shift in `\eqref{ds}` and `\eqref{tds}` (`lines 1026–1041`)**:
  For `p ≥ 2`, the row finite-rank expansion of row `i₀ = N + 1 + l` (`l = 1, ..., p`) of the
  generalized `(p, 1)`-Hankel matrix of `L1_N` expresses row `i₀` in terms of the fixed basis
  rows `0, ..., N + 1` (indices `N + 1 - v` for `v = 0, ..., N + 1`), so the right-hand side of
  `\eqref{ds}` uses `\lfloor (N + 1 - v) / p \rfloor` and `\mathrm{rem}(N + 1 - v, p) + 1`
  for all `l = 1, ..., p` rather than `\lfloor (N + l - v) / p \rfloor` and
  `\mathrm{rem}(N + l - v, p) + 1` (which agree with the basis rows only for `l = 1`, and for
  `l ≥ 2, v = 0` reference row `N + l ≥ N + 2` itself). Symmetrically, `\eqref{tds}` uses
  `N + p - v` rather than `N_v = N + p + l - (v + 1)` on the right-hand side for `l ≥ 2`.
  Both formulas are formalized in exact generality via `momentL1Fin_eq_sum_frcDAt` and
  `momentL2Fin_eq_sum_frcDTildeAt`.
- **Minor index typos in the proofs of Theorem 4 and Proposition (`lines 1132`, `1184–1186`)**:
  Line 1132 prints `\tilde S_{N+1-v}^l` in place of `\tilde S_{N+p-v}^l` (immediately corrected
  on line 1134); line 1184 prints `l = 0, ..., p` for `S_k^l = (L1_N^k)_{l-1, 0}` instead of
  `l = 1, ..., p`; and line 1186 writes `k' = 0, ..., \lfloor (N + 2) / 2 \rfloor` instead of
  ranging over all rows `0, ..., N + 1` of the leading `(N + 2) × (N + 2)` Hankel submatrix.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2307_00288

private def extFin (N : ℕ) (x : Fin (N + 1) → ℂ) (k : ℕ) : ℂ :=
  if h : k ≤ N then x ⟨k, Nat.lt_succ_of_le h⟩ else 0

/-! ### Finite Inverse-Spectral Rank and Determinant Conditions `(ii_N)` -/

section FiniteInverseSpectralRank

/-- Nonvanishing of the leading generalized `(p, 1)`-Hankel determinants `\Delta_k(S_N) ≠ 0`
for `k = 0, ..., N + 1` (`\eqref{delfin}` for `L1_N`, where `q = 1`). -/
theorem hankelDet_momentSeqL1Fin_ne_zero {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) {k : ℕ} (hk : k ≤ N + 1) :
    BandOperator.hankelDet p 1 (momentSeqL1Fin p N a) k ≠ 0 := by
  rw [momentSeqL1Fin_def]
  exact BandOperator.hankelDet_finMoment_ne_zero (isFiniteBandMatrix_matL1Fin hp hN ha) (by omega)

/-- Exact rank `\mathrm{rank} H_M(S_N) = N + 2` of every leading `M × M` (`M ≥ N + 2`)
generalized `(p, 1)`-Hankel submatrix of `L1_N` (`\eqref{rankf}` for `L1_N`). -/
theorem rank_leadingSubmatrix_hankelMatrix_momentSeqL1Fin {p N M : ℕ} (hp : 1 ≤ p)
    (hN : 2 * p - 1 ≤ N) {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) (hM : N + 2 ≤ M) :
    ((BandOperator.hankelMatrix p 1 (momentSeqL1Fin p N a)).submatrix
      (fun i : Fin M ↦ i.1) (fun j : Fin M ↦ j.1)).rank = N + 2 := by
  rw [momentSeqL1Fin_def]
  exact BandOperator.rank_leadingSubmatrix_hankelMatrix_finMoment
    (isFiniteBandMatrix_matL1Fin hp hN ha) hM

/-- Column-span finite-rank property `\eqref{allk1}` of order `N + 2` for `momentSeqL1Fin p N a`. -/
theorem hasFiniteHankelRank_momentSeqL1Fin {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) :
    BandOperator.HasFiniteHankelRank p 1 (N + 2) (momentSeqL1Fin p N a) := by
  rw [momentSeqL1Fin_def]
  exact BandOperator.hasFiniteHankelRank_finMoment (isFiniteBandMatrix_matL1Fin hp hN ha)

/-- Equivalence between column finite-rank recurrences `\eqref{allk1}` and row finite-rank
recurrences `\eqref{allk2}` for `momentSeqL1Fin p N a`. -/
theorem hasFiniteHankelRank_momentSeqL1Fin_iff_rowSpan {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) :
    BandOperator.HasFiniteHankelRank p 1 (N + 2) (momentSeqL1Fin p N a) ↔
      ∀ i : ℕ, ∃ d : Fin (N + 2) → ℂ, ∀ j : ℕ,
        BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i j =
          ∑ s : Fin (N + 2), d s * BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) s.1 j :=
  BandOperator.hasFiniteHankelRank_iff_rowSpan (by omega)
    (hankelDet_momentSeqL1Fin_ne_zero hp hN ha le_rfl)

/-- Equivalence between finite-rank recurrences `\eqref{allk1}` and uniform finite submatrix rank
bound `≤ N + 2` (`\eqref{rankf}`) for `momentSeqL1Fin p N a`. -/
theorem hasFiniteHankelRank_momentSeqL1Fin_iff_rank_le {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) :
    BandOperator.HasFiniteHankelRank p 1 (N + 2) (momentSeqL1Fin p N a) ↔
      ∀ (r c : ℕ) (rows : Fin r → ℕ) (cols : Fin c → ℕ),
        ((BandOperator.hankelMatrix p 1 (momentSeqL1Fin p N a)).submatrix rows cols).rank ≤
          N + 2 :=
  BandOperator.hasFiniteHankelRank_iff_rank_le (by omega)
    (hankelDet_momentSeqL1Fin_ne_zero hp hN ha le_rfl)

/-- Nonvanishing of the leading generalized `(1, p)`-Hankel determinants
`\Delta_k(\tilde S_N) ≠ 0` for `k = 0, ..., N + p` (`\eqref{delfin}` for `L2_N`, where `q = p`). -/
theorem hankelDet_momentSeqL2Fin_ne_zero {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) {k : ℕ} (hk : k ≤ N + p) :
    BandOperator.hankelDet 1 p (momentSeqL2Fin p N b) k ≠ 0 := by
  rw [momentSeqL2Fin_def]
  exact BandOperator.hankelDet_finMoment_ne_zero (isFiniteBandMatrix_matL2Fin hp hb) (by omega)

/-- Exact rank `\mathrm{rank} H_M(\tilde S_N) = N + p + 1` of every leading `M × M`
(`M ≥ N + p + 1`) generalized `(1, p)`-Hankel submatrix of `L2_N` (`\eqref{rankf}` for `L2_N`). -/
theorem rank_leadingSubmatrix_hankelMatrix_momentSeqL2Fin {p N M : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) (hM : N + p + 1 ≤ M) :
    ((BandOperator.hankelMatrix 1 p (momentSeqL2Fin p N b)).submatrix
      (fun i : Fin M ↦ i.1) (fun j : Fin M ↦ j.1)).rank = N + p + 1 := by
  rw [momentSeqL2Fin_def]
  exact BandOperator.rank_leadingSubmatrix_hankelMatrix_finMoment
    (isFiniteBandMatrix_matL2Fin hp hb) hM

/-- Column-span finite-rank property `\eqref{allk1}` of order `N + p + 1` for
`momentSeqL2Fin p N b`. -/
theorem hasFiniteHankelRank_momentSeqL2Fin {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) :
    BandOperator.HasFiniteHankelRank 1 p (N + p + 1) (momentSeqL2Fin p N b) := by
  rw [momentSeqL2Fin_def]
  exact BandOperator.hasFiniteHankelRank_finMoment (isFiniteBandMatrix_matL2Fin hp hb)

/-- Equivalence between column finite-rank recurrences `\eqref{allk1}` and row finite-rank
recurrences `\eqref{allk2}` for `momentSeqL2Fin p N b`. -/
theorem hasFiniteHankelRank_momentSeqL2Fin_iff_rowSpan {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) :
    BandOperator.HasFiniteHankelRank 1 p (N + p + 1) (momentSeqL2Fin p N b) ↔
      ∀ i : ℕ, ∃ d : Fin (N + p + 1) → ℂ, ∀ j : ℕ,
        BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) i j =
          ∑ s : Fin (N + p + 1), d s *
            BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) s.1 j :=
  BandOperator.hasFiniteHankelRank_iff_rowSpan (by omega)
    (hankelDet_momentSeqL2Fin_ne_zero hp hb le_rfl)

/-- Equivalence between finite-rank recurrences `\eqref{allk1}` and uniform finite submatrix rank
bound `≤ N + p + 1` (`\eqref{rankf}`) for `momentSeqL2Fin p N b`. -/
theorem hasFiniteHankelRank_momentSeqL2Fin_iff_rank_le {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) :
    BandOperator.HasFiniteHankelRank 1 p (N + p + 1) (momentSeqL2Fin p N b) ↔
      ∀ (r c : ℕ) (rows : Fin r → ℕ) (cols : Fin c → ℕ),
        ((BandOperator.hankelMatrix 1 p (momentSeqL2Fin p N b)).submatrix rows cols).rank ≤
          N + p + 1 :=
  BandOperator.hasFiniteHankelRank_iff_rank_le (by omega)
    (hankelDet_momentSeqL2Fin_ne_zero hp hb le_rfl)

end FiniteInverseSpectralRank

/-! ### Finite-Rank Coefficients, First Integrals, and Characteristic Polynomials -/

section FRCAndFirstIntegrals

/-- Explicit column finite-rank coefficients `C = (C_0, ..., C_{N+1})` for `L1_N` obtained via the
inverse of the leading `(N + 2) × (N + 2)` generalized Hankel submatrix. -/
def frcC (p N : ℕ) (a : Fin (N + 1) → ℂ) (v : Fin (N + 2)) : ℂ :=
  ∑ s : Fin (N + 2),
    (BandOperator.hankelSubmatrix p 1 (momentSeqL1Fin p N a) (N + 1))⁻¹ v.rev s *
      BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) s.1 (N + 2)

theorem frcC_def (p N : ℕ) (a : Fin (N + 1) → ℂ) (v : Fin (N + 2)) :
    frcC p N a v = ∑ s : Fin (N + 2),
      (BandOperator.hankelSubmatrix p 1 (momentSeqL1Fin p N a) (N + 1))⁻¹ v.rev s *
        BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) s.1 (N + 2) := by rfl

/-- Explicit row finite-rank coefficients for row `i₀` of the generalized `(p, 1)`-Hankel matrix of
`L1_N`, obtained via the inverse of the leading `(N + 2) × (N + 2)` Hankel submatrix. -/
def frcDAt (p N : ℕ) (a : Fin (N + 1) → ℂ) (i₀ : ℕ) (v : Fin (N + 2)) : ℂ :=
  ∑ s : Fin (N + 2),
    BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i₀ s.1 *
      (BandOperator.hankelSubmatrix p 1 (momentSeqL1Fin p N a) (N + 1))⁻¹ s v.rev

theorem frcDAt_def (p N : ℕ) (a : Fin (N + 1) → ℂ) (i₀ : ℕ) (v : Fin (N + 2)) :
    frcDAt p N a i₀ v = ∑ s : Fin (N + 2),
      BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i₀ s.1 *
        (BandOperator.hankelSubmatrix p 1 (momentSeqL1Fin p N a) (N + 1))⁻¹ s v.rev := by rfl

/-- Boundary row finite-rank coefficients `D = (D_0, ..., D_{N+1})` for `L1_N` (at row `N + 2`). -/
def frcD (p N : ℕ) (a : Fin (N + 1) → ℂ) (v : Fin (N + 2)) : ℂ :=
  frcDAt p N a (N + 2) v

theorem frcD_def (p N : ℕ) (a : Fin (N + 1) → ℂ) (v : Fin (N + 2)) :
    frcD p N a v = frcDAt p N a (N + 2) v := by rfl

@[simp, grind =] theorem frcD_apply (p N : ℕ) (a : Fin (N + 1) → ℂ) (v : Fin (N + 2)) :
    frcD p N a v = frcDAt p N a (N + 2) v := by rfl

/-- Explicit row finite-rank coefficients `\tilde C = (\tilde C_0, ..., \tilde C_{N+p})` for `L2_N`
obtained via the inverse of the leading `(N + p + 1) × (N + p + 1)` Hankel submatrix. -/
def frcCTilde (p N : ℕ) (b : Fin (N + 1) → ℂ) (v : Fin (N + p + 1)) : ℂ :=
  ∑ s : Fin (N + p + 1),
    BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) (N + p + 1) s.1 *
      (BandOperator.hankelSubmatrix 1 p (momentSeqL2Fin p N b) (N + p))⁻¹ s v.rev

theorem frcCTilde_def (p N : ℕ) (b : Fin (N + 1) → ℂ) (v : Fin (N + p + 1)) :
    frcCTilde p N b v = ∑ s : Fin (N + p + 1),
      BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) (N + p + 1) s.1 *
        (BandOperator.hankelSubmatrix 1 p (momentSeqL2Fin p N b) (N + p))⁻¹ s v.rev := by rfl

/-- Explicit column finite-rank coefficients for column `j₀` of the generalized `(1, p)`-Hankel
matrix of `L2_N`. -/
def frcDTildeAt (p N : ℕ) (b : Fin (N + 1) → ℂ) (j₀ : ℕ) (v : Fin (N + p + 1)) : ℂ :=
  ∑ s : Fin (N + p + 1),
    (BandOperator.hankelSubmatrix 1 p (momentSeqL2Fin p N b) (N + p))⁻¹ v.rev s *
      BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) s.1 j₀

theorem frcDTildeAt_def (p N : ℕ) (b : Fin (N + 1) → ℂ) (j₀ : ℕ) (v : Fin (N + p + 1)) :
    frcDTildeAt p N b j₀ v = ∑ s : Fin (N + p + 1),
      (BandOperator.hankelSubmatrix 1 p (momentSeqL2Fin p N b) (N + p))⁻¹ v.rev s *
        BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) s.1 j₀ := by rfl

/-- Boundary column finite-rank coefficients `\tilde D = (\tilde D_0, ..., \tilde D_{N+p})` for
`L2_N` (at column `N + p + 1`). -/
def frcDTilde (p N : ℕ) (b : Fin (N + 1) → ℂ) (v : Fin (N + p + 1)) : ℂ :=
  frcDTildeAt p N b (N + p + 1) v

theorem frcDTilde_def (p N : ℕ) (b : Fin (N + 1) → ℂ) (v : Fin (N + p + 1)) :
    frcDTilde p N b v = frcDTildeAt p N b (N + p + 1) v := by rfl

@[simp, grind =] theorem frcDTilde_apply (p N : ℕ) (b : Fin (N + 1) → ℂ) (v : Fin (N + p + 1)) :
    frcDTilde p N b v = frcDTildeAt p N b (N + p + 1) v := by rfl

private lemma colFRC_eq_inv_sum {r q k : ℕ} {S : ℕ → ℕ → ℕ → ℂ} {j₀ : ℕ}
    (hdet : BandOperator.hankelDet r q S k ≠ 0) {C : Fin (k + 1) → ℂ}
    (hC : ∀ i : Fin (k + 1), BandOperator.hankelEntry r q S i.1 j₀ =
      ∑ v : Fin (k + 1), C v * BandOperator.hankelEntry r q S i.1 (k - v.1))
    (v : Fin (k + 1)) :
    C v = ∑ s : Fin (k + 1),
      (BandOperator.hankelSubmatrix r q S k)⁻¹ v.rev s *
        BandOperator.hankelEntry r q S s.1 j₀ := by
  have hU : IsUnit (BandOperator.hankelSubmatrix r q S k).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← BandOperator.hankelDet_def])
  have hC' : ∀ s : Fin (k + 1), BandOperator.hankelEntry r q S s.1 j₀ =
      ∑ u : Fin (k + 1), BandOperator.hankelSubmatrix r q S k s u * C u.rev := fun s ↦ by
    rw [hC s]
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun u ↦ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev, BandOperator.hankelSubmatrix_apply]
    rw [mul_comm]; congr 2; have := u.isLt; omega
  symm; simp_rw [hC', Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : ∀ u : Fin (k + 1),
      ∑ s : Fin (k + 1),
          (BandOperator.hankelSubmatrix r q S k)⁻¹ v.rev s *
            (BandOperator.hankelSubmatrix r q S k s u * C u.rev) =
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) v.rev u * C u.rev := fun u ↦ by
    rw [← Matrix.nonsing_inv_mul (BandOperator.hankelSubmatrix r q S k) hU,
      Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ (mul_assoc _ _ _).symm
  simp_rw [h1]
  simp [Matrix.one_apply]

private lemma rowFRC_eq_inv_sum {r q k : ℕ} {S : ℕ → ℕ → ℕ → ℂ} {i₀ : ℕ}
    (hdet : BandOperator.hankelDet r q S k ≠ 0) {D : Fin (k + 1) → ℂ}
    (hD : ∀ j : Fin (k + 1), BandOperator.hankelEntry r q S i₀ j.1 =
      ∑ v : Fin (k + 1), D v * BandOperator.hankelEntry r q S (k - v.1) j.1)
    (v : Fin (k + 1)) :
    D v = ∑ s : Fin (k + 1),
      BandOperator.hankelEntry r q S i₀ s.1 *
        (BandOperator.hankelSubmatrix r q S k)⁻¹ s v.rev := by
  have hU : IsUnit (BandOperator.hankelSubmatrix r q S k).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← BandOperator.hankelDet_def])
  have hD' : ∀ s : Fin (k + 1), BandOperator.hankelEntry r q S i₀ s.1 =
      ∑ u : Fin (k + 1), D u.rev * BandOperator.hankelSubmatrix r q S k u s := fun s ↦ by
    rw [hD s]
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun u ↦ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev, BandOperator.hankelSubmatrix_apply]
    congr 2; have := u.isLt; omega
  symm; simp_rw [hD', Finset.sum_mul]; rw [Finset.sum_comm]
  have h1 : ∀ u : Fin (k + 1),
      ∑ s : Fin (k + 1),
          D u.rev * BandOperator.hankelSubmatrix r q S k u s *
            (BandOperator.hankelSubmatrix r q S k)⁻¹ s v.rev =
        D u.rev * (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) u v.rev := fun u ↦ by
    rw [← Matrix.mul_nonsing_inv (BandOperator.hankelSubmatrix r q S k) hU,
      Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
  simp_rw [h1]
  simp [Matrix.one_apply]

/-- Uniqueness of `frcC`: any tuple satisfying the boundary column recurrence on rows
`0, ..., N + 1` equals `frcC p N a`. -/
theorem eq_frcC_of_recurrence {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) {C : Fin (N + 2) → ℂ}
    (hC : ∀ i : Fin (N + 2),
      BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i.1 (N + 2) =
        ∑ v : Fin (N + 2), C v *
          BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i.1 (N + 1 - v.1)) :
    C = frcC p N a := funext fun v ↦
  colFRC_eq_inv_sum (hankelDet_momentSeqL1Fin_ne_zero hp hN ha le_rfl) hC v

/-- `frcC p N a` satisfies the column-`N + 2` finite-rank recurrence on every row `i : ℕ`. -/
theorem hankelEntry_eq_sum_frcC {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) (i : ℕ) :
    BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i (N + 2) =
      ∑ v : Fin (N + 2), frcC p N a v *
        BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i (N + 1 - v.1) := by
  obtain ⟨C, hC, _⟩ := BandOperator.existsUnique_colFRC (by omega : 1 ≤ N + 2)
    (hankelDet_momentSeqL1Fin_ne_zero hp hN ha le_rfl)
    (hasFiniteHankelRank_momentSeqL1Fin hp hN ha) (N + 2)
  have hCeq : C = frcC p N a := eq_frcC_of_recurrence hp hN ha fun s ↦ by simpa using hC s.1
  rw [← hCeq]; simpa using hC i

/-- Moment recurrence `\eqref{cs}` for `L1_N`: for all `k ≥ N + 2` and `m < p`,
`S_k^{m+1} = ∑ v, C_v S_{k - v - 1}^{m+1}`. -/
theorem momentL1Fin_eq_sum_frcC {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) {k m : ℕ} (hk : N + 2 ≤ k) (hm : m < p) :
    momentL1Fin p N a k m =
      ∑ v : Fin (N + 2), frcC p N a v * momentL1Fin p N a (k - v.1 - 1) m := by
  have hsh := BandOperator.hankelEntry_col_shift_of_colFRC (by omega : 0 < p) zero_lt_one
    (fun i ↦ by
      rw [show N + 2 - 1 = N + 1 by omega]
      exact hankelEntry_eq_sum_frcC hp hN ha i)
    (k - (N + 2)) m
  simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt hm,
    Nat.mod_eq_of_lt hm, zero_add, mul_one, momentSeqL1Fin_apply, ← momentL1Fin_def] at hsh
  rw [show N + 2 + (k - (N + 2)) = k by omega] at hsh
  rw [hsh]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1; rw [show N + 2 - 1 - v.1 + (k - (N + 2)) = k - v.1 - 1 by omega]

/-- Uniqueness of `frcDAt p N a i₀`. -/
theorem eq_frcDAt_of_recurrence {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) {i₀ : ℕ} {D : Fin (N + 2) → ℂ}
    (hD : ∀ j : Fin (N + 2),
      BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i₀ j.1 =
        ∑ v : Fin (N + 2), D v *
          BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) (N + 1 - v.1) j.1) :
    D = frcDAt p N a i₀ := funext fun v ↦
  rowFRC_eq_inv_sum (hankelDet_momentSeqL1Fin_ne_zero hp hN ha le_rfl) hD v

/-- `frcDAt p N a i₀` satisfies the row-`i₀` finite-rank recurrence on every column `j : ℕ`. -/
theorem hankelEntry_eq_sum_frcDAt {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) (i₀ j : ℕ) :
    BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) i₀ j =
      ∑ v : Fin (N + 2), frcDAt p N a i₀ v *
        BandOperator.hankelEntry p 1 (momentSeqL1Fin p N a) (N + 1 - v.1) j := by
  obtain ⟨D, hD, _⟩ := BandOperator.existsUnique_rowFRC (by omega : 1 ≤ N + 2)
    (hankelDet_momentSeqL1Fin_ne_zero hp hN ha le_rfl)
    (hasFiniteHankelRank_momentSeqL1Fin hp hN ha) i₀
  have hDeq : D = frcDAt p N a i₀ := eq_frcDAt_of_recurrence hp hN ha fun s ↦ by simpa using hD s.1
  rw [← hDeq]; simpa using hD j

/-- Moment recurrence `\eqref{ds}` for row `i₀` (in particular `i₀ = N + 1 + l` for
`l = 1, ..., p`) and all `k : ℕ`. -/
theorem momentL1Fin_eq_sum_frcDAt {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) (i₀ k : ℕ) :
    momentL1Fin p N a (i₀ / p + k) (i₀ % p) =
      ∑ v : Fin (N + 2), frcDAt p N a i₀ v *
        momentL1Fin p N a ((N + 1 - v.1) / p + k) ((N + 1 - v.1) % p) := by
  simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
    ← momentL1Fin_def] using hankelEntry_eq_sum_frcDAt hp hN ha i₀ k

/-- Moment recurrence `\eqref{ds}` at `l = 1` (`i₀ = N + 2`) for `frcD`. -/
theorem momentL1Fin_eq_sum_frcD {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) (k : ℕ) :
    momentL1Fin p N a ((N + 2) / p + k) ((N + 2) % p) =
      ∑ v : Fin (N + 2), frcD p N a v *
        momentL1Fin p N a ((N + 1 - v.1) / p + k) ((N + 1 - v.1) % p) :=
  momentL1Fin_eq_sum_frcDAt hp hN ha (N + 2) k

/-- Uniqueness of `frcCTilde`. -/
theorem eq_frcCTilde_of_recurrence {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) {C : Fin (N + p + 1) → ℂ}
    (hC : ∀ j : Fin (N + p + 1),
      BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) (N + p + 1) j.1 =
        ∑ v : Fin (N + p + 1), C v *
          BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) (N + p - v.1) j.1) :
    C = frcCTilde p N b := funext fun v ↦
  rowFRC_eq_inv_sum (hankelDet_momentSeqL2Fin_ne_zero hp hb le_rfl) hC v

/-- `frcCTilde p N b` satisfies the row-`N + p + 1` finite-rank recurrence on every column
`j : ℕ`. -/
theorem hankelEntry_eq_sum_frcCTilde {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) (j : ℕ) :
    BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) (N + p + 1) j =
      ∑ v : Fin (N + p + 1), frcCTilde p N b v *
        BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) (N + p - v.1) j := by
  obtain ⟨C, hC, _⟩ := BandOperator.existsUnique_rowFRC (by omega : 1 ≤ N + p + 1)
    (hankelDet_momentSeqL2Fin_ne_zero hp hb le_rfl)
    (hasFiniteHankelRank_momentSeqL2Fin hp hb) (N + p + 1)
  have hCeq : C = frcCTilde p N b := eq_frcCTilde_of_recurrence hp hb fun s ↦ by simpa using hC s.1
  rw [← hCeq]; simpa using hC j

/-- Moment recurrence `\eqref{tcs}` for `L2_N`: for all `k ≥ N + p + 1` and `n < p`,
`\tilde S_k^{n+1} = ∑ v, \tilde C_v \tilde S_{k - v - 1}^{n+1}`. -/
theorem momentL2Fin_eq_sum_frcCTilde {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) {k n : ℕ} (hk : N + p + 1 ≤ k) (hn : n < p) :
    momentL2Fin p N b k n =
      ∑ v : Fin (N + p + 1), frcCTilde p N b v * momentL2Fin p N b (k - v.1 - 1) n := by
  have hsh := BandOperator.hankelEntry_row_shift_of_rowFRC zero_lt_one (by omega : 0 < p)
    (fun j ↦ by
      rw [show N + p + 1 - 1 = N + p by omega]
      exact hankelEntry_eq_sum_frcCTilde hp hb j)
    (k - (N + p + 1)) n
  simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt hn,
    Nat.mod_eq_of_lt hn, add_zero, mul_one, momentSeqL2Fin_apply, ← momentL2Fin_def] at hsh
  rw [show N + p + 1 + (k - (N + p + 1)) = k by omega] at hsh
  rw [hsh]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1; rw [show N + p + 1 - 1 - v.1 + (k - (N + p + 1)) = k - v.1 - 1 by omega]

/-- Uniqueness of `frcDTildeAt p N b j₀`. -/
theorem eq_frcDTildeAt_of_recurrence {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) {j₀ : ℕ} {D : Fin (N + p + 1) → ℂ}
    (hD : ∀ i : Fin (N + p + 1),
      BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) i.1 j₀ =
        ∑ v : Fin (N + p + 1), D v *
          BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) i.1 (N + p - v.1)) :
    D = frcDTildeAt p N b j₀ := funext fun v ↦
  colFRC_eq_inv_sum (hankelDet_momentSeqL2Fin_ne_zero hp hb le_rfl) hD v

/-- `frcDTildeAt p N b j₀` satisfies the column-`j₀` finite-rank recurrence on every row `i : ℕ`. -/
theorem hankelEntry_eq_sum_frcDTildeAt {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) (j₀ i : ℕ) :
    BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) i j₀ =
      ∑ v : Fin (N + p + 1), frcDTildeAt p N b j₀ v *
        BandOperator.hankelEntry 1 p (momentSeqL2Fin p N b) i (N + p - v.1) := by
  obtain ⟨D, hD, _⟩ := BandOperator.existsUnique_colFRC (by omega : 1 ≤ N + p + 1)
    (hankelDet_momentSeqL2Fin_ne_zero hp hb le_rfl)
    (hasFiniteHankelRank_momentSeqL2Fin hp hb) j₀
  have hDeq : D = frcDTildeAt p N b j₀ :=
    eq_frcDTildeAt_of_recurrence hp hb fun s ↦ by simpa using hD s.1
  rw [← hDeq]; simpa using hD i

/-- Moment recurrence `\eqref{tds}` for column `j₀` (in particular `j₀ = N + p + l` for
`l = 1, ..., p`) and all `k : ℕ`. -/
theorem momentL2Fin_eq_sum_frcDTildeAt {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) (j₀ k : ℕ) :
    momentL2Fin p N b (k + j₀ / p) (j₀ % p) =
      ∑ v : Fin (N + p + 1), frcDTildeAt p N b j₀ v *
        momentL2Fin p N b (k + (N + p - v.1) / p) ((N + p - v.1) % p) := by
  simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL2Fin_apply,
    ← momentL2Fin_def] using hankelEntry_eq_sum_frcDTildeAt hp hb j₀ k

/-- Moment recurrence `\eqref{tds}` at `l = 1` (`j₀ = N + p + 1`) for `frcDTilde`. -/
theorem momentL2Fin_eq_sum_frcDTilde {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) (k : ℕ) :
    momentL2Fin p N b (k + (N + p + 1) / p) ((N + p + 1) % p) =
      ∑ v : Fin (N + p + 1), frcDTilde p N b v *
        momentL2Fin p N b (k + (N + p - v.1) / p) ((N + p - v.1) % p) :=
  momentL2Fin_eq_sum_frcDTildeAt hp hb (N + p + 1) k

/-- Characteristic-polynomial identification for `L1_N`: the finite-rank coefficients `frcC` equal
the negated coefficients of the characteristic polynomial of `matL1Fin p N a`. -/
theorem proposition_frcC_eq_neg_charpoly_coeff {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : Fin (N + 1) → ℂ} (ha : ∀ i, a i ≠ 0) (v : Fin (N + 2)) :
    frcC p N a v = -((matL1Fin p N a).charpoly.coeff (N + 1 - v.1)) :=
  BandOperator.colFRC_eq_neg_charpoly_coeff (isFiniteBandMatrix_matL1Fin hp hN ha)
    (fun i ↦ by simpa [momentSeqL1Fin_def] using hankelEntry_eq_sum_frcC hp hN ha i) v

/-- Characteristic-polynomial identification for `L2_N`: the finite-rank coefficients `frcCTilde`
equal the negated coefficients of the characteristic polynomial of `matL2Fin p N b`. -/
theorem proposition_frcCTilde_eq_neg_charpoly_coeff {p N : ℕ} (hp : 1 ≤ p)
    {b : Fin (N + 1) → ℂ} (hb : ∀ i, b i ≠ 0) (v : Fin (N + p + 1)) :
    frcCTilde p N b v = -((matL2Fin p N b).charpoly.coeff (N + p - v.1)) :=
  BandOperator.rowFRC_eq_neg_charpoly_coeff (isFiniteBandMatrix_matL2Fin hp hb)
    (fun j ↦ by simpa [momentSeqL2Fin_def] using hankelEntry_eq_sum_frcCTilde hp hb j) v

private lemma differentiableWithinAt_matrix_det {L : ℕ} {M : ℝ → Matrix (Fin L) (Fin L) ℂ}
    {s : Set ℝ} {t : ℝ} (hM : ∀ i j, DifferentiableWithinAt ℝ (fun τ ↦ M τ i j) s t) :
    DifferentiableWithinAt ℝ (fun τ ↦ (M τ).det) s t := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableWithinAt.fun_sum fun σ _ ↦ ?_
  have hprod : DifferentiableWithinAt ℝ (fun τ ↦ ∏ i : Fin L, M τ (σ i) i) s t :=
    DifferentiableWithinAt.fun_finsetProd fun i _ ↦ hM (σ i) i
  exact (differentiableWithinAt_const _).mul hprod

private lemma differentiableWithinAt_matrix_inv_apply {L : ℕ} {M : ℝ → Matrix (Fin L) (Fin L) ℂ}
    {s : Set ℝ} {t : ℝ} (hM : ∀ i j, DifferentiableWithinAt ℝ (fun τ ↦ M τ i j) s t)
    (hdet : (M t).det ≠ 0) (i j : Fin L) :
    DifferentiableWithinAt ℝ (fun τ ↦ (M τ)⁻¹ i j) s t := by
  have heq : (fun τ ↦ (M τ)⁻¹ i j) =
      fun τ ↦ (M τ).det⁻¹ * ((M τ).updateRow j (Pi.single i 1)).det := funext fun τ ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [heq]
  have h1 : DifferentiableWithinAt ℝ (fun τ ↦ (M τ).det⁻¹) s t :=
    ((differentiableWithinAt_matrix_det hM).hasDerivWithinAt.inv hdet).differentiableWithinAt
  have h2 : DifferentiableWithinAt ℝ (fun τ ↦ ((M τ).updateRow j (Pi.single i 1)).det) s t :=
    differentiableWithinAt_matrix_det fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simp only [Matrix.updateRow_self]; exact differentiableWithinAt_const _
      · simp only [Matrix.updateRow_ne hk]; exact hM k l
  exact h1.mul h2

private lemma hasDerivWithinAt_eq_of_neBot {g : ℝ → ℂ} {c₁ c₂ : ℂ} {s : Set ℝ} {t : ℝ}
    (h : (𝓝[s \ {t}] t).NeBot) (h1 : HasDerivWithinAt g c₁ s t)
    (h2 : HasDerivWithinAt g c₂ s t) : c₁ = c₂ :=
  tendsto_nhds_unique (hasDerivWithinAt_iff_tendsto_slope.mp h1)
    (hasDerivWithinAt_iff_tendsto_slope.mp h2)

private lemma hasDerivWithinAt_zero_of_not_neBot {f : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (h : ¬(𝓝[s \ {t}] t).NeBot) : HasDerivWithinAt f 0 s t := by
  rw [Filter.not_neBot] at h
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (by rw [h]; exact Filter.tendsto_bot)

private lemma eq_of_hasDerivWithinAt_zero_convex {f : ℝ → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    f t₁ = f t₂ := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0 : ℂ)) (C := 0)
    hf (fun _ _ ↦ by simp) hs ht₂ ht₁
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma col_system_eq_zero {r q k : ℕ} {S : ℕ → ℕ → ℕ → ℂ}
    (hdet : BandOperator.hankelDet r q S k ≠ 0) {d : Fin (k + 1) → ℂ}
    (hsys : ∀ i : Fin (k + 1),
      (0 : ℂ) = ∑ u : Fin (k + 1), d u * BandOperator.hankelEntry r q S i.1 (k - u.1))
    (v : Fin (k + 1)) : d v = 0 := by
  have hU : IsUnit (BandOperator.hankelSubmatrix r q S k).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← BandOperator.hankelDet_def])
  have hsys' : ∀ i : Fin (k + 1),
      (0 : ℂ) = ∑ u : Fin (k + 1), BandOperator.hankelSubmatrix r q S k i u * d u.rev := fun i ↦ by
    rw [hsys i]; refine (Fintype.sum_equiv Fin.revPerm _ _ fun u ↦ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev, BandOperator.hankelSubmatrix_apply]
    rw [mul_comm]; congr 2; have := u.isLt; omega
  have hsum :
      ∑ i : Fin (k + 1), (BandOperator.hankelSubmatrix r q S k)⁻¹ v.rev i *
        (∑ u : Fin (k + 1), BandOperator.hankelSubmatrix r q S k i u * d u.rev) = d v := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : ∀ u : Fin (k + 1),
        ∑ i : Fin (k + 1),
            (BandOperator.hankelSubmatrix r q S k)⁻¹ v.rev i *
              (BandOperator.hankelSubmatrix r q S k i u * d u.rev) =
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) v.rev u * d u.rev := fun u ↦ by
      rw [← Matrix.nonsing_inv_mul (BandOperator.hankelSubmatrix r q S k) hU,
        Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    simp_rw [h1]
    simp [Matrix.one_apply]
  have hsum0 :
      ∑ i : Fin (k + 1), (BandOperator.hankelSubmatrix r q S k)⁻¹ v.rev i *
        (∑ u : Fin (k + 1), BandOperator.hankelSubmatrix r q S k i u * d u.rev) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← hsys' i, mul_zero]
  rw [hsum0] at hsum; exact hsum.symm

private lemma row_system_eq_zero {r q k : ℕ} {S : ℕ → ℕ → ℕ → ℂ}
    (hdet : BandOperator.hankelDet r q S k ≠ 0) {d : Fin (k + 1) → ℂ}
    (hsys : ∀ j : Fin (k + 1),
      (0 : ℂ) = ∑ u : Fin (k + 1), d u * BandOperator.hankelEntry r q S (k - u.1) j.1)
    (v : Fin (k + 1)) : d v = 0 := by
  have hU : IsUnit (BandOperator.hankelSubmatrix r q S k).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← BandOperator.hankelDet_def])
  have hsys' : ∀ j : Fin (k + 1),
      (0 : ℂ) = ∑ u : Fin (k + 1), d u.rev * BandOperator.hankelSubmatrix r q S k u j := fun j ↦ by
    rw [hsys j]; refine (Fintype.sum_equiv Fin.revPerm _ _ fun u ↦ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev, BandOperator.hankelSubmatrix_apply]
    congr 2; have := u.isLt; omega
  have hsum :
      ∑ j : Fin (k + 1),
        (∑ u : Fin (k + 1), d u.rev * BandOperator.hankelSubmatrix r q S k u j) *
          (BandOperator.hankelSubmatrix r q S k)⁻¹ j v.rev = d v := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have h1 : ∀ u : Fin (k + 1),
        ∑ j : Fin (k + 1),
            d u.rev * BandOperator.hankelSubmatrix r q S k u j *
              (BandOperator.hankelSubmatrix r q S k)⁻¹ j v.rev =
          d u.rev * (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) u v.rev := fun u ↦ by
      rw [← Matrix.mul_nonsing_inv (BandOperator.hankelSubmatrix r q S k) hU,
        Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    simp_rw [h1]
    simp [Matrix.one_apply]
  have hsum0 :
      ∑ j : Fin (k + 1),
        (∑ u : Fin (k + 1), d u.rev * BandOperator.hankelSubmatrix r q S k u j) *
          (BandOperator.hankelSubmatrix r q S k)⁻¹ j v.rev = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← hsys' j, zero_mul]
  rw [hsum0] at hsum; exact hsum.symm

/-- First-integral conservation law for `frcC`: along any solution of the finite multiplicative
Bogoyavlensky lattice, every coefficient `frcC p N (a τ) v` has derivative `0` within `s`. -/
theorem theorem4_frcC_hasDerivWithinAt_zero {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (ha : IsProbFinSol p N a s) {t : ℝ} (ht : t ∈ s)
    (v : Fin (N + 2)) :
    HasDerivWithinAt (fun τ ↦ frcC p N (a τ) v) 0 s t := by
  by_cases hne : (𝓝[s \ {t}] t).NeBot
  · have hdet : BandOperator.hankelDet p 1 (momentSeqL1Fin p N (a t)) (N + 1) ≠ 0 :=
      hankelDet_momentSeqL1Fin_ne_zero hp hN (ha.ne_zero ht) le_rfl
    have hdiffH : ∀ i j : Fin (N + 2), DifferentiableWithinAt ℝ
        (fun τ ↦ BandOperator.hankelSubmatrix p 1 (momentSeqL1Fin p N (a τ)) (N + 1) i j)
        s t :=
      fun i j ↦ by
        simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.div_one,
          Nat.mod_one, momentSeqL1Fin_apply, ← momentL1Fin_def]
        exact (hasDerivWithinAt_momentL1Fin hp hN ha ht _
          (Nat.mod_lt i.1 (by omega))).differentiableWithinAt
    have hdiffInv := differentiableWithinAt_matrix_inv_apply hdiffH
      (by rwa [← BandOperator.hankelDet_def])
    have hdiffC : ∀ u : Fin (N + 2), DifferentiableWithinAt ℝ (fun τ ↦ frcC p N (a τ) u) s t :=
      fun u ↦ DifferentiableWithinAt.fun_sum fun k _ ↦ by
        refine (hdiffInv u.rev k).mul ?_
        simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
          ← momentL1Fin_def]
        exact (hasDerivWithinAt_momentL1Fin hp hN ha ht _
          (Nat.mod_lt k.1 (by omega))).differentiableWithinAt
    let d : Fin (N + 2) → ℂ := fun u ↦ derivWithin (fun τ ↦ frcC p N (a τ) u) s t
    have hd : ∀ u, HasDerivWithinAt (fun τ ↦ frcC p N (a τ) u) (d u) s t :=
      fun u ↦ (hdiffC u).hasDerivWithinAt
    have hsys : ∀ i : Fin (N + 2),
        (0 : ℂ) = ∑ u : Fin (N + 2), d u *
          BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a t)) i.1 (N + 1 - u.1) := fun i ↦ by
      have hm : i.1 % p < p := Nat.mod_lt i.1 (by omega)
      have hLHS : HasDerivWithinAt
          (fun τ ↦ BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a τ)) i.1 (N + 2))
          (momentL1Fin p N (a t) (i.1 / p + (N + 2) + p + 1) (i.1 % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i.1 / p + (N + 2)) (i.1 % p)) s t := by
        simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
          ← momentL1Fin_def] using hasDerivWithinAt_momentL1Fin hp hN ha ht (i.1 / p + (N + 2)) hm
      have hRHS : HasDerivWithinAt
          (fun τ ↦ ∑ u : Fin (N + 2), frcC p N (a τ) u *
            BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a τ)) i.1 (N + 1 - u.1))
          (∑ u : Fin (N + 2), (d u *
              BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a t)) i.1 (N + 1 - u.1) +
            frcC p N (a t) u * (momentL1Fin p N (a t) (i.1 / p + (N + 1 - u.1) + p + 1) (i.1 % p) -
              momentL1Fin p N (a t) (p + 1) 0 *
                momentL1Fin p N (a t) (i.1 / p + (N + 1 - u.1)) (i.1 % p)))) s t :=
        HasDerivWithinAt.fun_sum fun u _ ↦ (hd u).mul (by
          simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
            ← momentL1Fin_def] using
              hasDerivWithinAt_momentL1Fin hp hN ha ht (i.1 / p + (N + 1 - u.1)) hm)
      have hRHS' : HasDerivWithinAt
          (fun τ ↦ BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a τ)) i.1 (N + 2)) _ s t :=
        hRHS.congr (fun τ hτ ↦ hankelEntry_eq_sum_frcC hp hN (ha.ne_zero hτ) i.1)
          (hankelEntry_eq_sum_frcC hp hN (ha.ne_zero ht) i.1)
      have heq := hasDerivWithinAt_eq_of_neBot hne hLHS hRHS'
      have hrec0 := hankelEntry_eq_sum_frcC hp hN (ha.ne_zero ht) i.1
      have hrec1 := BandOperator.hankelEntry_col_shift_of_colFRC (by omega : 0 < p) zero_lt_one
        (fun r ↦ by
          rw [show N + 2 - 1 = N + 1 by omega]
          exact hankelEntry_eq_sum_frcC hp hN (ha.ne_zero ht) r)
        (p + 1) i.1
      simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, mul_one,
        momentSeqL1Fin_apply, ← momentL1Fin_def] at hrec0 hrec1
      have hrec1' : momentL1Fin p N (a t) (i.1 / p + (N + 2) + p + 1) (i.1 % p) =
          ∑ u : Fin (N + 2), frcC p N (a t) u *
            momentL1Fin p N (a t) (i.1 / p + (N + 1 - u.1) + p + 1) (i.1 % p) := by
        rw [show i.1 / p + (N + 2) + p + 1 = i.1 / p + (N + 2 + (p + 1)) by omega, hrec1]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        rw [show i.1 / p + (N + 2 - 1 - u.1 + (p + 1)) = i.1 / p + (N + 1 - u.1) + p + 1 by omega]
      rw [Finset.sum_add_distrib] at heq
      have hcancel : ∑ u : Fin (N + 2), frcC p N (a t) u *
          (momentL1Fin p N (a t) (i.1 / p + (N + 1 - u.1) + p + 1) (i.1 % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i.1 / p + (N + 1 - u.1)) (i.1 % p)) =
          momentL1Fin p N (a t) (i.1 / p + (N + 2) + p + 1) (i.1 % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i.1 / p + (N + 2)) (i.1 % p) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← hrec1', hrec0, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hcancel] at heq
      have h0 : (∑ u : Fin (N + 2), d u *
          BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a t)) i.1 (N + 1 - u.1)) +
          (momentL1Fin p N (a t) (i.1 / p + (N + 2) + p + 1) (i.1 % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i.1 / p + (N + 2)) (i.1 % p)) =
          0 + (momentL1Fin p N (a t) (i.1 / p + (N + 2) + p + 1) (i.1 % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i.1 / p + (N + 2)) (i.1 % p)) := by
        rw [← heq, zero_add]
      exact (add_right_cancel h0).symm
    have hdv := col_system_eq_zero hdet hsys v
    simpa [hdv] using hd v
  · exact hasDerivWithinAt_zero_of_not_neBot hne

/-- Constancy of `frcC` on any convex time domain `s` along a solution of the finite multiplicative
Bogoyavlensky lattice. -/
theorem theorem4_frcC_const {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (ha : IsProbFinSol p N a s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (v : Fin (N + 2)) :
    frcC p N (a t₁) v = frcC p N (a t₂) v :=
  eq_of_hasDerivWithinAt_zero_convex hs
    (fun _ ht ↦ theorem4_frcC_hasDerivWithinAt_zero hp hN ha ht v) ht₁ ht₂

/-- First-integral conservation law for `frcDAt`: for any row `i₀ : ℕ`, every row finite-rank
coefficient `frcDAt p N (a τ) i₀ v` has derivative `0` within `s`. -/
theorem theorem4_frcDAt_hasDerivWithinAt_zero {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (ha : IsProbFinSol p N a s) {t : ℝ} (ht : t ∈ s)
    (i₀ : ℕ) (v : Fin (N + 2)) :
    HasDerivWithinAt (fun τ ↦ frcDAt p N (a τ) i₀ v) 0 s t := by
  by_cases hne : (𝓝[s \ {t}] t).NeBot
  · have hdet : BandOperator.hankelDet p 1 (momentSeqL1Fin p N (a t)) (N + 1) ≠ 0 :=
      hankelDet_momentSeqL1Fin_ne_zero hp hN (ha.ne_zero ht) le_rfl
    have hdiffH : ∀ i j : Fin (N + 2), DifferentiableWithinAt ℝ
        (fun τ ↦ BandOperator.hankelSubmatrix p 1 (momentSeqL1Fin p N (a τ)) (N + 1) i j)
        s t :=
      fun i j ↦ by
        simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.div_one,
          Nat.mod_one, momentSeqL1Fin_apply, ← momentL1Fin_def]
        exact (hasDerivWithinAt_momentL1Fin hp hN ha ht _
          (Nat.mod_lt i.1 (by omega))).differentiableWithinAt
    have hdiffInv := differentiableWithinAt_matrix_inv_apply hdiffH
      (by rwa [← BandOperator.hankelDet_def])
    have hdiffD : ∀ u : Fin (N + 2),
        DifferentiableWithinAt ℝ (fun τ ↦ frcDAt p N (a τ) i₀ u) s t :=
      fun u ↦ DifferentiableWithinAt.fun_sum fun k _ ↦ by
        refine DifferentiableWithinAt.mul ?_ (hdiffInv k u.rev)
        simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
          ← momentL1Fin_def]
        exact (hasDerivWithinAt_momentL1Fin hp hN ha ht _
          (Nat.mod_lt i₀ (by omega))).differentiableWithinAt
    let d : Fin (N + 2) → ℂ := fun u ↦ derivWithin (fun τ ↦ frcDAt p N (a τ) i₀ u) s t
    have hd : ∀ u, HasDerivWithinAt (fun τ ↦ frcDAt p N (a τ) i₀ u) (d u) s t :=
      fun u ↦ (hdiffD u).hasDerivWithinAt
    have hsys : ∀ j : Fin (N + 2),
        (0 : ℂ) = ∑ u : Fin (N + 2), d u *
          BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a t)) (N + 1 - u.1) j.1 := fun j ↦ by
      have hLHS : HasDerivWithinAt
          (fun τ ↦ BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a τ)) i₀ j.1)
          (momentL1Fin p N (a t) (i₀ / p + j.1 + p + 1) (i₀ % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i₀ / p + j.1) (i₀ % p)) s t := by
        simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
          ← momentL1Fin_def] using
            hasDerivWithinAt_momentL1Fin hp hN ha ht (i₀ / p + j.1) (Nat.mod_lt i₀ (by omega))
      have hRHS : HasDerivWithinAt
          (fun τ ↦ ∑ u : Fin (N + 2), frcDAt p N (a τ) i₀ u *
            BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a τ)) (N + 1 - u.1) j.1)
          (∑ u : Fin (N + 2), (d u *
              BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a t)) (N + 1 - u.1) j.1 +
            frcDAt p N (a t) i₀ u *
              (momentL1Fin p N (a t) ((N + 1 - u.1) / p + j.1 + p + 1) ((N + 1 - u.1) % p) -
                momentL1Fin p N (a t) (p + 1) 0 *
                  momentL1Fin p N (a t) ((N + 1 - u.1) / p + j.1) ((N + 1 - u.1) % p)))) s t :=
        HasDerivWithinAt.fun_sum fun u _ ↦ (hd u).mul (by
          simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
            ← momentL1Fin_def] using hasDerivWithinAt_momentL1Fin hp hN ha ht
              ((N + 1 - u.1) / p + j.1) (Nat.mod_lt (N + 1 - u.1) (by omega)))
      have hRHS' : HasDerivWithinAt
          (fun τ ↦ BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a τ)) i₀ j.1) _ s t :=
        hRHS.congr (fun τ hτ ↦ hankelEntry_eq_sum_frcDAt hp hN (ha.ne_zero hτ) i₀ j.1)
          (hankelEntry_eq_sum_frcDAt hp hN (ha.ne_zero ht) i₀ j.1)
      have heq := hasDerivWithinAt_eq_of_neBot hne hLHS hRHS'
      have hrec0 := momentL1Fin_eq_sum_frcDAt hp hN (ha.ne_zero ht) i₀ j.1
      have hrec1 := momentL1Fin_eq_sum_frcDAt hp hN (ha.ne_zero ht) i₀ (j.1 + p + 1)
      rw [Finset.sum_add_distrib] at heq
      have hcancel : ∑ u : Fin (N + 2), frcDAt p N (a t) i₀ u *
          (momentL1Fin p N (a t) ((N + 1 - u.1) / p + j.1 + p + 1) ((N + 1 - u.1) % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) ((N + 1 - u.1) / p + j.1) ((N + 1 - u.1) % p)) =
          momentL1Fin p N (a t) (i₀ / p + j.1 + p + 1) (i₀ % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i₀ / p + j.1) (i₀ % p) := by
        have hrec1' : momentL1Fin p N (a t) (i₀ / p + j.1 + p + 1) (i₀ % p) =
            ∑ v : Fin (N + 2), frcDAt p N (a t) i₀ v *
              momentL1Fin p N (a t) ((N + 1 - v.1) / p + j.1 + p + 1) ((N + 1 - v.1) % p) := by
          simpa only [add_assoc] using hrec1
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← hrec1', hrec0, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hcancel] at heq
      have h0 : (∑ u : Fin (N + 2), d u *
          BandOperator.hankelEntry p 1 (momentSeqL1Fin p N (a t)) (N + 1 - u.1) j.1) +
          (momentL1Fin p N (a t) (i₀ / p + j.1 + p + 1) (i₀ % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i₀ / p + j.1) (i₀ % p)) =
          0 + (momentL1Fin p N (a t) (i₀ / p + j.1 + p + 1) (i₀ % p) -
            momentL1Fin p N (a t) (p + 1) 0 *
              momentL1Fin p N (a t) (i₀ / p + j.1) (i₀ % p)) := by
        rw [← heq, zero_add]
      exact (add_right_cancel h0).symm
    have hdv := row_system_eq_zero hdet hsys v
    simpa [hdv] using hd v
  · exact hasDerivWithinAt_zero_of_not_neBot hne

/-- Constancy of `frcDAt p N (a ·) i₀` on any convex time domain `s`. -/
theorem theorem4_frcDAt_const {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (ha : IsProbFinSol p N a s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (i₀ : ℕ) (v : Fin (N + 2)) :
    frcDAt p N (a t₁) i₀ v = frcDAt p N (a t₂) i₀ v :=
  eq_of_hasDerivWithinAt_zero_convex hs
    (fun _ ht ↦ theorem4_frcDAt_hasDerivWithinAt_zero hp hN ha ht i₀ v) ht₁ ht₂

/-- First-integral conservation law for `frcD`: every coefficient `frcD p N (a τ) v` has
derivative `0` within `s`. -/
theorem theorem4_frcD_hasDerivWithinAt_zero {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (ha : IsProbFinSol p N a s) {t : ℝ} (ht : t ∈ s)
    (v : Fin (N + 2)) :
    HasDerivWithinAt (fun τ ↦ frcD p N (a τ) v) 0 s t :=
  theorem4_frcDAt_hasDerivWithinAt_zero hp hN ha ht (N + 2) v

/-- Constancy of `frcD` on any convex time domain `s`. -/
theorem theorem4_frcD_const {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {a : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (ha : IsProbFinSol p N a s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (v : Fin (N + 2)) :
    frcD p N (a t₁) v = frcD p N (a t₂) v :=
  theorem4_frcDAt_const hp hN hs ha ht₁ ht₂ (N + 2) v

/-- First-integral conservation law for `frcCTilde`: along any solution of the finite additive
Bogoyavlensky lattice, every coefficient `frcCTilde p N (b τ) v` has derivative `0` within `s`. -/
theorem theorem4_frcCTilde_hasDerivWithinAt_zero {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {b : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (hb : IsSumbFinSol p N b s) {t : ℝ} (ht : t ∈ s)
    (v : Fin (N + p + 1)) :
    HasDerivWithinAt (fun τ ↦ frcCTilde p N (b τ) v) 0 s t := by
  by_cases hne : (𝓝[s \ {t}] t).NeBot
  · have hdet : BandOperator.hankelDet 1 p (momentSeqL2Fin p N (b t)) (N + p) ≠ 0 :=
      hankelDet_momentSeqL2Fin_ne_zero hp (hb.ne_zero ht) le_rfl
    have hdiffH : ∀ i j : Fin (N + p + 1), DifferentiableWithinAt ℝ
        (fun τ ↦ BandOperator.hankelSubmatrix 1 p (momentSeqL2Fin p N (b τ)) (N + p) i j)
        s t :=
      fun i j ↦ by
        simp only [BandOperator.hankelSubmatrix_apply, BandOperator.hankelEntry_def, Nat.div_one,
          Nat.mod_one, momentSeqL2Fin_apply, ← momentL2Fin_def]
        exact (hasDerivWithinAt_momentL2Fin hp hN hb ht _
          (Nat.mod_lt j.1 (by omega))).differentiableWithinAt
    have hdiffInv := differentiableWithinAt_matrix_inv_apply hdiffH
      (by rwa [← BandOperator.hankelDet_def])
    have hdiffC : ∀ u : Fin (N + p + 1),
        DifferentiableWithinAt ℝ (fun τ ↦ frcCTilde p N (b τ) u) s t :=
      fun u ↦ DifferentiableWithinAt.fun_sum fun k _ ↦ by
        refine DifferentiableWithinAt.mul ?_ (hdiffInv k u.rev)
        simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL2Fin_apply,
          ← momentL2Fin_def]
        exact (hasDerivWithinAt_momentL2Fin hp hN hb ht _
          (Nat.mod_lt k.1 (by omega))).differentiableWithinAt
    let d : Fin (N + p + 1) → ℂ := fun u ↦ derivWithin (fun τ ↦ frcCTilde p N (b τ) u) s t
    have hd : ∀ u, HasDerivWithinAt (fun τ ↦ frcCTilde p N (b τ) u) (d u) s t :=
      fun u ↦ (hdiffC u).hasDerivWithinAt
    have hsys : ∀ j : Fin (N + p + 1),
        (0 : ℂ) = ∑ u : Fin (N + p + 1), d u *
          BandOperator.hankelEntry 1 p (momentSeqL2Fin p N (b t)) (N + p - u.1) j.1 := fun j ↦ by
      have hn : j.1 % p < p := Nat.mod_lt j.1 (by omega)
      have hLHS : HasDerivWithinAt
          (fun τ ↦ BandOperator.hankelEntry 1 p (momentSeqL2Fin p N (b τ)) (N + p + 1) j.1)
          (momentL2Fin p N (b t) (N + p + 1 + j.1 / p + p + 1) (j.1 % p) -
            momentL2Fin p N (b t) (j.1 % p + p + 1) (j.1 % p) *
              momentL2Fin p N (b t) (N + p + 1 + j.1 / p) (j.1 % p)) s t := by
        simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL2Fin_apply,
          ← momentL2Fin_def] using
            hasDerivWithinAt_momentL2Fin hp hN hb ht (N + p + 1 + j.1 / p) hn
      have hRHS : HasDerivWithinAt
          (fun τ ↦ ∑ u : Fin (N + p + 1), frcCTilde p N (b τ) u *
            BandOperator.hankelEntry 1 p (momentSeqL2Fin p N (b τ)) (N + p - u.1) j.1)
          (∑ u : Fin (N + p + 1), (d u *
              BandOperator.hankelEntry 1 p (momentSeqL2Fin p N (b t)) (N + p - u.1) j.1 +
            frcCTilde p N (b t) u *
              (momentL2Fin p N (b t) (N + p - u.1 + j.1 / p + p + 1) (j.1 % p) -
                momentL2Fin p N (b t) (j.1 % p + p + 1) (j.1 % p) *
                  momentL2Fin p N (b t) (N + p - u.1 + j.1 / p) (j.1 % p)))) s t :=
        HasDerivWithinAt.fun_sum fun u _ ↦ (hd u).mul (by
          simpa only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL2Fin_apply,
            ← momentL2Fin_def] using
              hasDerivWithinAt_momentL2Fin hp hN hb ht (N + p - u.1 + j.1 / p) hn)
      have hRHS' : HasDerivWithinAt
          (fun τ ↦ BandOperator.hankelEntry 1 p (momentSeqL2Fin p N (b τ)) (N + p + 1) j.1)
          _ s t :=
        hRHS.congr (fun τ hτ ↦ hankelEntry_eq_sum_frcCTilde hp (hb.ne_zero hτ) j.1)
          (hankelEntry_eq_sum_frcCTilde hp (hb.ne_zero ht) j.1)
      have heq := hasDerivWithinAt_eq_of_neBot hne hLHS hRHS'
      have hrec0 := hankelEntry_eq_sum_frcCTilde hp (hb.ne_zero ht) j.1
      have hrec1 := BandOperator.hankelEntry_row_shift_of_rowFRC zero_lt_one (by omega : 0 < p)
        (fun c ↦ by
          rw [show N + p + 1 - 1 = N + p by omega]
          exact hankelEntry_eq_sum_frcCTilde hp (hb.ne_zero ht) c)
        (p + 1) j.1
      simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, mul_one,
        momentSeqL2Fin_apply, ← momentL2Fin_def] at hrec0 hrec1
      have hrec1' : momentL2Fin p N (b t) (N + p + 1 + j.1 / p + p + 1) (j.1 % p) =
          ∑ u : Fin (N + p + 1), frcCTilde p N (b t) u *
            momentL2Fin p N (b t) (N + p - u.1 + j.1 / p + p + 1) (j.1 % p) := by
        rw [show N + p + 1 + j.1 / p + p + 1 = N + p + 1 + (p + 1) + j.1 / p by omega, hrec1]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        rw [show N + p + 1 - 1 - u.1 + (p + 1) + j.1 / p = N + p - u.1 + j.1 / p + p + 1 by omega]
      rw [Finset.sum_add_distrib] at heq
      have hcancel : ∑ u : Fin (N + p + 1), frcCTilde p N (b t) u *
          (momentL2Fin p N (b t) (N + p - u.1 + j.1 / p + p + 1) (j.1 % p) -
            momentL2Fin p N (b t) (j.1 % p + p + 1) (j.1 % p) *
              momentL2Fin p N (b t) (N + p - u.1 + j.1 / p) (j.1 % p)) =
          momentL2Fin p N (b t) (N + p + 1 + j.1 / p + p + 1) (j.1 % p) -
            momentL2Fin p N (b t) (j.1 % p + p + 1) (j.1 % p) *
              momentL2Fin p N (b t) (N + p + 1 + j.1 / p) (j.1 % p) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← hrec1', hrec0, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hcancel] at heq
      have h0 : (∑ u : Fin (N + p + 1), d u *
          BandOperator.hankelEntry 1 p (momentSeqL2Fin p N (b t)) (N + p - u.1) j.1) +
          (momentL2Fin p N (b t) (N + p + 1 + j.1 / p + p + 1) (j.1 % p) -
            momentL2Fin p N (b t) (j.1 % p + p + 1) (j.1 % p) *
              momentL2Fin p N (b t) (N + p + 1 + j.1 / p) (j.1 % p)) =
          0 + (momentL2Fin p N (b t) (N + p + 1 + j.1 / p + p + 1) (j.1 % p) -
            momentL2Fin p N (b t) (j.1 % p + p + 1) (j.1 % p) *
              momentL2Fin p N (b t) (N + p + 1 + j.1 / p) (j.1 % p)) := by
        rw [← heq, zero_add]
      exact (add_right_cancel h0).symm
    have hdv := row_system_eq_zero hdet hsys v
    simpa [hdv] using hd v
  · exact hasDerivWithinAt_zero_of_not_neBot hne

/-- Constancy of `frcCTilde` on any convex time domain `s` along a solution of the finite additive
Bogoyavlensky lattice. -/
theorem theorem4_frcCTilde_const {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p - 1 ≤ N)
    {b : ℝ → Fin (N + 1) → ℂ} {s : Set ℝ} (hs : Convex ℝ s) (hb : IsSumbFinSol p N b s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (v : Fin (N + p + 1)) :
    frcCTilde p N (b t₁) v = frcCTilde p N (b t₂) v :=
  eq_of_hasDerivWithinAt_zero_convex hs
    (fun _ ht ↦ theorem4_frcCTilde_hasDerivWithinAt_zero hp hN hb ht v) ht₁ ht₂

end FRCAndFirstIntegrals

end Papers.arxiv_2307_00288
