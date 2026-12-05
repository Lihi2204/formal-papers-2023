module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04820.BCHUnitRate
public import Papers.arxiv_2310_04820.BinarySets
public import Papers.arxiv_2310_04820.CayleyBCH
public import Papers.arxiv_2310_04820.ComputationalBlockMatrix
public import Papers.arxiv_2310_04820.ComputationalCert11
public import Papers.arxiv_2310_04820.ComputationalCert11CertsA
public import Papers.arxiv_2310_04820.ComputationalCert11CertsB
public import Papers.arxiv_2310_04820.ComputationalCert11TablesA
public import Papers.arxiv_2310_04820.ComputationalCert11TablesB
public import Papers.arxiv_2310_04820.ComputationalCert11TablesC
public import Papers.arxiv_2310_04820.ComputationalCert13
public import Papers.arxiv_2310_04820.ComputationalCert13Certs
public import Papers.arxiv_2310_04820.ComputationalCert13TablesA
public import Papers.arxiv_2310_04820.ComputationalCert13TablesB
public import Papers.arxiv_2310_04820.ComputationalCert13TablesC
public import Papers.arxiv_2310_04820.ComputationalCert7
public import Papers.arxiv_2310_04820.ComputationalEvaluators
public import Papers.arxiv_2310_04820.ComputationalRankTheory
public import Papers.arxiv_2310_04820.ComputationalUnitRate
public import Papers.arxiv_2310_04820.Errata
public import Papers.arxiv_2310_04820.PolynomialRank
public import Papers.arxiv_2310_04820.StorageCodes

/-!
# The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate

Root module exporting the formalization of Haihua Deng, Hexiang Huang, Guobiao Weng, and
Qing Xiang, *"The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate"*
(`arXiv:2310.04820v1`, `CC BY 4.0`) under `namespace Papers.«arxiv-2310.04820»`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `StorageCodes`: Cayley graphs, binary linear storage codes, code/matrix rates, rank stability
  under adding `J`, generalized BCH families `F_n`, and even-exponent rank invariance (`H_{2k,m}`).
- `CayleyBCH`: degree/edge counts, connectedness, and triangle-freeness criteria (`n = 2^r ± 1`).
- `BinarySets`: carryless index sets `B_s`, counts `b_s`, closed form for `N_m` (`n = 3`), and
  exponential upper bound for `N_m^{(r)}` (`n = 2^r + 1`).
- `BCHUnitRate`: evaluation matrices, `D_m^{(r)} = L R` factorization, and unit-rate proofs for the
  original BCH family (`F_3`) and generalized family `F_{2^r+1}`.
- `PolynomialRank`: Kronecker/Hadamard rank bounds, Frobenius invariance, polynomial rank, and
  sufficient unit-rate criterion `rank(d^{2^t - 1}) < 4^t`.
- `ComputationalEvaluators`, `ComputationalBlockMatrix`, `ComputationalRankTheory`: verified
  kernel evaluators and rank certificates for `polyRank (bchDiffPoly n ^ (2^t - 1)) < 4^t`.
- `ComputationalCert7`, `ComputationalCert11*`, `ComputationalCert13*`, `ComputationalUnitRate`:
  verified rank bounds (`F_7`, `F_11`, `F_13`) and Section 5 unit-rate corollary.
- `Errata`: explicit counterexamples for the two mathematical errata in `arXiv:2310.04820v1`.
-/

public section

namespace Papers.arxiv_2310_04820

end Papers.arxiv_2310_04820
