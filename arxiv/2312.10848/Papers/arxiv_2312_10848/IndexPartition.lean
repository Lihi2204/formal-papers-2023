module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.MPEC
public import Papers.arxiv_2312_10848.Formulation

/-!
# Active Index Partitions and Gradient Matrix for Compact SVC MPEC

Formalization of the active inequality/complementarity partitions, non-boundary active-index
identities, and constraint gradient matrix `Γ` of Section 2 and Appendix A of Qian, Li, and
Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **Active and complementarity index partitions**: `SVCProblem.ig1Set`–`ig4Set`,
   `iG1Set`–`iG6Set`, `iH1Set`–`iH6Set`, `iGH1Set`–`iGH6Set`, `Psi1Set`–`Psi3Set`,
   `Lambda1Set`–`LambdaUSet`, `Pi1Set`–`Pi3Set`, and `activeTrainMarginSet`.
2. **Active index characterization away from the validation boundary (`Proposition 2`)**:
   `psi1Set_eq_empty`, `c_pos_of_isFeasible_of_nonboundary`, `iH1Set_eq_psi2Set`–
   `iGH6Set_eq_pi3ZeroSet` (`0 < C` / non-boundary for Parts 3–4, `0 < w̄` for Parts 5–6), and
   direct non-boundary corollaries `iH3Set_eq_lambda2Set_of_nonboundary`–
   `iGH4Set_eq_lambda3EqSet_of_nonboundary`.
3. **Constraint gradient matrix `Γ` (`Proposition 3`)**: `GammaConeRowIdx`, `GammaLinRowIdx`,
   `GammaRowIdx`, `SVCProblem.gammaMatrix`, `hasRelaxedMPECMFCQ_toCompactMPEC_iff_gammaMatrix`,
   and `hasRelaxedMPECMFCQ_iff_hasMPECMFCQ_of_iGHSet_eq_empty`.
4. **Coordinate entry API**: `compactMatR_apply`, `compactMatQ_apply`, and
   `SVCProblem.compactMatP_C`–`SVCProblem.compactMatP_gamma`.

## Main declarations

- `Papers.arxiv_2312_10848.SVCProblem.activeTrainMarginSet`
- `Papers.arxiv_2312_10848.SVCProblem.psi1Set_eq_empty`
- `Papers.arxiv_2312_10848.SVCProblem.c_pos_of_isFeasible_of_nonboundary`
- `Papers.arxiv_2312_10848.SVCProblem.iG3Set_eq_lambda3Set_union_lambdaUSet`
- `Papers.arxiv_2312_10848.SVCProblem.iGH5Set_eq_pi1ZeroSet`
- `Papers.arxiv_2312_10848.SVCProblem.gammaMatrix`
- `Papers.arxiv_2312_10848.SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_iff_gammaMatrix`
- `Papers.arxiv_2312_10848.SVCProblem.hasRelaxedMPECMFCQ_iff_hasMPECMFCQ_of_iGHSet_eq_empty`

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.10848`, Section 2 and
Appendix A):

- `\label{eq23}` and partitions (lines 1513–1567): `SVCProblem.ig1Set`–`ig4Set`,
  `SVCProblem.igSet_toCompactMPEC_eq`, `SVCProblem.iG1Set`–`iGH6Set`,
  `SVCProblem.iGSet_toCompactMPEC_eq`, `SVCProblem.iHSet_toCompactMPEC_eq`,
  `SVCProblem.iGHSet_toCompactMPEC_eq`, `SVCProblem.Psi1Set`–`Pi3PosSet`.
- Proposition 2 (`\label{prop1}`, lines 1590–1611): `SVCProblem.psi1Set_eq_empty`,
  `SVCProblem.c_pos_of_isFeasible_of_nonboundary`,
  `SVCProblem.iH1Set_eq_psi2Set`–`SVCProblem.iGH6Set_eq_pi3ZeroSet`,
  `SVCProblem.iH3Set_eq_lambda2Set_of_nonboundary`–
  `SVCProblem.iGH4Set_eq_lambda3EqSet_of_nonboundary`.
- Proposition 3 (`\label{pro5}`, lines 1623–1771): `GammaConeRowIdx`, `GammaLinRowIdx`,
  `GammaRowIdx`, `SVCProblem.gammaMatrix`,
  `SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_iff_gammaMatrix`.

## Formalization Notes

In Proposition 2(e)–(f) (`\label{prop1}`, `main.tex:1601–1602`), the active-index identifications
`I_{GH_5} = Π_1^0` and `I_{GH_6} = Π_3^0` require `0 < w̄_j`; when `w̄_0 = 0`, `I_{GH_5} ≠ Π_1^0`
and `I_{GH_6} ≠ Π_3^0` (`exists_counterexample_prop1_zero_wbar`). For Parts (c)–(d)
(`main.tex:1599–1600`), `0 < C` follows automatically from feasibility, `0 < K`, `0 < m1`, and
validation non-boundary `x_iᵀ w^t ≠ 0` (`c_pos_of_isFeasible_of_nonboundary`); if validation
non-boundary is omitted, `0 < C` is required (`exists_counterexample_prop2_zero_C_no_nonboundary`).
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Optimization Matrix
open scoped BigOperators

/-! ### 1. Active Inequality and Complementarity Index Sets -/

section IndexSets
namespace SVCProblem
variable {K n m1 m2 : ℕ}

/-- Active lower box index set `I_{g_1}` (`C = C_lb`). -/
def ig1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (MPECIneqIdx n) :=
  {j | j = .cLower ∧ v .C = P.cLb}

/-- Active upper box index set `I_{g_2}` (`C = C_ub`). -/
def ig2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (MPECIneqIdx n) :=
  {j | j = .cUpper ∧ v .C = P.cUb}

/-- Active lower feature-bound index set `I_{g_3}` (`w̄_k = (w̄_lb)_k`). -/
def ig3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (MPECIneqIdx n) :=
  {j | ∃ k, j = .wbarLower k ∧ v (.wbar k) = P.wbarLb k}

/-- Active upper feature-bound index set `I_{g_4}` (`w̄_k = (w̄_ub)_k`). -/
def ig4Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (MPECIneqIdx n) :=
  {j | ∃ k, j = .wbarUpper k ∧ v (.wbar k) = P.wbarUb k}

/-- Decomposition of `I_g` into `I_{g_1} ∪ I_{g_2} ∪ I_{g_3} ∪ I_{g_4}`. -/
theorem igSet_toCompactMPEC_eq (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.igSet v = P.ig1Set v ∪ P.ig2Set v ∪ P.ig3Set v ∪ P.ig4Set v := by
  ext j; cases j <;> simp only [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cUpper,
    toCompactMPEC_ineqCon_cLower, toCompactMPEC_ineqCon_wbarUpper, toCompactMPEC_ineqCon_wbarLower,
    Set.mem_union, ig1Set, ig2Set, ig3Set, ig4Set, Set.mem_ofPred_eq, reduceCtorEq, false_and,
    exists_false, or_false, false_or, true_and, MPECIneqIdx.wbarUpper.injEq,
    MPECIneqIdx.wbarLower.injEq, exists_eq_left', sub_eq_zero] <;> exact eq_comm

/-- Strictly active `G`-complementarity index set `I_{G_1}` for Part 1. -/
def iG1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | MPECCompIdx.part1 p.1 p.2 ∈ P.toCompactMPEC.iGSet v}

/-- Strictly active `G`-complementarity index set `I_{G_2}` for Part 2. -/
def iG2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | MPECCompIdx.part2 p.1 p.2 ∈ P.toCompactMPEC.iGSet v}

/-- Strictly active `G`-complementarity index set `I_{G_3}` for Part 3. -/
def iG3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iGSet v}

/-- Strictly active `G`-complementarity index set `I_{G_4}` for Part 4. -/
def iG4Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iGSet v}

/-- Strictly active `G`-complementarity index set `I_{G_5}` for Part 5. -/
def iG5Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | MPECCompIdx.part5 p.1 p.2 ∈ P.toCompactMPEC.iGSet v}

/-- Strictly active `G`-complementarity index set `I_{G_6}` for Part 6. -/
def iG6Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | MPECCompIdx.part6 p.1 p.2 ∈ P.toCompactMPEC.iGSet v}

/-- Strictly active `H`-complementarity index set `I_{H_1}` for Part 1. -/
def iH1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | MPECCompIdx.part1 p.1 p.2 ∈ P.toCompactMPEC.iHSet v}

/-- Strictly active `H`-complementarity index set `I_{H_2}` for Part 2. -/
def iH2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | MPECCompIdx.part2 p.1 p.2 ∈ P.toCompactMPEC.iHSet v}

/-- Strictly active `H`-complementarity index set `I_{H_3}` for Part 3. -/
def iH3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iHSet v}

/-- Strictly active `H`-complementarity index set `I_{H_4}` for Part 4. -/
def iH4Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iHSet v}

/-- Strictly active `H`-complementarity index set `I_{H_5}` for Part 5. -/
def iH5Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | MPECCompIdx.part5 p.1 p.2 ∈ P.toCompactMPEC.iHSet v}

/-- Strictly active `H`-complementarity index set `I_{H_6}` for Part 6. -/
def iH6Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | MPECCompIdx.part6 p.1 p.2 ∈ P.toCompactMPEC.iHSet v}

/-- Biactive complementarity index set `I_{GH_1}` for Part 1. -/
def iGH1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | MPECCompIdx.part1 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v}

/-- Biactive complementarity index set `I_{GH_2}` for Part 2. -/
def iGH2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | MPECCompIdx.part2 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v}

/-- Biactive complementarity index set `I_{GH_3}` for Part 3. -/
def iGH3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v}

/-- Biactive complementarity index set `I_{GH_4}` for Part 4. -/
def iGH4Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v}

/-- Biactive complementarity index set `I_{GH_5}` for Part 5. -/
def iGH5Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | MPECCompIdx.part5 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v}

/-- Biactive complementarity index set `I_{GH_6}` for Part 6. -/
def iGH6Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | MPECCompIdx.part6 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v}

/-- Validation complementarity partition subset `Ψ_1`. -/
def Psi1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | 0 ≤ v (.zeta p.1 p.2) ∧ v (.zeta p.1 p.2) < 1 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0}

/-- Validation complementarity partition subset `Ψ_1^0` (`ζ = 0`). -/
def Psi1ZeroSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | v (.zeta p.1 p.2) = 0 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0}

/-- Validation complementarity partition subset `Ψ_1^+` (`0 < ζ < 1`). -/
def Psi1PosSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | 0 < v (.zeta p.1 p.2) ∧ v (.zeta p.1 p.2) < 1 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0}

/-- Validation complementarity partition subset `Ψ_2` (`ζ = 0, z = 0`, positive margin). -/
def Psi2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | v (.zeta p.1 p.2) = 0 ∧
    0 < P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) ∧ v (.z p.1 p.2) = 0}

/-- Validation complementarity partition subset `Ψ_3` (`ζ = 1, z > 0`). -/
def Psi3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m1) :=
  {p | v (.zeta p.1 p.2) = 1 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ 0 < v (.z p.1 p.2)}

/-- Training complementarity partition subset `Λ_1` (`α = 0, ξ = 0`, on margin hyperplane). -/
def Lambda1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | v (.alpha p.1 p.2) = 0 ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0}

/-- Training complementarity partition subset `Λ_2` (`α = 0, ξ = 0`, strictly outside margin). -/
def Lambda2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | v (.alpha p.1 p.2) = 0 ∧
    0 < P.yTrain p.1 p.2 *
      (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) ∧ v (.xi p.1 p.2) = 0}

/-- Training complementarity partition subset `Λ_3` (`0 < α ≤ C, ξ = 0`, support vectors). -/
def Lambda3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | 0 < v (.alpha p.1 p.2) ∧ v (.alpha p.1 p.2) ≤ v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0}

/-- Training complementarity partition subset `Λ_3^+` (`0 < α < C, ξ = 0`). -/
def Lambda3PosSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | 0 < v (.alpha p.1 p.2) ∧ v (.alpha p.1 p.2) < v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0}

/-- Training complementarity partition subset `Λ_3^c` (`α = C, ξ = 0`). -/
def Lambda3EqSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | v (.alpha p.1 p.2) = v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0}

/-- Training complementarity partition subset `Λ_u` (`α = C, ξ > 0`, margin-violating vectors). -/
def LambdaUSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin m2) :=
  {p | v (.alpha p.1 p.2) = v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ 0 < v (.xi p.1 p.2)}

/-- Union `Λ_1 ∪ Λ_3` of training points lying on the margin hyperplanes `y_i x_iᵀ w^t = 1`. -/
def activeTrainMarginSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    Set (Fin K × Fin m2) := P.Lambda1Set v ∪ P.Lambda3Set v

/-- Feature-bound partition subset `Π_1` (`w^t_j = -w̄_j < w̄_j, β^t_j ≥ 0, γ^t_j = 0`). -/
def Pi1Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) = P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    0 ≤ v (.beta p.1 p.2) ∧ v (.gamma p.1 p.2) = 0}

/-- Feature-bound partition subset `Π_1^0` (`w^t_j = -w̄_j < w̄_j, β^t_j = 0, γ^t_j = 0`). -/
def Pi1ZeroSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) = P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ v (.gamma p.1 p.2) = 0}

/-- Feature-bound partition subset `Π_1^+` (`w^t_j = -w̄_j < w̄_j, β^t_j > 0, γ^t_j = 0`). -/
def Pi1PosSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) = P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    0 < v (.beta p.1 p.2) ∧ v (.gamma p.1 p.2) = 0}

/-- Feature-bound partition subset `Π_2` (`-w̄_j < w^t_j < w̄_j, β^t_j = 0, γ^t_j = 0`). -/
def Pi2Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ v (.gamma p.1 p.2) = 0}

/-- Feature-bound partition subset `Π_3` (`-w̄_j < w^t_j = w̄_j, β^t_j = 0, γ^t_j ≥ 0`). -/
def Pi3Set (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 = v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ 0 ≤ v (.gamma p.1 p.2)}

/-- Feature-bound partition subset `Π_3^0` (`-w̄_j < w^t_j = w̄_j, β^t_j = 0, γ^t_j = 0`). -/
def Pi3ZeroSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 = v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ v (.gamma p.1 p.2) = 0}

/-- Feature-bound partition subset `Π_3^+` (`-w̄_j < w^t_j = w̄_j, β^t_j = 0, γ^t_j > 0`). -/
def Pi3PosSet (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Set (Fin K × Fin n) :=
  {p | -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 = v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ 0 < v (.gamma p.1 p.2)}

section MemIff
variable (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)

@[simp, grind =] lemma mem_ig1Set_iff (j : MPECIneqIdx n) :
    j ∈ P.ig1Set v ↔ j = .cLower ∧ v .C = P.cLb := by simp [ig1Set]
@[simp, grind =] lemma mem_ig2Set_iff (j : MPECIneqIdx n) :
    j ∈ P.ig2Set v ↔ j = .cUpper ∧ v .C = P.cUb := by simp [ig2Set]
@[simp, grind =] lemma mem_ig3Set_iff (j : MPECIneqIdx n) :
    j ∈ P.ig3Set v ↔ ∃ k, j = .wbarLower k ∧ v (.wbar k) = P.wbarLb k := by simp [ig3Set]
@[simp, grind =] lemma mem_ig4Set_iff (j : MPECIneqIdx n) :
    j ∈ P.ig4Set v ↔ ∃ k, j = .wbarUpper k ∧ v (.wbar k) = P.wbarUb k := by simp [ig4Set]

@[simp, grind =] lemma mem_iG1Set_iff (p : Fin K × Fin m1) : p ∈ P.iG1Set v ↔
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ 0 < v (.zeta p.1 p.2) := by simp [iG1Set]
@[simp, grind =] lemma mem_iG2Set_iff (p : Fin K × Fin m1) :
    p ∈ P.iG2Set v ↔ 1 - v (.zeta p.1 p.2) = 0 ∧ 0 < v (.z p.1 p.2) := by simp [iG2Set]
@[simp, grind =] lemma mem_iG3Set_iff (p : Fin K × Fin m2) : p ∈ P.iG3Set v ↔
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ 0 < v (.alpha p.1 p.2) := by simp [iG3Set]
@[simp, grind =] lemma mem_iG4Set_iff (p : Fin K × Fin m2) :
    p ∈ P.iG4Set v ↔ v .C - v (.alpha p.1 p.2) = 0 ∧ 0 < v (.xi p.1 p.2) := by simp [iG4Set]
@[simp, grind =] lemma mem_iG5Set_iff (p : Fin K × Fin n) : p ∈ P.iG5Set v ↔
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 + v (.wbar p.2) = 0 ∧
      0 < v (.beta p.1 p.2) := by simp [iG5Set]
@[simp, grind =] lemma mem_iG6Set_iff (p : Fin K × Fin n) : p ∈ P.iG6Set v ↔
    -P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 + v (.wbar p.2) = 0 ∧
      0 < v (.gamma p.1 p.2) := by simp [iG6Set]
@[simp, grind =] lemma mem_iH1Set_iff (p : Fin K × Fin m1) : p ∈ P.iH1Set v ↔
    0 < P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) ∧ v (.zeta p.1 p.2) = 0 := by simp [iH1Set]
@[simp, grind =] lemma mem_iH2Set_iff (p : Fin K × Fin m1) :
    p ∈ P.iH2Set v ↔ 0 < 1 - v (.zeta p.1 p.2) ∧ v (.z p.1 p.2) = 0 := by simp [iH2Set]
@[simp, grind =] lemma mem_iH3Set_iff (p : Fin K × Fin m2) : p ∈ P.iH3Set v ↔
    0 < P.yTrain p.1 p.2 *
      (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) ∧ v (.alpha p.1 p.2) = 0 := by simp [iH3Set]
@[simp, grind =] lemma mem_iH4Set_iff (p : Fin K × Fin m2) :
    p ∈ P.iH4Set v ↔ 0 < v .C - v (.alpha p.1 p.2) ∧ v (.xi p.1 p.2) = 0 := by simp [iH4Set]
@[simp, grind =] lemma mem_iH5Set_iff (p : Fin K × Fin n) : p ∈ P.iH5Set v ↔
    0 < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 + v (.wbar p.2) ∧
      v (.beta p.1 p.2) = 0 := by simp [iH5Set]
@[simp, grind =] lemma mem_iH6Set_iff (p : Fin K × Fin n) : p ∈ P.iH6Set v ↔
    0 < -P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 + v (.wbar p.2) ∧
      v (.gamma p.1 p.2) = 0 := by simp [iH6Set]
@[simp, grind =] lemma mem_iGH1Set_iff (p : Fin K × Fin m1) : p ∈ P.iGH1Set v ↔
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.zeta p.1 p.2) = 0 := by simp [iGH1Set]
@[simp, grind =] lemma mem_iGH2Set_iff (p : Fin K × Fin m1) :
    p ∈ P.iGH2Set v ↔ 1 - v (.zeta p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0 := by simp [iGH2Set]
@[simp, grind =] lemma mem_iGH3Set_iff (p : Fin K × Fin m2) : p ∈ P.iGH3Set v ↔
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.alpha p.1 p.2) = 0 := by simp [iGH3Set]
@[simp, grind =] lemma mem_iGH4Set_iff (p : Fin K × Fin m2) :
    p ∈ P.iGH4Set v ↔ v .C - v (.alpha p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0 := by simp [iGH4Set]
@[simp, grind =] lemma mem_iGH5Set_iff (p : Fin K × Fin n) : p ∈ P.iGH5Set v ↔
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 + v (.wbar p.2) = 0 ∧
      v (.beta p.1 p.2) = 0 := by simp [iGH5Set]
@[simp, grind =] lemma mem_iGH6Set_iff (p : Fin K × Fin n) : p ∈ P.iGH6Set v ↔
    -P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 + v (.wbar p.2) = 0 ∧
      v (.gamma p.1 p.2) = 0 := by simp [iGH6Set]

@[simp, grind =] lemma mem_psi1Set_iff (p : Fin K × Fin m1) : p ∈ P.Psi1Set v ↔
    0 ≤ v (.zeta p.1 p.2) ∧ v (.zeta p.1 p.2) < 1 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi1ZeroSet_iff (p : Fin K × Fin m1) : p ∈ P.Psi1ZeroSet v ↔
    v (.zeta p.1 p.2) = 0 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi1PosSet_iff (p : Fin K × Fin m1) : p ∈ P.Psi1PosSet v ↔
    0 < v (.zeta p.1 p.2) ∧ v (.zeta p.1 p.2) < 1 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ v (.z p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi2Set_iff (p : Fin K × Fin m1) : p ∈ P.Psi2Set v ↔
    v (.zeta p.1 p.2) = 0 ∧
    0 < P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) ∧ v (.z p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi3Set_iff (p : Fin K × Fin m1) : p ∈ P.Psi3Set v ↔
    v (.zeta p.1 p.2) = 1 ∧
    P.yVal p.1 p.2 * (P.xVal p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) +
      v (.z p.1 p.2) = 0 ∧ 0 < v (.z p.1 p.2) := Iff.rfl

@[simp, grind =] lemma mem_lambda1Set_iff (p : Fin K × Fin m2) : p ∈ P.Lambda1Set v ↔
    v (.alpha p.1 p.2) = 0 ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda2Set_iff (p : Fin K × Fin m2) : p ∈ P.Lambda2Set v ↔
    v (.alpha p.1 p.2) = 0 ∧
    0 < P.yTrain p.1 p.2 *
      (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) ∧ v (.xi p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda3Set_iff (p : Fin K × Fin m2) : p ∈ P.Lambda3Set v ↔
    0 < v (.alpha p.1 p.2) ∧ v (.alpha p.1 p.2) ≤ v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda3PosSet_iff (p : Fin K × Fin m2) : p ∈ P.Lambda3PosSet v ↔
    0 < v (.alpha p.1 p.2) ∧ v (.alpha p.1 p.2) < v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda3EqSet_iff (p : Fin K × Fin m2) : p ∈ P.Lambda3EqSet v ↔
    v (.alpha p.1 p.2) = v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ v (.xi p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambdaUSet_iff (p : Fin K × Fin m2) : p ∈ P.LambdaUSet v ↔
    v (.alpha p.1 p.2) = v .C ∧
    P.yTrain p.1 p.2 * (P.xTrain p.1 p.2 ⬝ᵥ P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1)) -
      1 + v (.xi p.1 p.2) = 0 ∧ 0 < v (.xi p.1 p.2) := Iff.rfl
@[simp, grind =] lemma mem_activeTrainMarginSet_iff (p : Fin K × Fin m2) :
    p ∈ P.activeTrainMarginSet v ↔ p ∈ P.Lambda1Set v ∨ p ∈ P.Lambda3Set v := Iff.rfl

@[simp, grind =] lemma mem_pi1Set_iff (p : Fin K × Fin n) : p ∈ P.Pi1Set v ↔
    -v (.wbar p.2) = P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    0 ≤ v (.beta p.1 p.2) ∧ v (.gamma p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_pi1ZeroSet_iff (p : Fin K × Fin n) : p ∈ P.Pi1ZeroSet v ↔
    -v (.wbar p.2) = P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ v (.gamma p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_pi1PosSet_iff (p : Fin K × Fin n) : p ∈ P.Pi1PosSet v ↔
    -v (.wbar p.2) = P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    0 < v (.beta p.1 p.2) ∧ v (.gamma p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_pi2Set_iff (p : Fin K × Fin n) : p ∈ P.Pi2Set v ↔
    -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 < v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ v (.gamma p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_pi3Set_iff (p : Fin K × Fin n) : p ∈ P.Pi3Set v ↔
    -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 = v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ 0 ≤ v (.gamma p.1 p.2) := Iff.rfl
@[simp, grind =] lemma mem_pi3ZeroSet_iff (p : Fin K × Fin n) : p ∈ P.Pi3ZeroSet v ↔
    -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 = v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ v (.gamma p.1 p.2) = 0 := Iff.rfl
@[simp, grind =] lemma mem_pi3PosSet_iff (p : Fin K × Fin n) : p ∈ P.Pi3PosSet v ↔
    -v (.wbar p.2) < P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 ∧
    P.wHat p.1 (v.alpha p.1) (v.beta p.1) (v.gamma p.1) p.2 = v (.wbar p.2) ∧
    v (.beta p.1 p.2) = 0 ∧ 0 < v (.gamma p.1 p.2) := Iff.rfl

end MemIff

/-- Decomposition of `P.toCompactMPEC.iGSet v` across Parts 1–6. -/
theorem iGSet_toCompactMPEC_eq (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.iGSet v =
      (Function.uncurry MPECCompIdx.part1 '' P.iG1Set v) ∪
      (Function.uncurry MPECCompIdx.part2 '' P.iG2Set v) ∪
      (Function.uncurry MPECCompIdx.part3 '' P.iG3Set v) ∪
      (Function.uncurry MPECCompIdx.part4 '' P.iG4Set v) ∪
      (Function.uncurry MPECCompIdx.part5 '' P.iG5Set v) ∪
      (Function.uncurry MPECCompIdx.part6 '' P.iG6Set v) := by
  ext c; cases c <;> simp [Function.uncurry, iG1Set, iG2Set, iG3Set, iG4Set, iG5Set, iG6Set]

/-- Decomposition of `P.toCompactMPEC.iHSet v` across Parts 1–6. -/
theorem iHSet_toCompactMPEC_eq (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.iHSet v =
      (Function.uncurry MPECCompIdx.part1 '' P.iH1Set v) ∪
      (Function.uncurry MPECCompIdx.part2 '' P.iH2Set v) ∪
      (Function.uncurry MPECCompIdx.part3 '' P.iH3Set v) ∪
      (Function.uncurry MPECCompIdx.part4 '' P.iH4Set v) ∪
      (Function.uncurry MPECCompIdx.part5 '' P.iH5Set v) ∪
      (Function.uncurry MPECCompIdx.part6 '' P.iH6Set v) := by
  ext c; cases c <;> simp [Function.uncurry, iH1Set, iH2Set, iH3Set, iH4Set, iH5Set, iH6Set]

/-- Decomposition of `P.toCompactMPEC.iGHSet v` across Parts 1–6. -/
theorem iGHSet_toCompactMPEC_eq (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.iGHSet v =
      (Function.uncurry MPECCompIdx.part1 '' P.iGH1Set v) ∪
      (Function.uncurry MPECCompIdx.part2 '' P.iGH2Set v) ∪
      (Function.uncurry MPECCompIdx.part3 '' P.iGH3Set v) ∪
      (Function.uncurry MPECCompIdx.part4 '' P.iGH4Set v) ∪
      (Function.uncurry MPECCompIdx.part5 '' P.iGH5Set v) ∪
      (Function.uncurry MPECCompIdx.part6 '' P.iGH6Set v) := by
  ext c; cases c <;> simp [Function.uncurry, iGH1Set, iGH2Set, iGH3Set, iGH4Set, iGH5Set, iGH6Set]

end SVCProblem
end IndexSets

/-! ### 2. Active Index Identities -/

section Prop1
namespace SVCProblem
variable {K n m1 m2 : ℕ}

private lemma yVal_mul_ne_zero (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) (t : Fin K) (i : Fin m1) :
    P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) ≠ 0 :=
  mul_ne_zero (by rcases P.yVal_pm t i with h | h <;> rw [h] <;> norm_num) (hnb t i)

private lemma comp_or (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (c : MPECCompIdx K n m1 m2) :
    P.toCompactMPEC.compG c v = 0 ∨ P.toCompactMPEC.compH c v = 0 := mul_eq_zero.mp (hv.2.2.2 c)

/-- Under the validation non-boundary condition, `Ψ_1 = ∅`. -/
theorem psi1Set_eq_empty (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.Psi1Set v = ∅ := by
  ext ⟨t, i⟩; simp only [mem_psi1Set_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ _ hsum hz ↦ P.yVal_mul_ne_zero hnb t i (by linarith)

/-- Part 1 strictly active `H`-index characterization: `I_{H_1} = Ψ_2`. -/
theorem iH1Set_eq_psi2Set (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) : P.iH1Set v = P.Psi2Set v := by
  ext ⟨t, i⟩; simp only [mem_iH1Set_iff, mem_psi2Set_iff]
  refine ⟨fun ⟨hp, hζ⟩ ↦ ⟨hζ, hp, ?_⟩, fun ⟨hζ, hp, _⟩ ↦ ⟨hp, hζ⟩⟩
  simpa using (P.comp_or hv (.part2 t i)).resolve_left (by simp; linarith)

/-- Part 1 strictly active `G`-index characterization: `I_{G_1} = Ψ_3`. -/
theorem iG1Set_eq_psi3Set (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iG1Set v = P.Psi3Set v := by
  ext ⟨t, i⟩; simp only [mem_iG1Set_iff, mem_psi3Set_iff]
  refine ⟨fun ⟨hsum, _⟩ ↦ ?_, fun ⟨hζ, hsum, _⟩ ↦ ⟨hsum, by linarith⟩⟩
  have hz : 0 < v (.z t i) := lt_of_le_of_ne (by simpa using hv.2.2.1 (.part2 t i))
    fun hz0 ↦ P.yVal_mul_ne_zero hnb t i (by linarith)
  have h1 := (P.comp_or hv (.part2 t i)).resolve_right (by simpa using hz.ne')
  simp only [toCompactMPEC_compG_part2] at h1; exact ⟨by linarith, hsum, hz⟩

/-- Part 1 biactive index characterization: `I_{GH_1} = ∅`. -/
theorem iGH1Set_eq_empty (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iGH1Set v = ∅ := by
  ext ⟨t, i⟩; simp only [mem_iGH1Set_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hsum hζ; have hz := (P.comp_or hv (.part2 t i)).resolve_left (by simp; linarith)
  simp only [toCompactMPEC_compH_part2] at hz; exact P.yVal_mul_ne_zero hnb t i (by linarith)

/-- Part 2 strictly active `H`-index characterization: `I_{H_2} = Ψ_2`. -/
theorem iH2Set_eq_psi2Set (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iH2Set v = P.Psi2Set v := by
  ext ⟨t, i⟩; simp only [mem_iH2Set_iff, mem_psi2Set_iff]
  refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun ⟨hζ, _, hz⟩ ↦ ⟨by linarith, hz⟩⟩
  have hpos : 0 < P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) +
      v (.z t i) := lt_of_le_of_ne (by simpa using hv.2.1 (.part1 t i))
    fun h0 ↦ P.yVal_mul_ne_zero hnb t i (by linarith)
  exact ⟨by simpa using (P.comp_or hv (.part1 t i)).resolve_left (by simpa using hpos.ne'),
    hpos, hz⟩

/-- Part 2 strictly active `G`-index characterization: `I_{G_2} = Ψ_3`. -/
theorem iG2Set_eq_psi3Set (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) : P.iG2Set v = P.Psi3Set v := by
  ext ⟨t, i⟩; simp only [mem_iG2Set_iff, mem_psi3Set_iff]
  refine ⟨fun ⟨h1, hz⟩ ↦ ⟨by linarith, ?_, hz⟩, fun ⟨hζ, _, hz⟩ ↦ ⟨by linarith, hz⟩⟩
  simpa using (P.comp_or hv (.part1 t i)).resolve_right (by simp; linarith)

/-- Part 2 biactive index characterization: `I_{GH_2} = ∅`. -/
theorem iGH2Set_eq_empty (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iGH2Set v = ∅ := by
  ext ⟨t, i⟩; simp only [mem_iGH2Set_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 hz; have hg := (P.comp_or hv (.part1 t i)).resolve_right (by simp; linarith)
  simp only [toCompactMPEC_compG_part1] at hg; exact P.yVal_mul_ne_zero hnb t i (by linarith)

/-- Decomposition `Λ_3 = Λ_3^+ ∪ Λ_3^c` when `0 < C`. -/
theorem lambda3Set_eq_union (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hC : 0 < v .C) : P.Lambda3Set v = P.Lambda3PosSet v ∪ P.Lambda3EqSet v := by
  ext ⟨t, i⟩; simp only [mem_lambda3Set_iff, mem_lambda3PosSet_iff, mem_lambda3EqSet_iff,
    Set.mem_union]
  exact ⟨fun ⟨hp, hle, hm, hξ⟩ ↦ (lt_or_eq_of_le hle).imp (⟨hp, ·, hm, hξ⟩) (⟨·, hm, hξ⟩),
    fun h ↦ h.elim (fun ⟨hp, hlt, hm, hξ⟩ ↦ ⟨hp, hlt.le, hm, hξ⟩)
      (fun ⟨heq, hm, hξ⟩ ↦ ⟨heq ▸ hC, heq.le, hm, hξ⟩)⟩

/-- Part 3 strictly active `H`-index characterization: `I_{H_3} = Λ_2` when `0 < C`. -/
theorem iH3Set_eq_lambda2Set (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hC : 0 < v .C) : P.iH3Set v = P.Lambda2Set v := by
  ext ⟨t, i⟩; simp only [mem_iH3Set_iff, mem_lambda2Set_iff]
  refine ⟨fun ⟨hp, hα⟩ ↦ ⟨hα, hp, ?_⟩, fun ⟨hα, hp, _⟩ ↦ ⟨hp, hα⟩⟩
  simpa using (P.comp_or hv (.part4 t i)).resolve_left (by simp; linarith)

/-- Part 3 strictly active `G`-index characterization: `I_{G_3} = Λ_3 ∪ Λ_u` when `0 < C`. -/
theorem iG3Set_eq_lambda3Set_union_lambdaUSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hC : 0 < v .C) :
    P.iG3Set v = P.Lambda3Set v ∪ P.LambdaUSet v := by
  ext ⟨t, i⟩; simp only [mem_iG3Set_iff, mem_lambda3Set_iff, mem_lambdaUSet_iff, Set.mem_union]
  refine ⟨fun ⟨hm, hα⟩ ↦ ?_,
    fun h ↦ h.elim (fun ⟨hα, _, hm, _⟩ ↦ ⟨hm, hα⟩) (fun ⟨heq, hm, _⟩ ↦ ⟨hm, heq ▸ hC⟩)⟩
  have hG4 : 0 ≤ v .C - v (.alpha t i) := by simpa using hv.2.1 (.part4 t i)
  rcases eq_or_lt_of_le (by simpa using hv.2.2.1 (.part4 t i)) with hξ0 | hξpos
  · exact Or.inl ⟨hα, by linarith, hm, hξ0.symm⟩
  · have hg := (P.comp_or hv (.part4 t i)).resolve_right (by simpa using hξpos.ne')
    simp only [toCompactMPEC_compG_part4] at hg; exact Or.inr ⟨by linarith, hm, hξpos⟩

/-- Part 3 biactive index characterization: `I_{GH_3} = Λ_1` when `0 < C`. -/
theorem iGH3Set_eq_lambda1Set (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hC : 0 < v .C) : P.iGH3Set v = P.Lambda1Set v := by
  ext ⟨t, i⟩; simp only [mem_iGH3Set_iff, mem_lambda1Set_iff]
  refine ⟨fun ⟨hm, hα⟩ ↦ ⟨hα, hm, ?_⟩, fun ⟨hα, hm, _⟩ ↦ ⟨hm, hα⟩⟩
  simpa using (P.comp_or hv (.part4 t i)).resolve_left (by simp; linarith)

/-- Part 4 strictly active `H`-index characterization: `I_{H_4} = Λ_1 ∪ Λ_2 ∪ Λ_3^+` for `0 < C`. -/
theorem iH4Set_eq (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hC : 0 < v .C) :
    P.iH4Set v = P.Lambda1Set v ∪ P.Lambda2Set v ∪ P.Lambda3PosSet v := by
  ext ⟨t, i⟩; simp only [mem_iH4Set_iff, mem_lambda1Set_iff, mem_lambda2Set_iff,
    mem_lambda3PosSet_iff, Set.mem_union]
  refine ⟨fun ⟨hCα, hξ⟩ ↦ ?_, fun h ↦ by
    rcases h with (⟨_, _, hξ⟩ | ⟨_, _, hξ⟩) | ⟨_, _, _, hξ⟩ <;> exact ⟨by linarith, hξ⟩⟩
  have hG3 : 0 ≤ P.yTrain t i *
      (P.xTrain t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t)) - 1 + v (.xi t i) := by
    simpa using hv.2.1 (.part3 t i)
  rcases eq_or_lt_of_le (by simpa using hv.2.2.1 (.part3 t i)) with hα0 | hαpos
  · exact (eq_or_lt_of_le hG3).elim (fun hm0 ↦ Or.inl (Or.inl ⟨hα0.symm, hm0.symm, hξ⟩))
      (fun hmpos ↦ Or.inl (Or.inr ⟨hα0.symm, hmpos, hξ⟩))
  · exact Or.inr ⟨hαpos, by linarith,
      by simpa using (P.comp_or hv (.part3 t i)).resolve_right (by simpa using hαpos.ne'), hξ⟩

/-- Part 4 strictly active `G`-index characterization: `I_{G_4} = Λ_u` when `0 < C`. -/
theorem iG4Set_eq_lambdaUSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hC : 0 < v .C) : P.iG4Set v = P.LambdaUSet v := by
  ext ⟨t, i⟩; simp only [mem_iG4Set_iff, mem_lambdaUSet_iff]
  refine ⟨fun ⟨hCα, hξ⟩ ↦ ⟨by linarith, ?_, hξ⟩, fun ⟨heq, _, hξ⟩ ↦ ⟨by linarith, hξ⟩⟩
  simpa using (P.comp_or hv (.part3 t i)).resolve_right (by simp; linarith)

/-- Part 4 biactive index characterization: `I_{GH_4} = Λ_3^c` when `0 < C`. -/
theorem iGH4Set_eq_lambda3EqSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hC : 0 < v .C) : P.iGH4Set v = P.Lambda3EqSet v := by
  ext ⟨t, i⟩; simp only [mem_iGH4Set_iff, mem_lambda3EqSet_iff]
  refine ⟨fun ⟨hCα, hξ⟩ ↦ ⟨by linarith, ?_, hξ⟩, fun ⟨heq, _, hξ⟩ ↦ ⟨by linarith, hξ⟩⟩
  simpa using (P.comp_or hv (.part3 t i)).resolve_right (by simp; linarith)

/-- Part 5 strictly active `H`-index characterization: `I_{H_5} = Π_2 ∪ Π_3` when `0 < w̄`. -/
theorem iH5Set_eq (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbar : ∀ j, 0 < v.wbar j) :
    P.iH5Set v = P.Pi2Set v ∪ P.Pi3Set v := by
  ext ⟨t, j⟩; simp only [mem_iH5Set_iff, mem_pi2Set_iff, mem_pi3Set_iff, Set.mem_union]
  have hwj : 0 < v (.wbar j) := hwbar j
  refine ⟨fun ⟨hlow, hβ⟩ ↦ ?_,
    fun h ↦ by rcases h with ⟨hlow, _, hβ, _⟩ | ⟨hlow, _, hβ, _⟩ <;> exact ⟨by linarith, hβ⟩⟩
  rcases lt_or_eq_of_le (show 0 ≤ -P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) by
      simpa using hv.2.1 (.part6 t j)) with hup_pos | hup_zero
  · exact Or.inl ⟨by linarith, by linarith, hβ,
      by simpa using (P.comp_or hv (.part6 t j)).resolve_left (by simpa using hup_pos.ne')⟩
  · exact Or.inr ⟨by linarith, by linarith, hβ, by simpa using hv.2.2.1 (.part6 t j)⟩

/-- Part 5 strictly active `G`-index characterization: `I_{G_5} = Π_1^+` when `0 < w̄`. -/
theorem iG5Set_eq_pi1PosSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbar : ∀ j, 0 < v.wbar j) :
    P.iG5Set v = P.Pi1PosSet v := by
  ext ⟨t, j⟩; simp only [mem_iG5Set_iff, mem_pi1PosSet_iff]
  have hwj : 0 < v (.wbar j) := hwbar j
  refine ⟨fun ⟨hlow, hβ⟩ ↦ ⟨by linarith, by linarith, hβ, ?_⟩,
    fun ⟨hlow, _, hβ, _⟩ ↦ ⟨by linarith, hβ⟩⟩
  simpa using (P.comp_or hv (.part6 t j)).resolve_left
    (by simp only [toCompactMPEC_compG_part6]; linarith)

/-- Part 5 biactive index characterization: `I_{GH_5} = Π_1^0` when `0 < w̄`. -/
theorem iGH5Set_eq_pi1ZeroSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbar : ∀ j, 0 < v.wbar j) :
    P.iGH5Set v = P.Pi1ZeroSet v := by
  ext ⟨t, j⟩; simp only [mem_iGH5Set_iff, mem_pi1ZeroSet_iff]
  have hwj : 0 < v (.wbar j) := hwbar j
  refine ⟨fun ⟨hlow, hβ⟩ ↦ ⟨by linarith, by linarith, hβ, ?_⟩,
    fun ⟨hlow, _, hβ, _⟩ ↦ ⟨by linarith, hβ⟩⟩
  simpa using (P.comp_or hv (.part6 t j)).resolve_left
    (by simp only [toCompactMPEC_compG_part6]; linarith)

/-- Part 6 strictly active `H`-index characterization: `I_{H_6} = Π_1 ∪ Π_2` when `0 < w̄`. -/
theorem iH6Set_eq (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbar : ∀ j, 0 < v.wbar j) :
    P.iH6Set v = P.Pi1Set v ∪ P.Pi2Set v := by
  ext ⟨t, j⟩; simp only [mem_iH6Set_iff, mem_pi1Set_iff, mem_pi2Set_iff, Set.mem_union]
  have hwj : 0 < v (.wbar j) := hwbar j
  refine ⟨fun ⟨hup, hγ⟩ ↦ ?_,
    fun h ↦ by rcases h with ⟨_, hup, _, hγ⟩ | ⟨_, hup, _, hγ⟩ <;> exact ⟨by linarith, hγ⟩⟩
  rcases lt_or_eq_of_le (show 0 ≤ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) by
      simpa using hv.2.1 (.part5 t j)) with hlow_pos | hlow_zero
  · exact Or.inr ⟨by linarith, by linarith,
      by simpa using (P.comp_or hv (.part5 t j)).resolve_left (by simpa using hlow_pos.ne'), hγ⟩
  · exact Or.inl ⟨by linarith, by linarith, by simpa using hv.2.2.1 (.part5 t j), hγ⟩

/-- Part 6 strictly active `G`-index characterization: `I_{G_6} = Π_3^+` when `0 < w̄`. -/
theorem iG6Set_eq_pi3PosSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbar : ∀ j, 0 < v.wbar j) :
    P.iG6Set v = P.Pi3PosSet v := by
  ext ⟨t, j⟩; simp only [mem_iG6Set_iff, mem_pi3PosSet_iff]
  have hwj : 0 < v (.wbar j) := hwbar j
  refine ⟨fun ⟨hup, hγ⟩ ↦ ⟨by linarith, by linarith, ?_, hγ⟩,
    fun ⟨_, hup, _, hγ⟩ ↦ ⟨by linarith, hγ⟩⟩
  simpa using (P.comp_or hv (.part5 t j)).resolve_left
    (by simp only [toCompactMPEC_compG_part5]; linarith)

/-- Part 6 biactive index characterization: `I_{GH_6} = Π_3^0` when `0 < w̄`. -/
theorem iGH6Set_eq_pi3ZeroSet (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbar : ∀ j, 0 < v.wbar j) :
    P.iGH6Set v = P.Pi3ZeroSet v := by
  ext ⟨t, j⟩; simp only [mem_iGH6Set_iff, mem_pi3ZeroSet_iff]
  have hwj : 0 < v (.wbar j) := hwbar j
  refine ⟨fun ⟨hup, hγ⟩ ↦ ⟨by linarith, by linarith, ?_, hγ⟩,
    fun ⟨_, hup, _, hγ⟩ ↦ ⟨by linarith, hγ⟩⟩
  simpa using (P.comp_or hv (.part5 t j)).resolve_left
    (by simp only [toCompactMPEC_compG_part5]; linarith)

/-- Under `0 < K`, `0 < m1`, and validation non-boundary `x_iᵀ w^t ≠ 0`, every feasible point of
`P.toCompactMPEC` satisfies `0 < C` (because `C = 0` forces `α = 0` and `(w^t_j)² + w̄_j (β^t_j +
γ^t_j) = 0`, hence `w^t = 0`). -/
theorem c_pos_of_isFeasible_of_nonboundary (P : SVCProblem K n m1 m2)
    (hK : 0 < K) (hm1 : 0 < m1) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    0 < v .C := by
  have hC_ge_lb : P.cLb ≤ v .C := by
    have := hv.1 .cLower; simp only [toCompactMPEC_ineqCon_cLower] at this; linarith
  refine lt_of_le_of_ne (P.cLb_nonneg.trans hC_ge_lb) fun hC0 ↦ ?_
  let t₀ : Fin K := ⟨0, hK⟩; let i₀ : Fin m1 := ⟨0, hm1⟩
  have hα0 : ∀ k : Fin m2, v (.alpha t₀ k) = 0 := fun k ↦ by
    have h1 : 0 ≤ v (.alpha t₀ k) := by simpa using hv.2.2.1 (.part3 t₀ k)
    have h2 : 0 ≤ v .C - v (.alpha t₀ k) := by simpa using hv.2.1 (.part4 t₀ k)
    linarith
  have hwbar0 : ∀ j : Fin n, 0 ≤ v (.wbar j) := fun j ↦ by
    have h1 := hv.1 (.wbarLower j)
    simp only [toCompactMPEC_ineqCon_wbarLower] at h1
    exact (P.wbarLb_nonneg j).trans (by linarith)
  have hw0 : P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) = 0 := by
    ext j
    have hwj : P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j =
        v (.beta t₀ j) - v (.gamma t₀ j) := by
      simp [wHat_apply, hα0]
    have hβ0 : 0 ≤ v (.beta t₀ j) := by simpa using hv.2.2.1 (.part5 t₀ j)
    have hγ0 : 0 ≤ v (.gamma t₀ j) := by simpa using hv.2.2.1 (.part6 t₀ j)
    have hc5 := hv.2.2.2 (.part5 t₀ j)
    have hc6 := hv.2.2.2 (.part6 t₀ j)
    simp only [toCompactMPEC_compG_part5, toCompactMPEC_compH_part5,
      toCompactMPEC_compG_part6, toCompactMPEC_compH_part6] at hc5 hc6
    have hid : (P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j) ^ 2 +
        v (.wbar j) * (v (.beta t₀ j) + v (.gamma t₀ j)) = 0 := by
      calc (P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j) ^ 2 +
              v (.wbar j) * (v (.beta t₀ j) + v (.gamma t₀ j))
          = (v (.beta t₀ j) - v (.gamma t₀ j)) ^ 2 +
              v (.wbar j) * (v (.beta t₀ j) + v (.gamma t₀ j)) := by rw [hwj]
        _ = (P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j + v (.wbar j)) * v (.beta t₀ j) +
              (-P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j + v (.wbar j)) *
                v (.gamma t₀ j) := by rw [hwj]; ring
        _ = 0 := by rw [hc5, hc6, zero_add]
    have hsq_le : (P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j) ^ 2 ≤ 0 := by
      nlinarith [hwbar0 j]
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  exact hnb t₀ i₀ (by simp [hw0])

/-- Proposition 2(c) (`I_{H_3} = Λ_2`) from feasibility and validation non-boundary (`0 < K`,
`0 < m1`), without an explicit `0 < C` hypothesis. -/
theorem iH3Set_eq_lambda2Set_of_nonboundary (P : SVCProblem K n m1 m2) (hK : 0 < K)
    (hm1 : 0 < m1) {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iH3Set v = P.Lambda2Set v :=
  P.iH3Set_eq_lambda2Set hv (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb)

/-- Proposition 2(c) (`I_{G_3} = Λ_3 ∪ Λ_u`) from feasibility and validation non-boundary
(`0 < K`, `0 < m1`), without an explicit `0 < C` hypothesis. -/
theorem iG3Set_eq_lambda3Set_union_lambdaUSet_of_nonboundary (P : SVCProblem K n m1 m2)
    (hK : 0 < K) (hm1 : 0 < m1) {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iG3Set v = P.Lambda3Set v ∪ P.LambdaUSet v :=
  P.iG3Set_eq_lambda3Set_union_lambdaUSet hv
    (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb)

/-- Proposition 2(c) (`I_{GH_3} = Λ_1`) from feasibility and validation non-boundary (`0 < K`,
`0 < m1`), without an explicit `0 < C` hypothesis. -/
theorem iGH3Set_eq_lambda1Set_of_nonboundary (P : SVCProblem K n m1 m2) (hK : 0 < K)
    (hm1 : 0 < m1) {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iGH3Set v = P.Lambda1Set v :=
  P.iGH3Set_eq_lambda1Set hv (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb)

/-- Proposition 2(d) (`I_{H_4} = Λ_1 ∪ Λ_2 ∪ Λ_3^+`) from feasibility and validation
non-boundary (`0 < K`, `0 < m1`), without an explicit `0 < C` hypothesis. -/
theorem iH4Set_eq_of_nonboundary (P : SVCProblem K n m1 m2) (hK : 0 < K) (hm1 : 0 < m1)
    {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iH4Set v = P.Lambda1Set v ∪ P.Lambda2Set v ∪ P.Lambda3PosSet v :=
  P.iH4Set_eq hv (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb)

/-- Proposition 2(d) (`I_{G_4} = Λ_u`) from feasibility and validation non-boundary (`0 < K`,
`0 < m1`), without an explicit `0 < C` hypothesis. -/
theorem iG4Set_eq_lambdaUSet_of_nonboundary (P : SVCProblem K n m1 m2) (hK : 0 < K)
    (hm1 : 0 < m1) {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iG4Set v = P.LambdaUSet v :=
  P.iG4Set_eq_lambdaUSet hv (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb)

/-- Proposition 2(d) (`I_{GH_4} = Λ_3^c`) from feasibility and validation non-boundary (`0 < K`,
`0 < m1`), without an explicit `0 < C` hypothesis. -/
theorem iGH4Set_eq_lambda3EqSet_of_nonboundary (P : SVCProblem K n m1 m2) (hK : 0 < K)
    (hm1 : 0 < m1) {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.iGH4Set v = P.Lambda3EqSet v :=
  P.iGH4Set_eq_lambda3EqSet hv (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb)

/-- Under `0 < (w̄_lb)_j` for all `j`, every feasible point of `P.toCompactMPEC` satisfies
`0 < w̄_j`. -/
theorem wbar_pos_of_isFeasible_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) (j : Fin n) :
    0 < v (.wbar j) := by
  have h := hv.1 (.wbarLower j)
  simp only [toCompactMPEC_ineqCon_wbarLower] at h
  linarith [hwbarLb j]

/-- Proposition 2(e) (`I_{H_5} = Π_2 ∪ Π_3`) from feasibility and `0 < w̄_lb`. -/
theorem iH5Set_eq_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) :
    P.iH5Set v = P.Pi2Set v ∪ P.Pi3Set v :=
  P.iH5Set_eq hv (P.wbar_pos_of_isFeasible_of_wbarLb_pos hv hwbarLb)

/-- Proposition 2(e) (`I_{G_5} = Π_1^+`) from feasibility and `0 < w̄_lb`. -/
theorem iG5Set_eq_pi1PosSet_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) :
    P.iG5Set v = P.Pi1PosSet v :=
  P.iG5Set_eq_pi1PosSet hv (P.wbar_pos_of_isFeasible_of_wbarLb_pos hv hwbarLb)

/-- Proposition 2(e) (`I_{GH_5} = Π_1^0`) from feasibility and `0 < w̄_lb`. -/
theorem iGH5Set_eq_pi1ZeroSet_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) :
    P.iGH5Set v = P.Pi1ZeroSet v :=
  P.iGH5Set_eq_pi1ZeroSet hv (P.wbar_pos_of_isFeasible_of_wbarLb_pos hv hwbarLb)

/-- Proposition 2(f) (`I_{H_6} = Π_1 ∪ Π_2`) from feasibility and `0 < w̄_lb`. -/
theorem iH6Set_eq_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) :
    P.iH6Set v = P.Pi1Set v ∪ P.Pi2Set v :=
  P.iH6Set_eq hv (P.wbar_pos_of_isFeasible_of_wbarLb_pos hv hwbarLb)

/-- Proposition 2(f) (`I_{G_6} = Π_3^+`) from feasibility and `0 < w̄_lb`. -/
theorem iG6Set_eq_pi3PosSet_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) :
    P.iG6Set v = P.Pi3PosSet v :=
  P.iG6Set_eq_pi3PosSet hv (P.wbar_pos_of_isFeasible_of_wbarLb_pos hv hwbarLb)

/-- Proposition 2(f) (`I_{GH_6} = Π_3^0`) from feasibility and `0 < w̄_lb`. -/
theorem iGH6Set_eq_pi3ZeroSet_of_wbarLb_pos (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (hwbarLb : ∀ j : Fin n, 0 < P.wbarLb j) :
    P.iGH6Set v = P.Pi3ZeroSet v :=
  P.iGH6Set_eq_pi3ZeroSet hv (P.wbar_pos_of_isFeasible_of_wbarLb_pos hv hwbarLb)

end SVCProblem
end Prop1

/-! ### 3. Gradient Matrix `Γ` and Coordinate API -/

section GammaMatrix

/-- Row index type for the conic block `V_a` (`I_g`, `I_{GH}` for `G` and `H`). -/
abbrev GammaConeRowIdx {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Type :=
  P.toCompactMPEC.igSet v ⊕ P.toCompactMPEC.iGHSet v ⊕ P.toCompactMPEC.iGHSet v

/-- Row index type for the linear block `V_b` (`I_G` for `G` and `I_H` for `H`). -/
abbrev GammaLinRowIdx {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Type :=
  P.toCompactMPEC.iGSet v ⊕ P.toCompactMPEC.iHSet v

/-- Combined row index type for the constraint gradient matrix `Γ` at `v`. -/
abbrev GammaRowIdx {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) : Type :=
  GammaConeRowIdx P v ⊕ GammaLinRowIdx P v

/-- Active constraint gradient matrix `Γ` whose rows list the active inequality and
complementarity gradients in `V_a` and `V_b`. -/
noncomputable def SVCProblem.gammaMatrix {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) : Matrix (GammaRowIdx P v) (MPECVarIdx K n m1 m2) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl (.inl j) => compactMatR K n m1 m2 j.1 c
    | .inl (.inr (.inl i)) | .inr (.inl i) => P.compactMatP i.1 c
    | .inl (.inr (.inr i)) | .inr (.inr i) => compactMatQ K n m1 m2 i.1 c

lemma SVCProblem.gammaMatrix_apply {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (r : GammaRowIdx P v) (c : MPECVarIdx K n m1 m2) :
    P.gammaMatrix v r c = match r with
      | .inl (.inl j) => compactMatR K n m1 m2 j.1 c
      | .inl (.inr (.inl i)) | .inr (.inl i) => P.compactMatP i.1 c
      | .inl (.inr (.inr i)) | .inr (.inr i) => compactMatQ K n m1 m2 i.1 c := by
  cases r with
  | inl r => rcases r with j | (i | i) <;> rfl
  | inr r => rcases r with i | i <;> rfl

/-- `P.toCompactMPEC.HasRelaxedMPECMFCQ v` is equivalent to positive linear independence of the
`V_a`-rows and `V_b`-rows of `P.gammaMatrix v`. -/
theorem SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_iff_gammaMatrix {K n m1 m2 : ℕ}
    (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    P.toCompactMPEC.HasRelaxedMPECMFCQ v ↔
      Optimization.PositiveLinearIndependent
        (fun r : GammaConeRowIdx P v ↦ P.gammaMatrix v (.inl r))
        (fun r : GammaLinRowIdx P v ↦ P.gammaMatrix v (.inr r)) := by
  let e := dotDualLinearEquiv (MPECVarIdx K n m1 m2)
  have hdot : ∀ (r : MPECVarIdx K n m1 m2 → ℝ), e r = dotDual r := fun _ ↦ rfl
  have h1 : Sum.elim (fun j : P.toCompactMPEC.igSet v ↦ fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v)
      (Sum.elim (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
        (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v)) =
      e ∘ (fun r : GammaConeRowIdx P v ↦ P.gammaMatrix v (.inl r)) := by
    ext r d; rcases r with j | (i | i)
    · rw [Sum.elim_inl, fderiv_toCompactMPEC_ineqCon, Function.comp_apply, hdot]; rfl
    · rw [Sum.elim_inr, Sum.elim_inl, fderiv_toCompactMPEC_compG, Function.comp_apply, hdot]; rfl
    · rw [Sum.elim_inr, Sum.elim_inr, fderiv_toCompactMPEC_compH, Function.comp_apply, hdot]; rfl
  have h2 : Sum.elim (fun i : P.toCompactMPEC.iGSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
      (fun i : P.toCompactMPEC.iHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v) =
      e ∘ (fun r : GammaLinRowIdx P v ↦ P.gammaMatrix v (.inr r)) := by
    ext r d; rcases r with i | i
    · rw [Sum.elim_inl, fderiv_toCompactMPEC_compG, Function.comp_apply, hdot]; rfl
    · rw [Sum.elim_inr, fderiv_toCompactMPEC_compH, Function.comp_apply, hdot]; rfl
  rw [MPEC.hasRelaxedMPECMFCQ_iff, h1, h2]
  exact Optimization.positiveLinearIndependent_comp_linearEquiv e _ _

/-- Reduced biactive index type `I_{GH_3} ⊕ I_{GH_4} ⊕ I_{GH_5} ⊕ I_{GH_6}` after eliminating
`I_{GH_1} = ∅` and `I_{GH_2} = ∅`. -/
abbrev GammaBiactiveReducedIdx {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) : Type :=
  P.iGH3Set v ⊕ P.iGH4Set v ⊕ P.iGH5Set v ⊕ P.iGH6Set v

/-- Reduced row index type for the conic block `V_a` (`I_g` and reduced `I_{GH}` for `G` and
`H`). -/
abbrev GammaConeReducedRowIdx {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) : Type :=
  P.toCompactMPEC.igSet v ⊕ GammaBiactiveReducedIdx P v ⊕ GammaBiactiveReducedIdx P v

/-- Combined reduced row index type for the constraint gradient matrix `Γ` at `v`. -/
abbrev GammaReducedRowIdx {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) : Type :=
  GammaConeReducedRowIdx P v ⊕ GammaLinRowIdx P v

/-- Embed reduced biactive indices `I_{GH_3} ⊕ I_{GH_4} ⊕ I_{GH_5} ⊕ I_{GH_6}` into
`MPECCompIdx K n m1 m2`. -/
def gammaBiactiveReducedToComp {K n m1 m2 : ℕ} {P : SVCProblem K n m1 m2}
    {v : MPECVar K n m1 m2} : GammaBiactiveReducedIdx P v → MPECCompIdx K n m1 m2
  | .inl ⟨p, _⟩ => .part3 p.1 p.2
  | .inr (.inl ⟨p, _⟩) => .part4 p.1 p.2
  | .inr (.inr (.inl ⟨p, _⟩)) => .part5 p.1 p.2
  | .inr (.inr (.inr ⟨p, _⟩)) => .part6 p.1 p.2

private lemma gammaBiactiveReducedToComp_mem {K n m1 m2 : ℕ} {P : SVCProblem K n m1 m2}
    {v : MPECVar K n m1 m2} (i : GammaBiactiveReducedIdx P v) :
    gammaBiactiveReducedToComp i ∈ P.toCompactMPEC.iGHSet v := by
  rcases i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

/-- Reduced active constraint gradient matrix `Γ` after eliminating the empty biactive blocks
`I_{GH_1}` and `I_{GH_2}`. -/
noncomputable def SVCProblem.gammaMatrixReduced {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) : Matrix (GammaReducedRowIdx P v) (MPECVarIdx K n m1 m2) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl (.inl j) => compactMatR K n m1 m2 j.1 c
    | .inl (.inr (.inl i)) => P.compactMatP (gammaBiactiveReducedToComp i) c
    | .inl (.inr (.inr i)) => compactMatQ K n m1 m2 (gammaBiactiveReducedToComp i) c
    | .inr (.inl i) => P.compactMatP i.1 c
    | .inr (.inr i) => compactMatQ K n m1 m2 i.1 c

@[simp] lemma SVCProblem.gammaMatrixReduced_apply {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (r : GammaReducedRowIdx P v) (c : MPECVarIdx K n m1 m2) :
    P.gammaMatrixReduced v r c = match r with
      | .inl (.inl j) => compactMatR K n m1 m2 j.1 c
      | .inl (.inr (.inl i)) => P.compactMatP (gammaBiactiveReducedToComp i) c
      | .inl (.inr (.inr i)) => compactMatQ K n m1 m2 (gammaBiactiveReducedToComp i) c
      | .inr (.inl i) => P.compactMatP i.1 c
      | .inr (.inr i) => compactMatQ K n m1 m2 i.1 c := by
  cases r with
  | inl r => rcases r with j | (i | i) <;> rfl
  | inr r => rcases r with i | i <;> rfl

private lemma positiveLinearIndependent_congr_left {E ι₁ ι₁' ι₂ : Type*} [AddCommMonoid E]
    [Module ℝ E] (e : ι₁ ≃ ι₁') {vA : ι₁ → E} {vA' : ι₁' → E} {vB : ι₂ → E}
    (hA : ∀ i, vA' (e i) = vA i) :
    Optimization.PositiveLinearIndependent vA vB ↔
      Optimization.PositiveLinearIndependent vA' vB := by
  have hA' : ∀ i', vA (e.symm i') = vA' i' := fun i' ↦ by
    rw [← hA (e.symm i'), e.apply_symm_apply]
  refine ⟨fun h a b ha hsum ↦ ?_, fun h a b ha hsum ↦ ?_⟩
  · let a₁ : ι₁ →₀ ℝ := Finsupp.equivMapDomain e.symm a
    have ha_nn : ∀ i, 0 ≤ a₁ i := fun i ↦ by
      rw [Finsupp.equivMapDomain_symm_apply]; exact ha (e i)
    have hsum' : a₁.sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j) = 0 := by
      simp only [a₁, Finsupp.equivMapDomain_eq_mapDomain]
      rw [Finsupp.sum_mapDomain_index (h := fun i c ↦ c • vA i)
        (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]
      simpa [hA'] using hsum
    obtain ⟨ha0, hb0⟩ := h a₁ b ha_nn hsum'
    refine ⟨Finsupp.ext fun i' ↦ ?_, hb0⟩
    have := congr_fun (congr_arg DFunLike.coe ha0) (e.symm i')
    simpa [a₁, Finsupp.equivMapDomain_symm_apply] using this
  · let a₁ : ι₁' →₀ ℝ := Finsupp.equivMapDomain e a
    have ha_nn : ∀ i', 0 ≤ a₁ i' := fun i' ↦ by
      rw [Finsupp.equivMapDomain_apply]; exact ha (e.symm i')
    have hsum' : a₁.sum (fun i' c ↦ c • vA' i') + b.sum (fun j c ↦ c • vB j) = 0 := by
      simp only [a₁, Finsupp.equivMapDomain_eq_mapDomain]
      rw [Finsupp.sum_mapDomain_index (h := fun i' c ↦ c • vA' i')
        (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]
      simpa [hA] using hsum
    obtain ⟨ha0, hb0⟩ := h a₁ b ha_nn hsum'
    refine ⟨Finsupp.ext fun i ↦ ?_, hb0⟩
    have := congr_fun (congr_arg DFunLike.coe ha0) (e i)
    simpa [a₁, Finsupp.equivMapDomain_apply] using this

/-- Proposition 3: away from the validation boundary (`x_iᵀ w^t ≠ 0`),
`I_{GH_1} = ∅` and `I_{GH_2} = ∅`, so positive linear independence of `P.gammaMatrix v` reduces to
the reduced block matrix `P.gammaMatrixReduced v`. -/
theorem SVCProblem.gammaMatrix_reduced_iff {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    Optimization.PositiveLinearIndependent
        (fun r : GammaConeRowIdx P v ↦ P.gammaMatrix v (.inl r))
        (fun r : GammaLinRowIdx P v ↦ P.gammaMatrix v (.inr r)) ↔
      Optimization.PositiveLinearIndependent
        (fun r : GammaConeReducedRowIdx P v ↦ P.gammaMatrixReduced v (.inl r))
        (fun r : GammaLinRowIdx P v ↦ P.gammaMatrixReduced v (.inr r)) := by
  have h1 : P.iGH1Set v = ∅ := P.iGH1Set_eq_empty hv hnb
  have h2 : P.iGH2Set v = ∅ := P.iGH2Set_eq_empty hv hnb
  let eGH : P.toCompactMPEC.iGHSet v ≃ GammaBiactiveReducedIdx P v :=
    { toFun := fun ⟨c, hc⟩ ↦ match c, hc with
        | .part1 t i, hc =>
          False.elim (by have : (t, i) ∈ P.iGH1Set v := hc; simp [h1] at this)
        | .part2 t i, hc =>
          False.elim (by have : (t, i) ∈ P.iGH2Set v := hc; simp [h2] at this)
        | .part3 t i, hc => .inl ⟨(t, i), hc⟩
        | .part4 t i, hc => .inr (.inl ⟨(t, i), hc⟩)
        | .part5 t j, hc => .inr (.inr (.inl ⟨(t, j), hc⟩))
        | .part6 t j, hc => .inr (.inr (.inr ⟨(t, j), hc⟩))
      invFun := fun i ↦ ⟨gammaBiactiveReducedToComp i, gammaBiactiveReducedToComp_mem i⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        cases c with
        | part1 t i =>
          exact False.elim (by have : (t, i) ∈ P.iGH1Set v := hc; simp [h1] at this)
        | part2 t i =>
          exact False.elim (by have : (t, i) ∈ P.iGH2Set v := hc; simp [h2] at this)
        | part3 t i => rfl
        | part4 t i => rfl
        | part5 t j => rfl
        | part6 t j => rfl
      right_inv := fun i ↦ by
        rcases i with ⟨⟨t, i⟩, h⟩ | ⟨⟨t, i⟩, h⟩ | ⟨⟨t, j⟩, h⟩ | ⟨⟨t, j⟩, h⟩ <;> rfl }
  let eCone : GammaConeRowIdx P v ≃ GammaConeReducedRowIdx P v :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr eGH eGH)
  have hCone : ∀ r : GammaConeRowIdx P v,
      P.gammaMatrixReduced v (.inl (eCone r)) = P.gammaMatrix v (.inl r) := fun r ↦ by
    ext c
    rcases r with j | (i | i)
    · rfl
    · have hi : gammaBiactiveReducedToComp (eGH i) = i.1 :=
        congr_arg Subtype.val (eGH.symm_apply_apply i)
      simp [eCone, P.gammaMatrix_apply, hi]
    · have hi : gammaBiactiveReducedToComp (eGH i) = i.1 :=
        congr_arg Subtype.val (eGH.symm_apply_apply i)
      simp [eCone, P.gammaMatrix_apply, hi]
  have hLin : (fun r : GammaLinRowIdx P v ↦ P.gammaMatrixReduced v (.inr r)) =
      (fun r : GammaLinRowIdx P v ↦ P.gammaMatrix v (.inr r)) := by
    ext r c
    rcases r with i | i <;> rfl
  rw [← hLin]
  exact positiveLinearIndependent_congr_left eCone hCone

/-- Under feasibility and validation non-boundary `x_iᵀ w^t ≠ 0`,
`P.toCompactMPEC.HasRelaxedMPECMFCQ v` is equivalent to positive linear independence of the
reduced matrix `P.gammaMatrixReduced v`. -/
theorem SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_iff_gammaMatrixReduced {K n m1 m2 : ℕ}
    (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2} (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    P.toCompactMPEC.HasRelaxedMPECMFCQ v ↔
      Optimization.PositiveLinearIndependent
        (fun r : GammaConeReducedRowIdx P v ↦ P.gammaMatrixReduced v (.inl r))
        (fun r : GammaLinRowIdx P v ↦ P.gammaMatrixReduced v (.inr r)) :=
  (P.hasRelaxedMPECMFCQ_toCompactMPEC_iff_gammaMatrix v).trans (P.gammaMatrix_reduced_iff hv hnb)

/-- When `P.toCompactMPEC.iGHSet v = ∅`, `HasRelaxedMPECMFCQ` and `HasMPECMFCQ` are equivalent. -/
theorem SVCProblem.hasRelaxedMPECMFCQ_iff_hasMPECMFCQ_of_iGHSet_eq_empty {K n m1 m2 : ℕ}
    (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hempty : P.toCompactMPEC.iGHSet v = ∅) :
    P.toCompactMPEC.HasRelaxedMPECMFCQ v ↔ P.toCompactMPEC.HasMPECMFCQ v := by
  classical
  have hEmpty : IsEmpty (P.toCompactMPEC.iGHSet v) :=
    ⟨fun i ↦ by have := i.2; simp [hempty] at this⟩
  let eLin : (P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx K n m1 m2)) ⊕
      (P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx K n m1 m2)) ≃
      GammaLinRowIdx P v :=
    { toFun := Sum.elim (fun i ↦ .inl ⟨i.1, by simpa [hempty] using i.2⟩)
        (fun i ↦ .inr ⟨i.1, by simpa [hempty] using i.2⟩)
      invFun := Sum.elim (fun i ↦ .inl ⟨i.1, Or.inl i.2⟩) (fun i ↦ .inr ⟨i.1, Or.inl i.2⟩)
      left_inv := fun r ↦ by rcases r with i | i <;> rfl
      right_inv := fun r ↦ by rcases r with i | i <;> rfl }
  let dg := fun j : P.toCompactMPEC.igSet v ↦ fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v
  let dGH := Sum.elim (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
    (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v)
  let dLin := Sum.elim (fun i : P.toCompactMPEC.iGSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
    (fun i : P.toCompactMPEC.iHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v)
  let dLin' := Sum.elim
    (fun i : (P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx K n m1 m2)) ↦
      fderiv ℝ (P.toCompactMPEC.compG i.1) v)
    (fun i : (P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx K n m1 m2)) ↦
      fderiv ℝ (P.toCompactMPEC.compH i.1) v)
  rw [MPEC.hasRelaxedMPECMFCQ_iff, MPEC.hasMPECMFCQ_iff,
    Optimization.positiveLinearIndependent_iff_fintype,
    Optimization.positiveLinearIndependent_iff_fintype]
  change (∀ (a : GammaConeRowIdx P v → ℝ) (b : GammaLinRowIdx P v → ℝ), (∀ i, 0 ≤ a i) →
      (∑ r, a r • Sum.elim dg dGH r) + (∑ r, b r • dLin r) = 0 → a = 0 ∧ b = 0) ↔
    (∀ (a : P.toCompactMPEC.igSet v → ℝ) (b : _ → ℝ), (∀ i, 0 ≤ a i) →
      (∑ j, a j • dg j) + (∑ r, b r • dLin' r) = 0 → a = 0 ∧ b = 0)
  refine ⟨fun h a b ha hsum ↦ ?_, fun h a b ha hsum ↦ ?_⟩
  · have hb : (∑ r, b (eLin.symm r) • dLin r) = ∑ r, b r • dLin' r := by
      rw [← Fintype.sum_equiv eLin]; intro r; rcases r with i | i <;> rfl
    obtain ⟨ha'0, hb'0⟩ := h (Sum.elim a (fun _ ↦ 0)) (fun r ↦ b (eLin.symm r))
      (fun r ↦ by rcases r with j | (i | i) <;> [exact ha j; rfl; rfl])
      (by simpa [Fintype.sum_sum_type, hb] using hsum)
    exact ⟨funext fun j ↦ congr_fun ha'0 (.inl j),
      funext fun r ↦ by simpa using congr_fun hb'0 (eLin r)⟩
  · have hb : (∑ r, b (eLin r) • dLin' r) = ∑ r, b r • dLin r := by
      rw [Fintype.sum_equiv eLin]; intro r; rcases r with i | i <;> rfl
    obtain ⟨ha'0, hb'0⟩ := h (fun j ↦ a (.inl j)) (fun r ↦ b (eLin r)) (fun j ↦ ha (.inl j))
      (by simpa [Fintype.sum_sum_type, hb] using hsum)
    refine ⟨funext fun r ↦ ?_, funext fun r ↦ by simpa using congr_fun hb'0 (eLin.symm r)⟩
    rcases r with j | (i | i) <;> [exact congr_fun ha'0 j; exact isEmptyElim i; exact isEmptyElim i]

end GammaMatrix

/-! ### 4. Coordinate Entry API for `R`, `Q`, and `P` -/

section CoordAPI

/-- Coordinate formula for `compactMatR`. -/
lemma compactMatR_apply (K n m1 m2 : ℕ) (j : MPECIneqIdx n) (idx : MPECVarIdx K n m1 m2) :
    compactMatR K n m1 m2 j idx = match j, idx with
      | .cUpper, .C => -1 | .cLower, .C => 1
      | .wbarUpper k, .wbar k' => if k = k' then -1 else 0
      | .wbarLower k, .wbar k' => if k = k' then 1 else 0
      | _, _ => 0 := rfl

/-- Coordinate formula for `compactMatQ`. -/
lemma compactMatQ_apply (K n m1 m2 : ℕ) (c : MPECCompIdx K n m1 m2) (idx : MPECVarIdx K n m1 m2) :
    compactMatQ K n m1 m2 c idx = match c, idx with
      | .part1 t i, .zeta t' i' => if t = t' ∧ i = i' then 1 else 0
      | .part2 t i, .z t' i' => if t = t' ∧ i = i' then 1 else 0
      | .part3 t i, .alpha t' i' => if t = t' ∧ i = i' then 1 else 0
      | .part4 t i, .xi t' i' => if t = t' ∧ i = i' then 1 else 0
      | .part5 t j, .beta t' j' => if t = t' ∧ j = j' then 1 else 0
      | .part6 t j, .gamma t' j' => if t = t' ∧ j = j' then 1 else 0
      | _, _ => 0 := rfl

namespace SVCProblem
variable {K n m1 m2 : ℕ}

/-- Entry of `P.compactMatP` in the `C` column. -/
lemma compactMatP_C (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) :
    P.compactMatP c .C = match c with | .part4 _ _ => 1 | _ => 0 := by
  cases c <;> rfl

/-- Entry of `P.compactMatP` in the `w̄_k` column. -/
lemma compactMatP_wbar (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (k : Fin n) :
    P.compactMatP c (.wbar k) = match c with
      | .part5 _ j | .part6 _ j => if j = k then 1 else 0
      | _ => 0 := by
  cases c <;> rfl

/-- Entry of `P.compactMatP` in the `z_{t, i}` column. -/
lemma compactMatP_z (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (t : Fin K)
    (i : Fin m1) : P.compactMatP c (.z t i) = if c = .part1 t i then 1 else 0 := by
  cases c with
  | part1 t' i' =>
    change (if t' = t ∧ i' = i then (1 : ℝ) else 0) =
      if MPECCompIdx.part1 t' i' = .part1 t i then 1 else 0
    simp only [MPECCompIdx.part1.injEq]
  | _ => rfl

/-- Entry of `P.compactMatP` in the `ζ_{t, i}` column. -/
lemma compactMatP_zeta (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (t : Fin K)
    (i : Fin m1) : P.compactMatP c (.zeta t i) = if c = .part2 t i then -1 else 0 := by
  cases c with
  | part2 t' i' =>
    change (if t' = t ∧ i' = i then (-1 : ℝ) else 0) =
      if MPECCompIdx.part2 t' i' = .part2 t i then -1 else 0
    simp only [MPECCompIdx.part2.injEq]
  | _ => rfl

/-- Entry of `P.compactMatP` in the `ξ_{t, i}` column. -/
lemma compactMatP_xi (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (t : Fin K)
    (i : Fin m2) : P.compactMatP c (.xi t i) = if c = .part3 t i then 1 else 0 := by
  cases c with
  | part3 t' i' =>
    change (if t' = t ∧ i' = i then (1 : ℝ) else 0) =
      if MPECCompIdx.part3 t' i' = .part3 t i then 1 else 0
    simp only [MPECCompIdx.part3.injEq]
  | _ => rfl

/-- Entry of `P.compactMatP` in the `α_{t', i'}` column. -/
lemma compactMatP_alpha (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (t' : Fin K)
    (i' : Fin m2) :
    P.compactMatP c (.alpha t' i') = match c with
      | .part1 t i => (P.matA * (P.matB)ᵀ) (t, i) (t', i')
      | .part3 t i => (P.matB * (P.matB)ᵀ) (t, i) (t', i')
      | .part4 t i => if t = t' ∧ i = i' then -1 else 0
      | .part5 t j => (P.matB)ᵀ (t, j) (t', i')
      | .part6 t j => -(P.matB)ᵀ (t, j) (t', i')
      | .part2 _ _ => 0 := by
  cases c <;> rfl

/-- Entry of `P.compactMatP` in the `β_{t', j'}` column. -/
lemma compactMatP_beta (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (t' : Fin K)
    (j' : Fin n) :
    P.compactMatP c (.beta t' j') = match c with
      | .part1 t i => P.matA (t, i) (t', j')
      | .part3 t i => P.matB (t, i) (t', j')
      | .part5 t j => if t = t' ∧ j = j' then 1 else 0
      | .part6 t j => if t = t' ∧ j = j' then -1 else 0
      | _ => 0 := by
  cases c <;> rfl

/-- Entry of `P.compactMatP` in the `γ_{t', j'}` column. -/
lemma compactMatP_gamma (P : SVCProblem K n m1 m2) (c : MPECCompIdx K n m1 m2) (t' : Fin K)
    (j' : Fin n) :
    P.compactMatP c (.gamma t' j') = match c with
      | .part1 t i => -P.matA (t, i) (t', j')
      | .part3 t i => -P.matB (t, i) (t', j')
      | .part5 t j => if t = t' ∧ j = j' then -1 else 0
      | .part6 t j => if t = t' ∧ j = j' then 1 else 0
      | _ => 0 := by
  cases c <;> rfl

end SVCProblem
end CoordAPI

end Papers.arxiv_2312_10848
