module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v2), https://arxiv.org/abs/2310.01591v2, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LerchTranscendent
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Core Definitions for Subcritical Erdős–Rényi Tree DSPL

This module defines all analytical distributions, generating functions, moments, and
approximations introduced in Barak Budnick, Ofer Biham, and Eytan Katzav,
*The distribution of shortest path lengths on trees of a given size in subcritical
Erdős–Rényi networks* (`arXiv:2310.01591v2`, Phys. Rev. E 108, 044310, 2023), Eqs. (1)–(52)
and Appendix A Eqs. (A1)–(A16).

## Source correspondence

- `erPoissonDegreeProb`: Eq. (1).
- `erTreeSizeProb`: Eq. (2).
- `erMeanTreeSize`, `erExpectedTreeCount`, `erTreeSizeVar`: Eqs. (3)–(5).
- `erGeomDSPL`, `erConnProb`, `erGeomDSPLTail`, `erGeomMeanDist`, `erGeomVarDist`:
  Eqs. (8)–(12).
- `erPairTreeSizeProb`, `erExpectedTreePairs`: Eqs. (14)–(17).
- `treeDSPL`, `treeDSPLTail`: Eqs. (24) and (32).
- `erExpectedTreeCountOfSize`: Eqs. (33)–(34).
- `cumTreeDSPL`: Eq. (35).
- `treeDSPLMGF`, `treeDSPLMean`, `treeDSPLSecondMoment`, `treeDSPLVar`:
  Eqs. (37)–(42).
- `cumTreeDSPLMean`, `cumTreeDSPLLerchApprox`: Eqs. (48) and (51).
- `erTreeSizeGenFun`: Eq. (A1).
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2310_01591

/-! ### Section I: Degree, Tree-Size, and Overall Subcritical DSPL Definitions -/

/-- Poisson asymptotic degree distribution $P(K = k) = e^{-c} c^k / k!$ in Erdős–Rényi networks
with mean degree $c$ (Eq. 1). -/
noncomputable def erPoissonDegreeProb (c : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-c) * c ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `erPoissonDegreeProb`. -/
theorem erPoissonDegreeProb_def (c : ℝ) (k : ℕ) :
    erPoissonDegreeProb c k = Real.exp (-c) * c ^ k / (k.factorial : ℝ) := rfl

/-- Asymptotic tree-component size distribution $P(S = s)$ in subcritical Erdős–Rényi networks
with mean degree $0 \le c < 1$, degenerating to $\delta_{s, 1}$ at $c = 0$ (Eq. 2). -/
noncomputable def erTreeSizeProb (c : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0
  else if c = 0 then (if s = 1 then 1 else 0)
  else 2 * (s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) /
    ((2 - c) * (s.factorial : ℝ))

/-- Definitional unfolding of `erTreeSizeProb`. -/
theorem erTreeSizeProb_def (c : ℝ) (s : ℕ) :
    erTreeSizeProb c s =
      if s = 0 then 0
      else if c = 0 then (if s = 1 then 1 else 0)
      else 2 * (s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) /
        ((2 - c) * (s.factorial : ℝ)) := rfl

/-- Mean tree-component size $\langle S \rangle = 2 / (2 - c)$ (Eq. 3). -/
noncomputable def erMeanTreeSize (c : ℝ) : ℝ :=
  2 / (2 - c)

/-- Definitional unfolding of `erMeanTreeSize`. -/
theorem erMeanTreeSize_def (c : ℝ) : erMeanTreeSize c = 2 / (2 - c) := rfl

/-- Expected number of tree components $N_T = N (1 - c / 2)$ in an $N$-node subcritical ER
network (Eq. 4). -/
noncomputable def erExpectedTreeCount (N c : ℝ) : ℝ :=
  N * (1 - c / 2)

/-- Definitional unfolding of `erExpectedTreeCount`. -/
theorem erExpectedTreeCount_def (N c : ℝ) :
    erExpectedTreeCount N c = N * (1 - c / 2) := rfl

/-- Variance of the tree-component size distribution $\mathrm{Var}(S) = 2c / ((1 - c)(2 - c)^2)$
(Eq. 5). -/
noncomputable def erTreeSizeVar (c : ℝ) : ℝ :=
  2 * c / ((1 - c) * (2 - c) ^ 2)

/-- Definitional unfolding of `erTreeSizeVar`. -/
theorem erTreeSizeVar_def (c : ℝ) :
    erTreeSizeVar c = 2 * c / ((1 - c) * (2 - c) ^ 2) := rfl

/-- Overall subcritical ER conditional DSPL $P(L = \ell \mid L < \infty) = (1 - c) c^{\ell - 1}$
for $\ell \ge 1$ (Eq. 8). -/
noncomputable def erGeomDSPL (c : ℝ) (ℓ : ℕ) : ℝ :=
  if 1 ≤ ℓ then (1 - c) * c ^ (ℓ - 1) else 0

/-- Definitional unfolding of `erGeomDSPL`. -/
theorem erGeomDSPL_def (c : ℝ) (ℓ : ℕ) :
    erGeomDSPL c ℓ = if 1 ≤ ℓ then (1 - c) * c ^ (ℓ - 1) else 0 := rfl

/-- Asymptotic probability $P(L < \infty) = c / ((1 - c) N)$ that two random nodes in an
$N$-node subcritical ER network belong to the same tree component (Eq. 9). -/
noncomputable def erConnProb (N : ℕ) (c : ℝ) : ℝ :=
  c / ((1 - c) * (N : ℝ))

/-- Definitional unfolding of `erConnProb`. -/
theorem erConnProb_def (N : ℕ) (c : ℝ) :
    erConnProb N c = c / ((1 - c) * (N : ℝ)) := rfl

/-- Tail distribution $P(L > \ell \mid L < \infty) = c^{\ell}$ (Eq. 10). -/
noncomputable def erGeomDSPLTail (c : ℝ) (ℓ : ℕ) : ℝ :=
  c ^ ℓ

/-- Definitional unfolding of `erGeomDSPLTail`. -/
theorem erGeomDSPLTail_def (c : ℝ) (ℓ : ℕ) : erGeomDSPLTail c ℓ = c ^ ℓ := rfl

/-- Mean distance $\mathbb{E}[L \mid L < \infty] = 1 / (1 - c)$ between connected node pairs
(Eq. 11). -/
noncomputable def erGeomMeanDist (c : ℝ) : ℝ :=
  1 / (1 - c)

/-- Definitional unfolding of `erGeomMeanDist`. -/
theorem erGeomMeanDist_def (c : ℝ) : erGeomMeanDist c = 1 / (1 - c) := rfl

/-- Variance of distance $\mathrm{Var}(L \mid L < \infty) = c / (1 - c)^2$ between connected node
pairs (Eq. 12). -/
noncomputable def erGeomVarDist (c : ℝ) : ℝ :=
  c / (1 - c) ^ 2

/-- Definitional unfolding of `erGeomVarDist`. -/
theorem erGeomVarDist_def (c : ℝ) : erGeomVarDist c = c / (1 - c) ^ 2 := rfl

/-! ### Section II: Size-Biased Pair Distribution and Conditional Tree DSPL -/

/-- Mean number of node pairs $\langle \binom{S}{2} \rangle = c / ((1 - c)(2 - c))$ in a random
tree component (Eq. 16). -/
noncomputable def erExpectedTreePairs (c : ℝ) : ℝ :=
  c / ((1 - c) * (2 - c))

/-- Definitional unfolding of `erExpectedTreePairs`. -/
theorem erExpectedTreePairs_def (c : ℝ) :
    erExpectedTreePairs c = c / ((1 - c) * (2 - c)) := rfl

/-- Size-biased distribution $\widehat{P}(S = s)$ of tree sizes containing a random connected
pair of nodes (Eqs. 14 and 17). -/
noncomputable def erPairTreeSizeProb (c : ℝ) (s : ℕ) : ℝ :=
  if 2 ≤ s then
    (1 - c) * (s : ℝ) ^ (s - 2) * c ^ (s - 2) * Real.exp (-c * (s : ℝ)) /
      ((s - 2).factorial : ℝ)
  else 0

/-- Definitional unfolding of `erPairTreeSizeProb`. -/
theorem erPairTreeSizeProb_def (c : ℝ) (s : ℕ) :
    erPairTreeSizeProb c s =
      if 2 ≤ s then
        (1 - c) * (s : ℝ) ^ (s - 2) * c ^ (s - 2) * Real.exp (-c * (s : ℝ)) /
          ((s - 2).factorial : ℝ)
      else 0 := rfl

/-- Conditional distribution of shortest path lengths $P(L = \ell \mid S = s)$ on tree
components of size $s \ge 2$ for $1 \le \ell \le s - 1$, zero otherwise (Eq. 24). -/
noncomputable def treeDSPL (s ℓ : ℕ) : ℝ :=
  if 2 ≤ s ∧ 1 ≤ ℓ ∧ ℓ ≤ s - 1 then
    (((ℓ + 1 : ℕ) : ℝ) / (s : ℝ) ^ ℓ) *
      (((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ))
  else 0

/-- Definitional unfolding of `treeDSPL`. -/
theorem treeDSPL_def (s ℓ : ℕ) :
    treeDSPL s ℓ =
      if 2 ≤ s ∧ 1 ≤ ℓ ∧ ℓ ≤ s - 1 then
        (((ℓ + 1 : ℕ) : ℝ) / (s : ℝ) ^ ℓ) *
          (((s - 2).factorial : ℝ) / ((s - ℓ - 1).factorial : ℝ))
      else 0 := rfl

/-- Tail distribution $P(L > \ell \mid S = s)$ on tree components of size $s \ge 2$ for
$0 \le \ell \le s - 2$ (Eq. 32). -/
noncomputable def treeDSPLTail (s ℓ : ℕ) : ℝ :=
  if 2 ≤ s ∧ ℓ ≤ s - 2 then
    (((s - 2).factorial : ℝ) / (s : ℝ) ^ (s - 2)) *
      ((s : ℝ) ^ (s - ℓ - 2) / ((s - ℓ - 2).factorial : ℝ))
  else 0

/-- Definitional unfolding of `treeDSPLTail`. -/
theorem treeDSPLTail_def (s ℓ : ℕ) :
    treeDSPLTail s ℓ =
      if 2 ≤ s ∧ ℓ ≤ s - 2 then
        (((s - 2).factorial : ℝ) / (s : ℝ) ^ (s - 2)) *
          ((s : ℝ) ^ (s - ℓ - 2) / ((s - ℓ - 2).factorial : ℝ))
      else 0 := rfl

/-- Expected number of tree components of size $s$,
$N_T(s) = N s^{s - 2} c^{s - 1} e^{-c s} / s!$ (Eqs. 33–34). -/
noncomputable def erExpectedTreeCountOfSize (N c : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0
  else N * (s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ)

/-- Definitional unfolding of `erExpectedTreeCountOfSize`. -/
theorem erExpectedTreeCountOfSize_def (N c : ℝ) (s : ℕ) :
    erExpectedTreeCountOfSize N c s =
      if s = 0 then 0
      else N * (s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) /
        (s.factorial : ℝ) := rfl

/-- Cumulative DSPL $P(L = \ell \mid S \le s)$ over tree components of size $2 \le s' \le s$
(Eq. 35). -/
noncomputable def cumTreeDSPL (c : ℝ) (s ℓ : ℕ) : ℝ :=
  (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s' * treeDSPL s' ℓ) /
    (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s')

/-- Definitional unfolding of `cumTreeDSPL`. -/
theorem cumTreeDSPL_def (c : ℝ) (s ℓ : ℕ) :
    cumTreeDSPL c s ℓ =
      (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s' * treeDSPL s' ℓ) /
        (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s') := rfl

/-! ### Section III & Appendix A: Moment Generating Function, Moments, and Generating Function -/

/-- Moment generating function $M(x) = \sum_{\ell = 1}^{s - 1} e^{x \ell} P(L = \ell \mid S = s)$
of the DSPL on trees of size $s$ (Eq. 37). -/
noncomputable def treeDSPLMGF (s : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 (s - 1), Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ

/-- Definitional unfolding of `treeDSPLMGF`. -/
theorem treeDSPLMGF_def (s : ℕ) (x : ℝ) :
    treeDSPLMGF s x = ∑ ℓ ∈ Finset.Icc 1 (s - 1), Real.exp (x * (ℓ : ℝ)) * treeDSPL s ℓ := rfl

/-- Exact mean distance $\mathbb{E}[L \mid S = s]$ on trees of size $s \ge 2$ in terms of the
upper incomplete Gamma function $\Gamma(s + 1, s)$ (Eq. 40). -/
noncomputable def treeDSPLMean (s : ℕ) : ℝ :=
  if 2 ≤ s then
    (s : ℝ) * (Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
      Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ) - 2) / ((s : ℝ) - 1)
  else 0

/-- Definitional unfolding of `treeDSPLMean`. -/
theorem treeDSPLMean_def (s : ℕ) :
    treeDSPLMean s =
      if 2 ≤ s then
        (s : ℝ) * (Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
          Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ) - 2) / ((s : ℝ) - 1)
      else 0 := rfl

/-- Exact second moment $\mathbb{E}[L^2 \mid S = s]$ on trees of size $s \ge 2$ in terms of
$\Gamma(s + 1, s)$ (Eq. 41). -/
noncomputable def treeDSPLSecondMoment (s : ℕ) : ℝ :=
  if 2 ≤ s then
    (s : ℝ) * (4 + 2 * (s : ℝ) - 3 * Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
      Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ)) / ((s : ℝ) - 1)
  else 0

/-- Definitional unfolding of `treeDSPLSecondMoment`. -/
theorem treeDSPLSecondMoment_def (s : ℕ) :
    treeDSPLSecondMoment s =
      if 2 ≤ s then
        (s : ℝ) * (4 + 2 * (s : ℝ) - 3 * Real.exp (s : ℝ) * (s : ℝ) ^ (-(s : ℝ)) *
          Real.upperIncompleteGamma ((s : ℝ) + 1) (s : ℝ)) / ((s : ℝ) - 1)
      else 0 := rfl

/-- Exact variance $\mathrm{Var}(L \mid S = s) = \mathbb{E}[L^2 \mid S = s] -
(\mathbb{E}[L \mid S = s])^2$ (Eq. 42). -/
noncomputable def treeDSPLVar (s : ℕ) : ℝ :=
  treeDSPLSecondMoment s - (treeDSPLMean s) ^ 2

/-- Definitional unfolding of `treeDSPLVar`. -/
theorem treeDSPLVar_def (s : ℕ) :
    treeDSPLVar s = treeDSPLSecondMoment s - (treeDSPLMean s) ^ 2 := rfl

/-- Cumulative mean distance $\mathbb{E}[L \mid S \le s]$ over tree components of size
$2 \le s' \le s$ (Eq. 48). -/
noncomputable def cumTreeDSPLMean (c : ℝ) (s : ℕ) : ℝ :=
  (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s' * treeDSPLMean s') /
    (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s')

/-- Definitional unfolding of `cumTreeDSPLMean`. -/
theorem cumTreeDSPLMean_def (c : ℝ) (s : ℕ) :
    cumTreeDSPLMean c s =
      (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s' * treeDSPLMean s') /
        (∑ s' ∈ Finset.Icc 2 s, erPairTreeSizeProb c s') := rfl

/-- Large-$s$ Lerch transcendent approximation for the cumulative mean distance
$\mathbb{E}[L \mid S \le s]$ (Eq. 51). -/
noncomputable def cumTreeDSPLLerchApprox (c : ℝ) (s : ℕ) : ℝ :=
  let z := c * Real.exp (1 - c)
  let pre := (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2) * z ^ (s + 1)
  (1 / (1 - c)) *
    ((1 - (1 - c) * pre *
        (Real.sqrt (Real.pi / 2) / (1 - z) - (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) (s + 1))) /
      (1 - pre *
        (Real.lerchPhi z (1 / 2) (s + 1) - Real.lerchPhi z (3 / 2) (s + 1))))

/-- Definitional unfolding of `cumTreeDSPLLerchApprox`. -/
theorem cumTreeDSPLLerchApprox_def (c : ℝ) (s : ℕ) :
    cumTreeDSPLLerchApprox c s =
      let z := c * Real.exp (1 - c)
      let pre := (1 - c) / (Real.sqrt (2 * Real.pi) * c ^ 2) * z ^ (s + 1)
      (1 / (1 - c)) *
        ((1 - (1 - c) * pre *
            (Real.sqrt (Real.pi / 2) / (1 - z) -
              (4 / 3 : ℝ) * Real.lerchPhi z (1 / 2) (s + 1))) /
          (1 - pre *
            (Real.lerchPhi z (1 / 2) (s + 1) - Real.lerchPhi z (3 / 2) (s + 1)))) := rfl

/-- Probability generating function $H(u) = \sum_{s = 1}^{\infty} u^s P(S = s)$ of the
subcritical ER tree-size distribution (Appendix A Eq. A1). -/
noncomputable def erTreeSizeGenFun (c u : ℝ) : ℝ :=
  ∑' s : ℕ, u ^ s * erTreeSizeProb c s

/-- Definitional unfolding of `erTreeSizeGenFun`. -/
theorem erTreeSizeGenFun_def (c u : ℝ) :
    erTreeSizeGenFun c u = ∑' s : ℕ, u ^ s * erTreeSizeProb c s := rfl

end Papers.arxiv_2310_01591
