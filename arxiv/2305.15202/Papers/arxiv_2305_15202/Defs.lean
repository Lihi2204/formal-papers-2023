module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Wei Jiang, Themistoklis
   Charalambous, Ling Shi, "A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for
   Distributed Optimization over Digraphs", arXiv:2305.15202, https://arxiv.org/abs/2305.15202.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.PairMinpolyHankel
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for PrFTPS and PrFTPS-GD (`arXiv:2305.15202`)

Formalizes the foundational definitions of Xiaomeng Chen, Wei Jiang, Themistoklis Charalambous,
and Ling Shi, *"A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for Distributed
Optimization over Digraphs"* (`arXiv:2305.15202`):

1. **Conventional Push-Sum** (`Section II.B`): out-degree push weights `pushSumWeight`,
   column-stochastic transition matrix `pushSumMatrix`, and trajectories `pushSumTraj`,
   `pushSumWeightTraj`, and `pushSumRatio`.
2. **State-decomposition & weight mechanism** (`Section III.A`): initial substate decomposition
   `IsDecompInit`, step-`0` weight admissibility `IsZeroStepWeight`, step-`0` updates
   `prftpsAlphaOne` / `prftpsBetaOne`, constant `k ≥ 1` block transition matrix
   `prftpsBlockMatrix` on `V ⊕ V`, and coupled trajectories `prftpsJointTraj` / `prftpsAlphaTraj` /
   `prftpsBetaTraj`.
3. **Minimal polynomials, Hankel recovery & distributed termination** (`Section III.A`,
   `Algorithm 1`): pair minimal/reduced polynomials `prftpsPairMinpoly` / `prftpsPairReducedPoly`,
   degrees `prftpsDegree` / `prftpsMaxDegree`, difference sequences `prftpsDiffSeq`, Hankel
   matrices `prftpsHankel`, max-consensus termination counters `termCounter` / `maxConsensusState` /
   `stallCounter`, and finite-time average output `prftpsPolyAvg`.
4. **PrFTPS-GD optimization dynamics** (`Section III.B`, `Algorithm 2`): coupled and reduced
   gradient descent updates `prftpsGdCoupledStep` and `prftpsGdStep`.
5. **Adversary information sets & uncertainty-based privacy** (`Section II.C`, `Section III.D`):
   observations `HonestCuriousObs` / `EavesdropperObs`, uncertainty sets
   `honestCuriousUncertainty` / `eavesdropperUncertainty`, and infinite-diameter privacy
   (`Metric.ediam = ⊤`).

## Main declarations

* Push-Sum: `pushSumWeight`, `pushSumMatrix`, `pushSumTraj`, `pushSumWeightTraj`, `pushSumRatio`.
* PrFTPS dynamics: `IsDecompInit`, `IsZeroStepWeight`, `prftpsAlphaOne`, `prftpsBetaOne`,
  `prftpsLinkWeight`, `prftpsSubMatrix`, `prftpsDiagWeight`, `prftpsDiagMatrix`,
  `prftpsBlockMatrix`, `packDecomp`, `prftpsJointTraj`, `prftpsAlphaTraj`, `prftpsBetaTraj`,
  `prftpsDenomJointTraj`, `prftpsDenomAlphaTraj`, `prftpsDenomBetaTraj`.
* Polynomials, Hankel & termination: `prftpsBasis`, `prftpsPairMinpoly`, `prftpsPairReducedPoly`,
  `prftpsDegree`, `prftpsMaxDegree`, `prftpsDiffSeq`, `prftpsHankel`, `stopThreshold`, `stopStep`,
  `termCounter`, `maxConsensusState`, `stallCounter`, `prftpsPolyAvg`.
* PrFTPS-GD: `IsDigraphRowStochastic`, `prftpsGdStep`, `prftpsGdTraj`, `prftpsGdCoupledStep`,
  `prftpsGdCoupledTraj`.
* Privacy: `HonestCuriousObs`, `honestCuriousObs`, `honestCuriousUncertainty`, `EavesdropperObs`,
  `eavesdropperObs`, `eavesdropperUncertainty`.

## Source correspondence

Corresponds to `pr_arxiv.tex` (`arXiv:2305.15202`):
* `Section II.A–II.B` (L112–L135): `pushSumWeight`, `pushSumMatrix`, `pushSumTraj`,
  `pushSumWeightTraj`, `pushSumRatio`.
* `Section II.C` (`\label{dfprivacy}`, L137–L177) &
  `Section III.D` (L460–L473): `HonestCuriousObs`, `honestCuriousObs`,
  `honestCuriousUncertainty`, `EavesdropperObs`, `eavesdropperObs`, `eavesdropperUncertainty`.
* `Section III.A` (`\label{e1}`, `Algorithm 1`, L185–L323): `IsDecompInit`,
  `IsZeroStepWeight`, `prftpsAlphaOne`, `prftpsBetaOne`, `prftpsLinkWeight`, `prftpsSubMatrix`,
  `prftpsDiagWeight`, `prftpsDiagMatrix`, `prftpsBlockMatrix`, `packDecomp`, `prftpsJointTraj`,
  `prftpsAlphaTraj`, `prftpsBetaTraj`, `prftpsDenomJointTraj`, `prftpsDenomAlphaTraj`,
  `prftpsDenomBetaTraj`, `prftpsBasis`, `prftpsPairMinpoly`, `prftpsPairReducedPoly`,
  `prftpsDegree`, `prftpsMaxDegree`, `prftpsDiffSeq`, `prftpsHankel`, `stopThreshold`, `stopStep`,
  `termCounter`, `maxConsensusState`, `stallCounter`, `prftpsPolyAvg`.
* `Section III.B` (`\label{eqmain}`, `Algorithm 2`, L352–L373):
  `IsDigraphRowStochastic`, `prftpsGdStep`, `prftpsGdTraj`, `prftpsGdCoupledStep`,
  `prftpsGdCoupledTraj`.

## Formalization notes

None in definitions; see `Papers/arxiv_2305_15202/README.md` (`## Formalization Notes`) for
discrepancies in `Algorithm 1` / `Theorem 1`, `Lemma 1` / `Lemma 2`, and `Theorem 2`.
-/

public section

open PaperLib Polynomial
open scoped Matrix

namespace Papers.arxiv_2305_15202

/-! ### 1. Conventional Push-Sum Algorithm (`Section II.B`) -/

section PushSumDefs

variable {V : Type*} [Fintype V]

/-- Conventional Push-Sum weight `p_{ij} = 1 / (1 + D_j^+)` for `i ∈ N_j^+ ∪ {j}` and `0`
otherwise (`G.Adj j i` means `j` sends to `i`). -/
noncomputable def pushSumWeight (G : Digraph V) (i j : V) : ℝ := by
  classical
  exact if i = j ∨ G.Adj j i then ((1 + G.outDegree j : ℕ) : ℝ)⁻¹ else 0

theorem pushSumWeight_apply (G : Digraph V) (i j : V) [Decidable (i = j ∨ G.Adj j i)] :
    pushSumWeight G i j =
      if i = j ∨ G.Adj j i then ((1 + G.outDegree j : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  simp [pushSumWeight]

/-- Column-stochastic transition matrix of conventional Push-Sum on `G`. -/
noncomputable def pushSumMatrix (G : Digraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ pushSumWeight G i j

theorem pushSumMatrix_def (G : Digraph V) :
    pushSumMatrix G = Matrix.of fun i j ↦ pushSumWeight G i j := by rfl

@[simp, grind =]
theorem pushSumMatrix_apply (G : Digraph V) (i j : V) :
    pushSumMatrix G i j = pushSumWeight G i j := by rfl

/-- Conventional Push-Sum numerator trajectory `x_{i,1}(k)` in an `ℝ`-module `E`. -/
noncomputable def pushSumTraj {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (x₀ : V → E) : ℕ → V → E
  | 0 => x₀
  | k + 1 => (pushSumMatrix G).vecApply (pushSumTraj G x₀ k)

@[simp, grind =]
theorem pushSumTraj_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (x₀ : V → E) :
    pushSumTraj G x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem pushSumTraj_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (x₀ : V → E) (k : ℕ) :
    pushSumTraj G x₀ (k + 1) = (pushSumMatrix G).vecApply (pushSumTraj G x₀ k) := by rfl

/-- Conventional Push-Sum denominator trajectory `x_{i,2}(k)` initialized at `1`. -/
noncomputable def pushSumWeightTraj (G : Digraph V) : ℕ → V → ℝ :=
  pushSumTraj G (fun _ ↦ (1 : ℝ))

theorem pushSumWeightTraj_def (G : Digraph V) :
    pushSumWeightTraj G = pushSumTraj G (fun _ ↦ (1 : ℝ)) := by rfl

@[simp]
theorem pushSumWeightTraj_zero (G : Digraph V) :
    pushSumWeightTraj G 0 = fun _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem pushSumWeightTraj_succ (G : Digraph V) (k : ℕ) :
    pushSumWeightTraj G (k + 1) = (pushSumMatrix G) *ᵥ pushSumWeightTraj G k :=
  Matrix.vecApply_self_eq_mulVec (pushSumMatrix G) (pushSumWeightTraj G k)

/-- Conventional Push-Sum ratio `r_i(k) = x_{i,1}(k + 1) / x_{i,2}(k + 1)`. -/
noncomputable def pushSumRatio {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (x₀ : V → E) (k : ℕ) (i : V) : E :=
  (pushSumWeightTraj G (k + 1) i)⁻¹ • pushSumTraj G x₀ (k + 1) i

theorem pushSumRatio_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (x₀ : V → E) (k : ℕ) (i : V) :
    pushSumRatio G x₀ k i =
      (pushSumWeightTraj G (k + 1) i)⁻¹ • pushSumTraj G x₀ (k + 1) i := by rfl

end PushSumDefs

/-! ### 2. State Decomposition and PrFTPS Dynamics (`Section III.A`) -/

section PrFTPSBasicDefs

variable {V : Type*}

/-- Initial state decomposition constraint `x_{i,1}^β(0) + x_{i,1}^α(0) = 2 • x_i(0)`. -/
def IsDecompInit {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ xα₀ xβ₀ : V → E) : Prop :=
  ∀ i : V, xβ₀ i + xα₀ i = (2 : ℝ) • x₀ i

theorem isDecompInit_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ xα₀ xβ₀ : V → E) :
    IsDecompInit x₀ xα₀ xβ₀ ↔ ∀ i : V, xβ₀ i + xα₀ i = (2 : ℝ) • x₀ i := by rfl

@[simp]
theorem isDecompInit_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {x₀ xα₀ xβ₀ : V → E} :
    IsDecompInit x₀ xα₀ xβ₀ ↔ ∀ i : V, xβ₀ i + xα₀ i = (2 : ℝ) • x₀ i := by rfl

/-- Step-`0` weight admissibility: `p_{ji}(0) = 0` for `j ∉ N_i^+ ∪ {i}` and
`∑_j p_{ji}(0) + a_i^{β,α}(0) = 1`. -/
def IsZeroStepWeight [Fintype V] (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) : Prop :=
  (∀ i j : V, ¬ G.Adj i j → i ≠ j → p₀ j i = 0) ∧ ∀ i : V, (∑ j : V, p₀ j i) + aβα₀ i = 1

theorem isZeroStepWeight_def [Fintype V] (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) :
    IsZeroStepWeight G p₀ aβα₀ ↔
      (∀ i j : V, ¬ G.Adj i j → i ≠ j → p₀ j i = 0) ∧ ∀ i : V, (∑ j : V, p₀ j i) + aβα₀ i = 1 := by
  rfl

@[simp]
theorem isZeroStepWeight_iff [Fintype V] {G : Digraph V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} :
    IsZeroStepWeight G p₀ aβα₀ ↔
      (∀ i j : V, ¬ G.Adj i j → i ≠ j → p₀ j i = 0) ∧ ∀ i : V, (∑ j : V, p₀ j i) + aβα₀ i = 1 := by
  rfl

/-- Step-`0` update for the `α`-substate (`a_i^{α,β}(0) = 1`). -/
def prftpsAlphaOne [Fintype V] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p₀ : Matrix V V ℝ) (xα₀ xβ₀ : V → E) (i : V) : E :=
  (∑ j : V, p₀ i j • xα₀ j) + xβ₀ i

theorem prftpsAlphaOne_def [Fintype V] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p₀ : Matrix V V ℝ) (xα₀ xβ₀ : V → E) (i : V) :
    prftpsAlphaOne p₀ xα₀ xβ₀ i = (∑ j : V, p₀ i j • xα₀ j) + xβ₀ i := by rfl

/-- Step-`0` update for the `β`-substate (`a_i^{β,β}(0) = 0`). -/
def prftpsBetaOne {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (aβα₀ : V → ℝ) (xα₀ : V → E) (i : V) : E :=
  aβα₀ i • xα₀ i

theorem prftpsBetaOne_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (aβα₀ : V → ℝ) (xα₀ : V → E) (i : V) :
    prftpsBetaOne aβα₀ xα₀ i = aβα₀ i • xα₀ i := by rfl

/-- Constant `k ≥ 1` outgoing link weight `p_{ji}(k) = 1 / (2 + D_i^+)` for `j ∈ N_i^+ ∪ {i}`
and `0` otherwise. -/
noncomputable def prftpsLinkWeight [Fintype V] (G : Digraph V) (j i : V) : ℝ := by
  classical
  exact if j = i ∨ G.Adj i j then ((2 + G.outDegree i : ℕ) : ℝ)⁻¹ else 0

theorem prftpsLinkWeight_apply [Fintype V] (G : Digraph V) (j i : V)
    [Decidable (j = i ∨ G.Adj i j)] :
    prftpsLinkWeight G j i =
      if j = i ∨ G.Adj i j then ((2 + G.outDegree i : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  simp [prftpsLinkWeight]

/-- Top-left block `P = [p_{ji}]` of `P̂` for `k ≥ 1`. -/
noncomputable def prftpsSubMatrix [Fintype V] (G : Digraph V) : Matrix V V ℝ :=
  Matrix.of fun j i ↦ prftpsLinkWeight G j i

theorem prftpsSubMatrix_def [Fintype V] (G : Digraph V) :
    prftpsSubMatrix G = Matrix.of fun j i ↦ prftpsLinkWeight G j i := by rfl

@[simp, grind =]
theorem prftpsSubMatrix_apply [Fintype V] (G : Digraph V) (j i : V) :
    prftpsSubMatrix G j i = prftpsLinkWeight G j i := by rfl

/-- Diagonal coupling entry `a_i^{β,α}(k) = 1 / (2 + D_i^+)` for `k ≥ 1`. -/
noncomputable def prftpsDiagWeight [Fintype V] (G : Digraph V) (i : V) : ℝ :=
  ((2 + G.outDegree i : ℕ) : ℝ)⁻¹

theorem prftpsDiagWeight_def [Fintype V] (G : Digraph V) (i : V) :
    prftpsDiagWeight G i = ((2 + G.outDegree i : ℕ) : ℝ)⁻¹ := by rfl

/-- Packs `α`- and `β`-substate vectors into a joint vector on `V ⊕ V`. -/
def packDecomp {E : Type*} (xα xβ : V → E) : V ⊕ V → E :=
  Sum.elim xα xβ

theorem packDecomp_def {E : Type*} (xα xβ : V → E) :
    packDecomp xα xβ = Sum.elim xα xβ := by rfl

@[simp, grind =]
theorem packDecomp_inl {E : Type*} (xα xβ : V → E) (i : V) :
    packDecomp xα xβ (Sum.inl i) = xα i := by rfl

@[simp, grind =]
theorem packDecomp_inr {E : Type*} (xα xβ : V → E) (i : V) :
    packDecomp xα xβ (Sum.inr i) = xβ i := by rfl

end PrFTPSBasicDefs

section PrFTPSMatrixDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bottom-left diagonal block `Λ = diag(a_1^{β,α}, …, a_n^{β,α})` of `P̂` for `k ≥ 1`. -/
noncomputable def prftpsDiagMatrix (G : Digraph V) : Matrix V V ℝ :=
  Matrix.diagonal (prftpsDiagWeight G)

theorem prftpsDiagMatrix_def (G : Digraph V) :
    prftpsDiagMatrix G = Matrix.diagonal (prftpsDiagWeight G) := by rfl

@[simp]
theorem prftpsDiagMatrix_apply_same (G : Digraph V) (i : V) :
    prftpsDiagMatrix G i i = prftpsDiagWeight G i := by
  simp [prftpsDiagMatrix_def]

@[simp]
theorem prftpsDiagMatrix_apply_ne (G : Digraph V) {i j : V} (hij : i ≠ j) :
    prftpsDiagMatrix G i j = 0 := by
  simp [prftpsDiagMatrix_def, hij]

/-- Constant `2n × 2n` block transition matrix `P̂` on `V ⊕ V` for `k ≥ 1`. -/
noncomputable def prftpsBlockMatrix (G : Digraph V) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks (prftpsSubMatrix G) ((1 / 2 : ℝ) • (1 : Matrix V V ℝ))
    (prftpsDiagMatrix G) ((1 / 2 : ℝ) • (1 : Matrix V V ℝ))

theorem prftpsBlockMatrix_def (G : Digraph V) :
    prftpsBlockMatrix G =
      Matrix.fromBlocks (prftpsSubMatrix G) ((1 / 2 : ℝ) • (1 : Matrix V V ℝ))
        (prftpsDiagMatrix G) ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) := by rfl

@[simp]
theorem prftpsBlockMatrix_inl_inl (G : Digraph V) (j i : V) :
    prftpsBlockMatrix G (Sum.inl j) (Sum.inl i) = prftpsSubMatrix G j i := by
  simp [prftpsBlockMatrix_def]

@[simp]
theorem prftpsBlockMatrix_inl_inr (G : Digraph V) (j i : V) :
    prftpsBlockMatrix G (Sum.inl j) (Sum.inr i) = if j = i then 1 / 2 else 0 := by
  simp [prftpsBlockMatrix_def, Matrix.one_apply]

@[simp]
theorem prftpsBlockMatrix_inr_inl (G : Digraph V) (j i : V) :
    prftpsBlockMatrix G (Sum.inr j) (Sum.inl i) = prftpsDiagMatrix G j i := by
  simp [prftpsBlockMatrix_def]

@[simp]
theorem prftpsBlockMatrix_inr_inr (G : Digraph V) (j i : V) :
    prftpsBlockMatrix G (Sum.inr j) (Sum.inr i) = if j = i then 1 / 2 else 0 := by
  simp [prftpsBlockMatrix_def, Matrix.one_apply]

/-- Joint `(x^α(k), x^β(k))` trajectory of the state-decomposition iteration. -/
noncomputable def prftpsJointTraj {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E) :
    ℕ → V ⊕ V → E
  | 0 => packDecomp xα₀ xβ₀
  | 1 => packDecomp (prftpsAlphaOne p₀ xα₀ xβ₀) (prftpsBetaOne aβα₀ xα₀)
  | k + 2 => (prftpsBlockMatrix G).vecApply (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ (k + 1))

@[simp]
theorem prftpsJointTraj_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E) :
    prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 0 = packDecomp xα₀ xβ₀ := by rfl

@[simp]
theorem prftpsJointTraj_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E) :
    prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1 =
      packDecomp (prftpsAlphaOne p₀ xα₀ xβ₀) (prftpsBetaOne aβα₀ xα₀) := by rfl

@[simp]
theorem prftpsJointTraj_succ_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E) (k : ℕ) :
    prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ (k + 2) =
      (prftpsBlockMatrix G).vecApply (prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ (k + 1)) := by rfl

/-- Transmitted `α`-substate trajectory `x_{i,1}^α(k)`. -/
noncomputable def prftpsAlphaTraj {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (k : ℕ) (i : V) : E :=
  prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ k (Sum.inl i)

theorem prftpsAlphaTraj_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (k : ℕ) (i : V) :
    prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k i =
      prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ k (Sum.inl i) := by rfl

/-- Private `β`-substate trajectory `x_{i,1}^β(k)`. -/
noncomputable def prftpsBetaTraj {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (k : ℕ) (i : V) : E :=
  prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ k (Sum.inr i)

theorem prftpsBetaTraj_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (k : ℕ) (i : V) :
    prftpsBetaTraj G p₀ aβα₀ xα₀ xβ₀ k i =
      prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ k (Sum.inr i) := by rfl

/-- Joint denominator trajectory `(x_2^α(k), x_2^β(k))` initialized at `x_2^α(0) = 0`,
`x_2^β(0) = 2`. -/
noncomputable def prftpsDenomJointTraj (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) :
    ℕ → V ⊕ V → ℝ :=
  prftpsJointTraj G p₀ aβα₀ 0 (fun _ ↦ (2 : ℝ))

theorem prftpsDenomJointTraj_def (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) :
    prftpsDenomJointTraj G p₀ aβα₀ = prftpsJointTraj G p₀ aβα₀ 0 (fun _ ↦ (2 : ℝ)) := by rfl

/-- Transmitted denominator `α`-substate trajectory `x_{i,2}^α(k)`. -/
noncomputable def prftpsDenomAlphaTraj (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (k : ℕ) (i : V) : ℝ :=
  prftpsDenomJointTraj G p₀ aβα₀ k (Sum.inl i)

theorem prftpsDenomAlphaTraj_def (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (k : ℕ) (i : V) :
    prftpsDenomAlphaTraj G p₀ aβα₀ k i = prftpsDenomJointTraj G p₀ aβα₀ k (Sum.inl i) := by rfl

/-- Private denominator `β`-substate trajectory `x_{i,2}^β(k)`. -/
noncomputable def prftpsDenomBetaTraj (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (k : ℕ) (i : V) : ℝ :=
  prftpsDenomJointTraj G p₀ aβα₀ k (Sum.inr i)

theorem prftpsDenomBetaTraj_def (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (k : ℕ) (i : V) :
    prftpsDenomBetaTraj G p₀ aβα₀ k i = prftpsDenomJointTraj G p₀ aβα₀ k (Sum.inr i) := by rfl

end PrFTPSMatrixDefs

/-! ### 3. Minimal Polynomials, Hankel Matrices, and Distributed Termination (`Algorithm 1`) -/

section BasisDefs

/-- Standard basis vector `e_j` on `V ⊕ V` selecting the `α`-coordinate of node `j`. -/
def prftpsBasis (V : Type*) [DecidableEq V] (j : V) : V ⊕ V → ℝ :=
  Pi.single (Sum.inl j) 1

theorem prftpsBasis_def (V : Type*) [DecidableEq V] (j : V) :
    prftpsBasis V j = Pi.single (Sum.inl j) 1 := by rfl

variable {V : Type*} [DecidableEq V]

@[simp]
theorem prftpsBasis_inl (j i : V) :
    prftpsBasis V j (Sum.inl i) = if i = j then 1 else 0 := by
  simp [prftpsBasis_def, Pi.single_apply]

@[simp]
theorem prftpsBasis_inr (j i : V) :
    prftpsBasis V j (Sum.inr i) = 0 := by
  simp [prftpsBasis_def]

end BasisDefs

section TerminationDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimal polynomial `Q_j(t)` of the matrix pair `(P̂, e_j^T)`. -/
noncomputable def prftpsPairMinpoly (G : Digraph V) (j : V) : ℝ[X] :=
  (prftpsBlockMatrix G).pairMinpoly (prftpsBasis V j)

theorem prftpsPairMinpoly_def (G : Digraph V) (j : V) :
    prftpsPairMinpoly G j = (prftpsBlockMatrix G).pairMinpoly (prftpsBasis V j) := by rfl

/-- Reduced polynomial `p_j(z) = Q_j(z) / (z - 1)` of degree `D_j` at node `j`. -/
noncomputable def prftpsPairReducedPoly (G : Digraph V) (j : V) : ℝ[X] :=
  (prftpsBlockMatrix G).pairReducedPoly (prftpsBasis V j)

theorem prftpsPairReducedPoly_def (G : Digraph V) (j : V) :
    prftpsPairReducedPoly G j = (prftpsBlockMatrix G).pairReducedPoly (prftpsBasis V j) := by rfl

/-- Reduced polynomial degree `D_j = deg(p_j)` at node `j`. -/
noncomputable def prftpsDegree (G : Digraph V) (j : V) : ℕ :=
  (prftpsPairReducedPoly G j).natDegree

theorem prftpsDegree_def (G : Digraph V) (j : V) :
    prftpsDegree G j = (prftpsPairReducedPoly G j).natDegree := by rfl

/-- Network-wide maximum reduced polynomial degree `D_{max}^* = max_{j ∈ V} D_j`. -/
noncomputable def prftpsMaxDegree (G : Digraph V) : ℕ :=
  Finset.univ.sup (prftpsDegree G)

theorem prftpsMaxDegree_def (G : Digraph V) :
    prftpsMaxDegree G = Finset.univ.sup (prftpsDegree G) := by rfl

/-- Successive difference sequence `k ↦ x_{j,1}^α(k + 2) - x_{j,1}^α(k + 1)` at node `j`. -/
noncomputable def prftpsDiffSeq (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → ℝ) (j : V) (k : ℕ) : ℝ :=
  prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (k + 2) j - prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (k + 1) j

theorem prftpsDiffSeq_def (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → ℝ) (j : V) (k : ℕ) :
    prftpsDiffSeq G p₀ aβα₀ xα₀ xβ₀ j k =
      prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (k + 2) j -
        prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (k + 1) j := by rfl

/-- `m × m` Hankel matrix `Γ{(x̄_{1,2(m-1)}^α)^T}` of successive differences at node `j`. -/
noncomputable def prftpsHankel (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → ℝ) (j : V) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  NumericalAnalysis.hankelMatrix m (prftpsDiffSeq G p₀ aβα₀ xα₀ xβ₀ j)

theorem prftpsHankel_def (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → ℝ) (j : V) (m : ℕ) :
    prftpsHankel G p₀ aβα₀ xα₀ xβ₀ j m =
      NumericalAnalysis.hankelMatrix m (prftpsDiffSeq G p₀ aβα₀ xα₀ xβ₀ j) := by rfl

/-- Saved termination threshold `c_j^o = 2(D_j + 1) + 1` at node `j`. -/
noncomputable def stopThreshold (G : Digraph V) (j : V) : ℕ :=
  2 * (prftpsDegree G j + 1) + 1

theorem stopThreshold_def (G : Digraph V) (j : V) :
    stopThreshold G j = 2 * (prftpsDegree G j + 1) + 1 := by rfl

/-- Rank-loss observation step `k_j^o = 2(D_j + 1)` at node `j`. -/
noncomputable def stopStep (G : Digraph V) (j : V) : ℕ :=
  2 * (prftpsDegree G j + 1)

theorem stopStep_def (G : Digraph V) (j : V) :
    stopStep G j = 2 * (prftpsDegree G j + 1) := by rfl

/-- Local iteration counter `c_j(k)` incrementing by `1` until freezing at `c_j^o`. -/
noncomputable def termCounter (G : Digraph V) (j : V) (k : ℕ) : ℕ :=
  min k (stopThreshold G j)

theorem termCounter_def (G : Digraph V) (j : V) (k : ℕ) :
    termCounter G j k = min k (stopThreshold G j) := by rfl

/-- Distributed max-consensus state `θ_j(k)` (`eq. (3)`). -/
noncomputable def maxConsensusState (G : Digraph V) : ℕ → V → ℕ
  | 0 => fun _ ↦ 0
  | k + 1 => fun j ↦ by
      classical
      exact Finset.univ.sup fun i : V ↦
        if i = j ∨ G.Adj i j then max (maxConsensusState G k i) (termCounter G i k) else 0

@[simp]
theorem maxConsensusState_zero (G : Digraph V) (j : V) :
    maxConsensusState G 0 j = 0 := by rfl

theorem maxConsensusState_succ (G : Digraph V) (k : ℕ) (j : V)
    [∀ i : V, Decidable (i = j ∨ G.Adj i j)] :
    maxConsensusState G (k + 1) j =
      Finset.univ.sup fun i : V ↦
        if i = j ∨ G.Adj i j then max (maxConsensusState G k i) (termCounter G i k) else 0 := by
  rw [maxConsensusState]
  dsimp only
  congr 1
  funext i
  split_ifs <;> rfl

/-- Termination stall counter `r_j(k)` (`eq. (4)`), resetting when `θ_j` changes. -/
noncomputable def stallCounter (G : Digraph V) (j : V) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if maxConsensusState G (k + 1) j ≠ maxConsensusState G k j then 0
      else stallCounter G j k + 1

@[simp]
theorem stallCounter_zero (G : Digraph V) (j : V) :
    stallCounter G j 0 = 0 := by rfl

@[simp]
theorem stallCounter_succ (G : Digraph V) (j : V) (k : ℕ) :
    stallCounter G j (k + 1) =
      if maxConsensusState G (k + 1) j ≠ maxConsensusState G k j then 0
      else stallCounter G j k + 1 := by rfl

/-- Finite-time ratio estimate `x̂_j^{ave} = ((x_{1,D_j}^α)^T β_j) / ((x_{2,D_j}^α)^T β_j)`
evaluated with polynomial `p`. -/
noncomputable def prftpsPolyAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (j : V) (p : ℝ[X]) : E :=
  (∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * prftpsDenomAlphaTraj G p₀ aβα₀ (i + 1) j)⁻¹ •
    ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i • prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (i + 1) j

theorem prftpsPolyAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    (j : V) (p : ℝ[X]) :
    prftpsPolyAvg G p₀ aβα₀ xα₀ xβ₀ j p =
      (∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * prftpsDenomAlphaTraj G p₀ aβα₀ (i + 1) j)⁻¹ •
        ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i • prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ (i + 1) j := by rfl

end TerminationDefs

/-! ### 4. PrFTPS-GD Optimization Dynamics (`Section III.B`, `Algorithm 2`) -/

section OptimizationDefs

variable {V : Type*} [Fintype V]

/-- Row-stochastic mixing matrix `Ā` adapted to the in-neighborhoods of `G` (`eq. (6)`). -/
def IsDigraphRowStochastic [DecidableEq V] (G : Digraph V) (Abar : Matrix V V ℝ) : Prop :=
  Abar ∈ Matrix.rowStochastic ℝ V ∧ ∀ i j : V, Abar i j ≠ 0 → j = i ∨ G.Adj j i

theorem isDigraphRowStochastic_def [DecidableEq V] (G : Digraph V) (Abar : Matrix V V ℝ) :
    IsDigraphRowStochastic G Abar ↔
      Abar ∈ Matrix.rowStochastic ℝ V ∧ ∀ i j : V, Abar i j ≠ 0 → j = i ∨ G.Adj j i := by
  rfl

@[simp]
theorem isDigraphRowStochastic_iff [DecidableEq V] {G : Digraph V} {Abar : Matrix V V ℝ} :
    IsDigraphRowStochastic G Abar ↔
      Abar ∈ Matrix.rowStochastic ℝ V ∧ ∀ i j : V, Abar i j ≠ 0 → j = i ∨ G.Adj j i := by
  rfl

/-- Exact-average-gradient PrFTPS-GD step `x_i(t + 1) = ∑_j Ā_{ij} x_j(t) - η ȳ(t)`
(`eq. (6)`). -/
noncomputable def prftpsGdStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ) (x : V → E) (i : V) : E :=
  (∑ j : V, Abar i j • x j) -
    η • (((Fintype.card V : ℝ))⁻¹ • ∑ j : V, grad j (x j))

theorem prftpsGdStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ) (x : V → E) (i : V) :
    prftpsGdStep Abar grad η x i =
      (∑ j : V, Abar i j • x j) -
        η • (((Fintype.card V : ℝ))⁻¹ • ∑ j : V, grad j (x j)) := by rfl

/-- Trajectory of `prftpsGdStep` from initial iterate `x₀`. -/
noncomputable def prftpsGdTraj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ) (x₀ : V → E) : ℕ → V → E
  | 0 => x₀
  | t + 1 => prftpsGdStep Abar grad η (prftpsGdTraj Abar grad η x₀ t)

@[simp]
theorem prftpsGdTraj_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ) (x₀ : V → E) :
    prftpsGdTraj Abar grad η x₀ 0 = x₀ := by rfl

@[simp]
theorem prftpsGdTraj_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ) (x₀ : V → E) (t : ℕ) :
    prftpsGdTraj Abar grad η x₀ (t + 1) =
      prftpsGdStep Abar grad η (prftpsGdTraj Abar grad η x₀ t) := by rfl

/-- Coupled PrFTPS-GD update where `y_i(t)` is computed by `Algorithm 1` (`prftpsPolyAvg`)
applied to the round-`t` gradient decomposition (`Algorithm 2`). -/
noncomputable def prftpsGdCoupledStep [DecidableEq V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (Abar : Matrix V V ℝ) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (t : ℕ) (x : V → E) (i : V) : E :=
  (∑ j : V, Abar i j • x j) -
    η • prftpsPolyAvg G (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) i (prftpsPairReducedPoly G i)

theorem prftpsGdCoupledStep_def [DecidableEq V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (Abar : Matrix V V ℝ) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (t : ℕ) (x : V → E) (i : V) :
    prftpsGdCoupledStep G Abar η p₀ aβα₀ xα₀ xβ₀ t x i =
      (∑ j : V, Abar i j • x j) -
        η • prftpsPolyAvg G (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) i (prftpsPairReducedPoly G i) := by
  rfl

/-- Coupled PrFTPS-GD trajectory (`Algorithm 2`). -/
noncomputable def prftpsGdCoupledTraj [DecidableEq V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (Abar : Matrix V V ℝ) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (x₀ : V → E) : ℕ → V → E
  | 0 => x₀
  | t + 1 =>
      prftpsGdCoupledStep G Abar η p₀ aβα₀ xα₀ xβ₀ t
        (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t)

@[simp]
theorem prftpsGdCoupledTraj_zero [DecidableEq V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (Abar : Matrix V V ℝ) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (x₀ : V → E) :
    prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ 0 = x₀ := by rfl

@[simp]
theorem prftpsGdCoupledTraj_succ [DecidableEq V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (Abar : Matrix V V ℝ) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (x₀ : V → E) (t : ℕ) :
    prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ (t + 1) =
      prftpsGdCoupledStep G Abar η p₀ aβα₀ xα₀ xβ₀ t
        (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t) := by rfl

end OptimizationDefs

/-! ### 5. Adversary Information Sets and Privacy (`Section II.C`, `Section III.D`) -/

section PrivacyDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-step observation `I_N(k)` accessible to a set of honest-but-curious nodes `N`. -/
@[ext]
structure HonestCuriousObs (G : Digraph V) (N : Set V) (E : Type*) where
  /-- Curious nodes' numerator `α`-substates `x_{a,1}^α(k)`. -/
  alphaSub : N → E
  /-- Curious nodes' numerator `β`-substates `x_{a,1}^β(k)`. -/
  betaSub : N → E
  /-- Curious nodes' denominator `α`-substates `x_{a,2}^α(k)`. -/
  denomAlphaSub : N → ℝ
  /-- Curious nodes' denominator `β`-substates `x_{a,2}^β(k)`. -/
  denomBetaSub : N → ℝ
  /-- Outgoing weights `p_{ja}(k)` of curious nodes. -/
  outWeight : N → V → ℝ
  /-- Incoming weights `p_{ap}(k)` from in-neighbors `p ∈ N_a^-`. -/
  inWeight : (a : N) → G.inNeighborSet a.1 → ℝ
  /-- Incoming `α`-substates `x_{p,1}^α(k)` from in-neighbors `p ∈ N_a^-`. -/
  inAlphaSub : (a : N) → G.inNeighborSet a.1 → E
  /-- Incoming denominator `α`-substates `x_{p,2}^α(k)` from in-neighbors `p ∈ N_a^-`. -/
  inDenomAlphaSub : (a : N) → G.inNeighborSet a.1 → ℝ

/-- Observation `I_N(k)` generated by a PrFTPS run at step `k`. -/
noncomputable def honestCuriousObs {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) : HonestCuriousObs G N E where
  alphaSub a := prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k a.1
  betaSub a := prftpsBetaTraj G p₀ aβα₀ xα₀ xβ₀ k a.1
  denomAlphaSub a := prftpsDenomAlphaTraj G p₀ aβα₀ k a.1
  denomBetaSub a := prftpsDenomBetaTraj G p₀ aβα₀ k a.1
  outWeight a j := if k = 0 then p₀ j a.1 else prftpsSubMatrix G j a.1
  inWeight a p := if k = 0 then p₀ a.1 p.1 else prftpsSubMatrix G a.1 p.1
  inAlphaSub _ p := prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k p.1
  inDenomAlphaSub _ p := prftpsDenomAlphaTraj G p₀ aβα₀ k p.1

@[simp] theorem honestCuriousObs_alphaSub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).alphaSub a =
      prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k a.1 := by rfl

@[simp] theorem honestCuriousObs_betaSub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).betaSub a =
      prftpsBetaTraj G p₀ aβα₀ xα₀ xβ₀ k a.1 := by rfl

@[simp] theorem honestCuriousObs_denomAlphaSub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).denomAlphaSub a =
      prftpsDenomAlphaTraj G p₀ aβα₀ k a.1 := by rfl

@[simp] theorem honestCuriousObs_denomBetaSub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).denomBetaSub a =
      prftpsDenomBetaTraj G p₀ aβα₀ k a.1 := by rfl

@[simp] theorem honestCuriousObs_outWeight {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) (j : V) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).outWeight a j =
      if k = 0 then p₀ j a.1 else prftpsSubMatrix G j a.1 := by rfl

@[simp] theorem honestCuriousObs_inWeight {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) (p : G.inNeighborSet a.1) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).inWeight a p =
      if k = 0 then p₀ a.1 p.1 else prftpsSubMatrix G a.1 p.1 := by rfl

@[simp] theorem honestCuriousObs_inAlphaSub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) (p : G.inNeighborSet a.1) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).inAlphaSub a p =
      prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k p.1 := by rfl

@[simp] theorem honestCuriousObs_inDenomAlphaSub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (a : N) (p : G.inNeighborSet a.1) :
    (honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k).inDenomAlphaSub a p =
      prftpsDenomAlphaTraj G p₀ aβα₀ k p.1 := by rfl

/-- Indistinguishable initial states `ΔI_N(x_j(0))` for honest-but-curious nodes `N` over
rounds `0 … K` (`Definition 1`). -/
def honestCuriousUncertainty {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (N : Set V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (K : ℕ) (j : V) : Set E :=
  {x' : E | ∃ (p₀' : Matrix V V ℝ) (aβα₀' : V → ℝ) (x₀' xα₀' xβ₀' : V → E),
    IsZeroStepWeight G p₀' aβα₀' ∧ IsDecompInit x₀' xα₀' xβ₀' ∧ x₀' j = x' ∧
    ∀ k ≤ K, honestCuriousObs G N p₀' aβα₀' xα₀' xβ₀' k =
      honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k}

theorem mem_honestCuriousUncertainty_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Digraph V} {N : Set V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {xα₀ xβ₀ : V → E} {K : ℕ} {j : V} {x' : E} :
    x' ∈ honestCuriousUncertainty G N p₀ aβα₀ xα₀ xβ₀ K j ↔
      ∃ (p₀' : Matrix V V ℝ) (aβα₀' : V → ℝ) (x₀' xα₀' xβ₀' : V → E),
        IsZeroStepWeight G p₀' aβα₀' ∧ IsDecompInit x₀' xα₀' xβ₀' ∧ x₀' j = x' ∧
        ∀ k ≤ K, honestCuriousObs G N p₀' aβα₀' xα₀' xβ₀' k =
          honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k := by rfl

/-- Single-step observation `I_R(k)` accessible to an external eavesdropper on `E_R ⊆ V × V`,
where `(i, j) ∈ E_R` denotes edge `ε_{ij}` carrying messages from `j` to `i`. -/
@[ext]
structure EavesdropperObs (E_R : Set (V × V)) (E : Type*) where
  /-- Sender `α`-substates `x_{j,1}^α(k)` on eavesdropped links `ε_{ij} ∈ E_R`. -/
  senderAlpha : E_R → E
  /-- Sender denominator `α`-substates `x_{j,2}^α(k)` on eavesdropped links `ε_{ij} ∈ E_R`. -/
  senderDenomAlpha : E_R → ℝ
  /-- Link weights `p_{ij}(k)` on eavesdropped links `ε_{ij} ∈ E_R`. -/
  edgeWeight : E_R → ℝ

/-- Observation `I_R(k)` generated by a PrFTPS run at step `k`. -/
noncomputable def eavesdropperObs {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (E_R : Set (V × V)) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) : EavesdropperObs E_R E where
  senderAlpha e := prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k e.1.2
  senderDenomAlpha e := prftpsDenomAlphaTraj G p₀ aβα₀ k e.1.2
  edgeWeight e := if k = 0 then p₀ e.1.1 e.1.2 else prftpsSubMatrix G e.1.1 e.1.2

@[simp] theorem eavesdropperObs_senderAlpha {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (E_R : Set (V × V)) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (e : E_R) :
    (eavesdropperObs G E_R p₀ aβα₀ xα₀ xβ₀ k).senderAlpha e =
      prftpsAlphaTraj G p₀ aβα₀ xα₀ xβ₀ k e.1.2 := by rfl

@[simp] theorem eavesdropperObs_senderDenomAlpha {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (E_R : Set (V × V)) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (e : E_R) :
    (eavesdropperObs G E_R p₀ aβα₀ xα₀ xβ₀ k).senderDenomAlpha e =
      prftpsDenomAlphaTraj G p₀ aβα₀ k e.1.2 := by rfl

@[simp] theorem eavesdropperObs_edgeWeight {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (E_R : Set (V × V)) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (k : ℕ) (e : E_R) :
    (eavesdropperObs G E_R p₀ aβα₀ xα₀ xβ₀ k).edgeWeight e =
      if k = 0 then p₀ e.1.1 e.1.2 else prftpsSubMatrix G e.1.1 e.1.2 := by rfl

/-- Indistinguishable initial states `ΔI_R(x_j(0))` for an external eavesdropper on `E_R`
over rounds `0 … K` (`Definition 1`). -/
def eavesdropperUncertainty {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : Digraph V) (E_R : Set (V × V)) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ)
    (xα₀ xβ₀ : V → E) (K : ℕ) (j : V) : Set E :=
  {x' : E | ∃ (p₀' : Matrix V V ℝ) (aβα₀' : V → ℝ) (x₀' xα₀' xβ₀' : V → E),
    IsZeroStepWeight G p₀' aβα₀' ∧ IsDecompInit x₀' xα₀' xβ₀' ∧ x₀' j = x' ∧
    ∀ k ≤ K, eavesdropperObs G E_R p₀' aβα₀' xα₀' xβ₀' k =
      eavesdropperObs G E_R p₀ aβα₀ xα₀ xβ₀ k}

theorem mem_eavesdropperUncertainty_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : Digraph V} {E_R : Set (V × V)} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {xα₀ xβ₀ : V → E} {K : ℕ} {j : V} {x' : E} :
    x' ∈ eavesdropperUncertainty G E_R p₀ aβα₀ xα₀ xβ₀ K j ↔
      ∃ (p₀' : Matrix V V ℝ) (aβα₀' : V → ℝ) (x₀' xα₀' xβ₀' : V → E),
        IsZeroStepWeight G p₀' aβα₀' ∧ IsDecompInit x₀' xα₀' xβ₀' ∧ x₀' j = x' ∧
        ∀ k ≤ K, eavesdropperObs G E_R p₀' aβα₀' xα₀' xβ₀' k =
          eavesdropperObs G E_R p₀ aβα₀ xα₀ xβ₀ k := by rfl

end PrivacyDefs

end Papers.arxiv_2305_15202
