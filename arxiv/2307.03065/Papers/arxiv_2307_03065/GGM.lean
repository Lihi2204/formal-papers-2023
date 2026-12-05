module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minki Hhan, Takashi Yamakawa, Aaram Yun,
   "Quantum Complexity for Discrete Logarithms and Related Problems", arXiv:2307.03065,
   https://arxiv.org/abs/2307.03065, DOI: https://doi.org/10.1007/978-3-031-68391-6_1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Classical Generic Group Model, Group-Theoretic Problems, and Quantum-Local Adversaries

This module formalizes Section 1 (`sec: Model`) of Minki Hhan, Takashi Yamakawa, and Aaram Yun,
"Quantum Complexity for Discrete Logarithms and Related Problems" (`arXiv:2307.03065`):

- The classical generic group model (GGM) of Maurer (`subsec: GGM`, `main.tex:360-381`),
  supporting adaptive group operation queries (`groupOp`) and free equality queries (`eqQuery`),
  with both classical outputs and group-element table outputs (`group i`).
- Randomized GGM adversaries (`RandGGMAlg`) and quantum-local-computation classical-query
  adversaries (`QuantumLocalGGMAlg`, Remark 3, `main.tex:557-559`), together with a proof that
  every quantum-local-computation classical-query adversary induces the exact same output
  distribution as a randomized mixture of deterministic GGM algorithms of the same query bound.
- The convention identifying a finite cyclic group `G` of order `N` with `ZMod N` via a chosen
  generator (`main.tex:463-468`).
- The discrete logarithm (DL), computational Diffie-Hellman (CDH), decisional Diffie-Hellman
  (DDH), and `m`-multiple discrete logarithm (`m`-MDL) problems and their advantages
  (`subsec: Problems_in_QGGM`, `main.tex:471-510`).
-/

public section

namespace Papers.arxiv_2307_03065

/-! ### Classical Generic Group Model (GGM) -/

/-- The table maintained by the classical GGM oracle, mapping natural indices to `ZMod N`. -/
abbrev GGMTable (N : ℕ) : Type := ℕ → ZMod N

/-- Initial GGM oracle table for an input tuple `y : Fin m → ZMod N`:
`T(i) = y_i` for `i ∈ {1, ..., m}` and `T(i) = 0` for `i = 0` or `i > m` (`main.tex:364-366`). -/
def ggmInitTable {N m : ℕ} (y : Fin m → ZMod N) : GGMTable N :=
  fun i ↦ if h : 1 ≤ i ∧ i ≤ m then y ⟨i - 1, by omega⟩ else 0

/-- A single group operation query `(b, i, j, k)` overwrites `T(k) := T(i) + (-1)^b T(j)`
(`b = false` corresponds to addition, `b = true` to subtraction; `main.tex:369-372`). -/
def ggmGroupOpStep {N : ℕ} (T : GGMTable N) (b : Bool) (i j k : ℕ) : GGMTable N :=
  Function.update T k (if b then T i - T j else T i + T j)

/-- Pointwise characterization of `ggmInitTable y`. -/
theorem ggmInitTable_apply {N m : ℕ} (y : Fin m → ZMod N) (i : ℕ) :
    ggmInitTable y i = if h : 1 ≤ i ∧ i ≤ m then y ⟨i - 1, by omega⟩ else 0 := by
  rfl

@[simp]
theorem ggmInitTable_zero {N m : ℕ} (y : Fin m → ZMod N) :
    ggmInitTable y 0 = 0 := by
  simp [ggmInitTable]

/-- Accessing slot `i + 1` in `ggmInitTable y` yields `y i`. -/
theorem ggmInitTable_of_mem {N m : ℕ} (y : Fin m → ZMod N) (i : Fin m) :
    ggmInitTable y (i.1 + 1) = y i := by
  have h : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨Nat.succ_le_succ (Nat.zero_le _), i.2⟩
  simp [ggmInitTable, h]

/-- Accessing any slot strictly above `m` in `ggmInitTable y` yields `0`. -/
theorem ggmInitTable_of_gt {N m : ℕ} (y : Fin m → ZMod N) {i : ℕ} (hi : m < i) :
    ggmInitTable y i = 0 := by
  have h : ¬ (1 ≤ i ∧ i ≤ m) := fun h' ↦ Nat.not_le_of_gt hi h'.2
  simp [ggmInitTable, h]

@[simp]
theorem ggmGroupOpStep_same {N : ℕ} (T : GGMTable N) (b : Bool) (i j k : ℕ) :
    ggmGroupOpStep T b i j k k = if b then T i - T j else T i + T j := by
  simp [ggmGroupOpStep]

/-- A group operation query targeting slot `k` leaves every other slot `l ≠ k` unchanged. -/
theorem ggmGroupOpStep_ne {N : ℕ} (T : GGMTable N) (b : Bool) (i j k l : ℕ) (h : l ≠ k) :
    ggmGroupOpStep T b i j k l = T l := by
  simp [ggmGroupOpStep, h]

/-- Output of a GGM algorithm: either a classical value of type `α`, or the special symbol `group`
together with a table index `i : ℕ` (`main.tex:378`). -/
inductive GGMOutput (α : Type*) : Type _
  /-- A classical output value. -/
  | classical (a : α) : GGMOutput α
  /-- The special symbol `group` with index `i`, denoting the table element `T(i)`. -/
  | group (i : ℕ) : GGMOutput α

/-- Evaluate a `GGMOutput α` against the final oracle table `T : GGMTable N`. -/
def GGMOutput.eval {α : Type*} {N : ℕ} (out : GGMOutput α) (T : GGMTable N) : α ⊕ ZMod N :=
  match out with
  | .classical a => Sum.inl a
  | .group i => Sum.inr (T i)

@[simp]
theorem GGMOutput.eval_classical {α : Type*} {N : ℕ} (a : α) (T : GGMTable N) :
    (GGMOutput.classical a).eval T = Sum.inl a := by rfl

@[simp]
theorem GGMOutput.eval_group {α : Type*} {N : ℕ} (i : ℕ) (T : GGMTable N) :
    (GGMOutput.group (α := α) i).eval T = Sum.inr (T i) := by rfl

/-- A deterministic generic algorithm in the classical GGM (`main.tex:360-381`), represented as a
finite interaction tree of adaptive group operation queries (`groupOp`) and free equality queries
(`eqQuery`) terminating in a `GGMOutput α`. -/
inductive GGMAlg (α : Type*) : Type _
  /-- Halt and produce a classical or group-element output. -/
  | done (out : GGMOutput α) : GGMAlg α
  /-- Issue group operation query `(b, i, j, k)`, overwriting `T(k) := T(i) + (-1)^b T(j)`. -/
  | groupOp (b : Bool) (i j k : ℕ) (next : GGMAlg α) : GGMAlg α
  /-- Issue equality query `(i, j)`, branching on whether `T(i) = T(j)`. -/
  | eqQuery (i j : ℕ) (next : Bool → GGMAlg α) : GGMAlg α

/-- Execute a deterministic GGM algorithm `A` starting from table `T`, returning the evaluated
output (`α ⊕ ZMod N`). -/
noncomputable def GGMAlg.run {α : Type*} {N : ℕ} : GGMAlg α → GGMTable N → α ⊕ ZMod N
  | .done out, T => out.eval T
  | .groupOp b i j k next, T => next.run (ggmGroupOpStep T b i j k)
  | .eqQuery i j next, T => (next (@decide (T i = T j) (Classical.propDecidable _))).run T

/-- Maximum number of group operation queries made by `A` along any execution branch
(equality queries have zero cost; `main.tex:380-381`). -/
def GGMAlg.maxGroupOps {α : Type*} : GGMAlg α → ℕ
  | .done _ => 0
  | .groupOp _ _ _ _ next => next.maxGroupOps + 1
  | .eqQuery _ _ next => max (next false).maxGroupOps (next true).maxGroupOps

@[simp]
theorem GGMAlg.run_done {α : Type*} {N : ℕ} (out : GGMOutput α) (T : GGMTable N) :
    (GGMAlg.done out).run T = out.eval T := by rfl

@[simp]
theorem GGMAlg.run_groupOp {α : Type*} {N : ℕ} (b : Bool) (i j k : ℕ) (next : GGMAlg α)
    (T : GGMTable N) :
    (GGMAlg.groupOp b i j k next).run T = next.run (ggmGroupOpStep T b i j k) := by rfl

/-- Evaluating an `eqQuery` node branches on `decide (T i = T j)` for any decidability instance. -/
theorem GGMAlg.run_eqQuery {α : Type*} {N : ℕ} (i j : ℕ) (next : Bool → GGMAlg α)
    (T : GGMTable N) [Decidable (T i = T j)] :
    (GGMAlg.eqQuery i j next).run T = (next (decide (T i = T j))).run T := by
  change (next (@decide (T i = T j) (Classical.propDecidable _))).run T =
    (next (decide (T i = T j))).run T
  by_cases h : T i = T j <;> simp [h]

@[simp]
theorem GGMAlg.maxGroupOps_done {α : Type*} (out : GGMOutput α) :
    (GGMAlg.done out).maxGroupOps = 0 := by rfl

@[simp]
theorem GGMAlg.maxGroupOps_groupOp {α : Type*} (b : Bool) (i j k : ℕ) (next : GGMAlg α) :
    (GGMAlg.groupOp b i j k next).maxGroupOps = next.maxGroupOps + 1 := by rfl

@[simp]
theorem GGMAlg.maxGroupOps_eqQuery {α : Type*} (i j : ℕ) (next : Bool → GGMAlg α) :
    (GGMAlg.eqQuery i j next).maxGroupOps =
      max (next false).maxGroupOps (next true).maxGroupOps := by rfl

/-! ### Randomized GGM Algorithms -/

/-- A randomized GGM algorithm with group operation query budget `Q`, modeled as a probability
mass function over deterministic GGM algorithms each making at most `Q` group operation queries. -/
structure RandGGMAlg (α : Type*) (Q : ℕ) : Type _ where
  /-- Distribution over deterministic GGM algorithms. -/
  dist : PMF (GGMAlg α)
  /-- Every algorithm in the support makes at most `Q` group operation queries. -/
  queryBound : ∀ A ∈ dist.support, A.maxGroupOps ≤ Q

/-- Embed a deterministic GGM algorithm with `A.maxGroupOps ≤ Q` as a `RandGGMAlg α Q`. -/
noncomputable def GGMAlg.toRand {α : Type*} {Q : ℕ} (A : GGMAlg α) (hQ : A.maxGroupOps ≤ Q) :
    RandGGMAlg α Q where
  dist := PMF.pure A
  queryBound := by
    intro B hB
    rw [PMF.support_pure, Set.mem_singleton_iff] at hB
    simpa [hB] using hQ

/-- Output distribution of a randomized GGM algorithm on initial table `T`. -/
noncomputable def RandGGMAlg.runPMF {α : Type*} {Q N : ℕ} (R : RandGGMAlg α Q)
    (T : GGMTable N) : PMF (α ⊕ ZMod N) :=
  R.dist.map (fun A ↦ A.run T)

/-- Probability (in `ℝ`) that randomized GGM algorithm `R` produces output `r` on table `T`. -/
noncomputable def RandGGMAlg.outputProb {α : Type*} {Q N : ℕ} (R : RandGGMAlg α Q)
    (T : GGMTable N) (r : α ⊕ ZMod N) : ℝ :=
  (R.runPMF T r).toReal

/-- Output probabilities of randomized GGM algorithms are nonnegative. -/
theorem RandGGMAlg.outputProb_nonneg {α : Type*} {Q N : ℕ} (R : RandGGMAlg α Q)
    (T : GGMTable N) (r : α ⊕ ZMod N) :
    0 ≤ R.outputProb T r :=
  ENNReal.toReal_nonneg

/-- Output probabilities of randomized GGM algorithms are at most `1`. -/
theorem RandGGMAlg.outputProb_le_one {α : Type*} {Q N : ℕ} (R : RandGGMAlg α Q)
    (T : GGMTable N) (r : α ⊕ ZMod N) :
    R.outputProb T r ≤ 1 := by
  unfold outputProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (R.runPMF T) r)

/-- For a deterministic algorithm embedded via `toRand`, `outputProb` is the `{0, 1}` indicator. -/
theorem GGMAlg.toRand_outputProb {α : Type*} {Q N : ℕ} (A : GGMAlg α) (hQ : A.maxGroupOps ≤ Q)
    (T : GGMTable N) (r : α ⊕ ZMod N) [Decidable (A.run T = r)] :
    (A.toRand hQ).outputProb T r = if A.run T = r then 1 else 0 := by
  classical
  unfold RandGGMAlg.outputProb RandGGMAlg.runPMF GGMAlg.toRand
  dsimp only
  rw [PMF.map, PMF.pure_bind]
  by_cases h : A.run T = r
  · simp [h, PMF.pure_apply]
  · have h' : r ≠ A.run T := fun heq ↦ h heq.symm
    simp [h, h', PMF.pure_apply]

/-! ### Expectation Bridge for `PMF` Mixtures -/

private theorem pmf_toReal_summable {X : Type*} (p : PMF X) :
    Summable (fun x ↦ (p x).toReal) := by
  refine ENNReal.summable_toReal ?_
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

private theorem pmf_toReal_tsum {X : Type*} (p : PMF X) :
    ∑' x : X, (p x).toReal = 1 := by
  have hne : ∀ x, p x ≠ ⊤ := fun x ↦ PMF.apply_ne_top p x
  rw [← ENNReal.tsum_toReal_eq hne, PMF.tsum_coe, ENNReal.toReal_one]

private theorem pmf_weighted_summable {X : Type*} (p : PMF X) {f : X → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    Summable (fun x ↦ (p x).toReal * f x) := by
  refine Summable.of_norm_bounded (g := fun x ↦ (p x).toReal * max M 0) ?_ ?_
  · exact (pmf_toReal_summable p).mul_right (max M 0)
  · intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (le_trans (hf x) (le_max_left M 0)) ENNReal.toReal_nonneg

private theorem pmf_weighted_tsum_le {X : Type*} (p : PMF X) {f : X → ℝ} {B M : ℝ}
    (hBound : ∀ x ∈ p.support, f x ≤ B) (hAbs : ∀ x, |f x| ≤ M) :
    ∑' x : X, (p x).toReal * f x ≤ B := by
  have h1 : Summable (fun x ↦ (p x).toReal * f x) := pmf_weighted_summable p hAbs
  have h2 : Summable (fun x ↦ (p x).toReal * B) := (pmf_toReal_summable p).mul_right B
  calc ∑' x : X, (p x).toReal * f x
      ≤ ∑' x : X, (p x).toReal * B := by
        refine h1.tsum_le_tsum (fun x ↦ ?_) h2
        by_cases hx : x ∈ p.support
        · exact mul_le_mul_of_nonneg_left (hBound x hx) ENNReal.toReal_nonneg
        · rw [PMF.mem_support_iff, not_not] at hx
          simp [hx]
    _ = (∑' x : X, (p x).toReal) * B := tsum_mul_right
    _ = B := by rw [pmf_toReal_tsum p, one_mul]

/-- Exact expectation formula for `RandGGMAlg.outputProb` as a `tsum` over deterministic GGM
algorithms. -/
theorem RandGGMAlg.outputProb_eq_tsum {α : Type*} {Q N : ℕ} (R : RandGGMAlg α Q)
    (T : GGMTable N) (r : α ⊕ ZMod N) :
    R.outputProb T r =
      ∑' A : GGMAlg α, (R.dist A).toReal *
        (@ite ℝ (A.run T = r) (Classical.propDecidable _) 1 0) := by
  classical
  unfold outputProb runPMF
  rw [PMF.map_apply]
  rw [ENNReal.tsum_toReal_eq (fun A ↦ by
    split_ifs
    · exact PMF.apply_ne_top R.dist A
    · exact ENNReal.zero_ne_top)]
  congr 1
  ext A
  by_cases h : A.run T = r
  · simp [h]
  · have h' : r ≠ A.run T := fun heq ↦ h heq.symm
    simp [h, h']

/-! ### Quantum-Local-Computation Classical-Query Adversaries (Remark 3, `main.tex:557-559`) -/

/-- A classical-query GGM adversary equipped with arbitrary quantum local computation over a
complex inner-product space `H` (`main.tex:557-559`, `remark: quantum_alg_in_GGM`).

At each node, the adversary applies a finite quantum measurement/instrument producing either a
final output, a classical group operation query `(b, i, j, k)`, or a classical equality query
`(i, j)` followed by an oracle-conditioned norm-preserving quantum operation and continuation. -/
inductive QuantumLocalGGMAlg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α : Type*) : Type _
  /-- Measure and halt: finite family of outcomes with post-measurement vectors `vec a` whose
  squared norms sum to `1`. -/
  | halt {n : ℕ} (out : Fin n → GGMOutput α) (vec : Fin n → H)
      (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1) : QuantumLocalGGMAlg H α
  /-- Apply a quantum instrument choosing a classical group operation query `(b a, i a, j a, k a)`
  with post-measurement vector `vec a` (`∑ ‖vec a‖ ^ 2 = 1`) and continuation `next a`. -/
  | groupOp {n : ℕ} (b : Fin n → Bool) (i j k : Fin n → ℕ) (vec : Fin n → H)
      (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1)
      (next : Fin n → QuantumLocalGGMAlg H α) : QuantumLocalGGMAlg H α
  /-- Apply a quantum instrument choosing a classical equality query `(i a, j a)` with
  post-measurement vector `vec a` (`∑ ‖vec a‖ ^ 2 = 1`), receive classical bit `t : Bool` from
  the oracle, and continue with branch `next a t`. -/
  | eqQuery {n : ℕ} (i j : Fin n → ℕ) (vec : Fin n → H)
      (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1)
      (next : Fin n → Bool → QuantumLocalGGMAlg H α) : QuantumLocalGGMAlg H α

/-- Maximum number of classical group operation queries made by a `QuantumLocalGGMAlg`. -/
def QuantumLocalGGMAlg.maxGroupOps {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : Type*} : QuantumLocalGGMAlg H α → ℕ
  | .halt _ _ _ => 0
  | .groupOp _ _ _ _ _ _ next =>
      (Finset.univ.sup fun a ↦ (next a).maxGroupOps) + 1
  | .eqQuery _ _ _ _ next =>
      Finset.univ.sup fun a ↦ max (next a false).maxGroupOps (next a true).maxGroupOps

@[simp]
theorem QuantumLocalGGMAlg.maxGroupOps_halt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {n : ℕ} (out : Fin n → GGMOutput α) (vec : Fin n → H)
    (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1) :
    (QuantumLocalGGMAlg.halt out vec hNorm).maxGroupOps = 0 := by rfl

@[simp]
theorem QuantumLocalGGMAlg.maxGroupOps_groupOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {n : ℕ} (b : Fin n → Bool) (i j k : Fin n → ℕ)
    (vec : Fin n → H) (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1)
    (next : Fin n → QuantumLocalGGMAlg H α) :
    (QuantumLocalGGMAlg.groupOp b i j k vec hNorm next).maxGroupOps =
      (Finset.univ.sup fun a ↦ (next a).maxGroupOps) + 1 := by rfl

@[simp]
theorem QuantumLocalGGMAlg.maxGroupOps_eqQuery {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {n : ℕ} (i j : Fin n → ℕ) (vec : Fin n → H)
    (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1)
    (next : Fin n → Bool → QuantumLocalGGMAlg H α) :
    (QuantumLocalGGMAlg.eqQuery i j vec hNorm next).maxGroupOps =
      Finset.univ.sup fun a ↦ max (next a false).maxGroupOps (next a true).maxGroupOps := by rfl

/-- Born-rule probability (in `ℝ`) that a `QuantumLocalGGMAlg` produces output `r : α ⊕ ZMod N`
when interacting classically with initial table `T`. -/
noncomputable def QuantumLocalGGMAlg.outputProb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {N : ℕ} :
    QuantumLocalGGMAlg H α → GGMTable N → α ⊕ ZMod N → ℝ
  | .halt out vec _, T, r =>
      ∑ a, @ite ℝ ((out a).eval T = r) (Classical.propDecidable _) (‖vec a‖ ^ 2) 0
  | .groupOp b i j k vec _ next, T, r =>
      ∑ a, ‖vec a‖ ^ 2 * (next a).outputProb (ggmGroupOpStep T (b a) (i a) (j a) (k a)) r
  | .eqQuery i j vec _ next, T, r =>
      ∑ a, ‖vec a‖ ^ 2 *
        (next a (@decide (T (i a) = T (j a)) (Classical.propDecidable _))).outputProb T r

/-- Output probability at a `halt` node of a `QuantumLocalGGMAlg`. -/
theorem QuantumLocalGGMAlg.outputProb_halt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {N n : ℕ} (out : Fin n → GGMOutput α) (vec : Fin n → H)
    (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1) (T : GGMTable N) (r : α ⊕ ZMod N)
    [∀ a, Decidable ((out a).eval T = r)] :
    (QuantumLocalGGMAlg.halt out vec hNorm).outputProb T r =
      ∑ a, if (out a).eval T = r then ‖vec a‖ ^ 2 else 0 := by
  unfold outputProb
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : (out a).eval T = r <;> simp [h]

/-- Output probability at a `groupOp` node of a `QuantumLocalGGMAlg`. -/
theorem QuantumLocalGGMAlg.outputProb_groupOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {N n : ℕ} (b : Fin n → Bool) (i j k : Fin n → ℕ)
    (vec : Fin n → H) (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1)
    (next : Fin n → QuantumLocalGGMAlg H α) (T : GGMTable N) (r : α ⊕ ZMod N) :
    (QuantumLocalGGMAlg.groupOp b i j k vec hNorm next).outputProb T r =
      ∑ a, ‖vec a‖ ^ 2 * (next a).outputProb (ggmGroupOpStep T (b a) (i a) (j a) (k a)) r := by
  rfl

/-- Born-rule output probabilities of a `QuantumLocalGGMAlg` are nonnegative. -/
theorem QuantumLocalGGMAlg.outputProb_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {N : ℕ} (QAlg : QuantumLocalGGMAlg H α) :
    ∀ (T : GGMTable N) (r : α ⊕ ZMod N), 0 ≤ QAlg.outputProb T r := by
  induction QAlg with
  | halt out vec _ =>
    intro T r
    unfold outputProb
    refine Finset.sum_nonneg fun a _ ↦ ?_
    split_ifs <;> positivity
  | groupOp b i j k vec _ next ih =>
    intro T r
    unfold outputProb
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (sq_nonneg _) (ih a _ r)
  | eqQuery i j vec _ next ih =>
    intro T r
    unfold outputProb
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (sq_nonneg _) (ih a _ T r)

private noncomputable def bornPMF {H : Type*} [NormedAddCommGroup H]
    {n : ℕ} (vec : Fin n → H) (hNorm : ∑ a : Fin n, ‖vec a‖ ^ 2 = 1) : PMF (Fin n) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (‖vec a‖ ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ sq_nonneg _), hNorm, ENNReal.ofReal_one])

private noncomputable def QuantumLocalGGMAlg.compilePMF {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} :
    QuantumLocalGGMAlg H α → PMF (GGMAlg α)
  | .halt out vec hNorm =>
      (bornPMF vec hNorm).map (fun a ↦ GGMAlg.done (out a))
  | .groupOp b i j k vec hNorm next =>
      (bornPMF vec hNorm).bind (fun a ↦
        (next a).compilePMF.map (fun A ↦ GGMAlg.groupOp (b a) (i a) (j a) (k a) A))
  | .eqQuery i j vec hNorm next =>
      (bornPMF vec hNorm).bind (fun a ↦
        (next a false).compilePMF.bind (fun A₀ ↦
          (next a true).compilePMF.map (fun A₁ ↦
            GGMAlg.eqQuery (i a) (j a) (fun t ↦ if t then A₁ else A₀))))

private theorem QuantumLocalGGMAlg.compilePMF_support_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} (QAlg : QuantumLocalGGMAlg H α) :
    ∀ A ∈ QAlg.compilePMF.support, A.maxGroupOps ≤ QAlg.maxGroupOps := by
  induction QAlg with
  | halt out vec hNorm =>
    intro A hA
    simp only [compilePMF, PMF.support_map, Set.mem_image] at hA
    rcases hA with ⟨a, _, rfl⟩
    simp [GGMAlg.maxGroupOps, maxGroupOps]
  | groupOp b i j k vec hNorm next ih =>
    intro A hA
    simp only [compilePMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hA
    rcases hA with ⟨a, _, B, hB, rfl⟩
    simp only [GGMAlg.maxGroupOps, maxGroupOps]
    exact Nat.succ_le_succ (le_trans (ih a B hB)
      (Finset.le_sup (f := fun x ↦ (next x).maxGroupOps) (Finset.mem_univ a)))
  | eqQuery i j vec hNorm next ih =>
    intro A hA
    simp only [compilePMF, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hA
    rcases hA with ⟨a, _, A₀, hA₀, A₁, hA₁, rfl⟩
    simp only [GGMAlg.maxGroupOps, maxGroupOps, Bool.false_eq_true, ↓reduceIte]
    have h0 : A₀.maxGroupOps ≤ (next a false).maxGroupOps := ih a false A₀ hA₀
    have h1 : A₁.maxGroupOps ≤ (next a true).maxGroupOps := ih a true A₁ hA₁
    exact le_trans (max_le_max h0 h1)
      (Finset.le_sup (f := fun x ↦ max (next x false).maxGroupOps (next x true).maxGroupOps)
        (Finset.mem_univ a))

private theorem pmf_bind_const {X Y : Type*} (p : PMF X) (q : PMF Y) :
    p.bind (fun _ ↦ q) = q := by
  ext y
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem pmf_map_const {X Y : Type*} (p : PMF X) (y : Y) :
    p.map (fun _ ↦ y) = PMF.pure y := by
  rw [PMF.map]
  exact pmf_bind_const p (PMF.pure y)

private theorem QuantumLocalGGMAlg.compilePMF_map_run {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {N : ℕ} (QAlg : QuantumLocalGGMAlg H α) :
    ∀ (T : GGMTable N) (r : α ⊕ ZMod N),
      (QAlg.compilePMF.map (fun A ↦ A.run T) r) = ENNReal.ofReal (QAlg.outputProb T r) := by
  induction QAlg with
  | halt out vec hNorm =>
    intro T r
    classical
    simp only [compilePMF, PMF.map_comp, outputProb]
    rw [PMF.map_apply, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Function.comp_apply, GGMAlg.run_done]
      by_cases h : (out a).eval T = r
      · simp [h, bornPMF]
      · have h' : r ≠ (out a).eval T := fun heq ↦ h heq.symm
        simp [h, h']
    · intro a _
      split_ifs <;> positivity
  | groupOp b i j k vec hNorm next ih =>
    intro T r
    simp only [compilePMF, outputProb]
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [PMF.map_comp]
      have hfun : (fun A : GGMAlg α ↦ A.run T) ∘
            (fun A : GGMAlg α ↦ GGMAlg.groupOp (b a) (i a) (j a) (k a) A) =
          (fun A : GGMAlg α ↦ A.run (ggmGroupOpStep T (b a) (i a) (j a) (k a))) := by
        ext A; rfl
      rw [hfun, ih a (ggmGroupOpStep T (b a) (i a) (j a) (k a)) r]
      simp only [bornPMF, PMF.ofFintype_apply]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    · intro a _
      exact mul_nonneg (sq_nonneg _) ((next a).outputProb_nonneg _ r)
  | eqQuery i j vec hNorm next ih =>
    intro T r
    simp only [compilePMF, outputProb]
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [PMF.map_bind]
      simp only [bornPMF, PMF.ofFintype_apply]
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      by_cases hEq : T (i a) = T (j a)
      · have hd : @decide (T (i a) = T (j a)) (Classical.propDecidable _) = true := by
          simp [hEq]
        rw [hd]
        have hstep : ∀ A₀ : GGMAlg α,
            ((next a true).compilePMF.map
              (fun A₁ ↦ GGMAlg.eqQuery (i a) (j a) (fun t ↦ if t then A₁ else A₀))).map
              (fun A ↦ A.run T) =
            (next a true).compilePMF.map (fun A₁ ↦ A₁.run T) := by
          intro A₀
          rw [PMF.map_comp]
          congr 1
          ext A₁
          change (GGMAlg.eqQuery (i a) (j a) (fun t ↦ if t then A₁ else A₀)).run T = A₁.run T
          classical
          rw [GGMAlg.run_eqQuery]
          simp [hEq]
        simp_rw [hstep]
        rw [pmf_bind_const, ih a true T r]
      · have hd : @decide (T (i a) = T (j a)) (Classical.propDecidable _) = false := by
          simp [hEq]
        rw [hd]
        have hstep : ∀ A₀ : GGMAlg α,
            ((next a true).compilePMF.map
              (fun A₁ ↦ GGMAlg.eqQuery (i a) (j a) (fun t ↦ if t then A₁ else A₀))).map
              (fun A ↦ A.run T) =
            PMF.pure (A₀.run T) := by
          intro A₀
          rw [PMF.map_comp]
          have hconst : (fun A : GGMAlg α ↦ A.run T) ∘
              (fun A₁ : GGMAlg α ↦ GGMAlg.eqQuery (i a) (j a) (fun t ↦ if t then A₁ else A₀)) =
              (fun _ ↦ A₀.run T) := by
            ext A₁
            change (GGMAlg.eqQuery (i a) (j a) (fun t ↦ if t then A₁ else A₀)).run T = A₀.run T
            classical
            rw [GGMAlg.run_eqQuery]
            simp [hEq]
          rw [hconst, pmf_map_const]
        simp_rw [hstep]
        change ((next a false).compilePMF.map (fun A₀ ↦ A₀.run T)) r = _
        exact ih a false T r
    · intro a _
      exact mul_nonneg (sq_nonneg _) ((next a _).outputProb_nonneg T r)

/-- Convert any `QuantumLocalGGMAlg` making at most `Q` classical group operation queries into a
`RandGGMAlg` with the same query budget `Q` (Remark 3, `main.tex:557-559`). -/
noncomputable def QuantumLocalGGMAlg.toRandGGMAlg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {Q : ℕ} (QAlg : QuantumLocalGGMAlg H α)
    (hQ : QAlg.maxGroupOps ≤ Q) : RandGGMAlg α Q where
  dist := QAlg.compilePMF
  queryBound := fun A hA ↦ le_trans (QAlg.compilePMF_support_le A hA) hQ

/-- Exact simulation theorem for Remark 3 (`remark: quantum_alg_in_GGM`, `main.tex:557-559`):
a classical-query adversary with arbitrary quantum local computation produces the exact same
output probability distribution on every initial GGM table `T` as its compiled `RandGGMAlg` of
the same query bound `Q`. -/
theorem QuantumLocalGGMAlg.toRandGGMAlg_outputProb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} {Q N : ℕ} (QAlg : QuantumLocalGGMAlg H α)
    (hQ : QAlg.maxGroupOps ≤ Q) (T : GGMTable N) (r : α ⊕ ZMod N) :
    (QAlg.toRandGGMAlg hQ).outputProb T r = QAlg.outputProb T r := by
  unfold RandGGMAlg.outputProb RandGGMAlg.runPMF toRandGGMAlg
  rw [QAlg.compilePMF_map_run T r, ENNReal.toReal_ofReal (QAlg.outputProb_nonneg T r)]

/-! ### Multiplicative Cyclic Group Convention (`main.tex:463-468`) -/

private theorem orderOf_eq_card_of_gen {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    orderOf g = Fintype.card G := by
  classical
  rw [← Fintype.card_zpowers]
  exact Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hg x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical group isomorphism `Multiplicative (ZMod |G|) ≃* G` determined by a generator `g`
of a finite cyclic group `G` (`main.tex:463-468`), mapping `ofAdd x` to `g ^ x.val` so that
`0 ∈ ZMod |G|` corresponds to `1 ∈ G` and `1 ∈ ZMod |G|` corresponds to `g ∈ G`. -/
noncomputable def cyclicGroupEquivZMod {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    Multiplicative (ZMod (Fintype.card G)) ≃* G := by
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have hord : orderOf g = Fintype.card G := orderOf_eq_card_of_gen g hg
  let f : Multiplicative (ZMod (Fintype.card G)) →* G :=
    { toFun := fun x ↦ g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add, pow_eq_pow_iff_modEq, hord]
        exact Nat.mod_modEq _ _ }
  refine MulEquiv.ofBijective f ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card]⟩
  intro x y hxy
  have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD orderOf g] :=
    pow_eq_pow_iff_modEq.mp hxy
  rw [hord] at hmod
  have hxlt : (Multiplicative.toAdd x).val < Fintype.card G := ZMod.val_lt _
  have hylt : (Multiplicative.toAdd y).val < Fintype.card G := ZMod.val_lt _
  have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod
  exact Multiplicative.toAdd.injective ((ZMod.val_injective (Fintype.card G)) hval)

/-- Under `cyclicGroupEquivZMod`, `ofAdd 0` maps to the identity `1 ∈ G`. -/
theorem cyclicGroupEquivZMod_zero {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    cyclicGroupEquivZMod g hg (Multiplicative.ofAdd 0) = 1 := by
  simp [cyclicGroupEquivZMod]

/-- Under `cyclicGroupEquivZMod`, `ofAdd 1` maps to the generator `g ∈ G`. -/
theorem cyclicGroupEquivZMod_one {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    cyclicGroupEquivZMod g hg (Multiplicative.ofAdd 1) = g := by
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have hord : orderOf g = Fintype.card G := orderOf_eq_card_of_gen g hg
  have happ : cyclicGroupEquivZMod g hg (Multiplicative.ofAdd 1) =
      g ^ (1 : ZMod (Fintype.card G)).val := by
    simp [cyclicGroupEquivZMod]
  rw [happ]
  by_cases h1 : Fintype.card G = 1
  · have hg1 : g = 1 := by
      have hord1 : orderOf g = 1 := hord.trans h1
      exact orderOf_eq_one_iff.mp hord1
    simp [hg1]
  · have hlt : 1 < Fintype.card G := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm h1)
    have hval1 : (1 : ZMod (Fintype.card G)).val = 1 := by
      have _ : Fact (1 < Fintype.card G) := ⟨hlt⟩
      exact ZMod.val_one (Fintype.card G)
    rw [hval1, pow_one]

/-- Every finite group of prime order admits a generator (and is therefore cyclic). -/
theorem exists_generator_of_prime_card {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) :
    ∃ g : G, ∀ x : G, x ∈ Subgroup.zpowers g := by
  have _ : Fact (Nat.card G).Prime := ⟨by simpa [Nat.card_eq_fintype_card] using hp⟩
  have _ : IsCyclic G := isCyclic_of_prime_card rfl
  exact IsCyclic.exists_generator

/-! ### Group-Theoretic Problems in the Classical GGM (`subsec: Problems_in_QGGM`,
  `main.tex:471-510`) -/

/-- Initial table for the Discrete Logarithm (DL) problem on input `x : ZMod N`:
`T(1) = 1`, `T(2) = x`, and `T(i) = 0` otherwise (`main.tex:476-484`). -/
def dlInit {N : ℕ} (x : ZMod N) : GGMTable N :=
  ggmInitTable ![1, x]

/-- Initial table for the Computational Diffie-Hellman (CDH) problem on input `(x, y)`:
`T(1) = 1`, `T(2) = x`, `T(3) = y`, and `T(i) = 0` otherwise (`main.tex:486-492`). -/
def cdhInit {N : ℕ} (x y : ZMod N) : GGMTable N :=
  ggmInitTable ![1, x, y]

/-- Initial table for the Decisional Diffie-Hellman (DDH) problem on input `(x, y, z)`:
`T(1) = 1`, `T(2) = x`, `T(3) = y`, `T(4) = z`, and `T(i) = 0` otherwise (`main.tex:494-501`). -/
def ddhInit {N : ℕ} (x y z : ZMod N) : GGMTable N :=
  ggmInitTable ![1, x, y, z]

/-- Initial table for the `m`-Multiple Discrete Logarithm (`m`-MDL) problem on input
`x : Fin m → ZMod N`: `T(1) = 1`, `T(j + 2) = x j` for `j : Fin m`, and `T(i) = 0` otherwise
(`main.tex:504-510`). -/
def mdlInit {N m : ℕ} (x : Fin m → ZMod N) : GGMTable N :=
  ggmInitTable (Fin.cons 1 x)

@[simp]
theorem dlInit_one {N : ℕ} (x : ZMod N) : dlInit x 1 = 1 := by
  unfold dlInit
  exact ggmInitTable_of_mem ![1, x] ⟨0, by decide⟩

@[simp]
theorem dlInit_two {N : ℕ} (x : ZMod N) : dlInit x 2 = x := by
  unfold dlInit
  exact ggmInitTable_of_mem ![1, x] ⟨1, by decide⟩

@[simp]
theorem cdhInit_one {N : ℕ} (x y : ZMod N) : cdhInit x y 1 = 1 := by
  unfold cdhInit
  exact ggmInitTable_of_mem ![1, x, y] ⟨0, by decide⟩

@[simp]
theorem cdhInit_two {N : ℕ} (x y : ZMod N) : cdhInit x y 2 = x := by
  unfold cdhInit
  exact ggmInitTable_of_mem ![1, x, y] ⟨1, by decide⟩

@[simp]
theorem cdhInit_three {N : ℕ} (x y : ZMod N) : cdhInit x y 3 = y := by
  unfold cdhInit
  exact ggmInitTable_of_mem ![1, x, y] ⟨2, by decide⟩

@[simp]
theorem ddhInit_one {N : ℕ} (x y z : ZMod N) : ddhInit x y z 1 = 1 := by
  unfold ddhInit
  exact ggmInitTable_of_mem ![1, x, y, z] ⟨0, by decide⟩

@[simp]
theorem ddhInit_two {N : ℕ} (x y z : ZMod N) : ddhInit x y z 2 = x := by
  unfold ddhInit
  exact ggmInitTable_of_mem ![1, x, y, z] ⟨1, by decide⟩

@[simp]
theorem ddhInit_three {N : ℕ} (x y z : ZMod N) : ddhInit x y z 3 = y := by
  unfold ddhInit
  exact ggmInitTable_of_mem ![1, x, y, z] ⟨2, by decide⟩

@[simp]
theorem ddhInit_four {N : ℕ} (x y z : ZMod N) : ddhInit x y z 4 = z := by
  unfold ddhInit
  exact ggmInitTable_of_mem ![1, x, y, z] ⟨3, by decide⟩

@[simp]
theorem mdlInit_one {N m : ℕ} (x : Fin m → ZMod N) : mdlInit x 1 = 1 := by
  unfold mdlInit
  simpa using ggmInitTable_of_mem (Fin.cons 1 x) ⟨0, Nat.succ_pos m⟩

/-- Slot `j + 2` in `mdlInit x` stores `x j`. -/
theorem mdlInit_succ {N m : ℕ} (x : Fin m → ZMod N) (j : Fin m) :
    mdlInit x (j.1 + 2) = x j := by
  unfold mdlInit
  simpa using ggmInitTable_of_mem (Fin.cons 1 x) j.succ

/-- Outside slots `1` and `2`, `dlInit x` is `0`. -/
theorem dlInit_of_ne {N : ℕ} (x : ZMod N) {r : ℕ} (h1 : r ≠ 1) (h2 : r ≠ 2) :
    dlInit x r = 0 := by
  have hnot : ¬ (1 ≤ r ∧ r ≤ 2) := by omega
  simp [dlInit, ggmInitTable, hnot]

/-- Outside slots `1, 2, 3`, `cdhInit x y` is `0`. -/
theorem cdhInit_of_ne {N : ℕ} (x y : ZMod N) {r : ℕ} (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) :
    cdhInit x y r = 0 := by
  have hnot : ¬ (1 ≤ r ∧ r ≤ 3) := by omega
  simp [cdhInit, ggmInitTable, hnot]

/-- Outside slots `1, 2, 3, 4`, `ddhInit x y z` is `0`. -/
theorem ddhInit_of_ne {N : ℕ} (x y z : ZMod N) {r : ℕ}
    (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4) :
    ddhInit x y z r = 0 := by
  have hnot : ¬ (1 ≤ r ∧ r ≤ 4) := by omega
  simp [ddhInit, ggmInitTable, hnot]

/-- Slot `0` of `mdlInit x` is `0`. -/
@[simp]
theorem mdlInit_zero {N m : ℕ} (x : Fin m → ZMod N) : mdlInit x 0 = 0 :=
  ggmInitTable_zero _

/-- Slots strictly above `m + 1` in `mdlInit x` are `0`. -/
theorem mdlInit_of_gt {N m : ℕ} (x : Fin m → ZMod N) {r : ℕ} (hr : m + 1 < r) :
    mdlInit x r = 0 :=
  ggmInitTable_of_gt _ hr

/-! #### Advantages for Deterministic GGM Algorithms -/

/-- Advantage of a deterministic GGM algorithm on the Discrete Logarithm (DL) problem over
`ZMod N` (`main.tex:480-483`). -/
noncomputable def dlAdvantage (N : ℕ) [NeZero N] (A : GGMAlg (ZMod N)) : ℝ :=
  (∑ x : ZMod N, @ite ℝ (A.run (dlInit x) = Sum.inl x) (Classical.propDecidable _) 1 0) / (N : ℝ)

/-- Advantage of a deterministic GGM algorithm on the Computational Diffie-Hellman (CDH) problem
over `ZMod N`: the adversary must output `group i` with `T(i) = x * y` (`main.tex:488-492`). -/
noncomputable def cdhAdvantage {α : Type*} (N : ℕ) [NeZero N] (A : GGMAlg α) : ℝ :=
  (∑ p : ZMod N × ZMod N,
    @ite ℝ (A.run (cdhInit p.1 p.2) = Sum.inr (p.1 * p.2)) (Classical.propDecidable _) 1 0) /
    ((N : ℝ) ^ 2)

/-- Acceptance probability of a deterministic GGM algorithm in the real DDH game
`(g, g^x, g^y, g^{xy})` (`main.tex:498`). -/
noncomputable def ddhRealProb (N : ℕ) [NeZero N] (A : GGMAlg Bool) : ℝ :=
  (∑ p : ZMod N × ZMod N,
    @ite ℝ (A.run (ddhInit p.1 p.2 (p.1 * p.2)) = Sum.inl true) (Classical.propDecidable _) 1 0) /
    ((N : ℝ) ^ 2)

/-- Acceptance probability of a deterministic GGM algorithm in the random DDH game
`(g, g^x, g^y, g^r)` (`main.tex:499`). -/
noncomputable def ddhRandProb (N : ℕ) [NeZero N] (A : GGMAlg Bool) : ℝ :=
  (∑ p : ZMod N × ZMod N × ZMod N,
    @ite ℝ (A.run (ddhInit p.1 p.2.1 p.2.2) = Sum.inl true) (Classical.propDecidable _) 1 0) /
    ((N : ℝ) ^ 3)

/-- Advantage of a deterministic GGM algorithm on the Decisional Diffie-Hellman (DDH) problem
over `ZMod N` (`main.tex:497-501`). -/
noncomputable def ddhAdvantage (N : ℕ) [NeZero N] (A : GGMAlg Bool) : ℝ :=
  |ddhRealProb N A - ddhRandProb N A|

/-- Advantage of a deterministic GGM algorithm on the `m`-Multiple Discrete Logarithm (`m`-MDL)
problem over `ZMod N` (`main.tex:506-510`). -/
noncomputable def mdlAdvantage (N m : ℕ) [NeZero N] (A : GGMAlg (Fin m → ZMod N)) : ℝ :=
  (∑ x : Fin m → ZMod N,
    @ite ℝ (A.run (mdlInit x) = Sum.inl x) (Classical.propDecidable _) 1 0) / ((N : ℝ) ^ m)

/-- Deterministic DL advantage is nonnegative and at most `1`. -/
theorem dlAdvantage_nonneg_le_one (N : ℕ) [NeZero N] (A : GGMAlg (ZMod N)) :
    0 ≤ dlAdvantage N A ∧ dlAdvantage N A ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  unfold dlAdvantage
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hN.le
  · rw [div_le_one hN]
    calc ∑ x : ZMod N, @ite ℝ (A.run (dlInit x) = Sum.inl x) (Classical.propDecidable _) 1 0
        ≤ ∑ _x : ZMod N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (N : ℝ) := by simp [ZMod.card]

/-- Deterministic CDH advantage is nonnegative and at most `1`. -/
theorem cdhAdvantage_nonneg_le_one {α : Type*} (N : ℕ) [NeZero N] (A : GGMAlg α) :
    0 ≤ cdhAdvantage N A ∧ cdhAdvantage N A ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  unfold cdhAdvantage
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hN.le
  · rw [div_le_one hN]
    calc ∑ p : ZMod N × ZMod N,
          @ite ℝ (A.run (cdhInit p.1 p.2) = Sum.inr (p.1 * p.2)) (Classical.propDecidable _) 1 0
        ≤ ∑ _p : ZMod N × ZMod N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (N : ℝ) ^ 2 := by simp [ZMod.card, sq]

/-- Deterministic DDH real and random probabilities lie in `[0, 1]`. -/
theorem ddhProbs_mem_Icc (N : ℕ) [NeZero N] (A : GGMAlg Bool) :
    (0 ≤ ddhRealProb N A ∧ ddhRealProb N A ≤ 1) ∧
    (0 ≤ ddhRandProb N A ∧ ddhRandProb N A ≤ 1) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN 2
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hN 3
  unfold ddhRealProb ddhRandProb
  refine ⟨⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hN2.le, ?_⟩,
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hN3.le, ?_⟩⟩
  · rw [div_le_one hN2]
    calc ∑ p : ZMod N × ZMod N,
          @ite ℝ (A.run (ddhInit p.1 p.2 (p.1 * p.2)) = Sum.inl true)
            (Classical.propDecidable _) 1 0
        ≤ ∑ _p : ZMod N × ZMod N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (N : ℝ) ^ 2 := by simp [ZMod.card, sq]
  · rw [div_le_one hN3]
    calc ∑ p : ZMod N × ZMod N × ZMod N,
          @ite ℝ (A.run (ddhInit p.1 p.2.1 p.2.2) = Sum.inl true)
            (Classical.propDecidable _) 1 0
        ≤ ∑ _p : ZMod N × ZMod N × ZMod N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (N : ℝ) ^ 3 := by
        simp [ZMod.card, pow_succ, mul_assoc]

/-- Deterministic `m`-MDL advantage is nonnegative and at most `1`. -/
theorem mdlAdvantage_nonneg_le_one (N m : ℕ) [NeZero N] (A : GGMAlg (Fin m → ZMod N)) :
    0 ≤ mdlAdvantage N m A ∧ mdlAdvantage N m A ≤ 1 := by
  have hNm : (0 : ℝ) < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) m
  unfold mdlAdvantage
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hNm.le
  · rw [div_le_one hNm]
    calc ∑ x : Fin m → ZMod N,
          @ite ℝ (A.run (mdlInit x) = Sum.inl x) (Classical.propDecidable _) 1 0
        ≤ ∑ _x : Fin m → ZMod N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (N : ℝ) ^ m := by simp [ZMod.card]

/-! #### Advantages for Randomized and Quantum-Local GGM Algorithms -/

/-- Advantage of a randomized GGM algorithm on DL over `ZMod N`. -/
noncomputable def dlAdvantageRand (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg (ZMod N) Q) : ℝ :=
  (∑ x : ZMod N, R.outputProb (dlInit x) (Sum.inl x)) / (N : ℝ)

/-- Advantage of a randomized GGM algorithm on CDH over `ZMod N`. -/
noncomputable def cdhAdvantageRand {α : Type*} (N : ℕ) [NeZero N] {Q : ℕ}
    (R : RandGGMAlg α Q) : ℝ :=
  (∑ p : ZMod N × ZMod N, R.outputProb (cdhInit p.1 p.2) (Sum.inr (p.1 * p.2))) / ((N : ℝ) ^ 2)

/-- Real-game acceptance probability of a randomized GGM algorithm on DDH over `ZMod N`. -/
noncomputable def ddhRealProbRand (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg Bool Q) : ℝ :=
  (∑ p : ZMod N × ZMod N, R.outputProb (ddhInit p.1 p.2 (p.1 * p.2)) (Sum.inl true)) /
    ((N : ℝ) ^ 2)

/-- Random-game acceptance probability of a randomized GGM algorithm on DDH over `ZMod N`. -/
noncomputable def ddhRandProbRand (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg Bool Q) : ℝ :=
  (∑ p : ZMod N × ZMod N × ZMod N, R.outputProb (ddhInit p.1 p.2.1 p.2.2) (Sum.inl true)) /
    ((N : ℝ) ^ 3)

/-- Advantage of a randomized GGM algorithm on DDH over `ZMod N`. -/
noncomputable def ddhAdvantageRand (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg Bool Q) : ℝ :=
  |ddhRealProbRand N R - ddhRandProbRand N R|

/-- Advantage of a randomized GGM algorithm on `m`-MDL over `ZMod N`. -/
noncomputable def mdlAdvantageRand (N m : ℕ) [NeZero N] {Q : ℕ}
    (R : RandGGMAlg (Fin m → ZMod N) Q) : ℝ :=
  (∑ x : Fin m → ZMod N, R.outputProb (mdlInit x) (Sum.inl x)) / ((N : ℝ) ^ m)

/-- Advantage of a quantum-local classical-query GGM adversary on DL over `ZMod N`. -/
noncomputable def dlAdvantageQuantumLocal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] (A : QuantumLocalGGMAlg H (ZMod N)) : ℝ :=
  (∑ x : ZMod N, A.outputProb (dlInit x) (Sum.inl x)) / (N : ℝ)

/-- Advantage of a quantum-local classical-query GGM adversary on CDH over `ZMod N`. -/
noncomputable def cdhAdvantageQuantumLocal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} (N : ℕ) [NeZero N] (A : QuantumLocalGGMAlg H α) : ℝ :=
  (∑ p : ZMod N × ZMod N, A.outputProb (cdhInit p.1 p.2) (Sum.inr (p.1 * p.2))) / ((N : ℝ) ^ 2)

/-- Advantage of a quantum-local classical-query GGM adversary on DDH over `ZMod N`. -/
noncomputable def ddhAdvantageQuantumLocal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] (A : QuantumLocalGGMAlg H Bool) : ℝ :=
  |(∑ p : ZMod N × ZMod N, A.outputProb (ddhInit p.1 p.2 (p.1 * p.2)) (Sum.inl true)) /
      ((N : ℝ) ^ 2) -
   (∑ p : ZMod N × ZMod N × ZMod N, A.outputProb (ddhInit p.1 p.2.1 p.2.2) (Sum.inl true)) /
      ((N : ℝ) ^ 3)|

/-- Advantage of a quantum-local classical-query GGM adversary on `m`-MDL over `ZMod N`. -/
noncomputable def mdlAdvantageQuantumLocal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N m : ℕ) [NeZero N]
    (A : QuantumLocalGGMAlg H (Fin m → ZMod N)) : ℝ :=
  (∑ x : Fin m → ZMod N, A.outputProb (mdlInit x) (Sum.inl x)) / ((N : ℝ) ^ m)

/-! #### Reduction of Randomized & Quantum-Local Advantages to Deterministic Bounds -/

private theorem rand_avg_eq_tsum {α ι : Type*} [Fintype ι] {Q N : ℕ}
    (R : RandGGMAlg α Q) (T : ι → GGMTable N) (target : ι → α ⊕ ZMod N) (d : ℝ) :
    (∑ x : ι, R.outputProb (T x) (target x)) / d =
      ∑' A : GGMAlg α, (R.dist A).toReal *
        ((∑ x : ι, @ite ℝ (A.run (T x) = target x) (Classical.propDecidable _) 1 0) / d) := by
  classical
  have hterm : ∀ x : ι, R.outputProb (T x) (target x) =
      ∑' A : GGMAlg α, (R.dist A).toReal *
        (@ite ℝ (A.run (T x) = target x) (Classical.propDecidable _) 1 0) :=
    fun x ↦ R.outputProb_eq_tsum (T x) (target x)
  simp_rw [hterm]
  have hsum : ∀ x : ι, Summable (fun A : GGMAlg α ↦ (R.dist A).toReal *
      (@ite ℝ (A.run (T x) = target x) (Classical.propDecidable _) 1 0)) := by
    intro x
    exact pmf_weighted_summable R.dist (M := 1) fun A ↦ by split_ifs <;> norm_num
  rw [← Summable.tsum_finsetSum (fun x _ ↦ hsum x)]
  rw [← tsum_div_const]
  congr 1
  ext A
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Randomized DL advantage equals the expected deterministic DL advantage. -/
theorem dlAdvantageRand_eq_tsum (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg (ZMod N) Q) :
    dlAdvantageRand N R = ∑' A : GGMAlg (ZMod N), (R.dist A).toReal * dlAdvantage N A := by
  unfold dlAdvantageRand
  rw [rand_avg_eq_tsum R dlInit Sum.inl (N : ℝ)]
  rfl

/-- Randomized CDH advantage equals the expected deterministic CDH advantage. -/
theorem cdhAdvantageRand_eq_tsum {α : Type*} (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg α Q) :
    cdhAdvantageRand N R = ∑' A : GGMAlg α, (R.dist A).toReal * cdhAdvantage N A := by
  unfold cdhAdvantageRand
  rw [rand_avg_eq_tsum (ι := ZMod N × ZMod N) R
    (fun p ↦ cdhInit p.1 p.2) (fun p ↦ Sum.inr (p.1 * p.2)) ((N : ℝ) ^ 2)]
  rfl

/-- Randomized `m`-MDL advantage equals the expected deterministic `m`-MDL advantage. -/
theorem mdlAdvantageRand_eq_tsum (N m : ℕ) [NeZero N] {Q : ℕ}
    (R : RandGGMAlg (Fin m → ZMod N) Q) :
    mdlAdvantageRand N m R =
      ∑' A : GGMAlg (Fin m → ZMod N), (R.dist A).toReal * mdlAdvantage N m A := by
  unfold mdlAdvantageRand
  rw [rand_avg_eq_tsum R mdlInit Sum.inl ((N : ℝ) ^ m)]
  rfl

/-- If every deterministic GGM algorithm with `maxGroupOps ≤ Q` has DL advantage `≤ B`, then every
randomized GGM algorithm with budget `Q` has DL advantage `≤ B`. -/
theorem dlAdvantageRand_le_of_det (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg (ZMod N) Q) {B : ℝ}
    (hB : ∀ A : GGMAlg (ZMod N), A.maxGroupOps ≤ Q → dlAdvantage N A ≤ B) :
    dlAdvantageRand N R ≤ B := by
  rw [dlAdvantageRand_eq_tsum]
  refine pmf_weighted_tsum_le R.dist (M := 1) (fun A hA ↦ hB A (R.queryBound A hA)) fun A ↦ ?_
  have h := dlAdvantage_nonneg_le_one N A
  rw [abs_of_nonneg h.1]
  exact h.2

/-- If every deterministic GGM algorithm with `maxGroupOps ≤ Q` has CDH advantage `≤ B`, then
every randomized GGM algorithm with budget `Q` has CDH advantage `≤ B`. -/
theorem cdhAdvantageRand_le_of_det {α : Type*} (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg α Q)
    {B : ℝ} (hB : ∀ A : GGMAlg α, A.maxGroupOps ≤ Q → cdhAdvantage N A ≤ B) :
    cdhAdvantageRand N R ≤ B := by
  rw [cdhAdvantageRand_eq_tsum]
  refine pmf_weighted_tsum_le R.dist (M := 1) (fun A hA ↦ hB A (R.queryBound A hA)) fun A ↦ ?_
  have h := cdhAdvantage_nonneg_le_one N A
  rw [abs_of_nonneg h.1]
  exact h.2

/-- If every deterministic GGM algorithm with `maxGroupOps ≤ Q` has DDH advantage `≤ B`, then
every randomized GGM algorithm with budget `Q` has DDH advantage `≤ B`. -/
theorem ddhAdvantageRand_le_of_det (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg Bool Q) {B : ℝ}
    (hB : ∀ A : GGMAlg Bool, A.maxGroupOps ≤ Q → ddhAdvantage N A ≤ B) :
    ddhAdvantageRand N R ≤ B := by
  have hReal : ddhRealProbRand N R =
      ∑' A : GGMAlg Bool, (R.dist A).toReal * ddhRealProb N A := by
    unfold ddhRealProbRand
    rw [rand_avg_eq_tsum (ι := ZMod N × ZMod N) R
      (fun p ↦ ddhInit p.1 p.2 (p.1 * p.2)) (fun _ ↦ Sum.inl true) ((N : ℝ) ^ 2)]
    congr 1
  have hRand : ddhRandProbRand N R =
      ∑' A : GGMAlg Bool, (R.dist A).toReal * ddhRandProb N A := by
    unfold ddhRandProbRand
    rw [rand_avg_eq_tsum (ι := ZMod N × ZMod N × ZMod N) R
      (fun p ↦ ddhInit p.1 p.2.1 p.2.2) (fun _ ↦ Sum.inl true) ((N : ℝ) ^ 3)]
    congr 1
  have hsReal : Summable (fun A : GGMAlg Bool ↦ (R.dist A).toReal * ddhRealProb N A) :=
    pmf_weighted_summable R.dist (M := 1) fun A ↦ by
      have h := (ddhProbs_mem_Icc N A).1
      rw [abs_of_nonneg h.1]; exact h.2
  have hsRand : Summable (fun A : GGMAlg Bool ↦ (R.dist A).toReal * ddhRandProb N A) :=
    pmf_weighted_summable R.dist (M := 1) fun A ↦ by
      have h := (ddhProbs_mem_Icc N A).2
      rw [abs_of_nonneg h.1]; exact h.2
  have hsDiff : Summable (fun A : GGMAlg Bool ↦
      (R.dist A).toReal * (ddhRealProb N A - ddhRandProb N A)) := by
    have hsub := hsReal.sub hsRand
    simpa [mul_sub] using hsub
  have hsAbs : Summable (fun A : GGMAlg Bool ↦ (R.dist A).toReal * ddhAdvantage N A) :=
    pmf_weighted_summable R.dist (M := 1) fun A ↦ by
      have h := ddhProbs_mem_Icc N A
      unfold ddhAdvantage
      rw [abs_abs, abs_le]
      constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  unfold ddhAdvantageRand
  rw [hReal, hRand, ← hsReal.tsum_sub hsRand]
  have hrew : (fun A : GGMAlg Bool ↦ (R.dist A).toReal * ddhRealProb N A -
        (R.dist A).toReal * ddhRandProb N A) =
      (fun A : GGMAlg Bool ↦ (R.dist A).toReal * (ddhRealProb N A - ddhRandProb N A)) := by
    ext A; ring
  rw [hrew]
  have hnorm : |∑' A : GGMAlg Bool, (R.dist A).toReal * (ddhRealProb N A - ddhRandProb N A)| ≤
      ∑' A : GGMAlg Bool, (R.dist A).toReal * ddhAdvantage N A := by
    have h1 := norm_tsum_le_tsum_norm (f := fun A : GGMAlg Bool ↦
      (R.dist A).toReal * (ddhRealProb N A - ddhRandProb N A)) (by
      refine hsAbs.congr fun A ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      rfl)
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 (le_of_eq ?_)
    congr 1
    ext A
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rfl
  refine le_trans hnorm (pmf_weighted_tsum_le R.dist (M := 1)
    (fun A hA ↦ hB A (R.queryBound A hA)) fun A ↦ ?_)
  have h := ddhProbs_mem_Icc N A
  unfold ddhAdvantage
  rw [abs_abs, abs_le]
  constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

/-- If every deterministic GGM algorithm with `maxGroupOps ≤ Q` has `m`-MDL advantage `≤ B`, then
every randomized GGM algorithm with budget `Q` has `m`-MDL advantage `≤ B`. -/
theorem mdlAdvantageRand_le_of_det (N m : ℕ) [NeZero N] {Q : ℕ}
    (R : RandGGMAlg (Fin m → ZMod N) Q) {B : ℝ}
    (hB : ∀ A : GGMAlg (Fin m → ZMod N), A.maxGroupOps ≤ Q → mdlAdvantage N m A ≤ B) :
    mdlAdvantageRand N m R ≤ B := by
  rw [mdlAdvantageRand_eq_tsum]
  refine pmf_weighted_tsum_le R.dist (M := 1) (fun A hA ↦ hB A (R.queryBound A hA)) fun A ↦ ?_
  have h := mdlAdvantage_nonneg_le_one N m A
  rw [abs_of_nonneg h.1]
  exact h.2

/-- A quantum-local classical-query GGM adversary achieves the exact same DL advantage as its
compiled `RandGGMAlg`. -/
theorem dlAdvantageQuantumLocal_eq_rand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] {Q : ℕ}
    (A : QuantumLocalGGMAlg H (ZMod N)) (hQ : A.maxGroupOps ≤ Q) :
    dlAdvantageQuantumLocal N A = dlAdvantageRand N (A.toRandGGMAlg hQ) := by
  unfold dlAdvantageQuantumLocal dlAdvantageRand
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ (A.toRandGGMAlg_outputProb hQ _ _).symm

/-- A quantum-local classical-query GGM adversary achieves the exact same CDH advantage as its
compiled `RandGGMAlg`. -/
theorem cdhAdvantageQuantumLocal_eq_rand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {α : Type*} (N : ℕ) [NeZero N] {Q : ℕ}
    (A : QuantumLocalGGMAlg H α) (hQ : A.maxGroupOps ≤ Q) :
    cdhAdvantageQuantumLocal N A = cdhAdvantageRand N (A.toRandGGMAlg hQ) := by
  unfold cdhAdvantageQuantumLocal cdhAdvantageRand
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ (A.toRandGGMAlg_outputProb hQ _ _).symm

/-- A quantum-local classical-query GGM adversary achieves the exact same DDH advantage as its
compiled `RandGGMAlg`. -/
theorem ddhAdvantageQuantumLocal_eq_rand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] {Q : ℕ}
    (A : QuantumLocalGGMAlg H Bool) (hQ : A.maxGroupOps ≤ Q) :
    ddhAdvantageQuantumLocal N A = ddhAdvantageRand N (A.toRandGGMAlg hQ) := by
  unfold ddhAdvantageQuantumLocal ddhAdvantageRand ddhRealProbRand ddhRandProbRand
  congr 1
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun p _ ↦ (A.toRandGGMAlg_outputProb hQ _ _).symm
  · congr 1
    exact Finset.sum_congr rfl fun p _ ↦ (A.toRandGGMAlg_outputProb hQ _ _).symm

/-- Express deterministic DL advantage via the cardinality of the winning filter. -/
theorem dlAdvantage_eq_card_div (N : ℕ) [NeZero N] (A : GGMAlg (ZMod N))
    [DecidablePred fun x : ZMod N ↦ A.run (dlInit x) = Sum.inl x] :
    dlAdvantage N A =
      ((Finset.univ.filter fun x : ZMod N ↦ A.run (dlInit x) = Sum.inl x).card : ℝ) / (N : ℝ) := by
  unfold dlAdvantage
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : A.run (dlInit x) = Sum.inl x <;> simp [h]

/-- Express deterministic CDH advantage via the cardinality of the winning filter. -/
theorem cdhAdvantage_eq_card_div {α : Type*} (N : ℕ) [NeZero N] (A : GGMAlg α)
    [DecidablePred fun p : ZMod N × ZMod N ↦ A.run (cdhInit p.1 p.2) = Sum.inr (p.1 * p.2)] :
    cdhAdvantage N A =
      ((Finset.univ.filter fun p : ZMod N × ZMod N ↦
        A.run (cdhInit p.1 p.2) = Sum.inr (p.1 * p.2)).card : ℝ) / ((N : ℝ) ^ 2) := by
  unfold cdhAdvantage
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : A.run (cdhInit p.1 p.2) = Sum.inr (p.1 * p.2) <;> simp [h]

/-- Express deterministic real-game DDH acceptance probability via filter cardinality. -/
theorem ddhRealProb_eq_card_div (N : ℕ) [NeZero N] (A : GGMAlg Bool)
    [DecidablePred fun p : ZMod N × ZMod N ↦
      A.run (ddhInit p.1 p.2 (p.1 * p.2)) = Sum.inl true] :
    ddhRealProb N A =
      ((Finset.univ.filter fun p : ZMod N × ZMod N ↦
        A.run (ddhInit p.1 p.2 (p.1 * p.2)) = Sum.inl true).card : ℝ) / ((N : ℝ) ^ 2) := by
  unfold ddhRealProb
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : A.run (ddhInit p.1 p.2 (p.1 * p.2)) = Sum.inl true <;> simp [h]

/-- Express deterministic random-game DDH acceptance probability via filter cardinality. -/
theorem ddhRandProb_eq_card_div (N : ℕ) [NeZero N] (A : GGMAlg Bool)
    [DecidablePred fun p : ZMod N × ZMod N × ZMod N ↦
      A.run (ddhInit p.1 p.2.1 p.2.2) = Sum.inl true] :
    ddhRandProb N A =
      ((Finset.univ.filter fun p : ZMod N × ZMod N × ZMod N ↦
        A.run (ddhInit p.1 p.2.1 p.2.2) = Sum.inl true).card : ℝ) / ((N : ℝ) ^ 3) := by
  unfold ddhRandProb
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : A.run (ddhInit p.1 p.2.1 p.2.2) = Sum.inl true <;> simp [h]

/-- Characterize deterministic DDH advantage as the absolute difference of real and random
acceptance probabilities. -/
theorem ddhAdvantage_eq_abs (N : ℕ) [NeZero N] (A : GGMAlg Bool) :
    ddhAdvantage N A = |ddhRealProb N A - ddhRandProb N A| := by rfl

/-- Express deterministic `m`-MDL advantage via the cardinality of the winning filter. -/
theorem mdlAdvantage_eq_card_div (N m : ℕ) [NeZero N] (A : GGMAlg (Fin m → ZMod N))
    [DecidablePred fun x : Fin m → ZMod N ↦ A.run (mdlInit x) = Sum.inl x] :
    mdlAdvantage N m A =
      ((Finset.univ.filter fun x : Fin m → ZMod N ↦ A.run (mdlInit x) = Sum.inl x).card : ℝ) /
        ((N : ℝ) ^ m) := by
  unfold mdlAdvantage
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : A.run (mdlInit x) = Sum.inl x <;> simp [h]

/-- If a deterministic `m`-MDL algorithm succeeds on every input `x`, its advantage is `1`. -/
theorem mdlAdvantage_eq_one_of_forall (N m : ℕ) [NeZero N] (A : GGMAlg (Fin m → ZMod N))
    (hall : ∀ x : Fin m → ZMod N, A.run (mdlInit x) = Sum.inl x) :
    mdlAdvantage N m A = 1 := by
  unfold mdlAdvantage
  have hNm : ((N : ℝ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hsum : (∑ x : Fin m → ZMod N,
      @ite ℝ (A.run (mdlInit x) = Sum.inl x) (Classical.propDecidable _) 1 0) =
      (N : ℝ) ^ m := by
    simp [hall, ZMod.card]
  rw [hsum, div_self hNm]

/-- Express randomized DL advantage as a uniform average of `outputProb`. -/
theorem dlAdvantageRand_eq_sum_div (N : ℕ) [NeZero N] {Q : ℕ} (R : RandGGMAlg (ZMod N) Q) :
    dlAdvantageRand N R = (∑ x : ZMod N, R.outputProb (dlInit x) (Sum.inl x)) / (N : ℝ) := by rfl

/-- Express randomized CDH advantage as a uniform average of `outputProb`. -/
theorem cdhAdvantageRand_eq_sum_div {α : Type*} (N : ℕ) [NeZero N] {Q : ℕ}
    (R : RandGGMAlg α Q) :
    cdhAdvantageRand N R =
      (∑ p : ZMod N × ZMod N, R.outputProb (cdhInit p.1 p.2) (Sum.inr (p.1 * p.2))) /
        ((N : ℝ) ^ 2) := by rfl

/-- Express quantum-local DL advantage as a uniform average of `outputProb`. -/
theorem dlAdvantageQuantumLocal_eq_sum_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] (A : QuantumLocalGGMAlg H (ZMod N)) :
    dlAdvantageQuantumLocal N A =
      (∑ x : ZMod N, A.outputProb (dlInit x) (Sum.inl x)) / (N : ℝ) := by rfl

/-- Randomized `m`-MDL advantage of an embedded deterministic algorithm equals its deterministic
`m`-MDL advantage. -/
theorem mdlAdvantageRand_toRand (N m : ℕ) [NeZero N] {Q : ℕ} (A : GGMAlg (Fin m → ZMod N))
    (hQ : A.maxGroupOps ≤ Q) :
    mdlAdvantageRand N m (A.toRand hQ) = mdlAdvantage N m A := by
  rw [mdlAdvantageRand_eq_tsum]
  dsimp only [GGMAlg.toRand]
  rw [tsum_eq_single A]
  · simp [PMF.pure_apply]
  · intro B hBA
    simp [PMF.pure_apply, hBA]

/-- A quantum-local classical-query GGM adversary achieves the exact same `m`-MDL advantage as its
compiled `RandGGMAlg`. -/
theorem mdlAdvantageQuantumLocal_eq_rand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N m : ℕ) [NeZero N] {Q : ℕ}
    (A : QuantumLocalGGMAlg H (Fin m → ZMod N)) (hQ : A.maxGroupOps ≤ Q) :
    mdlAdvantageQuantumLocal N m A = mdlAdvantageRand N m (A.toRandGGMAlg hQ) := by
  unfold mdlAdvantageQuantumLocal mdlAdvantageRand
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ (A.toRandGGMAlg_outputProb hQ _ _).symm

/-! #### Multiplicative Cyclic-Group Problem Advantages (`main.tex:463-510`) -/

/-- Discrete logarithm `log_g h ∈ ZMod |G|` of `h ∈ G` with respect to a generator `g` of a finite
cyclic group `G` (`main.tex:464-466`). -/
noncomputable def dlog {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (h : G) : ZMod (Fintype.card G) :=
  Multiplicative.toAdd ((cyclicGroupEquivZMod g hg).symm h)

/-- Bijection `G ≃ ZMod |G|` given by `dlog g hg`. -/
noncomputable def dlogEquiv {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : G ≃ ZMod (Fintype.card G) :=
  (cyclicGroupEquivZMod g hg).symm.toEquiv.trans Multiplicative.toAdd

/-- Fundamental discrete-logarithm identity: `g ^ (dlog g hg h).val = h`. -/
theorem pow_dlog {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (h : G) :
    g ^ (dlog g hg h).val = h := by
  have happ : cyclicGroupEquivZMod g hg ((cyclicGroupEquivZMod g hg).symm h) = h :=
    (cyclicGroupEquivZMod g hg).apply_symm_apply h
  have heval : ∀ y, cyclicGroupEquivZMod g hg y = g ^ (Multiplicative.toAdd y).val := by
    intro y
    simp [cyclicGroupEquivZMod]
  rw [heval] at happ
  exact happ

/-- DL advantage of a randomized GGM algorithm sampled uniformly over a finite cyclic group `G`
with generator `g` (`main.tex:480-483`). -/
noncomputable def dlAdvantageGroup {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {Q : ℕ}
    (R : RandGGMAlg (ZMod (Fintype.card G)) Q) : ℝ :=
  (∑ h : G, R.outputProb (dlInit (dlog g hg h)) (Sum.inl (dlog g hg h))) /
    (Fintype.card G : ℝ)

/-- CDH advantage of a randomized GGM algorithm sampled uniformly over `G × G` with generator `g`
(`main.tex:488-492`). -/
noncomputable def cdhAdvantageGroup {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {α : Type*} {Q : ℕ}
    (R : RandGGMAlg α Q) : ℝ :=
  (∑ p : G × G,
    R.outputProb (cdhInit (dlog g hg p.1) (dlog g hg p.2))
      (Sum.inr (dlog g hg p.1 * dlog g hg p.2))) / ((Fintype.card G : ℝ) ^ 2)

/-- DDH advantage of a randomized GGM algorithm sampled uniformly over `G × G` vs `G × G × G` with
generator `g` (`main.tex:497-501`). -/
noncomputable def ddhAdvantageGroup {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {Q : ℕ}
    (R : RandGGMAlg Bool Q) : ℝ :=
  |(∑ p : G × G,
      R.outputProb (ddhInit (dlog g hg p.1) (dlog g hg p.2) (dlog g hg p.1 * dlog g hg p.2))
        (Sum.inl true)) / ((Fintype.card G : ℝ) ^ 2) -
   (∑ p : G × G × G,
      R.outputProb (ddhInit (dlog g hg p.1) (dlog g hg p.2.1) (dlog g hg p.2.2))
        (Sum.inl true)) / ((Fintype.card G : ℝ) ^ 3)|

/-- `m`-MDL advantage of a randomized GGM algorithm sampled uniformly over `Fin m → G` with
generator `g` (`main.tex:506-510`). -/
noncomputable def mdlAdvantageGroup {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (m : ℕ) {Q : ℕ}
    (R : RandGGMAlg (Fin m → ZMod (Fintype.card G)) Q) : ℝ :=
  (∑ h : Fin m → G,
    R.outputProb (mdlInit (fun i ↦ dlog g hg (h i))) (Sum.inl (fun i ↦ dlog g hg (h i)))) /
      ((Fintype.card G : ℝ) ^ m)

/-- The group-level DL advantage over `(G, g)` coincides with `dlAdvantageRand |G| R`. -/
theorem dlAdvantageGroup_eq_rand {G : Type*} [Group G] [Fintype G] [NeZero (Fintype.card G)]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {Q : ℕ}
    (R : RandGGMAlg (ZMod (Fintype.card G)) Q) :
    dlAdvantageGroup g hg R = dlAdvantageRand (Fintype.card G) R := by
  unfold dlAdvantageGroup dlAdvantageRand
  congr 1
  exact Fintype.sum_equiv (dlogEquiv g hg) _ _ fun _ ↦ rfl

/-- The group-level CDH advantage over `(G, g)` coincides with `cdhAdvantageRand |G| R`. -/
theorem cdhAdvantageGroup_eq_rand {G : Type*} [Group G] [Fintype G] [NeZero (Fintype.card G)]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {α : Type*} {Q : ℕ}
    (R : RandGGMAlg α Q) :
    cdhAdvantageGroup g hg R = cdhAdvantageRand (Fintype.card G) R := by
  unfold cdhAdvantageGroup cdhAdvantageRand
  congr 1
  exact Fintype.sum_equiv ((dlogEquiv g hg).prodCongr (dlogEquiv g hg)) _ _ fun _ ↦ rfl

/-- The group-level DDH advantage over `(G, g)` coincides with `ddhAdvantageRand |G| R`. -/
theorem ddhAdvantageGroup_eq_rand {G : Type*} [Group G] [Fintype G] [NeZero (Fintype.card G)]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {Q : ℕ}
    (R : RandGGMAlg Bool Q) :
    ddhAdvantageGroup g hg R = ddhAdvantageRand (Fintype.card G) R := by
  unfold ddhAdvantageGroup ddhAdvantageRand ddhRealProbRand ddhRandProbRand
  congr 1
  congr 1
  · congr 1
    exact Fintype.sum_equiv ((dlogEquiv g hg).prodCongr (dlogEquiv g hg)) _ _ fun _ ↦ rfl
  · congr 1
    exact Fintype.sum_equiv
      ((dlogEquiv g hg).prodCongr ((dlogEquiv g hg).prodCongr (dlogEquiv g hg))) _ _ fun _ ↦ rfl

/-- The group-level `m`-MDL advantage over `(G, g)` coincides with `mdlAdvantageRand |G| m R`. -/
theorem mdlAdvantageGroup_eq_rand {G : Type*} [Group G] [Fintype G] [NeZero (Fintype.card G)]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (m : ℕ) {Q : ℕ}
    (R : RandGGMAlg (Fin m → ZMod (Fintype.card G)) Q) :
    mdlAdvantageGroup g hg m R = mdlAdvantageRand (Fintype.card G) m R := by
  unfold mdlAdvantageGroup mdlAdvantageRand
  congr 1
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ dlogEquiv g hg) _ _ fun _ ↦ rfl

end Papers.arxiv_2307_03065
end
