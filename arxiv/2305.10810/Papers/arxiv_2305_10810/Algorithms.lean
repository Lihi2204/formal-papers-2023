module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10810.Consensus
public import Papers.arxiv_2305_10810.Filtering

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Byzantine-Resilient Distributed Optimization Algorithms, Contraction, and End-to-End Convergence

Instantiations and end-to-end geometric convergence and approximate consensus guarantees for four
Byzantine-resilient distributed optimization algorithms within the
$\mathrm{R}_{\mathrm{ED}}\mathrm{G}_{\mathrm{RAF}}$ framework from Kananart Kuwaranancharoen and
Shreyas Sundaram, *On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
Algorithms* (`arXiv:2305.10810`):

1. **Algorithm execution predicates**: `IsSdmmfdExec` (simultaneous distance-minmax filtering
   dynamics, Kuwaranancharoen–Xin–Sundaram 2020/2024), `IsSdfdExec` (simultaneous distance
   filtering dynamics, Kuwaranancharoen–Xin–Sundaram 2024), `IsCwtmExec` (coordinatewise trimmed
   mean, Sundaram–Gharesifard 2019), and `IsRvoExec` (resilient vector optimization via safe points,
   Park–Hutchinson 2017 and Abbas–Shabbir–Li–Koutsoukos 2022).
2. **Distance-filter local contraction**: `norm_sub_aux_le_sup'_of_distFilt_sub` proves that any
   full-vector convex combination over a subset of `distFilt (inNeighborFinset G i ∪ {i}) x yi i F`
   contracts distances around `yi` relative to regular agents under an `F`-local Byzantine set.
3. **States contraction and mixing dynamics**: `sdmmfd_statesContraction`, `thm_contraction_sdmmfd`,
   `thm_contraction_sdfd`, `cwtm_statesContraction`, `thm_contraction_cwtm`,
   `rvo_statesContraction`, and `thm_contraction_rvo`.
4. **Contraction center radius bounds**: `centerRadius_le_of_aux_mem_Icc` and
   `centerRadius_le_of_mem_closedBall`.
5. **End-to-end geometric convergence and approximate consensus**:
   `sdmmfd_convergence_and_consensus`, `sdfd_convergence`, `cwtm_convergence_and_consensus`, and
   `rvo_convergence_and_consensus`.
6. **Complete-digraph robustness and intended-domain joint inhabitation**:
   `isRRobust_completeDigraph` and `exists_intendedDomain_joint_witness` (`V = Fin 11`, `d = 2`,
   `F = 1`).

## Main declarations

* `Papers.arxiv_2305_10810.IsSdmmfdExec`, `Papers.arxiv_2305_10810.IsSdfdExec`,
  `Papers.arxiv_2305_10810.IsCwtmExec`, `Papers.arxiv_2305_10810.IsRvoExec`
* `Papers.arxiv_2305_10810.norm_sub_aux_le_sup'_of_distFilt_sub`
* `Papers.arxiv_2305_10810.sdmmfd_statesContraction`,
  `Papers.arxiv_2305_10810.thm_contraction_sdmmfd`,
  `Papers.arxiv_2305_10810.thm_contraction_sdfd`,
  `Papers.arxiv_2305_10810.cwtm_statesContraction`,
  `Papers.arxiv_2305_10810.thm_contraction_cwtm`,
  `Papers.arxiv_2305_10810.rvo_statesContraction`, `Papers.arxiv_2305_10810.thm_contraction_rvo`
* `Papers.arxiv_2305_10810.centerRadius_le_of_aux_mem_Icc`,
  `Papers.arxiv_2305_10810.centerRadius_le_of_mem_closedBall`
* `Papers.arxiv_2305_10810.sdmmfd_convergence_and_consensus`,
  `Papers.arxiv_2305_10810.sdfd_convergence`,
  `Papers.arxiv_2305_10810.cwtm_convergence_and_consensus`,
  `Papers.arxiv_2305_10810.rvo_convergence_and_consensus`
* `Papers.arxiv_2305_10810.isRRobust_completeDigraph`,
  `Papers.arxiv_2305_10810.exists_intendedDomain_joint_witness`

## Source correspondence

* `contents/sec-algorithmic.tex` (lines 114–146): `IsSdmmfdExec`, `IsSdfdExec`, `IsCwtmExec`,
  `IsRvoExec`.
* `contents/appx-proof_algs.tex` (lines 33–37): `norm_sub_aux_le_sup'_of_distFilt_sub`.
* `contents/sec-main_results.tex` (lines 266–277) and `appx-proof_algs.tex` (lines 29–142):
  `sdmmfd_statesContraction`, `thm_contraction_sdmmfd`, `thm_contraction_sdfd`,
  `cwtm_statesContraction`, `thm_contraction_cwtm`, `rvo_statesContraction`, `thm_contraction_rvo`.
* `contents/sec-main_results.tex` (lines 297–303) and `appx-proof_algs.tex` (lines 148–198):
  `centerRadius_le_of_aux_mem_Icc`, `centerRadius_le_of_mem_closedBall`.
* `contents/sec-main_results.tex` (line 311):
  `sdmmfd_convergence_and_consensus`, `sdfd_convergence`, `cwtm_convergence_and_consensus`,
  `rvo_convergence_and_consensus`.

## Formalization Notes

* **Step-size and Type-II hypotheses for mixing dynamics in `\label{thm: contraction}`**
  (`sec-main_results.tex`, lines 266–277; `appx-proof_algs.tex`, lines 125, 127, 141): deriving the
  gradient bound `G` via `\eqref{eqn: limsup grad bound}` from `\label{lem: grad bound}` requires
  `0 < α ≤ 1 / LTilde` for SDMMFD and RVO, and `d * (1 - μTilde / LTilde) < 1` with
  `(1 / μTilde) * (1 - 1 / d) < α ≤ 1 / LTilde` for CWTM (while `sdmmfd_statesContraction`,
  `thm_contraction_sdfd`, `cwtm_statesContraction`, and `rvo_statesContraction` hold without
  step-size or convexity bounds; see `Examples.lean` for counterexamples).
* **Robustness lower bound `F + 1 ≤ p(d, F)` in RVO mixing dynamics**
  (`sec-main_results.tex`, lines 264, 275; `appx-proof_algs.tex`, line 141): rootedness of the
  regular communication graph after removing up to `F` Byzantine in-neighbors uses
  `F + 1 ≤ pVal` (see `exists_counterexample_rvo_pVal_eq_F` in `Examples.lean`).
-/

@[expose] public section

open Filter Finset Set Topology
open PaperLib.Optimization.FirstOrder
open scoped Asymptotics InnerProductSpace Matrix

namespace Papers.arxiv_2305_10810

/-! ### 1. Algorithm execution predicates (SDMMFD, SDFD, CWTM, RVO) -/

section AlgorithmDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Simultaneous distance-minmax filtering dynamics (`SDMMFD`) under the equivocating Byzantine
model: regular nodes broadcast their true states `x k j`, `y k j` to all regular neighbors
(`xRecv k i j = x k j`, `yRecv k i j = y k j` for `i, j ∈ reg`), while Byzantine nodes may send
arbitrary distinct vectors to different neighbors. Regular agents update main states by
`IsRedGrafGradStep` from a full-vector average over
`fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F) (xRecv k i) i F`, and
update auxiliary states by `IsAuxUpdate` from a coordinatewise average over `cwMmFilt`. -/
def IsSdmmfdExec (G : Digraph V) (reg : Finset V) (F : ℕ) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d))
    (wX : ℕ → V → V → ℝ) (wY : ℕ → V → Fin d → V → ℝ) : Prop :=
  IsRedGrafGradStep reg f α x xTilde ∧ IsAuxUpdate reg y yTilde ∧
    (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
    (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j) ∧
    (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
      (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
        (xRecv k i) i F)
      (xRecv k i) (xTilde k i) (wX k i)) ∧
    (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
      (yRecv k i) (yTilde k i) (wY k i))

/-- Definitional formula for `Papers.arxiv_2305_10810.IsSdmmfdExec`. -/
theorem isSdmmfdExec_def (G : Digraph V) (reg : Finset V) (F : ℕ)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d))
    (wX : ℕ → V → V → ℝ) (wY : ℕ → V → Fin d → V → ℝ) :
    IsSdmmfdExec G reg F f α x xTilde y yTilde xRecv yRecv wX wY =
      (IsRedGrafGradStep reg f α x xTilde ∧ IsAuxUpdate reg y yTilde ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
          (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
            (xRecv k i) i F)
          (xRecv k i) (xTilde k i) (wX k i)) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
          (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
          (yRecv k i) (yTilde k i) (wY k i))) := rfl

@[simp, grind =]
theorem isSdmmfdExec_iff {G : Digraph V} {reg : Finset V} {F : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ} :
    IsSdmmfdExec G reg F f α x xTilde y yTilde xRecv yRecv wX wY ↔
      IsRedGrafGradStep reg f α x xTilde ∧ IsAuxUpdate reg y yTilde ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
          (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
            (xRecv k i) i F)
          (xRecv k i) (xTilde k i) (wX k i)) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
          (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
          (yRecv k i) (yTilde k i) (wY k i)) := Iff.rfl

/-- Simultaneous distance filtering dynamics (`SDFD`) under the equivocating Byzantine model:
regular nodes broadcast their true states `x k j`, `y k j` to regular neighbors while Byzantine
nodes may equivocate arbitrarily. Regular agents update main states by `IsRedGrafGradStep` from a
full-vector average over `distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F`, and
update auxiliary states by `IsAuxUpdate` from a coordinatewise average over `cwMmFilt`. -/
def IsSdfdExec (G : Digraph V) (reg : Finset V) (F : ℕ) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d))
    (wX : ℕ → V → V → ℝ) (wY : ℕ → V → Fin d → V → ℝ) : Prop :=
  IsRedGrafGradStep reg f α x xTilde ∧ IsAuxUpdate reg y yTilde ∧
    (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
    (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j) ∧
    (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
      (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
      (xRecv k i) (xTilde k i) (wX k i)) ∧
    (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
      (yRecv k i) (yTilde k i) (wY k i))

/-- Definitional formula for `Papers.arxiv_2305_10810.IsSdfdExec`. -/
theorem isSdfdExec_def (G : Digraph V) (reg : Finset V) (F : ℕ)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d))
    (wX : ℕ → V → V → ℝ) (wY : ℕ → V → Fin d → V → ℝ) :
    IsSdfdExec G reg F f α x xTilde y yTilde xRecv yRecv wX wY =
      (IsRedGrafGradStep reg f α x xTilde ∧ IsAuxUpdate reg y yTilde ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
          (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
          (xRecv k i) (xTilde k i) (wX k i)) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
          (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
          (yRecv k i) (yTilde k i) (wY k i))) := rfl

@[simp, grind =]
theorem isSdfdExec_iff {G : Digraph V} {reg : Finset V} {F : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ} :
    IsSdfdExec G reg F f α x xTilde y yTilde xRecv yRecv wX wY ↔
      IsRedGrafGradStep reg f α x xTilde ∧ IsAuxUpdate reg y yTilde ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
          (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
          (xRecv k i) (xTilde k i) (wX k i)) ∧
        (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
          (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
          (yRecv k i) (yTilde k i) (wY k i)) := Iff.rfl

/-- Coordinatewise trimmed mean (`CWTM`) under the equivocating Byzantine model: regular nodes
broadcast their true states `x k j` to regular neighbors (`xRecv k i j = x k j` for `i, j ∈ reg`)
while Byzantine nodes may send arbitrary distinct values to different neighbors. Regular agents
update states by `IsRedGrafGradStep` from a coordinatewise average over
`cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) i F`. -/
def IsCwtmExec (G : Digraph V) (reg : Finset V) (F : ℕ) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) (wX : ℕ → V → Fin d → V → ℝ) : Prop :=
  IsRedGrafGradStep reg f α x xTilde ∧
    (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
    ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) i F ℓ)
      (xRecv k i) (xTilde k i) (wX k i)

/-- Definitional formula for `Papers.arxiv_2305_10810.IsCwtmExec`. -/
theorem isCwtmExec_def (G : Digraph V) (reg : Finset V) (F : ℕ)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)) (wX : ℕ → V → Fin d → V → ℝ) :
    IsCwtmExec G reg F f α x xTilde xRecv wX = (IsRedGrafGradStep reg f α x xTilde ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
      ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
        (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) i F ℓ)
        (xRecv k i) (xTilde k i) (wX k i)) := rfl

@[simp, grind =]
theorem isCwtmExec_iff {G : Digraph V} {reg : Finset V} {F : ℕ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → Fin d → V → ℝ} :
    IsCwtmExec G reg F f α x xTilde xRecv wX ↔ IsRedGrafGradStep reg f α x xTilde ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j) ∧
      ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
        (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) i F ℓ)
        (xRecv k i) (xTilde k i) (wX k i) := Iff.rfl

/-- Resilient vector optimization (`RVO`): regular agents update states by `IsRedGrafGradStep` from
a safe point `IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wX k i)`. -/
def IsRvoExec (G : Digraph V) (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (wX : ℕ → V → V → ℝ) : Prop :=
  IsRedGrafGradStep reg f α x xTilde ∧
    ∀ k : ℕ, ∀ i ∈ reg, IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wX k i)

/-- Definitional formula for `Papers.arxiv_2305_10810.IsRvoExec`. -/
theorem isRvoExec_def (G : Digraph V) (reg : Finset V) (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)) (wX : ℕ → V → V → ℝ) :
    IsRvoExec G reg f α x xTilde wX = (IsRedGrafGradStep reg f α x xTilde ∧
      ∀ k : ℕ, ∀ i ∈ reg,
        IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wX k i)) := rfl

@[simp, grind =]
theorem isRvoExec_iff {G : Digraph V} {reg : Finset V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → V → ℝ} :
    IsRvoExec G reg f α x xTilde wX ↔ IsRedGrafGradStep reg f α x xTilde ∧
      ∀ k : ℕ, ∀ i ∈ reg,
        IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wX k i) := Iff.rfl

end AlgorithmDefs

/-! ### 2. Distance-filter local contraction around auxiliary states -/

section DistFiltContraction

private lemma notMem_byz_of_mem_reg {V : Type*} [Fintype V] [DecidableEq V] {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) {i : V} (hi : i ∈ reg) : i ∉ byz := by
  rw [hreg_eq] at hi; exact (Finset.mem_sdiff.1 hi).2

private lemma card_closedInNeigh_inter_byz_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz) {F : ℕ}
    (hFLocal : IsFLocal G F byz) {i : V} (hi : i ∈ reg) :
    ((inNeighborFinset G i ∪ {i}) ∩ byz).card ≤ F := by
  have hi_not_byz := notMem_byz_of_mem_reg hreg_eq hi
  have hsub : (inNeighborFinset G i ∪ {i}) ∩ byz ⊆ inNeighborFinset G i ∩ byz := fun u hu ↦ by
    rcases Finset.mem_inter.1 hu with ⟨huR, hub⟩
    rcases Finset.mem_union.1 huR with huN | hui
    · exact Finset.mem_inter.2 ⟨huN, hub⟩
    · exact absurd (Finset.mem_singleton.1 hui ▸ hub) hi_not_byz
  exact (Finset.card_le_card hsub).trans (isFLocal_iff.1 hFLocal i hi_not_byz)

/-- Under an `F`-local Byzantine set `byz` (`reg = Finset.univ \ byz` nonempty), for any regular
agent `i ∈ reg` and any subset `S ⊆ distFilt (inNeighborFinset G i ∪ {i}) x yi i F`, every
full-vector convex average `xTilde` over `S` satisfies
`‖xTilde - yi‖ ≤ reg.sup' hreg (fun j ↦ ‖x j - yi‖)`. -/
theorem norm_sub_aux_le_sup'_of_distFilt_sub {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty)
    {F : ℕ} (hFLocal : IsFLocal G F byz) {i : V} (hi : i ∈ reg) {S : Finset V}
    {x : V → EuclideanSpace ℝ (Fin d)} {yi xTilde : EuclideanSpace ℝ (Fin d)} {w : V → ℝ}
    (hS : S ⊆ distFilt (inNeighborFinset G i ∪ {i}) x yi i F) (havg : IsFullAverage S x xTilde w) :
    ‖xTilde - yi‖ ≤ reg.sup' hreg (fun j ↦ ‖x j - yi‖) := by
  let R_all := inNeighborFinset G i ∪ {i}
  have hi_sdiff : i ∈ R_all \ byz := Finset.mem_sdiff.2
    ⟨Finset.mem_union_right _ (Finset.mem_singleton_self i), notMem_byz_of_mem_reg hreg_eq hi⟩
  have hsdiff_sub : R_all \ byz ⊆ reg := fun u hu ↦
    hreg_eq ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ u, (Finset.mem_sdiff.1 hu).2⟩
  refine (havg.norm_sub_le_sup' havg.nonempty yi).trans (Finset.sup'_le havg.nonempty _ fun s hs ↦
    (norm_sub_le_sup'_sdiff_of_mem_distFilt
      (card_closedInNeigh_inter_byz_le hreg_eq hFLocal hi) hi_sdiff (hS hs)).trans ?_)
  exact Finset.sup'_le ⟨i, hi_sdiff⟩ _ fun r hr ↦
    Finset.le_sup' (fun j ↦ ‖x j - yi‖) (hsdiff_sub hr)

end DistFiltContraction

/-! ### 3. Contraction and mixing dynamics for SDMMFD, SDFD, CWTM, and RVO -/

section ContractionAndMixing

private lemma norm_sub_le_add_norm_sub {d : ℕ} (a b y : EuclideanSpace ℝ (Fin d)) :
    ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - y)

private lemma sum_smul_apply {ι : Type*} {d : ℕ} (s : Finset ι) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    (∑ j ∈ s, w j • x j) ℓ = ∑ j ∈ s, w j * x j ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exp_neg_mul_eq_pow (c₂ : ℝ) (k : ℕ) :
    Real.exp (-c₂ * (k : ℝ)) = (Real.exp (-c₂)) ^ k := by rw [mul_comm, Real.exp_nat_mul]

private lemma statesContraction_of_distFilt_sub {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty)
    {F : ℕ} (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1)) {ω : ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {S : ℕ → V → Finset V} {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ}
    (hxRecv : ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j)
    (hyRecv : ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j)
    (hS : ∀ k : ℕ, ∀ i ∈ reg,
      S k i ⊆ distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
    (hx_avg : ∀ k : ℕ, ∀ i ∈ reg, IsFullAverage (S k i) (xRecv k i) (xTilde k i) (wX k i))
    (haux : IsAuxUpdate reg y yTilde)
    (hy_avg : ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
      (yRecv k i) (yTilde k i) (wY k i))
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (c₁ c₂ : ℝ) (yInf : EuclideanSpace ℝ (Fin d)),
      0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) ∧
      HasStatesContraction reg hreg x xTilde yInf 1
        (fun k ↦ 2 * c₁ * Real.exp (-c₂ * (k : ℝ))) := by
  obtain ⟨c₁, c₂, yInf, hc₁, hc₂, hIcc, hexp_lt, htend⟩ :=
    exists_aux_convergence hreg_eq hreg hFLocal hRobust hyRecv haux hy_avg hwY
  have hc_tend : Filter.Tendsto (fun k : ℕ ↦ 2 * c₁ * Real.exp (-c₂ * (k : ℝ)))
      Filter.atTop (𝓝 0) := by
    simp_rw [exp_neg_mul_eq_pow c₂]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc₂))).const_mul (2 * c₁)
  refine ⟨c₁, c₂, yInf, hc₁, hc₂, hIcc, htend,
    hasStatesContraction_iff.2 ⟨zero_le_one, hc_tend, fun k i hi ↦ ?_⟩⟩
  have hlocal : ‖xTilde k i - y k i‖ ≤ reg.sup' hreg (fun j ↦ ‖x k j - y k i‖) :=
    (norm_sub_aux_le_sup'_of_distFilt_sub hreg_eq hreg hFLocal hi
      (hS k i hi) (hx_avg k i hi)).trans_eq
      (Finset.sup'_congr hreg rfl fun j hj ↦ by rw [hxRecv k i hi j hj])
  have hsup_shift : reg.sup' hreg (fun j ↦ ‖x k j - y k i‖) ≤
      reg.sup' hreg (fun j ↦ ‖x k j - yInf‖) + ‖y k i - yInf‖ :=
    Finset.sup'_le hreg _ fun j hj ↦ (norm_sub_le_add_norm_sub (x k j) yInf (y k i)).trans
      (add_le_add (Finset.le_sup' (fun r ↦ ‖x k r - yInf‖) hj) (norm_sub_rev yInf (y k i)).le)
  rw [Real.sqrt_one, one_mul]
  linarith [norm_sub_le_add_norm_sub (xTilde k i) (y k i) yInf, (hexp_lt i hi k).le]

private lemma hasTypeIIReduction_of_gamma_one {V : Type*} {d : ℕ} {reg : Finset V}
    (hreg : reg.Nonempty) {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {xc : EuclideanSpace ℝ (Fin d)} {c : ℕ → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hcont : HasStatesContraction reg hreg x xTilde xc 1 c)
    (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L) :
    HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc 1 c := by
  have hμ_pos := minStrongConvex_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).mu_pos
  have hL_pos := maxLip_pos hreg fun i hi ↦ (satisfiesAsmConvex_iff.1 hconv i hi).lip_pos
  have hdiv_pos : 0 < minStrongConvex reg hreg μ / maxLip reg hreg L := div_pos hμ_pos hL_pos
  exact hasTypeIIReduction_iff.2 ⟨hcont, le_rfl, by linarith, by simpa using hα0, hαL⟩

private lemma hasMixingDynamics_of_gamma_one {V : Type*} [DecidableEq V] {d : ℕ} [NeZero d]
    {reg : Finset V} (hreg : reg.Nonempty) {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {xc : EuclideanSpace ℝ (Fin d)}
    {c : ℕ → ℝ} {W : Fin d → ℕ → Matrix ↥reg ↥reg ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc 1 c)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ ↥reg)
    (hW_tilde : ∀ k ℓ (i : ↥reg), xTilde k i.1 ℓ = (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i)
    (hRJR : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) :
    HasMixingDynamics reg f (fun _ ↦ α) x xTilde W
      (centerRadius reg hreg xc (localMin f) * maxLip reg hreg L *
        (1 + √(α * maxLip reg hreg L) / (1 - convBeta α (minStrongConvex reg hreg μ)))) := by
  have hred' := hasReduction_iff.2 (Or.inr hred)
  have hL_nn := (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
  have hr_lt : convBeta α (minStrongConvex reg hreg μ) < 1 := by
    simpa [Real.sqrt_one] using convBeta_mul_sqrt_lt_one_of_hasReduction hreg hconv hred'
  have hG_nn : 0 ≤ centerRadius reg hreg xc (localMin f) * maxLip reg hreg L *
      (1 + √(α * maxLip reg hreg L) / (1 - convBeta α (minStrongConvex reg hreg μ))) :=
    mul_nonneg (mul_nonneg (centerRadius_nonneg hreg xc (localMin f)) hL_nn)
      (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (sub_pos.2 hr_lt).le))
  have hstep : ∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
      (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ :=
    fun k ℓ i ↦ by
    have hgi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ℓ)
      (isRedGrafGradStep_iff.1 hgrad k i.1 i.2)
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hW_tilde k ℓ i] using hgi
  refine hasMixingDynamics_iff.2 ⟨hG_nn, hW_stoch, hstep, hRJR, fun i hi ↦
    ⟨isBoundedUnder_linfNorm_gradient_of_hasReduction hreg hconv hgrad hred' hi, ?_⟩⟩
  simpa [Real.sqrt_one] using limsup_linfNorm_gradient_le_of_hasReduction hreg hconv hgrad hred' hi

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **States contraction for SDMMFD (equivocating Byzantine model)**: under an `F`-local Byzantine
set `byz` (`reg = Finset.univ \ byz` nonempty), `(2 * F + 1)`-robustness of `G`, `IsSdmmfdExec`,
and coordinatewise weight lower bound `ω > 0` on `wY`, there exist `c₁ > 0`, `c₂ > 0`, and an
auxiliary limit `yInf` (lying coordinatewise between `reg.inf'` and `reg.sup'` of `y k` with
`y k i → yInf`) such that SDMMFD satisfies `(yInf, 1, 2 * c₁ * exp (-c₂ * k))`-states contraction
for any step-size sequence `α`. -/
theorem sdmmfd_statesContraction {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1)) {ω : ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ}
    (hexec : IsSdmmfdExec G reg F f α x xTilde y yTilde xRecv yRecv wX wY)
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (c₁ c₂ : ℝ) (yInf : EuclideanSpace ℝ (Fin d)),
      0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) ∧
      HasStatesContraction reg hreg x xTilde yInf 1
        (fun k ↦ 2 * c₁ * Real.exp (-c₂ * (k : ℝ))) := by
  rcases isSdmmfdExec_iff.1 hexec with ⟨_, haux, hxRecv, hyRecv, hx_avg, hy_avg⟩
  exact statesContraction_of_distFilt_sub hreg_eq hreg hFLocal hRobust hxRecv hyRecv
    (fun k i _ ↦ fullMmFilt_subset _ (xRecv k i) i F) hx_avg haux hy_avg hwY

/-- **States contraction and mixing dynamics for SDMMFD (equivocating Byzantine model)**: under
standing strong convexity and smoothness on nonempty `reg = Finset.univ \ byz` (`d ≠ 0`), constant
step-size `0 < α ≤ 1 / maxLip reg hreg L`, an `F`-local Byzantine set `byz` in a
`((2 * d + 1) * F + 1)`-robust digraph `G`, `IsSdmmfdExec`, and uniform weight lower bounds `ω > 0`
on `wX` and `wY`, SDMMFD satisfies `(yInf, 1, 2 * c₁ * exp (-c₂ * k))`-states contraction with
`c₁ > 0`, `c₂ > 0` and `(W, G)`-mixing dynamics with diagonal entries `≥ ω` and repeatedly jointly
rooted `(ω / 2)`-threshold digraphs. -/
theorem thm_contraction_sdmmfd [NeZero d] {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G ((2 * d + 1) * F + 1))
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsSdmmfdExec G reg F f (fun _ ↦ α) x xTilde y yTilde xRecv yRecv wX wY)
    (hwX : SatisfiesAsmWeightMatrices ω reg
      (fun k i ↦ fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
        (xRecv k i) i F) wX)
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (c₁ c₂ : ℝ) (yInf : EuclideanSpace ℝ (Fin d)) (W : Fin d → ℕ → Matrix ↥reg ↥reg ℝ),
      0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) ∧
      HasStatesContraction reg hreg x xTilde yInf 1 (fun k ↦ 2 * c₁ * Real.exp (-c₂ * (k : ℝ))) ∧
      HasMixingDynamics reg f (fun _ ↦ α) x xTilde W
        (centerRadius reg hreg yInf (localMin f) * maxLip reg hreg L *
          (1 + √(α * maxLip reg hreg L) / (1 - convBeta α (minStrongConvex reg hreg μ)))) ∧
      (∀ ℓ k (i : ↥reg), ω ≤ W ℓ k i i) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph (ω / 2) (W ℓ k))) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hrob_aux : IsRRobust G (2 * F + 1) :=
    hRobust.mono (Nat.add_le_add_right (Nat.mul_le_mul_right F (by omega)) 1)
  obtain ⟨c₁, c₂, yInf, hc₁, hc₂, hIcc, htend, hcont⟩ :=
    sdmmfd_statesContraction hreg_eq hreg hFLocal hrob_aux hexec hwY
  rcases isSdmmfdExec_iff.1 hexec with ⟨hgrad, _, hxRecv, _, hx_avg, _⟩
  obtain ⟨W, hW_stoch, hW_tilde, hW_diag, _, hW_thr, hW_rjr⟩ :=
    exists_regular_matrix_of_sdmmfd hreg_eq hreg hFLocal hRobust hxRecv hx_avg hwX
  have hred := hasTypeIIReduction_of_gamma_one hreg hconv hcont hα0 hαL
  exact ⟨c₁, c₂, yInf, W, hc₁, hc₂, hIcc, htend, hcont,
    hasMixingDynamics_of_gamma_one hreg hconv hgrad hred hW_stoch hW_tilde hW_rjr, hW_diag, hW_thr⟩

/-- **States contraction for SDFD (equivocating Byzantine model)**: under an `F`-local Byzantine
set `byz` (`reg = Finset.univ \ byz` nonempty), `(2 * F + 1)`-robustness of `G`, `IsSdfdExec`, and
coordinatewise weight lower bound `ω > 0` on `wY`, there exist `c₁ > 0`, `c₂ > 0`, and an
auxiliary limit `yInf` (lying coordinatewise between `reg.inf'` and `reg.sup'` of `y k` with
`y k i → yInf`) such that SDFD satisfies `(yInf, 1, 2 * c₁ * exp (-c₂ * k))`-states contraction
for any step-size sequence `α`. -/
theorem thm_contraction_sdfd {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1)) {ω : ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ}
    (hexec : IsSdfdExec G reg F f α x xTilde y yTilde xRecv yRecv wX wY)
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (c₁ c₂ : ℝ) (yInf : EuclideanSpace ℝ (Fin d)),
      0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) ∧
      HasStatesContraction reg hreg x xTilde yInf 1
        (fun k ↦ 2 * c₁ * Real.exp (-c₂ * (k : ℝ))) := by
  rcases isSdfdExec_iff.1 hexec with ⟨_, haux, hxRecv, hyRecv, hx_avg, hy_avg⟩
  exact statesContraction_of_distFilt_sub hreg_eq hreg hFLocal hRobust hxRecv hyRecv
    (fun _ _ _ ↦ Finset.Subset.rfl) hx_avg haux hy_avg hwY

private lemma closedInNeigh_byz_empty_or_card_ge {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) {F : ℕ} (hFLocal : IsFLocal G F byz)
    (hRobust : IsRRobust G (2 * F + 1)) {i : V} (hi : i ∈ reg) :
    (inNeighborFinset G i ∪ {i}) ∩ byz = ∅ ∨ F + 1 ≤ (inNeighborFinset G i ∪ {i}).card := by
  by_cases hemp : (inNeighborFinset G i ∪ {i}) ∩ byz = ∅
  · exact Or.inl hemp
  · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hemp
    have hi_not_byz := notMem_byz_of_mem_reg hreg_eq hi
    have hbyz_le := card_closedInNeigh_inter_byz_le hreg_eq hFLocal hi
    have hF_pos : 1 ≤ F := (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨b, hb⟩)).trans hbyz_le
    have hcardV : 2 ≤ Fintype.card V :=
      Fintype.one_lt_card_iff.2 ⟨b, i, fun h ↦ hi_not_byz (h ▸ (Finset.mem_inter.1 hb).2)⟩
    have hNi := le_card_inNeighborFinset_sdiff_singleton_of_isRRobust (by omega) hcardV hRobust i
    have hR_eq : inNeighborFinset G i ∪ {i} = insert i (inNeighborFinset G i \ {i}) := by
      ext u; simp; tauto
    have hR_card : (inNeighborFinset G i ∪ {i}).card = (inNeighborFinset G i \ {i}).card + 1 := by
      rw [hR_eq, Finset.card_insert_of_notMem (by simp)]
    exact Or.inr (by omega)

/-- **States contraction for CWTM (equivocating Byzantine model)**: under an `F`-local Byzantine
set `byz` (`reg = Finset.univ \ byz` nonempty), `(2 * F + 1)`-robustness of `G`, and `IsCwtmExec`,
CWTM satisfies `(cStar, d, 0)`-states contraction around every center `cStar` for any step-size
sequence `α`. -/
theorem cwtm_statesContraction {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → Fin d → V → ℝ}
    (hexec : IsCwtmExec G reg F f α x xTilde xRecv wX) (cStar : EuclideanSpace ℝ (Fin d)) :
    HasStatesContraction reg hreg x xTilde cStar (d : ℝ) (fun _ ↦ 0) := by
  rcases isCwtmExec_iff.1 hexec with ⟨_, hxRecv, havg⟩
  refine hasStatesContraction_iff.2 ⟨Nat.cast_nonneg d, tendsto_const_nhds, fun k i hi ↦ ?_⟩
  let M := reg.sup' hreg (fun j ↦ ‖x k j - cStar‖)
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖x k j - cStar‖) hreg.choose_spec)
  let R_all := inNeighborFinset G i ∪ {i}
  have hi_sdiff : i ∈ R_all \ byz := Finset.mem_sdiff.2
    ⟨Finset.mem_union_right _ (Finset.mem_singleton_self i), notMem_byz_of_mem_reg hreg_eq hi⟩
  have hsdiff_sub : R_all \ byz ⊆ reg := fun u hu ↦
    hreg_eq ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ u, (Finset.mem_sdiff.1 hu).2⟩
  have hbyz_le := card_closedInNeigh_inter_byz_le hreg_eq hFLocal hi
  have hcard := closedInNeigh_byz_empty_or_card_ge hreg_eq hFLocal hRobust hi
  have hlinf : linfNorm (xTilde k i - cStar) ≤ M := (linfNorm_le_iff hM).2 fun ℓ ↦ by
    have havg_i := havg k i hi
    refine (havg_i.abs_sub_le_sup' ℓ (havg_i.nonempty ℓ) cStar).trans
      (Finset.sup'_le (havg_i.nonempty ℓ) _ fun j hj ↦ ?_)
    have hIcc := mem_Icc_sdiff_of_mem_cwMmFilt hbyz_le hi_sdiff hj hcard
    obtain ⟨r_min, hr_min, heq_min⟩ :=
      Finset.exists_mem_eq_inf' ⟨i, hi_sdiff⟩ (fun r ↦ xRecv k i r ℓ)
    obtain ⟨r_max, hr_max, heq_max⟩ :=
      Finset.exists_mem_eq_sup' ⟨i, hi_sdiff⟩ (fun r ↦ xRecv k i r ℓ)
    have hr_min_eq := hxRecv k i hi r_min (hsdiff_sub hr_min)
    have hr_max_eq := hxRecv k i hi r_max (hsdiff_sub hr_max)
    have hmin_M : |x k r_min ℓ - cStar ℓ| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x k r_min - cStar) ℓ)
        (Finset.le_sup' (fun r ↦ ‖x k r - cStar‖) (hsdiff_sub hr_min))
    have hmax_M : |x k r_max ℓ - cStar ℓ| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x k r_max - cStar) ℓ)
        (Finset.le_sup' (fun r ↦ ‖x k r - cStar‖) (hsdiff_sub hr_max))
    exact abs_le.2 ⟨by linarith [hIcc.1, heq_min, congrArg (fun v ↦ v ℓ) hr_min_eq,
        (abs_le.1 hmin_M).1],
      by linarith [hIcc.2, heq_max, congrArg (fun v ↦ v ℓ) hr_max_eq, (abs_le.1 hmax_M).2]⟩
  rw [add_zero]
  exact (norm_le_sqrt_card_mul_linfNorm _).trans
    (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg _))

/-- **States contraction and mixing dynamics for CWTM (equivocating Byzantine model)**: under
standing strong convexity and smoothness on nonempty `reg = Finset.univ \ byz` (`d ≠ 0`), an
`F`-local Byzantine set `byz` in a `(2 * F + 1)`-robust digraph `G`, Type-II step-size and
condition-number bounds at `γ = d`, `IsCwtmExec`, and coordinatewise weight lower bound `ω > 0` on
`wX`, CWTM satisfies `(cStar, d, 0)`-states contraction and `(W, G)`-mixing dynamics with diagonal
entries `≥ ω` and repeatedly jointly rooted `(ω / 2)`-threshold digraphs. -/
theorem thm_contraction_cwtm [NeZero d] {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1))
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → Fin d → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f)
    (hcond : (d : ℝ) * (1 - minStrongConvex reg hreg μ / maxLip reg hreg L) < 1)
    (hα_lo : (1 / minStrongConvex reg hreg μ) * (1 - 1 / (d : ℝ)) < α)
    (hα_hi : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsCwtmExec G reg F f (fun _ ↦ α) x xTilde xRecv wX)
    (hwX : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) i F ℓ) wX)
    (cStar : EuclideanSpace ℝ (Fin d)) :
    HasStatesContraction reg hreg x xTilde cStar (d : ℝ) (fun _ ↦ 0) ∧
      ∃ W : Fin d → ℕ → Matrix ↥reg ↥reg ℝ,
        HasMixingDynamics reg f (fun _ ↦ α) x xTilde W
          (centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
            (1 + √(α * (d : ℝ) * maxLip reg hreg L) /
              (1 - convBeta α (minStrongConvex reg hreg μ) * √(d : ℝ)))) ∧
        (∀ ℓ k (i : ↥reg), ω ≤ W ℓ k i i) ∧
        (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph (ω / 2) (W ℓ k))) := by
  have hcont := cwtm_statesContraction hreg_eq hreg hFLocal hRobust hexec cStar
  rcases isCwtmExec_iff.1 hexec with ⟨hgrad, hxRecv, havg⟩
  obtain ⟨W, hW_stoch, hW_tilde, hW_diag, _, hW_thr, hW_rjr⟩ :=
    exists_regular_matrix_of_cwMmFilt hreg_eq hreg hFLocal hRobust hxRecv havg hwX
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hred := hasReduction_iff.2
    (Or.inr (hasTypeIIReduction_iff.2 ⟨hcont, hd1, hcond, hα_lo, hα_hi⟩))
  have hL_nn := (maxLip_pos hreg fun j hj ↦ (satisfiesAsmConvex_iff.1 hconv j hj).lip_pos).le
  have hr_lt := convBeta_mul_sqrt_lt_one_of_hasReduction hreg hconv hred
  have hG_nn : 0 ≤ centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
      (1 + √(α * (d : ℝ) * maxLip reg hreg L) /
        (1 - convBeta α (minStrongConvex reg hreg μ) * √(d : ℝ))) :=
    mul_nonneg (mul_nonneg (centerRadius_nonneg hreg cStar (localMin f)) hL_nn)
      (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (sub_pos.2 hr_lt).le))
  have hstep : ∀ k ℓ (i : ↥reg), x (k + 1) i.1 ℓ =
      (W ℓ k *ᵥ (fun j : ↥reg ↦ x k j.1 ℓ)) i - α * gradient (f i.1) (xTilde k i.1) ℓ :=
    fun k ℓ i ↦ by
    have hgi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ℓ)
      (isRedGrafGradStep_iff.1 hgrad k i.1 i.2)
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hW_tilde k ℓ i] using hgi
  refine ⟨hcont, W, hasMixingDynamics_iff.2 ⟨hG_nn, hW_stoch, hstep, hW_rjr, fun i hi ↦
    ⟨isBoundedUnder_linfNorm_gradient_of_hasReduction hreg hconv hgrad hred hi,
      limsup_linfNorm_gradient_le_of_hasReduction hreg hconv hgrad hred hi⟩⟩, hW_diag, hW_thr⟩

/-- **States contraction for RVO**: on any nonempty regular set `reg`, `IsRvoExec` satisfies
`(cStar, 1, 0)`-states contraction around every center `cStar` for any step-size sequence `α`. -/
theorem rvo_statesContraction {G : Digraph V} {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℕ → ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → V → ℝ}
    (hexec : IsRvoExec G reg f α x xTilde wX) (cStar : EuclideanSpace ℝ (Fin d)) :
    HasStatesContraction reg hreg x xTilde cStar 1 (fun _ ↦ 0) := by
  rcases isRvoExec_iff.1 hexec with ⟨_, hsafe⟩
  refine hasStatesContraction_iff.2 ⟨zero_le_one, tendsto_const_nhds, fun k i hi ↦ ?_⟩
  rw [Real.sqrt_one, one_mul, add_zero]
  exact (hsafe k i hi).norm_sub_le_sup' hreg cStar

/-- **States contraction and mixing dynamics for RVO**: under standing strong convexity and
smoothness on nonempty `reg = Finset.univ \ byz` (`d ≠ 0`), an `F`-local Byzantine set `byz` in a
`pVal`-robust digraph `G` with `F + 1 ≤ pVal`, constant step-size `0 < α ≤ 1 / maxLip reg hreg L`,
`IsRvoExec`, and uniform weight lower bound `ω > 0` on `wX`, RVO satisfies `(cStar, 1, 0)`-states
contraction and `(W, G)`-mixing dynamics with `HasUniformPosWeights reg ω W`. -/
theorem thm_contraction_rvo [NeZero d] {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F pVal : ℕ}
    (hFLocal : IsFLocal G F byz) (hp : F + 1 ≤ pVal) (hRobust : IsRRobust G pVal)
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsRvoExec G reg f (fun _ ↦ α) x xTilde wX)
    (hwX : SatisfiesAsmWeightMatrices ω reg (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wX)
    (cStar : EuclideanSpace ℝ (Fin d)) :
    HasStatesContraction reg hreg x xTilde cStar 1 (fun _ ↦ 0) ∧
      ∃ W : Fin d → ℕ → Matrix ↥reg ↥reg ℝ,
        HasUniformPosWeights reg ω W ∧
        HasMixingDynamics reg f (fun _ ↦ α) x xTilde W
          (centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
            (1 + √(α * maxLip reg hreg L) / (1 - convBeta α (minStrongConvex reg hreg μ)))) := by
  have hcont := rvo_statesContraction hreg hexec cStar
  rcases isRvoExec_iff.1 hexec with ⟨hgrad, hsafe⟩
  rcases satisfiesAsmWeightMatrices_iff.1 hwX with ⟨hω, hw_lb⟩
  let Reg := {v : V // v ∈ reg}
  let W : Fin d → ℕ → Matrix Reg Reg ℝ := fun _ k ↦
    Matrix.of fun i j : Reg ↦ if j.1 ∈ inNeighborFinset G i.1 ∪ {i.1} then wX k i.1 j.1 else 0
  have hsum_reg : ∀ (k : ℕ) (i : Reg) (g : V → ℝ),
      (∑ j : Reg, (if j.1 ∈ inNeighborFinset G i.1 ∪ {i.1} then wX k i.1 j.1 * g j.1 else 0)) =
        ∑ u ∈ (inNeighborFinset G i.1 ∪ {i.1}) ∩ reg, wX k i.1 u * g u := fun k i g ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_inter.1 hu).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 hu).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ Reg := fun ℓ k ↦
    Matrix.mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ by
      dsimp only [W]; rw [Matrix.of_apply]; split_ifs with hj
      · exact hω.le.trans (hw_lb k i.1 i.2 j.1 (Finset.mem_inter.2 ⟨hj, j.2⟩))
      · exact le_rfl, fun i ↦ by
      have hs := (isFullAverage_iff.1 (isSafePoint_iff.1 (hsafe k i.1 i.2))).2.1
      simpa only [W, Matrix.of_apply, mul_one] using (hsum_reg k i (fun _ ↦ 1)).trans
        (by simpa only [mul_one] using hs)⟩
  have hW_tilde : ∀ k ℓ (i : Reg), xTilde k i.1 ℓ = (W ℓ k *ᵥ (fun j : Reg ↦ x k j.1 ℓ)) i :=
    fun k ℓ i ↦ by
      have hx := (isFullAverage_iff.1 (isSafePoint_iff.1 (hsafe k i.1 i.2))).2.2
      rw [hx, sum_smul_apply]
      simpa only [Matrix.mulVec, dotProduct, W, Matrix.of_apply, ite_mul, zero_mul] using
        (hsum_reg k i (fun u ↦ x k u ℓ)).symm
  have hpos : HasUniformPosWeights reg ω W := hasUniformPosWeights_iff.2 ⟨hω,
    fun ℓ k i ↦ by
      have hi_mem : i.1 ∈ inNeighborFinset G i.1 ∪ {i.1} :=
        Finset.mem_union_right _ (Finset.mem_singleton_self i.1)
      simp only [W, Matrix.of_apply, hi_mem, ↓reduceIte]
      exact hw_lb k i.1 i.2 i.1 (Finset.mem_inter.2 ⟨hi_mem, i.2⟩),
    fun ℓ k i j ↦ by
      dsimp only [W]; rw [Matrix.of_apply]; split_ifs with hj
      · exact Or.inr (hw_lb k i.1 i.2 j.1 (Finset.mem_inter.2 ⟨hj, j.2⟩))
      · exact Or.inl rfl⟩
  have hroot : ∀ ℓ k, IsRooted (stochasticGraph (W ℓ k)) := fun ℓ k ↦
    isRooted_subtype_of_isRRobust (by omega : 1 ≤ F + 1) (hRobust.mono hp) hreg _ fun i ↦ by
      have hsub : inNeighborFinset G i.1 \
          (inNeighborFinset (stochasticGraph (W ℓ k)) i).map (Function.Embedding.subtype _) ⊆
          inNeighborFinset G i.1 ∩ byz := fun u hu ↦ by
        rcases Finset.mem_sdiff.1 hu with ⟨huN, hu_not⟩
        refine Finset.mem_inter.2 ⟨huN, ?_⟩
        by_contra hub
        have hu_reg : u ∈ reg := hreg_eq ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hub⟩
        let u' : Reg := ⟨u, hu_reg⟩
        have hadj : (stochasticGraph (W ℓ k)).Adj u' i := by
          have hu_mem : u'.1 ∈ inNeighborFinset G i.1 ∪ {i.1} := Finset.mem_union_left _ huN
          simp only [stochasticGraph_adj, W, Matrix.of_apply, hu_mem, ↓reduceIte]
          exact (hω.trans_le (hw_lb k i.1 i.2 u (Finset.mem_inter.2 ⟨hu_mem, hu_reg⟩))).ne'
        exact hu_not (Finset.mem_map.2 ⟨u', mem_inNeighborFinset.2 hadj, rfl⟩)
      exact (Finset.card_le_card hsub).trans
        (isFLocal_iff.1 hFLocal i.1 (notMem_byz_of_mem_reg hreg_eq i.2))
  have hred := hasTypeIIReduction_of_gamma_one hreg hconv hcont hα0 hαL
  exact ⟨hcont, W, hpos, hasMixingDynamics_of_gamma_one hreg hconv hgrad hred hW_stoch hW_tilde
    fun ℓ ↦ isRepeatedlyJointlyRooted_of_forall_isRooted (hroot ℓ)⟩

end ContractionAndMixing

/-! ### 4. Contraction center radius bounds -/

section CenterRadiusBounds

/-- **Contraction center radius bound for auxiliary-point algorithms (SDMMFD and SDFD)**: if all
regular local minimizers `localMin f i` lie in `Metric.closedBall cStar rStar` (`0 ≤ rStar`), each
initial auxiliary estimate `y0 i = xHatStar i` satisfies `linfNorm (xHatStar i - localMin f i) ≤
εStar` (`0 ≤ εStar`), and `yInf` lies coordinatewise between `reg.inf'` and `reg.sup'` of `y0`,
then `centerRadius reg hreg yInf (localMin f) ≤ √d * (rStar + εStar) + rStar`. -/
theorem centerRadius_le_of_aux_mem_Icc {V : Type*} {d : ℕ} {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {cStar : EuclideanSpace ℝ (Fin d)} {rStar εStar : ℝ}
    {xHatStar y0 : V → EuclideanSpace ℝ (Fin d)} {yInf : EuclideanSpace ℝ (Fin d)}
    (hrStar : 0 ≤ rStar) (hεStar : 0 ≤ εStar)
    (hxStar : ∀ i ∈ reg, localMin f i ∈ Metric.closedBall cStar rStar)
    (hxHat : ∀ i ∈ reg, linfNorm (xHatStar i - localMin f i) ≤ εStar)
    (hy0 : ∀ i ∈ reg, y0 i = xHatStar i)
    (hyInf : ∀ ℓ : Fin d,
      yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y0 i ℓ)) (reg.sup' hreg (fun i ↦ y0 i ℓ))) :
    centerRadius reg hreg yInf (localMin f) ≤ √(d : ℝ) * (rStar + εStar) + rStar := by
  have hlinf : linfNorm (yInf - cStar) ≤ rStar + εStar :=
    (linfNorm_le_iff (add_nonneg hrStar hεStar)).2 fun ℓ ↦ by
      rcases hyInf ℓ with ⟨hlo, hhi⟩
      obtain ⟨i_min, hi_min, heq_min⟩ := Finset.exists_mem_eq_inf' hreg (fun i ↦ y0 i ℓ)
      obtain ⟨i_max, hi_max, heq_max⟩ := Finset.exists_mem_eq_sup' hreg (fun i ↦ y0 i ℓ)
      have herr : ∀ {u : V}, u ∈ reg →
          |xHatStar u ℓ - localMin f u ℓ| ≤ εStar ∧ |localMin f u ℓ - cStar ℓ| ≤ rStar :=
        fun {u} hu ↦
          ⟨le_trans (by simpa [PiLp.sub_apply] using
              abs_apply_le_linfNorm (xHatStar u - localMin f u) ℓ) (hxHat u hu),
            le_trans (by simpa [PiLp.sub_apply] using
              abs_apply_le_linfNorm (localMin f u - cStar) ℓ)
              ((linfNorm_le_norm _).trans
                (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxStar u hu))⟩
      have hmin_eq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ℓ) (hy0 i_min hi_min)
      have hmax_eq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ℓ) (hy0 i_max hi_max)
      rcases herr hi_min with ⟨he_min, hr_min⟩
      rcases herr hi_max with ⟨he_max, hr_max⟩
      rw [PiLp.sub_apply]
      exact abs_le.2 ⟨by linarith [hlo, heq_min, hmin_eq, (abs_le.1 he_min).1, (abs_le.1 hr_min).1],
        by linarith [hhi, heq_max, hmax_eq, (abs_le.1 he_max).2, (abs_le.1 hr_max).2]⟩
  have hyc : ‖yInf - cStar‖ ≤ √(d : ℝ) * (rStar + εStar) :=
    (norm_le_sqrt_card_mul_linfNorm _).trans (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg _))
  refine (centerRadius_le_iff hreg yInf (localMin f)).2 fun i hi ↦ ?_
  have hxi : ‖cStar - localMin f i‖ ≤ rStar := by
    have hm := hxStar i hi; rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hm
  exact (norm_sub_le_add_norm_sub yInf cStar (localMin f i)).trans (add_le_add hyc hxi)

/-- **Contraction center radius bound for `cStar`-centered algorithms (CWTM and RVO)**: if every
regular local minimizer `localMin f i` (`i ∈ reg`) lies in `Metric.closedBall cStar rStar`, then
`centerRadius reg hreg cStar (localMin f) ≤ rStar`. -/
theorem centerRadius_le_of_mem_closedBall {V : Type*} {d : ℕ} {reg : Finset V} (hreg : reg.Nonempty)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {cStar : EuclideanSpace ℝ (Fin d)} {rStar : ℝ}
    (hxStar : ∀ i ∈ reg, localMin f i ∈ Metric.closedBall cStar rStar) :
    centerRadius reg hreg cStar (localMin f) ≤ rStar :=
  (centerRadius_le_iff hreg cStar (localMin f)).2 fun i hi ↦ by
    have hm := hxStar i hi; rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hm

end CenterRadiusBounds

/-! ### 5. End-to-end geometric convergence and approximate consensus corollaries -/

section EndToEndCorollaries

private lemma exists_sep_rate_bigO (c : ℕ → ℝ) {M ξ₀ r₀ : ℝ} (hM : 0 ≤ M)
    (hξ₀_pos : 0 < ξ₀) (hξ₀_lt1 : ξ₀ < 1) (hr₀_lt1 : r₀ < 1) (hc : ∀ k : ℕ, |c k| ≤ M * ξ₀ ^ k) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ξ ≠ r₀ ∧ c =O[Filter.atTop] (fun k ↦ ξ ^ k) := by
  classical
  let ξ : ℝ := if ξ₀ = r₀ then (ξ₀ + 1) / 2 else ξ₀
  have hξ_ge : ξ₀ ≤ ξ := by dsimp only [ξ]; split_ifs <;> linarith
  have hξ_pos : 0 < ξ := hξ₀_pos.trans_le hξ_ge
  have hξ_lt1 : ξ < 1 := by dsimp only [ξ]; split_ifs <;> linarith
  have hξ_ne : ξ ≠ r₀ := by dsimp only [ξ]; split_ifs with h <;> [linarith; exact h]
  refine ⟨ξ, hξ_pos, hξ_lt1, hξ_ne, Asymptotics.IsBigO.of_bound M
    (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hξ_pos.le k)]
  exact (hc k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ₀_pos.le hξ_ge k) hM)

private lemma convergence_of_typeII_exp {V : Type*} {d : ℕ} [NeZero d] {reg : Finset V}
    (hreg : reg.Nonempty) {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α M ξ₀ γ : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {xc : EuclideanSpace ℝ (Fin d)} {c : ℕ → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hgrad : IsRedGrafGradStep reg f (fun _ ↦ α) x xTilde)
    (hred : HasTypeIIReduction reg hreg (minStrongConvex reg hreg μ) (maxLip reg hreg L)
      α x xTilde xc γ c)
    (hM : 0 ≤ M) (hξ₀_pos : 0 < ξ₀) (hξ₀_lt1 : ξ₀ < 1) (hc : ∀ k : ℕ, |c k| ≤ M * ξ₀ ^ k) :
    ∃ ξ C_conv : ℝ, 0 < ξ ∧ ξ < 1 ∧
      ξ ≠ convBeta α (minStrongConvex reg hreg μ) * √γ ∧
      c =O[Filter.atTop] (fun k ↦ ξ ^ k) ∧
      0 < max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ ∧
      max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ < 1 ∧ 0 ≤ C_conv ∧
      (∀ i ∈ reg, Filter.limsup (fun k ↦ ‖x k i - globalMin reg f‖) Filter.atTop ≤
        2 * convRadius (centerRadius reg hreg xc (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
        2 * convRadius (centerRadius reg hreg xc (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) γ +
          C_conv * (max (convBeta α (minStrongConvex reg hreg μ) * √γ) ξ) ^ k) := by
  obtain ⟨ξ, hξ0, hξ1, hne, hc_bigO⟩ := exists_sep_rate_bigO c hM hξ₀_pos hξ₀_lt1
    (convBeta_mul_sqrt_lt_one_of_hasReduction hreg hconv (hasReduction_iff.2 (Or.inr hred))) hc
  obtain ⟨hq_lt1, C_conv, hC_conv, hconv_bd⟩ :=
    thm_main_convergence_bound hreg hconv hgrad hred hc_bigO hξ0 hξ1 hne
  exact ⟨ξ, C_conv, hξ0, hξ1, hne, hc_bigO, hξ0.trans_le (le_max_right _ _), hq_lt1, hC_conv,
    fun _ hi ↦ limsup_norm_sub_globalMin_le_two_convRadius hreg hconv hgrad hred hi, hconv_bd⟩

private lemma exists_sep_lam {lam₀ r₁ : ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀_lt1 : lam₀ < 1) :
    ∃ lam : ℝ, lam₀ ≤ lam ∧ 0 < lam ∧ lam < 1 ∧ lam ≠ r₁ := by
  classical
  let lam : ℝ := if lam₀ = r₁ then (lam₀ + 1) / 2 else lam₀
  have hge : lam₀ ≤ lam := by dsimp only [lam]; split_ifs <;> linarith
  exact ⟨lam, hge, hlam₀_pos.trans_le hge, by dsimp only [lam]; split_ifs <;> linarith,
    by dsimp only [lam]; split_ifs with h <;> [linarith; exact h]⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- **End-to-end geometric convergence and approximate consensus for SDMMFD (equivocating Byzantine
model)**: under standing strong convexity/smoothness on nonempty `reg = Finset.univ \ byz`
(`d ≠ 0`), an `F`-local Byzantine set in a `((2 * d + 1) * F + 1)`-robust digraph `G`, constant
step-size `0 < α ≤ 1 / maxLip reg hreg L`, `IsSdmmfdExec`, and uniform weight lower bounds `ω > 0`,
regular iterates converge geometrically both to `2 * R^*` around `globalMin reg f` and to `D^*`. -/
theorem sdmmfd_convergence_and_consensus {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G ((2 * d + 1) * F + 1))
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsSdmmfdExec G reg F f (fun _ ↦ α) x xTilde y yTilde xRecv yRecv wX wY)
    (hwX : SatisfiesAsmWeightMatrices ω reg
      (fun k i ↦ fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
        (xRecv k i) i F) wX)
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (yInf : EuclideanSpace ℝ (Fin d)) (q C_conv ρ lam q_cons C_cons : ℝ),
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) ∧
      0 < q ∧ q < 1 ∧ 0 ≤ C_conv ∧
      (∀ i ∈ reg, Filter.limsup (fun k ↦ ‖x k i - globalMin reg f‖) Filter.atTop ≤
        2 * convRadius (centerRadius reg hreg yInf (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
        2 * convRadius (centerRadius reg hreg yInf (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 + C_conv * q ^ k) ∧
      0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧ 0 < q_cons ∧ q_cons < 1 ∧ 0 ≤ C_cons ∧
      (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
        consensusDiam α ρ (centerRadius reg hreg yInf (localMin f))
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 lam d) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
        consensusDiam α ρ (centerRadius reg hreg yInf (localMin f))
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 lam d + C_cons * q_cons ^ k) := by
  obtain ⟨c₁, c₂, yInf, W, hc₁, hc₂, hIcc, htend, hcont, hmix, hW_diag, hW_thr⟩ :=
    thm_contraction_sdmmfd hreg_eq hreg hFLocal hRobust hconv hα0 hαL hexec hwX hwY
  have hgrad := (isSdmmfdExec_iff.1 hexec).1
  have hω := (satisfiesAsmWeightMatrices_iff.1 hwX).1
  have hred := hasTypeIIReduction_of_gamma_one hreg hconv hcont hα0 hαL
  obtain ⟨ξ, C_conv, hξ0, hξ1, hne, hc_bigO, hq0, hq1, hC_conv, hconv_lim, hconv_bd⟩ :=
    convergence_of_typeII_exp hreg hconv hgrad hred (by positivity : 0 ≤ 2 * c₁) (Real.exp_pos _)
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc₂)) fun k ↦ by
        rw [exp_neg_mul_eq_pow, abs_of_nonneg (by positivity)]
  rcases hasMixingDynamics_iff.1 hmix with ⟨_, hW_stoch, hstep, _, _⟩
  obtain ⟨ρ, lam₀, hρ, hlam₀_pos, hlam₀_lt1, hall⟩ :=
    thm_consensus_bound_of_thresholdRooted hreg hW_stoch (half_pos hω)
      (fun ℓ k i ↦ (half_le_self hω.le).trans (hW_diag ℓ k i)) hW_thr
  obtain ⟨lam, hlam_ge, hlam0, hlam1, hlam_ne⟩ :=
    exists_sep_lam (r₁ := max (convBeta α (minStrongConvex reg hreg μ) * √1) ξ) hlam₀_pos hlam₀_lt1
  obtain ⟨_, hrate⟩ := hall hconv hgrad (hasReduction_iff.2 (Or.inr hred)) hstep
  obtain ⟨hcons_lim, C_cons, hC_cons, hcons_bd⟩ :=
    hrate hc_bigO hξ0 hξ1 hne hlam_ge hlam1 hlam_ne
  exact ⟨yInf, _, C_conv, ρ, lam, _, C_cons, hIcc, htend, hq0, hq1, hC_conv, hconv_lim, hconv_bd,
    hρ, hlam0, hlam1, hlam0.trans_le (le_max_right _ _), max_lt hq1 hlam1, hC_cons,
    hcons_lim, hcons_bd⟩

/-- **End-to-end geometric convergence for SDFD (equivocating Byzantine model)**: under standing
strong convexity/smoothness on nonempty `reg = Finset.univ \ byz` (`d ≠ 0`), an `F`-local Byzantine
set in a `(2 * F + 1)`-robust digraph `G`, constant step-size `0 < α ≤ 1 / maxLip reg hreg L`,
`IsSdfdExec`, and coordinatewise weight lower bound `ω > 0` on `wY`, regular iterates converge
geometrically to `2 * R^*` around `globalMin reg f`. -/
theorem sdfd_convergence {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1))
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {wX : ℕ → V → V → ℝ} {wY : ℕ → V → Fin d → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsSdfdExec G reg F f (fun _ ↦ α) x xTilde y yTilde xRecv yRecv wX wY)
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (yInf : EuclideanSpace ℝ (Fin d)) (q C_conv : ℝ),
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) ∧
      0 < q ∧ q < 1 ∧ 0 ≤ C_conv ∧
      (∀ i ∈ reg, Filter.limsup (fun k ↦ ‖x k i - globalMin reg f‖) Filter.atTop ≤
        2 * convRadius (centerRadius reg hreg yInf (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
        2 * convRadius (centerRadius reg hreg yInf (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 + C_conv * q ^ k) := by
  obtain ⟨c₁, c₂, yInf, hc₁, hc₂, hIcc, htend, hcont⟩ :=
    thm_contraction_sdfd hreg_eq hreg hFLocal hRobust hexec hwY
  obtain ⟨_, C_conv, _, _, _, _, hq0, hq1, hC_conv, hconv_lim, hconv_bd⟩ :=
    convergence_of_typeII_exp hreg hconv (isSdfdExec_iff.1 hexec).1
      (hasTypeIIReduction_of_gamma_one hreg hconv hcont hα0 hαL) (by positivity : 0 ≤ 2 * c₁)
      (Real.exp_pos _) (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc₂)) fun k ↦ by
        rw [exp_neg_mul_eq_pow, abs_of_nonneg (by positivity)]
  exact ⟨yInf, _, C_conv, hIcc, htend, hq0, hq1, hC_conv, hconv_lim, hconv_bd⟩

/-- **End-to-end geometric convergence and approximate consensus for CWTM (equivocating Byzantine
model)**: under standing strong convexity/smoothness on nonempty `reg = Finset.univ \ byz`
(`d ≠ 0`), an `F`-local Byzantine set in a `(2 * F + 1)`-robust digraph `G`, Type-II step-size and
condition-number bounds at `γ = d`, `IsCwtmExec`, and coordinatewise weight lower bound `ω > 0` on
`wX`, regular iterates converge geometrically both to `2 * R^*` around `globalMin reg f` and to
`D^*` at `γ = d`. -/
theorem cwtm_convergence_and_consensus {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F : ℕ}
    (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (2 * F + 1))
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → Fin d → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f)
    (hcond : (d : ℝ) * (1 - minStrongConvex reg hreg μ / maxLip reg hreg L) < 1)
    (hα_lo : (1 / minStrongConvex reg hreg μ) * (1 - 1 / (d : ℝ)) < α)
    (hα_hi : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsCwtmExec G reg F f (fun _ ↦ α) x xTilde xRecv wX)
    (hwX : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) i F ℓ) wX)
    (cStar : EuclideanSpace ℝ (Fin d)) :
    ∃ q C_conv ρ lam q_cons C_cons : ℝ,
      0 < q ∧ q < 1 ∧ 0 ≤ C_conv ∧
      (∀ i ∈ reg, Filter.limsup (fun k ↦ ‖x k i - globalMin reg f‖) Filter.atTop ≤
        2 * convRadius (centerRadius reg hreg cStar (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) (d : ℝ)) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
        2 * convRadius (centerRadius reg hreg cStar (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) (d : ℝ) + C_conv * q ^ k) ∧
      0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧ 0 < q_cons ∧ q_cons < 1 ∧ 0 ≤ C_cons ∧
      (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
        consensusDiam α ρ (centerRadius reg hreg cStar (localMin f))
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) (d : ℝ) lam d) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
        consensusDiam α ρ (centerRadius reg hreg cStar (localMin f))
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) (d : ℝ) lam d +
          C_cons * q_cons ^ k) := by
  obtain ⟨hcont, W, hmix, hW_diag, hW_thr⟩ :=
    thm_contraction_cwtm hreg_eq hreg hFLocal hRobust hconv hcond hα_lo hα_hi hexec hwX cStar
  have hgrad := (isCwtmExec_iff.1 hexec).1
  have hω := (satisfiesAsmCwWeightMatrices_iff.1 hwX).1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hred := hasTypeIIReduction_iff.2 ⟨hcont, hd1, hcond, hα_lo, hα_hi⟩
  obtain ⟨ξ, C_conv, hξ0, hξ1, hne, hc_bigO, hq0, hq1, hC_conv, hconv_lim, hconv_bd⟩ :=
    convergence_of_typeII_exp hreg hconv hgrad hred (le_rfl : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by simp)
  rcases hasMixingDynamics_iff.1 hmix with ⟨_, hW_stoch, hstep, _, _⟩
  obtain ⟨ρ, lam₀, hρ, hlam₀_pos, hlam₀_lt1, hall⟩ :=
    thm_consensus_bound_of_thresholdRooted hreg hW_stoch (half_pos hω)
      (fun ℓ k i ↦ (half_le_self hω.le).trans (hW_diag ℓ k i)) hW_thr
  obtain ⟨lam, hlam_ge, hlam0, hlam1, hlam_ne⟩ :=
    exists_sep_lam (r₁ := max (convBeta α (minStrongConvex reg hreg μ) * √(d : ℝ)) ξ)
      hlam₀_pos hlam₀_lt1
  obtain ⟨_, hrate⟩ := hall hconv hgrad (hasReduction_iff.2 (Or.inr hred)) hstep
  obtain ⟨hcons_lim, C_cons, hC_cons, hcons_bd⟩ :=
    hrate hc_bigO hξ0 hξ1 hne hlam_ge hlam1 hlam_ne
  exact ⟨_, C_conv, ρ, lam, _, C_cons, hq0, hq1, hC_conv, hconv_lim, hconv_bd, hρ, hlam0, hlam1,
    hlam0.trans_le (le_max_right _ _), max_lt hq1 hlam1, hC_cons, hcons_lim, hcons_bd⟩

/-- **End-to-end geometric convergence and approximate consensus for RVO**: under standing strong
convexity/smoothness on nonempty `reg = Finset.univ \ byz` (`d ≠ 0`), an `F`-local Byzantine set in
a `pVal`-robust digraph `G` with `F + 1 ≤ pVal`, constant step-size
`0 < α ≤ 1 / maxLip reg hreg L`, `IsRvoExec`, and uniform weight lower bound `ω > 0` on `wX`,
regular iterates converge geometrically both to `2 * R^*` around `globalMin reg f` and to `D^*`. -/
theorem rvo_convergence_and_consensus {G : Digraph V} {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) (hreg : reg.Nonempty) {F pVal : ℕ}
    (hFLocal : IsFLocal G F byz) (hp : F + 1 ≤ pVal) (hRobust : IsRRobust G pVal)
    {μ L : V → ℝ} {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {α ω : ℝ}
    {x xTilde : ℕ → V → EuclideanSpace ℝ (Fin d)} {wX : ℕ → V → V → ℝ}
    (hconv : SatisfiesAsmConvex reg μ L f) (hα0 : 0 < α) (hαL : α ≤ 1 / maxLip reg hreg L)
    (hexec : IsRvoExec G reg f (fun _ ↦ α) x xTilde wX)
    (hwX : SatisfiesAsmWeightMatrices ω reg (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wX)
    (cStar : EuclideanSpace ℝ (Fin d)) :
    ∃ q C_conv ρ lam q_cons C_cons : ℝ,
      0 < q ∧ q < 1 ∧ 0 ≤ C_conv ∧
      (∀ i ∈ reg, Filter.limsup (fun k ↦ ‖x k i - globalMin reg f‖) Filter.atTop ≤
        2 * convRadius (centerRadius reg hreg cStar (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ‖x k i - globalMin reg f‖ ≤
        2 * convRadius (centerRadius reg hreg cStar (localMin f)) α
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 + C_conv * q ^ k) ∧
      0 ≤ ρ ∧ 0 < lam ∧ lam < 1 ∧ 0 < q_cons ∧ q_cons < 1 ∧ 0 ≤ C_cons ∧
      (∀ i ∈ reg, ∀ j ∈ reg, Filter.limsup (fun k ↦ ‖x k i - x k j‖) Filter.atTop ≤
        consensusDiam α ρ (centerRadius reg hreg cStar (localMin f))
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 lam d) ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, ‖x k i - x k j‖ ≤
        consensusDiam α ρ (centerRadius reg hreg cStar (localMin f))
          (maxLip reg hreg L) (minStrongConvex reg hreg μ) 1 lam d + C_cons * q_cons ^ k) := by
  obtain ⟨hcont, W, hpos, hmix⟩ :=
    thm_contraction_rvo hreg_eq hreg hFLocal hp hRobust hconv hα0 hαL hexec hwX cStar
  have hgrad := (isRvoExec_iff.1 hexec).1
  have hred := hasTypeIIReduction_of_gamma_one hreg hconv hcont hα0 hαL
  obtain ⟨ξ, C_conv, hξ0, hξ1, hne, hc_bigO, hq0, hq1, hC_conv, hconv_lim, hconv_bd⟩ :=
    convergence_of_typeII_exp hreg hconv hgrad hred (le_rfl : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by simp)
  rcases hasMixingDynamics_iff.1 hmix with ⟨_, hW_stoch, hstep, hRJR, _⟩
  obtain ⟨ρ, lam₀, hρ, hlam₀_pos, hlam₀_lt1, hall⟩ :=
    thm_consensus_bound hreg hW_stoch hRJR hpos
  obtain ⟨lam, hlam_ge, hlam0, hlam1, hlam_ne⟩ :=
    exists_sep_lam (r₁ := max (convBeta α (minStrongConvex reg hreg μ) * √1) ξ) hlam₀_pos hlam₀_lt1
  obtain ⟨_, hrate⟩ := hall hconv hgrad (hasReduction_iff.2 (Or.inr hred)) hstep
  obtain ⟨hcons_lim, C_cons, hC_cons, hcons_bd⟩ :=
    hrate hc_bigO hξ0 hξ1 hne hlam_ge hlam1 hlam_ne
  exact ⟨_, C_conv, ρ, lam, _, C_cons, hq0, hq1, hC_conv, hconv_lim, hconv_bd, hρ, hlam0, hlam1,
    hlam0.trans_le (le_max_right _ _), max_lt hq1 hlam1, hC_cons, hcons_lim, hcons_bd⟩

end EndToEndCorollaries

/-! ### 6. Complete-digraph robustness, sharpness counterexamples, and joint domain witness -/

section CounterexamplesAndWitness

/-- On any finite vertex set `V` satisfying `2 * r ≤ Fintype.card V + 1`, the complete irreflexive
digraph `⟨fun u v ↦ u ≠ v⟩` is `r`-robust. -/
theorem isRRobust_completeDigraph {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 2 * r ≤ Fintype.card V + 1) : IsRRobust (⟨fun u v : V ↦ u ≠ v⟩ : Digraph V) r := by
  refine isRRobust_iff.2 fun S₁ S₂ hS₁ hS₂ hdisj ↦ ?_
  let G : Digraph V := ⟨fun u v ↦ u ≠ v⟩
  have hcard_sdiff : ∀ {S : Finset V} {i : V}, i ∈ S →
      (inNeighborFinset G i \ S).card = Fintype.card V - S.card := fun {S i} hi ↦ by
    have heq : inNeighborFinset G i \ S = Finset.univ \ S := by
      ext j; simp only [Finset.mem_sdiff, mem_inNeighborFinset, Finset.mem_univ, true_and, G]
      exact ⟨fun h ↦ h.2, fun hj ↦ ⟨fun hji ↦ hj (hji ▸ hi), hj⟩⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hsum : S₁.card + S₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hc₁ := Finset.card_le_univ S₁; have hc₂ := Finset.card_le_univ S₂
  rcases (by omega : r ≤ Fintype.card V - S₁.card ∨ r ≤ Fintype.card V - S₂.card) with h₁ | h₂
  · obtain ⟨i₁, hi₁⟩ := hS₁; exact Or.inl (isReachableSet_iff.2 ⟨i₁, hi₁, by rwa [hcard_sdiff hi₁]⟩)
  · obtain ⟨i₂, hi₂⟩ := hS₂; exact Or.inr (isReachableSet_iff.2 ⟨i₂, hi₂, by rwa [hcard_sdiff hi₂]⟩)

private noncomputable def unifWeight {V : Type*} [DecidableEq V] (S : Finset V) (j : V) : ℝ :=
  if j ∈ S then 1 / (S.card : ℝ) else 0

private noncomputable def unifFullAvg {V : Type*} [DecidableEq V] {d : ℕ} (S : Finset V)
    (z : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ∑ j ∈ S, unifWeight S j • z j

private noncomputable def unifCwWeight {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Fin d → Finset V) (ℓ : Fin d) (j : V) : ℝ := unifWeight (S ℓ) j

private noncomputable def unifCwAvg {V : Type*} [DecidableEq V] {d : ℕ} (S : Fin d → Finset V)
    (z : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun ℓ ↦ ∑ j ∈ S ℓ, unifWeight (S ℓ) j * z j ℓ)

private lemma isFullAverage_unifFullAvg {V : Type*} [DecidableEq V] {d : ℕ} {S : Finset V}
    (hS : S.Nonempty) (z : V → EuclideanSpace ℝ (Fin d)) :
    IsFullAverage S z (unifFullAvg S z) (unifWeight S) := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  refine isFullAverage_iff.2 ⟨fun j hj ↦ ?_, ?_, rfl⟩
  · simp only [unifWeight, hj, ↓reduceIte]; positivity
  · calc ∑ j ∈ S, unifWeight S j = ∑ _j ∈ S, (1 / (S.card : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [unifWeight, hj]
      _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']

private lemma one_div_card_le_unifWeight {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {j : V} (hj : j ∈ S) : 1 / (Fintype.card V : ℝ) ≤ unifWeight S j := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, hj⟩)
  have hle : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S
  simp only [unifWeight, hj, ↓reduceIte]; exact one_div_le_one_div_of_le hpos hle

private lemma isCwAverage_unifCwAvg {V : Type*} [DecidableEq V] {d : ℕ} {S : Fin d → Finset V}
    (hS : ∀ ℓ, (S ℓ).Nonempty) (z : V → EuclideanSpace ℝ (Fin d)) :
    IsCwAverage S z (unifCwAvg S z) (unifCwWeight S) :=
  isCwAverage_iff.2 fun ℓ ↦
    let ⟨hpos, hsum, _⟩ := isFullAverage_iff.1 (isFullAverage_unifFullAvg (hS ℓ) z)
    ⟨hpos, hsum, rfl⟩

private lemma isStrongConvexLipschitz_const_mul_norm_sub_sq {d : ℕ} {c : ℝ} (hc : 0 < c)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsStrongConvexLipschitz c c (fun z : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖z - a‖ ^ 2) ∧
      (∀ z : EuclideanSpace ℝ (Fin d),
        gradient (fun u : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖u - a‖ ^ 2) z = c • (z - a)) ∧
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖z - a‖ ^ 2) Set.univ a := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (c / 2) * ‖z - a‖ ^ 2
  have hfd : ∀ z, HasFDerivAt φ (innerSL ℝ (c • (z - a))) z := fun z ↦ by
    have hcomp := ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - a)).comp z
      ((hasFDerivAt_id z).sub_const a)).const_smul c
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
    · dsimp only [φ, Function.comp_def, id_eq, Pi.smul_apply, smul_eq_mul]; ring
    · ext v; simp
  have hgrad : ∀ z, gradient φ z = c • (z - a) :=
    fun z ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfd z)).gradient
  have hsc : StrongConvexOn Set.univ c φ :=
    (strongConvexOn_iff_inner_grad_sub_ge hfd).2 fun x₁ x₂ ↦ by
      rw [← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsm : TauCeti.HasLipschitzGrad c φ (gradient φ) :=
    TauCeti.hasLipschitzGrad_iff.2 ⟨hc.le, fun z ↦ by rw [hgrad z]; exact hfd z, fun x₁ x₂ ↦ by
      rw [hgrad x₁, hgrad x₂, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg hc.le]⟩
  have hmin : IsMinOn φ Set.univ a := fun z _ ↦ by
    dsimp only [φ]; rw [sub_self, norm_zero, sq, mul_zero, mul_zero]
    exact mul_nonneg (div_nonneg hc.le zero_le_two) (sq_nonneg _)
  exact ⟨isStrongConvexLipschitz_iff.2 ⟨hc, hc, hsc, hsm⟩, hgrad, hmin⟩

private noncomputable def buildTraj {V : Type*} [DecidableEq V] {d : ℕ} (reg : Finset V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (xInit : V → EuclideanSpace ℝ (Fin d)) (xByz : ℕ → V → EuclideanSpace ℝ (Fin d))
    (agg : (V → EuclideanSpace ℝ (Fin d)) → ℕ → V → EuclideanSpace ℝ (Fin d)) :
    ℕ → V → EuclideanSpace ℝ (Fin d)
  | 0 => fun i ↦ if i ∈ reg then xInit i else xByz 0 i
  | k + 1 => fun i ↦
      if i ∈ reg then agg (buildTraj reg f α xInit xByz agg k) k i -
        α • gradient (f i) (agg (buildTraj reg f α xInit xByz agg k) k i)
      else xByz (k + 1) i

private lemma isRedGrafGradStep_buildTraj {V : Type*} [DecidableEq V] {d : ℕ} (reg : Finset V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (xInit : V → EuclideanSpace ℝ (Fin d)) (xByz : ℕ → V → EuclideanSpace ℝ (Fin d))
    (agg : (V → EuclideanSpace ℝ (Fin d)) → ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsRedGrafGradStep reg f (fun _ ↦ α) (buildTraj reg f α xInit xByz agg)
      (fun k i ↦ agg (buildTraj reg f α xInit xByz agg k) k i) :=
  isRedGrafGradStep_iff.2 fun k i hi ↦ by simp [buildTraj, hi]

private lemma buildTraj_byz {V : Type*} [DecidableEq V] {d : ℕ} (reg : Finset V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (xInit : V → EuclideanSpace ℝ (Fin d)) (xByz : ℕ → V → EuclideanSpace ℝ (Fin d))
    (agg : (V → EuclideanSpace ℝ (Fin d)) → ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) {i : V} (hi : i ∉ reg) :
    buildTraj reg f α xInit xByz agg k i = xByz k i := by cases k <;> simp [buildTraj, hi]

/-- **Non-degenerate intended-domain joint inhabitation witness (`V = Fin 11`, `d = 2`, `F = 1`)**:
constructs a multi-dimensional (`d = 2`), `11`-agent network with a `6`-robust complete digraph,
a `1`-local time-varying **equivocating** Byzantine adversary `byz = {0}` sending unboundedly
growing distinct vectors to distinct regular neighbors (`xRecv* k 1 0 ≠ xRecv* k 2 0` and
`yRecv k 1 0 ≠ yRecv k 2 0`), heterogeneous strongly convex Lipschitz-gradient objectives
(`μ_i ∈ {3 / 2, 5 / 3}`) with non-collinear 2D local minimizers
(`0 < centerRadius reg hreg 0 (localMin f)`), constant step-size `α = 1 / 2`, uniform positive
weights bounded below by `ω = 1 / 11`, and genuine recursive trajectories simultaneously inhabiting
all hypotheses of `SatisfiesAsmConvexAll`, `sdmmfd_convergence_and_consensus`, `sdfd_convergence`,
`cwtm_convergence_and_consensus`, and `rvo_convergence_and_consensus`. -/
theorem exists_intendedDomain_joint_witness :
    ∃ (G : Digraph (Fin 11)) (byz reg : Finset (Fin 11)) (hreg : reg.Nonempty)
      (μ L : Fin 11 → ℝ) (f : Fin 11 → EuclideanSpace ℝ (Fin 2) → ℝ) (α ω : ℝ)
      (xSd xTildeSd xSf xTildeSf y yTilde xCw xTildeCw xRv xTildeRv :
        ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2))
      (xRecvSd xRecvSf yRecv xRecvCw : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2))
      (wSd wSf wRv : ℕ → Fin 11 → Fin 11 → ℝ) (wY wCw : ℕ → Fin 11 → Fin 2 → Fin 11 → ℝ),
      reg = Finset.univ \ byz ∧ byz.Nonempty ∧ IsFLocal G 1 byz ∧
      IsRRobust G ((2 * 2 + 1) * 1 + 1) ∧ IsRRobust G (2 * 1 + 1) ∧
      SatisfiesAsmConvexAll μ L f ∧ minStrongConvex reg hreg μ < maxLip reg hreg L ∧
      0 < centerRadius reg hreg 0 (localMin f) ∧
      localMin f 1 0 = 1 ∧ localMin f 1 1 = 0 ∧ localMin f 2 0 = 0 ∧ localMin f 2 1 = 1 ∧
      0 < α ∧ (2 : ℝ) * (1 - minStrongConvex reg hreg μ / maxLip reg hreg L) < 1 ∧
      (1 / minStrongConvex reg hreg μ) * (1 - 1 / (2 : ℝ)) < α ∧ α ≤ 1 / maxLip reg hreg L ∧
      (∀ k : ℕ, 10 + (k : ℝ) ≤ ‖xSd k 0‖ ∧ 10 + (k : ℝ) ≤ ‖xSf k 0‖ ∧
        10 + (k : ℝ) ≤ ‖xCw k 0‖ ∧ 10 + (k : ℝ) ≤ ‖xRv k 0‖) ∧
      (∀ k : ℕ, xRecvSd k 1 0 ≠ xRecvSd k 2 0 ∧ xRecvSf k 1 0 ≠ xRecvSf k 2 0 ∧
        yRecv k 1 0 ≠ yRecv k 2 0 ∧ xRecvCw k 1 0 ≠ xRecvCw k 2 0) ∧
      IsSdmmfdExec G reg 1 f (fun _ ↦ α) xSd xTildeSd y yTilde xRecvSd yRecv wSd wY ∧
      IsSdfdExec G reg 1 f (fun _ ↦ α) xSf xTildeSf y yTilde xRecvSf yRecv wSf wY ∧
      IsCwtmExec G reg 1 f (fun _ ↦ α) xCw xTildeCw xRecvCw wCw ∧
      IsRvoExec G reg f (fun _ ↦ α) xRv xTildeRv wRv ∧
      SatisfiesAsmWeightMatrices ω reg
        (fun k i ↦ fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecvSd k i) (y k i) i 1)
          (xRecvSd k i) i 1) wSd ∧
      SatisfiesAsmCwWeightMatrices ω reg
        (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i 1 ℓ) wY ∧
      SatisfiesAsmCwWeightMatrices ω reg
        (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecvCw k i) i 1 ℓ) wCw ∧
      SatisfiesAsmWeightMatrices ω reg (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wRv := by
  let G : Digraph (Fin 11) := ⟨fun u v ↦ u ≠ v⟩
  let byz : Finset (Fin 11) := {0}
  let reg : Finset (Fin 11) := Finset.univ \ byz
  have h1_reg : (1 : Fin 11) ∈ reg := by simp [reg, byz]
  have h2_reg : (2 : Fin 11) ∈ reg := by simp [reg, byz]
  have h0_not_reg : (0 : Fin 11) ∉ reg := by simp [reg, byz]
  have hreg : reg.Nonempty := ⟨1, h1_reg⟩
  have hrob6 : IsRRobust G ((2 * 2 + 1) * 1 + 1) := isRRobust_completeDigraph (by simp)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun ℓ ↦ if ℓ = 0 then 1 else 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun ℓ ↦ if ℓ = 0 then 0 else 1
  let a : Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i.1 % 3 = 1 then e₀ else if i.1 % 3 = 2 then e₁ else -(e₀ + e₁)
  let μ : Fin 11 → ℝ := fun i ↦ if i.1 % 2 = 0 then 3 / 2 else 5 / 3
  let f : Fin 11 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦ (μ i / 2) * ‖z - a i‖ ^ 2
  have hμ_pos : ∀ i : Fin 11, 0 < μ i := fun i ↦ by dsimp only [μ]; split_ifs <;> norm_num
  have hconv_all : SatisfiesAsmConvexAll μ μ f := satisfiesAsmConvexAll_iff.2 fun i ↦
    (isStrongConvexLipschitz_const_mul_norm_sub_sq (hμ_pos i) (a i)).1
  have hloc_eq : ∀ i ∈ reg, localMin f i = a i := fun i hi ↦
    (eq_localMin_of_isMinOn (hconv_all.to_reg reg) hi
      (isStrongConvexLipschitz_const_mul_norm_sub_sq (hμ_pos i) (a i)).2.2).symm
  have hμTilde : minStrongConvex reg hreg μ = 3 / 2 := le_antisymm
    ((minStrongConvex_le hreg μ h2_reg).trans_eq (by simp [μ]))
    ((le_minStrongConvex_iff hreg μ).2 fun i _ ↦ by dsimp only [μ]; split_ifs <;> norm_num)
  have hLTilde : maxLip reg hreg μ = 5 / 3 := le_antisymm
    ((maxLip_le_iff hreg μ).2 fun i _ ↦ by dsimp only [μ]; split_ifs <;> norm_num)
    ((by simp [μ] : (5 / 3 : ℝ) ≤ μ 1).trans (le_maxLip hreg μ h1_reg))
  have hrc_pos : 0 < centerRadius reg hreg 0 (localMin f) := by
    have h1_norm : (1 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - localMin f 1‖ := by
      rw [zero_sub, norm_neg, hloc_eq 1 h1_reg]; simpa [a, e₀] using PiLp.norm_apply_le e₀ 0
    exact zero_lt_one.trans_le (h1_norm.trans (norm_sub_le_centerRadius hreg 0 (localMin f) h1_reg))
  let xByz : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) := fun k _ ↦ (10 + (k : ℝ)) • e₀
  let byzMsg : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun k i ↦ (10 + (k : ℝ) + (i.1 : ℝ)) • e₀
  let recvWith (z : Fin 11 → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i j : Fin 11) :
      EuclideanSpace ℝ (Fin 2) := if j ∈ reg then z j else byzMsg k i
  have hbyzMsg_ne : ∀ k : ℕ, byzMsg k 1 ≠ byzMsg k 2 := fun k h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [byzMsg, e₀, PiLp.smul_apply, smul_eq_mul, ↓reduceIte, mul_one,
      Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat] at h0
    linarith
  have hxByz_norm : ∀ k : ℕ, 10 + (k : ℝ) ≤ ‖xByz k 0‖ := fun k ↦ by
    have hnn : 0 ≤ 10 + (k : ℝ) := by positivity
    simpa [xByz, e₀, Real.norm_eq_abs, abs_of_nonneg hnn] using PiLp.norm_apply_le (xByz k 0) 0
  have hi_R : ∀ i : Fin 11, i ∈ inNeighborFinset G i ∪ {i} :=
    fun i ↦ Finset.mem_union_right _ (Finset.mem_singleton_self i)
  let y : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (fun i ↦ if i ∈ reg then a i else xByz 0 i) fun k yk i ↦
      if i ∈ reg then
        unifCwAvg (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (recvWith yk k i) i 1 ℓ)
          (recvWith yk k i)
      else xByz (k + 1) i
  let yRecv : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2) := fun k i j ↦ recvWith (y k) k i j
  let yTilde : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun k i ↦ unifCwAvg (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i 1 ℓ)
      (yRecv k i)
  let wY : ℕ → Fin 11 → Fin 2 → Fin 11 → ℝ :=
    fun k i ↦ unifCwWeight (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i 1 ℓ)
  let aggSd : (Fin 11 → EuclideanSpace ℝ (Fin 2)) → ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun z k i ↦ unifFullAvg
      (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (recvWith z k i) (y k i) i 1)
        (recvWith z k i) i 1) (recvWith z k i)
  let aggSf : (Fin 11 → EuclideanSpace ℝ (Fin 2)) → ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun z k i ↦ unifFullAvg (distFilt (inNeighborFinset G i ∪ {i}) (recvWith z k i) (y k i) i 1)
      (recvWith z k i)
  let aggCw : (Fin 11 → EuclideanSpace ℝ (Fin 2)) → ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun z k i ↦ unifCwAvg (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (recvWith z k i) i 1 ℓ)
      (recvWith z k i)
  let aggRv : (Fin 11 → EuclideanSpace ℝ (Fin 2)) → ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun z _ i ↦ unifFullAvg ((inNeighborFinset G i ∪ {i}) ∩ reg) z
  let xSd := buildTraj reg f (1 / 2) a xByz aggSd
  let xSf := buildTraj reg f (1 / 2) a xByz aggSf
  let xCw := buildTraj reg f (1 / 2) a xByz aggCw
  let xRv := buildTraj reg f (1 / 2) a xByz aggRv
  let xRecvSd : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun k i j ↦ recvWith (xSd k) k i j
  let xRecvSf : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun k i j ↦ recvWith (xSf k) k i j
  let xRecvCw : ℕ → Fin 11 → Fin 11 → EuclideanSpace ℝ (Fin 2) :=
    fun k i j ↦ recvWith (xCw k) k i j
  have hcard11 : (Fintype.card (Fin 11) : ℝ) = 11 := by simp
  have hy_aux : IsAuxUpdate reg y yTilde := isAuxUpdate_iff.2 fun k i hi ↦ by
    simp [y, yTilde, yRecv, hi]
  have hy_avg : ∀ k : ℕ, ∀ i ∈ reg,
      IsCwAverage (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i 1 ℓ)
        (yRecv k i) (yTilde k i) (wY k i) :=
    fun k i _ ↦ isCwAverage_unifCwAvg (fun ℓ ↦ cwMmFilt_nonempty (yRecv k i) (hi_R i) 1 ℓ)
      (yRecv k i)
  have hrecv_honest : ∀ (z : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      ∀ i ∈ reg, ∀ j ∈ reg, recvWith (z k) k i j = z k j := fun _ _ _ _ _ hj ↦ by
    simp [recvWith, hj]
  have hrecv_equiv : ∀ (z : ℕ → Fin 11 → EuclideanSpace ℝ (Fin 2)) (k : ℕ),
      recvWith (z k) k 1 0 ≠ recvWith (z k) k 2 0 := fun z k ↦ by
    simpa [recvWith, h0_not_reg] using hbyzMsg_ne k
  refine ⟨G, byz, reg, hreg, μ, μ, f, 1 / 2, 1 / 11,
    xSd, fun k i ↦ aggSd (xSd k) k i, xSf, fun k i ↦ aggSf (xSf k) k i, y, yTilde,
    xCw, fun k i ↦ aggCw (xCw k) k i, xRv, fun k i ↦ aggRv (xRv k) k i,
    xRecvSd, xRecvSf, yRecv, xRecvCw,
    fun k i ↦ unifWeight
      (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecvSd k i) (y k i) i 1)
        (xRecvSd k i) i 1),
    fun k i ↦ unifWeight (distFilt (inNeighborFinset G i ∪ {i}) (xRecvSf k i) (y k i) i 1),
    fun _ i ↦ unifWeight ((inNeighborFinset G i ∪ {i}) ∩ reg), wY,
    fun k i ↦ unifCwWeight (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (xRecvCw k i) i 1 ℓ),
    rfl, Finset.singleton_nonempty 0,
    isFLocal_iff.2 fun i _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans (by simp [byz]),
    hrob6, hrob6.mono (by omega), hconv_all, by rw [hμTilde, hLTilde]; norm_num, hrc_pos,
    by rw [hloc_eq 1 h1_reg]; simp [a, e₀], by rw [hloc_eq 1 h1_reg]; simp [a, e₀],
    by rw [hloc_eq 2 h2_reg]; simp [a, e₁], by rw [hloc_eq 2 h2_reg]; simp [a, e₁],
    by norm_num, by rw [hμTilde, hLTilde]; norm_num, by rw [hμTilde]; norm_num,
    by rw [hLTilde]; norm_num,
    fun k ↦ ⟨(hxByz_norm k).trans_eq (congrArg norm
        (buildTraj_byz reg f (1 / 2) a xByz aggSd k h0_not_reg).symm),
      (hxByz_norm k).trans_eq (congrArg norm
        (buildTraj_byz reg f (1 / 2) a xByz aggSf k h0_not_reg).symm),
      (hxByz_norm k).trans_eq (congrArg norm
        (buildTraj_byz reg f (1 / 2) a xByz aggCw k h0_not_reg).symm),
      (hxByz_norm k).trans_eq (congrArg norm
        (buildTraj_byz reg f (1 / 2) a xByz aggRv k h0_not_reg).symm)⟩,
    fun k ↦ ⟨hrecv_equiv xSd k, hrecv_equiv xSf k, hrecv_equiv y k, hrecv_equiv xCw k⟩,
    isSdmmfdExec_iff.2 ⟨isRedGrafGradStep_buildTraj reg f (1 / 2) a xByz aggSd, hy_aux,
      hrecv_honest xSd, hrecv_honest y,
      fun k i _ ↦ isFullAverage_unifFullAvg
        (fullMmFilt_nonempty (xRecvSd k i) (self_mem_distFilt (xRecvSd k i) (y k i) (hi_R i) 1) 1)
        (xRecvSd k i),
      hy_avg⟩,
    isSdfdExec_iff.2 ⟨isRedGrafGradStep_buildTraj reg f (1 / 2) a xByz aggSf, hy_aux,
      hrecv_honest xSf, hrecv_honest y,
      fun k i _ ↦ isFullAverage_unifFullAvg
        (distFilt_nonempty (xRecvSf k i) (y k i) (hi_R i) 1) (xRecvSf k i), hy_avg⟩,
    isCwtmExec_iff.2 ⟨isRedGrafGradStep_buildTraj reg f (1 / 2) a xByz aggCw, hrecv_honest xCw,
      fun k i _ ↦ isCwAverage_unifCwAvg
        (fun ℓ ↦ cwMmFilt_nonempty (xRecvCw k i) (hi_R i) 1 ℓ) (xRecvCw k i)⟩,
    isRvoExec_iff.2 ⟨isRedGrafGradStep_buildTraj reg f (1 / 2) a xByz aggRv,
      fun k i hi ↦ isSafePoint_iff.2
        (isFullAverage_unifFullAvg ⟨i, Finset.mem_inter.2 ⟨hi_R i, hi⟩⟩ (xRv k))⟩,
    satisfiesAsmWeightMatrices_iff.2 ⟨by positivity,
      fun k i _ j hj ↦ hcard11 ▸ one_div_card_le_unifWeight hj⟩,
    satisfiesAsmCwWeightMatrices_iff.2 ⟨by positivity,
      fun k i _ ℓ j hj ↦ hcard11 ▸ one_div_card_le_unifWeight hj⟩,
    satisfiesAsmCwWeightMatrices_iff.2 ⟨by positivity,
      fun k i _ ℓ j hj ↦ hcard11 ▸ one_div_card_le_unifWeight hj⟩,
    satisfiesAsmWeightMatrices_iff.2 ⟨by positivity,
      fun _ i _ j hj ↦ hcard11 ▸ one_div_card_le_unifWeight hj⟩⟩

end CounterexamplesAndWitness

end Papers.arxiv_2305_10810
