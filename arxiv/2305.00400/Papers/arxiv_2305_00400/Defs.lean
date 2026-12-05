module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# LinDistFlow OPF: Radial Networks, Matrix Operators, Primal-Dual Programs, and KKT Conditions

This module defines the foundational mathematical objects for the single-phase radial
LinDistFlow Optimal Power Flow (LDF-OPF) problem of Bose, Chen, and Zhang (`arXiv:2305.00400v1`):

1. **Radial distribution networks (`RadialNetwork`)**: a rooted tree digraph on
   `{0, ..., n}` rooted at slack bus `0`, partitioning the `n` non-slack buses into generator
   buses `GenBus N` and load buses `LoadBus N`, with nonnegative branch resistances and
   reactances, unique branch parents `N.parent`, and inclusive downstream sets
   `N.downstreamSet`.
2. **Incidence, power transfer, and impedance operators**: signed branch-bus incidence matrix
   `N.signedIncidence`, reduced incidence matrix `N.reducedIncidence`, flow matrix
   `N.flowMatrix := N.reducedIncidence⁻¹ᵀ`, canonical positive semidefinite LinDistFlow
   matrices `N.canonicalR` and `N.canonicalX`, and generator/load selection matrices
   `N.genSelMatrix` and `N.loadSelMatrix`.
3. **Original and reduced LDF-OPF problems**: `LinDistFlowOpf`,
   `OrigDispatch`, `LinDistFlowOpf.OrigFeasible`, `LinDistFlowOpf.origOptVal`,
   `LinDistFlowOpf.IsOrigOptimal`, together with the reduced constraint matrices `P.linMp`,
   `P.linMq`, `P.linG`, `P.linH`, branch sensitivity vectors `N.rVec`, `N.sVec`, `N.tVec`,
   `P.ReducedFeasible`, `P.reducedOptVal`, `P.IsReducedOptimal`, and `P.ReducedSlater`.
4. **Conic dual program and Assumption 1 KKT conditions**: `DualMultipliers`,
   `P.dualObj`, `P.DualFeasible`, `P.dualOptVal`, `P.IsDualOptimal`, and `P.IsAssumption1Kkt`.
5. **MATPOWER `case4ba` network instantiation**: `case4baDigraph`, `case4baNetwork`,
   `case4baOpf`, `case4baZeroDispatch`, and `case4baZeroDual`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `RadialNetwork`, `RadialNetwork.parent`, `RadialNetwork.downstreamSet`, `GenBus`, `LoadBus`,
  `GenVec`, `LoadDemand`, `BranchLimit`.
- `RadialNetwork.signedIncidence`, `RadialNetwork.reducedIncidence`, `RadialNetwork.flowMatrix`,
  `RadialNetwork.canonicalR`, `RadialNetwork.canonicalX`, `RadialNetwork.genSelMatrix`,
  `RadialNetwork.loadSelMatrix`.
- `LinDistFlowOpf`, `OrigDispatch`, `LinDistFlowOpf.OrigFeasible`, `LinDistFlowOpf.origOptVal`,
  `LinDistFlowOpf.ReducedFeasible`, `LinDistFlowOpf.reducedOptVal`, `DualMultipliers`,
  `LinDistFlowOpf.DualFeasible`, `LinDistFlowOpf.dualOptVal`, `LinDistFlowOpf.IsAssumption1Kkt`.
- `congestionBoundConst`, `case4baNetwork`, `case4baOpf`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Section II.A: radial network, signed/reduced
  incidence, flow matrix, and generator/load separation matrices.
- Section II.B: original and reduced LDF-OPF.
- Section II.C: illustrative 4-bus `case4ba` example (`case4baNetwork`, `case4baOpf`).
- Section III: dual variables and Assumption 1 KKT.

## Formalization notes

- In `\label{lem:dual}` (`\eqref{eqc2}`, line 303), the reactive stationarity equation prints
  `-\sum_i \phi_i t_i`; `LinDistFlowOpf.DualFeasible` uses the dimensionally and dual-consistent
  term `-\sum_i \phi_i r_i`.
- In line 394, `K_{\bar{f}_1}` prints `(n_{nz}^{(j)})^{1/2}` outside
  `\max_{j \in \mathcal{I}}`; `congestionBoundConst` places it inside the supremum over `j ∈ I`
  to match the proof step at line 402.
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix Relation
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Radial distribution networks and unique-parent structure -/

/-- A single-phase radial power distribution network with slack bus `0 : Fin (n + 1)`,
`n` non-slack buses partitioned into generator and load buses, directed branches pointing away
from the slack bus, and nonnegative branch resistances and reactances. -/
@[ext]
structure RadialNetwork (n : ℕ) where
  /-- Directed graph on `{0, ..., n}` whose arcs point away from the slack bus `0`. -/
  digraph : Digraph (Fin (n + 1))
  /-- The directed graph is a rooted tree (arborescence). -/
  isRootedTree : digraph.IsRootedTree
  /-- The slack bus `0` has no incoming arcs. -/
  slack_isSource : digraph.IsSource 0
  /-- Boolean indicator selecting generator buses among non-slack buses `i.succ`. -/
  isGen : Fin n → Bool
  /-- Branch resistance `r_i ≥ 0` on the branch terminating at `i.succ`. -/
  resistance : Fin n → ℝ
  /-- Branch reactance `x_i ≥ 0` on the branch terminating at `i.succ`. -/
  reactance : Fin n → ℝ
  /-- Nonnegativity of branch resistances. -/
  resistance_nonneg : ∀ i : Fin n, 0 ≤ resistance i
  /-- Nonnegativity of branch reactances. -/
  reactance_nonneg : ∀ i : Fin n, 0 ≤ reactance i

section NetworkBasics

variable {n : ℕ} (N : RadialNetwork n)

/-- Every vertex in a radial network is reachable along directed arcs from slack bus `0`, and `0` is
the unique source. -/
theorem RadialNetwork.reflTransGen_zero (v : Fin (n + 1)) :
    ReflTransGen N.digraph.Adj 0 v := by
  obtain ⟨r, ⟨_, hr_reach⟩, _⟩ := N.isRootedTree.existsUnique_root
  have hr0 : r = 0 := by
    by_contra hne
    rcases (hr_reach 0).cases_tail with h0r | ⟨u, _, hu0⟩
    · exact hne h0r.symm
    · exact N.slack_isSource u hu0
  subst hr0
  exact hr_reach v

/-- In a radial network, a vertex is a source if and only if it is the slack bus `0`. -/
theorem RadialNetwork.isSource_iff_eq_zero (v : Fin (n + 1)) :
    N.digraph.IsSource v ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ N.slack_isSource⟩
  by_contra hne
  rcases (N.reflTransGen_zero v).cases_tail with h0v | ⟨u, _, huv⟩
  · exact hne h0v
  · exact hv u huv

/-- Every non-slack bus `i.succ` has a unique incoming parent vertex in `N.digraph`. -/
theorem RadialNetwork.existsUnique_parent (i : Fin n) :
    ∃! u : Fin (n + 1), N.digraph.Adj u i.succ := by
  have hnsrc : ¬ N.digraph.IsSource i.succ := by
    rw [N.isSource_iff_eq_zero]
    exact Fin.succ_ne_zero i
  rw [Digraph.isSource_iff] at hnsrc
  push Not at hnsrc
  obtain ⟨u, hu⟩ := hnsrc
  exact ⟨u, hu, fun w hw ↦ N.isRootedTree.isRootedForest.eq_of_adj_right hw hu⟩

/-- The unique upstream parent bus of the branch terminating at non-slack bus `i.succ`. -/
noncomputable def RadialNetwork.parent (i : Fin n) : Fin (n + 1) :=
  Classical.choose (N.existsUnique_parent i).exists

theorem RadialNetwork.parent_def (i : Fin n) :
    N.parent i = Classical.choose (N.existsUnique_parent i).exists := rfl

/-- The branch `(N.parent i, i.succ)` is a directed arc of `N.digraph`. -/
theorem RadialNetwork.parent_adj (i : Fin n) : N.digraph.Adj (N.parent i) i.succ :=
  Classical.choose_spec (N.existsUnique_parent i).exists

/-- Any incoming neighbor of `i.succ` equals `N.parent i`. -/
theorem RadialNetwork.eq_parent_of_adj {u : Fin (n + 1)} {i : Fin n}
    (h : N.digraph.Adj u i.succ) : u = N.parent i :=
  (N.existsUnique_parent i).unique h (N.parent_adj i)

/-- Characterization of directed arcs entering a non-slack bus `i.succ`. -/
@[simp, grind =]
theorem RadialNetwork.adj_succ_iff (u : Fin (n + 1)) (i : Fin n) :
    N.digraph.Adj u i.succ ↔ u = N.parent i :=
  ⟨N.eq_parent_of_adj, fun h ↦ h ▸ N.parent_adj i⟩

/-- No directed arc terminates at the slack bus `0`. -/
@[simp]
theorem RadialNetwork.not_adj_zero (u : Fin (n + 1)) : ¬ N.digraph.Adj u 0 :=
  N.slack_isSource u

/-- The parent of `i.succ` is distinct from `i.succ` (the digraph is loopless). -/
theorem RadialNetwork.parent_ne_succ (i : Fin n) : N.parent i ≠ i.succ :=
  N.isRootedTree.isRootedForest.isOriented.isLoopless.ne_of_adj (N.parent_adj i)

/-- The inclusive downstream bus set `H_v` consisting of `v` and all buses reachable from `v`
along directed paths in `N.digraph`. -/
noncomputable def RadialNetwork.downstreamSet (v : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1)) (fun w ↦ ReflTransGen N.digraph.Adj v w)
    (Classical.decPred _) Finset.univ

theorem RadialNetwork.downstreamSet_def (v : Fin (n + 1)) :
    N.downstreamSet v =
      @Finset.filter (Fin (n + 1)) (fun w ↦ ReflTransGen N.digraph.Adj v w)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem RadialNetwork.mem_downstreamSet_iff {v w : Fin (n + 1)} :
    w ∈ N.downstreamSet v ↔ ReflTransGen N.digraph.Adj v w := by
  simp [downstreamSet_def]

/-- Every bus lies in its own inclusive downstream set. -/
theorem RadialNetwork.mem_downstreamSet_self (v : Fin (n + 1)) : v ∈ N.downstreamSet v :=
  (N.mem_downstreamSet_iff).mpr ReflTransGen.refl

end NetworkBasics

/-! ### 2. Generator/load partition and canonical Euclidean spaces -/

/-- Index subtype of generator buses among non-slack buses. -/
abbrev GenBus {n : ℕ} (N : RadialNetwork n) : Type := { i : Fin n // N.isGen i = true }

/-- Index subtype of load buses among non-slack buses. -/
abbrev LoadBus {n : ℕ} (N : RadialNetwork n) : Type := { i : Fin n // N.isGen i = false }

/-- Euclidean space of real (or reactive) power injections at generator buses. -/
abbrev GenVec {n : ℕ} (N : RadialNetwork n) : Type := EuclideanSpace ℝ (GenBus N)

/-- Euclidean space of stacked real and reactive load demand injections `[p̂_lᵀ, q̂_lᵀ]ᵀ`. -/
abbrev LoadDemand {n : ℕ} (N : RadialNetwork n) : Type :=
  EuclideanSpace ℝ (LoadBus N ⊕ LoadBus N)

/-- Euclidean space of branch apparent power flow limits `f̄ ∈ ℝ^n`. -/
abbrev BranchLimit (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Row index type of the reduced linear inequalities `M_p p_g + M_q q_g ≤ G ℓ + h`
(`2n + 4` rows: upper/lower voltage bounds on the `n` non-slack buses, and upper/lower slack real
and reactive injection bounds). -/
abbrev LinConsIdx (n : ℕ) : Type := Fin n ⊕ Fin n ⊕ Fin 4

section DemandVectors

variable {n : ℕ} {N : RadialNetwork n}

/-- Extracts the real load demand vector `p̂_l : LoadBus N → ℝ` from `ℓ`. -/
def loadRealDemand (ℓ : LoadDemand N) : LoadBus N → ℝ := fun l ↦ ℓ.ofLp (.inl l)

theorem loadRealDemand_def (ℓ : LoadDemand N) :
    loadRealDemand ℓ = fun l ↦ ℓ.ofLp (.inl l) := rfl

@[simp, grind =]
theorem loadRealDemand_apply (ℓ : LoadDemand N) (l : LoadBus N) :
    loadRealDemand ℓ l = ℓ.ofLp (.inl l) := rfl

/-- Extracts the reactive load demand vector `q̂_l : LoadBus N → ℝ` from `ℓ`. -/
def loadImagDemand (ℓ : LoadDemand N) : LoadBus N → ℝ := fun l ↦ ℓ.ofLp (.inr l)

theorem loadImagDemand_def (ℓ : LoadDemand N) :
    loadImagDemand ℓ = fun l ↦ ℓ.ofLp (.inr l) := rfl

@[simp, grind =]
theorem loadImagDemand_apply (ℓ : LoadDemand N) (l : LoadBus N) :
    loadImagDemand ℓ l = ℓ.ofLp (.inr l) := rfl

/-- Constructs a stacked demand vector `ℓ = [p̂_lᵀ, q̂_lᵀ]ᵀ` from real and reactive components. -/
def mkLoadDemand (pr qr : LoadBus N → ℝ) : LoadDemand N :=
  WithLp.toLp 2 (Sum.elim pr qr)

theorem mkLoadDemand_def (pr qr : LoadBus N → ℝ) :
    mkLoadDemand pr qr = WithLp.toLp 2 (Sum.elim pr qr) := rfl

@[simp, grind =]
theorem loadRealDemand_mkLoadDemand (pr qr : LoadBus N → ℝ) :
    loadRealDemand (mkLoadDemand pr qr) = pr := rfl

@[simp, grind =]
theorem loadImagDemand_mkLoadDemand (pr qr : LoadBus N → ℝ) :
    loadImagDemand (mkLoadDemand pr qr) = qr := rfl

@[simp]
theorem mkLoadDemand_real_imag (ℓ : LoadDemand N) :
    mkLoadDemand (loadRealDemand ℓ) (loadImagDemand ℓ) = ℓ := by
  ext s
  rcases s with l | l <;> rfl

end DemandVectors

/-! ### 3. Incidence, flow, impedance, and bus-selection matrices -/

section Matrices

variable {n : ℕ} (N : RadialNetwork n)

/-- The signed branch-bus incidence matrix `Ã ∈ ℝ^{n × (n+1)}` with `+1` at the parent bus of
branch `i`, `-1` at its downstream bus `i.succ`, and `0` elsewhere. -/
noncomputable def RadialNetwork.signedIncidence : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  -(ElectricalNetwork.directedIncidenceMatrix N.parent Fin.succ)ᵀ

theorem RadialNetwork.signedIncidence_def :
    N.signedIncidence = -(ElectricalNetwork.directedIncidenceMatrix N.parent Fin.succ)ᵀ := rfl

@[simp, grind =]
theorem RadialNetwork.signedIncidence_apply (i : Fin n) (j : Fin (n + 1)) :
    N.signedIncidence i j =
      (if j = N.parent i then (1 : ℝ) else 0) - (if j = i.succ then 1 else 0) := by
  simp [signedIncidence_def, neg_sub]

/-- Value of `N.signedIncidence` at the upstream parent bus `N.parent i` of branch `i`. -/
theorem RadialNetwork.signedIncidence_apply_parent (i : Fin n) :
    N.signedIncidence i (N.parent i) = 1 := by
  simp [N.parent_ne_succ i]

/-- Value of `N.signedIncidence` at the downstream bus `i.succ` of branch `i`. -/
theorem RadialNetwork.signedIncidence_apply_succ (i : Fin n) :
    N.signedIncidence i i.succ = -1 := by
  simp [(N.parent_ne_succ i).symm]

/-- Value of `N.signedIncidence` off the endpoints of branch `i`. -/
theorem RadialNetwork.signedIncidence_apply_of_ne {i : Fin n} {j : Fin (n + 1)}
    (hp : j ≠ N.parent i) (hs : j ≠ i.succ) : N.signedIncidence i j = 0 := by
  simp [hp, hs]

/-- The reduced branch-bus incidence matrix `A ∈ ℝ^{n × n}` obtained by deleting column `0` of
`Ã`. -/
noncomputable def RadialNetwork.reducedIncidence : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ N.signedIncidence i j.succ

theorem RadialNetwork.reducedIncidence_def :
    N.reducedIncidence = Matrix.of fun i j ↦ N.signedIncidence i j.succ := rfl

@[simp, grind =]
theorem RadialNetwork.reducedIncidence_apply (i j : Fin n) :
    N.reducedIncidence i j = N.signedIncidence i j.succ := rfl

/-- The branch-flow sensitivity matrix `F := A⁻ᵀ ∈ ℝ^{n × n}`. -/
noncomputable def RadialNetwork.flowMatrix : Matrix (Fin n) (Fin n) ℝ :=
  N.reducedIncidence⁻¹ᵀ

theorem RadialNetwork.flowMatrix_def : N.flowMatrix = N.reducedIncidence⁻¹ᵀ := rfl

/-- Canonical LinDistFlow resistance matrix `R := 2 Fᵀ diag(r) F`. -/
noncomputable def RadialNetwork.canonicalR : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • (N.flowMatrixᵀ * Matrix.diagonal N.resistance * N.flowMatrix)

theorem RadialNetwork.canonicalR_def :
    N.canonicalR = (2 : ℝ) • (N.flowMatrixᵀ * Matrix.diagonal N.resistance * N.flowMatrix) := rfl

/-- Canonical LinDistFlow reactance matrix `X := 2 Fᵀ diag(x) F`. -/
noncomputable def RadialNetwork.canonicalX : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • (N.flowMatrixᵀ * Matrix.diagonal N.reactance * N.flowMatrix)

theorem RadialNetwork.canonicalX_def :
    N.canonicalX = (2 : ℝ) • (N.flowMatrixᵀ * Matrix.diagonal N.reactance * N.flowMatrix) := rfl

private lemma posSemidef_two_smul_conj {F : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : ((2 : ℝ) • (Fᵀ * Matrix.diagonal w * F)).PosSemidef := by
  have hdiag : (Matrix.diagonal w).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hw
  have hmul : (Fᵀ * Matrix.diagonal w * F).PosSemidef := by
    simpa [Matrix.mul_assoc] using hdiag.conjTranspose_mul_mul_same F
  exact hmul.smul zero_le_two

/-- `N.canonicalR` is positive semidefinite. -/
theorem RadialNetwork.posSemidef_canonicalR : N.canonicalR.PosSemidef := by
  rw [canonicalR_def]
  exact posSemidef_two_smul_conj N.resistance_nonneg

/-- `N.canonicalX` is positive semidefinite. -/
theorem RadialNetwork.posSemidef_canonicalX : N.canonicalX.PosSemidef := by
  rw [canonicalX_def]
  exact posSemidef_two_smul_conj N.reactance_nonneg

/-- Generator bus selection matrix `A_g ∈ {0, 1}^{n_g × n}` selecting generator bus components. -/
def RadialNetwork.genSelMatrix : Matrix (GenBus N) (Fin n) ℝ :=
  (ElectricalNetwork.assignmentMatrix (Subtype.val : GenBus N → Fin n))ᵀ

theorem RadialNetwork.genSelMatrix_def :
    N.genSelMatrix = (ElectricalNetwork.assignmentMatrix (Subtype.val : GenBus N → Fin n))ᵀ :=
  rfl

@[simp, grind =]
theorem RadialNetwork.genSelMatrix_apply (g : GenBus N) (j : Fin n) :
    N.genSelMatrix g j = if g.1 = j then 1 else 0 := rfl

/-- Load bus selection matrix `A_l ∈ {0, 1}^{n_l × n}` selecting load bus components. -/
def RadialNetwork.loadSelMatrix : Matrix (LoadBus N) (Fin n) ℝ :=
  (ElectricalNetwork.assignmentMatrix (Subtype.val : LoadBus N → Fin n))ᵀ

theorem RadialNetwork.loadSelMatrix_def :
    N.loadSelMatrix = (ElectricalNetwork.assignmentMatrix (Subtype.val : LoadBus N → Fin n))ᵀ :=
  rfl

@[simp, grind =]
theorem RadialNetwork.loadSelMatrix_apply (l : LoadBus N) (j : Fin n) :
    N.loadSelMatrix l j = if l.1 = j then 1 else 0 := rfl

@[simp]
theorem RadialNetwork.genSelMatrix_mulVec_apply (p : Fin n → ℝ) (g : GenBus N) :
    (N.genSelMatrix *ᵥ p) g = p g.1 := by
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem RadialNetwork.loadSelMatrix_mulVec_apply (p : Fin n → ℝ) (l : LoadBus N) :
    (N.loadSelMatrix *ᵥ p) l = p l.1 := by
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem RadialNetwork.genSelMatrix_transpose_mulVec_apply (pg : GenBus N → ℝ) (j : Fin n) :
    (N.genSelMatrixᵀ *ᵥ pg) j = if h : N.isGen j = true then pg ⟨j, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, genSelMatrix_apply,
    ite_mul, one_mul, zero_mul]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro g _ hne
      have hgj : g.1 ≠ j := fun heq ↦ hne (Subtype.ext heq)
      simp [hgj]
    · simp
  · exact Finset.sum_eq_zero fun g _ ↦ by
      have hgj : g.1 ≠ j := fun heq ↦ hj (heq ▸ g.2)
      simp [hgj]

@[simp]
theorem RadialNetwork.loadSelMatrix_transpose_mulVec_apply (pl : LoadBus N → ℝ) (j : Fin n) :
    (N.loadSelMatrixᵀ *ᵥ pl) j = if h : N.isGen j = false then pl ⟨j, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, loadSelMatrix_apply,
    ite_mul, one_mul, zero_mul]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro l _ hne
      have hlj : l.1 ≠ j := fun heq ↦ hne (Subtype.ext heq)
      simp [hlj]
    · simp
  · exact Finset.sum_eq_zero fun l _ ↦ by
      have hlj : l.1 ≠ j := fun heq ↦ hj (heq ▸ l.2)
      simp [hlj]

/-- Reconstructs a full non-slack bus injection vector from its generator and load slices. -/
theorem RadialNetwork.split_gen_load_eq (p : Fin n → ℝ) :
    N.genSelMatrixᵀ *ᵥ (N.genSelMatrix *ᵥ p) + N.loadSelMatrixᵀ *ᵥ (N.loadSelMatrix *ᵥ p) = p := by
  ext j
  simp only [Pi.add_apply, genSelMatrix_transpose_mulVec_apply,
    loadSelMatrix_transpose_mulVec_apply, genSelMatrix_mulVec_apply, loadSelMatrix_mulVec_apply]
  cases hj : N.isGen j <;> simp

@[simp]
theorem RadialNetwork.genSelMatrix_mul_transpose :
    N.genSelMatrix * N.genSelMatrixᵀ = 1 := by
  ext g₁ g₂
  simp only [Matrix.mul_apply, genSelMatrix_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases h : g₁ = g₂
  · subst h; simp
  · have hv : g₁.1 ≠ g₂.1 := fun heq ↦ h (Subtype.ext heq)
    simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : g₁.1 = j
      · have hg₂ : g₂.1 ≠ j := fun h2 ↦ hv (hj.trans h2.symm)
        simp [hj, hg₂]
      · simp [hj]

@[simp]
theorem RadialNetwork.loadSelMatrix_mul_transpose :
    N.loadSelMatrix * N.loadSelMatrixᵀ = 1 := by
  ext l₁ l₂
  simp only [Matrix.mul_apply, loadSelMatrix_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases h : l₁ = l₂
  · subst h; simp
  · have hv : l₁.1 ≠ l₂.1 := fun heq ↦ h (Subtype.ext heq)
    simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : l₁.1 = j
      · have hl₂ : l₂.1 ≠ j := fun h2 ↦ hv (hj.trans h2.symm)
        simp [hj, hl₂]
      · simp [hj]

@[simp]
theorem RadialNetwork.genSelMatrix_mul_loadSelMatrix_transpose :
    N.genSelMatrix * N.loadSelMatrixᵀ = 0 := by
  ext g l
  simp only [Matrix.mul_apply, genSelMatrix_apply, Matrix.transpose_apply, loadSelMatrix_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hgj : g.1 = j
  · subst hgj; have hg := g.2; have hl := l.2
    have hne : l.1 ≠ g.1 := fun heq ↦ by rw [heq] at hl; rw [hl] at hg; contradiction
    simp [hne]
  · simp [hgj]

@[simp]
theorem RadialNetwork.loadSelMatrix_mul_genSelMatrix_transpose :
    N.loadSelMatrix * N.genSelMatrixᵀ = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero, genSelMatrix_mul_loadSelMatrix_transpose]

end Matrices

/-! ### 4. LDF-OPF problem specification and original vs reduced formulations -/

/-- Full parameter specification of the LinDistFlow Optimal Power Flow problem on a radial
network `N`, containing positive semidefinite matrices `R, X`, slack voltage `v₀`, voltage limits,
generation costs, generation limits, and slack bus injection limits. -/
@[ext]
structure LinDistFlowOpf {n : ℕ} (N : RadialNetwork n) where
  /-- Resistance-weighted voltage sensitivity matrix `R ∈ ℝ^{n × n}`. -/
  R : Matrix (Fin n) (Fin n) ℝ
  /-- Reactance-weighted voltage sensitivity matrix `X ∈ ℝ^{n × n}`. -/
  X : Matrix (Fin n) (Fin n) ℝ
  /-- Positive semidefiniteness of `R`. -/
  R_posSemidef : R.PosSemidef
  /-- Positive semidefiniteness of `X`. -/
  X_posSemidef : X.PosSemidef
  /-- Fixed squared slack-bus voltage `v₀`. -/
  v0 : ℝ
  /-- Lower squared-voltage limits `v̲`. -/
  vMin : Fin n → ℝ
  /-- Upper squared-voltage limits `v̄`. -/
  vMax : Fin n → ℝ
  /-- Linear real-power generation cost `c_g ∈ ℝ^{n_g}`. -/
  cGen : GenBus N → ℝ
  /-- Linear slack-bus real-power generation cost `c_s`. -/
  cSlack : ℝ
  /-- Generator real-power lower limits `p̲_g`. -/
  pgMin : GenBus N → ℝ
  /-- Generator real-power upper limits `p̄_g`. -/
  pgMax : GenBus N → ℝ
  /-- Generator reactive-power lower limits `q̲_g`. -/
  qgMin : GenBus N → ℝ
  /-- Generator reactive-power upper limits `q̄_g`. -/
  qgMax : GenBus N → ℝ
  /-- Slack real-power lower limit `p̲_s`. -/
  psMin : ℝ
  /-- Slack real-power upper limit `p̄_s`. -/
  psMax : ℝ
  /-- Slack reactive-power lower limit `q̲_s`. -/
  qsMin : ℝ
  /-- Slack reactive-power upper limit `q̄_s`. -/
  qsMax : ℝ

/-- Constructs a `LinDistFlowOpf` whose matrices `R` and `X` are the canonical branch-impedance
matrices `N.canonicalR` and `N.canonicalX`. -/
noncomputable def LinDistFlowOpf.ofBranchImpedances {n : ℕ} (N : RadialNetwork n)
    (v0 : ℝ) (vMin vMax : Fin n → ℝ) (cGen : GenBus N → ℝ) (cSlack : ℝ)
    (pgMin pgMax qgMin qgMax : GenBus N → ℝ) (psMin psMax qsMin qsMax : ℝ) :
    LinDistFlowOpf N where
  R := N.canonicalR
  X := N.canonicalX
  R_posSemidef := N.posSemidef_canonicalR
  X_posSemidef := N.posSemidef_canonicalX
  v0 := v0
  vMin := vMin
  vMax := vMax
  cGen := cGen
  cSlack := cSlack
  pgMin := pgMin
  pgMax := pgMax
  qgMin := qgMin
  qgMax := qgMax
  psMin := psMin
  psMax := psMax
  qsMin := qsMin
  qsMax := qsMax

/-- Decision variables `(p, q, v, p_s, q_s)` of the original LDF-OPF problem. -/
@[ext]
structure OrigDispatch (n : ℕ) where
  /-- Non-slack real power injections `p ∈ ℝ^n`. -/
  p : Fin n → ℝ
  /-- Non-slack reactive power injections `q ∈ ℝ^n`. -/
  q : Fin n → ℝ
  /-- Non-slack squared voltage magnitudes `v ∈ ℝ^n`. -/
  v : Fin n → ℝ
  /-- Slack real power injection `p_s`. -/
  ps : ℝ
  /-- Slack reactive power injection `q_s`. -/
  qs : ℝ

section OriginalOpf

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

/-- Original generation objective `c_gᵀ (A_g p) + c_s p_s`. -/
def LinDistFlowOpf.origObj (d : OrigDispatch n) : ℝ :=
  P.cGen ⬝ᵥ (N.genSelMatrix *ᵥ d.p) + P.cSlack * d.ps

theorem LinDistFlowOpf.origObj_def (d : OrigDispatch n) :
    P.origObj d = P.cGen ⬝ᵥ (N.genSelMatrix *ᵥ d.p) + P.cSlack * d.ps := rfl

/-- Feasibility of `d = (p, q, v, p_s, q_s)` in the original LDF-OPF formulation. -/
def LinDistFlowOpf.OrigFeasible (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (d : OrigDispatch n) : Prop :=
  d.v = (P.R *ᵥ d.p + P.X *ᵥ d.q + fun _ ↦ P.v0) ∧
  (∀ k : Fin n, P.vMin k ≤ d.v k ∧ d.v k ≤ P.vMax k) ∧
  N.loadSelMatrix *ᵥ d.p = loadRealDemand ℓ ∧
  N.loadSelMatrix *ᵥ d.q = loadImagDemand ℓ ∧
  (∀ g : GenBus N, P.pgMin g ≤ (N.genSelMatrix *ᵥ d.p) g ∧
    (N.genSelMatrix *ᵥ d.p) g ≤ P.pgMax g) ∧
  (∀ g : GenBus N, P.qgMin g ≤ (N.genSelMatrix *ᵥ d.q) g ∧
    (N.genSelMatrix *ᵥ d.q) g ≤ P.qgMax g) ∧
  d.ps = -(∑ i : Fin n, d.p i) ∧
  d.qs = -(∑ i : Fin n, d.q i) ∧
  P.psMin ≤ d.ps ∧ d.ps ≤ P.psMax ∧
  P.qsMin ≤ d.qs ∧ d.qs ≤ P.qsMax ∧
  ∀ i : Fin n, ‖WithLp.toLp 2 ((N.flowMatrix *ᵥ d.p) i, (N.flowMatrix *ᵥ d.q) i)‖ ≤ fBar.ofLp i

theorem LinDistFlowOpf.origFeasible_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (d : OrigDispatch n) :
    P.OrigFeasible ℓ fBar d =
      (d.v = (P.R *ᵥ d.p + P.X *ᵥ d.q + fun _ ↦ P.v0) ∧
        (∀ k : Fin n, P.vMin k ≤ d.v k ∧ d.v k ≤ P.vMax k) ∧
        N.loadSelMatrix *ᵥ d.p = loadRealDemand ℓ ∧
        N.loadSelMatrix *ᵥ d.q = loadImagDemand ℓ ∧
        (∀ g : GenBus N, P.pgMin g ≤ (N.genSelMatrix *ᵥ d.p) g ∧
          (N.genSelMatrix *ᵥ d.p) g ≤ P.pgMax g) ∧
        (∀ g : GenBus N, P.qgMin g ≤ (N.genSelMatrix *ᵥ d.q) g ∧
          (N.genSelMatrix *ᵥ d.q) g ≤ P.qgMax g) ∧
        d.ps = -(∑ i : Fin n, d.p i) ∧
        d.qs = -(∑ i : Fin n, d.q i) ∧
        P.psMin ≤ d.ps ∧ d.ps ≤ P.psMax ∧
        P.qsMin ≤ d.qs ∧ d.qs ≤ P.qsMax ∧
        ∀ i : Fin n,
          ‖WithLp.toLp 2 ((N.flowMatrix *ᵥ d.p) i, (N.flowMatrix *ᵥ d.q) i)‖ ≤ fBar.ofLp i) :=
  rfl

/-- Extended-real optimal value of the original LDF-OPF problem. -/
noncomputable def LinDistFlowOpf.origOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) : EReal :=
  sInf ((fun d : OrigDispatch n ↦ (P.origObj d : EReal)) '' {d | P.OrigFeasible ℓ fBar d})

theorem LinDistFlowOpf.origOptVal_def (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.origOptVal ℓ fBar =
      sInf ((fun d : OrigDispatch n ↦ (P.origObj d : EReal)) '' {d | P.OrigFeasible ℓ fBar d}) :=
  rfl

/-- Optimality predicate for a dispatch `d` in the original LDF-OPF problem. -/
def LinDistFlowOpf.IsOrigOptimal (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (d : OrigDispatch n) : Prop :=
  P.OrigFeasible ℓ fBar d ∧ ∀ d', P.OrigFeasible ℓ fBar d' → P.origObj d ≤ P.origObj d'

theorem LinDistFlowOpf.isOrigOptimal_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (d : OrigDispatch n) :
    P.IsOrigOptimal ℓ fBar d =
      (P.OrigFeasible ℓ fBar d ∧ ∀ d', P.OrigFeasible ℓ fBar d' → P.origObj d ≤ P.origObj d') :=
  rfl

@[simp, grind =]
theorem LinDistFlowOpf.isOrigOptimal_iff {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {d : OrigDispatch n} :
    P.IsOrigOptimal ℓ fBar d ↔
      P.OrigFeasible ℓ fBar d ∧ ∀ d', P.OrigFeasible ℓ fBar d' → P.origObj d ≤ P.origObj d' :=
  .rfl

end OriginalOpf

section ReducedOpf

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

/-- Adjusted generator cost vector `c̃_g := c_g - c_s 1` in the reduced LDF-OPF. -/
def LinDistFlowOpf.tildeCg : GenVec N := WithLp.toLp 2 fun g ↦ P.cGen g - P.cSlack

theorem LinDistFlowOpf.tildeCg_def :
    P.tildeCg = WithLp.toLp 2 fun g ↦ P.cGen g - P.cSlack := rfl

@[simp, grind =]
theorem LinDistFlowOpf.tildeCg_apply (g : GenBus N) : P.tildeCg.ofLp g = P.cGen g - P.cSlack := rfl

/-- Linear inequality matrix `M_p` acting on `p_g` in `M_p p_g + M_q q_g ≤ G ℓ + h`. -/
def LinDistFlowOpf.linMp : Matrix (LinConsIdx n) (GenBus N) ℝ :=
  Matrix.of fun row g ↦ match row with
    | .inl k => P.R k g.1
    | .inr (.inl k) => -P.R k g.1
    | .inr (.inr 0) => -1
    | .inr (.inr 1) => 1
    | .inr (.inr 2) => 0
    | .inr (.inr 3) => 0

theorem LinDistFlowOpf.linMp_def :
    P.linMp = Matrix.of fun row g ↦ match row with
      | .inl k => P.R k g.1
      | .inr (.inl k) => -P.R k g.1
      | .inr (.inr 0) => -1
      | .inr (.inr 1) => 1
      | .inr (.inr 2) => 0
      | .inr (.inr 3) => 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMp_inl (k : Fin n) (g : GenBus N) :
    P.linMp (.inl k) g = P.R k g.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMp_inr_inl (k : Fin n) (g : GenBus N) :
    P.linMp (.inr (.inl k)) g = -P.R k g.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMp_inr_inr_zero (g : GenBus N) : P.linMp (.inr (.inr 0)) g = -1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMp_inr_inr_one (g : GenBus N) : P.linMp (.inr (.inr 1)) g = 1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMp_inr_inr_two (g : GenBus N) : P.linMp (.inr (.inr 2)) g = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMp_inr_inr_three (g : GenBus N) : P.linMp (.inr (.inr 3)) g = 0 := rfl

/-- Linear inequality matrix `M_q` acting on `q_g` in `M_p p_g + M_q q_g ≤ G ℓ + h`. -/
def LinDistFlowOpf.linMq : Matrix (LinConsIdx n) (GenBus N) ℝ :=
  Matrix.of fun row g ↦ match row with
    | .inl k => P.X k g.1
    | .inr (.inl k) => -P.X k g.1
    | .inr (.inr 0) => 0
    | .inr (.inr 1) => 0
    | .inr (.inr 2) => -1
    | .inr (.inr 3) => 1

theorem LinDistFlowOpf.linMq_def :
    P.linMq = Matrix.of fun row g ↦ match row with
      | .inl k => P.X k g.1
      | .inr (.inl k) => -P.X k g.1
      | .inr (.inr 0) => 0
      | .inr (.inr 1) => 0
      | .inr (.inr 2) => -1
      | .inr (.inr 3) => 1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMq_inl (k : Fin n) (g : GenBus N) :
    P.linMq (.inl k) g = P.X k g.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMq_inr_inl (k : Fin n) (g : GenBus N) :
    P.linMq (.inr (.inl k)) g = -P.X k g.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMq_inr_inr_zero (g : GenBus N) : P.linMq (.inr (.inr 0)) g = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMq_inr_inr_one (g : GenBus N) : P.linMq (.inr (.inr 1)) g = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMq_inr_inr_two (g : GenBus N) : P.linMq (.inr (.inr 2)) g = -1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linMq_inr_inr_three (g : GenBus N) : P.linMq (.inr (.inr 3)) g = 1 := rfl

/-- Linear inequality demand matrix `G` in `M_p p_g + M_q q_g ≤ G ℓ + h`. -/
def LinDistFlowOpf.linG : Matrix (LinConsIdx n) (LoadBus N ⊕ LoadBus N) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl k, .inl l => -P.R k l.1
    | .inl k, .inr l => -P.X k l.1
    | .inr (.inl k), .inl l => P.R k l.1
    | .inr (.inl k), .inr l => P.X k l.1
    | .inr (.inr 0), .inl _ => 1
    | .inr (.inr 0), .inr _ => 0
    | .inr (.inr 1), .inl _ => -1
    | .inr (.inr 1), .inr _ => 0
    | .inr (.inr 2), .inl _ => 0
    | .inr (.inr 2), .inr _ => 1
    | .inr (.inr 3), .inl _ => 0
    | .inr (.inr 3), .inr _ => -1

theorem LinDistFlowOpf.linG_def :
    P.linG = Matrix.of fun row col ↦ match row, col with
      | .inl k, .inl l => -P.R k l.1
      | .inl k, .inr l => -P.X k l.1
      | .inr (.inl k), .inl l => P.R k l.1
      | .inr (.inl k), .inr l => P.X k l.1
      | .inr (.inr 0), .inl _ => 1
      | .inr (.inr 0), .inr _ => 0
      | .inr (.inr 1), .inl _ => -1
      | .inr (.inr 1), .inr _ => 0
      | .inr (.inr 2), .inl _ => 0
      | .inr (.inr 2), .inr _ => 1
      | .inr (.inr 3), .inl _ => 0
      | .inr (.inr 3), .inr _ => -1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inl_inl (k : Fin n) (l : LoadBus N) :
    P.linG (.inl k) (.inl l) = -P.R k l.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inl_inr (k : Fin n) (l : LoadBus N) :
    P.linG (.inl k) (.inr l) = -P.X k l.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inl_inl (k : Fin n) (l : LoadBus N) :
    P.linG (.inr (.inl k)) (.inl l) = P.R k l.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inl_inr (k : Fin n) (l : LoadBus N) :
    P.linG (.inr (.inl k)) (.inr l) = P.X k l.1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_zero_inl (l : LoadBus N) :
    P.linG (.inr (.inr 0)) (.inl l) = 1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_zero_inr (l : LoadBus N) :
    P.linG (.inr (.inr 0)) (.inr l) = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_one_inl (l : LoadBus N) :
    P.linG (.inr (.inr 1)) (.inl l) = -1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_one_inr (l : LoadBus N) :
    P.linG (.inr (.inr 1)) (.inr l) = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_two_inl (l : LoadBus N) :
    P.linG (.inr (.inr 2)) (.inl l) = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_two_inr (l : LoadBus N) :
    P.linG (.inr (.inr 2)) (.inr l) = 1 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_three_inl (l : LoadBus N) :
    P.linG (.inr (.inr 3)) (.inl l) = 0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linG_inr_inr_three_inr (l : LoadBus N) :
    P.linG (.inr (.inr 3)) (.inr l) = -1 := rfl

/-- Constant right-hand side vector `h` in `M_p p_g + M_q q_g ≤ G ℓ + h`. -/
def LinDistFlowOpf.linH : LinConsIdx n → ℝ
  | .inl k => P.vMax k - P.v0
  | .inr (.inl k) => P.v0 - P.vMin k
  | .inr (.inr 0) => P.psMax
  | .inr (.inr 1) => -P.psMin
  | .inr (.inr 2) => P.qsMax
  | .inr (.inr 3) => -P.qsMin

theorem LinDistFlowOpf.linH_def :
    P.linH = fun row ↦ match row with
      | .inl k => P.vMax k - P.v0
      | .inr (.inl k) => P.v0 - P.vMin k
      | .inr (.inr 0) => P.psMax
      | .inr (.inr 1) => -P.psMin
      | .inr (.inr 2) => P.qsMax
      | .inr (.inr 3) => -P.qsMin := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linH_inl (k : Fin n) : P.linH (.inl k) = P.vMax k - P.v0 := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linH_inr_inl (k : Fin n) : P.linH (.inr (.inl k)) = P.v0 - P.vMin k := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linH_inr_inr_zero : P.linH (.inr (.inr 0)) = P.psMax := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linH_inr_inr_one : P.linH (.inr (.inr 1)) = -P.psMin := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linH_inr_inr_two : P.linH (.inr (.inr 2)) = P.qsMax := rfl

@[simp, grind =]
theorem LinDistFlowOpf.linH_inr_inr_three : P.linH (.inr (.inr 3)) = -P.qsMin := rfl

/-- Generator-flow sensitivity vector `r_i ∈ ℝ^{n_g}` for branch `i`. -/
noncomputable def RadialNetwork.rVec (N : RadialNetwork n) (i : Fin n) : GenVec N :=
  WithLp.toLp 2 fun g ↦ N.flowMatrix i g.1

theorem RadialNetwork.rVec_def (N : RadialNetwork n) (i : Fin n) :
    N.rVec i = WithLp.toLp 2 fun g ↦ N.flowMatrix i g.1 := rfl

@[simp, grind =]
theorem RadialNetwork.rVec_apply (N : RadialNetwork n) (i : Fin n) (g : GenBus N) :
    (N.rVec i).ofLp g = N.flowMatrix i g.1 := rfl

/-- Real-demand flow sensitivity vector `s_i ∈ ℝ^{2 n_l}` for branch `i`. -/
noncomputable def RadialNetwork.sVec (N : RadialNetwork n) (i : Fin n) : LoadDemand N :=
  WithLp.toLp 2 (Sum.elim (fun l ↦ N.flowMatrix i l.1) fun _ ↦ 0)

theorem RadialNetwork.sVec_def (N : RadialNetwork n) (i : Fin n) :
    N.sVec i = WithLp.toLp 2 (Sum.elim (fun l ↦ N.flowMatrix i l.1) fun _ ↦ 0) := rfl

@[simp, grind =]
theorem RadialNetwork.sVec_apply_inl (N : RadialNetwork n) (i : Fin n) (l : LoadBus N) :
    (N.sVec i).ofLp (.inl l) = N.flowMatrix i l.1 := rfl

@[simp, grind =]
theorem RadialNetwork.sVec_apply_inr (N : RadialNetwork n) (i : Fin n) (l : LoadBus N) :
    (N.sVec i).ofLp (.inr l) = 0 := rfl

/-- Reactive-demand flow sensitivity vector `t_i ∈ ℝ^{2 n_l}` for branch `i`. -/
noncomputable def RadialNetwork.tVec (N : RadialNetwork n) (i : Fin n) : LoadDemand N :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) fun l ↦ N.flowMatrix i l.1)

theorem RadialNetwork.tVec_def (N : RadialNetwork n) (i : Fin n) :
    N.tVec i = WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) fun l ↦ N.flowMatrix i l.1) := rfl

@[simp, grind =]
theorem RadialNetwork.tVec_apply_inl (N : RadialNetwork n) (i : Fin n) (l : LoadBus N) :
    (N.tVec i).ofLp (.inl l) = 0 := rfl

@[simp, grind =]
theorem RadialNetwork.tVec_apply_inr (N : RadialNetwork n) (i : Fin n) (l : LoadBus N) :
    (N.tVec i).ofLp (.inr l) = N.flowMatrix i l.1 := rfl

/-- Real branch power flow `y_i = r_iᵀ p_g + s_iᵀ ℓ` on branch `i`. -/
noncomputable def RadialNetwork.branchRealFlow (N : RadialNetwork n) (i : Fin n)
    (pg : GenVec N) (ℓ : LoadDemand N) : ℝ :=
  inner ℝ (N.rVec i) pg + inner ℝ (N.sVec i) ℓ

theorem RadialNetwork.branchRealFlow_def (N : RadialNetwork n) (i : Fin n)
    (pg : GenVec N) (ℓ : LoadDemand N) :
    N.branchRealFlow i pg ℓ = inner ℝ (N.rVec i) pg + inner ℝ (N.sVec i) ℓ := rfl

/-- Reactive branch power flow `z_i = r_iᵀ q_g + t_iᵀ ℓ` on branch `i`. -/
noncomputable def RadialNetwork.branchImagFlow (N : RadialNetwork n) (i : Fin n)
    (qg : GenVec N) (ℓ : LoadDemand N) : ℝ :=
  inner ℝ (N.rVec i) qg + inner ℝ (N.tVec i) ℓ

theorem RadialNetwork.branchImagFlow_def (N : RadialNetwork n) (i : Fin n)
    (qg : GenVec N) (ℓ : LoadDemand N) :
    N.branchImagFlow i qg ℓ = inner ℝ (N.rVec i) qg + inner ℝ (N.tVec i) ℓ := rfl

/-- Two-dimensional branch complex power flow vector `(y_i, z_i)` in `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def RadialNetwork.branchFlowVec (N : RadialNetwork n) (i : Fin n)
    (pg qg : GenVec N) (ℓ : LoadDemand N) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (N.branchRealFlow i pg ℓ, N.branchImagFlow i qg ℓ)

theorem RadialNetwork.branchFlowVec_def (N : RadialNetwork n) (i : Fin n)
    (pg qg : GenVec N) (ℓ : LoadDemand N) :
    N.branchFlowVec i pg qg ℓ =
      WithLp.toLp 2 (N.branchRealFlow i pg ℓ, N.branchImagFlow i qg ℓ) := rfl

@[simp, grind =]
theorem RadialNetwork.branchFlowVec_fst (N : RadialNetwork n) (i : Fin n)
    (pg qg : GenVec N) (ℓ : LoadDemand N) :
    (N.branchFlowVec i pg qg ℓ).fst = N.branchRealFlow i pg ℓ := rfl

@[simp, grind =]
theorem RadialNetwork.branchFlowVec_snd (N : RadialNetwork n) (i : Fin n)
    (pg qg : GenVec N) (ℓ : LoadDemand N) :
    (N.branchFlowVec i pg qg ℓ).snd = N.branchImagFlow i qg ℓ := rfl

/-- Index set `I(f̄)` of branches whose apparent-power limit is binding at `(p_g, q_g)`. -/
noncomputable def RadialNetwork.bindingBranches (N : RadialNetwork n) (pg qg : GenVec N)
    (ℓ : LoadDemand N) (fBar : BranchLimit n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ ‖N.branchFlowVec i pg qg ℓ‖ = fBar.ofLp i)
    (Classical.decPred _) Finset.univ

theorem RadialNetwork.bindingBranches_def (N : RadialNetwork n) (pg qg : GenVec N)
    (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    N.bindingBranches pg qg ℓ fBar =
      @Finset.filter (Fin n) (fun i ↦ ‖N.branchFlowVec i pg qg ℓ‖ = fBar.ofLp i)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem RadialNetwork.mem_bindingBranches_iff (N : RadialNetwork n) {pg qg : GenVec N}
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {i : Fin n} :
    i ∈ N.bindingBranches pg qg ℓ fBar ↔ ‖N.branchFlowVec i pg qg ℓ‖ = fBar.ofLp i := by
  simp [bindingBranches_def]

/-- Number of nonzero entries `n_nz^(j)` in `s_j` (equivalently `t_j`). -/
noncomputable def RadialNetwork.sVecNonzeroCount (N : RadialNetwork n) (j : Fin n) : ℕ :=
  @Finset.card (LoadBus N ⊕ LoadBus N)
    (@Finset.filter (LoadBus N ⊕ LoadBus N) (fun u ↦ (N.sVec j).ofLp u ≠ 0)
      (Classical.decPred _) Finset.univ)

theorem RadialNetwork.sVecNonzeroCount_def (N : RadialNetwork n) (j : Fin n) :
    N.sVecNonzeroCount j =
      @Finset.card (LoadBus N ⊕ LoadBus N)
        (@Finset.filter (LoadBus N ⊕ LoadBus N) (fun u ↦ (N.sVec j).ofLp u ≠ 0)
          (Classical.decPred _) Finset.univ) := rfl

/-- Congestion price variation multiplier `K_I := max_{j ∈ I} √(n_nz^(j)) ‖(s_j, t_j)‖` (and `0`
when `I` is empty). -/
noncomputable def congestionBoundConst {n : ℕ} (N : RadialNetwork n) (I : Finset (Fin n)) : ℝ :=
  if hI : I.Nonempty then
    I.sup' hI fun j ↦ Real.sqrt (N.sVecNonzeroCount j) * ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖
  else 0

theorem congestionBoundConst_def {n : ℕ} (N : RadialNetwork n) (I : Finset (Fin n)) :
    congestionBoundConst N I =
      if hI : I.Nonempty then
        I.sup' hI fun j ↦ Real.sqrt (N.sVecNonzeroCount j) * ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖
      else 0 := rfl

/-- Reduced generation objective `c̃_gᵀ p_g`. -/
noncomputable def LinDistFlowOpf.reducedObj (pg : GenVec N) : ℝ :=
  inner ℝ P.tildeCg pg

theorem LinDistFlowOpf.reducedObj_def (pg : GenVec N) :
    P.reducedObj pg = inner ℝ P.tildeCg pg := rfl

/-- Feasibility of `(p_g, q_g)` in the reduced LDF-OPF problem. -/
noncomputable def LinDistFlowOpf.ReducedFeasible (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) : Prop :=
  (∀ r : LinConsIdx n,
    (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r ≤ (P.linG *ᵥ ℓ.ofLp + P.linH) r) ∧
  (∀ g : GenBus N, P.pgMin g ≤ pg.ofLp g ∧ pg.ofLp g ≤ P.pgMax g ∧
    P.qgMin g ≤ qg.ofLp g ∧ qg.ofLp g ≤ P.qgMax g) ∧
  ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ‖ ≤ fBar.ofLp i

theorem LinDistFlowOpf.reducedFeasible_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) :
    P.ReducedFeasible ℓ fBar pg qg =
      ((∀ r : LinConsIdx n,
          (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r ≤ (P.linG *ᵥ ℓ.ofLp + P.linH) r) ∧
        (∀ g : GenBus N, P.pgMin g ≤ pg.ofLp g ∧ pg.ofLp g ≤ P.pgMax g ∧
          P.qgMin g ≤ qg.ofLp g ∧ qg.ofLp g ≤ P.qgMax g) ∧
        ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ‖ ≤ fBar.ofLp i) := rfl

@[simp, grind =]
theorem LinDistFlowOpf.reducedFeasible_iff {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} :
    P.ReducedFeasible ℓ fBar pg qg ↔
      (∀ r : LinConsIdx n,
          (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r ≤ (P.linG *ᵥ ℓ.ofLp + P.linH) r) ∧
        (∀ g : GenBus N, P.pgMin g ≤ pg.ofLp g ∧ pg.ofLp g ≤ P.pgMax g ∧
          P.qgMin g ≤ qg.ofLp g ∧ qg.ofLp g ≤ P.qgMax g) ∧
        ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ‖ ≤ fBar.ofLp i := .rfl

/-- Extended-real optimal value `J(ℓ, f̄)` of the reduced LDF-OPF problem. -/
noncomputable def LinDistFlowOpf.reducedOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) : EReal :=
  sInf ((fun x : GenVec N × GenVec N ↦ (P.reducedObj x.1 : EReal)) ''
    {x | P.ReducedFeasible ℓ fBar x.1 x.2})

theorem LinDistFlowOpf.reducedOptVal_def (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.reducedOptVal ℓ fBar =
      sInf ((fun x : GenVec N × GenVec N ↦ (P.reducedObj x.1 : EReal)) ''
        {x | P.ReducedFeasible ℓ fBar x.1 x.2}) := rfl

/-- Optimality predicate for `(p_g, q_g)` in the reduced LDF-OPF problem. -/
def LinDistFlowOpf.IsReducedOptimal (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) : Prop :=
  P.ReducedFeasible ℓ fBar pg qg ∧
    ∀ pg' qg', P.ReducedFeasible ℓ fBar pg' qg' → P.reducedObj pg ≤ P.reducedObj pg'

theorem LinDistFlowOpf.isReducedOptimal_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) :
    P.IsReducedOptimal ℓ fBar pg qg =
      (P.ReducedFeasible ℓ fBar pg qg ∧
        ∀ pg' qg', P.ReducedFeasible ℓ fBar pg' qg' → P.reducedObj pg ≤ P.reducedObj pg') := rfl

@[simp, grind =]
theorem LinDistFlowOpf.isReducedOptimal_iff {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} :
    P.IsReducedOptimal ℓ fBar pg qg ↔
      P.ReducedFeasible ℓ fBar pg qg ∧
        ∀ pg' qg', P.ReducedFeasible ℓ fBar pg' qg' → P.reducedObj pg ≤ P.reducedObj pg' := .rfl

/-- Strict primal feasibility (Slater condition) for the reduced LDF-OPF problem. -/
noncomputable def LinDistFlowOpf.ReducedSlater (ℓ : LoadDemand N) (fBar : BranchLimit n) : Prop :=
  ∃ pg qg : GenVec N,
    (∀ r : LinConsIdx n,
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r < (P.linG *ᵥ ℓ.ofLp + P.linH) r) ∧
    (∀ g : GenBus N, P.pgMin g < pg.ofLp g ∧ pg.ofLp g < P.pgMax g ∧
      P.qgMin g < qg.ofLp g ∧ qg.ofLp g < P.qgMax g) ∧
    ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ‖ < fBar.ofLp i

theorem LinDistFlowOpf.reducedSlater_def (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.ReducedSlater ℓ fBar =
      (∃ pg qg : GenVec N,
        (∀ r : LinConsIdx n,
          (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r < (P.linG *ᵥ ℓ.ofLp + P.linH) r) ∧
        (∀ g : GenBus N, P.pgMin g < pg.ofLp g ∧ pg.ofLp g < P.pgMax g ∧
          P.qgMin g < qg.ofLp g ∧ qg.ofLp g < P.qgMax g) ∧
        ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ‖ < fBar.ofLp i) := rfl

end ReducedOpf

/-! ### 5. Dual multipliers, conic dual problem, and Assumption 1 KKT conditions -/

/-- Dual multiplier bundle `Γ = (λ, α_lb, α_ub, β_lb, β_ub, θ, φ, μ)` for the reduced LDF-OPF
dual problem. -/
@[ext]
structure DualMultipliers {n : ℕ} (N : RadialNetwork n) where
  /-- Multipliers `λ` for `M_p p_g + M_q q_g ≤ G ℓ + h`. -/
  lam : LinConsIdx n → ℝ
  /-- Multipliers `α_lb` for `p̲_g ≤ p_g`. -/
  alphaLb : GenBus N → ℝ
  /-- Multipliers `α_ub` for `p_g ≤ p̄_g`. -/
  alphaUb : GenBus N → ℝ
  /-- Multipliers `β_lb` for `q̲_g ≤ q_g`. -/
  betaLb : GenBus N → ℝ
  /-- Multipliers `β_ub` for `q_g ≤ q̄_g`. -/
  betaUb : GenBus N → ℝ
  /-- Real branch-flow dual variables `θ_i`. -/
  theta : Fin n → ℝ
  /-- Reactive branch-flow dual variables `φ_i`. -/
  phi : Fin n → ℝ
  /-- Second-order cone capacity multipliers `μ_i`. -/
  mu : Fin n → ℝ

section DualOpf

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

/-- Dual objective `D(Γ, ℓ, f̄)` of the LDF-OPF dual problem. -/
noncomputable def LinDistFlowOpf.dualObj (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (Γ : DualMultipliers N) : ℝ :=
  -((P.linG *ᵥ ℓ.ofLp + P.linH) ⬝ᵥ Γ.lam) +
    Γ.alphaLb ⬝ᵥ P.pgMin - Γ.alphaUb ⬝ᵥ P.pgMax +
    Γ.betaLb ⬝ᵥ P.qgMin - Γ.betaUb ⬝ᵥ P.qgMax +
    ∑ i : Fin n,
      (-(Γ.theta i * inner ℝ (N.sVec i) ℓ + Γ.phi i * inner ℝ (N.tVec i) ℓ) -
        Γ.mu i * fBar.ofLp i)

theorem LinDistFlowOpf.dualObj_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (Γ : DualMultipliers N) :
    P.dualObj ℓ fBar Γ =
      -((P.linG *ᵥ ℓ.ofLp + P.linH) ⬝ᵥ Γ.lam) +
        Γ.alphaLb ⬝ᵥ P.pgMin - Γ.alphaUb ⬝ᵥ P.pgMax +
        Γ.betaLb ⬝ᵥ P.qgMin - Γ.betaUb ⬝ᵥ P.qgMax +
        ∑ i : Fin n,
          (-(Γ.theta i * inner ℝ (N.sVec i) ℓ + Γ.phi i * inner ℝ (N.tVec i) ℓ) -
            Γ.mu i * fBar.ofLp i) := rfl

/-- Dual feasibility for the conic LDF-OPF dual problem (`M_qᵀ λ + β_ub - β_lb - ∑ φ_i r_i = 0`,
correcting the `t_i` vs `r_i` mismatch in the reactive stationarity equation). -/
noncomputable def LinDistFlowOpf.DualFeasible (Γ : DualMultipliers N) : Prop :=
  P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
      (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0 ∧
  P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
      (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp) = 0 ∧
  (∀ i : Fin n, ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖ ≤ Γ.mu i) ∧
  (∀ r : LinConsIdx n, 0 ≤ Γ.lam r) ∧
  (∀ g : GenBus N, 0 ≤ Γ.alphaLb g ∧ 0 ≤ Γ.alphaUb g ∧ 0 ≤ Γ.betaLb g ∧ 0 ≤ Γ.betaUb g) ∧
  (∀ i : Fin n, 0 ≤ Γ.mu i)

theorem LinDistFlowOpf.dualFeasible_def (Γ : DualMultipliers N) :
    P.DualFeasible Γ =
      (P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
          (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0 ∧
        P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
          (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp) = 0 ∧
        (∀ i : Fin n, ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖ ≤ Γ.mu i) ∧
        (∀ r : LinConsIdx n, 0 ≤ Γ.lam r) ∧
        (∀ g : GenBus N, 0 ≤ Γ.alphaLb g ∧ 0 ≤ Γ.alphaUb g ∧ 0 ≤ Γ.betaLb g ∧ 0 ≤ Γ.betaUb g) ∧
        (∀ i : Fin n, 0 ≤ Γ.mu i)) := rfl

@[simp, grind =]
theorem LinDistFlowOpf.dualFeasible_iff {Γ : DualMultipliers N} :
    P.DualFeasible Γ ↔
      P.tildeCg.ofLp + P.linMpᵀ *ᵥ Γ.lam + Γ.alphaUb - Γ.alphaLb -
          (∑ i : Fin n, Γ.theta i • (N.rVec i).ofLp) = 0 ∧
        P.linMqᵀ *ᵥ Γ.lam + Γ.betaUb - Γ.betaLb -
          (∑ i : Fin n, Γ.phi i • (N.rVec i).ofLp) = 0 ∧
        (∀ i : Fin n, ‖WithLp.toLp 2 (Γ.theta i, Γ.phi i)‖ ≤ Γ.mu i) ∧
        (∀ r : LinConsIdx n, 0 ≤ Γ.lam r) ∧
        (∀ g : GenBus N, 0 ≤ Γ.alphaLb g ∧ 0 ≤ Γ.alphaUb g ∧ 0 ≤ Γ.betaLb g ∧ 0 ≤ Γ.betaUb g) ∧
        (∀ i : Fin n, 0 ≤ Γ.mu i) := .rfl

/-- Extended-real optimal value of the LDF-OPF dual problem. -/
noncomputable def LinDistFlowOpf.dualOptVal (ℓ : LoadDemand N) (fBar : BranchLimit n) : EReal :=
  sSup ((fun Γ : DualMultipliers N ↦ (P.dualObj ℓ fBar Γ : EReal)) '' {Γ | P.DualFeasible Γ})

theorem LinDistFlowOpf.dualOptVal_def (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.dualOptVal ℓ fBar =
      sSup ((fun Γ : DualMultipliers N ↦ (P.dualObj ℓ fBar Γ : EReal)) '' {Γ | P.DualFeasible Γ}) :=
  rfl

/-- Dual optimality predicate for `Γ`. -/
def LinDistFlowOpf.IsDualOptimal (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (Γ : DualMultipliers N) : Prop :=
  P.DualFeasible Γ ∧ ∀ Γ', P.DualFeasible Γ' → P.dualObj ℓ fBar Γ' ≤ P.dualObj ℓ fBar Γ

theorem LinDistFlowOpf.isDualOptimal_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (Γ : DualMultipliers N) :
    P.IsDualOptimal ℓ fBar Γ =
      (P.DualFeasible Γ ∧ ∀ Γ', P.DualFeasible Γ' → P.dualObj ℓ fBar Γ' ≤ P.dualObj ℓ fBar Γ) :=
  rfl

@[simp, grind =]
theorem LinDistFlowOpf.isDualOptimal_iff {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {Γ : DualMultipliers N} :
    P.IsDualOptimal ℓ fBar Γ ↔
      P.DualFeasible Γ ∧ ∀ Γ', P.DualFeasible Γ' → P.dualObj ℓ fBar Γ' ≤ P.dualObj ℓ fBar Γ :=
  .rfl

/-- KKT optimality conditions for the reduced LDF-OPF problem at `(ℓ, fBar)`: primal optimality
of `(p_g, q_g)`, dual optimality of `Γ` (yielding Lagrangian stationarity and primal/dual
feasibility), and linear complementary slackness. -/
def LinDistFlowOpf.IsAssumption1Kkt (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) (Γ : DualMultipliers N) : Prop :=
  P.IsReducedOptimal ℓ fBar pg qg ∧
  P.IsDualOptimal ℓ fBar Γ ∧
  Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH)) = 0 ∧
  Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp) = 0 ∧
  Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax) = 0 ∧
  Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp) = 0 ∧
  Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax) = 0

theorem LinDistFlowOpf.isAssumption1Kkt_def (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (pg qg : GenVec N) (Γ : DualMultipliers N) :
    P.IsAssumption1Kkt ℓ fBar pg qg Γ =
      (P.IsReducedOptimal ℓ fBar pg qg ∧
        P.IsDualOptimal ℓ fBar Γ ∧
        Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH)) = 0 ∧
        Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp) = 0 ∧
        Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax) = 0 ∧
        Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp) = 0 ∧
        Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax) = 0) := rfl

@[simp, grind =]
theorem LinDistFlowOpf.isAssumption1Kkt_iff {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N} :
    P.IsAssumption1Kkt ℓ fBar pg qg Γ ↔
      P.IsReducedOptimal ℓ fBar pg qg ∧
        P.IsDualOptimal ℓ fBar Γ ∧
        Γ.lam ⬝ᵥ (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp - (P.linG *ᵥ ℓ.ofLp + P.linH)) = 0 ∧
        Γ.alphaLb ⬝ᵥ (P.pgMin - pg.ofLp) = 0 ∧
        Γ.alphaUb ⬝ᵥ (pg.ofLp - P.pgMax) = 0 ∧
        Γ.betaLb ⬝ᵥ (P.qgMin - qg.ofLp) = 0 ∧
        Γ.betaUb ⬝ᵥ (qg.ofLp - P.qgMax) = 0 := .rfl

/-- The congested marginal load-demand cost vector
`-Gᵀ λ - ∑ i ∈ I, (θ_i s_i + φ_i t_i)` in `LoadDemand N`. -/
noncomputable def LinDistFlowOpf.congestedLoadCost (I : Finset (Fin n))
    (Γ : DualMultipliers N) : LoadDemand N :=
  WithLp.toLp 2 (-(P.linGᵀ *ᵥ Γ.lam)) -
    ∑ i ∈ I, (Γ.theta i • N.sVec i + Γ.phi i • N.tVec i)

theorem LinDistFlowOpf.congestedLoadCost_def (I : Finset (Fin n)) (Γ : DualMultipliers N) :
    P.congestedLoadCost I Γ =
      WithLp.toLp 2 (-(P.linGᵀ *ᵥ Γ.lam)) -
        ∑ i ∈ I, (Γ.theta i • N.sVec i + Γ.phi i • N.tVec i) := rfl

@[simp, grind =]
theorem LinDistFlowOpf.congestedLoadCost_apply (I : Finset (Fin n)) (Γ : DualMultipliers N)
    (u : LoadBus N ⊕ LoadBus N) :
    (P.congestedLoadCost I Γ).ofLp u =
      -(P.linGᵀ *ᵥ Γ.lam) u -
        ∑ i ∈ I, (Γ.theta i * (N.sVec i).ofLp u + Γ.phi i * (N.tVec i).ofLp u) := by
  simp [congestedLoadCost_def]

end DualOpf

/-! ### 6. Illustrative 4-bus MATPOWER `case4ba` instantiation -/

/-- Directed radial tree graph for the illustrative 4-bus `case4ba` network:
`0 → 2`, `2 → 1`, and `0 → 3`. -/
def case4baDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 3)

lemma case4baDigraph_def :
    case4baDigraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 3)⟩ := rfl

@[simp, grind =]
theorem case4baDigraph_adj (u v : Fin 4) :
    case4baDigraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 3) := .rfl

private theorem isOriented_case4ba : case4baDigraph.IsOriented := by
  intro u v huv hvu
  fin_cases u <;> fin_cases v <;> simp_all

/-- `case4baDigraph` is a rooted tree. -/
theorem isRootedTree_case4ba : case4baDigraph.IsRootedTree := by
  refine ⟨⟨isOriented_case4ba, ?_⟩, fun v u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · have hconn : case4baDigraph.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
      have h0 : ∀ x : Fin 4, case4baDigraph.toSimpleGraphInclusive.Reachable 0 x := by
        intro x
        have h02 : case4baDigraph.toSimpleGraphInclusive.Adj 0 2 := by
          simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        have h21 : case4baDigraph.toSimpleGraphInclusive.Adj 2 1 := by
          simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        have h03 : case4baDigraph.toSimpleGraphInclusive.Adj 0 3 := by
          simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        fin_cases x
        · exact SimpleGraph.Reachable.refl 0
        · exact h02.reachable.trans h21.reachable
        · exact h02.reachable
        · exact h03.reachable
      exact (h0 u).symm.trans (h0 v)⟩
    have hcard : Nat.card case4baDigraph.toSimpleGraphInclusive.edgeSet + 1 =
        Nat.card (Fin 4) := by
      classical
      have hor : case4baDigraph.IsOrientationOf case4baDigraph.toSimpleGraphInclusive :=
        ⟨isOriented_case4ba, rfl⟩
      have harc : case4baDigraph.arcCount = 3 := by
        rw [Digraph.arcCount_eq_card_filter]
        have hset :
            Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ case4baDigraph.Adj p.1 p.2) =
              {((0 : Fin 4), (2 : Fin 4)), ((2 : Fin 4), (1 : Fin 4)),
                ((0 : Fin 4), (3 : Fin 4))} := by
          ext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp
        rw [hset]
        decide
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        ← hor.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]
    exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  · simp only [Digraph.mem_inNeighborSet_iff] at hu₁ hu₂
    fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all

/-- Instantiation of `RadialNetwork` on the 4-bus `case4ba` system (`0`: slack, `1`: generator,
`2, 3`: loads, branch impedance `0.003 + j 0.006`). -/
noncomputable def case4baNetwork : RadialNetwork 3 where
  digraph := case4baDigraph
  isRootedTree := isRootedTree_case4ba
  slack_isSource u hu := by fin_cases u <;> simp_all
  isGen i := i == 0
  resistance _ := 3 / 1000
  reactance _ := 6 / 1000
  resistance_nonneg _ := by norm_num
  reactance_nonneg _ := by norm_num

theorem case4baNetwork_def :
    case4baNetwork =
      { digraph := case4baDigraph
        isRootedTree := isRootedTree_case4ba
        slack_isSource := fun u hu ↦ by fin_cases u <;> simp_all
        isGen := fun i ↦ i == 0
        resistance := fun _ ↦ 3 / 1000
        reactance := fun _ ↦ 6 / 1000
        resistance_nonneg := fun _ ↦ by norm_num
        reactance_nonneg := fun _ ↦ by norm_num } := rfl

@[simp, grind =]
theorem case4baNetwork_isGen (i : Fin 3) : case4baNetwork.isGen i = (i == 0) := rfl

@[simp, grind =]
theorem case4baNetwork_resistance (i : Fin 3) : case4baNetwork.resistance i = 3 / 1000 := rfl

@[simp, grind =]
theorem case4baNetwork_reactance (i : Fin 3) : case4baNetwork.reactance i = 6 / 1000 := rfl

/-- Instantiation of `LinDistFlowOpf` on `case4baNetwork` using `canonicalR`, `canonicalX`,
`v₀ = 1.05`, `v₁ = 1.05`, `v₂, v₃ ∈ [0.95, 1.05]`, and `p_s ≤ 1`. -/
noncomputable def case4baOpf : LinDistFlowOpf case4baNetwork :=
  LinDistFlowOpf.ofBranchImpedances case4baNetwork
    (21 / 20)
    (fun k ↦ if k = 0 then 21 / 20 else 19 / 20)
    (fun _ ↦ 21 / 20)
    (fun _ ↦ 0)
    1
    (fun _ ↦ -10)
    (fun _ ↦ 10)
    (fun _ ↦ -10)
    (fun _ ↦ 10)
    (-10) 1 (-10) 10

/-- Zero-injection dispatch witness instantiating `OrigDispatch 3`. -/
noncomputable def case4baZeroDispatch : OrigDispatch 3 where
  p := 0
  q := 0
  v := fun _ ↦ 21 / 20
  ps := 0
  qs := 0

/-- Zero multiplier witness instantiating `DualMultipliers case4baNetwork`. -/
def case4baZeroDual : DualMultipliers case4baNetwork where
  lam := 0
  alphaLb := 0
  alphaUb := 0
  betaLb := 0
  betaUb := 0
  theta := 0
  phi := 0
  mu := 0

end Papers.arxiv_2305_00400
