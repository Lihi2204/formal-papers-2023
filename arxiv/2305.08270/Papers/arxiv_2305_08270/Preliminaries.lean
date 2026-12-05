module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannes Gernandt, Friedrich Philipp, Till Preuster, Manuel Schaller, "On the equivalence of
geometric and descriptor representations of linear port-Hamiltonian systems", arXiv:2305.08270
(v1), https://arxiv.org/abs/2305.08270. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Submodule.AdjointRelation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries from Multi-Valued Linear Algebra

This module formalizes Section 2 of Gernandt, Philipp, Preuster, and
Schaller, *On the equivalence of geometric and descriptor representations of linear
port-Hamiltonian systems* (`arXiv:2305.08270v1`), connecting the Hilbert-space linear relation
theory of `PaperLib.LinearAlgebra.Submodule.AdjointRelation` to matrix representations over
`EuclideanSpace 𝕜 (Fin n)` (`𝕜 = ℝ` or `ℂ`). All declarations live in
`Papers.arxiv_2305_08270`.

## Main declarations

- `Papers.arxiv_2305_08270.inner_eq_star_dotProduct_left`,
  `Papers.arxiv_2305_08270.mem_relAdj_euclidean_iff`: bridge between
  `⟪y, x⟫_𝕜 = star y.ofLp ⬝ᵥ x.ofLp` (complementing `EuclideanSpace.inner_eq_star_dotProduct`)
  and `e^* f' = f^* e'`.
- `Papers.arxiv_2305_08270.euclidGraph`, `Papers.arxiv_2305_08270.euclidInvGraph`,
  `Papers.arxiv_2305_08270.relAdj_euclidGraph`,
  `Papers.arxiv_2305_08270.relAdj_euclidInvGraph`: operator graphs $\mathrm{gr}\,A$ and
  inverse graphs $\mathrm{gr}^{-1} A$ on `EuclideanSpace 𝕜 (Fin n)`.
- `Papers.arxiv_2305_08270.isMaximalResistiveRelation_euclidean_iff`,
  `Papers.arxiv_2305_08270.isMaximalMonotoneRelation_euclidean_iff`,
  `Papers.arxiv_2305_08270.isLagrangeRelation_euclidean_iff`,
  `Papers.arxiv_2305_08270.isDiracRelation_euclidean_iff`,
  `Papers.arxiv_2305_08270.isLagrangeRelation_of_isMaximalResistiveRelation`,
  `Papers.arxiv_2305_08270.exists_isMaximalResistiveRelation_of_isResistive`,
  `Papers.arxiv_2305_08270.exists_isMaximalMonotoneRelation_of_isMonotone`: dimension-$n$
  characterizations and maximal extensions of subspace structures in $\mathbb{K}^n \times
  \mathbb{K}^n$.
- `Papers.arxiv_2305_08270.stackRows`, `Papers.arxiv_2305_08270.stackCols`,
  `Papers.arxiv_2305_08270.kerRelation`, `Papers.arxiv_2305_08270.rangeRelation`,
  `Papers.arxiv_2305_08270.finrank_rangeRelation`,
  `Papers.arxiv_2305_08270.finrank_kerRelation`,
  `Papers.arxiv_2305_08270.exists_kerRelation_and_rangeRelation`: block stacking and simultaneous
  kernel/range representations $\ker [K, L] = \mathrm{ran}\begin{bmatrix} F \\ G \end{bmatrix}$.
- `Papers.arxiv_2305_08270.not_isUnit_iff_relKer_kerRelation_ne_bot`,
  `Papers.arxiv_2305_08270.not_isUnit_iff_relIndet_rangeRelation_ne_bot`: Dirac and Lagrange
  algebraic constraints.
- `Papers.arxiv_2305_08270.isLagrangeRelation_rangeRelation_iff`,
  `Papers.arxiv_2305_08270.isDiracRelation_rangeRelation_iff`,
  `Papers.arxiv_2305_08270.isMonotoneRelation_rangeRelation_iff`,
  `Papers.arxiv_2305_08270.isMaximalMonotoneRelation_rangeRelation_iff`,
  `Papers.arxiv_2305_08270.isResistiveRelation_rangeRelation_iff`,
  `Papers.arxiv_2305_08270.isMaximalResistiveRelation_rangeRelation_iff`,
  `Papers.arxiv_2305_08270.relAdj_kerRelation`,
  `Papers.arxiv_2305_08270.isLagrangeRelation_kerRelation_iff`,
  `Papers.arxiv_2305_08270.isDiracRelation_kerRelation_iff`,
  `Papers.arxiv_2305_08270.isMaximalMonotoneRelation_kerRelation_iff`,
  `Papers.arxiv_2305_08270.isMaximalResistiveRelation_kerRelation_iff`,
  `Papers.arxiv_2305_08270.not_isLagrangeRelation_kerRelation_zero`,
  `Papers.arxiv_2305_08270.exists_fullRowRank_kerRelation_counterexample`: range and kernel
  characterizations and rank sharpness witnesses.
- `Papers.arxiv_2305_08270.extendedRelation`,
  `Papers.arxiv_2305_08270.exists_extendedRelation_of_isDirac`,
  `Papers.arxiv_2305_08270.exists_extendedRelation_of_isLagrange`,
  `Papers.arxiv_2305_08270.exists_extendedRelation_of_isMaximalResistive`,
  `Papers.arxiv_2305_08270.exists_extendedRelation_of_isMaximalMonotone`,
  `Papers.arxiv_2305_08270.extendedRelation_coords_unique`,
  `Papers.arxiv_2305_08270.pinv_mul_self_of_ker_toEuclideanLin_eq_bot`,
  `Papers.arxiv_2305_08270.existsUnique_lam_of_mem_extendedRelation`,
  `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isDirac`,
  `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isLagrange`,
  `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isMaximalResistive`,
  `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isMaximalMonotone`: extended multiplier
  representations.

## Source correspondence

* `GPPS23_arxiv.tex`, Section 2 (`\label{sec:prelim}`,
  lines 253–370):
  - Definition 1 (`\label{d: dirac_subsp}`, lines 255–276):
    `Papers.arxiv_2305_08270.inner_eq_star_dotProduct_left`,
    `Papers.arxiv_2305_08270.mem_relAdj_euclidean_iff`,
    `Papers.arxiv_2305_08270.euclidGraph`, `Papers.arxiv_2305_08270.euclidInvGraph`,
    `Papers.arxiv_2305_08270.relAdj_euclidGraph`,
    `Papers.arxiv_2305_08270.relAdj_euclidInvGraph`, `Submodule.relKer`, `Submodule.relDom`,
    `Submodule.relIndet`, `Submodule.relRange`, `Submodule.relInv`, `Submodule.relAdj`,
    `Submodule.relSmul`.
  - Definition 2, Remark 3, & Remark 4 (lines 280–307):
    `Papers.arxiv_2305_08270.isMaximalResistiveRelation_euclidean_iff`,
    `Papers.arxiv_2305_08270.isMaximalMonotoneRelation_euclidean_iff`,
    `Papers.arxiv_2305_08270.isLagrangeRelation_euclidean_iff`,
    `Papers.arxiv_2305_08270.isDiracRelation_euclidean_iff`,
    `Papers.arxiv_2305_08270.isLagrangeRelation_of_isMaximalResistiveRelation`,
    `Papers.arxiv_2305_08270.exists_isMaximalResistiveRelation_of_isResistive`,
    `Papers.arxiv_2305_08270.exists_isMaximalMonotoneRelation_of_isMonotone`.
  - Proposition 5 (`\label{eq:ker_ran}`, lines 310–318) & algebraic constraints (line 319):
    `Papers.arxiv_2305_08270.kerRelation`, `Papers.arxiv_2305_08270.rangeRelation`,
    `Papers.arxiv_2305_08270.exists_kerRelation_and_rangeRelation`,
    `Papers.arxiv_2305_08270.not_isUnit_iff_relKer_kerRelation_ne_bot`,
    `Papers.arxiv_2305_08270.not_isUnit_iff_relIndet_rangeRelation_ne_bot`.
  - Proposition 6 (`\label{prop:ran_properties}`, lines 323–332) & Remark 7 (lines 334–343):
    `Papers.arxiv_2305_08270.isLagrangeRelation_rangeRelation_iff`,
    `Papers.arxiv_2305_08270.isDiracRelation_rangeRelation_iff`,
    `Papers.arxiv_2305_08270.isMonotoneRelation_rangeRelation_iff`,
    `Papers.arxiv_2305_08270.isMaximalMonotoneRelation_rangeRelation_iff`,
    `Papers.arxiv_2305_08270.isResistiveRelation_rangeRelation_iff`,
    `Papers.arxiv_2305_08270.isMaximalResistiveRelation_rangeRelation_iff`,
    `Papers.arxiv_2305_08270.relAdj_kerRelation`,
    `Papers.arxiv_2305_08270.isLagrangeRelation_kerRelation_iff`,
    `Papers.arxiv_2305_08270.isDiracRelation_kerRelation_iff`,
    `Papers.arxiv_2305_08270.isMaximalMonotoneRelation_kerRelation_iff`,
    `Papers.arxiv_2305_08270.isMaximalResistiveRelation_kerRelation_iff`,
    `Papers.arxiv_2305_08270.not_isLagrangeRelation_kerRelation_zero`,
    `Papers.arxiv_2305_08270.exists_fullRowRank_kerRelation_counterexample`.
  - Proposition 8 (`\label{p:extended}`, lines 348–358) &
    Remark 9 (lines 361–369): `Papers.arxiv_2305_08270.extendedRelation`,
    `Papers.arxiv_2305_08270.exists_extendedRelation_of_isDirac`,
    `Papers.arxiv_2305_08270.exists_extendedRelation_of_isLagrange`,
    `Papers.arxiv_2305_08270.exists_extendedRelation_of_isMaximalResistive`,
    `Papers.arxiv_2305_08270.exists_extendedRelation_of_isMaximalMonotone`,
    `Papers.arxiv_2305_08270.extendedRelation_coords_unique`,
    `Papers.arxiv_2305_08270.pinv_mul_self_of_ker_toEuclideanLin_eq_bot`,
    `Papers.arxiv_2305_08270.existsUnique_lam_of_mem_extendedRelation`,
    `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isDirac`,
    `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isLagrange`,
    `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isMaximalResistive`,
    `Papers.arxiv_2305_08270.exists_inv_extendedRelation_of_isMaximalMonotone`.

## Formalization notes

In Remark 7 (`arXiv:2305.08270v1`, line 342), applying Proposition 6 to
$\mathcal{M}^* = \mathrm{ran}\begin{bmatrix} L^* \\ -K^* \end{bmatrix}$ for
$\mathcal{M} = \ker [K, L]$ also carries the rank condition
$\mathrm{rank}[K, L] = \mathrm{rank}\begin{bmatrix} L^* \\ -K^* \end{bmatrix} = n$ (equivalently
$\dim \ker [K, L] = n$). Without this rank hypothesis, $K = L = 0$ satisfies $K L^* = L K^*$
while $\ker [0, 0] = \mathbb{K}^{2n}$ is not a Lagrange structure for $n \ge 1$
(`Papers.arxiv_2305_08270.not_isLagrangeRelation_kerRelation_zero`), and even when $[K, L] \in
\mathbb{K}^{(2n - d) \times 2n}$ has full row rank $2n - d$ (e.g., $d = n + 1$, row count
$2n - d = n - 1$, $K = [I_{n-1}, 0]$, $L = 0$), all four matrix conditions of Remark 7 hold while
$\ker [K, L]$ fails to be Lagrange, Dirac, maximal monotone, or maximal resistive
(`Papers.arxiv_2305_08270.exists_fullRowRank_kerRelation_counterexample`).
-/

public section

namespace Papers.arxiv_2305_08270

open scoped ComplexOrder InnerProductSpace Matrix

/-- On `EuclideanSpace 𝕜 (Fin n)`, `⟪y, x⟫_𝕜 = star y.ofLp ⬝ᵥ x.ofLp`, matching
$\langle x, y \rangle := y^* x$. -/
theorem inner_eq_star_dotProduct_left {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x y : EuclideanSpace 𝕜 (Fin n)) : ⟪y, x⟫_𝕜 = star y.ofLp ⬝ᵥ x.ofLp :=
  (EuclideanSpace.inner_eq_star_dotProduct y x).trans (dotProduct_comm _ _)

section EuclideanAdjoint

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- Coordinate-wise characterization of `A.relAdj` on Euclidean spaces: `(e', f') ∈ A.relAdj` iff
`star e.ofLp ⬝ᵥ f'.ofLp = star f.ofLp ⬝ᵥ e'.ofLp` for all `(e, f) ∈ A`. -/
theorem mem_relAdj_euclidean_iff
    {A : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m))}
    {e' : EuclideanSpace 𝕜 (Fin m)} {f' : EuclideanSpace 𝕜 (Fin n)} :
    (e', f') ∈ A.relAdj ↔ ∀ (e : EuclideanSpace 𝕜 (Fin n)) (f : EuclideanSpace 𝕜 (Fin m)),
      (e, f) ∈ A → star e.ofLp ⬝ᵥ f'.ofLp = star f.ofLp ⬝ᵥ e'.ofLp := by
  rw [Submodule.mem_relAdj_iff_forall]
  refine forall₂_congr fun e f ↦ imp_congr_right fun _ ↦ ?_
  rw [← (starRingEnd 𝕜).injective.eq_iff, inner_conj_symm e f', inner_conj_symm f e',
    inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]

end EuclideanAdjoint

section EuclideanStructures

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- On `EuclideanSpace 𝕜 (Fin n)`, `R` is maximal resistive iff resistive of dimension `n`. -/
theorem isMaximalResistiveRelation_euclidean_iff
    {R : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))} :
    R.IsMaximalResistiveRelation ↔ R.IsResistiveRelation ∧ Module.finrank 𝕜 R = n := by
  rw [Submodule.isMaximalResistiveRelation_iff_finrank, finrank_euclideanSpace_fin]

/-- On `EuclideanSpace 𝕜 (Fin n)`, `M` is maximal monotone iff monotone of dimension `n`. -/
theorem isMaximalMonotoneRelation_euclidean_iff
    {M : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))} :
    M.IsMaximalMonotoneRelation ↔ M.IsMonotoneRelation ∧ Module.finrank 𝕜 M = n := by
  rw [Submodule.isMaximalMonotoneRelation_iff_finrank, finrank_euclideanSpace_fin]

/-- On `EuclideanSpace 𝕜 (Fin n)`, `L` is Lagrange iff `L ≤ L.relAdj` and `finrank 𝕜 L = n`. -/
theorem isLagrangeRelation_euclidean_iff
    {L : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))} :
    L.IsLagrangeRelation ↔ L ≤ L.relAdj ∧ Module.finrank 𝕜 L = n := by
  rw [Submodule.isLagrangeRelation_iff_le_and_finrank, finrank_euclideanSpace_fin]

/-- On `EuclideanSpace 𝕜 (Fin n)`, `D` is Dirac iff `D ≤ D.relAdj.relNeg` and
`finrank 𝕜 D = n`. -/
theorem isDiracRelation_euclidean_iff
    {D : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))} :
    D.IsDiracRelation ↔ D ≤ D.relAdj.relNeg ∧ Module.finrank 𝕜 D = n := by
  rw [Submodule.isDiracRelation_iff_le_and_finrank, finrank_euclideanSpace_fin]

/-- Every maximal resistive structure on `EuclideanSpace 𝕜 (Fin n)` is a Lagrange structure
(Remark 3(b)). -/
theorem isLagrangeRelation_of_isMaximalResistiveRelation
    {R : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    (hR : R.IsMaximalResistiveRelation) : R.IsLagrangeRelation :=
  hR.isLagrangeRelation

/-- Every resistive structure on `EuclideanSpace 𝕜 (Fin n)` admits a maximal resistive extension
(Remark 4). -/
theorem exists_isMaximalResistiveRelation_of_isResistive
    {R : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    (hR : R.IsResistiveRelation) :
    ∃ R', R ≤ R' ∧ R'.IsMaximalResistiveRelation :=
  hR.exists_isMaximalResistiveRelation

/-- Every monotone structure on `EuclideanSpace 𝕜 (Fin n)` admits a maximal monotone extension
(Remark 4). -/
theorem exists_isMaximalMonotoneRelation_of_isMonotone
    {M : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    (hM : M.IsMonotoneRelation) :
    ∃ M', M ≤ M' ∧ M'.IsMaximalMonotoneRelation :=
  hM.exists_isMaximalMonotoneRelation

end EuclideanStructures

section EuclidGraph

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- The Euclidean operator graph $\mathrm{gr}\,A = \{(x, A x) : x \in \mathbb{K}^n\}$. -/
noncomputable def euclidGraph (A : Matrix (Fin m) (Fin n) 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)) :=
  (Matrix.toEuclideanLin A).graph
theorem euclidGraph_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    euclidGraph A = (Matrix.toEuclideanLin A).graph := by rfl
@[simp, grind =] theorem mem_euclidGraph {A : Matrix (Fin m) (Fin n) 𝕜}
    {p : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)} :
    p ∈ euclidGraph A ↔ Matrix.toEuclideanLin A p.1 = p.2 := by
  rw [euclidGraph_def, LinearMap.mem_graph_iff, eq_comm]

/-- The relational inverse graph $\mathrm{gr}^{-1} A = \{(A x, x) : x \in \mathbb{K}^n\}$. -/
noncomputable def euclidInvGraph (A : Matrix (Fin m) (Fin n) 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m) × EuclideanSpace 𝕜 (Fin n)) :=
  (euclidGraph A).relInv
theorem euclidInvGraph_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    euclidInvGraph A = (euclidGraph A).relInv := by rfl
@[simp, grind =] theorem mem_euclidInvGraph {A : Matrix (Fin m) (Fin n) 𝕜}
    {p : EuclideanSpace 𝕜 (Fin m) × EuclideanSpace 𝕜 (Fin n)} :
    p ∈ euclidInvGraph A ↔ Matrix.toEuclideanLin A p.2 = p.1 := by
  rw [euclidInvGraph_def, Submodule.mem_relInv, mem_euclidGraph]
@[simp] theorem relInv_euclidGraph (A : Matrix (Fin m) (Fin n) 𝕜) :
    (euclidGraph A).relInv = euclidInvGraph A := by rfl
@[simp] theorem relInv_euclidInvGraph (A : Matrix (Fin m) (Fin n) 𝕜) :
    (euclidInvGraph A).relInv = euclidGraph A := Submodule.relInv_relInv _

/-- The Hilbert adjoint of $\mathrm{gr}\,A$ is $\mathrm{gr}\,A^*$. -/
@[simp, grind =] theorem relAdj_euclidGraph (A : Matrix (Fin m) (Fin n) 𝕜) :
    (euclidGraph A).relAdj = euclidGraph Aᴴ := by
  rw [euclidGraph_def, Submodule.relAdj_graph, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← euclidGraph_def]

/-- The Hilbert adjoint of $\mathrm{gr}^{-1} A$ is $\mathrm{gr}^{-1} A^*$. -/
@[simp, grind =] theorem relAdj_euclidInvGraph (A : Matrix (Fin m) (Fin n) 𝕜) :
    (euclidInvGraph A).relAdj = euclidInvGraph Aᴴ := by
  rw [euclidInvGraph_def, Submodule.relAdj_relInv, relAdj_euclidGraph, ← euclidInvGraph_def]

end EuclidGraph

section Stacking

variable {𝕜 : Type*} {p n m d : ℕ}

/-- Vertical block matrix $\begin{bmatrix} P \\ S \end{bmatrix} \in \mathbb{K}^{(n+m) \times d}$. -/
def stackRows (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    Matrix (Fin (n + m)) (Fin d) 𝕜 :=
  Matrix.of (fun i j ↦ Fin.addCases (fun i₁ ↦ P i₁ j) (fun i₂ ↦ S i₂ j) i)
theorem stackRows_def (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    stackRows P S =
      Matrix.of (fun i j ↦ Fin.addCases (fun i₁ ↦ P i₁ j) (fun i₂ ↦ S i₂ j) i) := by rfl
@[simp, grind =] theorem stackRows_apply (P : Matrix (Fin n) (Fin d) 𝕜)
    (S : Matrix (Fin m) (Fin d) 𝕜) (i : Fin (n + m)) (j : Fin d) :
    stackRows P S i j = Fin.addCases (fun i₁ ↦ P i₁ j) (fun i₂ ↦ S i₂ j) i := by rfl
theorem stackRows_castAdd (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜)
    (i₁ : Fin n) (j : Fin d) : stackRows P S (Fin.castAdd m i₁) j = P i₁ j := by simp
theorem stackRows_natAdd (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜)
    (i₂ : Fin m) (j : Fin d) : stackRows P S (Fin.natAdd n i₂) j = S i₂ j := by simp

/-- Horizontal block matrix $[K, L] \in \mathbb{K}^{p \times (n+m)}$. -/
def stackCols (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    Matrix (Fin p) (Fin (n + m)) 𝕜 :=
  Matrix.of (fun i j ↦ Fin.addCases (fun j₁ ↦ K i j₁) (fun j₂ ↦ L i j₂) j)
theorem stackCols_def (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    stackCols K L =
      Matrix.of (fun i j ↦ Fin.addCases (fun j₁ ↦ K i j₁) (fun j₂ ↦ L i j₂) j) := by rfl
@[simp, grind =] theorem stackCols_apply (K : Matrix (Fin p) (Fin n) 𝕜)
    (L : Matrix (Fin p) (Fin m) 𝕜) (i : Fin p) (j : Fin (n + m)) :
    stackCols K L i j = Fin.addCases (fun j₁ ↦ K i j₁) (fun j₂ ↦ L i j₂) j := by rfl
theorem stackCols_castAdd (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜)
    (i : Fin p) (j₁ : Fin n) : stackCols K L i (Fin.castAdd m j₁) = K i j₁ := by simp
theorem stackCols_natAdd (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜)
    (i : Fin p) (j₂ : Fin m) : stackCols K L i (Fin.natAdd n j₂) = L i j₂ := by simp

/-- Conjugate transpose converts vertical row stacking into horizontal column stacking. -/
@[simp] theorem conjTranspose_stackRows [Star 𝕜]
    (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    (stackRows P S)ᴴ = stackCols Pᴴ Sᴴ := by
  ext j i; simp only [Matrix.conjTranspose_apply, stackRows_apply, stackCols_apply]
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

/-- Conjugate transpose converts horizontal column stacking into vertical row stacking. -/
@[simp] theorem conjTranspose_stackCols [Star 𝕜]
    (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    (stackCols K L)ᴴ = stackRows Kᴴ Lᴴ := by
  ext j i; simp only [Matrix.conjTranspose_apply, stackCols_apply, stackRows_apply]
  exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j

/-- Block product law $[K, L] \begin{bmatrix} P \\ S \end{bmatrix} = K P + L S$. -/
theorem stackCols_mul_stackRows [NonUnitalNonAssocSemiring 𝕜]
    (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜)
    (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    stackCols K L * stackRows P S = K * P + L * S := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_add]

end Stacking

section KerRangeRelations

variable {𝕜 : Type*} [RCLike 𝕜] {p n m d : ℕ}

/-- Kernel representation $\ker [K, L] = \{(x, y) \in \mathbb{K}^n \times \mathbb{K}^m :
K x + L y = 0\}$. -/
noncomputable def kerRelation (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)) :=
  LinearMap.ker ((Matrix.toEuclideanLin K).coprod (Matrix.toEuclideanLin L))
theorem kerRelation_def (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    kerRelation K L =
      LinearMap.ker ((Matrix.toEuclideanLin K).coprod (Matrix.toEuclideanLin L)) := by rfl
@[simp, grind =] theorem mem_kerRelation {K : Matrix (Fin p) (Fin n) 𝕜}
    {L : Matrix (Fin p) (Fin m) 𝕜} {x : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)} :
    x ∈ kerRelation K L ↔ Matrix.toEuclideanLin K x.1 + Matrix.toEuclideanLin L x.2 = 0 := by rfl

/-- Range representation $\mathrm{ran}\begin{bmatrix} P \\ S \end{bmatrix} =
\{(P z, S z) : z \in \mathbb{K}^d\}$. -/
noncomputable def rangeRelation (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)) :=
  LinearMap.range ((Matrix.toEuclideanLin P).prod (Matrix.toEuclideanLin S))
theorem rangeRelation_def (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    rangeRelation P S =
      LinearMap.range ((Matrix.toEuclideanLin P).prod (Matrix.toEuclideanLin S)) := by rfl
@[simp, grind =] theorem mem_rangeRelation {P : Matrix (Fin n) (Fin d) 𝕜}
    {S : Matrix (Fin m) (Fin d) 𝕜} {x : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)} :
    x ∈ rangeRelation P S ↔ ∃ z : EuclideanSpace 𝕜 (Fin d),
      Matrix.toEuclideanLin P z = x.1 ∧ Matrix.toEuclideanLin S z = x.2 := by
  simp [rangeRelation_def, Prod.ext_iff]

private lemma pair_mem_rangeRelation (P : Matrix (Fin n) (Fin d) 𝕜)
    (S : Matrix (Fin m) (Fin d) 𝕜) (z : EuclideanSpace 𝕜 (Fin d)) :
    (Matrix.toEuclideanLin P z, Matrix.toEuclideanLin S z) ∈ rangeRelation P S :=
  mem_rangeRelation.mpr ⟨z, rfl, rfl⟩

private def euclidSplitEquiv (n m : ℕ) :
    EuclideanSpace 𝕜 (Fin (n + m)) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m) where
  toFun v := (WithLp.toLp 2 (fun i ↦ v.ofLp (Fin.castAdd m i)),
    WithLp.toLp 2 (fun j ↦ v.ofLp (Fin.natAdd n j)))
  invFun p := WithLp.toLp 2 (Fin.addCases p.1.ofLp p.2.ofLp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  right_inv p := by rcases p with ⟨x, y⟩; ext i <;> simp

private lemma euclidSplitEquiv_toEuclideanLin_stackRows
    (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    (euclidSplitEquiv (𝕜 := 𝕜) n m).toLinearMap ∘ₗ Matrix.toEuclideanLin (stackRows P S) =
      (Matrix.toEuclideanLin P).prod (Matrix.toEuclideanLin S) := by
  refine LinearMap.ext fun z ↦ Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun j ↦ ?_)
  · change (stackRows P S *ᵥ z.ofLp) (Fin.castAdd m i) = (P *ᵥ z.ofLp) i
    simp [Matrix.mulVec, dotProduct]
  · change (stackRows P S *ᵥ z.ofLp) (Fin.natAdd n j) = (S *ᵥ z.ofLp) j
    simp [Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_stackCols_euclidSplitEquiv_symm
    (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    Matrix.toEuclideanLin (stackCols K L) ∘ₗ (euclidSplitEquiv (𝕜 := 𝕜) n m).symm.toLinearMap =
      (Matrix.toEuclideanLin K).coprod (Matrix.toEuclideanLin L) := by
  refine LinearMap.ext fun z ↦ PiLp.ext fun i ↦ ?_
  change (stackCols K L *ᵥ Fin.addCases z.1.ofLp z.2.ofLp) i = (K *ᵥ z.1.ofLp) i + (L *ᵥ z.2.ofLp) i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private lemma finrank_range_toEuclideanLin {r c : ℕ} (A : Matrix (Fin r) (Fin c) 𝕜) :
    Module.finrank 𝕜 (LinearMap.range (Matrix.toEuclideanLin A)) = A.rank := by
  have heq : LinearMap.range (Matrix.toEuclideanLin A) =
      (LinearMap.range A.mulVecLin).map
        (WithLp.linearEquiv 2 𝕜 (Fin r → 𝕜)).symm.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.toLpLin_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨A *ᵥ x.ofLp, ⟨x.ofLp, rfl⟩, hx⟩,
      fun ⟨_, ⟨v, rfl⟩, hy⟩ ↦ ⟨WithLp.toLp 2 v, hy⟩⟩
  rw [heq, (WithLp.linearEquiv 2 𝕜 (Fin r → 𝕜)).symm.finrank_map_eq]; rfl

/-- The dimension of `rangeRelation P S` equals `(stackRows P S).rank`. -/
theorem finrank_rangeRelation (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    Module.finrank 𝕜 (rangeRelation P S) = (stackRows P S).rank := by
  rw [rangeRelation_def, ← euclidSplitEquiv_toEuclideanLin_stackRows, LinearMap.range_comp,
    (euclidSplitEquiv (𝕜 := 𝕜) n m).finrank_map_eq, finrank_range_toEuclideanLin]

/-- Rank-nullity identity `Module.finrank 𝕜 (kerRelation K L) + (stackCols K L).rank = n + m`. -/
theorem finrank_kerRelation_add_rank (K : Matrix (Fin p) (Fin n) 𝕜)
    (L : Matrix (Fin p) (Fin m) 𝕜) :
    Module.finrank 𝕜 (kerRelation K L) + (stackCols K L).rank = n + m := by
  have hker : kerRelation K L = (LinearMap.ker (Matrix.toEuclideanLin (stackCols K L))).map
      (euclidSplitEquiv (𝕜 := 𝕜) n m).toLinearMap := by
    rw [kerRelation_def, ← toEuclideanLin_stackCols_euclidSplitEquiv_symm]
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨(euclidSplitEquiv n m).symm x, hx,
      (euclidSplitEquiv n m).apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    rw [← hyx]; simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hy
  have hsum := (Matrix.toEuclideanLin (stackCols K L)).finrank_range_add_finrank_ker
  rw [finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at hsum
  rw [hker, (euclidSplitEquiv (𝕜 := 𝕜) n m).finrank_map_eq]; omega

/-- The dimension of `kerRelation K L` is `n + m - (stackCols K L).rank`. -/
theorem finrank_kerRelation (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    Module.finrank 𝕜 (kerRelation K L) = n + m - (stackCols K L).rank := by
  have h := finrank_kerRelation_add_rank K L; omega

/-- The range representation with top block `1` is $\mathrm{gr}\,A$. -/
@[simp] theorem rangeRelation_one_left (A : Matrix (Fin m) (Fin n) 𝕜) :
    rangeRelation (1 : Matrix (Fin n) (Fin n) 𝕜) A = euclidGraph A := by
  ext ⟨x, y⟩; simp [mem_rangeRelation, mem_euclidGraph]

/-- The range representation with bottom block `1` is $\mathrm{gr}^{-1} A$. -/
@[simp] theorem rangeRelation_one_right (A : Matrix (Fin n) (Fin m) 𝕜) :
    rangeRelation A (1 : Matrix (Fin m) (Fin m) 𝕜) = euclidInvGraph A := by
  ext ⟨x, y⟩; simp [mem_rangeRelation, mem_euclidInvGraph]

/-- `stackRows P S` has full column rank `d` iff
`ker (toEuclideanLin P) ⊓ ker (toEuclideanLin S) = ⊥`. -/
theorem rank_stackRows_eq_iff_ker_inf_eq_bot
    (P : Matrix (Fin n) (Fin d) 𝕜) (S : Matrix (Fin m) (Fin d) 𝕜) :
    (stackRows P S).rank = d ↔
      LinearMap.ker (Matrix.toEuclideanLin P) ⊓ LinearMap.ker (Matrix.toEuclideanLin S) = ⊥ := by
  have hker : LinearMap.ker (Matrix.toEuclideanLin (stackRows P S)) =
      LinearMap.ker (Matrix.toEuclideanLin P) ⊓ LinearMap.ker (Matrix.toEuclideanLin S) := by
    have hcomp := euclidSplitEquiv_toEuclideanLin_stackRows P S; ext z
    have hz : Matrix.toEuclideanLin (stackRows P S) z = 0 ↔
        ((Matrix.toEuclideanLin P).prod (Matrix.toEuclideanLin S)) z = 0 := by
      rw [← hcomp, LinearMap.comp_apply]
      exact ⟨fun h ↦ by simp [h], fun h ↦ (euclidSplitEquiv n m).injective (by simpa using h)⟩
    simpa [LinearMap.mem_ker, Prod.ext_iff] using hz
  have hsum := (Matrix.toEuclideanLin (stackRows P S)).finrank_range_add_finrank_ker
  rw [finrank_range_toEuclideanLin, finrank_euclideanSpace_fin, hker] at hsum
  rw [← Submodule.finrank_eq_zero]; omega

@[simp] theorem relKer_kerRelation (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    (kerRelation K L).relKer = LinearMap.ker (Matrix.toEuclideanLin K) := by
  ext x; simp [Submodule.mem_relKer]
@[simp] theorem relIndet_kerRelation (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    (kerRelation K L).relIndet = LinearMap.ker (Matrix.toEuclideanLin L) := by
  ext y; simp [Submodule.mem_relIndet]

/-- The Hilbert adjoint of `kerRelation K L` is `rangeRelation Lᴴ (-Kᴴ)`. -/
@[simp] theorem relAdj_kerRelation (K : Matrix (Fin p) (Fin n) 𝕜) (L : Matrix (Fin p) (Fin m) 𝕜) :
    (kerRelation K L).relAdj = rangeRelation Lᴴ (-Kᴴ) := by
  have hle : rangeRelation Lᴴ (-Kᴴ) ≤ (kerRelation K L).relAdj := by
    rintro ⟨e', f'⟩ hp; obtain ⟨z, rfl, rfl⟩ := mem_rangeRelation.mp hp
    rw [Submodule.mem_relAdj]; rintro ⟨e, f⟩ hef; rw [mem_kerRelation] at hef
    have hKe := eq_neg_of_add_eq_zero_left hef
    calc
      ⟪Matrix.toEuclideanLin (-Kᴴ) z, e⟫_𝕜 = -⟪(Matrix.toEuclideanLin K).adjoint z, e⟫_𝕜 := by
        rw [map_neg, LinearMap.neg_apply, inner_neg_left,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = -⟪z, Matrix.toEuclideanLin K e⟫_𝕜 := by rw [LinearMap.adjoint_inner_left]
      _ = ⟪z, Matrix.toEuclideanLin L f⟫_𝕜 := by rw [hKe, inner_neg_right, neg_neg]
      _ = ⟪Matrix.toEuclideanLin Lᴴ z, f⟫_𝕜 := by
        rw [← LinearMap.adjoint_inner_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hswap : Module.finrank 𝕜 (rangeRelation Lᴴ (-Kᴴ)) = (stackCols K L).rank := by
    let τ : (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)) ≃ₗ[𝕜]
        (EuclideanSpace 𝕜 (Fin m) × EuclideanSpace 𝕜 (Fin n)) :=
      { toFun := fun q ↦ (-q.2, q.1), invFun := fun q ↦ (q.2, -q.1)
        map_add' := fun _ _ ↦ Prod.ext (neg_add _ _) rfl
        map_smul' := fun c q ↦ Prod.ext (smul_neg c q.2).symm rfl
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
    have hmap : rangeRelation Lᴴ (-Kᴴ) = (rangeRelation Kᴴ Lᴴ).map τ.toLinearMap := by
      ext ⟨e', f'⟩
      simp only [mem_rangeRelation, map_neg, LinearMap.neg_apply, Submodule.mem_map, Prod.exists,
        τ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      refine ⟨fun ⟨z, hzL, hzK⟩ ↦ ⟨f', -e', ⟨-z, by simp [← hzK], by simp [← hzL]⟩, by simp⟩, ?_⟩
      rintro ⟨a, b, ⟨z, hza, hzb⟩, rfl, rfl⟩; exact ⟨-z, by simp [hzb], by simp [hza]⟩
    rw [hmap, τ.finrank_map_eq, finrank_rangeRelation, ← conjTranspose_stackCols,
      Matrix.rank_conjTranspose_of_field]
  have hadj := Submodule.finrank_add_finrank_relAdj (kerRelation K L)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hadj
  have hker := finrank_kerRelation_add_rank K L
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma exists_rangeRelation_prod
    (M : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m))) :
    ∃ (F : Matrix (Fin n) (Fin (Module.finrank 𝕜 M)) 𝕜)
      (G : Matrix (Fin m) (Fin (Module.finrank 𝕜 M)) 𝕜), M = rangeRelation F G := by
  let d := Module.finrank 𝕜 M
  let φ : EuclideanSpace 𝕜 (Fin d) ≃ₗ[𝕜] M :=
    (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.equiv (Module.finBasis 𝕜 M) (Equiv.refl (Fin d))
  let ι := M.subtype ∘ₗ φ.toLinearMap
  let F : Matrix (Fin n) (Fin d) 𝕜 := Matrix.toEuclideanLin.symm (LinearMap.fst 𝕜 _ _ ∘ₗ ι)
  let G : Matrix (Fin m) (Fin d) 𝕜 := Matrix.toEuclideanLin.symm (LinearMap.snd 𝕜 _ _ ∘ₗ ι)
  have hprod : (Matrix.toEuclideanLin F).prod (Matrix.toEuclideanLin G) = ι := by
    ext z <;> simp [F, G]
  exact ⟨F, G, by rw [rangeRelation_def, hprod, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, Submodule.range_subtype]⟩

private lemma toEuclideanLin_submatrix_cols {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) 𝕜)
    (e : Fin c₁ ≃ Fin c₂) (z : EuclideanSpace 𝕜 (Fin c₂)) :
    Matrix.toEuclideanLin (A.submatrix id e.symm) z =
      Matrix.toEuclideanLin A (WithLp.toLp 2 (z.ofLp ∘ e)) := by
  refine PiLp.ext fun i ↦ ?_
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Function.comp_apply]
  rw [← Equiv.sum_comp e (fun k ↦ A i (e.symm k) * z.ofLp k)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [e.symm_apply_apply]

/-- Every $d$-dimensional subspace `M` of `EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n)`
admits both a kernel representation `M = kerRelation K L` and a range representation
`M = rangeRelation F G`. -/
theorem exists_kerRelation_and_rangeRelation
    (M : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))) :
    ∃ (K L : Matrix (Fin (2 * n - Module.finrank 𝕜 M)) (Fin n) 𝕜)
      (F G : Matrix (Fin n) (Fin (Module.finrank 𝕜 M)) 𝕜),
      M = kerRelation K L ∧ M = rangeRelation F G := by
  obtain ⟨F, G, hFG⟩ := exists_rangeRelation_prod M
  obtain ⟨P, S, hPS⟩ := exists_rangeRelation_prod M.relAdj
  have hdim : Module.finrank 𝕜 M.relAdj = 2 * n - Module.finrank 𝕜 M := by
    have h := Submodule.finrank_add_finrank_relAdj M; rw [finrank_euclideanSpace_fin] at h; omega
  let e := finCongr hdim
  let K : Matrix (Fin (2 * n - Module.finrank 𝕜 M)) (Fin n) 𝕜 := (-Sᴴ).submatrix e.symm id
  let L : Matrix (Fin (2 * n - Module.finrank 𝕜 M)) (Fin n) 𝕜 := Pᴴ.submatrix e.symm id
  have hKL_adj : (kerRelation K L).relAdj = M.relAdj := by
    rw [relAdj_kerRelation, hPS]
    have hL' : Lᴴ = P.submatrix id e.symm := by ext i j; simp [L]
    have hK' : -Kᴴ = S.submatrix id e.symm := by ext i j; simp [K]
    rw [hL', hK']; ext ⟨x, y⟩; simp only [mem_rangeRelation]
    refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ⟨WithLp.toLp 2 (z.ofLp ∘ e), ?_, ?_⟩,
      fun ⟨w, hwx, hwy⟩ ↦ ⟨WithLp.toLp 2 (w.ofLp ∘ e.symm), ?_, ?_⟩⟩
    · rwa [toEuclideanLin_submatrix_cols] at hzx
    · rwa [toEuclideanLin_submatrix_cols] at hzy
    · have hw' : WithLp.toLp 2 ((WithLp.toLp 2 (w.ofLp ∘ e.symm)).ofLp ∘ e) = w :=
        PiLp.ext fun j ↦ by simp
      rw [toEuclideanLin_submatrix_cols, hw', hwx]
    · have hw' : WithLp.toLp 2 ((WithLp.toLp 2 (w.ofLp ∘ e.symm)).ofLp ∘ e) = w :=
        PiLp.ext fun j ↦ by simp
      rw [toEuclideanLin_submatrix_cols, hw', hwy]
  exact ⟨K, L, F, G, (Submodule.relAdj_relAdj M).symm.trans
    (hKL_adj ▸ Submodule.relAdj_relAdj (kerRelation K L)), hFG⟩

private lemma mulVec_injective_iff_ker_toEuclideanLin_eq_bot {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) 𝕜) :
    Function.Injective A.mulVec ↔ LinearMap.ker (Matrix.toEuclideanLin A) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun hinj x hx ↦ ?_, fun hker u v huv ↦ ?_⟩
  · have h0 : A *ᵥ x.ofLp = 0 := by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
    rw [← Matrix.mulVec_zero A] at h0; exact WithLp.ofLp_injective 2 (hinj h0)
  · have hsub : Matrix.toEuclideanLin A (WithLp.toLp 2 (u - v)) = 0 := by
      ext i; simpa [Matrix.ofLp_toLpLin, Matrix.mulVec_sub, sub_eq_zero] using congrFun huv i
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (hker _ hsub))

private lemma isUnit_iff_ker_toEuclideanLin_eq_bot (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsUnit A ↔ LinearMap.ker (Matrix.toEuclideanLin A) = ⊥ := by
  rw [← Matrix.mulVec_injective_iff_isUnit, mulVec_injective_iff_ker_toEuclideanLin_eq_bot]

/-- **Dirac algebraic constraint criterion.** For `K, L : Matrix (Fin n) (Fin n) 𝕜`, `K` is not a
unit iff `(kerRelation K L).relKer ≠ ⊥`. -/
theorem not_isUnit_iff_relKer_kerRelation_ne_bot (K L : Matrix (Fin n) (Fin n) 𝕜) :
    ¬ IsUnit K ↔ (kerRelation K L).relKer ≠ ⊥ := by
  rw [isUnit_iff_ker_toEuclideanLin_eq_bot, relKer_kerRelation]

/-- **Lagrange algebraic constraint criterion.** For a Lagrange structure `rangeRelation P S` with
`P, S : Matrix (Fin n) (Fin n) 𝕜`, `P` is not a unit iff `(rangeRelation P S).relIndet ≠ ⊥`. -/
theorem not_isUnit_iff_relIndet_rangeRelation_ne_bot {P S : Matrix (Fin n) (Fin n) 𝕜}
    (hL : (rangeRelation P S).IsLagrangeRelation) :
    ¬ IsUnit P ↔ (rangeRelation P S).relIndet ≠ ⊥ := by
  have hrank : (stackRows P S).rank = n := by
    rw [← finrank_rangeRelation]; exact (isLagrangeRelation_euclidean_iff.mp hL).2
  have hdisj := (rank_stackRows_eq_iff_ker_inf_eq_bot P S).mp hrank
  rw [isUnit_iff_ker_toEuclideanLin_eq_bot]
  refine not_congr ⟨fun hker ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_,
    fun hind ↦ (Submodule.eq_bot_iff _).mpr fun z hzP ↦ ?_⟩
  · obtain ⟨z, hzP, hzS⟩ := mem_rangeRelation.mp (Submodule.mem_relIndet.mp hy)
    have hz0 : z = 0 := (Submodule.mem_bot 𝕜).mp (hker ▸ LinearMap.mem_ker.mpr hzP)
    simpa [hz0] using hzS.symm
  · have hSz_mem : Matrix.toEuclideanLin S z ∈ (rangeRelation P S).relIndet :=
      Submodule.mem_relIndet.mpr (mem_rangeRelation.mpr ⟨z, hzP, rfl⟩)
    have hSz : z ∈ LinearMap.ker (Matrix.toEuclideanLin S) :=
      LinearMap.mem_ker.mpr ((Submodule.mem_bot 𝕜).mp (hind ▸ hSz_mem))
    exact (Submodule.mem_bot 𝕜).mp (hdisj ▸ ⟨hzP, hSz⟩)

private lemma inner_toEuclideanLin_eq_dotProduct
    (B A : Matrix (Fin n) (Fin m) 𝕜) (z₁ z₂ : EuclideanSpace 𝕜 (Fin m)) :
    ⟪Matrix.toEuclideanLin B z₁, Matrix.toEuclideanLin A z₂⟫_𝕜 =
      star z₁.ofLp ⬝ᵥ ((Bᴴ * A) *ᵥ z₂.ofLp) := by
  rw [inner_eq_star_dotProduct_left, Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

private lemma matrix_eq_iff_forall_star_dotProduct_mulVec {X Y : Matrix (Fin m) (Fin m) 𝕜} :
    (∀ v₁ v₂ : Fin m → 𝕜, star v₁ ⬝ᵥ (X *ᵥ v₂) = star v₁ ⬝ᵥ (Y *ᵥ v₂)) ↔ X = Y := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h _ _ ↦ by rw [h]⟩
  simpa [Pi.star_single] using h (Pi.single i 1) (Pi.single j 1)

private lemma rangeRelation_le_relAdj_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    rangeRelation P S ≤ (rangeRelation P S).relAdj ↔ Sᴴ * P = Pᴴ * S := by
  rw [← matrix_eq_iff_forall_star_dotProduct_mulVec]
  refine ⟨fun h v₁ v₂ ↦ ?_, fun h p hp ↦ ?_⟩
  · have hinner := Submodule.mem_relAdj.mp (h (pair_mem_rangeRelation P S (WithLp.toLp 2 v₁)))
      _ (pair_mem_rangeRelation P S (WithLp.toLp 2 v₂))
    dsimp only at hinner
    rwa [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct] at hinner
  · rw [Submodule.mem_relAdj]; intro q hq
    obtain ⟨z₁, hz₁P, hz₁S⟩ := mem_rangeRelation.mp hp
    obtain ⟨z₂, hz₂P, hz₂S⟩ := mem_rangeRelation.mp hq
    rw [← hz₁P, ← hz₁S, ← hz₂P, ← hz₂S, inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_eq_dotProduct]
    exact h z₁.ofLp z₂.ofLp

private lemma rangeRelation_le_relAdj_relNeg_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    rangeRelation P S ≤ (rangeRelation P S).relAdj.relNeg ↔ Sᴴ * P = -(Pᴴ * S) := by
  rw [← neg_eq_iff_eq_neg (a := Sᴴ * P), ← matrix_eq_iff_forall_star_dotProduct_mulVec]
  refine ⟨fun h v₁ v₂ ↦ ?_, fun h p hp ↦ ?_⟩
  · have hinner := Submodule.mem_relAdj.mp
      (Submodule.mem_relNeg.mp (h (pair_mem_rangeRelation P S (WithLp.toLp 2 v₁))))
      _ (pair_mem_rangeRelation P S (WithLp.toLp 2 v₂))
    dsimp only at hinner
    rw [inner_neg_left, inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_eq_dotProduct] at hinner
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hinner
  · rw [Submodule.mem_relNeg, Submodule.mem_relAdj]; intro q hq
    obtain ⟨z₁, hz₁P, hz₁S⟩ := mem_rangeRelation.mp hp
    obtain ⟨z₂, hz₂P, hz₂S⟩ := mem_rangeRelation.mp hq
    dsimp only
    rw [← hz₁P, ← hz₁S, ← hz₂P, ← hz₂S, inner_neg_left, inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_eq_dotProduct]
    simpa [Matrix.neg_mulVec, dotProduct_neg] using h z₁.ofLp z₂.ofLp

private lemma star_dotProduct_add_conjTranspose_mulVec
    (X : Matrix (Fin m) (Fin m) 𝕜) (v : Fin m → 𝕜) :
    star v ⬝ᵥ ((X + Xᴴ) *ᵥ v) =
      star v ⬝ᵥ (X *ᵥ v) + (starRingEnd 𝕜) (star v ⬝ᵥ (X *ᵥ v)) := by
  change star v ⬝ᵥ ((X + Xᴴ) *ᵥ v) = star v ⬝ᵥ (X *ᵥ v) + star (star v ⬝ᵥ (X *ᵥ v))
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec]

private lemma posSemidef_add_conjTranspose_iff_re_nonneg (X : Matrix (Fin m) (Fin m) 𝕜) :
    (X + Xᴴ).PosSemidef ↔ ∀ v : Fin m → 𝕜, 0 ≤ RCLike.re (star v ⬝ᵥ (X *ᵥ v)) := by
  have hHerm : (X + Xᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨hHerm, fun v ↦ ?_⟩⟩
  · have hv := (RCLike.le_iff_re_im.mp (h v)).1
    rw [star_dotProduct_add_conjTranspose_mulVec, map_zero, map_add, RCLike.conj_re] at hv
    linarith
  · rw [star_dotProduct_add_conjTranspose_mulVec, RCLike.le_iff_re_im, map_zero, map_zero,
      map_add, map_add, RCLike.conj_re, RCLike.conj_im]
    exact ⟨by linarith [h v], by ring⟩

/-- Range-representation characterization of Lagrange structures. -/
theorem isLagrangeRelation_rangeRelation_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    (rangeRelation P S).IsLagrangeRelation ↔ Sᴴ * P = Pᴴ * S ∧ (stackRows P S).rank = n := by
  rw [isLagrangeRelation_euclidean_iff, rangeRelation_le_relAdj_iff, finrank_rangeRelation]

/-- Range-representation characterization of Dirac structures. -/
theorem isDiracRelation_rangeRelation_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    (rangeRelation P S).IsDiracRelation ↔ Sᴴ * P = -(Pᴴ * S) ∧ (stackRows P S).rank = n := by
  rw [isDiracRelation_euclidean_iff, rangeRelation_le_relAdj_relNeg_iff, finrank_rangeRelation]

/-- Range-representation characterization of monotone structures. -/
theorem isMonotoneRelation_rangeRelation_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    (rangeRelation P S).IsMonotoneRelation ↔ (Sᴴ * P + Pᴴ * S).PosSemidef := by
  have hconj : (Sᴴ * P)ᴴ = Pᴴ * S := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hconj, posSemidef_add_conjTranspose_iff_re_nonneg, Submodule.isMonotoneRelation_iff]
  refine ⟨fun h v ↦ ?_, fun h p hp ↦ ?_⟩
  · have hv := h _ (pair_mem_rangeRelation P S (WithLp.toLp 2 v))
    dsimp only at hv; rwa [inner_toEuclideanLin_eq_dotProduct] at hv
  · obtain ⟨z, hzP, hzS⟩ := mem_rangeRelation.mp hp
    rw [← hzP, ← hzS, inner_toEuclideanLin_eq_dotProduct]; exact h z.ofLp

/-- Range-representation characterization of maximal monotone structures. -/
theorem isMaximalMonotoneRelation_rangeRelation_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    (rangeRelation P S).IsMaximalMonotoneRelation ↔
      (Sᴴ * P + Pᴴ * S).PosSemidef ∧ (stackRows P S).rank = n := by
  rw [isMaximalMonotoneRelation_euclidean_iff, isMonotoneRelation_rangeRelation_iff,
    finrank_rangeRelation]

/-- Range-representation characterization of resistive structures. -/
theorem isResistiveRelation_rangeRelation_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    (rangeRelation P S).IsResistiveRelation ↔ Sᴴ * P = Pᴴ * S ∧ (-(Sᴴ * P)).PosSemidef := by
  rw [Submodule.isResistiveRelation_iff, rangeRelation_le_relAdj_iff]
  refine and_congr_right fun hsym ↦ ?_
  have hHerm : (-(Sᴴ * P)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hsym]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hHerm, fun v ↦ ?_⟩, fun ⟨_, h⟩ p hp ↦ ?_⟩
  · have hv := h _ (pair_mem_rangeRelation P S (WithLp.toLp 2 v))
    dsimp only at hv; rw [inner_toEuclideanLin_eq_dotProduct] at hv
    simpa [Matrix.neg_mulVec, dotProduct_neg] using neg_nonneg.mpr hv
  · obtain ⟨z, hzP, hzS⟩ := mem_rangeRelation.mp hp
    have hz := h z.ofLp; rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] at hz
    rwa [← hzP, ← hzS, inner_toEuclideanLin_eq_dotProduct]

/-- Range-representation characterization of maximal resistive structures. -/
theorem isMaximalResistiveRelation_rangeRelation_iff (P S : Matrix (Fin n) (Fin m) 𝕜) :
    (rangeRelation P S).IsMaximalResistiveRelation ↔
      Sᴴ * P = Pᴴ * S ∧ (-(Sᴴ * P)).PosSemidef ∧ (stackRows P S).rank = n := by
  rw [isMaximalResistiveRelation_euclidean_iff, isResistiveRelation_rangeRelation_iff,
    finrank_rangeRelation, and_assoc]

private lemma rank_stackRows_conjTranspose_neg (K L : Matrix (Fin p) (Fin n) 𝕜) :
    (stackRows Lᴴ (-Kᴴ)).rank = (stackCols K L).rank := by
  rw [← finrank_rangeRelation, ← relAdj_kerRelation]
  have hadj := Submodule.finrank_add_finrank_relAdj (kerRelation K L)
  rw [finrank_euclideanSpace_fin] at hadj
  have hker := finrank_kerRelation_add_rank K L; omega

/-- Kernel-representation characterization of Lagrange structures. -/
theorem isLagrangeRelation_kerRelation_iff (K L : Matrix (Fin p) (Fin n) 𝕜) :
    (kerRelation K L).IsLagrangeRelation ↔ K * Lᴴ = L * Kᴴ ∧ (stackCols K L).rank = n := by
  rw [← Submodule.isLagrangeRelation_relAdj_iff, relAdj_kerRelation,
    isLagrangeRelation_rangeRelation_iff, rank_stackRows_conjTranspose_neg,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_inj]

/-- Kernel-representation characterization of Dirac structures. -/
theorem isDiracRelation_kerRelation_iff (K L : Matrix (Fin p) (Fin n) 𝕜) :
    (kerRelation K L).IsDiracRelation ↔ K * Lᴴ = -(L * Kᴴ) ∧ (stackCols K L).rank = n := by
  rw [← Submodule.isDiracRelation_relAdj_iff, relAdj_kerRelation,
    isDiracRelation_rangeRelation_iff, rank_stackRows_conjTranspose_neg,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    neg_eq_iff_eq_neg]

/-- Kernel-representation characterization of maximal monotone structures. -/
theorem isMaximalMonotoneRelation_kerRelation_iff (K L : Matrix (Fin p) (Fin n) 𝕜) :
    (kerRelation K L).IsMaximalMonotoneRelation ↔
      (-(K * Lᴴ + L * Kᴴ)).PosSemidef ∧ (stackCols K L).rank = n := by
  rw [← Submodule.isMaximalMonotoneRelation_relAdj_iff, relAdj_kerRelation,
    isMaximalMonotoneRelation_rangeRelation_iff, rank_stackRows_conjTranspose_neg,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, ← neg_add]

/-- Kernel-representation characterization of maximal resistive structures. -/
theorem isMaximalResistiveRelation_kerRelation_iff (K L : Matrix (Fin p) (Fin n) 𝕜) :
    (kerRelation K L).IsMaximalResistiveRelation ↔
      K * Lᴴ = L * Kᴴ ∧ (K * Lᴴ).PosSemidef ∧ (stackCols K L).rank = n := by
  rw [← Submodule.isMaximalResistiveRelation_relAdj_iff, relAdj_kerRelation,
    isMaximalResistiveRelation_rangeRelation_iff, rank_stackRows_conjTranspose_neg,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg]

/-- Sharpness witness for the rank condition in kernel representations: for `n ≥ 1`, `K = L = 0`
satisfies `K * Lᴴ = L * Kᴴ`, yet `kerRelation 0 0` is not a Lagrange structure. -/
theorem not_isLagrangeRelation_kerRelation_zero {n : ℕ} (hn : 1 ≤ n) :
    (0 : Matrix (Fin n) (Fin n) 𝕜) * (0 : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
      (0 : Matrix (Fin n) (Fin n) 𝕜) * (0 : Matrix (Fin n) (Fin n) 𝕜)ᴴ ∧
      ¬ (kerRelation (0 : Matrix (Fin n) (Fin n) 𝕜) 0).IsLagrangeRelation := by
  refine ⟨rfl, fun hL ↦ ?_⟩
  have htop : kerRelation (0 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin n) (Fin n) 𝕜) = ⊤ :=
    eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ by
      simp only [mem_kerRelation, map_zero, LinearMap.zero_apply, add_zero]
  have hdim := (isLagrangeRelation_euclidean_iff.mp hL).2
  rw [htop, finrank_top, Module.finrank_prod, finrank_euclideanSpace_fin] at hdim
  omega

/-- Sharper Remark 7 counterexample: for any `n ≥ 1`, taking `p = n - 1` (the maximal row count
`< n` admitting isotropic `(kerRelation K L).relAdj`), `K = [I_{n-1}, 0]`, and `L = 0` gives
`d := Module.finrank 𝕜 (kerRelation K L) = n + 1` (so `2 * n - d = n - 1`), full row rank
`(stackCols K L).rank = n - 1`, and all four matrix conditions of Remark 7 (`K * Lᴴ = L * Kᴴ`,
`K * Lᴴ = -(L * Kᴴ)`, `(-(K * Lᴴ + L * Kᴴ)).PosSemidef`, `(K * Lᴴ).PosSemidef`), yet
`kerRelation K L` is neither Lagrange, Dirac, maximal monotone, nor maximal resistive. -/
theorem exists_fullRowRank_kerRelation_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ K L : Matrix (Fin (n - 1)) (Fin n) 𝕜,
      Module.finrank 𝕜 (kerRelation K L) = n + 1 ∧
      2 * n - Module.finrank 𝕜 (kerRelation K L) = n - 1 ∧
      (stackCols K L).rank = n - 1 ∧
      K * Lᴴ = 0 ∧
      L * Kᴴ = 0 ∧
      K * Lᴴ = L * Kᴴ ∧
      K * Lᴴ = -(L * Kᴴ) ∧
      (-(K * Lᴴ + L * Kᴴ)).PosSemidef ∧
      (K * Lᴴ).PosSemidef ∧
      ¬ (kerRelation K L).IsLagrangeRelation ∧
      ¬ (kerRelation K L).IsDiracRelation ∧
      ¬ (kerRelation K L).IsMaximalMonotoneRelation ∧
      ¬ (kerRelation K L).IsMaximalResistiveRelation := by
  let K : Matrix (Fin (n - 1)) (Fin n) 𝕜 :=
    Matrix.of (fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : 𝕜) else 0)
  let L : Matrix (Fin (n - 1)) (Fin n) 𝕜 := 0
  let jLast : Fin n := ⟨n - 1, by omega⟩
  let eLast : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single jLast (1 : 𝕜)
  have hkerK : LinearMap.ker (Matrix.toEuclideanLin K) = 𝕜 ∙ eLast := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x.ofLp jLast, PiLp.ext fun j ↦ ?_⟩, fun ⟨c, hc⟩ ↦ PiLp.ext fun i ↦ ?_⟩
    · by_cases hj : (j : ℕ) < n - 1
      · let i : Fin (n - 1) := ⟨j.1, hj⟩
        have hxi := congrArg (fun v : EuclideanSpace 𝕜 (Fin (n - 1)) ↦ v.ofLp i) hx
        simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, K,
          Matrix.of_apply, WithLp.ofLp_zero, Pi.zero_apply] at hxi
        have hsum : (∑ k : Fin n, (if (i : ℕ) = (k : ℕ) then (1 : 𝕜) else 0) * x.ofLp k) =
            x.ofLp j := by
          rw [Finset.sum_eq_single j]
          · simp [i]
          · intro k _ hkj
            have hne : (i : ℕ) ≠ (k : ℕ) := fun hik ↦ hkj (Fin.ext hik.symm)
            simp [hne]
          · simp
        have hjne : j ≠ jLast := fun hjj ↦ by
          have : (j : ℕ) = n - 1 := congrArg Fin.val hjj
          omega
        simp [hsum.symm.trans hxi, eLast, hjne]
      · have hj_eq : j = jLast := Fin.ext (by dsimp only [jLast]; omega)
        subst hj_eq
        simp [eLast]
    · subst hc
      simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, K,
        Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
        Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hjne : j ≠ jLast := fun hjj ↦ by
          have : (j : ℕ) = n - 1 := congrArg Fin.val hjj
          omega
        simp [eLast, hjne]
      · simp [hij]
  have heLast_ne : eLast ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v.ofLp jLast) h0
    simp [eLast] at h1
  have hfinK : Module.finrank 𝕜 (LinearMap.ker (Matrix.toEuclideanLin K)) = 1 := by
    rw [hkerK, finrank_span_singleton heLast_ne]
  have hker_prod : kerRelation K L =
      (LinearMap.ker (Matrix.toEuclideanLin K)).prod
        (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) := by
    ext ⟨x, y⟩; simp [L]
  have hdim : Module.finrank 𝕜 (kerRelation K L) = n + 1 := by
    rw [hker_prod, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, hfinK,
      finrank_top, finrank_euclideanSpace_fin, add_comm]
  have hrank_add := finrank_kerRelation_add_rank K L
  have hKL : K * Lᴴ = 0 := by simp [L]
  have hLK : L * Kᴴ = 0 := by simp [L]
  refine ⟨K, L, hdim, by omega, by omega, hKL, hLK, hKL.trans hLK.symm,
    by rw [hKL, hLK, neg_zero],
    by rw [hKL, hLK, add_zero, neg_zero]; exact Matrix.PosSemidef.zero,
    by rw [hKL]; exact Matrix.PosSemidef.zero, ?_, ?_, ?_, ?_⟩
  · intro hL; have := (isLagrangeRelation_euclidean_iff.mp hL).2; omega
  · intro hD; have := (isDiracRelation_euclidean_iff.mp hD).2; omega
  · intro hM; have := (isMaximalMonotoneRelation_euclidean_iff.mp hM).2; omega
  · intro hR; have := (isMaximalResistiveRelation_euclidean_iff.mp hR).2; omega

end KerRangeRelations

section ExtendedRelation

variable {𝕜 : Type*} [RCLike 𝕜] {N l : ℕ}

/-- Extended multiplier representation
$\left\{\begin{bmatrix} M e - G \lambda \\ e \end{bmatrix} :
G^* e = 0,\; \lambda \in \mathbb{K}^l\right\}$. -/
noncomputable def extendedRelation (M : Matrix (Fin N) (Fin N) 𝕜)
    (G : Matrix (Fin N) (Fin l) 𝕜) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N)) where
  carrier := {p | Matrix.toEuclideanLin Gᴴ p.2 = 0 ∧
    ∃ lam : EuclideanSpace 𝕜 (Fin l),
      p.1 = Matrix.toEuclideanLin M p.2 - Matrix.toEuclideanLin G lam}
  zero_mem' := ⟨map_zero _, 0, by simp⟩
  add_mem' := by
    rintro ⟨x₁, e₁⟩ ⟨x₂, e₂⟩ ⟨he₁, lam₁, hx₁⟩ ⟨he₂, lam₂, hx₂⟩
    refine ⟨by simpa only [Prod.snd_add, map_add, add_zero] using congrArg₂ (· + ·) he₁ he₂,
      lam₁ + lam₂, ?_⟩
    dsimp only at hx₁ hx₂ ⊢
    rw [Prod.fst_add, Prod.snd_add, hx₁, hx₂, map_add, map_add, sub_add_sub_comm]
  smul_mem' := by
    rintro c ⟨x, e⟩ ⟨he, lam, hx⟩; dsimp only at he hx ⊢
    refine ⟨by rw [Prod.smul_snd, map_smul, he, smul_zero], c • lam, ?_⟩
    rw [Prod.smul_fst, Prod.smul_snd, hx, map_smul, map_smul, smul_sub]
theorem extendedRelation_def (M : Matrix (Fin N) (Fin N) 𝕜) (G : Matrix (Fin N) (Fin l) 𝕜) :
    (extendedRelation M G : Set (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))) =
      {p | Matrix.toEuclideanLin Gᴴ p.2 = 0 ∧
        ∃ lam : EuclideanSpace 𝕜 (Fin l),
          p.1 = Matrix.toEuclideanLin M p.2 - Matrix.toEuclideanLin G lam} := by rfl
@[simp, grind =] theorem mem_extendedRelation {M : Matrix (Fin N) (Fin N) 𝕜}
    {G : Matrix (Fin N) (Fin l) 𝕜} {p : EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N)} :
    p ∈ extendedRelation M G ↔ Matrix.toEuclideanLin Gᴴ p.2 = 0 ∧
      ∃ lam : EuclideanSpace 𝕜 (Fin l),
        p.1 = Matrix.toEuclideanLin M p.2 - Matrix.toEuclideanLin G lam := by rfl

private lemma exists_extendedRelation_core
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (horth : calM.relRange = calM.relKerᗮ) :
    ∃ (G : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relKer)) 𝕜) (M : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G) = ⊥ ∧
        LinearMap.ker (Matrix.toEuclideanLin Gᴴ) = calM.relRange ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ),
          Matrix.toEuclideanLin M e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ)) ∧
        (∀ x : EuclideanSpace 𝕜 (Fin N),
          (Matrix.toEuclideanLin M x, calM.relRange.starProjection x) ∈ calM ∧
            Matrix.toEuclideanLin M x ∈ calM.relRange) ∧
        calM = extendedRelation M G := by
  let K := calM.relKer; let U := calM.relRange
  have : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
  have hUorth : Uᗮ = K := by dsimp only [U, K]; rw [horth, Submodule.orthogonal_orthogonal]
  let φK : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 K)) ≃ₗ[𝕜] K :=
    (EuclideanSpace.basisFun (Fin (Module.finrank 𝕜 K)) 𝕜).toBasis.equiv (Module.finBasis 𝕜 K)
      (Equiv.refl _)
  let G : Matrix (Fin N) (Fin (Module.finrank 𝕜 K)) 𝕜 :=
    Matrix.toEuclideanLin.symm (K.subtype ∘ₗ φK.toLinearMap)
  have hG_ker : LinearMap.ker (Matrix.toEuclideanLin G) = ⊥ := by
    rw [LinearEquiv.apply_symm_apply, Submodule.eq_bot_iff]
    exact fun x hx ↦ φK.injective (K.subtype_injective (by simpa using hx))
  have hG_ran : LinearMap.range (Matrix.toEuclideanLin G) = K := by
    rw [LinearEquiv.apply_symm_apply, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]
  have hGH_ker : LinearMap.ker (Matrix.toEuclideanLin Gᴴ) = U := by
    ext e; rw [LinearMap.mem_ker, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (Matrix.toEuclideanLin G).adjoint e = 0 ↔ e ∈ calM.relRange
    rw [horth, Submodule.mem_orthogonal]
    refine ⟨fun he u hu ↦ ?_, fun he ↦ ext_inner_left 𝕜 fun x ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (SetLike.ext_iff.mp hG_ran u).mpr hu
      rw [← LinearMap.adjoint_inner_right, he, inner_zero_right]
    · rw [LinearMap.adjoint_inner_right, inner_zero_right]
      exact he _ ((SetLike.ext_iff.mp hG_ran _).mp (LinearMap.mem_range_self _ x))
  let calM₀ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N)) :=
    calM ⊓ U.prod ⊤
  let π₂ : calM₀ →ₗ[𝕜] U := (LinearMap.snd 𝕜 _ _ ∘ₗ calM₀.subtype).codRestrict U
    (fun x ↦ Submodule.mem_relRange.mpr ⟨x.1.1, x.2.1⟩)
  let π₁ : calM₀ →ₗ[𝕜] U := (LinearMap.fst 𝕜 _ _ ∘ₗ calM₀.subtype).codRestrict U (fun x ↦ x.2.2.1)
  have hπ₂ : Function.Bijective π₂ := by
    refine ⟨(injective_iff_map_eq_zero π₂).mpr fun x hx ↦ ?_, fun e ↦ ?_⟩
    · have hx2 : x.1.2 = 0 := congrArg Subtype.val hx
      have hxK : x.1.1 ∈ K := Submodule.mem_relKer.mpr (hx2 ▸ x.2.1)
      have hxU : x.1.1 ∈ Kᗮ := horth ▸ x.2.2.1
      exact Subtype.ext (Prod.ext (inner_self_eq_zero.mp (hxU x.1.1 hxK)) hx2)
    · obtain ⟨f, hf⟩ := Submodule.mem_relRange.mp e.2
      have hsubK : f - U.starProjection f ∈ K := hUorth ▸ U.sub_starProjection_mem_orthogonal f
      have hproj_mem : (U.starProjection f, (e : EuclideanSpace 𝕜 (Fin N))) ∈ calM := by
        simpa [sub_sub_cancel] using calM.sub_mem hf (Submodule.mem_relKer.mp hsubK)
      exact ⟨⟨(U.starProjection f, e), hproj_mem, (U.orthogonalProjectionOnto f).2, trivial⟩,
        Subtype.ext rfl⟩
  let e₀ : calM₀ ≃ₗ[𝕜] U := LinearEquiv.ofBijective π₂ hπ₂
  let M_U : U →ₗ[𝕜] U := π₁ ∘ₗ e₀.symm.toLinearMap
  let M_lin : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    U.subtype ∘ₗ M_U ∘ₗ U.orthogonalProjectionOnto.toLinearMap
  let M : Matrix (Fin N) (Fin N) 𝕜 := Matrix.toEuclideanLin.symm M_lin
  have hMx : ∀ x : EuclideanSpace 𝕜 (Fin N),
      (Matrix.toEuclideanLin M x, U.starProjection x) ∈ calM ∧
        Matrix.toEuclideanLin M x ∈ U := fun x ↦ by
    let u := U.orthogonalProjectionOnto x
    have h1 : Matrix.toEuclideanLin M x = (e₀.symm u).1.1 := by
      rw [LinearEquiv.apply_symm_apply]; rfl
    have h2 : (e₀.symm u).1.2 = U.starProjection x :=
      congrArg Subtype.val (e₀.apply_symm_apply u)
    have hpair : (Matrix.toEuclideanLin M x, U.starProjection x) = (e₀.symm u).1 :=
      Prod.ext h1 h2.symm
    exact ⟨hpair ▸ (e₀.symm u).2.1, by rw [LinearEquiv.apply_symm_apply]; exact (M_U u).2⟩
  refine ⟨G, M, hG_ker, hGH_ker, fun e _ ↦ hGH_ker.symm ▸ (hMx e).2, hMx, ?_⟩
  ext ⟨f, e⟩; rw [mem_extendedRelation]; dsimp only
  refine ⟨fun hfe ↦ ?_, fun ⟨he0, lam, hflam⟩ ↦ ?_⟩
  · have heU : e ∈ U := Submodule.mem_relRange.mpr ⟨f, hfe⟩
    have he0 : Matrix.toEuclideanLin Gᴴ e = 0 := LinearMap.mem_ker.mp (hGH_ker.symm ▸ heU)
    have hproj_e : U.starProjection e = e :=
      congrArg Subtype.val (U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e, heU⟩)
    have hMe_mem : (Matrix.toEuclideanLin M e, e) ∈ calM := by
      have h := (hMx e).1; rwa [hproj_e] at h
    have hdiffK : Matrix.toEuclideanLin M e - f ∈ K :=
      Submodule.mem_relKer.mpr (by simpa using calM.sub_mem hMe_mem hfe)
    obtain ⟨lam, hlam⟩ := (SetLike.ext_iff.mp hG_ran _).mpr hdiffK
    exact ⟨he0, lam, eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hlam.symm).symm⟩
  · have heU : e ∈ U := hGH_ker ▸ LinearMap.mem_ker.mpr he0
    have hproj_e : U.starProjection e = e :=
      congrArg Subtype.val (U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e, heU⟩)
    have hMe_mem : (Matrix.toEuclideanLin M e, e) ∈ calM := by
      have h := (hMx e).1; rwa [hproj_e] at h
    have hGlamK := (SetLike.ext_iff.mp hG_ran _).mp (LinearMap.mem_range_self _ lam)
    rw [hflam]; simpa using calM.sub_mem hMe_mem (Submodule.mem_relKer.mp hGlamK)

private lemma inner_starProjection_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E) [CompleteSpace U] {u : E} (hu : u ∈ U) (x : E) :
    ⟪u, U.starProjection x⟫_𝕜 = ⟪u, x⟫_𝕜 := by
  have h0 := Submodule.inner_right_of_mem_orthogonal hu (U.sub_starProjection_mem_orthogonal x)
  rwa [inner_sub_right, sub_eq_zero, eq_comm] at h0

private lemma inner_starProjection_left_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E) [CompleteSpace U] {u : E} (hu : u ∈ U) (x : E) :
    ⟪U.starProjection x, u⟫_𝕜 = ⟪x, u⟫_𝕜 := by
  have h0 := Submodule.inner_left_of_mem_orthogonal hu (U.sub_starProjection_mem_orthogonal x)
  rwa [inner_sub_left, sub_eq_zero, eq_comm] at h0

private lemma isHermitian_of_isLagrange_core
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    {M : Matrix (Fin N) (Fin N) 𝕜} (hL : calM.IsLagrangeRelation)
    (hMx : ∀ x : EuclideanSpace 𝕜 (Fin N),
      (Matrix.toEuclideanLin M x, calM.relRange.starProjection x) ∈ calM ∧
        Matrix.toEuclideanLin M x ∈ calM.relRange) : M = Mᴴ := by
  have : CompleteSpace calM.relRange := FiniteDimensional.completeSpace 𝕜 calM.relRange
  apply Matrix.toEuclideanLin.injective; rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  have hp := (SetLike.ext_iff.mp (Submodule.isLagrangeRelation_iff.mp hL) _).mp (hMx y).1
  have hsym := Submodule.mem_relAdj.mp hp _ (hMx x).1; dsimp only at hsym
  rw [inner_starProjection_left_eq_of_mem _ (hMx x).2,
    inner_starProjection_eq_of_mem _ (hMx y).2] at hsym
  rw [LinearMap.adjoint_inner_right]; exact hsym

/-- **Extended multiplier representation for Dirac structures.** -/
theorem exists_extendedRelation_of_isDirac
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hD : calM.IsDiracRelation) :
    ∃ (G : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relKer)) 𝕜) (M : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G) = ⊥ ∧ M = -Mᴴ ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ),
          Matrix.toEuclideanLin M e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ)) ∧
        calM = extendedRelation M G := by
  have : CompleteSpace calM.relRange := FiniteDimensional.completeSpace 𝕜 calM.relRange
  obtain ⟨G, M, hG, _, hinv, hMx, hcalM⟩ :=
    exists_extendedRelation_core hD.relRange_eq_relKer_orthogonal
  refine ⟨G, M, hG, ?_, hinv, hcalM⟩
  apply Matrix.toEuclideanLin.injective
  rw [map_neg, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  have hp := (SetLike.ext_iff.mp (Submodule.isDiracRelation_iff.mp hD) _).mp (hMx y).1
  have hskew := Submodule.mem_relAdj.mp (Submodule.mem_relNeg.mp hp) _ (hMx x).1
  dsimp only at hskew
  rw [inner_neg_left, inner_starProjection_left_eq_of_mem _ (hMx x).2,
    inner_starProjection_eq_of_mem _ (hMx y).2] at hskew
  rw [LinearMap.neg_apply, inner_neg_right, LinearMap.adjoint_inner_right, ← hskew, neg_neg]

/-- **Extended multiplier representation for Lagrange structures.** -/
theorem exists_extendedRelation_of_isLagrange
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hL : calM.IsLagrangeRelation) :
    ∃ (G : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relKer)) 𝕜) (M : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G) = ⊥ ∧ M = Mᴴ ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ),
          Matrix.toEuclideanLin M e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ)) ∧
        calM = extendedRelation M G := by
  obtain ⟨G, M, hG, _, hinv, hMx, hcalM⟩ :=
    exists_extendedRelation_core hL.relRange_eq_relKer_orthogonal
  exact ⟨G, M, hG, isHermitian_of_isLagrange_core hL hMx, hinv, hcalM⟩

/-- **Extended multiplier representation for maximal resistive structures.** -/
theorem exists_extendedRelation_of_isMaximalResistive
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hR : calM.IsMaximalResistiveRelation) :
    ∃ (G : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relKer)) 𝕜) (M : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G) = ⊥ ∧ (M = Mᴴ ∧ (-M).PosSemidef) ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ),
          Matrix.toEuclideanLin M e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ)) ∧
        calM = extendedRelation M G := by
  have : CompleteSpace calM.relRange := FiniteDimensional.completeSpace 𝕜 calM.relRange
  obtain ⟨G, M, hG, _, hinv, hMx, hcalM⟩ :=
    exists_extendedRelation_core hR.relRange_eq_relKer_orthogonal
  have hsym := isHermitian_of_isLagrange_core hR.isLagrangeRelation hMx
  have hR_le := (Submodule.isResistiveRelation_iff.mp
    (Submodule.isMaximalResistiveRelation_iff.mp hR).1).2
  have hpsd : (-M).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, ← hsym], fun v ↦ ?_⟩
    let x : EuclideanSpace 𝕜 (Fin N) := WithLp.toLp 2 v
    have hle := hR_le _ (hMx x).1; dsimp only at hle
    rw [inner_starProjection_left_eq_of_mem _ (hMx x).2,
      inner_eq_star_dotProduct_left, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply] at hle
    simpa [x, Matrix.neg_mulVec, dotProduct_neg] using neg_nonneg.mpr hle
  exact ⟨G, M, hG, ⟨hsym, hpsd⟩, hinv, hcalM⟩

/-- **Extended multiplier representation for maximal monotone structures.** -/
theorem exists_extendedRelation_of_isMaximalMonotone
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hM : calM.IsMaximalMonotoneRelation) :
    ∃ (G : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relKer)) 𝕜) (M : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G) = ⊥ ∧ (M + Mᴴ).PosSemidef ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ),
          Matrix.toEuclideanLin M e ∈ LinearMap.ker (Matrix.toEuclideanLin Gᴴ)) ∧
        calM = extendedRelation M G := by
  have : CompleteSpace calM.relRange := FiniteDimensional.completeSpace 𝕜 calM.relRange
  obtain ⟨G, M, hG, _, hinv, hMx, hcalM⟩ :=
    exists_extendedRelation_core hM.relRange_eq_relKer_orthogonal
  have hM_re := Submodule.isMonotoneRelation_iff.mp
    (Submodule.isMaximalMonotoneRelation_iff.mp hM).1
  refine ⟨G, M, hG, ?_, hinv, hcalM⟩
  rw [posSemidef_add_conjTranspose_iff_re_nonneg]; intro v
  let x : EuclideanSpace 𝕜 (Fin N) := WithLp.toLp 2 v
  have hre := hM_re _ (hMx x).1; dsimp only at hre
  rwa [inner_starProjection_left_eq_of_mem _ (hMx x).2,
    inner_eq_star_dotProduct_left, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply] at hre

/-- When `Matrix.toEuclideanLin G` has trivial kernel, `G.pinv * G = 1`. -/
theorem pinv_mul_self_of_ker_toEuclideanLin_eq_bot {G : Matrix (Fin N) (Fin l) 𝕜}
    (hG : LinearMap.ker (Matrix.toEuclideanLin G) = ⊥) : G.pinv * G = 1 := by
  have hinj := (mulVec_injective_iff_ker_toEuclideanLin_eq_bot G).mpr hG
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective G).mpr hinj)
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Coordinate uniqueness in `extendedRelation M G` via any left inverse `G_dag * G = 1`: if
`p = (M e - G lam, e)`, then `e = p.2` and `lam = G_dag (M p.2 - p.1)`. -/
theorem extendedRelation_coords_unique {M : Matrix (Fin N) (Fin N) 𝕜}
    {G : Matrix (Fin N) (Fin l) 𝕜} {G_dag : Matrix (Fin l) (Fin N) 𝕜} (hG_dag : G_dag * G = 1)
    {p : EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N)}
    {e : EuclideanSpace 𝕜 (Fin N)} {lam : EuclideanSpace 𝕜 (Fin l)}
    (hp : p = (Matrix.toEuclideanLin M e - Matrix.toEuclideanLin G lam, e)) :
    e = p.2 ∧ lam = Matrix.toEuclideanLin G_dag (Matrix.toEuclideanLin M p.2 - p.1) := by
  have he : e = p.2 := (congrArg Prod.snd hp).symm
  have hp1 : p.1 = Matrix.toEuclideanLin M p.2 - Matrix.toEuclideanLin G lam := by
    simpa [he] using congrArg Prod.fst hp
  have hGlam : Matrix.toEuclideanLin M p.2 - p.1 = Matrix.toEuclideanLin G lam := by
    rw [hp1, sub_sub_cancel]
  have hmul : Matrix.toEuclideanLin G_dag (Matrix.toEuclideanLin G lam) = lam :=
    PiLp.ext fun i ↦ by
      simpa [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec] using
        congrFun (congrArg (· *ᵥ lam.ofLp) hG_dag) i
  exact ⟨he, by rw [hGlam, hmul]⟩

/-- If `p ∈ extendedRelation M G` and `ker (toEuclideanLin G) = ⊥`, there exists a unique
multiplier `lam` with `p.1 = M p.2 - G lam`, namely `G.pinv (M p.2 - p.1)`. -/
theorem existsUnique_lam_of_mem_extendedRelation {M : Matrix (Fin N) (Fin N) 𝕜}
    {G : Matrix (Fin N) (Fin l) 𝕜} (hG : LinearMap.ker (Matrix.toEuclideanLin G) = ⊥)
    {p : EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N)} (hp : p ∈ extendedRelation M G) :
    ∃! lam : EuclideanSpace 𝕜 (Fin l),
      p.1 = Matrix.toEuclideanLin M p.2 - Matrix.toEuclideanLin G lam ∧
        lam = Matrix.toEuclideanLin G.pinv (Matrix.toEuclideanLin M p.2 - p.1) := by
  obtain ⟨_, lam₀, hlam₀⟩ := mem_extendedRelation.mp hp
  have hpinv := pinv_mul_self_of_ker_toEuclideanLin_eq_bot hG
  have hcoord := (extendedRelation_coords_unique hpinv (Prod.ext hlam₀ rfl)).2
  exact ⟨lam₀, ⟨hlam₀, hcoord⟩, fun lam ⟨hlam, _⟩ ↦
    (extendedRelation_coords_unique hpinv (Prod.ext hlam rfl)).2.trans hcoord.symm⟩

private lemma exists_inv_extendedRelation_of_pred
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    {Pred : Matrix (Fin N) (Fin N) 𝕜 → Prop}
    (hex : ∃ (G₀ : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relInv.relKer)) 𝕜)
      (M_hat : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G₀) = ⊥ ∧ Pred M_hat ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ),
          Matrix.toEuclideanLin M_hat e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ)) ∧
        calM.relInv = extendedRelation M_hat G₀) :
    ∃ (G_hat : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relIndet)) 𝕜)
      (M_hat : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G_hat) = ⊥ ∧ Pred M_hat ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ),
          Matrix.toEuclideanLin M_hat e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ)) ∧
        calM = (extendedRelation M_hat G_hat).relInv := by
  obtain ⟨G₀, M_hat, hG₀, hM, hinv₀, hcalM⟩ := hex
  have hdim : Module.finrank 𝕜 calM.relInv.relKer = Module.finrank 𝕜 calM.relIndet := by
    rw [Submodule.relKer_relInv]
  let e := finCongr hdim; let G_hat := G₀.submatrix id e.symm
  have hGH : LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ) =
      LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ) := by
    ext x; simp only [G_hat, LinearMap.mem_ker, PiLp.ext_iff, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, WithLp.ofLp_zero, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    exact ⟨fun h j ↦ by simpa using h (e j), fun h k ↦ h (e.symm k)⟩
  have hG : LinearMap.ker (Matrix.toEuclideanLin G_hat) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun z hz ↦ by
      rw [LinearMap.mem_ker, toEuclideanLin_submatrix_cols] at hz
      have h0 := (Submodule.mem_bot 𝕜).mp (hG₀ ▸ LinearMap.mem_ker.mpr hz)
      exact PiLp.ext fun k ↦ by simpa using congrFun (congrArg WithLp.ofLp h0) (e.symm k)
  have hext : extendedRelation M_hat G_hat = extendedRelation M_hat G₀ := by
    ext ⟨f, x⟩; simp only [mem_extendedRelation]
    have hx0 : Matrix.toEuclideanLin G_hatᴴ x = 0 ↔ Matrix.toEuclideanLin G₀ᴴ x = 0 := by
      simpa only [LinearMap.mem_ker] using SetLike.ext_iff.mp hGH x
    refine and_congr hx0 ⟨fun ⟨lam, hlam⟩ ↦ ⟨WithLp.toLp 2 (lam.ofLp ∘ e), ?_⟩,
      fun ⟨mu, hmu⟩ ↦ ⟨WithLp.toLp 2 (mu.ofLp ∘ e.symm), ?_⟩⟩
    · rwa [toEuclideanLin_submatrix_cols] at hlam
    · have hmu' : WithLp.toLp 2 ((WithLp.toLp 2 (mu.ofLp ∘ e.symm)).ofLp ∘ e) = mu :=
        PiLp.ext fun j ↦ by simp
      rw [toEuclideanLin_submatrix_cols, hmu', hmu]
  exact ⟨G_hat, M_hat, hG, hM, fun x hx ↦ hGH.symm ▸ hinv₀ x (hGH ▸ hx),
    by rw [hext, ← hcalM, Submodule.relInv_relInv]⟩

/-- Inverse extended multiplier representation for Dirac structures via `calM.relInv`. -/
theorem exists_inv_extendedRelation_of_isDirac
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hD : calM.IsDiracRelation) :
    ∃ (G_hat : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relIndet)) 𝕜)
      (M_hat : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G_hat) = ⊥ ∧ M_hat = -M_hatᴴ ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ),
          Matrix.toEuclideanLin M_hat e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ)) ∧
        calM = (extendedRelation M_hat G_hat).relInv :=
  exists_inv_extendedRelation_of_pred
    (exists_extendedRelation_of_isDirac (Submodule.isDiracRelation_relInv_iff.mpr hD))

/-- Inverse extended multiplier representation for Lagrange structures via `calM.relInv`. -/
theorem exists_inv_extendedRelation_of_isLagrange
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hL : calM.IsLagrangeRelation) :
    ∃ (G_hat : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relIndet)) 𝕜)
      (M_hat : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G_hat) = ⊥ ∧ M_hat = M_hatᴴ ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ),
          Matrix.toEuclideanLin M_hat e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ)) ∧
        calM = (extendedRelation M_hat G_hat).relInv :=
  exists_inv_extendedRelation_of_pred
    (exists_extendedRelation_of_isLagrange (Submodule.isLagrangeRelation_relInv_iff.mpr hL))

/-- Inverse extended multiplier representation for maximal resistive structures via
`calM.relInv`. -/
theorem exists_inv_extendedRelation_of_isMaximalResistive
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hR : calM.IsMaximalResistiveRelation) :
    ∃ (G_hat : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relIndet)) 𝕜)
      (M_hat : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G_hat) = ⊥ ∧
        (M_hat = M_hatᴴ ∧ (-M_hat).PosSemidef) ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ),
          Matrix.toEuclideanLin M_hat e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ)) ∧
        calM = (extendedRelation M_hat G_hat).relInv :=
  exists_inv_extendedRelation_of_pred (exists_extendedRelation_of_isMaximalResistive
    (Submodule.isMaximalResistiveRelation_relInv_iff.mpr hR))

/-- Inverse extended multiplier representation for maximal monotone structures via
`calM.relInv`. -/
theorem exists_inv_extendedRelation_of_isMaximalMonotone
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N) × EuclideanSpace 𝕜 (Fin N))}
    (hM_rel : calM.IsMaximalMonotoneRelation) :
    ∃ (G_hat : Matrix (Fin N) (Fin (Module.finrank 𝕜 calM.relIndet)) 𝕜)
      (M_hat : Matrix (Fin N) (Fin N) 𝕜),
      LinearMap.ker (Matrix.toEuclideanLin G_hat) = ⊥ ∧
        (M_hat + M_hatᴴ).PosSemidef ∧
        (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ),
          Matrix.toEuclideanLin M_hat e ∈ LinearMap.ker (Matrix.toEuclideanLin G_hatᴴ)) ∧
        calM = (extendedRelation M_hat G_hat).relInv :=
  exists_inv_extendedRelation_of_pred (exists_extendedRelation_of_isMaximalMonotone
    (Submodule.isMaximalMonotoneRelation_relInv_iff.mpr hM_rel))

end ExtendedRelation

end Papers.arxiv_2305_08270
