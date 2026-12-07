module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v3),
   https://arxiv.org/abs/2311.11320v3, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11320.Defs
public import Papers.arxiv_2311_11320.GammaAndBoxDirac
public import Papers.arxiv_2311_11320.OneDimAsymAdj

/-!
# Higher-Dimensional Product Lattice Dirac Zero-Mode Theorems

$D$-dimensional Cartesian-product lattice digraphs $G = G_1 \Box \cdots \Box G_D$ built from
periodic cycle digraphs $D_{\mathrm{c}}$ and open simple directed paths $D_{\mathrm{p}}$, their
exact closed-form naive Dirac zero-mode count across all factor vertex parities, the maximal-parity
Betti-product identity, the universal upper bound $2^d$ in terms of the number $d$ of periodic
dimensions, minimum zero-mode bounds with odd-cycle attainment, and 2D torus, disk, and cylinder
examples from Jun Yumoto and Tatsuhiro Misumi, *"Equivalence of lattice operators and graph
matrices"* (`arXiv:2311.11320v3`), under standard Lean axioms.

## Main declarations

- `factorDigraph`, `factorSimpleGraph`, `factorUnitaryMatrix`, `factorMomentum`,
  `IsValidFactorSizes`, `IsMaximalZeroModeParity`, `productLatticeDigraph`, `productLatticeGraph`,
  `periodicDimCount`, `prod_bettiZero_add_cyclomaticNumber_factorSimpleGraph`.
- `evenCycleDims`, `oddCycleDims`, `evenPathDims`, `oddPathDims`,
  `finrank_ker_naiveDiracMatrix_product`, `card_mul_gammaRank_sub_rank_naiveDiracMatrix_product`,
  `gammaRank_dvd_finrank_ker_naiveDiracMatrix`.
- `card_mul_gammaRank_sub_rank_naiveDiracMatrix_eq_prod_betti`,
  `finrank_ker_naiveDiracMatrix_eq_gammaRank_mul_two_pow`,
  `div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow`,
  `card_mul_gammaRank_sub_rank_naiveDiracMatrix_le_prod_betti`,
  `finrank_ker_naiveDiracMatrix_le_gammaRank_mul_two_pow`,
  `div_gammaRank_finrank_ker_naiveDiracMatrix_le_two_pow`,
  `min_bound_card_mul_gammaRank_sub_rank_naiveDiracMatrix`,
  `min_bound_div_gammaRank_finrank_ker_naiveDiracMatrix`,
  `div_gammaRank_finrank_ker_naiveDiracMatrix_torus2D_nonHermitian`.

## Source correspondence

- `draft_lesson.tex`: Section 3.2.3, Eq. (`\ref{eq:D-dim_graph}`),
  Figure 5, Theorem 5, Theorem 6
  (lines 873–1154), and Appendix A.2 (, Eqs. (A5)–(A14), lines 1496–1611).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11320

open Finset Function Matrix
open scoped Matrix Kronecker

/-! ### 1. Product Lattice Digraphs, Underlying Simple Graphs, and Factor Diagonalization -/

section ProductLatticeCarriers

/-- One-dimensional lattice factor digraph: `Digraph.directedCycle N` when `b = true` (periodic
boundary conditions) and `Digraph.orientedPath N` when `b = false` (open boundary conditions). -/
def factorDigraph (b : Bool) (N : ℕ) : Digraph (Fin N) :=
  if b then Digraph.directedCycle N else Digraph.orientedPath N

theorem factorDigraph_def (b : Bool) (N : ℕ) :
    factorDigraph b N = if b then Digraph.directedCycle N else Digraph.orientedPath N := by rfl
@[simp, grind =] theorem factorDigraph_true (N : ℕ) :
    factorDigraph true N = Digraph.directedCycle N := by rfl
@[simp, grind =] theorem factorDigraph_false (N : ℕ) :
    factorDigraph false N = Digraph.orientedPath N := by rfl
theorem factorDigraph_adj {b : Bool} {N : ℕ} {i j : Fin N} :
    (factorDigraph b N).Adj i j ↔
      if b then (Digraph.directedCycle N).Adj i j else (Digraph.orientedPath N).Adj i j := by
  cases b <;> rfl
theorem factorDigraph_adj_iff {b : Bool} {N : ℕ} {i j : Fin N} :
    (factorDigraph b N).Adj i j ↔
      if b then (i.val + 1) % N = j.val else i.val + 1 = j.val := by
  cases b <;> simp [Digraph.directedCycle_adj, Digraph.orientedPath_adj]

/-- Decidable adjacency instance for `factorDigraph b N`. -/
instance instDecidableRelFactorDigraphAdj (b : Bool) (N : ℕ) :
    DecidableRel (factorDigraph b N).Adj :=
  fun _ _ ↦ decidable_of_iff _ factorDigraph_adj_iff.symm

/-- Underlying undirected one-dimensional lattice factor graph: `SimpleGraph.cycleGraph N` when
`b = true` and `SimpleGraph.pathGraph N` when `b = false`. -/
def factorSimpleGraph (b : Bool) (N : ℕ) : SimpleGraph (Fin N) :=
  if b then SimpleGraph.cycleGraph N else SimpleGraph.pathGraph N

theorem factorSimpleGraph_def (b : Bool) (N : ℕ) :
    factorSimpleGraph b N = if b then SimpleGraph.cycleGraph N else SimpleGraph.pathGraph N := by
  rfl
@[simp, grind =] theorem factorSimpleGraph_true (N : ℕ) :
    factorSimpleGraph true N = SimpleGraph.cycleGraph N := by rfl
@[simp, grind =] theorem factorSimpleGraph_false (N : ℕ) :
    factorSimpleGraph false N = SimpleGraph.pathGraph N := by rfl
theorem factorSimpleGraph_adj {b : Bool} {N : ℕ} {i j : Fin N} :
    (factorSimpleGraph b N).Adj i j ↔
      if b then (SimpleGraph.cycleGraph N).Adj i j else (SimpleGraph.pathGraph N).Adj i j := by
  cases b <;> rfl

/-- Decidable adjacency instance for `factorSimpleGraph b N`. -/
instance instDecidableRelFactorSimpleGraphAdj (b : Bool) (N : ℕ) :
    DecidableRel (factorSimpleGraph b N).Adj :=
  fun _ _ ↦ decidable_of_iff _ factorSimpleGraph_adj.symm

/-- Unitary matrix diagonalizing the anti-symmetrized adjacency matrix of `factorDigraph b N`:
`cycleUnitaryMatrix N` when `b = true` and `pathUnitaryMatrix N` when `b = false`. -/
noncomputable def factorUnitaryMatrix (b : Bool) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  if b then cycleUnitaryMatrix N else pathUnitaryMatrix N

theorem factorUnitaryMatrix_def (b : Bool) (N : ℕ) :
    factorUnitaryMatrix b N = if b then cycleUnitaryMatrix N else pathUnitaryMatrix N := by rfl
@[simp, grind =] theorem factorUnitaryMatrix_true (N : ℕ) :
    factorUnitaryMatrix true N = cycleUnitaryMatrix N := by rfl
@[simp, grind =] theorem factorUnitaryMatrix_false (N : ℕ) :
    factorUnitaryMatrix false N = pathUnitaryMatrix N := by rfl

/-- Discrete lattice momentum eigenvalue parameter on `factorDigraph b N`: `cycleMomentum N` when
`b = true` and `pathMomentum N` when `b = false`. -/
noncomputable def factorMomentum (b : Bool) (N : ℕ) (m : Fin N) : ℝ :=
  if b then cycleMomentum N m else pathMomentum N m

theorem factorMomentum_def (b : Bool) (N : ℕ) (m : Fin N) :
    factorMomentum b N m = if b then cycleMomentum N m else pathMomentum N m := by rfl
@[simp, grind =] theorem factorMomentum_true (N : ℕ) :
    factorMomentum true N = cycleMomentum N := by rfl
@[simp, grind =] theorem factorMomentum_false (N : ℕ) :
    factorMomentum false N = pathMomentum N := by rfl

/-- Standing vertex-count non-degeneracy condition for a $D$-dimensional product lattice: each
cycle factor has at least $3$ vertices and each path factor has at least $2$ vertices. -/
def IsValidFactorSizes {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) : Prop :=
  ∀ μ : Fin D, if isCycle μ then 3 ≤ N μ else 2 ≤ N μ

theorem isValidFactorSizes_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    IsValidFactorSizes isCycle N = ∀ μ : Fin D, if isCycle μ then 3 ≤ N μ else 2 ≤ N μ := by rfl
@[simp, grind =] theorem isValidFactorSizes_iff {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} :
    IsValidFactorSizes isCycle N ↔ ∀ μ : Fin D, if isCycle μ then 3 ≤ N μ else 2 ≤ N μ := by rfl

/-- Maximal zero-mode vertex-parity condition on a $D$-dimensional product lattice: every periodic
cycle factor has even vertex count and every open path factor has odd vertex count. -/
def IsMaximalZeroModeParity {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) : Prop :=
  ∀ μ : Fin D, if isCycle μ then Even (N μ) else Odd (N μ)

theorem isMaximalZeroModeParity_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    IsMaximalZeroModeParity isCycle N =
      ∀ μ : Fin D, if isCycle μ then Even (N μ) else Odd (N μ) := by rfl
@[simp, grind =] theorem isMaximalZeroModeParity_iff {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} :
    IsMaximalZeroModeParity isCycle N ↔
      ∀ μ : Fin D, if isCycle μ then Even (N μ) else Odd (N μ) := by rfl

/-- The $D$-dimensional Cartesian-product lattice digraph $G = G_1 \Box \cdots \Box G_D$ with
$G_\mu \in \{D_{\mathrm{c}}, D_{\mathrm{p}}\}$. -/
def productLatticeDigraph {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    Digraph (∀ μ : Fin D, Fin (N μ)) :=
  digraphPiBoxProd (fun μ ↦ factorDigraph (isCycle μ) (N μ))

theorem productLatticeDigraph_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    productLatticeDigraph isCycle N =
      digraphPiBoxProd (fun μ ↦ factorDigraph (isCycle μ) (N μ)) := by rfl
@[simp, grind =] theorem productLatticeDigraph_adj {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} {x y : ∀ μ : Fin D, Fin (N μ)} :
    (productLatticeDigraph isCycle N).Adj x y ↔
      ∃ μ, (factorDigraph (isCycle μ) (N μ)).Adj (x μ) (y μ) ∧ ∀ ν, ν ≠ μ → x ν = y ν := by
  rw [productLatticeDigraph_def, digraphPiBoxProd_adj]

/-- Decidable adjacency instance for `productLatticeDigraph isCycle N`. -/
instance instDecidableRelProductLatticeDigraphAdj {D : ℕ} (isCycle : Fin D → Bool)
    (N : Fin D → ℕ) : DecidableRel (productLatticeDigraph isCycle N).Adj :=
  fun _ _ ↦ decidable_of_iff _ productLatticeDigraph_adj.symm

/-- The underlying undirected $D$-dimensional Cartesian-product lattice graph
$\Box_{\mu = 1}^D G_\mu$. -/
def productLatticeGraph {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    SimpleGraph (∀ μ : Fin D, Fin (N μ)) :=
  SimpleGraph.piBoxProd (fun μ ↦ factorSimpleGraph (isCycle μ) (N μ))

theorem productLatticeGraph_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    productLatticeGraph isCycle N =
      SimpleGraph.piBoxProd (fun μ ↦ factorSimpleGraph (isCycle μ) (N μ)) := by rfl
@[simp, grind =] theorem productLatticeGraph_adj {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} {x y : ∀ μ : Fin D, Fin (N μ)} :
    (productLatticeGraph isCycle N).Adj x y ↔
      ∃ μ, (factorSimpleGraph (isCycle μ) (N μ)).Adj (x μ) (y μ) ∧ ∀ ν, ν ≠ μ → x ν = y ν := by
  rw [productLatticeGraph_def, SimpleGraph.piBoxProd_adj]

/-- Number $d = |\{\mu \mid G_\mu = D_{\mathrm{c}}\}|$ of periodic cycle dimensions. -/
def periodicDimCount {D : ℕ} (isCycle : Fin D → Bool) : ℕ :=
  (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)).card

theorem periodicDimCount_def {D : ℕ} (isCycle : Fin D → Bool) :
    periodicDimCount isCycle =
      (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)).card := by rfl

/-- The number of periodic cycle dimensions satisfies $d \le D$. -/
theorem periodicDimCount_le {D : ℕ} (isCycle : Fin D → Bool) :
    periodicDimCount isCycle ≤ D := by
  rw [periodicDimCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Each valid 1D lattice factor digraph is an orientation of its underlying simple graph. -/
theorem isOrientationOf_factorDigraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) (μ : Fin D) :
    (factorDigraph (isCycle μ) (N μ)).IsOrientationOf (factorSimpleGraph (isCycle μ) (N μ)) := by
  have hμ := isValidFactorSizes_iff.mp hN μ
  cases hc : isCycle μ <;> simp only [hc] at hμ ⊢
  · simpa using isOrientationOf_orientedPath (N μ)
  · exact isOrientationOf_directedCycle (by simpa using hμ)

/-- Each valid 1D lattice factor graph is connected. -/
theorem connected_factorSimpleGraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) (μ : Fin D) :
    (factorSimpleGraph (isCycle μ) (N μ)).Connected := by
  have hμ := isValidFactorSizes_iff.mp hN μ
  cases hc : isCycle μ <;> simp only [hc] at hμ ⊢
  · exact connected_pathGraph_of_one_le (by simp at hμ; omega)
  · exact connected_cycleGraph (by simpa using hμ)

/-- Each valid 1D lattice factor graph has zeroth Betti number $\beta_0(G_\mu) = 1$. -/
theorem bettiZero_factorSimpleGraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) (μ : Fin D) :
    bettiZero (factorSimpleGraph (isCycle μ) (N μ)) = 1 :=
  bettiZero_eq_one_of_connected (connected_factorSimpleGraph hN μ)

/-- First Betti (cyclomatic) number of each valid 1D factor graph: $1$ for a cycle factor and $0$
for a path factor. -/
theorem cyclomaticNumber_factorSimpleGraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) (μ : Fin D) :
    (factorSimpleGraph (isCycle μ) (N μ)).cyclomaticNumber = if isCycle μ then 1 else 0 := by
  have hcongr {G₁ G₂ : SimpleGraph (Fin (N μ))} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
      (hG : G₁ = G₂) : G₁.cyclomaticNumber = G₂.cyclomaticNumber := by
    subst hG; exact congrArg (@SimpleGraph.cyclomaticNumber _ G₁ _) (Subsingleton.elim _ _)
  have hμ := isValidFactorSizes_iff.mp hN μ
  cases hc : isCycle μ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcongr (factorSimpleGraph_false (N μ)), cyclomaticNumber_pathGraph]
  · simp only [hc, ↓reduceIte] at hμ ⊢
    rw [hcongr (factorSimpleGraph_true (N μ)), cyclomaticNumber_cycleGraph hμ]

/-- Sum of Betti numbers $\beta_0(G_\mu) + \beta_1(G_\mu)$ of each valid 1D factor graph: $2$ for
a cycle factor and $1$ for a path factor. -/
theorem bettiZero_add_cyclomaticNumber_factorSimpleGraph {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N) (μ : Fin D) :
    bettiZero (factorSimpleGraph (isCycle μ) (N μ)) +
      (factorSimpleGraph (isCycle μ) (N μ)).cyclomaticNumber =
      if isCycle μ then 2 else 1 := by
  rw [bettiZero_factorSimpleGraph hN μ, cyclomaticNumber_factorSimpleGraph hN μ]
  cases isCycle μ <;> rfl

/-- Product of 1D factor Betti sums: $\prod_{\mu = 1}^D (\beta_0(G_\mu) + \beta_1(G_\mu)) = 2^d$,
where $d$ is `periodicDimCount isCycle`. -/
theorem prod_bettiZero_add_cyclomaticNumber_factorSimpleGraph {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N) :
    (∏ μ : Fin D, (bettiZero (factorSimpleGraph (isCycle μ) (N μ)) +
      (factorSimpleGraph (isCycle μ) (N μ)).cyclomaticNumber)) =
      2 ^ periodicDimCount isCycle := by
  simp_rw [bettiZero_add_cyclomaticNumber_factorSimpleGraph hN]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, periodicDimCount_def]

/-- For valid factor sizes, `productLatticeDigraph` is an orientation of `productLatticeGraph`. -/
theorem isOrientationOf_productLatticeDigraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) :
    (productLatticeDigraph isCycle N).IsOrientationOf (productLatticeGraph isCycle N) := by
  rw [productLatticeDigraph_def, productLatticeGraph_def]
  exact isOrientationOf_digraphPiBoxProd (isOrientationOf_factorDigraph hN)

/-- For valid factor sizes, `productLatticeGraph` is connected. -/
theorem connected_productLatticeGraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) :
    (productLatticeGraph isCycle N).Connected := by
  rw [productLatticeGraph_def]
  exact SimpleGraph.Connected.piBoxProd (connected_factorSimpleGraph hN)

/-- For valid factor sizes, `productLatticeGraph` has zeroth Betti number $\beta_0(G) = 1$. -/
theorem bettiZero_productLatticeGraph {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) :
    bettiZero (productLatticeGraph isCycle N) = 1 :=
  bettiZero_eq_one_of_connected (connected_productLatticeGraph hN)

/-- Sum of directional Kronecker lifts of 1D anti-symmetrized adjacency matrices equals the
anti-symmetrized adjacency matrix of `productLatticeDigraph`. -/
theorem sum_piDirectionalLift_antiSymmAdjMatrix_productLatticeDigraph {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (R : Type*) [Ring R] :
    (∑ μ : Fin D, piDirectionalLift μ (antiSymmAdjMatrix (factorDigraph (isCycle μ) (N μ)) R)) =
      antiSymmAdjMatrix (productLatticeDigraph isCycle N) R := by
  rw [productLatticeDigraph_def]
  exact sum_piDirectionalLift_antiSymmAdjMatrix
    (fun μ ↦ (isOrientationOf_factorDigraph hN μ).isOriented.isLoopless) R

/-- Unitarity of `factorUnitaryMatrix b N` for every boundary condition `b` and size `N`. -/
theorem conjTranspose_factorUnitaryMatrix_mul_self (b : Bool) (N : ℕ) :
    (factorUnitaryMatrix b N)ᴴ * factorUnitaryMatrix b N = 1 := by
  cases b
  · exact conjTranspose_pathUnitaryMatrix_mul_self N
  · exact conjTranspose_cycleUnitaryMatrix_mul_self N

/-- Unitary diagonalization $U_\mu^\dagger A_{\mathrm{as}}(G_\mu) U_\mu = \mathrm{diag}(2 i k_\mu)$
for every valid 1D lattice factor. -/
theorem conjTranspose_mul_antiSymmAdjMatrix_factorDigraph_mul {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N) (μ : Fin D) :
    (factorUnitaryMatrix (isCycle μ) (N μ))ᴴ *
      antiSymmAdjMatrix (factorDigraph (isCycle μ) (N μ)) ℂ *
      factorUnitaryMatrix (isCycle μ) (N μ) =
      Matrix.diagonal (fun m_μ : Fin (N μ) ↦
        (2 * Complex.I) * (factorMomentum (isCycle μ) (N μ) m_μ : ℂ)) := by
  have hμ := isValidFactorSizes_iff.mp hN μ
  cases hc : isCycle μ <;> simp only [hc] at hμ ⊢
  · simpa using conjTranspose_mul_antiSymmAdjMatrix_orientedPath_mul (N μ)
  · simpa using conjTranspose_mul_antiSymmAdjMatrix_directedCycle_mul (by simpa using hμ)

/-- Number of zero-momentum modes $k_\mu(m_\mu) = 0$ on the $\mu$-th 1D lattice factor: $2$ for an
even cycle, $1$ for an odd cycle, $1$ for an odd path, and $0$ for an even path. -/
theorem card_filter_factorMomentum_eq_zero {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) (μ : Fin D)
    [DecidablePred (fun m_μ : Fin (N μ) ↦ factorMomentum (isCycle μ) (N μ) m_μ = 0)] :
    (Finset.univ.filter (fun m_μ : Fin (N μ) ↦ factorMomentum (isCycle μ) (N μ) m_μ = 0)).card =
      if isCycle μ then (if Even (N μ) then 2 else 1) else (if Odd (N μ) then 1 else 0) := by
  have hμ := isValidFactorSizes_iff.mp hN μ
  by_cases hc : isCycle μ = true
  · simp only [hc, ↓reduceIte] at hμ; conv_rhs => simp only [hc, ↓reduceIte]
    let m₀ : Fin (N μ) := ⟨0, by omega⟩
    split_ifs with hEven
    · obtain ⟨k, hk⟩ := hEven; let m₁ : Fin (N μ) := ⟨k, by omega⟩
      have hset : (Finset.univ.filter (fun m : Fin (N μ) ↦
          factorMomentum (isCycle μ) (N μ) m = 0)) = {m₀, m₁} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, factorMomentum_true,
          cycleMomentum_eq_zero_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, m₀, m₁]
        omega
      rw [hset, Finset.card_pair]
      intro heq; rw [Fin.ext_iff] at heq; simp only [m₀, m₁] at heq; omega
    · have hset : (Finset.univ.filter (fun m : Fin (N μ) ↦
          factorMomentum (isCycle μ) (N μ) m = 0)) = {m₀} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, factorMomentum_true,
          cycleMomentum_eq_zero_iff, Finset.mem_singleton, Fin.ext_iff, m₀]
        exact ⟨fun h ↦ h.elim id fun h2 ↦ False.elim (hEven ⟨m.val, by omega⟩), Or.inl⟩
      rw [hset, Finset.card_singleton]
  · have hcf : isCycle μ = false := Bool.eq_false_iff.mpr hc
    conv_rhs => simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hOdd
    · obtain ⟨k, hk⟩ := hOdd; let m₀ : Fin (N μ) := ⟨k, by omega⟩
      have hset : (Finset.univ.filter (fun m : Fin (N μ) ↦
          factorMomentum (isCycle μ) (N μ) m = 0)) = {m₀} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcf, factorMomentum_false,
          pathMomentum_eq_zero_iff, Finset.mem_singleton, Fin.ext_iff, m₀]; omega
      rw [hset, Finset.card_singleton]
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hOdd
      have hset : (Finset.univ.filter (fun m : Fin (N μ) ↦
          factorMomentum (isCycle μ) (N μ) m = 0)) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcf, factorMomentum_false,
          pathMomentum_eq_zero_iff, Finset.notMem_empty, iff_false]; omega
      rw [hset, Finset.card_empty]

end ProductLatticeCarriers

/-! ### 2. Four Parity Dimension Index Sets and Exact Closed-Form Zero-Mode Count -/

section ParitySetsAndClosedForm

/-- Set $S_{\mathrm{c}}^{\mathrm{even}}$ of periodic cycle dimensions with even vertex count. -/
def evenCycleDims {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) : Finset (Fin D) :=
  Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true ∧ Even (N μ))

theorem evenCycleDims_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    evenCycleDims isCycle N =
      Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true ∧ Even (N μ)) := by rfl
@[simp, grind =] theorem mem_evenCycleDims_iff {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} {μ : Fin D} :
    μ ∈ evenCycleDims isCycle N ↔ isCycle μ = true ∧ Even (N μ) := by simp [evenCycleDims_def]

/-- Set $S_{\mathrm{c}}^{\mathrm{odd}}$ of periodic cycle dimensions with odd vertex count. -/
def oddCycleDims {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) : Finset (Fin D) :=
  Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true ∧ Odd (N μ))

theorem oddCycleDims_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    oddCycleDims isCycle N =
      Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true ∧ Odd (N μ)) := by rfl
@[simp, grind =] theorem mem_oddCycleDims_iff {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} {μ : Fin D} :
    μ ∈ oddCycleDims isCycle N ↔ isCycle μ = true ∧ Odd (N μ) := by simp [oddCycleDims_def]

/-- Set $S_{\mathrm{p}}^{\mathrm{even}}$ of open path dimensions with even vertex count. -/
def evenPathDims {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) : Finset (Fin D) :=
  Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = false ∧ Even (N μ))

theorem evenPathDims_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    evenPathDims isCycle N =
      Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = false ∧ Even (N μ)) := by rfl
@[simp, grind =] theorem mem_evenPathDims_iff {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} {μ : Fin D} :
    μ ∈ evenPathDims isCycle N ↔ isCycle μ = false ∧ Even (N μ) := by simp [evenPathDims_def]

/-- Set $S_{\mathrm{p}}^{\mathrm{odd}}$ of open path dimensions with odd vertex count. -/
def oddPathDims {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) : Finset (Fin D) :=
  Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = false ∧ Odd (N μ))

theorem oddPathDims_def {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    oddPathDims isCycle N =
      Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = false ∧ Odd (N μ)) := by rfl
@[simp, grind =] theorem mem_oddPathDims_iff {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} {μ : Fin D} :
    μ ∈ oddPathDims isCycle N ↔ isCycle μ = false ∧ Odd (N μ) := by simp [oddPathDims_def]

/-- Partition of periodic dimensions by vertex parity:
$|S_{\mathrm{c}}^{\mathrm{even}}| + |S_{\mathrm{c}}^{\mathrm{odd}}| = d$. -/
theorem card_evenCycleDims_add_card_oddCycleDims {D : ℕ} (isCycle : Fin D → Bool)
    (N : Fin D → ℕ) :
    (evenCycleDims isCycle N).card + (oddCycleDims isCycle N).card = periodicDimCount isCycle := by
  have heven : evenCycleDims isCycle N =
      (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)).filter (fun μ ↦ Even (N μ)) := by
    ext μ; simp
  have hodd : oddCycleDims isCycle N =
      (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)).filter (fun μ ↦ ¬ Even (N μ)) := by
    ext μ; simp [Nat.not_even_iff_odd]
  rw [heven, hodd, periodicDimCount_def]
  exact Finset.card_filter_add_card_filter_not _

/-- Partition of open path dimensions by vertex parity:
$|S_{\mathrm{p}}^{\mathrm{even}}| + |S_{\mathrm{p}}^{\mathrm{odd}}| = D - d$. -/
theorem card_evenPathDims_add_card_oddPathDims {D : ℕ} (isCycle : Fin D → Bool)
    (N : Fin D → ℕ) :
    (evenPathDims isCycle N).card + (oddPathDims isCycle N).card =
      D - periodicDimCount isCycle := by
  have heven : evenPathDims isCycle N =
      (Finset.univ.filter (fun μ : Fin D ↦ ¬ isCycle μ = true)).filter (fun μ ↦ Even (N μ)) := by
    ext μ; simp
  have hodd : oddPathDims isCycle N =
      (Finset.univ.filter (fun μ : Fin D ↦ ¬ isCycle μ = true)).filter (fun μ ↦ ¬ Even (N μ)) := by
    ext μ; simp [Nat.not_even_iff_odd]
  rw [heven, hodd, Finset.card_filter_add_card_filter_not]
  have htot := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun μ : Fin D ↦ isCycle μ = true)
  rw [Finset.card_univ, Fintype.card_fin, ← periodicDimCount_def] at htot; omega

private lemma prod_factorZeroModeCount_eq {D : ℕ} (isCycle : Fin D → Bool) (N : Fin D → ℕ) :
    (∏ μ : Fin D, (if isCycle μ then (if Even (N μ) then 2 else 1)
      else (if Odd (N μ) then 1 else 0))) =
      if evenPathDims isCycle N = ∅ then 2 ^ (evenCycleDims isCycle N).card else 0 := by
  split_ifs with hemp
  · have hterm : ∀ μ : Fin D,
        (if isCycle μ then (if Even (N μ) then 2 else 1) else (if Odd (N μ) then 1 else 0)) =
          if μ ∈ evenCycleDims isCycle N then 2 else 1 := fun μ ↦ by
      cases hc : isCycle μ
      · have hnot : μ ∉ evenPathDims isCycle N := by simp [hemp]
        rw [mem_evenPathDims_iff, not_and, Nat.not_even_iff_odd] at hnot
        simp [hc, hnot hc]
      · by_cases hEven : Even (N μ) <;> simp [hc, hEven]
    simp_rw [hterm]; rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · obtain ⟨μ₀, hμ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hc₀, hEven₀⟩ := mem_evenPathDims_iff.mp hμ₀
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀)
      (by simp [hc₀, Nat.not_odd_iff_even.mpr hEven₀])

/-- Exact closed-form kernel dimension of the $D$-dimensional naive lattice Dirac matrix across all
valid factor sizes: $\mathrm{rank}\,\gamma \cdot 2^{|S_{\mathrm{c}}^{\mathrm{even}}|}$ when
$S_{\mathrm{p}}^{\mathrm{even}} = \emptyset$, and $0$ otherwise. -/
theorem finrank_ker_naiveDiracMatrix_product {D : ℕ} {isCycle : Fin D → Bool} {N : Fin D → ℕ}
    (hN : IsValidFactorSizes isCycle N) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker =
      if evenPathDims isCycle N = ∅ then
        gammaRank γ * 2 ^ (evenCycleDims isCycle N).card
      else 0 := by
  classical
  rw [finrank_ker_naiveDiracMatrix_of_unitary_diag
    (fun μ ↦ factorDigraph (isCycle μ) (N μ)) hγ
    (fun μ ↦ conjTranspose_factorUnitaryMatrix_mul_self (isCycle μ) (N μ))
    (conjTranspose_mul_antiSymmAdjMatrix_factorDigraph_mul hN)]
  simp_rw [card_filter_factorMomentum_eq_zero hN, prod_factorZeroModeCount_eq]
  split_ifs <;> simp

/-- Exact closed-form rank defect $|V| \cdot \mathrm{rank}\,\gamma - \mathrm{rank}\,\mathcal{D}(G)$
for the $D$-dimensional naive lattice Dirac matrix across all valid factor sizes. -/
theorem card_mul_gammaRank_sub_rank_naiveDiracMatrix_product {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    (∏ μ : Fin D, N μ) * gammaRank γ -
      (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ).rank =
      if evenPathDims isCycle N = ∅ then
        gammaRank γ * 2 ^ (evenCycleDims isCycle N).card
      else 0 := by
  have hcard : Fintype.card (∀ μ : Fin D, Fin (N μ)) = ∏ μ : Fin D, N μ := by simp
  rw [← hcard, card_mul_gammaRank_sub_rank_naiveDiracMatrix,
    finrank_ker_naiveDiracMatrix_product hN hγ]

/-- For every valid $D$-dimensional product lattice, `gammaRank γ` divides the kernel dimension of
`naiveDiracMatrix`. -/
theorem gammaRank_dvd_finrank_ker_naiveDiracMatrix {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    gammaRank γ ∣
      Module.finrank ℂ
        (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker := by
  rw [finrank_ker_naiveDiracMatrix_product hN hγ]
  split_ifs
  · exact dvd_mul_right _ _
  · exact dvd_zero _

/-- Exact closed-form number of Dirac zero-modes $\dim(\ker \mathcal{D}(G)) / \mathrm{rank}\,\gamma$
across all valid factor sizes. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_product {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ =
      if evenPathDims isCycle N = ∅ then 2 ^ (evenCycleDims isCycle N).card else 0 := by
  have hpos : 0 < gammaRank γ := by rw [gammaRank_eq_card]; exact Fintype.card_pos
  rw [finrank_ker_naiveDiracMatrix_product hN hγ]
  split_ifs
  · exact Nat.mul_div_right _ hpos
  · exact Nat.zero_div _

end ParitySetsAndClosedForm

/-! ### 3. Maximal-Parity Equality, Universal Upper Bound, Minimum Bounds, and 2D Examples -/

section MainTheoremsAndExamples

/-- Under `IsMaximalZeroModeParity`, no path factor has an even number of vertices. -/
theorem evenPathDims_eq_empty_of_isMaximalZeroModeParity {D : ℕ} {isCycle : Fin D → Bool}
    {N : Fin D → ℕ} (hParity : IsMaximalZeroModeParity isCycle N) :
    evenPathDims isCycle N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ
  obtain ⟨hc, hEven⟩ := mem_evenPathDims_iff.mp hμ
  have hOdd : Odd (N μ) := by simpa [hc] using isMaximalZeroModeParity_iff.mp hParity μ
  exact (Nat.not_even_iff_odd.mpr hOdd) hEven

/-- Under `IsMaximalZeroModeParity`, every periodic cycle dimension has even vertex count, so
$|S_{\mathrm{c}}^{\mathrm{even}}| = d$. -/
theorem card_evenCycleDims_eq_periodicDimCount_of_isMaximalZeroModeParity {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hParity : IsMaximalZeroModeParity isCycle N) :
    (evenCycleDims isCycle N).card = periodicDimCount isCycle := by
  rw [periodicDimCount_def]; congr 1; ext μ
  simp only [mem_evenCycleDims_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    and_iff_left_iff_imp]
  exact fun hc ↦ by simpa [hc] using isMaximalZeroModeParity_iff.mp hParity μ

/-- Maximal-parity Betti-product identity for the $D$-dimensional naive lattice Dirac matrix:
$|V| \cdot \mathrm{rank}\,\gamma - \mathrm{rank}\,\mathcal{D}(G) =
\mathrm{rank}\,\gamma \cdot \prod_{\mu = 1}^D (\beta_0(G_\mu) + \beta_1(G_\mu))$. -/
theorem card_mul_gammaRank_sub_rank_naiveDiracMatrix_eq_prod_betti {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hParity : IsMaximalZeroModeParity isCycle N) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    (∏ μ : Fin D, N μ) * gammaRank γ -
      (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ).rank =
      gammaRank γ * ∏ μ : Fin D, (bettiZero (factorSimpleGraph (isCycle μ) (N μ)) +
        (factorSimpleGraph (isCycle μ) (N μ)).cyclomaticNumber) := by
  rw [card_mul_gammaRank_sub_rank_naiveDiracMatrix_product hN hγ,
    evenPathDims_eq_empty_of_isMaximalZeroModeParity hParity,
    card_evenCycleDims_eq_periodicDimCount_of_isMaximalZeroModeParity hParity,
    prod_bettiZero_add_cyclomaticNumber_factorSimpleGraph hN]; simp

/-- Maximal-parity kernel dimension: `dim(ker D(G)) = gammaRank γ * 2 ^ d`. -/
theorem finrank_ker_naiveDiracMatrix_eq_gammaRank_mul_two_pow {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hParity : IsMaximalZeroModeParity isCycle N) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker =
      gammaRank γ * 2 ^ periodicDimCount isCycle := by
  rw [finrank_ker_naiveDiracMatrix_product hN hγ,
    evenPathDims_eq_empty_of_isMaximalZeroModeParity hParity,
    card_evenCycleDims_eq_periodicDimCount_of_isMaximalZeroModeParity hParity]; simp

/-- Maximal-parity Dirac zero-mode count: `dim(ker D(G)) / gammaRank γ = 2 ^ d`. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hParity : IsMaximalZeroModeParity isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ = 2 ^ periodicDimCount isCycle := by
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_product hN hγ,
    evenPathDims_eq_empty_of_isMaximalZeroModeParity hParity,
    card_evenCycleDims_eq_periodicDimCount_of_isMaximalZeroModeParity hParity]; simp

/-- Universal kernel upper bound: `dim(ker D(G)) ≤ gammaRank γ * 2 ^ d`. -/
theorem finrank_ker_naiveDiracMatrix_le_gammaRank_mul_two_pow {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker ≤
      gammaRank γ * 2 ^ periodicDimCount isCycle := by
  have hle : (evenCycleDims isCycle N).card ≤ periodicDimCount isCycle := by
    have hsum := card_evenCycleDims_add_card_oddCycleDims isCycle N; omega
  rw [finrank_ker_naiveDiracMatrix_product hN hγ]; split_ifs
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle)
  · exact Nat.zero_le _

/-- Universal Betti-product upper bound on the rank defect for arbitrary valid factor vertex counts:
$|V| \cdot \mathrm{rank}\,\gamma - \mathrm{rank}\,\mathcal{D}(G) \le
\mathrm{rank}\,\gamma \cdot \prod_{\mu = 1}^D (\beta_0(G_\mu) + \beta_1(G_\mu))$. -/
theorem card_mul_gammaRank_sub_rank_naiveDiracMatrix_le_prod_betti {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    (∏ μ : Fin D, N μ) * gammaRank γ -
      (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ).rank ≤
      gammaRank γ * ∏ μ : Fin D, (bettiZero (factorSimpleGraph (isCycle μ) (N μ)) +
        (factorSimpleGraph (isCycle μ) (N μ)).cyclomaticNumber) := by
  have hcard : Fintype.card (∀ μ : Fin D, Fin (N μ)) = ∏ μ : Fin D, N μ := by simp
  rw [← hcard, card_mul_gammaRank_sub_rank_naiveDiracMatrix,
    prod_bettiZero_add_cyclomaticNumber_factorSimpleGraph hN]
  exact finrank_ker_naiveDiracMatrix_le_gammaRank_mul_two_pow hN hγ

/-- Universal upper bound on the number of Dirac zero-modes for arbitrary valid factor sizes:
$\dim(\ker \mathcal{D}(G)) / \mathrm{rank}\,\gamma \le 2^d$. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_le_two_pow {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ ≤ 2 ^ periodicDimCount isCycle := by
  have hle : (evenCycleDims isCycle N).card ≤ periodicDimCount isCycle := by
    have hsum := card_evenCycleDims_add_card_oddCycleDims isCycle N; omega
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_product hN hγ]; split_ifs
  · exact Nat.pow_le_pow_right (by omega) hle
  · exact Nat.zero_le _

/-- Minimum bound on the rank defect $|V| \cdot \mathrm{rank}\,\gamma -
\mathrm{rank}\,\mathcal{D}(G)$: at least $\mathrm{rank}\,\gamma$ when
$S_{\mathrm{p}}^{\mathrm{even}} = \emptyset$, and $0$ otherwise. -/
theorem min_bound_card_mul_gammaRank_sub_rank_naiveDiracMatrix {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    (if evenPathDims isCycle N = ∅ then gammaRank γ else 0) ≤
      (∏ μ : Fin D, N μ) * gammaRank γ -
        (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ).rank := by
  rw [card_mul_gammaRank_sub_rank_naiveDiracMatrix_product hN hγ]; split_ifs
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · exact le_rfl

/-- Minimum bound on the number of Dirac zero-modes $\dim(\ker \mathcal{D}(G)) /
\mathrm{rank}\,\gamma$: at least $1$ when $S_{\mathrm{p}}^{\mathrm{even}} = \emptyset$, and $0$
otherwise. -/
theorem min_bound_div_gammaRank_finrank_ker_naiveDiracMatrix {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    (if evenPathDims isCycle N = ∅ then 1 else 0) ≤
      Module.finrank ℂ
        (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
        gammaRank γ := by
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_product hN hγ]; split_ifs
  · exact Nat.one_le_two_pow
  · exact le_rfl

/-- Exact attainment of the minimum rank-defect bound when all periodic cycle factors have odd
vertex count ($S_{\mathrm{c}}^{\mathrm{even}} = \emptyset$). -/
theorem card_mul_gammaRank_sub_rank_naiveDiracMatrix_of_evenCycleDims_eq_empty {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hOddCyc : evenCycleDims isCycle N = ∅) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    (∏ μ : Fin D, N μ) * gammaRank γ -
      (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ).rank =
      if evenPathDims isCycle N = ∅ then gammaRank γ else 0 := by
  rw [card_mul_gammaRank_sub_rank_naiveDiracMatrix_product hN hγ, hOddCyc]; simp

/-- Exact attainment of the minimum Dirac zero-mode count when all periodic cycle factors have odd
vertex count ($S_{\mathrm{c}}^{\mathrm{even}} = \emptyset$). -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_of_evenCycleDims_eq_empty {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hOddCyc : evenCycleDims isCycle N = ∅)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ = if evenPathDims isCycle N = ∅ then 1 else 0 := by
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_product hN hγ, hOddCyc]; simp

/-- In every dimension $D$ and boundary profile `isCycle`, choosing $N_\mu = 4$ on cycle factors
and $N_\mu = 3$ on path factors jointly satisfies `IsValidFactorSizes` and
`IsMaximalZeroModeParity`, attaining the upper bound $2^d$. -/
theorem exists_valid_maximalZeroModeParity {D : ℕ} (isCycle : Fin D → Bool) :
    IsValidFactorSizes isCycle (fun μ ↦ if isCycle μ then 4 else 3) ∧
      IsMaximalZeroModeParity isCycle (fun μ ↦ if isCycle μ then 4 else 3) := by
  rw [isValidFactorSizes_iff, isMaximalZeroModeParity_iff]
  exact ⟨fun μ ↦ by cases isCycle μ <;> decide, fun μ ↦ by cases isCycle μ <;> decide⟩

/-- In every dimension $D$ and boundary profile `isCycle`, choosing $N_\mu = 3$ in all directions
satisfies `IsValidFactorSizes` with $S_{\mathrm{c}}^{\mathrm{even}} = \emptyset$ and
$S_{\mathrm{p}}^{\mathrm{even}} = \emptyset$, attaining the positive minimum bound $1$. -/
theorem isValidFactorSizes_const_three {D : ℕ} (isCycle : Fin D → Bool) :
    IsValidFactorSizes isCycle (fun _ ↦ 3) ∧
      evenCycleDims isCycle (fun _ ↦ 3) = ∅ ∧ evenPathDims isCycle (fun _ ↦ 3) = ∅ := by
  refine ⟨isValidFactorSizes_iff.mpr fun μ ↦ by cases isCycle μ <;> decide, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    exact fun μ hμ ↦ absurd (mem_evenCycleDims_iff.mp hμ).2 (by decide)
  · rw [Finset.eq_empty_iff_forall_notMem]
    exact fun μ hμ ↦ absurd (mem_evenPathDims_iff.mp hμ).2 (by decide)

/-- Two-dimensional directed torus $D_{\mathrm{c}} \Box D_{\mathrm{c}}$ on $4 \times 4$ vertices
with Pauli gamma matrices `pauliGamma2D`: the number of Dirac zero-modes is $2^2 = 4$. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_torus2D_four :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ : Fin 2 ↦ factorDigraph (![true, true] μ) (![4, 4] μ)) pauliGamma2D)).ker /
      gammaRank pauliGamma2D = 4 := by
  have hN : IsValidFactorSizes ![true, true] ![4, 4] := by
    rw [isValidFactorSizes_iff]; intro μ; fin_cases μ <;> decide
  have hP : IsMaximalZeroModeParity ![true, true] ![4, 4] := by
    rw [isMaximalZeroModeParity_iff]; intro μ; fin_cases μ <;> decide
  have hd : periodicDimCount ![true, true] = 2 := by rw [periodicDimCount_def]; decide
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hP
    isCliffordGammaFamily_pauliGamma2D, hd]; norm_num

/-- Non-Hermitian 2D torus witness: on `nonHermitianClifford2D` (which fails Hermiticity), the
$4 \times 4$ periodic naive Dirac operator still has $2^2 = 4$ Dirac zero-modes. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_torus2D_nonHermitian :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ : Fin 2 ↦ factorDigraph (![true, true] μ) (![4, 4] μ))
      nonHermitianClifford2D)).ker /
      gammaRank nonHermitianClifford2D = 4 := by
  have hN : IsValidFactorSizes ![true, true] ![4, 4] := by
    rw [isValidFactorSizes_iff]; intro μ; fin_cases μ <;> decide
  have hP : IsMaximalZeroModeParity ![true, true] ![4, 4] := by
    rw [isMaximalZeroModeParity_iff]; intro μ; fin_cases μ <;> decide
  have hd : periodicDimCount ![true, true] = 2 := by rw [periodicDimCount_def]; decide
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hP
    isCliffordGammaFamily_nonHermitianClifford2D, hd]; norm_num

/-- Two-dimensional directed disk $D_{\mathrm{p}} \Box D_{\mathrm{p}}$ on $3 \times 3$ vertices
with Pauli gamma matrices `pauliGamma2D`: the number of Dirac zero-modes is $2^0 = 1$. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_disk2D_three :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ : Fin 2 ↦ factorDigraph (![false, false] μ) (![3, 3] μ)) pauliGamma2D)).ker /
      gammaRank pauliGamma2D = 1 := by
  have hN : IsValidFactorSizes ![false, false] ![3, 3] := by
    rw [isValidFactorSizes_iff]; intro μ; fin_cases μ <;> decide
  have hP : IsMaximalZeroModeParity ![false, false] ![3, 3] := by
    rw [isMaximalZeroModeParity_iff]; intro μ; fin_cases μ <;> decide
  have hd : periodicDimCount ![false, false] = 0 := by rw [periodicDimCount_def]; decide
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hP
    isCliffordGammaFamily_pauliGamma2D, hd]; norm_num

/-- Two-dimensional directed cylinder $D_{\mathrm{c}} \Box D_{\mathrm{p}}$ on $4 \times 3$
vertices with Pauli gamma matrices `pauliGamma2D`: the number of Dirac zero-modes is $2^1 = 2$. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_cylinder2D_four_three :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ : Fin 2 ↦ factorDigraph (![true, false] μ) (![4, 3] μ)) pauliGamma2D)).ker /
      gammaRank pauliGamma2D = 2 := by
  have hN : IsValidFactorSizes ![true, false] ![4, 3] := by
    rw [isValidFactorSizes_iff]; intro μ; fin_cases μ <;> decide
  have hP : IsMaximalZeroModeParity ![true, false] ![4, 3] := by
    rw [isMaximalZeroModeParity_iff]; intro μ; fin_cases μ <;> decide
  have hd : periodicDimCount ![true, false] = 1 := by rw [periodicDimCount_def]; decide
  rw [div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hP
    isCliffordGammaFamily_pauliGamma2D, hd]; norm_num

end MainTheoremsAndExamples

end Papers.arxiv_2311_11320

end
