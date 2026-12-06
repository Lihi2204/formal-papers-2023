module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, Zeren Zheng, "Derivations and
   Hochschild cohomology of zigzag algebras", arXiv:2303.00349v1,
   https://arxiv.org/abs/2303.00349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Center
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Decomposition
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Grading
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Dimension
import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Corner.Basic
import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Idempotents
import TauCeti.RepresentationTheory.Quiver.Zigzag.Componentwise.Multiplication

/-!
# Zigzag Algebras: Generators, Type $A_n$ Example, and Basis/Center Structure

This module formalizes Section 2 of Yanbo Li and Zeren Zheng, *"Derivations and Hochschild
cohomology of zigzag algebras"* (`arXiv:2303.00349v1`), on `TauCeti.zigzagAlgebra K G`:

1. **Paper-aligned generators and zigzag relations (1)–(3)** (`vertexIdem`, `arrowGen`,
   `cycleGen`), satisfying $e^i \alpha^{ij} = \alpha^{ij} = \alpha^{ij} e^j$ and
   $\alpha^{ij} \alpha^{ji} = c^i$, plus `zigzagAlgebraEquivBoundQuiver`.
2. **Coordinates, basis expansions, and linear map constructors** (`vertexCoord`, `arrowCoord`,
   `cycleCoord`, `eq_sum_coords`, `eq_sum_coords_neighborFinset`, `ext_coords`,
   `linearMap_ext_generators`, `mkLinearMap`, and generator-product decompositions).
3. **Example (Zigzag algebra of type $A_n$)** (`TypeAZigzagAlgebra`, `typeAAdj`, `typeAAlpha`,
   `typeAAlphaPrime`, `isTree_pathGraph_of_one_le`, quiver relations, tree property, and
   $\dim_K Z(A_n) = 4n - 2$).
4. **Lemma 2.1** (`quiverBasis`, `cycleGen_mem_center`, `centerBasisOfConnected`,
   `finrank_zigzagAlgebra_eq_card_quiver`, and `finrank_center_zigzagAlgebra_eq`).

## Source correspondence

Section 2 of `main.tex` (`arXiv:2303.00349v1`), proved under
standard Lean axioms:
- Zigzag relations (1)–(3) (`main.tex:144-155`, `170`): `vertexIdem`, `arrowGen`, `cycleGen`,
  `zigzagAlgebraEquivBoundQuiver`, `sum_vertexIdem`, `arrowGen_mul_arrowGen_symm`,
  `arrowGen_mul_arrowGen_symm_eq`, `arrowGen_mul_arrowGen_of_ne`, `triple_arrowGen_mul_eq_zero`,
  `zigzagAlgebraGrade_eq_bot_of_three_le`.
- Example (`main.tex:160-168`): `TypeAZigzagAlgebra`, `typeAAdj`, `typeAAlpha`,
  `typeAAlphaPrime`, `typeAAlpha_mul_typeAAlphaPrime`, `typeAAlphaPrime_mul_typeAAlpha`,
  `typeAAlphaPrime_mul_typeAAlpha_eq_succ`, `typeAAlpha_mul_typeAAlpha`,
  `typeAAlphaPrime_mul_typeAAlphaPrime`, `isTree_pathGraph_of_one_le`,
  `finrank_typeAZigzagAlgebra`.
- Lemma 2.1 (`\label{2.1}`, `main.tex:176-181`): `quiverBasis`, `cycleGen_mem_center`,
  `centerBasisOfConnected`, `finrank_zigzagAlgebra_eq_card_quiver`,
  `finrank_center_zigzagAlgebra_eq`.

## Implementation notes

On `TauCeti.zigzagAlgebra` (matching the Ehrig–Tubbenhauer convention cited at `main.tex:170`),
the equivalence `zigzagAlgebraEquivBoundQuiver` with the bound-quiver presentation $K(Q, \rho)$
assumes `[Nontrivial V]` so that every vertex of the connected graph has an incident edge.
-/

public section

namespace Papers.arxiv_2303_00349

open TauCeti

section GeneratorsAndRelations

variable (K : Type*) [CommRing K] {V : Type*} [Finite V] (G : SimpleGraph V)

/-- The trivial-path vertex idempotent $e^i \in Z(\Gamma)$ at vertex $i \in \Gamma_0$. -/
noncomputable def vertexIdem (i : V) : zigzagAlgebra K G :=
  zigzagAlgebraBasis K G (.inl i)

theorem vertexIdem_def (i : V) : vertexIdem K G i = zigzagAlgebraBasis K G (.inl i) := by rfl

/-- The arrow generator $\alpha^{ij} \in Z(\Gamma)$ for an edge $i - j$ in $\Gamma$, aligned
with $e^i \alpha^{ij} = \alpha^{ij} = \alpha^{ij} e^j$ and $\alpha^{ij} \alpha^{ji} = c^i$. -/
noncomputable def arrowGen {i j : V} (h : G.Adj i j) : zigzagAlgebra K G :=
  zigzagAlgebraBasis K G (.inr (.inl ⟨(j, i), h.symm⟩))

theorem arrowGen_def {i j : V} (h : G.Adj i j) :
    arrowGen K G h = zigzagAlgebraBasis K G (.inr (.inl ⟨(j, i), h.symm⟩)) := by rfl

/-- The length-two cycle generator $c^i = \alpha^{ij} \alpha^{ji} \in Z(\Gamma)$ at $i$. -/
noncomputable def cycleGen (i : V) : zigzagAlgebra K G :=
  zigzagAlgebraBasis K G (.inr (.inr i))

theorem cycleGen_def (i : V) : cycleGen K G i = zigzagAlgebraBasis K G (.inr (.inr i)) := by rfl

/-- For a connected graph $\Gamma$ on at least two vertices, $Z(\Gamma)$ is isomorphic as a
$K$-algebra to the bound-quiver quotient $K(Q, \rho)$ modulo zigzag relations (1)–(3). -/
noncomputable def zigzagAlgebraEquivBoundQuiver [Nontrivial V] (hconn : G.Connected) :
    zigzagAlgebra K G ≃ₐ[K] nonisolatedZigzagQuotient K G :=
  zigzagAlgebraEquivNonisolated K G hconn

theorem isIdempotentElem_vertexIdem (i : V) : IsIdempotentElem (vertexIdem K G i) :=
  isIdempotentElem_zigzagAlgebraBasis_inl K G i

@[simp]
theorem vertexIdem_mul_self (i : V) : vertexIdem K G i * vertexIdem K G i = vertexIdem K G i :=
  isIdempotentElem_vertexIdem K G i

theorem vertexIdem_mul_of_ne {i j : V} (h : i ≠ j) : vertexIdem K G i * vertexIdem K G j = 0 := by
  classical
  simp [vertexIdem_def, zigzagAlgebraBasis_mul, zigzagBasisMul_vertex_vertex, h]

theorem vertexIdem_mul_vertexIdem [DecidableEq V] (i j : V) :
    vertexIdem K G i * vertexIdem K G j = if i = j then vertexIdem K G i else 0 := by
  split_ifs with h
  · exact h ▸ vertexIdem_mul_self K G i
  · exact vertexIdem_mul_of_ne K G h

@[simp]
theorem vertexIdem_mul_arrowGen_self {i j : V} (h : G.Adj i j) :
    vertexIdem K G i * arrowGen K G h = arrowGen K G h := by
  classical
  simp [vertexIdem_def, arrowGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_vertex_dart]

theorem vertexIdem_mul_arrowGen_of_ne {i j k : V} (h : G.Adj i j) (hne : k ≠ i) :
    vertexIdem K G k * arrowGen K G h = 0 := by
  classical
  simp [vertexIdem_def, arrowGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_vertex_dart, hne]

theorem vertexIdem_mul_arrowGen [DecidableEq V] (k : V) {i j : V} (h : G.Adj i j) :
    vertexIdem K G k * arrowGen K G h = if k = i then arrowGen K G h else 0 := by
  split_ifs with hk
  · exact hk ▸ vertexIdem_mul_arrowGen_self K G h
  · exact vertexIdem_mul_arrowGen_of_ne K G h hk

@[simp]
theorem arrowGen_mul_vertexIdem_self {i j : V} (h : G.Adj i j) :
    arrowGen K G h * vertexIdem K G j = arrowGen K G h := by
  classical
  simp [arrowGen_def, vertexIdem_def, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_vertex]

theorem arrowGen_mul_vertexIdem_of_ne {i j k : V} (h : G.Adj i j) (hne : k ≠ j) :
    arrowGen K G h * vertexIdem K G k = 0 := by
  classical
  simp [arrowGen_def, vertexIdem_def, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_vertex, hne]

theorem arrowGen_mul_vertexIdem [DecidableEq V] {i j : V} (h : G.Adj i j) (k : V) :
    arrowGen K G h * vertexIdem K G k = if k = j then arrowGen K G h else 0 := by
  split_ifs with hk
  · exact hk ▸ arrowGen_mul_vertexIdem_self K G h
  · exact arrowGen_mul_vertexIdem_of_ne K G h hk

@[simp]
theorem vertexIdem_mul_cycleGen_self (i : V) :
    vertexIdem K G i * cycleGen K G i = cycleGen K G i := by
  classical
  simp [vertexIdem_def, cycleGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_vertex_volume]

theorem vertexIdem_mul_cycleGen_of_ne {k i : V} (hne : k ≠ i) :
    vertexIdem K G k * cycleGen K G i = 0 := by
  classical
  simp [vertexIdem_def, cycleGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_vertex_volume, hne]

theorem vertexIdem_mul_cycleGen [DecidableEq V] (k i : V) :
    vertexIdem K G k * cycleGen K G i = if k = i then cycleGen K G i else 0 := by
  split_ifs with hk
  · exact hk ▸ vertexIdem_mul_cycleGen_self K G k
  · exact vertexIdem_mul_cycleGen_of_ne K G hk

@[simp]
theorem cycleGen_mul_vertexIdem_self (i : V) :
    cycleGen K G i * vertexIdem K G i = cycleGen K G i := by
  classical
  simp [cycleGen_def, vertexIdem_def, zigzagAlgebraBasis_mul, zigzagBasisMul_volume_vertex]

theorem cycleGen_mul_vertexIdem_of_ne {i k : V} (hne : i ≠ k) :
    cycleGen K G i * vertexIdem K G k = 0 := by
  classical
  simp [cycleGen_def, vertexIdem_def, zigzagAlgebraBasis_mul, zigzagBasisMul_volume_vertex, hne]

theorem cycleGen_mul_vertexIdem [DecidableEq V] (i k : V) :
    cycleGen K G i * vertexIdem K G k = if i = k then cycleGen K G i else 0 := by
  split_ifs with hk
  · exact hk ▸ cycleGen_mul_vertexIdem_self K G i
  · exact cycleGen_mul_vertexIdem_of_ne K G hk

/-- Zigzag relation (3) and cycle definition: $\alpha^{ij} \alpha^{ji} = c^i$. -/
@[simp]
theorem arrowGen_mul_arrowGen_symm {i j : V} (h : G.Adj i j) :
    arrowGen K G h * arrowGen K G h.symm = cycleGen K G i := by
  classical
  rw [arrowGen_def, arrowGen_def, cycleGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_dart]
  simp

/-- Zigzag relation (3): all length-two cycles based at vertex $i$ are equal. -/
theorem arrowGen_mul_arrowGen_symm_eq {i j k : V} (h₁ : G.Adj i j) (h₂ : G.Adj i k) :
    arrowGen K G h₁ * arrowGen K G h₁.symm = arrowGen K G h₂ * arrowGen K G h₂.symm := by
  rw [arrowGen_mul_arrowGen_symm, arrowGen_mul_arrowGen_symm]

/-- Zigzag relation (2): any length-two arrow product that is not a reverse cycle vanishes. -/
theorem arrowGen_mul_arrowGen_of_ne {i j k l : V} (h₁ : G.Adj i j) (h₂ : G.Adj k l)
    (hne : k ≠ j ∨ l ≠ i) : arrowGen K G h₁ * arrowGen K G h₂ = 0 := by
  classical
  rw [arrowGen_def, arrowGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_dart]
  have hcond : ¬ (l = i ∧ k = j) := fun ⟨hli, hkj⟩ ↦ hne.elim (· hkj) (· hli)
  simp [hcond]

theorem arrowGen_mul_arrowGen [DecidableEq V] {i j k l : V} (h₁ : G.Adj i j) (h₂ : G.Adj k l) :
    arrowGen K G h₁ * arrowGen K G h₂ = if k = j ∧ l = i then cycleGen K G i else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact arrowGen_mul_arrowGen_symm K G h₁
  · rw [not_and_or] at h; exact arrowGen_mul_arrowGen_of_ne K G h₁ h₂ h

@[simp]
theorem arrowGen_mul_self {i j : V} (h : G.Adj i j) : arrowGen K G h * arrowGen K G h = 0 :=
  arrowGen_mul_arrowGen_of_ne K G h h (Or.inl h.ne)

@[simp]
theorem arrowGen_mul_cycleGen {i j : V} (h : G.Adj i j) (k : V) :
    arrowGen K G h * cycleGen K G k = 0 := by
  simp [arrowGen_def, cycleGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_dart_volume]

@[simp]
theorem cycleGen_mul_arrowGen (k : V) {i j : V} (h : G.Adj i j) :
    cycleGen K G k * arrowGen K G h = 0 := by
  simp [cycleGen_def, arrowGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_volume_dart]

@[simp]
theorem cycleGen_mul_cycleGen (i j : V) : cycleGen K G i * cycleGen K G j = 0 := by
  simp [cycleGen_def, zigzagAlgebraBasis_mul, zigzagBasisMul_volume_volume]

/-- Zigzag relation (1): every product of three arrows vanishes. -/
@[simp]
theorem triple_arrowGen_mul_eq_zero {i₁ j₁ i₂ j₂ i₃ j₃ : V}
    (h₁ : G.Adj i₁ j₁) (h₂ : G.Adj i₂ j₂) (h₃ : G.Adj i₃ j₃) :
    arrowGen K G h₁ * arrowGen K G h₂ * arrowGen K G h₃ = 0 := by
  classical
  rw [arrowGen_mul_arrowGen]
  split_ifs <;> simp

theorem vertexIdem_mem_grade_zero (i : V) : vertexIdem K G i ∈ zigzagAlgebraGrade K G 0 :=
  zigzagAlgebraBasis_inl_mem_grade_zero K G i

theorem arrowGen_mem_grade_one {i j : V} (h : G.Adj i j) :
    arrowGen K G h ∈ zigzagAlgebraGrade K G 1 :=
  zigzagAlgebraBasis_inr_inl_mem_grade_one K G ⟨(j, i), h.symm⟩

theorem cycleGen_mem_grade_two (i : V) : cycleGen K G i ∈ zigzagAlgebraGrade K G 2 :=
  zigzagAlgebraBasis_inr_inr_mem_grade_two K G i

/-- Zigzag relation (1) in graded form: homogeneous path components of length $\ge 3$ vanish. -/
theorem zigzagAlgebraGrade_eq_bot_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    zigzagAlgebraGrade K G n = ⊥ :=
  TauCeti.zigzagAlgebraGrade_eq_bot_of_three_le K G hn

end GeneratorsAndRelations

section DecompositionOfUnity

/-- Decomposition of unity $1 = \sum_{i \in \Gamma_0} e^i$ in $Z(\Gamma)$. -/
theorem sum_vertexIdem (K : Type*) [CommRing K] {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ∑ i : V, vertexIdem K G i = 1 :=
  (completeOrthogonalIdempotents_zigzagAlgebraBasis_inl K G).complete

end DecompositionOfUnity

section Coordinates

variable (K : Type*) [CommRing K] {V : Type*} [Finite V] (G : SimpleGraph V)

/-- Coordinate linear functional extracting the $e^i$-coefficient in $Z(\Gamma)$. -/
noncomputable def vertexCoord (i : V) : zigzagAlgebra K G →ₗ[K] K :=
  (zigzagAlgebraBasis K G).coord (.inl i)

theorem vertexCoord_def (i : V) : vertexCoord K G i = (zigzagAlgebraBasis K G).coord (.inl i) := by
  rfl

/-- Coordinate linear functional extracting the $\alpha^{ij}$-coefficient in $Z(\Gamma)$. -/
noncomputable def arrowCoord {i j : V} (h : G.Adj i j) : zigzagAlgebra K G →ₗ[K] K :=
  (zigzagAlgebraBasis K G).coord (.inr (.inl ⟨(j, i), h.symm⟩))

theorem arrowCoord_def {i j : V} (h : G.Adj i j) :
    arrowCoord K G h = (zigzagAlgebraBasis K G).coord (.inr (.inl ⟨(j, i), h.symm⟩)) := by rfl

/-- Coordinate linear functional extracting the $c^i$-coefficient in $Z(\Gamma)$. -/
noncomputable def cycleCoord (i : V) : zigzagAlgebra K G →ₗ[K] K :=
  (zigzagAlgebraBasis K G).coord (.inr (.inr i))

theorem cycleCoord_def (i : V) :
    cycleCoord K G i = (zigzagAlgebraBasis K G).coord (.inr (.inr i)) := by rfl

@[simp]
theorem vertexCoord_vertexIdem_self (i : V) : vertexCoord K G i (vertexIdem K G i) = 1 := by
  classical simp [vertexCoord_def, vertexIdem_def]

theorem vertexCoord_vertexIdem_of_ne {i j : V} (h : i ≠ j) :
    vertexCoord K G i (vertexIdem K G j) = 0 := by
  classical simp [vertexCoord_def, vertexIdem_def, h.symm]

theorem vertexCoord_vertexIdem [DecidableEq V] (i j : V) :
    vertexCoord K G i (vertexIdem K G j) = if i = j then 1 else 0 := by
  split_ifs with h
  · exact h ▸ vertexCoord_vertexIdem_self K G i
  · exact vertexCoord_vertexIdem_of_ne K G h

@[simp]
theorem vertexCoord_arrowGen (k : V) {i j : V} (h : G.Adj i j) :
    vertexCoord K G k (arrowGen K G h) = 0 := by
  classical simp [vertexCoord_def, arrowGen_def]

@[simp]
theorem vertexCoord_cycleGen (k i : V) : vertexCoord K G k (cycleGen K G i) = 0 := by
  classical simp [vertexCoord_def, cycleGen_def]

@[simp]
theorem arrowCoord_vertexIdem {i j : V} (h : G.Adj i j) (k : V) :
    arrowCoord K G h (vertexIdem K G k) = 0 := by
  classical simp [arrowCoord_def, vertexIdem_def]

@[simp]
theorem arrowCoord_arrowGen_self {i j : V} (h : G.Adj i j) :
    arrowCoord K G h (arrowGen K G h) = 1 := by
  classical simp [arrowCoord_def, arrowGen_def]

theorem arrowCoord_arrowGen_of_ne {i j k l : V} (h₁ : G.Adj i j) (h₂ : G.Adj k l)
    (hne : i ≠ k ∨ j ≠ l) : arrowCoord K G h₁ (arrowGen K G h₂) = 0 := by
  classical
  have hd : (⟨(l, k), h₂.symm⟩ : G.Dart) ≠ ⟨(j, i), h₁.symm⟩ := by
    intro heq
    have hp := congrArg SimpleGraph.Dart.toProd heq
    change (l, k) = (j, i) at hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  simp [arrowCoord_def, arrowGen_def, hd]

theorem arrowCoord_arrowGen [DecidableEq V] {i j k l : V} (h₁ : G.Adj i j) (h₂ : G.Adj k l) :
    arrowCoord K G h₁ (arrowGen K G h₂) = if i = k ∧ j = l then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact arrowCoord_arrowGen_self K G h₁
  · rw [not_and_or] at h; exact arrowCoord_arrowGen_of_ne K G h₁ h₂ h

@[simp]
theorem arrowCoord_arrowGen_symm {i j : V} (h : G.Adj i j) :
    arrowCoord K G h (arrowGen K G h.symm) = 0 :=
  arrowCoord_arrowGen_of_ne K G h h.symm (Or.inl h.ne)

@[simp]
theorem arrowCoord_cycleGen {i j : V} (h : G.Adj i j) (k : V) :
    arrowCoord K G h (cycleGen K G k) = 0 := by
  classical simp [arrowCoord_def, cycleGen_def]

@[simp]
theorem cycleCoord_vertexIdem (i k : V) : cycleCoord K G i (vertexIdem K G k) = 0 := by
  classical simp [cycleCoord_def, vertexIdem_def]

@[simp]
theorem cycleCoord_arrowGen (k : V) {i j : V} (h : G.Adj i j) :
    cycleCoord K G k (arrowGen K G h) = 0 := by
  classical simp [cycleCoord_def, arrowGen_def]

@[simp]
theorem cycleCoord_cycleGen_self (i : V) : cycleCoord K G i (cycleGen K G i) = 1 := by
  classical simp [cycleCoord_def, cycleGen_def]

theorem cycleCoord_cycleGen_of_ne {i j : V} (h : i ≠ j) :
    cycleCoord K G i (cycleGen K G j) = 0 := by
  classical simp [cycleCoord_def, cycleGen_def, h.symm]

theorem cycleCoord_cycleGen [DecidableEq V] (i j : V) :
    cycleCoord K G i (cycleGen K G j) = if i = j then 1 else 0 := by
  split_ifs with h
  · exact h ▸ cycleCoord_cycleGen_self K G i
  · exact cycleCoord_cycleGen_of_ne K G h

@[simp]
theorem vertexCoord_one (i : V) : vertexCoord K G i 1 = 1 := by
  classical
  cases nonempty_fintype V
  rw [← sum_vertexIdem K G, map_sum]
  simp [vertexCoord_vertexIdem]

@[simp]
theorem arrowCoord_one {i j : V} (h : G.Adj i j) : arrowCoord K G h 1 = 0 := by
  classical cases nonempty_fintype V; rw [← sum_vertexIdem K G, map_sum]; simp

@[simp]
theorem cycleCoord_one (i : V) : cycleCoord K G i 1 = 0 := by
  classical cases nonempty_fintype V; rw [← sum_vertexIdem K G, map_sum]; simp

theorem smul_vertexIdem_injective (i : V) :
    Function.Injective (fun r : K ↦ r • vertexIdem K G i) :=
  fun _ _ h ↦ by simpa using congrArg (vertexCoord K G i) h

theorem smul_arrowGen_injective {i j : V} (h : G.Adj i j) :
    Function.Injective (fun r : K ↦ r • arrowGen K G h) :=
  fun _ _ hc ↦ by simpa using congrArg (arrowCoord K G h) hc

theorem smul_cycleGen_injective (i : V) :
    Function.Injective (fun r : K ↦ r • cycleGen K G i) :=
  fun _ _ hc ↦ by simpa using congrArg (cycleCoord K G i) hc

end Coordinates

section FintypeCoords

variable (K : Type*) [CommRing K] {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Basis expansion of $x \in Z(\Gamma)$ along vertex idempotents, darts, and cycles. -/
theorem eq_sum_coords (x : zigzagAlgebra K G) :
    x = (∑ i : V, vertexCoord K G i x • vertexIdem K G i) +
        (∑ d : G.Dart, arrowCoord K G d.adj.symm x • arrowGen K G d.adj.symm) +
        (∑ i : V, cycleCoord K G i x • cycleGen K G i) := by
  conv_lhs => rw [← (zigzagAlgebraBasis K G).sum_repr x]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

private def sigmaNeighborFinsetEquivDart :
    (Σ i : V, {j // j ∈ G.neighborFinset i}) ≃ G.Dart where
  toFun p := ⟨(p.2.1, p.1), ((G.mem_neighborFinset p.1 p.2.1).mp p.2.2).symm⟩
  invFun d := ⟨d.snd, ⟨d.fst, (G.mem_neighborFinset d.snd d.fst).mpr d.adj.symm⟩⟩
  left_inv p := by rcases p with ⟨i, ⟨j, hj⟩⟩; rfl
  right_inv d := by rcases d with ⟨⟨j, i⟩, h⟩; rfl

/-- Basis expansion of $x \in Z(\Gamma)$ indexed by vertices and `G.neighborFinset`. -/
theorem eq_sum_coords_neighborFinset (x : zigzagAlgebra K G) :
    x = (∑ i : V, vertexCoord K G i x • vertexIdem K G i) +
        (∑ i : V, ∑ j ∈ (G.neighborFinset i).attach,
          arrowCoord K G ((G.mem_neighborFinset i j.1).mp j.2) x •
            arrowGen K G ((G.mem_neighborFinset i j.1).mp j.2)) +
        (∑ i : V, cycleCoord K G i x • cycleGen K G i) := by
  conv_lhs => rw [eq_sum_coords K G x]
  congr 2
  rw [← Equiv.sum_comp (sigmaNeighborFinsetEquivDart G), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

end FintypeCoords

section CoordinatesAndLinearMaps

variable (K : Type*) [CommRing K] {V : Type*} [Finite V] (G : SimpleGraph V)

/-- Coordinate extensionality for elements of $Z(\Gamma)$. -/
theorem ext_coords {x y : zigzagAlgebra K G}
    (hV : ∀ i : V, vertexCoord K G i x = vertexCoord K G i y)
    (hA : ∀ {i j : V} (h : G.Adj i j), arrowCoord K G h x = arrowCoord K G h y)
    (hC : ∀ i : V, cycleCoord K G i x = cycleCoord K G i y) : x = y := by
  apply (zigzagAlgebraBasis K G).repr.injective
  ext (i | (d | i))
  · exact hV i
  · exact hA d.adj.symm
  · exact hC i

/-- Generator extensionality for $K$-linear maps out of $Z(\Gamma)$. -/
theorem linearMap_ext_generators {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : zigzagAlgebra K G →ₗ[K] M}
    (hV : ∀ i : V, f (vertexIdem K G i) = g (vertexIdem K G i))
    (hA : ∀ {i j : V} (h : G.Adj i j), f (arrowGen K G h) = g (arrowGen K G h))
    (hC : ∀ i : V, f (cycleGen K G i) = g (cycleGen K G i)) : f = g := by
  apply (zigzagAlgebraBasis K G).ext
  rintro (i | (d | i))
  · exact hV i
  · exact hA d.adj.symm
  · exact hC i

/-- Construct a $K$-linear map $Z(\Gamma) \to_K M$ from its values on $e^i$, $\alpha^{ij}$, and
$c^i$. -/
noncomputable def mkLinearMap {M : Type*} [AddCommMonoid M] [Module K M]
    (fVertex : V → M) (fArrow : ∀ i j : V, G.Adj i j → M) (fCycle : V → M) :
    zigzagAlgebra K G →ₗ[K] M :=
  (zigzagAlgebraBasis K G).constr K fun
    | .inl i => fVertex i
    | .inr (.inl d) => fArrow d.snd d.fst d.adj.symm
    | .inr (.inr i) => fCycle i

theorem mkLinearMap_def {M : Type*} [AddCommMonoid M] [Module K M]
    (fVertex : V → M) (fArrow : ∀ i j : V, G.Adj i j → M) (fCycle : V → M) :
    mkLinearMap K G fVertex fArrow fCycle =
      (zigzagAlgebraBasis K G).constr K fun
        | .inl i => fVertex i
        | .inr (.inl d) => fArrow d.snd d.fst d.adj.symm
        | .inr (.inr i) => fCycle i := by rfl

@[simp]
theorem mkLinearMap_vertexIdem {M : Type*} [AddCommMonoid M] [Module K M]
    (fVertex : V → M) (fArrow : ∀ i j : V, G.Adj i j → M) (fCycle : V → M) (i : V) :
    mkLinearMap K G fVertex fArrow fCycle (vertexIdem K G i) = fVertex i := by
  simp [mkLinearMap_def, vertexIdem_def]

@[simp]
theorem mkLinearMap_arrowGen {M : Type*} [AddCommMonoid M] [Module K M]
    (fVertex : V → M) (fArrow : ∀ i j : V, G.Adj i j → M) (fCycle : V → M)
    {i j : V} (h : G.Adj i j) :
    mkLinearMap K G fVertex fArrow fCycle (arrowGen K G h) = fArrow i j h := by
  simp [mkLinearMap_def, arrowGen_def]

@[simp]
theorem mkLinearMap_cycleGen {M : Type*} [AddCommMonoid M] [Module K M]
    (fVertex : V → M) (fArrow : ∀ i j : V, G.Adj i j → M) (fCycle : V → M) (i : V) :
    mkLinearMap K G fVertex fArrow fCycle (cycleGen K G i) = fCycle i := by
  simp [mkLinearMap_def, cycleGen_def]

/-- Left multiplication by $\alpha^{ij}$: $\alpha^{ij} x = k_j \alpha^{ij} + t_{ji} c^i$. -/
theorem arrowGen_mul {i j : V} (h : G.Adj i j) (x : zigzagAlgebra K G) :
    arrowGen K G h * x =
      vertexCoord K G j x • arrowGen K G h + arrowCoord K G h.symm x • cycleGen K G i := by
  classical
  cases nonempty_fintype V
  conv_lhs => rw [eq_sum_coords K G x]
  simp only [mul_add, Finset.mul_sum, mul_smul_comm, arrowGen_mul_cycleGen, smul_zero,
    Finset.sum_const_zero, add_zero]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [arrowGen_mul_vertexIdem_of_ne K G h hr]
    · simp
  · rw [Finset.sum_eq_single (⟨(i, j), h⟩ : G.Dart)]
    · simp
    · intro d _ hd
      have hne : d.snd ≠ j ∨ d.fst ≠ i := by
        by_contra! h'
        exact hd (SimpleGraph.Dart.ext _ _ (Prod.ext h'.2 h'.1))
      simp [arrowGen_mul_arrowGen_of_ne K G h d.adj.symm hne]
    · simp

/-- Right multiplication by $\alpha^{ij}$: $x \alpha^{ij} = k_i \alpha^{ij} + t_{ji} c^j$. -/
theorem mul_arrowGen {i j : V} (h : G.Adj i j) (x : zigzagAlgebra K G) :
    x * arrowGen K G h =
      vertexCoord K G i x • arrowGen K G h + arrowCoord K G h.symm x • cycleGen K G j := by
  classical
  cases nonempty_fintype V
  conv_lhs => rw [eq_sum_coords K G x]
  simp only [add_mul, Finset.sum_mul, smul_mul_assoc, cycleGen_mul_arrowGen, smul_zero,
    Finset.sum_const_zero, add_zero]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr; simp [vertexIdem_mul_arrowGen_of_ne K G h hr]
    · simp
  · rw [Finset.sum_eq_single (⟨(i, j), h⟩ : G.Dart)]
    · simp
    · intro d _ hd
      have hne : i ≠ d.fst ∨ j ≠ d.snd := by
        by_contra! h'
        exact hd (SimpleGraph.Dart.ext _ _ (Prod.ext h'.1.symm h'.2.symm))
      simp [arrowGen_mul_arrowGen_of_ne K G d.adj.symm h hne]
    · simp

theorem cycleGen_mul (i : V) (x : zigzagAlgebra K G) :
    cycleGen K G i * x = vertexCoord K G i x • cycleGen K G i := by
  classical
  cases nonempty_fintype V
  conv_lhs => rw [eq_sum_coords K G x]
  simp [mul_add, Finset.mul_sum, cycleGen_mul_vertexIdem, smul_ite]

theorem mul_cycleGen (i : V) (x : zigzagAlgebra K G) :
    x * cycleGen K G i = vertexCoord K G i x • cycleGen K G i := by
  classical
  cases nonempty_fintype V
  conv_lhs => rw [eq_sum_coords K G x]
  simp [add_mul, Finset.sum_mul, vertexIdem_mul_cycleGen, smul_ite]

/-- Diagonal Peirce corner $e^i x e^i = k_i e^i + l_i c^i$. -/
theorem vertexIdem_mul_mul_self (i : V) (x : zigzagAlgebra K G) :
    vertexIdem K G i * x * vertexIdem K G i =
      vertexCoord K G i x • vertexIdem K G i + cycleCoord K G i x • cycleGen K G i :=
  zigzagAlgebraBasis_inl_mul_mul_self K G i x

/-- Adjacent Peirce corner $e^i x e^j = t_{ij} \alpha^{ij}$ for $i \sim j$. -/
theorem vertexIdem_mul_mul_of_adj {i j : V} (h : G.Adj i j) (x : zigzagAlgebra K G) :
    vertexIdem K G i * x * vertexIdem K G j = arrowCoord K G h x • arrowGen K G h := by
  classical
  cases nonempty_fintype V
  conv_lhs => rw [eq_sum_coords K G x]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hV : (∑ r : V, vertexCoord K G r x • (vertexIdem K G i * vertexIdem K G r *
      vertexIdem K G j)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hir : i = r
    · subst hir; simp [vertexIdem_mul_of_ne K G h.ne]
    · simp [vertexIdem_mul_of_ne K G hir]
  have hC : (∑ r : V, cycleCoord K G r x • (vertexIdem K G i * cycleGen K G r *
      vertexIdem K G j)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hir : i = r
    · subst hir; simp [cycleGen_mul_vertexIdem_of_ne K G h.ne]
    · simp [vertexIdem_mul_cycleGen_of_ne K G hir]
  rw [hV, hC, zero_add, add_zero, Finset.sum_eq_single (⟨(j, i), h.symm⟩ : G.Dart)]
  · simp
  · intro d _ hd
    by_cases his : i = d.snd
    · have hfj : d.fst ≠ j := fun hfj ↦
        hd (SimpleGraph.Dart.ext _ _ (Prod.ext hfj his.symm))
      subst his
      simp [arrowGen_mul_vertexIdem_of_ne K G d.adj.symm hfj.symm]
    · simp [vertexIdem_mul_arrowGen_of_ne K G d.adj.symm his]
  · simp

theorem vertexIdem_mul_mul_eq_zero_of_ne_of_not_adj {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j)
    (x : zigzagAlgebra K G) : vertexIdem K G i * x * vertexIdem K G j = 0 :=
  zigzagAlgebraBasis_inl_mul_mul_eq_zero_of_ne_of_not_adj K G hij hadj x

end CoordinatesAndLinearMaps

section TypeAExample

/-- The type $A_n$ zigzag algebra over $K$, defined on `SimpleGraph.pathGraph n`. -/
noncomputable abbrev TypeAZigzagAlgebra (K : Type*) [CommRing K] (n : ℕ) :=
  zigzagAlgebra K (SimpleGraph.pathGraph n)

/-- Adjacency between consecutive vertices $k$ and $k + 1$ in the type-$A_n$ path graph. -/
theorem typeAAdj {n : ℕ} (k : Fin (n - 1)) :
    (SimpleGraph.pathGraph n).Adj ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ :=
  SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)

/-- Forward arrow $\alpha_k : k \to k + 1$ in the type $A_n$ zigzag quiver. -/
noncomputable def typeAAlpha (K : Type*) [CommRing K] (n : ℕ) (k : Fin (n - 1)) :
    TypeAZigzagAlgebra K n :=
  arrowGen K (SimpleGraph.pathGraph n) (typeAAdj k)

theorem typeAAlpha_def (K : Type*) [CommRing K] (n : ℕ) (k : Fin (n - 1)) :
    typeAAlpha K n k = arrowGen K (SimpleGraph.pathGraph n) (typeAAdj k) := by rfl

/-- Reverse arrow $\alpha_k' : k + 1 \to k$ in the type $A_n$ zigzag quiver. -/
noncomputable def typeAAlphaPrime (K : Type*) [CommRing K] (n : ℕ) (k : Fin (n - 1)) :
    TypeAZigzagAlgebra K n :=
  arrowGen K (SimpleGraph.pathGraph n) (typeAAdj k).symm

theorem typeAAlphaPrime_def (K : Type*) [CommRing K] (n : ℕ) (k : Fin (n - 1)) :
    typeAAlphaPrime K n k = arrowGen K (SimpleGraph.pathGraph n) (typeAAdj k).symm := by rfl

/-- In $Z(A_n)$, $\alpha_k \alpha_k'$ equals the $2$-cycle generator $c^k$. -/
@[simp]
theorem typeAAlpha_mul_typeAAlphaPrime (K : Type*) [CommRing K] (n : ℕ) (k : Fin (n - 1)) :
    typeAAlpha K n k * typeAAlphaPrime K n k =
      cycleGen K (SimpleGraph.pathGraph n) ⟨k.val, by omega⟩ :=
  arrowGen_mul_arrowGen_symm K (SimpleGraph.pathGraph n) (typeAAdj k)

/-- In $Z(A_n)$, $\alpha_k' \alpha_k$ equals the $2$-cycle generator $c^{k+1}$. -/
@[simp]
theorem typeAAlphaPrime_mul_typeAAlpha (K : Type*) [CommRing K] (n : ℕ) (k : Fin (n - 1)) :
    typeAAlphaPrime K n k * typeAAlpha K n k =
      cycleGen K (SimpleGraph.pathGraph n) ⟨k.val + 1, by omega⟩ :=
  arrowGen_mul_arrowGen_symm K (SimpleGraph.pathGraph n) (typeAAdj k).symm

/-- Overlapping interior $2$-cycles in $Z(A_n)$ coincide: $\alpha_k' \alpha_k =
\alpha_{k+1} \alpha_{k+1}'$. -/
theorem typeAAlphaPrime_mul_typeAAlpha_eq_succ (K : Type*) [CommRing K] (n : ℕ)
    {k l : Fin (n - 1)} (hkl : k.val + 1 = l.val) :
    typeAAlphaPrime K n k * typeAAlpha K n k =
      typeAAlpha K n l * typeAAlphaPrime K n l := by
  rw [typeAAlphaPrime_mul_typeAAlpha, typeAAlpha_mul_typeAAlphaPrime]
  exact congrArg (cycleGen K (SimpleGraph.pathGraph n)) (Fin.ext hkl)

/-- Any product $\alpha_k \alpha_l$ of two forward arrows in $Z(A_n)$ vanishes. -/
@[simp]
theorem typeAAlpha_mul_typeAAlpha (K : Type*) [CommRing K] (n : ℕ) (k l : Fin (n - 1)) :
    typeAAlpha K n k * typeAAlpha K n l = 0 := by
  apply arrowGen_mul_arrowGen_of_ne
  by_cases h : l.val = k.val + 1
  · right; intro heq; have hv := congrArg Fin.val heq; simp only at hv; omega
  · left; intro heq; exact h (congrArg Fin.val heq)

/-- Any product $\alpha_k' \alpha_l'$ of two reverse arrows in $Z(A_n)$ vanishes. -/
@[simp]
theorem typeAAlphaPrime_mul_typeAAlphaPrime (K : Type*) [CommRing K] (n : ℕ)
    (k l : Fin (n - 1)) : typeAAlphaPrime K n k * typeAAlphaPrime K n l = 0 := by
  apply arrowGen_mul_arrowGen_of_ne
  by_cases h : l.val + 1 = k.val
  · right; intro heq; have hv := congrArg Fin.val heq; simp only at hv; omega
  · left; intro heq; exact h (congrArg Fin.val heq)

/-- Every finite nonempty path graph `SimpleGraph.pathGraph n` ($1 \le n$) is a tree. -/
theorem isTree_pathGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by omega)

theorem card_edgeFinset_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).edgeFinset.card = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Finset.eq_empty_of_isEmpty (SimpleGraph.pathGraph 0).edgeFinset]
  · have hcard := (isTree_pathGraph_of_one_le hn).card_edgeFinset
    rw [Fintype.card_fin] at hcard; omega

/-- Over any nontrivial commutative ring $K$, the type-$A_n$ zigzag algebra ($1 \le n$) has free
rank $4n - 2$. -/
theorem finrank_typeAZigzagAlgebra (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ}
    (hn : 1 ≤ n) : Module.finrank K (TypeAZigzagAlgebra K n) = 4 * n - 2 := by
  rw [TypeAZigzagAlgebra, finrank_zigzagAlgebra, Fintype.card_fin, card_edgeFinset_pathGraph]
  omega

end TypeAExample

section BasisAndCenter

variable (K : Type*) [CommRing K] {V : Type*} [Finite V]

private def dartEquivTotalArrow (G : SimpleGraph V) :
    G.Dart ≃ DoubledQuiver.TotalArrow G where
  toFun d := (DoubledQuiver.totalArrowEquivDart G).symm d.symm
  invFun a := (DoubledQuiver.totalArrowEquivDart G a).symm
  left_inv d := by simp
  right_inv a := by simp

/-- $K$-basis of $Z(\Gamma)$ indexed by $Q_0 \sqcup Q_1 \sqcup Q_0$ mapping to
$\{e^i \mid i \in Q_0\}$, $\{\alpha^{ij} \mid (i \to j) \in Q_1\}$, and $\{c^i \mid i \in Q_0\}$. -/
noncomputable def quiverBasis (G : SimpleGraph V) :
    Module.Basis (V ⊕ DoubledQuiver.TotalArrow G ⊕ V) K (zigzagAlgebra K G) :=
  (zigzagAlgebraBasis K G).reindex
    (Equiv.sumCongr (Equiv.refl V) (Equiv.sumCongr (dartEquivTotalArrow G) (Equiv.refl V)))

@[simp]
theorem quiverBasis_inl (G : SimpleGraph V) (i : V) :
    quiverBasis K G (.inl i) = vertexIdem K G i := by
  simp [quiverBasis, vertexIdem_def]

@[simp]
theorem quiverBasis_arrow (G : SimpleGraph V) {i j : V} (h : G.Adj i j) :
    quiverBasis K G (.inr (.inl ⟨DoubledQuiver.vertex G i, DoubledQuiver.vertex G j,
      DoubledQuiver.arrow G h⟩)) = arrowGen K G h := by
  simp [quiverBasis, dartEquivTotalArrow, arrowGen_def]

@[simp]
theorem quiverBasis_inr_inr (G : SimpleGraph V) (i : V) :
    quiverBasis K G (.inr (.inr i)) = cycleGen K G i := by
  simp [quiverBasis, cycleGen_def]

/-- Every cycle generator $c^i$ belongs to the center $C(Z(\Gamma))$. -/
theorem cycleGen_mem_center (G : SimpleGraph V) (i : V) :
    cycleGen K G i ∈ Subalgebra.center K (zigzagAlgebra K G) := by
  rw [cycleGen_def, ← coe_zigzagAlgebraCenterBasis_inr]
  exact (zigzagAlgebraCenterBasis K G (.inr i)).2

private noncomputable def connectedComponentSumEquivOption {G : SimpleGraph V}
    (hconn : G.Connected) : G.ConnectedComponent ⊕ V ≃ Option V := by
  have : Subsingleton G.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  let c₀ : G.ConnectedComponent := G.connectedComponentMk hconn.nonempty.some
  exact
    { toFun := fun | .inl _ => none | .inr i => some i
      invFun := fun | none => .inl c₀ | some i => .inr i
      left_inv := fun
        | .inl c => congrArg Sum.inl (Subsingleton.elim c₀ c)
        | .inr _ => rfl
      right_inv := fun | none => rfl | some _ => rfl }

/-- For a connected finite simple graph $\Gamma$, the center $C(Z(\Gamma))$ has $K$-basis
$\{1\} \cup \{c^i \mid i \in Q_0\}$ indexed by `Option V`. -/
noncomputable def centerBasisOfConnected {G : SimpleGraph V} (hconn : G.Connected) :
    Module.Basis (Option V) K (Subalgebra.center K (zigzagAlgebra K G)) :=
  (zigzagAlgebraCenterBasis K G).reindex (connectedComponentSumEquivOption hconn)

@[simp]
theorem centerBasisOfConnected_none {G : SimpleGraph V} (hconn : G.Connected) :
    centerBasisOfConnected K hconn none = 1 := by
  have : Subsingleton G.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  ext : 1
  apply zigzagAlgebra.ext
  intro D
  obtain rfl : D = G.connectedComponentMk hconn.nonempty.some := Subsingleton.elim _ _
  unfold centerBasisOfConnected connectedComponentSumEquivOption
  simp

theorem coe_centerBasisOfConnected_none {G : SimpleGraph V} (hconn : G.Connected) :
    (centerBasisOfConnected K hconn none : zigzagAlgebra K G) = 1 := by simp

@[simp]
theorem coe_centerBasisOfConnected_some {G : SimpleGraph V} (hconn : G.Connected) (i : V) :
    (centerBasisOfConnected K hconn (some i) : zigzagAlgebra K G) = cycleGen K G i := by
  unfold centerBasisOfConnected connectedComponentSumEquivOption
  simp [coe_zigzagAlgebraCenterBasis_inr, cycleGen_def]

theorem centerBasisOfConnected_some {G : SimpleGraph V} (hconn : G.Connected) (i : V) :
    centerBasisOfConnected K hconn (some i) = ⟨cycleGen K G i, cycleGen_mem_center K G i⟩ := by
  ext : 1; exact coe_centerBasisOfConnected_some K hconn i

/-- Free $K$-rank of $Z(\Gamma)$ in terms of the doubled quiver:
$\dim_K Z(\Gamma) = 2 |Q_0| + |Q_1|$. -/
theorem finrank_zigzagAlgebra_eq_card_quiver [Nontrivial K] {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Module.finrank K (zigzagAlgebra K G) =
      2 * Fintype.card W + Fintype.card (DoubledQuiver.TotalArrow G) := by
  rw [finrank_zigzagAlgebra K G, DoubledQuiver.card_totalArrow_eq_twice_card_edges]

/-- Free $K$-rank of $Z(\Gamma)$ in terms of vertices and undirected edges:
$\dim_K Z(\Gamma) = 2 |\Gamma_0| + 2 |E(\Gamma)|$. -/
theorem finrank_zigzagAlgebra_eq_two_card_add_two_edges [Nontrivial K] {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Module.finrank K (zigzagAlgebra K G) = 2 * Fintype.card W + 2 * G.edgeFinset.card :=
  finrank_zigzagAlgebra K G

/-- For any finite tree $\Gamma$, $\dim_K Z(\Gamma) = 4 |\Gamma_0| - 2$. -/
theorem finrank_zigzagAlgebra_of_isTree [Nontrivial K] {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.IsTree) :
    Module.finrank K (zigzagAlgebra K G) = 4 * Fintype.card W - 2 := by
  classical
  have hcard := hG.card_edgeFinset
  rw [finrank_zigzagAlgebra K G]; omega

/-- For any finite connected graph $\Gamma$, the center $C(Z(\Gamma))$ has free $K$-rank
$|Q_0| + 1$. -/
theorem finrank_center_zigzagAlgebra_eq [Nontrivial K] {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hconn : G.Connected) :
    Module.finrank K (Subalgebra.center K (zigzagAlgebra K G)) = Fintype.card W + 1 := by
  rw [finrank_center_zigzagAlgebra_of_connected K G hconn, Nat.card_eq_fintype_card]

end BasisAndCenter

end Papers.arxiv_2303_00349
