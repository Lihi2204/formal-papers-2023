module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Centers of
   quantum-Wajsberg algebras", arXiv:2311.02483v1, https://arxiv.org/abs/2311.02483. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_02483/README.md.
-/

public import Papers.arxiv_2311_02483.Basic
public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import PaperLib.Order.Lattice.InvolutionKleeneLattice

/-!
# The OML-Center of Quantum-Wajsberg Algebras

This module formalizes Section 5 (*The OML-center of quantum-Wajsberg algebras*) of L. C. Ciungu,
*Centers of quantum-Wajsberg algebras* (`arXiv:2311.02483v1`) on canonical
`QuantumWajsbergAlgebra`, `Ortholattice`, `ComplOrthomodularLattice`, and `OrthomodularLattice`
carriers under standard Lean axioms.

Given a quantum-Wajsberg algebra $X$, its orthomodular center (OML-center)
$\mathcal{O}(X) = \{x \in X \mid x = x^* \to x\}$ is closed under $0$, $1$, ${}^*$, and $\to$,
forming a subalgebra `omlCenterSubalgebra X : QWSubalgebra X`. Equipped with the derived join
$x \Cup_L y = x^* \to y$, meet $x \Cap_L y = x \odot y$, complement $x^*$, constants $0, 1$, and
quantum order $\le_Q$ (which coincides on $\mathcal{O}(X)$ with $x \le_L y \iff x^* \to y = y$),
the bundled carrier `OMLCenter X` is an orthomodular lattice. Conversely, every orthomodular
lattice determines a quantum-Wajsberg algebra with $x \to y = x' \vee y$, yielding a termwise
equivalence between orthomodular lattices and quantum-Wajsberg algebras satisfying
$x = x^* \to x$.

## Main declarations

- `Papers.arxiv_2311_02483.zero_mem_omlCenterSet`,
  `Papers.arxiv_2311_02483.one_mem_omlCenterSet`,
  `Papers.arxiv_2311_02483.bCompl_mem_omlCenterSet`,
  `Papers.arxiv_2311_02483.imp_mem_omlCenterSet`: closure of $\mathcal{O}(X)$ under $0$, $1$,
  ${}^*$, and $\to$.
- `Papers.arxiv_2311_02483.omlCenterSubalgebra`: the OML-center as a bundled `QWSubalgebra X`.
- `Papers.arxiv_2311_02483.mem_omlCenterSet_iff_bCompl_cup_eq_one`,
  `Papers.arxiv_2311_02483.mem_omlCenterSet_iff_bCompl_cap_eq_zero`: characterizations of
  $\mathcal{O}(X)$ via $x^* \Cup x = 1$ and $x^* \Cap x = 0$.
- `Papers.arxiv_2311_02483.OMLCenter`: bundled carrier of $\mathcal{O}(X)$ carrying canonical
  `Lattice`, `BoundedOrder`, `Ortholattice`, `ComplOrthomodularLattice`, and
  `OrthomodularLattice` instances.
- `Papers.arxiv_2311_02483.exists_complOrthomodularLattice_iff_omlCenterSet_eq_univ`:
  $(X, \Cap_L, \Cup_L, {}^*, 0, 1)$ is an orthomodular lattice if and only if
  $\mathcal{O}(X) = X$.
- `Papers.arxiv_2311_02483.equivOMLQuantumWajsbergAlgebra`: bundled subvariety equivalence
  between `ComplOrthomodularLattice Y` and quantum-Wajsberg algebras on `Y` satisfying
  $x = x^* \to x$.

## Source correspondence

Corresponds to Section 5 of L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v1`) (Example 5.13 and Remark 5.14 are formalized in `Examples.lean`):

- Section 5 inline (`main.tex` line 788): `zero_mem_omlCenterSet`, `one_mem_omlCenterSet`.
- Lemma 5.1: `bCompl_mem_omlCenterSet`, `bCompl_mem_omlCenterSet_iff`,
  `bCompl_imp_mem_omlCenterSet`, `imp_mem_omlCenterSet`.
- Corollary 5.2: `mem_omlCenterSet_iff_bCompl_eq`,
  `omlCenterSet_eq_setOf_bCompl_eq_imp_bCompl`, `omlCenterSubalgebra`,
  `cap_mem_omlCenterSet`, `cup_mem_omlCenterSet`, `odot_mem_omlCenterSet`.
- Proposition 5.3: `mem_omlCenterSet_iff_bCompl_cup_eq_one`,
  `mem_omlCenterSet_iff_bCompl_cap_eq_zero`, `omlCenterSet_eq_setOf_bCompl_cup_eq_one`,
  `omlCenterSet_eq_setOf_bCompl_cap_eq_zero`.
- Proposition 5.4: `imp_imp_of_mem_omlCenterSet`,
  `imp_imp_self_of_mem_omlCenterSet`, `bCompl_imp_imp_of_mem_omlCenterSet`,
  `bCompl_imp_self_of_mem_omlCenterSet`.
- Section 5 inline (`main.tex` lines 833–835): `cupL_eq_bCompl_capL_bCompl`,
  `capL_eq_bCompl_cupL_bCompl`, `cupL_mem_omlCenterSet`, `capL_mem_omlCenterSet`.
- Proposition 5.5: `leL_iff_leQ_of_mem_omlCenterSet`, `cup_leQ_cupL`,
  `capL_leQ_cap`, `cupL_imp_bCompl_of_mem_omlCenterSet`,
  `bCompl_capL_imp_of_mem_omlCenterSet`, `bCompl_cupL_imp_of_mem_omlCenterSet`,
  `capL_imp_bCompl_of_mem_omlCenterSet`, `OMLCenter`, `OMLCenter.instLattice`,
  `OMLCenter.instBoundedOrder`.
- Corollary 5.6: `leQ_iff_eq_cupL_of_mem_omlCenterSet`,
  `cup_eq_bCompl_imp_cupL`.
- Proposition 5.7: `cupL_leQ_of_mem_omlCenterSet`,
  `leQ_capL_of_mem_omlCenterSet`, `isLUB_cupL_omlCenter`, `isGLB_capL_omlCenter`.
- Definition 5.8 and Theorem 5.9:
  `instOrtholatticeOMLCenter`, `instComplOrthomodularLatticeOMLCenter`,
  `instOrthomodularLatticeOMLCenter`.
- Theorem 5.10: `complOrthomodularLatticeToQuantumWajsbergAlgebra`,
  `orthomodularLatticeToQuantumWajsbergAlgebra`, `orthomodular_of_quantumWajsbergAlgebra_imp_eq`.
- Corollary 5.11 and Corollary 5.12:
  `omlCenterSet_eq_univ_iff`, `omlCenterSet_eq_univ_iff_bCompl_cup_eq_one`,
  `omlCenterSet_eq_univ_iff_bCompl_cap_eq_zero`, `omlCenterSubalgebra_eq_top_iff`,
  `exists_complOrthomodularLattice_iff_omlCenterSet_eq_univ`, `equivOMLQuantumWajsbergAlgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Closure Properties and Subalgebra Structure of $\mathcal{O}(X)$ -/

section SubalgebraAndCharacterizations

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- The bottom element $0$ belongs to the OML-center $\mathcal{O}(X)$. -/
theorem zero_mem_omlCenterSet : (0 : X) ∈ omlCenterSet X := by
  rw [mem_omlCenterSet_iff, bCompl_zero, one_imp]

/-- The top element $1$ belongs to the OML-center $\mathcal{O}(X)$. -/
theorem one_mem_omlCenterSet : (1 : X) ∈ omlCenterSet X := by
  rw [mem_omlCenterSet_iff, imp_one]

/-- The OML-center $\mathcal{O}(X)$ is closed under complementation $x^*$. -/
theorem bCompl_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) :
    bCompl x ∈ omlCenterSet X := by
  rw [mem_omlCenterSet_iff] at hx ⊢
  rw [bCompl_bCompl]
  exact (eq_imp_iff x (bCompl x)).mp hx

/-- An element belongs to $\mathcal{O}(X)$ if and only if its complement belongs to
$\mathcal{O}(X)$. -/
theorem bCompl_mem_omlCenterSet_iff {x : X} :
    bCompl x ∈ omlCenterSet X ↔ x ∈ omlCenterSet X :=
  ⟨fun h ↦ by
    have hb := bCompl_mem_omlCenterSet h
    rwa [bCompl_bCompl] at hb, bCompl_mem_omlCenterSet⟩

/-- If $x, y \in \mathcal{O}(X)$, then $x^* \to y \in \mathcal{O}(X)$. -/
theorem bCompl_imp_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) :
    imp (bCompl x) y ∈ omlCenterSet X := by
  rw [mem_omlCenterSet_iff] at hx hy ⊢
  rw [bCompl_imp_self_eq_bCompl, ← hx, ← hy]

/-- The OML-center $\mathcal{O}(X)$ is closed under implication $\to$. -/
theorem imp_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) :
    imp x y ∈ omlCenterSet X := by
  have h := bCompl_imp_mem_omlCenterSet (bCompl_mem_omlCenterSet hx) hy
  rwa [bCompl_bCompl] at h

/-- Membership in $\mathcal{O}(X)$ is equivalent to the dual fixed-point identity
$x^* = x \to x^*$. -/
theorem mem_omlCenterSet_iff_bCompl_eq {x : X} :
    x ∈ omlCenterSet X ↔ bCompl x = imp x (bCompl x) := by
  rw [mem_omlCenterSet_iff, eq_imp_iff]

/-- Description of $\mathcal{O}(X)$ as $\{x \in X \mid x^* = x \to x^*\}$. -/
theorem omlCenterSet_eq_setOf_bCompl_eq_imp_bCompl :
    omlCenterSet X = {x : X | bCompl x = imp x (bCompl x)} := by
  ext x; exact mem_omlCenterSet_iff_bCompl_eq

end SubalgebraAndCharacterizations

/-- The OML-center $\mathcal{O}(X)$ as a bundled quantum-Wajsberg subalgebra of $X$. -/
def omlCenterSubalgebra (X : Type*) [QuantumWajsbergAlgebra X] : QWSubalgebra X where
  carrier := omlCenterSet X
  zero_mem' := zero_mem_omlCenterSet
  one_mem' := one_mem_omlCenterSet
  imp_mem' := imp_mem_omlCenterSet

/-- Definitional unfolding of `omlCenterSubalgebra`. -/
theorem omlCenterSubalgebra_def (X : Type*) [QuantumWajsbergAlgebra X] :
    omlCenterSubalgebra X =
      ⟨omlCenterSet X, zero_mem_omlCenterSet, one_mem_omlCenterSet, imp_mem_omlCenterSet⟩ := by
  rfl

/-- Carrier coercion of `omlCenterSubalgebra X` is `omlCenterSet X`. -/
@[simp, grind =] theorem coe_omlCenterSubalgebra (X : Type*) [QuantumWajsbergAlgebra X] :
    ((omlCenterSubalgebra X : QWSubalgebra X) : Set X) = omlCenterSet X := by rfl

section OMLCenterCharacterizations

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Membership in `omlCenterSubalgebra X` coincides with membership in `omlCenterSet X`. -/
@[simp, grind =] theorem mem_omlCenterSubalgebra_iff {x : X} :
    x ∈ omlCenterSubalgebra X ↔ x ∈ omlCenterSet X := Iff.rfl

/-- The OML-center $\mathcal{O}(X)$ is closed under the derived meet $\Cap$. -/
theorem cap_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) : cap x y ∈ omlCenterSet X :=
  (omlCenterSubalgebra X).cap_mem hx hy

/-- The OML-center $\mathcal{O}(X)$ is closed under the derived join $\Cup$. -/
theorem cup_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) : cup x y ∈ omlCenterSet X :=
  (omlCenterSubalgebra X).cup_mem hx hy

/-- The OML-center $\mathcal{O}(X)$ is closed under the derived multiplication $\odot$. -/
theorem odot_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) : odot x y ∈ omlCenterSet X :=
  (omlCenterSubalgebra X).odot_mem hx hy

/-- An element $x \in X$ belongs to $\mathcal{O}(X)$ if and only if $x^* \Cup x = 1$. -/
theorem mem_omlCenterSet_iff_bCompl_cup_eq_one {x : X} :
    x ∈ omlCenterSet X ↔ cup (bCompl x) x = 1 := by
  rw [mem_omlCenterSet_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · rw [cup_def, ← hx, BEAlgebra.imp_self]
  · rw [cup_def] at h
    exact eq_of_leQ_of_le (leQ_bCompl_imp x x) ((le_iff_imp_eq_one _ _).mpr h)

/-- An element $x \in X$ belongs to $\mathcal{O}(X)$ if and only if $x^* \Cap x = 0$. -/
theorem mem_omlCenterSet_iff_bCompl_cap_eq_zero {x : X} :
    x ∈ omlCenterSet X ↔ cap (bCompl x) x = 0 := by
  rw [← bCompl_mem_omlCenterSet_iff, mem_omlCenterSet_iff_bCompl_cup_eq_one,
    cap_eq_bCompl_cup_bCompl, ← bCompl_one, bCompl_inj]

/-- Characterization $\mathcal{O}(X) = \{x \in X \mid x^* \Cup x = 1\}$. -/
theorem omlCenterSet_eq_setOf_bCompl_cup_eq_one :
    omlCenterSet X = {x : X | cup (bCompl x) x = 1} := by
  ext x; exact mem_omlCenterSet_iff_bCompl_cup_eq_one

/-- Characterization $\mathcal{O}(X) = \{x \in X \mid x^* \Cap x = 0\}$. -/
theorem omlCenterSet_eq_setOf_bCompl_cap_eq_zero :
    omlCenterSet X = {x : X | cap (bCompl x) x = 0} := by
  ext x; exact mem_omlCenterSet_iff_bCompl_cap_eq_zero

/-! ### Implicative Identities for Elements of $\mathcal{O}(X)$ -/

/-- Contraction law $x \to (x \to y) = x \to y$ for $x \in \mathcal{O}(X)$ and any $y \in X$. -/
theorem imp_imp_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    imp x (imp x y) = imp x y := by
  calc
    imp x (imp x y)
      = imp (bCompl (imp x y)) (bCompl x) := (bCompl_imp_bCompl (imp x y) x).symm
    _ = imp x (imp (bCompl y) (bCompl x)) := bCompl_imp_imp_eq x y (bCompl x)
    _ = imp (bCompl y) (imp x (bCompl x)) := imp_left_comm x (bCompl y) (bCompl x)
    _ = imp (bCompl y) (bCompl x) := by rw [← mem_omlCenterSet_iff_bCompl_eq.mp hx]
    _ = imp x y := bCompl_imp_bCompl y x

/-- Peirce-type law $(x \to y) \to x = x$ for $x \in \mathcal{O}(X)$ and any $y \in X$. -/
theorem imp_imp_self_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    imp (imp x y) x = x :=
  ((eq_imp_iff (imp x y) x).mp (imp_imp_of_mem_omlCenterSet hx y).symm).symm

/-- Identity $(y \to x)^* \to x = y \to x$ for $x \in \mathcal{O}(X)$ and any $y \in X$. -/
theorem bCompl_imp_imp_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    imp (bCompl (imp y x)) x = imp y x := by
  rw [bCompl_imp_imp_eq, ← mem_omlCenterSet_iff.mp hx]

/-- Identity $(y \to x)^* \to (y \to x) = y \to (y \to x)$ for $x \in \mathcal{O}(X)$ and any
$y \in X$. -/
theorem bCompl_imp_self_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    imp (bCompl (imp y x)) (imp y x) = imp y (imp y x) := by
  have h := bCompl_imp_self_eq_bCompl x (bCompl y)
  rw [bCompl_imp_bCompl x y, ← mem_omlCenterSet_iff.mp hx, bCompl_bCompl y,
    imp_left_comm (bCompl x) y (bCompl y), bCompl_imp_bCompl x y] at h
  exact h

end OMLCenterCharacterizations

/-! ### Lattice Operations $\Cup_L$, $\Cap_L$, and $\le_L$ on $\mathcal{O}(X)$ -/

section LatticeStructure

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- De Morgan duality $x \Cup_L y = (x^* \Cap_L y^*)^*$ for $\Cup_L$ and $\Cap_L$. -/
theorem cupL_eq_bCompl_capL_bCompl (x y : X) :
    cupL x y = bCompl (capL (bCompl x) (bCompl y)) := by
  rw [cupL_def, capL_def, odot_def, bCompl_bCompl, bCompl_bCompl]

/-- De Morgan duality $x \Cap_L y = (x^* \Cup_L y^*)^*$ for $\Cap_L$ and $\Cup_L$. -/
theorem capL_eq_bCompl_cupL_bCompl (x y : X) :
    capL x y = bCompl (cupL (bCompl x) (bCompl y)) := by
  rw [capL_def, odot_def, cupL_def, bCompl_bCompl]

/-- The OML-center $\mathcal{O}(X)$ is closed under $\Cup_L$. -/
theorem cupL_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) : cupL x y ∈ omlCenterSet X := by
  rw [cupL_def]; exact bCompl_imp_mem_omlCenterSet hx hy

/-- The OML-center $\mathcal{O}(X)$ is closed under $\Cap_L$. -/
theorem capL_mem_omlCenterSet {x y : X}
    (hx : x ∈ omlCenterSet X) (hy : y ∈ omlCenterSet X) : capL x y ∈ omlCenterSet X := by
  rw [capL_def]; exact odot_mem_omlCenterSet hx hy

/-- In any quantum-Wajsberg algebra, $x \le_L y$ implies $x \le_Q y$. -/
theorem leQ_of_leL {x y : X} (h : leL x y) : leQ x y := by
  rw [← leL_iff.mp h]; exact leQ_bCompl_imp x y

/-- For any $x \in X$ and $y \in \mathcal{O}(X)$ (in particular, on $\mathcal{O}(X)$), the
relation $x \le_L y$ coincides with the quantum order $x \le_Q y$. -/
theorem leL_iff_leQ_of_mem_omlCenterSet {x y : X} (hy : y ∈ omlCenterSet X) :
    leL x y ↔ leQ x y := by
  refine ⟨leQ_of_leL, fun hxy ↦ ?_⟩
  rw [leL_iff]
  have h1 : leQ (imp (bCompl x) y) (imp (bCompl y) y) :=
    imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl hxy) y
  rw [← mem_omlCenterSet_iff.mp hy] at h1
  exact leQ_antisymm h1 (leQ_imp y (bCompl x))

/-- In any quantum-Wajsberg algebra, $x \Cup y \le_Q x \Cup_L y$. -/
theorem cup_leQ_cupL (x y : X) : leQ (cup x y) (cupL x y) := by
  rw [cup_def, cupL_def]
  have h : leQ (bCompl x) (imp x y) := by
    rw [bCompl_def]; exact imp_leQ_imp_of_leQ_right (zero_leQ y) x
  exact imp_leQ_imp_of_leQ_left h y

/-- In any quantum-Wajsberg algebra, $x \Cap_L y \le_Q x \Cap y$. -/
theorem capL_leQ_cap (x y : X) : leQ (capL x y) (cap x y) := by
  rw [capL_def, odot_def, cap_def]
  exact bCompl_leQ_bCompl
    (imp_leQ_imp_of_leQ_left (leQ_bCompl_imp x (bCompl y)) (bCompl y))

/-- For $x \in \mathcal{O}(X)$ and $y \in X$, $(x \Cup_L y) \to x^* = x^*$. -/
theorem cupL_imp_bCompl_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    imp (cupL x y) (bCompl x) = bCompl x := by
  rw [cupL_def]; exact imp_imp_self_of_mem_omlCenterSet (bCompl_mem_omlCenterSet hx) y

/-- For $x \in \mathcal{O}(X)$ and $y \in X$, $(x \Cap_L y)^* \to x = x$. -/
theorem bCompl_capL_imp_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    imp (bCompl (capL x y)) x = x := by
  rw [capL_def, odot_def, bCompl_bCompl]
  exact imp_imp_self_of_mem_omlCenterSet hx (bCompl y)

/-- For $x \in X$ and $y \in \mathcal{O}(X)$, $(x \Cup_L y)^* \to y = x \Cup_L y$. -/
theorem bCompl_cupL_imp_of_mem_omlCenterSet (x : X) {y : X} (hy : y ∈ omlCenterSet X) :
    imp (bCompl (cupL x y)) y = cupL x y := by
  rw [cupL_def]; exact bCompl_imp_imp_of_mem_omlCenterSet hy (bCompl x)

/-- For $x \in X$ and $y \in \mathcal{O}(X)$, $(x \Cap_L y) \to y^* = (x \Cap_L y)^*$. -/
theorem capL_imp_bCompl_of_mem_omlCenterSet (x : X) {y : X} (hy : y ∈ omlCenterSet X) :
    imp (capL x y) (bCompl y) = bCompl (capL x y) := by
  rw [capL_def, odot_def, bCompl_bCompl]
  exact bCompl_imp_imp_of_mem_omlCenterSet (bCompl_mem_omlCenterSet hy) x

/-- Commutativity of $\Cup_L$: $x \Cup_L y = y \Cup_L x$. -/
theorem cupL_comm (x y : X) : cupL x y = cupL y x := by rw [cupL_def, cupL_def, bCompl_imp_comm]

/-- Commutativity of $\Cap_L$: $x \Cap_L y = y \Cap_L x$. -/
theorem capL_comm (x y : X) : capL x y = capL y x := by rw [capL_def, capL_def, odot_comm]

/-- Associativity of $\Cup_L$: $(x \Cup_L y) \Cup_L z = x \Cup_L (y \Cup_L z)$. -/
theorem cupL_assoc (x y z : X) : cupL (cupL x y) z = cupL x (cupL y z) := by
  rw [cupL_def, cupL_def, bCompl_imp_imp_eq, ← cupL_def, ← cupL_def]

/-- Associativity of $\Cap_L$: $(x \Cap_L y) \Cap_L z = x \Cap_L (y \Cap_L z)$. -/
theorem capL_assoc (x y z : X) : capL (capL x y) z = capL x (capL y z) := by
  rw [capL_def, capL_def, odot_assoc, ← capL_def, ← capL_def]

/-- Idempotence of $\Cup_L$ on $\mathcal{O}(X)$: $x \Cup_L x = x$. -/
theorem cupL_self_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) : cupL x x = x := by
  rw [cupL_def, ← mem_omlCenterSet_iff.mp hx]

/-- Idempotence of $\Cap_L$ on $\mathcal{O}(X)$: $x \Cap_L x = x$. -/
theorem capL_self_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) : capL x x = x := by
  rw [capL_eq_bCompl_cupL_bCompl,
    cupL_self_of_mem_omlCenterSet (bCompl_mem_omlCenterSet hx), bCompl_bCompl]

/-- Absorption law $x \Cup_L (x \Cap_L y) = x$ for $x \in \mathcal{O}(X)$ and $y \in X$. -/
theorem cupL_capL_self_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    cupL x (capL x y) = x := by
  rw [cupL_def, capL_def, odot_def, bCompl_imp_bCompl]
  exact imp_imp_self_of_mem_omlCenterSet hx (bCompl y)

/-- Absorption law $x \Cap_L (x \Cup_L y) = x$ for $x \in \mathcal{O}(X)$ and $y \in X$. -/
theorem capL_cupL_self_of_mem_omlCenterSet {x : X} (hx : x ∈ omlCenterSet X) (y : X) :
    capL x (cupL x y) = x := by
  rw [capL_def, odot_def, cupL_def, imp_bCompl_comm x (imp (bCompl x) y),
    imp_imp_self_of_mem_omlCenterSet (bCompl_mem_omlCenterSet hx) y, bCompl_bCompl]

/-- Left identity $0 \Cup_L x = x$. -/
@[simp, grind =] theorem zero_cupL (x : X) : cupL (0 : X) x = x := by
  rw [cupL_def, bCompl_zero, one_imp]

/-- Right identity $x \Cup_L 0 = x$. -/
@[simp, grind =] theorem cupL_zero (x : X) : cupL x (0 : X) = x := by rw [cupL_comm, zero_cupL]

/-- Right annihilation $x \Cup_L 1 = 1$. -/
@[simp, grind =] theorem cupL_one (x : X) : cupL x (1 : X) = 1 := by rw [cupL_def, imp_one]

/-- Left annihilation $1 \Cup_L x = 1$. -/
@[simp, grind =] theorem one_cupL (x : X) : cupL (1 : X) x = 1 := by rw [cupL_comm, cupL_one]

/-- Left identity $1 \Cap_L x = x$. -/
@[simp, grind =] theorem one_capL (x : X) : capL (1 : X) x = x := by rw [capL_def, one_odot]

/-- Right identity $x \Cap_L 1 = x$. -/
@[simp, grind =] theorem capL_one (x : X) : capL x (1 : X) = x := by rw [capL_def, odot_one]

/-- Right annihilation $x \Cap_L 0 = 0$. -/
@[simp, grind =] theorem capL_zero (x : X) : capL x (0 : X) = 0 := by rw [capL_def, odot_zero]

/-- Left annihilation $0 \Cap_L x = 0$. -/
@[simp, grind =] theorem zero_capL (x : X) : capL (0 : X) x = 0 := by rw [capL_def, zero_odot]

/-- Complement meet law $x \Cap_L x^* = 0$. -/
@[simp, grind =] theorem capL_bCompl_self (x : X) : capL x (bCompl x) = 0 := by
  rw [capL_def, odot_bCompl_self]

/-- Complement join law $x \Cup_L x^* = 1$. -/
@[simp, grind =] theorem cupL_bCompl_self (x : X) : cupL x (bCompl x) = 1 := by
  rw [cupL_def, BEAlgebra.imp_self]

/-- For $x \in X$ and $y \in \mathcal{O}(X)$, $x \le_Q y$ holds if and only if
$y = y \Cup_L x$. -/
theorem leQ_iff_eq_cupL_of_mem_omlCenterSet {x y : X} (hy : y ∈ omlCenterSet X) :
    leQ x y ↔ y = cupL y x := by
  rw [← leL_iff_leQ_of_mem_omlCenterSet hy, leL_iff, eq_comm, bCompl_imp_comm, ← cupL_def]

/-- Representation $x \Cup y = (x \to y)^* \Cup_L y$ in any quantum-Wajsberg algebra. -/
theorem cup_eq_bCompl_imp_cupL (x y : X) : cup x y = cupL (bCompl (imp x y)) y := by
  rw [cup_def, cupL_def, bCompl_bCompl]

/-- Left upper-bound property $x \le_Q x \Cup_L y$. -/
theorem left_leQ_cupL (x y : X) : leQ x (cupL x y) := by rw [cupL_def]; exact leQ_bCompl_imp x y

/-- Right upper-bound property $y \le_Q x \Cup_L y$. -/
theorem right_leQ_cupL (x y : X) : leQ y (cupL x y) := by
  rw [cupL_def]; exact leQ_imp y (bCompl x)

/-- Least-upper-bound property of $\Cup_L$ in $\mathcal{O}(X)$: if $z \in \mathcal{O}(X)$,
$x \le_Q z$, and $y \le_Q z$, then $x \Cup_L y \le_Q z$. -/
theorem cupL_leQ_of_mem_omlCenterSet {x y z : X} (hz : z ∈ omlCenterSet X)
    (hx : leQ x z) (hy : leQ y z) : leQ (cupL x y) z := by
  rw [cupL_def]
  have h1 : leQ (imp (bCompl x) y) (imp (bCompl x) z) :=
    imp_leQ_imp_of_leQ_right hy (bCompl x)
  have h2 : leQ (imp (bCompl x) z) (imp (bCompl z) z) :=
    imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl hx) z
  rw [← mem_omlCenterSet_iff.mp hz] at h2
  exact leQ_trans h1 h2

/-- Left lower-bound property $x \Cap_L y \le_Q x$. -/
theorem capL_leQ_left (x y : X) : leQ (capL x y) x := by
  have h := bCompl_leQ_bCompl (left_leQ_cupL (bCompl x) (bCompl y))
  rwa [← capL_eq_bCompl_cupL_bCompl, bCompl_bCompl] at h

/-- Right lower-bound property $x \Cap_L y \le_Q y$. -/
theorem capL_leQ_right (x y : X) : leQ (capL x y) y := by rw [capL_comm]; exact capL_leQ_left y x

/-- Greatest-lower-bound property of $\Cap_L$ in $\mathcal{O}(X)$: if $z \in \mathcal{O}(X)$,
$z \le_Q x$, and $z \le_Q y$, then $z \le_Q x \Cap_L y$. -/
theorem leQ_capL_of_mem_omlCenterSet {x y z : X} (hz : z ∈ omlCenterSet X)
    (hx : leQ z x) (hy : leQ z y) : leQ z (capL x y) := by
  have hcup : leQ (cupL (bCompl x) (bCompl y)) (bCompl z) :=
    cupL_leQ_of_mem_omlCenterSet (bCompl_mem_omlCenterSet hz)
      (bCompl_leQ_bCompl hx) (bCompl_leQ_bCompl hy)
  have hb := bCompl_leQ_bCompl hcup
  rwa [← capL_eq_bCompl_cupL_bCompl, bCompl_bCompl] at hb

end LatticeStructure

/-- Bundled carrier of the orthomodular center $\mathcal{O}(X) = \{x \in X \mid x = x^* \to x\}$
of a quantum-Wajsberg algebra $X$, equipped with its canonical lattice operations $\Cup_L$,
$\Cap_L$, orthocomplement ${}^*$, constants $0, 1$, and order $\le_Q$ (avoiding any `LE`
diamond with the non-antisymmetric BE order on `omlCenterSubalgebra X`). -/
structure OMLCenter (X : Type*) [QuantumWajsbergAlgebra X] where
  /-- Underlying element of $X$. -/
  val : X
  /-- Membership witness `val ∈ omlCenterSet X`. -/
  property : val ∈ omlCenterSet X

namespace OMLCenter

/-- Canonical equivalence between `OMLCenter X` and the bundled subalgebra
`omlCenterSubalgebra X`. -/
def equivSubalgebra (X : Type*) [QuantumWajsbergAlgebra X] :
    OMLCenter X ≃ omlCenterSubalgebra X where
  toFun x := ⟨x.val, mem_omlCenterSubalgebra_iff.mpr x.property⟩
  invFun x := ⟨x.1, mem_omlCenterSubalgebra_iff.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Two elements of `OMLCenter X` are equal if and only if their underlying elements in `X` are
equal. -/
@[ext] theorem ext {x y : OMLCenter X} (h : x.val = y.val) : x = y := by cases x; cases y; congr

/-- Forward evaluation of `OMLCenter.equivSubalgebra`. -/
@[simp, grind =] theorem equivSubalgebra_apply (x : OMLCenter X) :
    equivSubalgebra X x = ⟨x.val, mem_omlCenterSubalgebra_iff.mpr x.property⟩ := by rfl

/-- Inverse evaluation of `OMLCenter.equivSubalgebra`. -/
@[simp, grind =] theorem equivSubalgebra_symm_apply (x : omlCenterSubalgebra X) :
    (equivSubalgebra X).symm x = ⟨x.1, mem_omlCenterSubalgebra_iff.mp x.2⟩ := by rfl

/-- Lattice structure on `OMLCenter X` with join $\Cup_L$, meet $\Cap_L$, and order $\le_Q$. -/
instance instLattice : Lattice (OMLCenter X) where
  le x y := leQ x.val y.val
  le_refl x := leQ_refl x.val
  le_trans _ _ _ := leQ_trans
  le_antisymm _ _ hxy hyx := ext (leQ_antisymm hxy hyx)
  sup x y := ⟨cupL x.val y.val, cupL_mem_omlCenterSet x.property y.property⟩
  le_sup_left x y := left_leQ_cupL x.val y.val
  le_sup_right x y := right_leQ_cupL x.val y.val
  sup_le _ _ z hxz hyz := cupL_leQ_of_mem_omlCenterSet z.property hxz hyz
  inf x y := ⟨capL x.val y.val, capL_mem_omlCenterSet x.property y.property⟩
  inf_le_left x y := capL_leQ_left x.val y.val
  inf_le_right x y := capL_leQ_right x.val y.val
  le_inf z _ _ hzx hzy := leQ_capL_of_mem_omlCenterSet z.property hzx hzy

/-- Bounded order structure on `OMLCenter X` with bottom $0$ and top $1$. -/
instance instBoundedOrder : BoundedOrder (OMLCenter X) where
  bot := ⟨0, zero_mem_omlCenterSet⟩
  top := ⟨1, one_mem_omlCenterSet⟩
  bot_le x := zero_leQ x.val
  le_top x := leQ_one x.val

/-- Orthocomplementation $x^c = x^*$ on `OMLCenter X`. -/
instance instCompl : Compl (OMLCenter X) where
  compl x := ⟨bCompl x.val, bCompl_mem_omlCenterSet x.property⟩

/-- Default element `⊥` of `OMLCenter X`. -/
instance instInhabited : Inhabited (OMLCenter X) := ⟨⊥⟩

/-- Underlying value of `x ⊔ y` in `OMLCenter X` is `cupL x.val y.val`. -/
@[simp, grind =] theorem val_sup (x y : OMLCenter X) : (x ⊔ y).val = cupL x.val y.val := by rfl

/-- Underlying value of `x ⊓ y` in `OMLCenter X` is `capL x.val y.val`. -/
@[simp, grind =] theorem val_inf (x y : OMLCenter X) : (x ⊓ y).val = capL x.val y.val := by rfl

/-- Underlying value of `⊥` in `OMLCenter X` is `0`. -/
@[simp, grind =] theorem val_bot : (⊥ : OMLCenter X).val = (0 : X) := by rfl

/-- Underlying value of `⊤` in `OMLCenter X` is `1`. -/
@[simp, grind =] theorem val_top : (⊤ : OMLCenter X).val = (1 : X) := by rfl

/-- Underlying value of `xᶜ` in `OMLCenter X` is `bCompl x.val`. -/
@[simp, grind =] theorem val_compl (x : OMLCenter X) : (xᶜ).val = bCompl x.val := by rfl

/-- Order characterization `x ≤ y ↔ leQ x.val y.val` on `OMLCenter X`. -/
@[simp, grind =] theorem le_iff_leQ {x y : OMLCenter X} : x ≤ y ↔ leQ x.val y.val := Iff.rfl

/-- Equivalence `x ≤ y ↔ leL x.val y.val` on `OMLCenter X`. -/
theorem le_iff_leL {x y : OMLCenter X} : x ≤ y ↔ leL x.val y.val :=
  (leL_iff_leQ_of_mem_omlCenterSet y.property).symm

end OMLCenter

/-! ### Orthomodular Lattice Structure of $\mathcal{O}(X)$ and Subvariety Equivalence -/

section OrthomodularCenter

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- For any $x, y \in \mathcal{O}(X)$, $x \sqcup y$ (`cupL`) is the least upper bound of
$\{x, y\}$ in `OMLCenter X`. -/
theorem isLUB_cupL_omlCenter (x y : OMLCenter X) :
    IsLUB ({x, y} : Set (OMLCenter X)) (x ⊔ y) :=
  isLUB_pair

/-- For any $x, y \in \mathcal{O}(X)$, $x \sqcap y$ (`capL`) is the greatest lower bound of
$\{x, y\}$ in `OMLCenter X`. -/
theorem isGLB_capL_omlCenter (x y : OMLCenter X) :
    IsGLB ({x, y} : Set (OMLCenter X)) (x ⊓ y) :=
  isGLB_pair

/-- Orthomodular identity $x \Cup_L (x^* \Cap_L y) = y$ whenever $x \le_Q y$ in a
quantum-Wajsberg algebra. -/
theorem orthomodular_cupL_capL {x y : X} (h : leQ x y) :
    cupL x (capL (bCompl x) y) = y := by
  calc
    cupL x (capL (bCompl x) y)
      = cupL x (odot (bCompl x) y) := by rw [capL_def]
    _ = cupL x (bCompl (imp (bCompl x) (bCompl y))) := by rw [odot_def]
    _ = cupL x (bCompl (imp y x)) := by rw [bCompl_imp_bCompl]
    _ = imp (bCompl x) (bCompl (imp y x)) := cupL_def _ _
    _ = imp (imp y x) x := bCompl_imp_bCompl x (imp y x)
    _ = cup y x := (cup_def y x).symm
    _ = y := (cup_eq_left_of_leQ h).symm

/-- Canonical `Ortholattice` structure on `OMLCenter X`. -/
instance instOrtholatticeOMLCenter : Ortholattice (OMLCenter X) where
  compl_compl x := OMLCenter.ext (bCompl_bCompl x.val)
  compl_anti {_ _} h := bCompl_leQ_bCompl h
  inf_compl_eq_bot x := OMLCenter.ext (capL_bCompl_self x.val)
  sup_compl_eq_top x := OMLCenter.ext (cupL_bCompl_self x.val)

/-- Canonical `ComplOrthomodularLattice` structure on `OMLCenter X`: the OML-center
$(\mathcal{O}(X), \Cap_L, \Cup_L, {}^*, 0, 1)$ of any quantum-Wajsberg algebra is an
orthomodular lattice. -/
instance instComplOrthomodularLatticeOMLCenter : ComplOrthomodularLattice (OMLCenter X) where
  __ := instOrtholatticeOMLCenter
  orthomodular {x y} h :=
    OMLCenter.ext <| by
      rw [OMLCenter.val_sup, OMLCenter.val_inf, OMLCenter.val_compl, capL_comm]
      exact (orthomodular_cupL_capL h).symm

/-- Canonical `OrthomodularLattice` structure (`BoundedInvolutionLattice`-based) on
`OMLCenter X` with `inv := Compl.compl`. -/
instance instOrthomodularLatticeOMLCenter : OrthomodularLattice (OMLCenter X) where
  inv := Compl.compl
  inv_antitone {_ _} := Ortholattice.compl_anti
  inv_inv := Ortholattice.compl_compl
  inf_inv_self := Ortholattice.inf_compl_eq_bot
  orthomodular {_ _} := ComplOrthomodularLattice.orthomodular

/-- On `OMLCenter X`, `InvolutionLattice.inv` agrees definitionally with `Compl.compl`. -/
@[simp, grind =] theorem OMLCenter.inv_eq_compl (x : OMLCenter X) :
    InvolutionLattice.inv x = xᶜ := by rfl

/-- The OML-center of any nontrivial quantum-Wajsberg algebra is nontrivial ($0 \neq 1$). -/
instance instNontrivialOMLCenter [Nontrivial X] : Nontrivial (OMLCenter X) :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg OMLCenter.val h)⟩⟩

end OrthomodularCenter

/-- Every `ComplOrthomodularLattice` determines a `QuantumWajsbergAlgebra` with $0 = \bot$,
$1 = \top$, $x^* = x^c$, and $x \to y = x^c \sqcup y$ (factoring through
`ComplOrthomodularLattice.toLeftQuantumMVAlgebra`). -/
@[instance_reducible] def complOrthomodularLatticeToQuantumWajsbergAlgebra (L : Type*)
    [ComplOrthomodularLattice L] : QuantumWajsbergAlgebra L :=
  ComplOrthomodularLattice.toQuantumWajsbergAlgebra L

/-- Definitional unfolding of `complOrthomodularLatticeToQuantumWajsbergAlgebra`. -/
theorem complOrthomodularLatticeToQuantumWajsbergAlgebra_def (L : Type*)
    [ComplOrthomodularLattice L] :
    complOrthomodularLatticeToQuantumWajsbergAlgebra L =
      ComplOrthomodularLattice.toQuantumWajsbergAlgebra L := by rfl

/-- Every `InvolutionKleeneLattice.OrthomodularLattice` determines a
`ComplOrthomodularLattice` with `compl := InvolutionLattice.inv`. -/
@[instance_reducible]
def orthomodularLatticeToComplOrthomodularLattice (L : Type*) [OrthomodularLattice L] :
    ComplOrthomodularLattice L where
  compl := InvolutionLattice.inv
  compl_compl := InvolutionLattice.inv_inv
  compl_anti {_ _} h := InvolutionLattice.inv_antitone h
  inf_compl_eq_bot := OrthomodularLattice.inf_inv_self
  sup_compl_eq_top := OrthomodularLattice.sup_inv_self
  orthomodular {_ _} h := OrthomodularLattice.orthomodular h

/-- Complementation in `orthomodularLatticeToComplOrthomodularLattice L` is
`InvolutionLattice.inv`. -/
theorem orthomodularLatticeToComplOrthomodularLattice_compl
    (L : Type*) [OrthomodularLattice L] (x : L) :
    @Compl.compl L (orthomodularLatticeToComplOrthomodularLattice L).toCompl x =
      InvolutionLattice.inv x := by rfl

/-- Every `OrthomodularLattice` (`BoundedInvolutionLattice`-based) determines a
`QuantumWajsbergAlgebra` with $0 = \bot$, $1 = \top$, and
$x \to y = \mathrm{inv}(x) \sqcup y$. -/
@[instance_reducible]
def orthomodularLatticeToQuantumWajsbergAlgebra (L : Type*) [OrthomodularLattice L] :
    QuantumWajsbergAlgebra L :=
  @ComplOrthomodularLattice.toQuantumWajsbergAlgebra L
    (orthomodularLatticeToComplOrthomodularLattice L)

/-- Implication in `orthomodularLatticeToQuantumWajsbergAlgebra L` is
`InvolutionLattice.inv x ⊔ y`. -/
theorem orthomodularLatticeToQuantumWajsbergAlgebra_imp (L : Type*) [OrthomodularLattice L]
    (x y : L) :
    @BEAlgebra.imp L (orthomodularLatticeToQuantumWajsbergAlgebra L).toBEAlgebra x y =
      InvolutionLattice.inv x ⊔ y := by
  exact @ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp L
    (orthomodularLatticeToComplOrthomodularLattice L) x y

/-- Converse orthomodularity criterion: if an `Ortholattice L` carries a
`QuantumWajsbergAlgebra` structure with $0 = \bot$ and $x \to y = x^c \sqcup y$,
then `L` satisfies the orthomodular law $x \le y \implies y = x \sqcup (y \sqcap x^c)$. -/
theorem orthomodular_of_quantumWajsbergAlgebra_imp_eq {L : Type*} [instOL : Ortholattice L]
    {x y : L} (hxy : x ≤ y) (A : QuantumWajsbergAlgebra L)
    (h0 : @Zero.zero L A.toZero = ⊥)
    (himp : ∀ a b : L, @BEAlgebra.imp L A.toBEAlgebra a b = aᶜ ⊔ b) :
    y = x ⊔ (y ⊓ xᶜ) := by
  have h0_ofNat : @OfNat.ofNat L 0 A.toZero.toOfNat0 = ⊥ := by
    cases hZ : A.toZero; rw [hZ] at h0; cases h0; rfl
  have hbCompl (z : L) : @BoundedBEAlgebra.bCompl L A.toBoundedBEAlgebra z = zᶜ := by
    rw [@BoundedBEAlgebra.bCompl_def L A.toBoundedBEAlgebra, h0_ofNat, himp, sup_bot_eq]
  have hcupL (a b : L) : @cupL L A a b = a ⊔ b := by
    rw [@cupL_def L A, hbCompl, himp, Ortholattice.compl_compl]
  have hcapL (a b : L) : @capL L A a b = a ⊓ b := by
    rw [@capL_def L A, @InvolutiveBEAlgebra.odot_def L A.toInvolutiveBEAlgebra,
      hbCompl, himp, hbCompl, Ortholattice.compl_sup, Ortholattice.compl_compl,
      Ortholattice.compl_compl]
  have hy_mem : y ∈ @omlCenterSet L A := by
    rw [@mem_omlCenterSet_iff L A, hbCompl, himp, Ortholattice.compl_compl, sup_idem]
  have hleQ : @InvolutiveBEAlgebra.leQ L A.toInvolutiveBEAlgebra x y := by
    rw [@leQ_iff_eq_cupL_of_mem_omlCenterSet L A x y hy_mem, hcupL, sup_comm]
    exact (@sup_eq_right L instOL.toSemilatticeSup x y).mpr hxy |>.symm
  have hom := @orthomodular_cupL_capL L A x y hleQ
  rw [@capL_comm L A, hcapL, hbCompl, hcupL] at hom
  exact hom.symm

/-- In `ComplOrthomodularLattice.toQuantumWajsbergAlgebra L`, `cupL x y = x ⊔ y`. -/
@[simp] theorem complOrthomodularLattice_toQuantumWajsbergAlgebra_cupL
    (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    @cupL L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L) x y = x ⊔ y := by
  rw [@cupL_def L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L),
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl,
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp,
    Ortholattice.compl_compl]

/-- In `ComplOrthomodularLattice.toQuantumWajsbergAlgebra L`, `capL x y = x ⊓ y`. -/
@[simp] theorem complOrthomodularLattice_toQuantumWajsbergAlgebra_capL
    (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    @capL L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L) x y = x ⊓ y := by
  rw [@capL_def L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L),
    @InvolutiveBEAlgebra.odot_def L
      (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L).toInvolutiveBEAlgebra,
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl,
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp,
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl,
    Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]

/-- Every element of `ComplOrthomodularLattice.toQuantumWajsbergAlgebra L` satisfies
$x = x^* \to x$. -/
theorem complOrthomodularLattice_toQuantumWajsbergAlgebra_eq_imp_bCompl
    (L : Type*) [ComplOrthomodularLattice L] (x : L) :
    x = @BEAlgebra.imp L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L).toBEAlgebra
      (@BoundedBEAlgebra.bCompl L
        (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L).toBoundedBEAlgebra x) x := by
  rw [ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl,
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp,
    Ortholattice.compl_compl, sup_idem]

/-- The OML-center of `ComplOrthomodularLattice.toQuantumWajsbergAlgebra L` is `Set.univ`. -/
@[simp] theorem complOrthomodularLattice_toQuantumWajsbergAlgebra_omlCenterSet
    (L : Type*) [ComplOrthomodularLattice L] :
    @omlCenterSet L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    (@mem_omlCenterSet_iff L (ComplOrthomodularLattice.toQuantumWajsbergAlgebra L) x).mpr
      (complOrthomodularLattice_toQuantumWajsbergAlgebra_eq_imp_bCompl L x)

section SubvarietyCharacterizations

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- The OML-center equals all of $X$ if and only if $x = x^* \to x$ holds for every $x \in X$. -/
theorem omlCenterSet_eq_univ_iff :
    omlCenterSet X = Set.univ ↔ ∀ x : X, x = imp (bCompl x) x := by
  rw [Set.eq_univ_iff_forall]; simp only [mem_omlCenterSet_iff]

/-- The OML-center equals all of $X$ if and only if $x^* \Cup x = 1$ holds for every $x \in X$. -/
theorem omlCenterSet_eq_univ_iff_bCompl_cup_eq_one :
    omlCenterSet X = Set.univ ↔ ∀ x : X, cup (bCompl x) x = 1 := by
  rw [Set.eq_univ_iff_forall]; simp only [mem_omlCenterSet_iff_bCompl_cup_eq_one]

/-- The OML-center equals all of $X$ if and only if $x^* \Cap x = 0$ holds for every $x \in X$. -/
theorem omlCenterSet_eq_univ_iff_bCompl_cap_eq_zero :
    omlCenterSet X = Set.univ ↔ ∀ x : X, cap (bCompl x) x = 0 := by
  rw [Set.eq_univ_iff_forall]; simp only [mem_omlCenterSet_iff_bCompl_cap_eq_zero]

/-- `omlCenterSubalgebra X = ⊤` if and only if `omlCenterSet X = Set.univ`. -/
theorem omlCenterSubalgebra_eq_top_iff :
    omlCenterSubalgebra X = ⊤ ↔ omlCenterSet X = Set.univ := by
  rw [QWSubalgebra.eq_top_iff, Set.eq_univ_iff_forall]; rfl

/-- Canonical `ComplOrthomodularLattice` structure directly on $X$ when $x = x^* \to x$ holds
for all $x \in X$, with join $\Cup_L$, meet $\Cap_L$, complement ${}^*$, bottom $0$, top $1$,
and order $\le_Q$. -/
@[instance_reducible]
def toComplOrthomodularLatticeOfForallEqImp
    (h : ∀ x : X, x = imp (bCompl x) x) : ComplOrthomodularLattice X where
  le := leQ
  le_refl := leQ_refl
  le_trans _ _ _ := leQ_trans
  le_antisymm _ _ := leQ_antisymm
  sup := cupL
  le_sup_left := left_leQ_cupL
  le_sup_right := right_leQ_cupL
  sup_le _ _ z := cupL_leQ_of_mem_omlCenterSet (mem_omlCenterSet_iff.mpr (h z))
  inf := capL
  inf_le_left := capL_leQ_left
  inf_le_right := capL_leQ_right
  le_inf z _ _ := leQ_capL_of_mem_omlCenterSet (mem_omlCenterSet_iff.mpr (h z))
  top := 1
  bot := 0
  le_top := leQ_one
  bot_le := zero_leQ
  compl := bCompl
  compl_compl := bCompl_bCompl
  compl_anti {_ _} := bCompl_leQ_bCompl
  inf_compl_eq_bot := capL_bCompl_self
  sup_compl_eq_top := cupL_bCompl_self
  orthomodular {x y} hxy := by
    change y = cupL x (capL y (bCompl x))
    rw [capL_comm]
    exact (orthomodular_cupL_capL hxy).symm

/-- Canonical `ComplOrthomodularLattice` structure directly on $X$ when
`omlCenterSet X = Set.univ`. -/
@[instance_reducible]
def toComplOrthomodularLatticeOfOmlCenterSetEqUniv
    (h : omlCenterSet X = Set.univ) : ComplOrthomodularLattice X :=
  toComplOrthomodularLatticeOfForallEqImp (omlCenterSet_eq_univ_iff.mp h)

/-- $(X, \Cap_L, \Cup_L, {}^*, 0, 1)$ is an orthomodular lattice if and only if
$\mathcal{O}(X) = X$. -/
theorem exists_complOrthomodularLattice_iff_omlCenterSet_eq_univ :
    (∃ L : ComplOrthomodularLattice X,
      (∀ x y : X, @Max.max X L.toMax x y = cupL x y) ∧
      (∀ x y : X, @Min.min X L.toMin x y = capL x y) ∧
      (∀ x : X, @Compl.compl X L.toCompl x = bCompl x) ∧
      @Bot.bot X L.toBot = 0 ∧ @Top.top X L.toTop = 1) ↔
      omlCenterSet X = Set.univ := by
  constructor
  · rintro ⟨L, hsup, -, -, -, -⟩
    rw [omlCenterSet_eq_univ_iff]
    intro x
    rw [← cupL_def, ← hsup x x, @sup_idem X L.toSemilatticeSup x]
  · intro h
    exact ⟨toComplOrthomodularLatticeOfOmlCenterSetEqUniv h,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩

end SubvarietyCharacterizations

private lemma complOrthomodularLattice_ext {Y : Type*} {L₁ L₂ : ComplOrthomodularLattice Y}
    (hle : ∀ x y : Y, @LE.le Y L₁.toLE x y ↔ @LE.le Y L₂.toLE x y)
    (htop : @Top.top Y L₁.toTop = @Top.top Y L₂.toTop)
    (hbot : @Bot.bot Y L₁.toBot = @Bot.bot Y L₂.toBot)
    (hcompl : ∀ x : Y, @Compl.compl Y L₁.toCompl x = @Compl.compl Y L₂.toCompl x) :
    L₁ = L₂ := by
  cases L₁ with
  | @mk o₁ _ =>
    cases L₂ with
    | @mk o₂ _ =>
      congr
      cases o₁ with
      | @mk lat₁ bnd₁ compl₁ _ _ _ _ =>
        cases o₂ with
        | @mk lat₂ bnd₂ compl₂ _ _ _ _ =>
          have hlat : lat₁ = lat₂ := Lattice.ext hle
          subst hlat
          have hbnd : bnd₁ = bnd₂ := by
            cases bnd₁ with
            | @mk ot₁ ob₁ =>
              cases bnd₂ with
              | @mk ot₂ ob₂ =>
                have hot : ot₁ = ot₂ := by
                  cases ot₁ with | @mk t₁ _ =>
                  cases ot₂ with | @mk t₂ _ =>
                  cases t₁; cases t₂; cases htop; rfl
                have hob : ob₁ = ob₂ := by
                  cases ob₁ with | @mk b₁ _ =>
                  cases ob₂ with | @mk b₂ _ =>
                  cases b₁; cases b₂; cases hbot; rfl
                subst hot hob
                rfl
          subst hbnd
          have hc : compl₁ = compl₂ := by
            cases compl₁; cases compl₂; exact congrArg Compl.mk (funext hcompl)
          subst hc
          rfl

/-- Bundled termwise equivalence between orthomodular lattices on `Y` and the subvariety of
quantum-Wajsberg algebras on `Y` satisfying $x = x^* \to x$. -/
def equivOMLQuantumWajsbergAlgebra (Y : Type*) :
    ComplOrthomodularLattice Y ≃
      { A : QuantumWajsbergAlgebra Y //
        ∀ x : Y,
          x = @BEAlgebra.imp Y A.toBEAlgebra
            (@BoundedBEAlgebra.bCompl Y A.toBoundedBEAlgebra x) x } where
  toFun L :=
    ⟨@ComplOrthomodularLattice.toQuantumWajsbergAlgebra Y L,
      @complOrthomodularLattice_toQuantumWajsbergAlgebra_eq_imp_bCompl Y L⟩
  invFun A := @toComplOrthomodularLatticeOfForallEqImp Y A.1 A.2
  left_inv L := by
    let A := @ComplOrthomodularLattice.toQuantumWajsbergAlgebra Y L
    refine complOrthomodularLattice_ext (fun x y ↦ ?_) ?_ ?_ (fun x ↦ ?_)
    · have hy : y ∈ @omlCenterSet Y A :=
        (@mem_omlCenterSet_iff Y A y).mpr
          (@complOrthomodularLattice_toQuantumWajsbergAlgebra_eq_imp_bCompl Y L y)
      change @InvolutiveBEAlgebra.leQ Y A.toInvolutiveBEAlgebra x y ↔ @LE.le Y L.toLE x y
      rw [@leQ_iff_eq_cupL_of_mem_omlCenterSet Y A x y hy,
        @complOrthomodularLattice_toQuantumWajsbergAlgebra_cupL Y L y x]
      rw [@sup_comm Y L.toSemilatticeSup y x, eq_comm]
      exact @sup_eq_right Y L.toSemilatticeSup x y
    · exact @ComplOrthomodularLattice.toQuantumWajsbergAlgebra_one Y L
    · exact @ComplOrthomodularLattice.toQuantumWajsbergAlgebra_zero Y L
    · exact @ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl Y L x
  right_inv A := by
    ext1
    let L := @toComplOrthomodularLatticeOfForallEqImp Y A.1 A.2
    refine QuantumWajsbergAlgebra.ext
      (@ComplOrthomodularLattice.toQuantumWajsbergAlgebra_one Y L)
      (@ComplOrthomodularLattice.toQuantumWajsbergAlgebra_zero Y L)
      (fun x y ↦ ?_)
    rw [@ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp Y L x y]
    change @cupL Y A.1 (@BoundedBEAlgebra.bCompl Y A.1.toBoundedBEAlgebra x) y =
      @BEAlgebra.imp Y A.1.toBEAlgebra x y
    rw [@cupL_def Y A.1, @InvolutiveBEAlgebra.bCompl_bCompl Y A.1.toInvolutiveBEAlgebra]

/-- Forward evaluation of `equivOMLQuantumWajsbergAlgebra`. -/
@[simp] theorem equivOMLQuantumWajsbergAlgebra_apply {Y : Type*}
    (L : ComplOrthomodularLattice Y) :
    equivOMLQuantumWajsbergAlgebra Y L =
      ⟨@ComplOrthomodularLattice.toQuantumWajsbergAlgebra Y L,
        @complOrthomodularLattice_toQuantumWajsbergAlgebra_eq_imp_bCompl Y L⟩ := by rfl

/-- Inverse evaluation of `equivOMLQuantumWajsbergAlgebra`. -/
@[simp] theorem equivOMLQuantumWajsbergAlgebra_symm_apply {Y : Type*}
    (A : { A : QuantumWajsbergAlgebra Y // ∀ x : Y,
      x = @BEAlgebra.imp Y A.toBEAlgebra
        (@BoundedBEAlgebra.bCompl Y A.toBoundedBEAlgebra x) x }) :
    (equivOMLQuantumWajsbergAlgebra Y).symm A =
      @toComplOrthomodularLatticeOfForallEqImp Y A.1 A.2 := by rfl

end Papers.arxiv_2311_02483

end
