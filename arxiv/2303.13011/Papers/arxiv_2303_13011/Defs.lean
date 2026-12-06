module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.TreeShift
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Definitions for Axial Products on $\mathbb{N}^d$ and Trees (`arXiv:2303.13011v1`)

This module formalizes the foundational definitions and canonical carrier bridges for:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

All objects are defined on canonical `Mathlib` and `PaperLib.Dynamics.SymbolicDynamics`
carriers:
* One-dimensional subshifts `SymbolicDynamics.FullShift.Subshift A ℕ` and topological Markov shifts
  `SymbolicDynamics.FullShift.oneSidedMarkovShift M` for `{0, 1}`-matrices `M.IsZeroOne`.
* Multidimensional lattice configurations `(Fin d → ℕ) → A` and subshifts
  `SymbolicDynamics.FullShift.Subshift A (Fin d → ℕ)`.
* $d$-tree configurations `FreeMonoid (Fin d) → A` and tree subshifts
  `SymbolicDynamics.FullShift.MulSubshift A (FreeMonoid (Fin d))`.
* Canonical projection $\mathcal{P}(F, X)$ via `SymbolicDynamics.FullShift.admissibleBlocks X F`
  and its cardinality `projCard F X = Nat.card (admissibleBlocks X F)`.

## Source correspondence

* `banaxialextension.tex`:
  - Section 1 (lines 87--166): axial products $\bigotimes_{i=1}^d X_i$ on $\mathbb{N}^d$ and
    $\bigtimes_{i=1}^d X_i$ on $\mathcal{T}_d$, isotropic and anisotropic axial products,
    canonical projection $\mathcal{P}(F, X)$, lattice cubes $F_n = [1, n]^d$, tree spheres
    $\mathcal{T}_n$ and tree balls $\Delta_n$, and topological entropy Equations (1)--(2).
  - Section 2.1 (lines 274--281): full $r$-axial extension entropy sets
    $\mathbf{H}^{d,r}$, $\mathbf{H}_i^{d,r}$, $\mathcal{H}^{d,r}$, $\mathcal{H}_i^{d,r}$,
    and boxes $\mathbb{Z}_{m \times n}$.
  - Section 2.2 (lines 385--391): transitivity and periodic points on $\mathbb{N}$,
    $\mathbb{N}^2$, and $\mathcal{T}_2$.
  - Section 3.1 (lines 409--413, 463): full axial extensions $E^r \otimes_{i=1}^{d-r} X_i$ and
    $E^r \times_{i=1}^{d-r} X_i$, and $k$-permutation matrices.
  - Section 3.2 (lines 479--523): surface entropy $h_s(X, \alpha)$ with eccentricity $\alpha$,
    $k$-multiplicative integer systems $X_\Omega^{\mathbf{p}_1, \dots, \mathbf{p}_{k-1}}$, and
    $1$-dimensional $p$-multiplicative shifts $X_\Omega^p$.
  - Section 4 (lines 573--584): Markov-Cayley trees $\mathcal{T}$ determined by a binary adjacency
    matrix $M$, the golden-mean tree $\mathcal{G}$, and axial products on Markov-Cayley trees.
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2303_13011

/-! ### 1. Finite windows on $\mathbb{N}^d$ and $\mathcal{T}_d$ and canonical projections -/

/-- The finite interval $\mathbb{Z}_n = \{0, \dots, n - 1\} \subset \mathbb{N}$ of cardinality `n`
(`banaxialextension.tex` line 280). -/
@[nolint defsWithUnderscore]
def natBox1D (n : ℕ) : Finset ℕ :=
  Finset.range n

/-- Definitional expansion of `natBox1D`. -/
theorem natBox1D_def (n : ℕ) : natBox1D n = Finset.range n := by rfl

/-- Membership in `natBox1D n` holds iff `k < n`. -/
@[simp]
theorem mem_natBox1D {n k : ℕ} : k ∈ natBox1D n ↔ k < n :=
  Finset.mem_range

/-- Cardinality of `natBox1D n`. -/
@[simp]
theorem card_natBox1D (n : ℕ) : (natBox1D n).card = n :=
  Finset.card_range n

/-- The $d$-dimensional rectangular box $\mathbb{Z}_{n_1 \times \dots \times n_d}$ in
$\mathbb{N}^d$, modeled on $0$-indexed `Fin d → ℕ` as $\prod_{i=1}^d \{0, \dots, n_i - 1\}$
(`banaxialextension.tex` lines 280, 416). -/
@[nolint defsWithUnderscore]
def latticeBox {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (n i)

/-- Definitional expansion of `latticeBox`. -/
theorem latticeBox_def {d : ℕ} (n : Fin d → ℕ) :
    latticeBox n = Fintype.piFinset fun i ↦ Finset.range (n i) := by rfl

/-- Membership characterization for `latticeBox n`. -/
@[simp]
theorem mem_latticeBox {d : ℕ} {n g : Fin d → ℕ} :
    g ∈ latticeBox n ↔ ∀ i : Fin d, g i < n i := by
  simp [latticeBox]

/-- Cardinality of `latticeBox n` equals $\prod_{i=1}^d n_i$. -/
@[simp]
theorem card_latticeBox {d : ℕ} (n : Fin d → ℕ) :
    (latticeBox n).card = ∏ i : Fin d, n i := by
  simp [latticeBox]

/-- The $2$-dimensional rectangle $\mathbb{Z}_{m \times n} \subset \mathbb{N}^2$ of dimensions
$m \times n$ (`banaxialextension.tex` line 280). -/
@[nolint defsWithUnderscore]
def latticeRect2D (m n : ℕ) : Finset (Fin 2 → ℕ) :=
  latticeBox ![m, n]

/-- Definitional expansion of `latticeRect2D`. -/
theorem latticeRect2D_def (m n : ℕ) : latticeRect2D m n = latticeBox ![m, n] := by rfl

/-- Membership characterization for `latticeRect2D m n`. -/
@[simp]
theorem mem_latticeRect2D {m n : ℕ} {g : Fin 2 → ℕ} :
    g ∈ latticeRect2D m n ↔ g 0 < m ∧ g 1 < n := by
  rw [latticeRect2D, mem_latticeBox, Fin.forall_fin_two]
  rfl

/-- Cardinality of `latticeRect2D m n` is `m * n`. -/
@[simp]
theorem card_latticeRect2D (m n : ℕ) : (latticeRect2D m n).card = m * n := by
  rw [latticeRect2D, card_latticeBox, Fin.prod_univ_two]
  rfl

/-- The $d$-dimensional cube $F_n = [1, n]^d$, modeled on $0$-indexed `Fin d → ℕ` as
$\{0, \dots, n - 1\}^d$ (`banaxialextension.tex` line 139). -/
@[nolint defsWithUnderscore]
def latticeCube (d n : ℕ) : Finset (Fin d → ℕ) :=
  latticeBox fun _ : Fin d ↦ n

/-- Definitional expansion of `latticeCube`. -/
theorem latticeCube_def (d n : ℕ) :
    latticeCube d n = latticeBox fun _ : Fin d ↦ n := by rfl

/-- Membership characterization for `latticeCube d n`. -/
@[simp]
theorem mem_latticeCube {d n : ℕ} {g : Fin d → ℕ} :
    g ∈ latticeCube d n ↔ ∀ i : Fin d, g i < n := by
  simp [latticeCube]

/-- Cardinality of `latticeCube d n` is $n^d$. -/
@[simp]
theorem card_latticeCube (d n : ℕ) : (latticeCube d n).card = n ^ d := by
  simp [latticeCube]

/-- The $n$-th sphere $\mathcal{T}_n = \{g \in \mathcal{T}_d : |g| = n\}$ of the $d$-tree
$\mathcal{T}_d = \mathrm{FreeMonoid}(\mathrm{Fin}\ d)$, defined via the canonical carrier
`SymbolicDynamics.FullShift.wordsOfLength` (`banaxialextension.tex` line 149). -/
@[nolint defsWithUnderscore]
def treeSphere (d n : ℕ) : Finset (FreeMonoid (Fin d)) :=
  wordsOfLength (Fin d) n

/-- Definitional expansion of `treeSphere`. -/
theorem treeSphere_def (d n : ℕ) : treeSphere d n = wordsOfLength (Fin d) n := by rfl

/-- Membership in `treeSphere d n` holds iff `g.toList.length = n`. -/
@[simp]
theorem mem_treeSphere {d n : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ treeSphere d n ↔ g.toList.length = n :=
  mem_wordsOfLength

/-- Cardinality of `treeSphere d n` is $d^n$. -/
@[simp]
theorem card_treeSphere (d n : ℕ) : (treeSphere d n).card = d ^ n := by
  simp [treeSphere]

/-- The $n$-ball $\Delta_n = \{g \in \mathcal{T}_d : |g| \le n\}$ of the $d$-tree
$\mathcal{T}_d = \mathrm{FreeMonoid}(\mathrm{Fin}\ d)$, defined via the canonical carrier
`SymbolicDynamics.FullShift.wordsLt (Fin d) (n + 1)` (`banaxialextension.tex` lines 148, 280). -/
@[nolint defsWithUnderscore]
def treeBall (d n : ℕ) : Finset (FreeMonoid (Fin d)) :=
  wordsLt (Fin d) (n + 1)

/-- Definitional expansion of `treeBall`. -/
theorem treeBall_def (d n : ℕ) : treeBall d n = wordsLt (Fin d) (n + 1) := by rfl

/-- Membership in `treeBall d n` holds iff `g.toList.length ≤ n`. -/
@[simp]
theorem mem_treeBall {d n : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ treeBall d n ↔ g.toList.length ≤ n := by
  rw [treeBall, mem_wordsLt, Nat.lt_succ_iff]

/-- The $0$-ball $\Delta_0$ consists exclusively of the root `1` ($\epsilon$). -/
@[simp]
theorem treeBall_zero (d : ℕ) : treeBall d 0 = {1} := by
  ext g
  simp [FreeMonoid.ext_iff]

/-- The root `1` ($\epsilon$) belongs to `treeBall d n` for every `n`. -/
theorem one_mem_treeBall (d n : ℕ) : (1 : FreeMonoid (Fin d)) ∈ treeBall d n := by
  simp

/-- Cardinality of the $d$-tree ball $\Delta_n$ equals $\sum_{k=0}^n d^k$. -/
theorem card_treeBall (d n : ℕ) :
    (treeBall d n).card = ∑ k ∈ Finset.range (n + 1), d ^ k := by
  rw [treeBall, wordsLt_def, Finset.card_disjiUnion]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- On the binary tree $\mathcal{T}_2$, $|\Delta_n| = 2^{n+1} - 1$. -/
@[simp]
theorem card_treeBall_two (n : ℕ) : (treeBall 2 n).card = 2 ^ (n + 1) - 1 := by
  rw [card_treeBall]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := Nat.one_le_two_pow (n := n + 1)
    rw [pow_succ' 2 (n + 1)]
    omega

/-- The canonical projection $\mathcal{P}(F, X) = \{(x_g)_{g \in F} \in A^F : x \in X\}$ of a
configuration set `X ⊆ G → A` onto a finite window `F : Finset G`, backed by
`SymbolicDynamics.FullShift.admissibleBlocks` (`banaxialextension.tex` lines 135--139). -/
@[nolint defsWithUnderscore]
def canonicalProj {G A : Type*} (F : Finset G) (X : Set (G → A)) : Set (F → A) :=
  admissibleBlocks X F

/-- Definitional expansion of `canonicalProj`. -/
theorem canonicalProj_def {G A : Type*} (F : Finset G) (X : Set (G → A)) :
    canonicalProj F X = admissibleBlocks X F := by rfl

/-- Membership characterization for `canonicalProj F X`. -/
@[simp]
theorem mem_canonicalProj_iff {G A : Type*} {F : Finset G} {X : Set (G → A)} {p : F → A} :
    p ∈ canonicalProj F X ↔ ∃ x ∈ X, (fun g : F ↦ x g.1) = p :=
  mem_admissibleBlocks_iff

/-- The cardinality $|\mathcal{P}(F, X)|$ of the canonical projection of `X` onto `F`
(`banaxialextension.tex` lines 142, 155, 306). -/
@[nolint defsWithUnderscore]
def projCard {G A : Type*} (F : Finset G) (X : Set (G → A)) : ℕ :=
  Nat.card (admissibleBlocks X F)

/-- Definitional expansion of `projCard`. -/
theorem projCard_def {G A : Type*} (F : Finset G) (X : Set (G → A)) :
    projCard F X = Nat.card (admissibleBlocks X F) := by rfl

/-- On $1$-dimensional windows `natBox1D n = Finset.range n`, `projCard (natBox1D n) X` coincides
with `SymbolicDynamics.FullShift.wordComplexity X n`. -/
theorem projCard_natBox1D_eq_wordComplexity {A : Type*} (X : Set (ℕ → A)) (n : ℕ) :
    projCard (natBox1D n) X = wordComplexity X n := by
  rw [projCard_def, wordComplexity_def]
  let e : (natBox1D n → A) ≃ (Fin n → A) :=
    { toFun := fun u i ↦ u ⟨i.1, mem_natBox1D.mpr i.2⟩
      invFun := fun w g ↦ w ⟨g.1, mem_natBox1D.mp g.2⟩
      left_inv := fun _ ↦ funext fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ rfl }
  have he : e '' admissibleBlocks X (natBox1D n) = prefixBlocks X n := by
    ext w
    simp only [mem_image, mem_admissibleBlocks_iff, mem_prefixBlocks_iff]
    constructor
    · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun g ↦ x g.1, ⟨x, hx, rfl⟩, rfl⟩
  rw [← he]
  exact (Nat.card_image_of_injective e.injective _).symm

/-! ### 2. Axial products on $\mathbb{N}^d$ and $\mathcal{T}_d$ -/

/-- The $1$-dimensional ray $x_{g + \mathbb{N} e_i} : \mathbb{N} \to A$ extracted from a lattice
configuration $x : (\mathrm{Fin}\ d \to \mathbb{N}) \to A$ starting at $g$ in direction $i$
(`banaxialextension.tex` lines 93--98). -/
@[nolint defsWithUnderscore]
def latticeRay {d : ℕ} {A : Type*} (x : (Fin d → ℕ) → A) (g : Fin d → ℕ) (i : Fin d) : ℕ → A :=
  fun k ↦ x (Function.update g i (g i + k))

/-- Definitional expansion of `latticeRay`. -/
theorem latticeRay_def {d : ℕ} {A : Type*} (x : (Fin d → ℕ) → A) (g : Fin d → ℕ) (i : Fin d) :
    latticeRay x g i = fun k ↦ x (Function.update g i (g i + k)) := by rfl

/-- Evaluation of `latticeRay` at step `k : ℕ`. -/
@[simp]
theorem latticeRay_apply {d : ℕ} {A : Type*} (x : (Fin d → ℕ) → A) (g : Fin d → ℕ) (i : Fin d)
    (k : ℕ) :
    latticeRay x g i k = x (Function.update g i (g i + k)) := by rfl

/-- The axial product $\bigotimes_{i=1}^d X_i \subseteq A^{\mathbb{N}^d}$ of $1$-dimensional shift
spaces $X_1, \dots, X_d \subseteq A^{\mathbb{N}}$ on $\mathbb{N}^d$
(`banaxialextension.tex` lines 88--96). -/
@[nolint defsWithUnderscore]
def latticeAxialProduct {d : ℕ} {A : Type*} (X : Fin d → Set (ℕ → A)) :
    Set ((Fin d → ℕ) → A) :=
  {x | ∀ (g : Fin d → ℕ) (i : Fin d), latticeRay x g i ∈ X i}

/-- Definitional expansion of `latticeAxialProduct`. -/
theorem latticeAxialProduct_def {d : ℕ} {A : Type*} (X : Fin d → Set (ℕ → A)) :
    latticeAxialProduct X = {x | ∀ (g : Fin d → ℕ) (i : Fin d), latticeRay x g i ∈ X i} := by rfl

/-- Membership characterization for `latticeAxialProduct X`. -/
@[simp]
theorem mem_latticeAxialProduct_iff {d : ℕ} {A : Type*} {X : Fin d → Set (ℕ → A)}
    {x : (Fin d → ℕ) → A} :
    x ∈ latticeAxialProduct X ↔ ∀ (g : Fin d → ℕ) (i : Fin d), latticeRay x g i ∈ X i :=
  Iff.rfl

/-- The isotropic axial product $X^{\otimes d} = X \otimes \dots \otimes X$ on $\mathbb{N}^d$
(`banaxialextension.tex` lines 109--113). -/
@[nolint defsWithUnderscore]
def isotropicLatticeAxialProduct (d : ℕ) {A : Type*} (X : Set (ℕ → A)) :
    Set ((Fin d → ℕ) → A) :=
  latticeAxialProduct fun _ : Fin d ↦ X

/-- Definitional expansion of `isotropicLatticeAxialProduct`. -/
theorem isotropicLatticeAxialProduct_def (d : ℕ) {A : Type*} (X : Set (ℕ → A)) :
    isotropicLatticeAxialProduct d X = latticeAxialProduct fun _ : Fin d ↦ X := by rfl

/-- Binary axial product $X_1 \otimes X_2$ on $\mathbb{N}^2$. -/
@[nolint defsWithUnderscore]
def latticeAxialProduct2D {A : Type*} (X₁ X₂ : Set (ℕ → A)) : Set ((Fin 2 → ℕ) → A) :=
  latticeAxialProduct ![X₁, X₂]

/-- Definitional expansion of `latticeAxialProduct2D`. -/
theorem latticeAxialProduct2D_def {A : Type*} (X₁ X₂ : Set (ℕ → A)) :
    latticeAxialProduct2D X₁ X₂ = latticeAxialProduct ![X₁, X₂] := by rfl

/-- If each $X_i$ is a subshift on $\mathbb{N}$, then $\bigotimes_{i=1}^d X_i$ is a subshift on
$\mathbb{N}^d$. -/
@[nolint defsWithUnderscore]
def latticeAxialSubshift {d : ℕ} {A : Type*} [TopologicalSpace A]
    (X : Fin d → Subshift A ℕ) : Subshift A (Fin d → ℕ) where
  carrier := latticeAxialProduct fun i ↦ (X i : Set (ℕ → A))
  isClosed := by
    have heq :
        latticeAxialProduct (fun i ↦ (X i : Set (ℕ → A))) =
          ⋂ (g : Fin d → ℕ) (i : Fin d),
            (fun x : (Fin d → ℕ) → A ↦ latticeRay x g i) ⁻¹' (X i : Set (ℕ → A)) := by
      ext x
      simp [latticeAxialProduct]
    rw [heq]
    refine isClosed_iInter fun g ↦ isClosed_iInter fun i ↦ (X i).isClosed.preimage ?_
    exact continuous_pi fun k ↦ continuous_apply (Function.update g i (g i + k))
  mapsTo := by
    intro h x hx g i
    have hray : latticeRay (shift h x) g i = latticeRay x (h + g) i := by
      ext k
      simp only [latticeRay_apply, shift_apply]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj
        simp [Nat.add_assoc]
      · simp [hj]
    rw [hray]
    exact hx (h + g) i

/-- Coercion of `latticeAxialSubshift X` to a set equals `latticeAxialProduct`. -/
@[simp]
theorem coe_latticeAxialSubshift {d : ℕ} {A : Type*} [TopologicalSpace A]
    (X : Fin d → Subshift A ℕ) :
    ((latticeAxialSubshift X : Subshift A (Fin d → ℕ)) : Set ((Fin d → ℕ) → A)) =
      latticeAxialProduct fun i ↦ (X i : Set (ℕ → A)) := by rfl

/-- The $1$-dimensional ray $(k \mapsto t(g f_i^k)) : \mathbb{N} \to A$ extracted from a $d$-tree
configuration $t : \mathrm{FreeMonoid}(\mathrm{Fin}\ d) \to A$ starting at $g$ along generator $i$
(`banaxialextension.tex` lines 104--108). -/
@[nolint defsWithUnderscore]
def treeRay {d : ℕ} {A : Type*} (t : FreeMonoid (Fin d) → A) (g : FreeMonoid (Fin d))
    (i : Fin d) : ℕ → A :=
  fun k ↦ t (g * (FreeMonoid.of i) ^ k)

/-- Definitional expansion of `treeRay`. -/
theorem treeRay_def {d : ℕ} {A : Type*} (t : FreeMonoid (Fin d) → A) (g : FreeMonoid (Fin d))
    (i : Fin d) :
    treeRay t g i = fun k ↦ t (g * (FreeMonoid.of i) ^ k) := by rfl

/-- Evaluation of `treeRay` at step `k : ℕ`. -/
@[simp]
theorem treeRay_apply {d : ℕ} {A : Type*} (t : FreeMonoid (Fin d) → A) (g : FreeMonoid (Fin d))
    (i : Fin d) (k : ℕ) :
    treeRay t g i k = t (g * (FreeMonoid.of i) ^ k) := by rfl

/-- The axial product $\bigtimes_{i=1}^d X_i \subseteq A^{\mathcal{T}_d}$ of $1$-dimensional shift
spaces $X_1, \dots, X_d \subseteq A^{\mathbb{N}}$ on the $d$-tree $\mathcal{T}_d$
(`banaxialextension.tex` lines 100--108). -/
@[nolint defsWithUnderscore]
def treeAxialProduct {d : ℕ} {A : Type*} (X : Fin d → Set (ℕ → A)) :
    Set (FreeMonoid (Fin d) → A) :=
  {t | ∀ (g : FreeMonoid (Fin d)) (i : Fin d), treeRay t g i ∈ X i}

/-- Definitional expansion of `treeAxialProduct`. -/
theorem treeAxialProduct_def {d : ℕ} {A : Type*} (X : Fin d → Set (ℕ → A)) :
    treeAxialProduct X =
      {t | ∀ (g : FreeMonoid (Fin d)) (i : Fin d), treeRay t g i ∈ X i} := by rfl

/-- Membership characterization for `treeAxialProduct X`. -/
@[simp]
theorem mem_treeAxialProduct_iff {d : ℕ} {A : Type*} {X : Fin d → Set (ℕ → A)}
    {t : FreeMonoid (Fin d) → A} :
    t ∈ treeAxialProduct X ↔ ∀ (g : FreeMonoid (Fin d)) (i : Fin d), treeRay t g i ∈ X i :=
  Iff.rfl

/-- The isotropic axial product $X^{\times d} = X \times \dots \times X$ on $\mathcal{T}_d$
(`banaxialextension.tex` lines 109--113). -/
@[nolint defsWithUnderscore]
def isotropicTreeAxialProduct (d : ℕ) {A : Type*} (X : Set (ℕ → A)) :
    Set (FreeMonoid (Fin d) → A) :=
  treeAxialProduct fun _ : Fin d ↦ X

/-- Definitional expansion of `isotropicTreeAxialProduct`. -/
theorem isotropicTreeAxialProduct_def (d : ℕ) {A : Type*} (X : Set (ℕ → A)) :
    isotropicTreeAxialProduct d X = treeAxialProduct fun _ : Fin d ↦ X := by rfl

/-- Binary axial product $X_1 \times X_2$ on $\mathcal{T}_2$. -/
@[nolint defsWithUnderscore]
def treeAxialProduct2D {A : Type*} (X₁ X₂ : Set (ℕ → A)) : Set (FreeMonoid (Fin 2) → A) :=
  treeAxialProduct ![X₁, X₂]

/-- Definitional expansion of `treeAxialProduct2D`. -/
theorem treeAxialProduct2D_def {A : Type*} (X₁ X₂ : Set (ℕ → A)) :
    treeAxialProduct2D X₁ X₂ = treeAxialProduct ![X₁, X₂] := by rfl

/-- If each $X_i$ is a subshift on $\mathbb{N}$, then $\bigtimes_{i=1}^d X_i$ is a tree subshift
(`MulSubshift A (FreeMonoid (Fin d))`). -/
@[nolint defsWithUnderscore]
def treeAxialSubshift {d : ℕ} {A : Type*} [TopologicalSpace A]
    (X : Fin d → Subshift A ℕ) : MulSubshift A (FreeMonoid (Fin d)) where
  carrier := treeAxialProduct fun i ↦ (X i : Set (ℕ → A))
  isClosed := by
    have heq :
        treeAxialProduct (fun i ↦ (X i : Set (ℕ → A))) =
          ⋂ (g : FreeMonoid (Fin d)) (i : Fin d),
            (fun t : FreeMonoid (Fin d) → A ↦ treeRay t g i) ⁻¹' (X i : Set (ℕ → A)) := by
      ext t
      simp [treeAxialProduct]
    rw [heq]
    refine isClosed_iInter fun g ↦ isClosed_iInter fun i ↦ (X i).isClosed.preimage ?_
    exact continuous_pi fun k ↦ continuous_apply (g * (FreeMonoid.of i) ^ k)
  mapsTo := by
    intro w t ht g i
    have hray : treeRay (mulShift w t) g i = treeRay t (w * g) i := by
      ext k
      simp [treeRay_apply, mulShift_apply, mul_assoc]
    rw [hray]
    exact ht (w * g) i

/-- Coercion of `treeAxialSubshift X` to a set equals `treeAxialProduct`. -/
@[simp]
theorem coe_treeAxialSubshift {d : ℕ} {A : Type*} [TopologicalSpace A]
    (X : Fin d → Subshift A ℕ) :
    ((treeAxialSubshift X : MulSubshift A (FreeMonoid (Fin d))) : Set (FreeMonoid (Fin d) → A)) =
      treeAxialProduct fun i ↦ (X i : Set (ℕ → A)) := by rfl

/-- A family of $d$ factor shift spaces $X_1, \dots, X_d$ is **isotropic** if $X_i = X_j$ for all
$i, j$ (`banaxialextension.tex` lines 109--110). -/
@[nolint defsWithUnderscore]
def IsIsotropic {d : ℕ} {α : Type*} (X : Fin d → α) : Prop :=
  ∀ i j : Fin d, X i = X j

/-- Definitional expansion of `IsIsotropic`. -/
theorem isIsotropic_def {d : ℕ} {α : Type*} (X : Fin d → α) :
    IsIsotropic X = ∀ i j : Fin d, X i = X j := by rfl

/-- Characterization of `IsIsotropic`. -/
@[simp]
theorem isIsotropic_iff {d : ℕ} {α : Type*} {X : Fin d → α} :
    IsIsotropic X ↔ ∀ i j : Fin d, X i = X j := Iff.rfl

/-- A family of $d$ factor shift spaces is **anisotropic** if it is not isotropic
(`banaxialextension.tex` lines 110--111). -/
@[nolint defsWithUnderscore]
def IsAnisotropic {d : ℕ} {α : Type*} (X : Fin d → α) : Prop :=
  ¬ IsIsotropic X

/-- Definitional expansion of `IsAnisotropic`. -/
theorem isAnisotropic_def {d : ℕ} {α : Type*} (X : Fin d → α) :
    IsAnisotropic X = ¬ IsIsotropic X := by rfl

/-- Characterization of `IsAnisotropic`. -/
@[simp]
theorem isAnisotropic_iff {d : ℕ} {α : Type*} {X : Fin d → α} :
    IsAnisotropic X ↔ ¬ IsIsotropic X := Iff.rfl

/-! ### 3. Topological entropy on $\mathbb{N}^d$ and $\mathcal{T}_d$ -/

/-- The normalized block-complexity ratio $\frac{\log |\mathcal{P}(F_n, X)|}{|F_n|}$ on
$\mathbb{N}^d$ at cube size $n$ (`banaxialextension.tex` Equation (1), line 142). -/
@[nolint defsWithUnderscore]
def latticeEntropyRatio {d : ℕ} {A : Type*} (X : Set ((Fin d → ℕ) → A)) (n : ℕ) : ℝ :=
  Real.log (projCard (latticeCube d n) X) / ((latticeCube d n).card : ℝ)

/-- Definitional expansion of `latticeEntropyRatio`. -/
theorem latticeEntropyRatio_def {d : ℕ} {A : Type*} (X : Set ((Fin d → ℕ) → A)) (n : ℕ) :
    latticeEntropyRatio X n =
      Real.log (projCard (latticeCube d n) X) / ((latticeCube d n).card : ℝ) := by rfl

/-- Predicate asserting that the $\mathbb{N}^d$ topological entropy limit
$\lim_{n \to \infty} \frac{\log |\mathcal{P}(F_n, X)|}{|F_n|}$ exists and equals `h`
(`banaxialextension.tex` Equation (1), line 142). -/
@[nolint defsWithUnderscore]
def HasLatticeEntropy {d : ℕ} {A : Type*} (X : Set ((Fin d → ℕ) → A)) (h : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ latticeEntropyRatio X (n + 1)) atTop (𝓝 h)

/-- Definitional expansion of `HasLatticeEntropy`. -/
theorem hasLatticeEntropy_def {d : ℕ} {A : Type*} (X : Set ((Fin d → ℕ) → A)) (h : ℝ) :
    HasLatticeEntropy X h =
      Tendsto (fun n : ℕ ↦ latticeEntropyRatio X (n + 1)) atTop (𝓝 h) := by rfl

/-- The topological entropy $h(X) = \lim_{n \to \infty} \frac{\log |\mathcal{P}(F_n, X)|}{|F_n|}$
of a shift space $X \subseteq A^{\mathbb{N}^d}$ (`banaxialextension.tex` Equation (1), line 142). -/
@[nolint defsWithUnderscore]
def latticeEntropy {d : ℕ} {A : Type*} (X : Set ((Fin d → ℕ) → A)) : ℝ :=
  limUnder atTop fun n : ℕ ↦ latticeEntropyRatio X (n + 1)

/-- Definitional expansion of `latticeEntropy`. -/
theorem latticeEntropy_def {d : ℕ} {A : Type*} (X : Set ((Fin d → ℕ) → A)) :
    latticeEntropy X = limUnder atTop fun n : ℕ ↦ latticeEntropyRatio X (n + 1) := by rfl

/-- If `HasLatticeEntropy X h`, then `latticeEntropy X = h`. -/
theorem HasLatticeEntropy.latticeEntropy_eq {d : ℕ} {A : Type*} {X : Set ((Fin d → ℕ) → A)}
    {h : ℝ} (hX : HasLatticeEntropy X h) :
    latticeEntropy X = h :=
  hX.limUnder_eq

/-- The normalized block-complexity ratio $\frac{\log |\mathcal{P}(\Delta_n, X)|}{|\Delta_n|}$ on
the $d$-tree $\mathcal{T}_d$ at height $n$ (`banaxialextension.tex` Equation (2), line 155). -/
@[nolint defsWithUnderscore]
def treeEntropyRatio {d : ℕ} {A : Type*} (X : Set (FreeMonoid (Fin d) → A)) (n : ℕ) : ℝ :=
  Real.log (projCard (treeBall d n) X) / ((treeBall d n).card : ℝ)

/-- Definitional expansion of `treeEntropyRatio`. -/
theorem treeEntropyRatio_def {d : ℕ} {A : Type*} (X : Set (FreeMonoid (Fin d) → A)) (n : ℕ) :
    treeEntropyRatio X n =
      Real.log (projCard (treeBall d n) X) / ((treeBall d n).card : ℝ) := by rfl

/-- Predicate asserting that the $\mathcal{T}_d$ topological entropy limit
$\lim_{n \to \infty} \frac{\log |\mathcal{P}(\Delta_n, X)|}{|\Delta_n|}$ exists and equals `h`
(`banaxialextension.tex` Equation (2), line 155). -/
@[nolint defsWithUnderscore]
def HasTreeEntropy {d : ℕ} {A : Type*} (X : Set (FreeMonoid (Fin d) → A)) (h : ℝ) : Prop :=
  Tendsto (treeEntropyRatio X) atTop (𝓝 h)

/-- Definitional expansion of `HasTreeEntropy`. -/
theorem hasTreeEntropy_def {d : ℕ} {A : Type*} (X : Set (FreeMonoid (Fin d) → A)) (h : ℝ) :
    HasTreeEntropy X h = Tendsto (treeEntropyRatio X) atTop (𝓝 h) := by rfl

/-- The topological entropy
$h^{\mathcal{T}}(X) = \lim_{n \to \infty} \frac{\log |\mathcal{P}(\Delta_n, X)|}{|\Delta_n|}$
of a tree shift space $X \subseteq A^{\mathcal{T}_d}$
(`banaxialextension.tex` Equation (2), line 155). -/
@[nolint defsWithUnderscore]
def treeEntropy {d : ℕ} {A : Type*} (X : Set (FreeMonoid (Fin d) → A)) : ℝ :=
  limUnder atTop (treeEntropyRatio X)

/-- Definitional expansion of `treeEntropy`. -/
theorem treeEntropy_def {d : ℕ} {A : Type*} (X : Set (FreeMonoid (Fin d) → A)) :
    treeEntropy X = limUnder atTop (treeEntropyRatio X) := by rfl

/-- If `HasTreeEntropy X h`, then `treeEntropy X = h`. -/
theorem HasTreeEntropy.treeEntropy_eq {d : ℕ} {A : Type*} {X : Set (FreeMonoid (Fin d) → A)}
    {h : ℝ} (hX : HasTreeEntropy X h) :
    treeEntropy X = h :=
  hX.limUnder_eq

/-- Topological entropy $h(X) = \lim_{n \to \infty} \frac{\log |\mathcal{P}(\mathbb{Z}_n, X)|}{n}$
of a $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$. -/
@[nolint defsWithUnderscore]
def subshiftEntropy1D {A : Type*} (X : Set (ℕ → A)) : ℝ :=
  limUnder atTop fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ)

/-- Definitional expansion of `subshiftEntropy1D`. -/
theorem subshiftEntropy1D_def {A : Type*} (X : Set (ℕ → A)) :
    subshiftEntropy1D X =
      limUnder atTop fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ) := by rfl

/-! ### 4. Full axial extension shifts and entropy sets $\mathbf{H}^{d,r}, \mathcal{H}^{d,r}$ -/

/-- Factor family for the $d$-dimensional full $r$-extension $E^r \otimes_{i=1}^{d-r} X_i$ (resp.
$E^r \times_{i=1}^{d-r} X_i$), placing the full shift $E = A^{\mathbb{N}}$ (`Set.univ`) in the
first $r$ directions and $X_1, \dots, X_{d-r}$ in the remaining $d - r$ directions
(`banaxialextension.tex` lines 242--244, 276--280, 409--413). -/
@[nolint defsWithUnderscore]
def fullAxialFactors {A : Type*} (d r : ℕ) (X : Fin (d - r) → Set (ℕ → A)) (i : Fin d) :
    Set (ℕ → A) :=
  if h : i.1 < r then Set.univ else X ⟨i.1 - r, by omega⟩

/-- Definitional expansion of `fullAxialFactors`. -/
theorem fullAxialFactors_def {A : Type*} (d r : ℕ) (X : Fin (d - r) → Set (ℕ → A)) (i : Fin d) :
    fullAxialFactors d r X i =
      if h : i.1 < r then Set.univ else X ⟨i.1 - r, by omega⟩ := by rfl

/-- Evaluation of `fullAxialFactors` on the first $r$ coordinates (`i.1 < r`). -/
@[simp]
theorem fullAxialFactors_of_lt {A : Type*} {d r : ℕ} (X : Fin (d - r) → Set (ℕ → A))
    {i : Fin d} (hi : i.1 < r) :
    fullAxialFactors d r X i = Set.univ :=
  dite_eq_left hi

/-- Evaluation of `fullAxialFactors` on the last $d - r$ coordinates (`r ≤ i.1`). -/
@[simp]
theorem fullAxialFactors_of_le {A : Type*} {d r : ℕ} (X : Fin (d - r) → Set (ℕ → A))
    {i : Fin d} (hi : r ≤ i.1) :
    fullAxialFactors d r X i = X ⟨i.1 - r, by omega⟩ :=
  dite_eq_right (not_lt.mpr hi)

/-- The full $r$-axial extension shift $E^r \otimes_{i=1}^{d-r} X_i \subseteq A^{\mathbb{N}^d}$ on
$\mathbb{N}^d$ (`banaxialextension.tex` lines 279--280, 409--411). -/
@[nolint defsWithUnderscore]
def fullLatticeAxialExtension {A : Type*} (d r : ℕ) (X : Fin (d - r) → Set (ℕ → A)) :
    Set ((Fin d → ℕ) → A) :=
  latticeAxialProduct (fullAxialFactors d r X)

/-- Definitional expansion of `fullLatticeAxialExtension`. -/
theorem fullLatticeAxialExtension_def {A : Type*} (d r : ℕ) (X : Fin (d - r) → Set (ℕ → A)) :
    fullLatticeAxialExtension d r X = latticeAxialProduct (fullAxialFactors d r X) := by rfl

/-- The full $r$-axial extension shift $E^r \times_{i=1}^{d-r} X_i \subseteq A^{\mathcal{T}_d}$ on
$\mathcal{T}_d$ (`banaxialextension.tex` lines 242--244, 277--278, 409--412). -/
@[nolint defsWithUnderscore]
def fullTreeAxialExtension {A : Type*} (d r : ℕ) (X : Fin (d - r) → Set (ℕ → A)) :
    Set (FreeMonoid (Fin d) → A) :=
  treeAxialProduct (fullAxialFactors d r X)

/-- Definitional expansion of `fullTreeAxialExtension`. -/
theorem fullTreeAxialExtension_def {A : Type*} (d r : ℕ) (X : Fin (d - r) → Set (ℕ → A)) :
    fullTreeAxialExtension d r X = treeAxialProduct (fullAxialFactors d r X) := by rfl

/-- The $(d - 1)$-full axial extension $E^{d-1} \times X \subseteq A^{\mathcal{T}_d}$ of a single
$1$-dimensional shift $X \subseteq A^{\mathbb{N}}$ (`banaxialextension.tex` lines 503, 547, 551). -/
@[nolint defsWithUnderscore]
def singleFullTreeAxialExtension {A : Type*} (d : ℕ) (X : Set (ℕ → A)) :
    Set (FreeMonoid (Fin d) → A) :=
  fullTreeAxialExtension d (d - 1) fun _ ↦ X

/-- Definitional expansion of `singleFullTreeAxialExtension`. -/
theorem singleFullTreeAxialExtension_def {A : Type*} (d : ℕ) (X : Set (ℕ → A)) :
    singleFullTreeAxialExtension d X = fullTreeAxialExtension d (d - 1) fun _ ↦ X := by rfl

/-- The set $\mathbf{H}^{d,r}$ of topological entropies $h(E^r \otimes_{i=1}^{d-r} X_{A_i})$ on
$\mathbb{N}^d$ over all finite-alphabet topological Markov SFTs $X_{A_1}, \dots, X_{A_{d-r}}$
with non-empty axial product (`banaxialextension.tex` lines 276--280). -/
@[nolint defsWithUnderscore]
def latticeExtensionEntropySet (d r : ℕ) : Set ℝ :=
  {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin (d - r) → Matrix (Fin k) (Fin k) ℕ),
    (∀ i, (M i).IsZeroOne) ∧
    (fullLatticeAxialExtension d r
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
    HasLatticeEntropy (fullLatticeAxialExtension d r
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h}

/-- Definitional expansion of `latticeExtensionEntropySet`. -/
theorem latticeExtensionEntropySet_def (d r : ℕ) :
    latticeExtensionEntropySet d r =
      {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin (d - r) → Matrix (Fin k) (Fin k) ℕ),
        (∀ i, (M i).IsZeroOne) ∧
        (fullLatticeAxialExtension d r
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
        HasLatticeEntropy (fullLatticeAxialExtension d r
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h} := by rfl

/-- The set $\mathbf{H}_i^{d,r}$ of topological entropies $h(E^r \otimes_{i=1}^{d-r} X_A)$ on
$\mathbb{N}^d$ over all isotropic families $X_1 = \dots = X_{d-r} = X_A$ of topological Markov
SFTs (`banaxialextension.tex` lines 279--280). -/
@[nolint defsWithUnderscore]
def isotropicLatticeExtensionEntropySet (d r : ℕ) : Set ℝ :=
  {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ),
    M.IsZeroOne ∧
    (fullLatticeAxialExtension d r
      (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))).Nonempty ∧
    HasLatticeEntropy (fullLatticeAxialExtension d r
      (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))) h}

/-- Definitional expansion of `isotropicLatticeExtensionEntropySet`. -/
theorem isotropicLatticeExtensionEntropySet_def (d r : ℕ) :
    isotropicLatticeExtensionEntropySet d r =
      {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ),
        M.IsZeroOne ∧
        (fullLatticeAxialExtension d r
          (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))).Nonempty ∧
        HasLatticeEntropy (fullLatticeAxialExtension d r
          (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))) h} := by rfl

/-- The set $\mathcal{H}^{d,r}$ of topological entropies $h(E^r \times_{i=1}^{d-r} X_{A_i})$ on
$\mathcal{T}_d$ over all finite-alphabet topological Markov SFTs $X_{A_1}, \dots, X_{A_{d-r}}$
with non-empty axial product (`banaxialextension.tex` lines 276--279). -/
@[nolint defsWithUnderscore]
def treeExtensionEntropySet (d r : ℕ) : Set ℝ :=
  {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin (d - r) → Matrix (Fin k) (Fin k) ℕ),
    (∀ i, (M i).IsZeroOne) ∧
    (fullTreeAxialExtension d r
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
    HasTreeEntropy (fullTreeAxialExtension d r
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h}

/-- Definitional expansion of `treeExtensionEntropySet`. -/
theorem treeExtensionEntropySet_def (d r : ℕ) :
    treeExtensionEntropySet d r =
      {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin (d - r) → Matrix (Fin k) (Fin k) ℕ),
        (∀ i, (M i).IsZeroOne) ∧
        (fullTreeAxialExtension d r
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
        HasTreeEntropy (fullTreeAxialExtension d r
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h} := by rfl

/-- The set $\mathcal{H}_i^{d,r}$ of topological entropies $h(E^r \times_{i=1}^{d-r} X_A)$ on
$\mathcal{T}_d$ over all isotropic families $X_1 = \dots = X_{d-r} = X_A$ of topological Markov
SFTs (`banaxialextension.tex` lines 279--280). -/
@[nolint defsWithUnderscore]
def isotropicTreeExtensionEntropySet (d r : ℕ) : Set ℝ :=
  {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ),
    M.IsZeroOne ∧
    (fullTreeAxialExtension d r
      (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))).Nonempty ∧
    HasTreeEntropy (fullTreeAxialExtension d r
      (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))) h}

/-- Definitional expansion of `isotropicTreeExtensionEntropySet`. -/
theorem isotropicTreeExtensionEntropySet_def (d r : ℕ) :
    isotropicTreeExtensionEntropySet d r =
      {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ),
        M.IsZeroOne ∧
        (fullTreeAxialExtension d r
          (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))).Nonempty ∧
        HasTreeEntropy (fullTreeAxialExtension d r
          (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k)))) h} := by rfl

/-! ### 5. Transitivity and periodic points on $\mathbb{N}$, $\mathbb{N}^2$, and $\mathcal{T}_2$ -/

/-- The horizontal shift map $\sigma_1$ on $A^{\mathbb{N}^2}$:
$(\sigma_1(x))_{i, j} = x_{i + 1, j}$ (`banaxialextension.tex` line 388). -/
@[nolint defsWithUnderscore]
def horizontalShift2D {A : Type*} (x : (Fin 2 → ℕ) → A) : (Fin 2 → ℕ) → A :=
  shift ![1, 0] x

/-- Definitional expansion of `horizontalShift2D`. -/
theorem horizontalShift2D_def {A : Type*} (x : (Fin 2 → ℕ) → A) :
    horizontalShift2D x = shift ![1, 0] x := by rfl

/-- The vertical shift map $\sigma_2$ on $A^{\mathbb{N}^2}$:
$(\sigma_2(x))_{i, j} = x_{i, j + 1}$ (`banaxialextension.tex` line 388). -/
@[nolint defsWithUnderscore]
def verticalShift2D {A : Type*} (x : (Fin 2 → ℕ) → A) : (Fin 2 → ℕ) → A :=
  shift ![0, 1] x

/-- Definitional expansion of `verticalShift2D`. -/
theorem verticalShift2D_def {A : Type*} (x : (Fin 2 → ℕ) → A) :
    verticalShift2D x = shift ![0, 1] x := by rfl

/-- A $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$ is **transitive** if for any finite
window $U$ and any two admissible patterns $u, v \in \mathcal{P}(U, X)$, there exists $n \ge 1$ and
$x \in X$ such that $x|_U = u$ and $(\sigma^n(x))|_U = v$
(`banaxialextension.tex` line 386). -/
@[nolint defsWithUnderscore]
def IsSubshiftTransitive1D {A : Type*} (X : Set (ℕ → A)) : Prop :=
  ∀ (U : Finset ℕ) (u v : U → A),
    u ∈ admissibleBlocks X U → v ∈ admissibleBlocks X U →
      ∃ n ≥ 1, ∃ x ∈ X, (fun i : U ↦ x i.1) = u ∧ (fun i : U ↦ shift n x i.1) = v

/-- Definitional expansion of `IsSubshiftTransitive1D`. -/
theorem isSubshiftTransitive1D_def {A : Type*} (X : Set (ℕ → A)) :
    IsSubshiftTransitive1D X =
      (∀ (U : Finset ℕ) (u v : U → A),
        u ∈ admissibleBlocks X U → v ∈ admissibleBlocks X U →
          ∃ n ≥ 1, ∃ x ∈ X, (fun i : U ↦ x i.1) = u ∧ (fun i : U ↦ shift n x i.1) = v) := by rfl

/-- A $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$ has a **periodic point** if there
exists $x \in X$ and a positive period $p \ge 1$ such that $\sigma^p(x) = x$
(`banaxialextension.tex` line 386). -/
@[nolint defsWithUnderscore]
def HasPeriodicPoint1D {A : Type*} (X : Set (ℕ → A)) : Prop :=
  ∃ x ∈ X, ∃ p ≥ 1, shift p x = x

/-- Definitional expansion of `HasPeriodicPoint1D`. -/
theorem hasPeriodicPoint1D_def {A : Type*} (X : Set (ℕ → A)) :
    HasPeriodicPoint1D X = (∃ x ∈ X, ∃ p ≥ 1, shift p x = x) := by rfl

/-- A $2$-dimensional shift space $X \subseteq A^{\mathbb{N}^2}$ is **transitive** if for any finite
window $U \subseteq \mathbb{N}^2$ and any two admissible patterns $u, v \in \mathcal{P}(U, X)$,
there exist positive integers $n, m \ge 1$ and $x \in X$ such that $x|_U = u$ and
$(\sigma_1^n \sigma_2^m(x))|_U = v$ (`banaxialextension.tex` lines 388--389). -/
@[nolint defsWithUnderscore]
def IsLatticeTransitive2D {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) : Prop :=
  ∀ (U : Finset (Fin 2 → ℕ)) (u v : U → A),
    u ∈ admissibleBlocks X U → v ∈ admissibleBlocks X U →
      ∃ n ≥ 1, ∃ m ≥ 1, ∃ x ∈ X,
        (fun g : U ↦ x g.1) = u ∧ (fun g : U ↦ shift ![n, m] x g.1) = v

/-- Definitional expansion of `IsLatticeTransitive2D`. -/
theorem isLatticeTransitive2D_def {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) :
    IsLatticeTransitive2D X =
      (∀ (U : Finset (Fin 2 → ℕ)) (u v : U → A),
        u ∈ admissibleBlocks X U → v ∈ admissibleBlocks X U →
          ∃ n ≥ 1, ∃ m ≥ 1, ∃ x ∈ X,
            (fun g : U ↦ x g.1) = u ∧ (fun g : U ↦ shift ![n, m] x g.1) = v) := by rfl

/-- A $2$-dimensional shift space $X \subseteq A^{\mathbb{N}^2}$ has a **periodic point** if there
exist $x \in X$ and positive integers $p_1, p_2 \ge 1$ with $\sigma_1^{p_1}\sigma_2^{p_2}(x) = x$
(`banaxialextension.tex` line 389). -/
@[nolint defsWithUnderscore]
def HasLatticePeriodicPoint2D {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) : Prop :=
  ∃ x ∈ X, ∃ p₁ ≥ 1, ∃ p₂ ≥ 1, shift ![p₁, p₂] x = x

/-- Definitional expansion of `HasLatticePeriodicPoint2D`. -/
theorem hasLatticePeriodicPoint2D_def {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) :
    HasLatticePeriodicPoint2D X =
      (∃ x ∈ X, ∃ p₁ ≥ 1, ∃ p₂ ≥ 1, shift ![p₁, p₂] x = x) := by rfl

/-- A $2$-tree shift space $T \subseteq A^{\mathcal{T}_2}$ is **transitive** if for any finite
window $U \subseteq \mathcal{T}_2$ and any two admissible patterns $u, v \in \mathcal{P}(U, T)$,
there exist a non-root word $w \in \mathcal{T}_2$ ($w \ne 1$) and $t \in T$ such that $t|_U = u$
and $(\sigma^w(t))|_U = v$ (`banaxialextension.tex` lines 390--391). -/
@[nolint defsWithUnderscore]
def IsTreeTransitive2D {A : Type*} (T : Set (FreeMonoid (Fin 2) → A)) : Prop :=
  ∀ (U : Finset (FreeMonoid (Fin 2))) (u v : U → A),
    u ∈ admissibleBlocks T U → v ∈ admissibleBlocks T U →
      ∃ w : FreeMonoid (Fin 2), w ≠ 1 ∧ ∃ t ∈ T,
        (fun g : U ↦ t g.1) = u ∧ (fun g : U ↦ mulShift w t g.1) = v

/-- Definitional expansion of `IsTreeTransitive2D`. -/
theorem isTreeTransitive2D_def {A : Type*} (T : Set (FreeMonoid (Fin 2) → A)) :
    IsTreeTransitive2D T =
      (∀ (U : Finset (FreeMonoid (Fin 2))) (u v : U → A),
        u ∈ admissibleBlocks T U → v ∈ admissibleBlocks T U →
          ∃ w : FreeMonoid (Fin 2), w ≠ 1 ∧ ∃ t ∈ T,
            (fun g : U ↦ t g.1) = u ∧ (fun g : U ↦ mulShift w t g.1) = v) := by rfl

/-- A $2$-tree shift space $T \subseteq A^{\mathcal{T}_2}$ has a **periodic point** if there exist
$t \in T$ and a non-root word $w \in \mathcal{T}_2$ ($w \ne 1$) such that $\sigma^w(t) = t$
(`banaxialextension.tex` line 391). -/
@[nolint defsWithUnderscore]
def HasTreePeriodicPoint2D {A : Type*} (T : Set (FreeMonoid (Fin 2) → A)) : Prop :=
  ∃ t ∈ T, ∃ w : FreeMonoid (Fin 2), w ≠ 1 ∧ mulShift w t = t

/-- Definitional expansion of `HasTreePeriodicPoint2D`. -/
theorem hasTreePeriodicPoint2D_def {A : Type*} (T : Set (FreeMonoid (Fin 2) → A)) :
    HasTreePeriodicPoint2D T =
      (∃ t ∈ T, ∃ w : FreeMonoid (Fin 2), w ≠ 1 ∧ mulShift w t = t) := by rfl

/-! ### 6. Surface entropy and multiplicative integer systems -/

/-- The surface-entropy difference quotient
$S_X(x, y) = \frac{\log |\mathcal{P}(F_{x, y}, X)| - x y h(X)}{x + y}$ on $\mathbb{N}^2$
(`banaxialextension.tex` lines 488--490). -/
@[nolint defsWithUnderscore]
def surfaceQuotient {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) (x y : ℕ) : ℝ :=
  (Real.log (projCard (latticeRect2D x y) X) - (x : ℝ) * (y : ℝ) * latticeEntropy X) /
    ((x : ℝ) + (y : ℝ))

/-- Definitional expansion of `surfaceQuotient`. -/
theorem surfaceQuotient_def {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) (x y : ℕ) :
    surfaceQuotient X x y =
      (Real.log (projCard (latticeRect2D x y) X) - (x : ℝ) * (y : ℝ) * latticeEntropy X) /
        ((x : ℝ) + (y : ℝ)) := by rfl

/-- The set $\Gamma_\alpha$ of sequences $(x_n, y_n) \in (\mathbb{N}^2)^{\mathbb{N}}$ with
$\frac{y_n}{x_n} \to \alpha$ and $x_n \to \infty$ (`banaxialextension.tex` lines 491--493). -/
@[nolint defsWithUnderscore]
def eccentricitySeqSet (α : ℝ) : Set (ℕ → ℕ × ℕ) :=
  {xy | Tendsto (fun n ↦ ((xy n).2 : ℝ) / ((xy n).1 : ℝ)) atTop (𝓝 α) ∧
    Tendsto (fun n ↦ (xy n).1) atTop atTop}

/-- Definitional expansion of `eccentricitySeqSet`. -/
theorem eccentricitySeqSet_def (α : ℝ) :
    eccentricitySeqSet α =
      {xy | Tendsto (fun n ↦ ((xy n).2 : ℝ) / ((xy n).1 : ℝ)) atTop (𝓝 α) ∧
        Tendsto (fun n ↦ (xy n).1) atTop atTop} := by rfl

/-- The surface entropy $h_s(X, \alpha) = \sup_{(x_n, y_n) \in \Gamma_\alpha}
\limsup_{n \to \infty} S_X(x_n, y_n)$ of a $\mathbb{N}^2$ shift $X$ at eccentricity $\alpha$
(`banaxialextension.tex` lines 483--485). -/
@[nolint defsWithUnderscore]
def surfaceEntropy {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) (α : ℝ) : EReal :=
  ⨆ xy ∈ eccentricitySeqSet α,
    Filter.limsup (fun n : ℕ ↦ (surfaceQuotient X (xy n).1 (xy n).2 : EReal)) atTop

/-- Definitional expansion of `surfaceEntropy`. -/
theorem surfaceEntropy_def {A : Type*} (X : Set ((Fin 2 → ℕ) → A)) (α : ℝ) :
    surfaceEntropy X α =
      ⨆ xy ∈ eccentricitySeqSet α,
        Filter.limsup (fun n : ℕ ↦ (surfaceQuotient X (xy n).1 (xy n).2 : EReal)) atTop := by rfl

/-- Componentwise multiplication of $1$-indexed positive integer vectors represented on $0$-indexed
`Fin d → ℕ` (so coordinate `j` represents the positive integer `i j + 1`):
$(\mathbf{i} \cdot \mathbf{p})_j = (i_j + 1)(p_j + 1) - 1$ (`banaxialextension.tex` line 512). -/
@[nolint defsWithUnderscore]
def posVecMul {d : ℕ} (i p : Fin d → ℕ) : Fin d → ℕ :=
  fun j ↦ (i j + 1) * (p j + 1) - 1

/-- Definitional expansion of `posVecMul`. -/
theorem posVecMul_def {d : ℕ} (i p : Fin d → ℕ) :
    posVecMul i p = fun j ↦ (i j + 1) * (p j + 1) - 1 := by rfl

/-- The $k$-multiplicative integer system ($k$-MIS)
$X_\Omega^{\mathbf{p}_1, \dots, \mathbf{p}_{k-1}}$ on $\mathbb{N}^d$ with respect to a
$1$-dimensional shift $\Omega \subseteq A^{\mathbb{N}}$
(`banaxialextension.tex` Equation (3), lines 505--516). -/
@[nolint defsWithUnderscore]
def kMultiplicativeSystem {d k : ℕ} {A : Type*} (Ω : Set (ℕ → A))
    (p : Fin (k - 1) → (Fin d → ℕ)) : Set ((Fin d → ℕ) → A) :=
  {x | ∀ i : Fin d → ℕ,
    (fun m : Fin k ↦
      if h0 : m.1 = 0 then x i
      else x (posVecMul i (p ⟨m.1 - 1, by omega⟩))) ∈ prefixBlocks Ω k}

/-- Definitional expansion of `kMultiplicativeSystem`. -/
theorem kMultiplicativeSystem_def {d k : ℕ} {A : Type*} (Ω : Set (ℕ → A))
    (p : Fin (k - 1) → (Fin d → ℕ)) :
    kMultiplicativeSystem Ω p =
      {x | ∀ i : Fin d → ℕ,
        (fun m : Fin k ↦
          if h0 : m.1 = 0 then x i
          else x (posVecMul i (p ⟨m.1 - 1, by omega⟩))) ∈ prefixBlocks Ω k} := by rfl

/-- The $1$-dimensional $p$-multiplicative shift
$X_\Omega^p = \{(x_k)_{k=1}^\infty \in A^{\mathbb{N}_+} :
  (x_{i p^l})_{l=0}^\infty \in \Omega \text{ for all } i \ge 1,\ p \nmid i\}$,
modeled on $0$-indexed `ℕ → A` where index `k - 1` stores the symbol at positive integer $k \ge 1$
(`banaxialextension.tex` lines 519--523). -/
@[nolint defsWithUnderscore]
def multiplicativeShift {A : Type*} (p : ℕ) (Ω : Set (ℕ → A)) : Set (ℕ → A) :=
  {x | ∀ i : ℕ, 1 ≤ i → ¬ (p ∣ i) → (fun l : ℕ ↦ x (i * p ^ l - 1)) ∈ Ω}

/-- Definitional expansion of `multiplicativeShift`. -/
theorem multiplicativeShift_def {A : Type*} (p : ℕ) (Ω : Set (ℕ → A)) :
    multiplicativeShift p Ω =
      {x | ∀ i : ℕ, 1 ≤ i → ¬ (p ∣ i) → (fun l : ℕ ↦ x (i * p ^ l - 1)) ∈ Ω} := by rfl

/-- Membership characterization for `multiplicativeShift p Ω`. -/
@[simp]
theorem mem_multiplicativeShift_iff {A : Type*} {p : ℕ} {Ω : Set (ℕ → A)} {x : ℕ → A} :
    x ∈ multiplicativeShift p Ω ↔
      ∀ i : ℕ, 1 ≤ i → ¬ (p ∣ i) → (fun l : ℕ ↦ x (i * p ^ l - 1)) ∈ Ω := Iff.rfl

/-! ### 7. Markov-Cayley trees and the golden-mean tree $\mathcal{G}$ (Section 4) -/

/-- A list of generators `l : List (Fin d)` is admissible with respect to a $d \times d$ binary
matrix `M` if every consecutive pair of letters `(a, b)` satisfies `M a b = 1`
(`banaxialextension.tex` lines 573--576). -/
@[expose, nolint defsWithUnderscore]
def IsMarkovCayleyList {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) : List (Fin d) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => M a b = 1 ∧ IsMarkovCayleyList M (b :: rest)

/-- Empty list is always `IsMarkovCayleyList`. -/
@[simp]
theorem isMarkovCayleyList_nil {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    IsMarkovCayleyList M [] := trivial

/-- Singleton list is always `IsMarkovCayleyList`. -/
@[simp]
theorem isMarkovCayleyList_singleton {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (a : Fin d) :
    IsMarkovCayleyList M [a] := trivial

/-- Two-element list step for `IsMarkovCayleyList`. -/
@[simp]
theorem isMarkovCayleyList_cons_cons {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (a b : Fin d)
    (rest : List (Fin d)) :
    IsMarkovCayleyList M (a :: b :: rest) ↔ M a b = 1 ∧ IsMarkovCayleyList M (b :: rest) :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableIsMarkovCayleyList {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    DecidablePred (IsMarkovCayleyList M)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    @instDecidableAnd _ _ (Nat.decEq (M a b) 1) (instDecidableIsMarkovCayleyList M (b :: rest))

/-- A word $g \in \mathcal{T}_d = \mathrm{FreeMonoid}(\mathrm{Fin}\ d)$ is admissible with respect
to $M$ if its underlying generator list is `IsMarkovCayleyList M`
(`banaxialextension.tex` lines 573--576). -/
@[expose, nolint defsWithUnderscore]
def IsMarkovCayleyWord {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (g : FreeMonoid (Fin d)) : Prop :=
  IsMarkovCayleyList M g.toList

/-- Definitional expansion of `IsMarkovCayleyWord`. -/
theorem isMarkovCayleyWord_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (g : FreeMonoid (Fin d)) :
    IsMarkovCayleyWord M g = IsMarkovCayleyList M g.toList := by rfl

@[nolint defsWithUnderscore]
instance instDecidableIsMarkovCayleyWord {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    DecidablePred (IsMarkovCayleyWord M) :=
  fun g ↦ instDecidableIsMarkovCayleyList M g.toList

/-- The Markov-Cayley tree $\mathcal{T}_M \subseteq \mathcal{T}_d$ with adjacency matrix $M$
(`banaxialextension.tex` lines 575--576). -/
@[nolint defsWithUnderscore]
def markovCayleyTree {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) : Set (FreeMonoid (Fin d)) :=
  {g | IsMarkovCayleyWord M g}

/-- Definitional expansion of `markovCayleyTree`. -/
theorem markovCayleyTree_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    markovCayleyTree M = {g | IsMarkovCayleyWord M g} := by rfl

/-- Membership characterization for `markovCayleyTree M`. -/
@[simp]
theorem mem_markovCayleyTree_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ}
    {g : FreeMonoid (Fin d)} :
    g ∈ markovCayleyTree M ↔ IsMarkovCayleyWord M g := Iff.rfl

/-- The $n$-th sphere $\mathcal{T}_n^{\mathcal{T}} = \{g \in \mathcal{T} : |g| = n\}$ of a
Markov-Cayley tree with adjacency matrix $M$ (`banaxialextension.tex` lines 595, 651). -/
@[nolint defsWithUnderscore]
def markovCayleySphere {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (n : ℕ) :
    Finset (FreeMonoid (Fin d)) :=
  (treeSphere d n).filter (IsMarkovCayleyWord M)

/-- Definitional expansion of `markovCayleySphere`. -/
theorem markovCayleySphere_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (n : ℕ) :
    markovCayleySphere M n = (treeSphere d n).filter (IsMarkovCayleyWord M) := by rfl

/-- Membership characterization for `markovCayleySphere M n`. -/
@[simp]
theorem mem_markovCayleySphere {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ} {n : ℕ}
    {g : FreeMonoid (Fin d)} :
    g ∈ markovCayleySphere M n ↔ g.toList.length = n ∧ IsMarkovCayleyWord M g := by
  simp [markovCayleySphere]

/-- The $n$-ball $\Delta_n^{\mathcal{T}} = \{g \in \mathcal{T} : |g| \le n\}$ of a Markov-Cayley
tree with adjacency matrix $M$ (`banaxialextension.tex` line 591). -/
@[nolint defsWithUnderscore]
def markovCayleyBall {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (n : ℕ) :
    Finset (FreeMonoid (Fin d)) :=
  (treeBall d n).filter (IsMarkovCayleyWord M)

/-- Definitional expansion of `markovCayleyBall`. -/
theorem markovCayleyBall_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (n : ℕ) :
    markovCayleyBall M n = (treeBall d n).filter (IsMarkovCayleyWord M) := by rfl

/-- Membership characterization for `markovCayleyBall M n`. -/
@[simp]
theorem mem_markovCayleyBall {d : ℕ} {M : Matrix (Fin d) (Fin d) ℕ} {n : ℕ}
    {g : FreeMonoid (Fin d)} :
    g ∈ markovCayleyBall M n ↔ g.toList.length ≤ n ∧ IsMarkovCayleyWord M g := by
  simp [markovCayleyBall]

/-- The finite block projection $\mathcal{P}(\Delta_n^{\mathcal{T}}, X_1 \times \dots \times X_d)$
of the axial product of $X_1, \dots, X_d \subseteq A^{\mathbb{N}}$ on the $n$-ball
$\Delta_n^{\mathcal{T}}$ of a Markov-Cayley tree $\mathcal{T}$: a labeling
$p : \Delta_n^{\mathcal{T}} \to A$ is admissible iff along every generator $i \in \mathrm{Fin}\ d$,
every $f_i$-chain inside $\Delta_n^{\mathcal{T}}$ belongs to the prefix language
$\mathcal{P}(\mathbb{Z}_L, X_i) = \mathrm{prefixBlocks}\ (X_i)\ L$
(`banaxialextension.tex` lines 587--595, 612--615, 656--659, 690--694). -/
@[nolint defsWithUnderscore]
def markovCayleyBallBlocks {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (n : ℕ) : Set (markovCayleyBall M n → A) :=
  {p | ∀ (g : FreeMonoid (Fin d)) (i : Fin d) (L : ℕ)
    (hb : ∀ k < L, g * (FreeMonoid.of i) ^ k ∈ markovCayleyBall M n),
      (fun k : Fin L ↦ p ⟨g * (FreeMonoid.of i) ^ k.1, hb k.1 k.2⟩) ∈ prefixBlocks (X i) L}

/-- Definitional expansion of `markovCayleyBallBlocks`. -/
theorem markovCayleyBallBlocks_def {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (n : ℕ) :
    markovCayleyBallBlocks M X n =
      {p | ∀ (g : FreeMonoid (Fin d)) (i : Fin d) (L : ℕ)
        (hb : ∀ k < L, g * (FreeMonoid.of i) ^ k ∈ markovCayleyBall M n),
          (fun k : Fin L ↦ p ⟨g * (FreeMonoid.of i) ^ k.1, hb k.1 k.2⟩) ∈
            prefixBlocks (X i) L} := by rfl

/-- The cardinality $|\mathcal{P}(\Delta_n^{\mathcal{T}}, X_1 \times \dots \times X_d)|$ of the
axial product projection on the $n$-ball $\Delta_n^{\mathcal{T}}$ of a Markov-Cayley tree
(`banaxialextension.tex` lines 589, 614, 657, 692). -/
@[nolint defsWithUnderscore]
def markovCayleyProjCard {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (n : ℕ) : ℕ :=
  Nat.card (markovCayleyBallBlocks M X n)

/-- Definitional expansion of `markovCayleyProjCard`. -/
theorem markovCayleyProjCard_def {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (n : ℕ) :
    markovCayleyProjCard M X n = Nat.card (markovCayleyBallBlocks M X n) := by rfl

/-- The normalized block-complexity ratio
$\frac{\log |\mathcal{P}(\Delta_n^{\mathcal{T}}, X_1 \times \dots \times X_d)|}
{|\Delta_n^{\mathcal{T}}|}$ on a Markov-Cayley tree $\mathcal{T}$ at height $n$
(`banaxialextension.tex` lines 603, 630, 663, 704). -/
@[nolint defsWithUnderscore]
def markovCayleyEntropyRatio {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (n : ℕ) : ℝ :=
  Real.log (markovCayleyProjCard M X n) / ((markovCayleyBall M n).card : ℝ)

/-- Definitional expansion of `markovCayleyEntropyRatio`. -/
theorem markovCayleyEntropyRatio_def {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (n : ℕ) :
    markovCayleyEntropyRatio M X n =
      Real.log (markovCayleyProjCard M X n) / ((markovCayleyBall M n).card : ℝ) := by rfl

/-- Predicate asserting that the topological entropy limit
$\lim_{n \to \infty} \frac{\log |\mathcal{P}(\Delta_n^{\mathcal{T}}, X_1 \times \dots \times X_d)|}
{|\Delta_n^{\mathcal{T}}|}$ on the Markov-Cayley tree $\mathcal{T}$ exists and equals `h`
(`banaxialextension.tex` lines 603, 630, 704). -/
@[nolint defsWithUnderscore]
def HasMarkovCayleyEntropy {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (h : ℝ) : Prop :=
  Tendsto (markovCayleyEntropyRatio M X) atTop (𝓝 h)

/-- Definitional expansion of `HasMarkovCayleyEntropy`. -/
theorem hasMarkovCayleyEntropy_def {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) (h : ℝ) :
    HasMarkovCayleyEntropy M X h = Tendsto (markovCayleyEntropyRatio M X) atTop (𝓝 h) := by rfl

/-- The topological entropy $h^{\mathcal{T}}(X_1 \times \dots \times X_d)$ on a Markov-Cayley tree
$\mathcal{T}$ (`banaxialextension.tex` lines 603, 630, 704). -/
@[nolint defsWithUnderscore]
def markovCayleyEntropy {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) : ℝ :=
  limUnder atTop (markovCayleyEntropyRatio M X)

/-- Definitional expansion of `markovCayleyEntropy`. -/
theorem markovCayleyEntropy_def {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) :
    markovCayleyEntropy M X = limUnder atTop (markovCayleyEntropyRatio M X) := by rfl

/-- If `HasMarkovCayleyEntropy M X h`, then `markovCayleyEntropy M X = h`. -/
theorem HasMarkovCayleyEntropy.markovCayleyEntropy_eq {d : ℕ} {A : Type*}
    {M : Matrix (Fin d) (Fin d) ℕ} {X : Fin d → Set (ℕ → A)} {h : ℝ}
    (hX : HasMarkovCayleyEntropy M X h) :
    markovCayleyEntropy M X = h :=
  hX.limUnder_eq

/-- The adjacency matrix $M = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ of the golden-mean
tree $\mathcal{G} \subseteq \mathcal{T}_2$ (`banaxialextension.tex` lines 260--263, 574--579). -/
@[nolint defsWithUnderscore]
def goldenMeanAdjMatrix : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 1, 0]

/-- Definitional expansion of `goldenMeanAdjMatrix`. -/
theorem goldenMeanAdjMatrix_def :
    goldenMeanAdjMatrix = !![1, 1; 1, 0] := by rfl

/-- The adjacency matrix $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ of the polynomial-growth
Markov-Cayley tree $\mathcal{G}_1 \subseteq \mathcal{T}_2$ with $\gamma = 1$
(`banaxialextension.tex` line 690). -/
@[nolint defsWithUnderscore]
def upperTriangularTreeMatrix : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 0, 1]

/-- Definitional expansion of `upperTriangularTreeMatrix`. -/
theorem upperTriangularTreeMatrix_def :
    upperTriangularTreeMatrix = !![1, 1; 0, 1] := by rfl

end Papers.arxiv_2303_13011
