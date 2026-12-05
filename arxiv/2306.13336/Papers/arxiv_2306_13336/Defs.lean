module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armend Salihu, Orgest Zaka, "The
   Determinant of Cubic-Matrix of order 2 and order 3: Some basic Properties and Algorithms",
   arXiv:2306.13336 (v1), https://arxiv.org/abs/2306.13336v1, DOI:
   https://doi.org/10.55549/epstem.1605538. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Cubic Matrices and Their Determinants: Core Definitions

Core definitions and foundational identities for 3-dimensional matrices and cubic-matrix
determinants from Armend Salihu and Orgest Zaka, *The Determinant of Cubic-Matrix of order 2 and
order 3: Some basic Properties and Algorithms* (`arXiv:2306.13336v1`).

We model 3-dimensional $m \times n \times p$ matrices over a scalar type $R$ on the canonical
carrier `TubalTensor.Tensor3 R m n p` (`Fin m → Fin n → Fin p → R`), whose slice projections
`TubalTensor.horizontalSlice` (fixed $i$), `TubalTensor.lateralSlice` (fixed $j$), and
`TubalTensor.frontalSlice` (fixed $k$) correspond directly to the paper's horizontal layers,
vertical pages, and vertical layers.

## Main declarations

- `ofFrontalSlices`, `orderOneEquiv`: frontal-slice constructor and canonical equivalence between
  order-1 cubic matrices and scalars.
- `cubicDet`: general permutation-expansion determinant of an order-$n$ cubic matrix over any
  commutative ring $R$.
- `detOrder2`, `detOrder3`: explicit 4-term and 36-term order-2 and order-3 determinant formulas.
- `unitCubicMatrix`: the unit 3D cubic matrix $I_n$ with entries $1$ on the main diagonal
  $i = j = k$ and $0$ elsewhere.
- `scaleHorizontal`, `scaleLateral`, `scaleFrontal`: scaling a single horizontal layer, vertical
  page, or vertical layer by a scalar $\alpha$.
- `permuteHorizontal`, `permuteLateral`, `permuteFrontal`, `swapHorizontal`, `swapLateral`,
  `swapFrontal`: permuting or interchanging horizontal layers, vertical pages, or vertical layers.
- `minor3D`, `cubicDet_succ_zero`: $(n \times n \times n)$ minor obtained by deleting one slice
  in each mode, and cofactor expansion of `cubicDet` along the first horizontal layer.
- `cubicDet_zero_eq`, `cubicDet_one_eq`, `cubicDet_two_eq`, `cubicDet_three_eq`: exact
  identifications of `cubicDet` with the explicit formulas in orders $0, 1, 2, 3$.

## Source correspondence

Compiled source: `SalihuZaka-paper1-22Jun2023.tex`
(`arXiv:2306.13336v1`):

- Section 1, Definition 1 (L117–125) & Section 2 (L136–157): `TubalTensor.Tensor3`,
  `ofFrontalSlices`, `orderOneEquiv`.
- Section 2.1, Definition  (L171–201): `detOrder2`, `cubicDet_two_eq`.
- Section 2.1, Definition  (L239–294): `detOrder3`, `cubicDet_three_eq`.
- Section 3, Definition 4 (L345–354): `unitCubicMatrix`.

## Formalization Notes

None in the definitions of this module. Note that Definition 4 (L349) informally writes
$i \neq j \neq k$ for the complementary case $\neg (i = j \land j = k)$, as confirmed by the
explicit unit matrices $I_2$ and $I_3$ displayed immediately afterwards (L363–399).
-/

public section

namespace Papers.arxiv_2306_13336

/-! ### 1. 3D Matrix Constructors and Order-1 Identification -/

section Carriers

variable {R : Type*} {m n p : ℕ}

/-- Construct a 3-dimensional $m \times n \times p$ matrix from its family of $p$ frontal slices
(vertical layers) `S : Fin p → Matrix (Fin m) (Fin n) R`. -/
def ofFrontalSlices (S : Fin p → Matrix (Fin m) (Fin n) R) : TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ S k i j

/-- Definitional expansion of `ofFrontalSlices`. -/
theorem ofFrontalSlices_def (S : Fin p → Matrix (Fin m) (Fin n) R) :
    ofFrontalSlices S = fun i j k ↦ S k i j := by rfl

@[simp]
theorem ofFrontalSlices_apply (S : Fin p → Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    ofFrontalSlices S i j k = S k i j := by rfl

@[simp]
theorem frontalSlice_ofFrontalSlices (S : Fin p → Matrix (Fin m) (Fin n) R) (k : Fin p) :
    TubalTensor.frontalSlice (ofFrontalSlices S) k = S k := by rfl

/-- Canonical equivalence identifying $1 \times 1 \times 1$ cubic matrices over `R` with scalars
in `R`. -/
def orderOneEquiv (R : Type*) : TubalTensor.Tensor3 R 1 1 1 ≃ R where
  toFun A := A 0 0 0
  invFun r _ _ _ := r
  left_inv A := by
    funext i j k
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim k 0]
  right_inv _ := rfl

@[simp]
theorem orderOneEquiv_apply (A : TubalTensor.Tensor3 R 1 1 1) :
    orderOneEquiv R A = A 0 0 0 := by rfl

@[simp]
theorem orderOneEquiv_symm_apply (r : R) (i j k : Fin 1) :
    (orderOneEquiv R).symm r i j k = r := by rfl

end Carriers

/-! ### 2. Permutation-Expansion Determinant and Order-2 / Order-3 Formulas -/

section Determinants

variable {R : Type*} [CommRing R]

/-- Cayley's combinatorial determinant (permutation expansion) of an order-`n` cubic matrix
`A : TubalTensor.Tensor3 R n n n` over a commutative ring `R`, given by
$\sum_{\sigma, \tau \in S_n} \mathrm{sgn}(\sigma)\mathrm{sgn}(\tau)
\prod_{i=0}^{n-1} A_{i,\sigma(i),\tau(i)}$. -/
noncomputable def cubicDet {n : ℕ} (A : TubalTensor.Tensor3 R n n n) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ * Equiv.Perm.sign τ) • ∏ i : Fin n, A i (σ i) (τ i)

/-- Definitional expansion of `cubicDet`. -/
theorem cubicDet_def {n : ℕ} (A : TubalTensor.Tensor3 R n n n) :
    cubicDet A = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ * Equiv.Perm.sign τ) • ∏ i : Fin n, A i (σ i) (τ i) := by rfl

/-- Alternative scalar-multiplication form of `cubicDet` using integer sign casts in `R`. -/
theorem cubicDet_eq_sum_mul {n : ℕ} (A : TubalTensor.Tensor3 R n n n) :
    cubicDet A = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
        ∏ i : Fin n, A i (σ i) (τ i) := by
  rw [cubicDet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]

/-- Explicit 4-term determinant of a $2 \times 2 \times 2$ cubic matrix over a commutative ring
`R`. -/
def detOrder2 (A : TubalTensor.Tensor3 R 2 2 2) : R :=
  A 0 0 0 * A 1 1 1 - A 0 0 1 * A 1 1 0 - A 0 1 0 * A 1 0 1 + A 0 1 1 * A 1 0 0

/-- Definitional expansion of `detOrder2`. -/
theorem detOrder2_def (A : TubalTensor.Tensor3 R 2 2 2) :
    detOrder2 A =
      A 0 0 0 * A 1 1 1 - A 0 0 1 * A 1 1 0 - A 0 1 0 * A 1 0 1 + A 0 1 1 * A 1 0 0 := by rfl

/-- Explicit 36-term determinant of a $3 \times 3 \times 3$ cubic matrix over a commutative ring
`R`, grouped by the first-layer index `(0, j, k)`. -/
def detOrder3 (A : TubalTensor.Tensor3 R 3 3 3) : R :=
  (A 0 0 0 * A 1 1 1 * A 2 2 2 - A 0 0 0 * A 1 2 1 * A 2 1 2 -
      A 0 0 0 * A 1 1 2 * A 2 2 1 + A 0 0 0 * A 1 2 2 * A 2 1 1) +
  (-A 0 0 1 * A 1 1 0 * A 2 2 2 + A 0 0 1 * A 1 1 2 * A 2 2 0 +
      A 0 0 1 * A 1 2 0 * A 2 1 2 - A 0 0 1 * A 1 2 2 * A 2 1 0) +
  (A 0 0 2 * A 1 1 0 * A 2 2 1 - A 0 0 2 * A 1 1 1 * A 2 2 0 -
      A 0 0 2 * A 1 2 0 * A 2 1 1 + A 0 0 2 * A 1 2 1 * A 2 1 0) +
  (-A 0 1 0 * A 1 0 1 * A 2 2 2 + A 0 1 0 * A 1 0 2 * A 2 2 1 +
      A 0 1 0 * A 1 2 1 * A 2 0 2 - A 0 1 0 * A 1 2 2 * A 2 0 1) +
  (A 0 1 1 * A 1 0 0 * A 2 2 2 - A 0 1 1 * A 1 0 2 * A 2 2 0 -
      A 0 1 1 * A 1 2 0 * A 2 0 2 + A 0 1 1 * A 1 2 2 * A 2 0 0) +
  (-A 0 1 2 * A 1 0 0 * A 2 2 1 + A 0 1 2 * A 1 0 1 * A 2 2 0 +
      A 0 1 2 * A 1 2 0 * A 2 0 1 - A 0 1 2 * A 1 2 1 * A 2 0 0) +
  (A 0 2 0 * A 1 0 1 * A 2 1 2 - A 0 2 0 * A 1 0 2 * A 2 1 1 -
      A 0 2 0 * A 1 1 1 * A 2 0 2 + A 0 2 0 * A 1 1 2 * A 2 0 1) +
  (-A 0 2 1 * A 1 0 0 * A 2 1 2 + A 0 2 1 * A 1 0 2 * A 2 1 0 +
      A 0 2 1 * A 1 1 0 * A 2 0 2 - A 0 2 1 * A 1 1 2 * A 2 0 0) +
  (A 0 2 2 * A 1 0 0 * A 2 1 1 - A 0 2 2 * A 1 0 1 * A 2 1 0 -
      A 0 2 2 * A 1 1 0 * A 2 0 1 + A 0 2 2 * A 1 1 1 * A 2 0 0)

/-- Definitional expansion of `detOrder3`. -/
theorem detOrder3_def (A : TubalTensor.Tensor3 R 3 3 3) :
    detOrder3 A =
      (A 0 0 0 * A 1 1 1 * A 2 2 2 - A 0 0 0 * A 1 2 1 * A 2 1 2 -
          A 0 0 0 * A 1 1 2 * A 2 2 1 + A 0 0 0 * A 1 2 2 * A 2 1 1) +
      (-A 0 0 1 * A 1 1 0 * A 2 2 2 + A 0 0 1 * A 1 1 2 * A 2 2 0 +
          A 0 0 1 * A 1 2 0 * A 2 1 2 - A 0 0 1 * A 1 2 2 * A 2 1 0) +
      (A 0 0 2 * A 1 1 0 * A 2 2 1 - A 0 0 2 * A 1 1 1 * A 2 2 0 -
          A 0 0 2 * A 1 2 0 * A 2 1 1 + A 0 0 2 * A 1 2 1 * A 2 1 0) +
      (-A 0 1 0 * A 1 0 1 * A 2 2 2 + A 0 1 0 * A 1 0 2 * A 2 2 1 +
          A 0 1 0 * A 1 2 1 * A 2 0 2 - A 0 1 0 * A 1 2 2 * A 2 0 1) +
      (A 0 1 1 * A 1 0 0 * A 2 2 2 - A 0 1 1 * A 1 0 2 * A 2 2 0 -
          A 0 1 1 * A 1 2 0 * A 2 0 2 + A 0 1 1 * A 1 2 2 * A 2 0 0) +
      (-A 0 1 2 * A 1 0 0 * A 2 2 1 + A 0 1 2 * A 1 0 1 * A 2 2 0 +
          A 0 1 2 * A 1 2 0 * A 2 0 1 - A 0 1 2 * A 1 2 1 * A 2 0 0) +
      (A 0 2 0 * A 1 0 1 * A 2 1 2 - A 0 2 0 * A 1 0 2 * A 2 1 1 -
          A 0 2 0 * A 1 1 1 * A 2 0 2 + A 0 2 0 * A 1 1 2 * A 2 0 1) +
      (-A 0 2 1 * A 1 0 0 * A 2 1 2 + A 0 2 1 * A 1 0 2 * A 2 1 0 +
          A 0 2 1 * A 1 1 0 * A 2 0 2 - A 0 2 1 * A 1 1 2 * A 2 0 0) +
      (A 0 2 2 * A 1 0 0 * A 2 1 1 - A 0 2 2 * A 1 0 1 * A 2 1 0 -
          A 0 2 2 * A 1 1 0 * A 2 0 1 + A 0 2 2 * A 1 1 1 * A 2 0 0) := by rfl

end Determinants

/-! ### 3. Unit Cubic Matrix and Elementary Slice Operations -/

section SliceOps

variable {R : Type*} {m n p : ℕ}

/-- The unit 3D cubic matrix $I_n$ over `R`, with entry `1` on the main space diagonal
$i = j = k$ and `0` elsewhere. -/
def unitCubicMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : TubalTensor.Tensor3 R n n n :=
  fun i j k ↦ if i = j ∧ j = k then 1 else 0

/-- Definitional expansion of `unitCubicMatrix`. -/
theorem unitCubicMatrix_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    unitCubicMatrix R n = fun i j k ↦ if i = j ∧ j = k then 1 else 0 := by rfl

@[simp]
theorem unitCubicMatrix_apply [Zero R] [One R] (i j k : Fin n) :
    unitCubicMatrix R n i j k = if i = j ∧ j = k then 1 else 0 := by rfl

/-- Scale the `i₀`-th horizontal layer (fixed first index `i₀`) of `A` by `α`. -/
def scaleHorizontal [Mul R] (A : TubalTensor.Tensor3 R m n p) (i₀ : Fin m) (α : R) :
    TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ if i = i₀ then α * A i j k else A i j k

/-- Definitional expansion of `scaleHorizontal`. -/
theorem scaleHorizontal_def [Mul R] (A : TubalTensor.Tensor3 R m n p) (i₀ : Fin m) (α : R) :
    scaleHorizontal A i₀ α = fun i j k ↦ if i = i₀ then α * A i j k else A i j k := by rfl

@[simp]
theorem scaleHorizontal_apply [Mul R] (A : TubalTensor.Tensor3 R m n p) (i₀ : Fin m) (α : R)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    scaleHorizontal A i₀ α i j k = if i = i₀ then α * A i j k else A i j k := by rfl

/-- Scale the `j₀`-th vertical page (fixed second index `j₀`) of `A` by `α`. -/
def scaleLateral [Mul R] (A : TubalTensor.Tensor3 R m n p) (j₀ : Fin n) (α : R) :
    TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ if j = j₀ then α * A i j k else A i j k

/-- Definitional expansion of `scaleLateral`. -/
theorem scaleLateral_def [Mul R] (A : TubalTensor.Tensor3 R m n p) (j₀ : Fin n) (α : R) :
    scaleLateral A j₀ α = fun i j k ↦ if j = j₀ then α * A i j k else A i j k := by rfl

@[simp]
theorem scaleLateral_apply [Mul R] (A : TubalTensor.Tensor3 R m n p) (j₀ : Fin n) (α : R)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    scaleLateral A j₀ α i j k = if j = j₀ then α * A i j k else A i j k := by rfl

/-- Scale the `k₀`-th vertical layer / frontal slice (fixed third index `k₀`) of `A` by `α`. -/
def scaleFrontal [Mul R] (A : TubalTensor.Tensor3 R m n p) (k₀ : Fin p) (α : R) :
    TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ if k = k₀ then α * A i j k else A i j k

/-- Definitional expansion of `scaleFrontal`. -/
theorem scaleFrontal_def [Mul R] (A : TubalTensor.Tensor3 R m n p) (k₀ : Fin p) (α : R) :
    scaleFrontal A k₀ α = fun i j k ↦ if k = k₀ then α * A i j k else A i j k := by rfl

@[simp]
theorem scaleFrontal_apply [Mul R] (A : TubalTensor.Tensor3 R m n p) (k₀ : Fin p) (α : R)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    scaleFrontal A k₀ α i j k = if k = k₀ then α * A i j k else A i j k := by rfl

/-- Permute the horizontal layers (first index) of `A` by `π : Equiv.Perm (Fin m)`. -/
def permuteHorizontal (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin m)) :
    TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ A (π i) j k

/-- Definitional expansion of `permuteHorizontal`. -/
theorem permuteHorizontal_def (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin m)) :
    permuteHorizontal A π = fun i j k ↦ A (π i) j k := by rfl

@[simp]
theorem permuteHorizontal_apply (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin m))
    (i : Fin m) (j : Fin n) (k : Fin p) :
    permuteHorizontal A π i j k = A (π i) j k := by rfl

/-- Permute the vertical pages (second index) of `A` by `π : Equiv.Perm (Fin n)`. -/
def permuteLateral (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin n)) :
    TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ A i (π j) k

/-- Definitional expansion of `permuteLateral`. -/
theorem permuteLateral_def (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin n)) :
    permuteLateral A π = fun i j k ↦ A i (π j) k := by rfl

@[simp]
theorem permuteLateral_apply (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin n))
    (i : Fin m) (j : Fin n) (k : Fin p) :
    permuteLateral A π i j k = A i (π j) k := by rfl

/-- Permute the vertical layers / frontal slices (third index) of `A` by
`π : Equiv.Perm (Fin p)`. -/
def permuteFrontal (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin p)) :
    TubalTensor.Tensor3 R m n p :=
  fun i j k ↦ A i j (π k)

/-- Definitional expansion of `permuteFrontal`. -/
theorem permuteFrontal_def (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin p)) :
    permuteFrontal A π = fun i j k ↦ A i j (π k) := by rfl

@[simp]
theorem permuteFrontal_apply (A : TubalTensor.Tensor3 R m n p) (π : Equiv.Perm (Fin p))
    (i : Fin m) (j : Fin n) (k : Fin p) :
    permuteFrontal A π i j k = A i j (π k) := by rfl

/-- Interchange horizontal layers `i₁` and `i₂` of `A`. -/
def swapHorizontal (A : TubalTensor.Tensor3 R m n p) (i₁ i₂ : Fin m) :
    TubalTensor.Tensor3 R m n p :=
  permuteHorizontal A (Equiv.swap i₁ i₂)

/-- Definitional expansion of `swapHorizontal`. -/
theorem swapHorizontal_def (A : TubalTensor.Tensor3 R m n p) (i₁ i₂ : Fin m) :
    swapHorizontal A i₁ i₂ = permuteHorizontal A (Equiv.swap i₁ i₂) := by rfl

@[simp]
theorem swapHorizontal_apply (A : TubalTensor.Tensor3 R m n p) (i₁ i₂ : Fin m)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    swapHorizontal A i₁ i₂ i j k = A (Equiv.swap i₁ i₂ i) j k := by rfl

/-- Interchange vertical pages `j₁` and `j₂` of `A`. -/
def swapLateral (A : TubalTensor.Tensor3 R m n p) (j₁ j₂ : Fin n) :
    TubalTensor.Tensor3 R m n p :=
  permuteLateral A (Equiv.swap j₁ j₂)

/-- Definitional expansion of `swapLateral`. -/
theorem swapLateral_def (A : TubalTensor.Tensor3 R m n p) (j₁ j₂ : Fin n) :
    swapLateral A j₁ j₂ = permuteLateral A (Equiv.swap j₁ j₂) := by rfl

@[simp]
theorem swapLateral_apply (A : TubalTensor.Tensor3 R m n p) (j₁ j₂ : Fin n)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    swapLateral A j₁ j₂ i j k = A i (Equiv.swap j₁ j₂ j) k := by rfl

/-- Interchange vertical layers / frontal slices `k₁` and `k₂` of `A`. -/
def swapFrontal (A : TubalTensor.Tensor3 R m n p) (k₁ k₂ : Fin p) :
    TubalTensor.Tensor3 R m n p :=
  permuteFrontal A (Equiv.swap k₁ k₂)

/-- Definitional expansion of `swapFrontal`. -/
theorem swapFrontal_def (A : TubalTensor.Tensor3 R m n p) (k₁ k₂ : Fin p) :
    swapFrontal A k₁ k₂ = permuteFrontal A (Equiv.swap k₁ k₂) := by rfl

@[simp]
theorem swapFrontal_apply (A : TubalTensor.Tensor3 R m n p) (k₁ k₂ : Fin p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    swapFrontal A k₁ k₂ i j k = A i j (Equiv.swap k₁ k₂ k) := by rfl

/-- The $n \times n \times n$ minor of an $(n + 1) \times (n + 1) \times (n + 1)$ cubic matrix
obtained by deleting horizontal layer `i₀`, vertical page `j₀`, and vertical layer `k₀`. -/
def minor3D (A : TubalTensor.Tensor3 R (n + 1) (n + 1) (n + 1))
    (i₀ j₀ k₀ : Fin (n + 1)) : TubalTensor.Tensor3 R n n n :=
  fun i j k ↦ A (i₀.succAbove i) (j₀.succAbove j) (k₀.succAbove k)

/-- Definitional expansion of `minor3D`. -/
theorem minor3D_def (A : TubalTensor.Tensor3 R (n + 1) (n + 1) (n + 1))
    (i₀ j₀ k₀ : Fin (n + 1)) :
    minor3D A i₀ j₀ k₀ = fun i j k ↦ A (i₀.succAbove i) (j₀.succAbove j) (k₀.succAbove k) := by
  rfl

@[simp]
theorem minor3D_apply (A : TubalTensor.Tensor3 R (n + 1) (n + 1) (n + 1))
    (i₀ j₀ k₀ : Fin (n + 1)) (i j k : Fin n) :
    minor3D A i₀ j₀ k₀ i j k = A (i₀.succAbove i) (j₀.succAbove j) (k₀.succAbove k) := by rfl

end SliceOps

/-! ### 4. First-Layer Cofactor Expansion and Order-0/1/2/3 Identifications -/

section SmallOrders

variable {R : Type*} [CommRing R]

/-- The determinant of the empty $0 \times 0 \times 0$ cubic matrix equals `1`. -/
@[simp]
theorem cubicDet_zero_eq (A : TubalTensor.Tensor3 R 0 0 0) : cubicDet A = 1 := by
  simp [cubicDet_def]

/-- The determinant of a $1 \times 1 \times 1$ cubic matrix equals its sole entry `A 0 0 0`. -/
@[simp]
theorem cubicDet_one_eq (A : TubalTensor.Tensor3 R 1 1 1) : cubicDet A = A 0 0 0 := by
  simp [cubicDet_def]

/-- Cofactor expansion of `cubicDet` along the first horizontal layer (`i = 0`) for any order
`n + 2`. -/
theorem cubicDet_succ_succ_zero {n : ℕ}
    (A : TubalTensor.Tensor3 R (n + 2) (n + 2) (n + 2)) :
    cubicDet A = ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
      (-1 : R) ^ (j.val + k.val) * A 0 j k * cubicDet (minor3D A 0 j k) := by
  rw [cubicDet_eq_sum_mul]
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := n)).symm]
  simp_rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := n)).symm]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cubicDet_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm,
    Fin.prod_univ_succ, Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
    minor3D_apply, Fin.succAbove_zero, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    pow_add]
  ring

/-- Cofactor expansion of `cubicDet` along the first horizontal layer (`i = 0`) for any positive
order `n + 1`. -/
theorem cubicDet_succ_zero {n : ℕ}
    (A : TubalTensor.Tensor3 R (n + 1) (n + 1) (n + 1)) :
    cubicDet A = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      (-1 : R) ^ (j.val + k.val) * A 0 j k * cubicDet (minor3D A 0 j k) := by
  cases n with
  | zero =>
    simp [cubicDet_one_eq, cubicDet_zero_eq]
  | succ m =>
    exact cubicDet_succ_succ_zero A

/-- The permutation-expansion determinant of a $2 \times 2 \times 2$ cubic matrix coincides with
the explicit 4-term formula `detOrder2`. -/
theorem cubicDet_two_eq (A : TubalTensor.Tensor3 R 2 2 2) :
    cubicDet A = detOrder2 A := by
  rw [cubicDet_succ_zero (n := 1), detOrder2_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, cubicDet_one_eq, minor3D_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_succAbove_zero, Fin.val_zero, Fin.val_succ]
  ring

/-- The permutation-expansion determinant of a $3 \times 3 \times 3$ cubic matrix coincides with
the explicit 36-term formula `detOrder3`. -/
theorem cubicDet_three_eq (A : TubalTensor.Tensor3 R 3 3 3) :
    cubicDet A = detOrder3 A := by
  rw [cubicDet_succ_zero (n := 2), detOrder3_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, cubicDet_two_eq, detOrder2_def,
    minor3D_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succ_succAbove_zero, Fin.succ_succAbove_one, Fin.val_zero, Fin.val_succ]
  ring

end SmallOrders

end Papers.arxiv_2306_13336
