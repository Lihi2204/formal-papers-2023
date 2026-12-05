module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2310_10969.HodgeTheory
public import Papers.arxiv_2310_10969.SequenceLaplacian

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectrum and Eigenspaces of the Independent Vertices Sequence Hodge Laplacian

Formalization of Section 4.2 and Section 3 (`\label{bigThm}`, Example at lines 506–523, and the
trivial cohomology Corollary at lines 527–536) of `arXiv:2310.10969`.

## Main declarations

- `Papers.arxiv_2310_10969.cochainTensor`: the shifted cochain tensor product
  `C^k(X) × C^l(X) → C^{k+l+1}(X)` on the full sequence complex (Section 4.2).
- `Papers.arxiv_2310_10969.eigBasisZero`, `Papers.arxiv_2310_10969.eigBasisVec`,
  `Papers.arxiv_2310_10969.eigBasis`: the basis `{f^{a,w}(η)}_{η ∈ X_n}` of `C^n(X)`
  (`def:eig basis` and Basis Lemma at Section 4.2).
- `Papers.arxiv_2310_10969.hodgeLaplacian_indSeq_eigBasisVec`: eigenvector identity
  `L_n (f(η)) = (n + 2 - #{i | η_i = a}) • f(η)`.
- `Papers.arxiv_2310_10969.eigenspace_hodgeLaplacian_indSeq`,
  `Papers.arxiv_2310_10969.finrank_eigenspace_hodgeLaplacian_indSeq`,
  `Papers.arxiv_2310_10969.count_posSpectrum_hodgeLaplacian_indSeq`,
  `Papers.arxiv_2310_10969.posSpectrum_hodgeLaplacian_indSeq`: complete spectral and eigenspace
  characterization of `L_n` (`bigThm`, both abridged and full forms).
- `Papers.arxiv_2310_10969.eigenspace_one_hodgeLaplacian_indSeq`,
  `Papers.arxiv_2310_10969.eigenspace_two_hodgeLaplacian_indSeq`: explicit descriptions of the
  eigenspaces `E(1, L_n)` and `E(2, L_n)` (Example, Section 3).
- `Papers.arxiv_2310_10969.subsingleton_cohomology_fullSeq`: triviality `H^n(X) = {0}` for all
  `n ≥ -1` (Corollary, Section 3).

## Source correspondence

- `main.tex` (`arXiv:2310.10969`):
  - Section 4.2 (L837–841): `cochainTensor`, `cochainTensor_apply`.
  - Section 4.2 (`\label{def:eig basis}`, L848–867): `eigBasisZero`, `eigBasisVec`,
    `eigBasisVec_apply`, `eigBasisVec_succ`.
  - Section 4.2 (Basis Lemma, L1108–1166): `span_eigBasisVec_eq_top`,
    `linearIndependent_eigBasisVec`, `eigBasis`.
  - Section 3 (`\label{bigThm}`, L496–503) and Section 4.2 (full `\label{bigThm}`, L1171–2321):
    `hodgeLaplacian_indSeq_eigBasisVec`, `eigenspace_hodgeLaplacian_indSeq`,
    `finrank_eigenspace_hodgeLaplacian_indSeq`, `count_posSpectrum_hodgeLaplacian_indSeq`,
    `posSpectrum_hodgeLaplacian_indSeq`.
  - Section 3 (Example, L506–523): `eigenspace_one_hodgeLaplacian_indSeq`,
    `eigenspace_two_hodgeLaplacian_indSeq`.
  - Section 3 (Corollary, L527–536): `subsingleton_cohomology_fullSeq`.

## Formalization Notes

None in the main theorem, example, or cohomology corollary of this module; see
`README.md#formalization-notes`. (The minor 1-based vs. 0-based indexing slip in the display
at L865 is standardly interpreted via the paper's 0-based convention at L869, L1158, and L1182.)
-/

universe u

namespace Papers.arxiv_2310_10969

public section

/-! ### 1. Cochain tensor product on full sequence complexes (Section 4.2) -/

section CochainTensor

variable {V : Type u} [Fintype V]

/-- Left restriction of a `(k + l + 1)`-cell `σ` to its first `k + 1` vertices `σ|_{[0:k]}`. -/
def restrictLeft (k l : ℕ) (σ : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) :
    (fullSeqCellComplex V).CellAt (k : ℤ) :=
  (fullSeqCellEquiv V k).symm fun i : Fin (k + 1) ↦
    fullSeqCellEquiv V (k + l + 1) σ ⟨i.1, by omega⟩

/-- Right restriction of a `(k + l + 1)`-cell `σ` to its last `l + 1` vertices
`σ|_{[k+1:k+l+1]}`. -/
def restrictRight (k l : ℕ) (σ : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) :
    (fullSeqCellComplex V).CellAt (l : ℤ) :=
  (fullSeqCellEquiv V l).symm fun j : Fin (l + 1) ↦
    fullSeqCellEquiv V (k + l + 1) σ ⟨k + 1 + j.1, by omega⟩

@[simp]
theorem fullSeqCellEquiv_restrictLeft (k l : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) (i : Fin (k + 1)) :
    fullSeqCellEquiv V k (restrictLeft k l σ) i =
      fullSeqCellEquiv V (k + l + 1) σ ⟨i.1, by omega⟩ := by
  simp [restrictLeft]

@[simp]
theorem fullSeqCellEquiv_restrictRight (k l : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) (j : Fin (l + 1)) :
    fullSeqCellEquiv V l (restrictRight k l σ) j =
      fullSeqCellEquiv V (k + l + 1) σ ⟨k + 1 + j.1, by omega⟩ := by
  simp [restrictRight]

/-- Concatenation of a `k`-cell and an `l`-cell into a `(k + l + 1)`-cell. -/
def concatCell (k l : ℕ) (σ : (fullSeqCellComplex V).CellAt (k : ℤ))
    (τ : (fullSeqCellComplex V).CellAt (l : ℤ)) :
    (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ) :=
  (fullSeqCellEquiv V (k + l + 1)).symm fun i : Fin (k + l + 1 + 1) ↦
    if h : i.1 < k + 1 then
      fullSeqCellEquiv V k σ ⟨i.1, h⟩
    else
      fullSeqCellEquiv V l τ ⟨i.1 - (k + 1), by omega⟩

@[simp]
theorem restrictLeft_concatCell (k l : ℕ) (σ : (fullSeqCellComplex V).CellAt (k : ℤ))
    (τ : (fullSeqCellComplex V).CellAt (l : ℤ)) :
    restrictLeft k l (concatCell k l σ τ) = σ := by
  apply (fullSeqCellEquiv V k).injective
  funext i
  simp only [fullSeqCellEquiv_restrictLeft, concatCell, Equiv.apply_symm_apply]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

@[simp]
theorem restrictRight_concatCell (k l : ℕ) (σ : (fullSeqCellComplex V).CellAt (k : ℤ))
    (τ : (fullSeqCellComplex V).CellAt (l : ℤ)) :
    restrictRight k l (concatCell k l σ τ) = τ := by
  apply (fullSeqCellEquiv V l).injective
  funext j
  simp only [fullSeqCellEquiv_restrictRight, concatCell, Equiv.apply_symm_apply]
  split_ifs with h
  · omega
  · have hj : (⟨k + 1 + j.1 - (k + 1), by omega⟩ : Fin (l + 1)) = j := Fin.ext (by dsimp; omega)
    rw [hj]

@[simp]
theorem concatCell_restrict (k l : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) :
    concatCell k l (restrictLeft k l σ) (restrictRight k l σ) = σ := by
  apply (fullSeqCellEquiv V (k + l + 1)).injective
  funext i
  simp only [concatCell, Equiv.apply_symm_apply]
  split_ifs with h
  · simp
  · simp only [fullSeqCellEquiv_restrictRight]
    have hi : (⟨k + 1 + (i.1 - (k + 1)), by omega⟩ : Fin (k + l + 1 + 1)) = i :=
      Fin.ext (by dsimp; omega)
    rw [hi]

/-- Tensor product `(u ⊗ v)(σ) = u(σ|_{[0:k]}) · v(σ|_{[k+1:k+l+1]})` on cochains of the full
sequence complex (`C^k(X) × C^l(X) → C^{k+l+1}(X)`, Section 4.2). -/
noncomputable def cochainTensor (w : PositiveCellWeight (fullSeqCellComplex V)) (k l : ℕ)
    (u : WeightedCochain (fullSeqCellComplex V) w (k : ℤ))
    (v : WeightedCochain (fullSeqCellComplex V) w (l : ℤ)) :
    WeightedCochain (fullSeqCellComplex V) w ((k + l + 1 : ℕ) : ℤ) :=
  (WeightedCochain.toFunLinearEquiv (fullSeqCellComplex V) w ((k + l + 1 : ℕ) : ℤ)).symm fun σ ↦
    u (restrictLeft k l σ) * v (restrictRight k l σ)

theorem cochainTensor_apply (w : PositiveCellWeight (fullSeqCellComplex V)) (k l : ℕ)
    (u : WeightedCochain (fullSeqCellComplex V) w (k : ℤ))
    (v : WeightedCochain (fullSeqCellComplex V) w (l : ℤ))
    (σ : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) :
    cochainTensor w k l u v σ = u (restrictLeft k l σ) * v (restrictRight k l σ) := by
  simp [cochainTensor]

theorem cochainTensor_add_left (w : PositiveCellWeight (fullSeqCellComplex V)) (k l : ℕ)
    (u₁ u₂ : WeightedCochain (fullSeqCellComplex V) w (k : ℤ))
    (v : WeightedCochain (fullSeqCellComplex V) w (l : ℤ)) :
    cochainTensor w k l (u₁ + u₂) v = cochainTensor w k l u₁ v + cochainTensor w k l u₂ v := by
  ext σ
  rw [WeightedCochain.add_apply, cochainTensor_apply, cochainTensor_apply, cochainTensor_apply,
    WeightedCochain.add_apply, add_mul]

theorem cochainTensor_add_right (w : PositiveCellWeight (fullSeqCellComplex V)) (k l : ℕ)
    (u : WeightedCochain (fullSeqCellComplex V) w (k : ℤ))
    (v₁ v₂ : WeightedCochain (fullSeqCellComplex V) w (l : ℤ)) :
    cochainTensor w k l u (v₁ + v₂) = cochainTensor w k l u v₁ + cochainTensor w k l u v₂ := by
  ext σ
  rw [WeightedCochain.add_apply, cochainTensor_apply, cochainTensor_apply, cochainTensor_apply,
    WeightedCochain.add_apply, mul_add]

theorem cochainTensor_smul_left (w : PositiveCellWeight (fullSeqCellComplex V)) (k l : ℕ)
    (c : ℝ) (u : WeightedCochain (fullSeqCellComplex V) w (k : ℤ))
    (v : WeightedCochain (fullSeqCellComplex V) w (l : ℤ)) :
    cochainTensor w k l (c • u) v = c • cochainTensor w k l u v := by
  ext σ
  rw [WeightedCochain.smul_apply, cochainTensor_apply, cochainTensor_apply,
    WeightedCochain.smul_apply, mul_assoc]

theorem cochainTensor_smul_right (w : PositiveCellWeight (fullSeqCellComplex V)) (k l : ℕ)
    (c : ℝ) (u : WeightedCochain (fullSeqCellComplex V) w (k : ℤ))
    (v : WeightedCochain (fullSeqCellComplex V) w (l : ℤ)) :
    cochainTensor w k l u (c • v) = c • cochainTensor w k l u v := by
  ext σ
  rw [WeightedCochain.smul_apply, cochainTensor_apply, cochainTensor_apply,
    WeightedCochain.smul_apply, mul_left_comm]

theorem cochainTensor_basisVec (w : PositiveCellWeight (fullSeqCellComplex V))
    (k l : ℕ) (σ : (fullSeqCellComplex V).CellAt (k : ℤ))
    (τ : (fullSeqCellComplex V).CellAt (l : ℤ)) :
    cochainTensor w k l (WeightedCochain.basisVec (w := w) σ)
      (WeightedCochain.basisVec (w := w) τ) =
      WeightedCochain.basisVec (w := w) (concatCell k l σ τ) := by
  classical
  ext η
  rw [cochainTensor_apply, WeightedCochain.basisVec_apply, WeightedCochain.basisVec_apply,
    WeightedCochain.basisVec_apply]
  by_cases hη : concatCell k l σ τ = η
  · subst hη; simp
  · have hnot : ¬ (σ = restrictLeft k l η ∧ τ = restrictRight k l η) := by
      rintro ⟨rfl, rfl⟩; exact hη (concatCell_restrict k l η)
    by_cases h1 : σ = restrictLeft k l η
    · have h2 : τ ≠ restrictRight k l η := fun h2 ↦ hnot ⟨h1, h2⟩
      simp [hη, h2]
    · simp [hη, h1]

end CochainTensor

/-! ### 2. The eigenbasis `{f^{a,w}(η)}` and Basis Lemma (`def:eig basis`, Section 4.2) -/

section Eigenbasis

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Scalar `0`-cochain evaluation `(f_0^{a,w}(x))(y)` (`def:eig basis`, Section 4.2): equals `1` if
`x = a`, `w(x)` if `y = a ≠ x`, `-w(a)` if `y = x ≠ a`, and `0` otherwise. -/
def eigBasisZeroVal (w : PositiveSeqWeight V) (a x y : V) : ℝ :=
  if x = a then 1
  else if y = a then w.vertexWeight x
  else if y = x then -w.vertexWeight a
  else 0

theorem eigBasisZeroVal_def (w : PositiveSeqWeight V) (a x y : V) :
    eigBasisZeroVal w a x y =
      (if x = a then 1
       else if y = a then w.vertexWeight x
       else if y = x then -w.vertexWeight a
       else 0) := by rfl

/-- The indicator-algebra formula from `def:eig basis`:
`f_0(x)(y) = 1_a(x) + (1 - 1_a(x)) (w(x) 1_a(y) - w(a) 1_x(y))`. -/
theorem eigBasisZeroVal_eq_indicator (w : PositiveSeqWeight V) (a x y : V) :
    eigBasisZeroVal w a x y =
      (if x = a then (1 : ℝ) else 0) +
        (1 - if x = a then (1 : ℝ) else 0) *
          (w.vertexWeight x * (if y = a then (1 : ℝ) else 0) -
            w.vertexWeight a * (if y = x then (1 : ℝ) else 0)) := by
  rw [eigBasisZeroVal_def]
  by_cases hxa : x = a
  · simp [hxa]
  · by_cases hya : y = a
    · subst hya
      have hyx : y ≠ x := Ne.symm hxa
      simp [hxa, hyx]
    · by_cases hyx : y = x <;> simp [hxa, hya, hyx]

@[simp]
theorem eigBasisZeroVal_self_left (w : PositiveSeqWeight V) (a y : V) :
    eigBasisZeroVal w a a y = 1 := by
  simp [eigBasisZeroVal_def]

theorem eigBasisZeroVal_ne_apply_base (w : PositiveSeqWeight V) {a x : V} (hx : x ≠ a) :
    eigBasisZeroVal w a x a = w.vertexWeight x := by
  simp [eigBasisZeroVal_def, hx]

theorem eigBasisZeroVal_ne_apply_self (w : PositiveSeqWeight V) {a x : V} (hx : x ≠ a) :
    eigBasisZeroVal w a x x = -w.vertexWeight a := by
  simp [eigBasisZeroVal_def, hx]

theorem eigBasisZeroVal_ne_apply_other (w : PositiveSeqWeight V) {a x y : V}
    (hx : x ≠ a) (hya : y ≠ a) (hyx : y ≠ x) :
    eigBasisZeroVal w a x y = 0 := by
  simp [eigBasisZeroVal_def, hx, hya, hyx]

/-- Key weighted-sum identity on `f_0(x)` used throughout the proof of Theorem `bigThm`:
`∑_{y : V} w(y) f_0(x)(y)` equals `1` if `x = a` and `0` if `x ≠ a`. -/
theorem sum_vertexWeight_mul_eigBasisZeroVal (w : PositiveSeqWeight V) (a x : V) :
    ∑ y : V, w.vertexWeight y * eigBasisZeroVal w a x y = if x = a then 1 else 0 := by
  by_cases hxa : x = a
  · subst hxa
    simp only [eigBasisZeroVal_self_left, mul_one, ↓reduceIte, w.sum_eq_one]
  · simp only [hxa, ↓reduceIte]
    have hsupp : ∀ y ∈ (Finset.univ : Finset V), y ∉ ({a, x} : Finset V) →
        w.vertexWeight y * eigBasisZeroVal w a x y = 0 := fun y _ hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [eigBasisZeroVal_ne_apply_other w hxa hy.1 hy.2, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, x} : Finset V)) hsupp,
      Finset.sum_pair (Ne.symm hxa), eigBasisZeroVal_ne_apply_base w hxa,
      eigBasisZeroVal_ne_apply_self w hxa]
    ring

/-- The `0`-cochain `f_0^{a,w}(x) ∈ C^0(X)` (`def:eig basis`, Section 4.2). -/
noncomputable def eigBasisZero (w : PositiveSeqWeight V) (a x : V) :
    WeightedCochain (fullSeqCellComplex V) w.toCellWeight (0 : ℤ) :=
  (WeightedCochain.toFunLinearEquiv (fullSeqCellComplex V) w.toCellWeight 0).symm fun τ ↦
    eigBasisZeroVal w a x (fullSeqCellEquiv V 0 τ 0)

@[simp]
theorem eigBasisZero_apply (w : PositiveSeqWeight V) (a x : V)
    (τ : (fullSeqCellComplex V).CellAt (0 : ℤ)) :
    eigBasisZero w a x τ = eigBasisZeroVal w a x (fullSeqCellEquiv V 0 τ 0) := by
  simp [eigBasisZero]

/-- Canonical singleton `0`-cell `(x) ∈ X_0` for a vertex `x : V`. -/
def vertexCell (x : V) : (fullSeqCellComplex V).CellAt (0 : ℤ) :=
  (fullSeqCellEquiv V 0).symm fun _ ↦ x

omit [DecidableEq V] in
theorem fullSeqCellEquiv_vertexCell (x : V) (i : Fin 1) :
    fullSeqCellEquiv V 0 (vertexCell x) i = x := by
  simp [vertexCell]

omit [DecidableEq V] in
theorem vertexCell_injective : Function.Injective (vertexCell (V := V)) := fun x y h ↦ by
  have := congrArg (fun c ↦ fullSeqCellEquiv V 0 c 0) h
  simpa only [fullSeqCellEquiv_vertexCell] using this

omit [DecidableEq V] in
theorem vertexCell_fullSeqCellEquiv (τ : (fullSeqCellComplex V).CellAt (0 : ℤ)) :
    vertexCell (fullSeqCellEquiv V 0 τ 0) = τ := by
  apply (fullSeqCellEquiv V 0).injective
  funext i
  rw [Fin.eq_zero i, fullSeqCellEquiv_vertexCell]

/-- Equivalence between `V` and `0`-cells of `fullSeqCellComplex V`. -/
def vertexCellEquiv : V ≃ (fullSeqCellComplex V).CellAt (0 : ℤ) where
  toFun := vertexCell
  invFun τ := fullSeqCellEquiv V 0 τ 0
  left_inv x := fullSeqCellEquiv_vertexCell x 0
  right_inv := vertexCell_fullSeqCellEquiv

/-- Basis expansion of `f_0(a)`: `f_0(a) = ∑_{x : V} e_{(x)}`. -/
theorem eigBasisZero_base_eq_sum (w : PositiveSeqWeight V) (a : V) :
    eigBasisZero w a a =
      ∑ x : V, WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell x) := by
  ext τ
  rw [eigBasisZero_apply, eigBasisZeroVal_self_left, WeightedCochain.sum_apply,
    Finset.sum_eq_single (fullSeqCellEquiv V 0 τ 0)]
  · rw [vertexCell_fullSeqCellEquiv, WeightedCochain.basisVec_apply_self]
  · intro x _ hx
    have hne : vertexCell x ≠ τ := fun h ↦ hx (by
      have := congrArg (fun c ↦ fullSeqCellEquiv V 0 c 0) h
      simpa only [fullSeqCellEquiv_vertexCell] using this)
    rw [WeightedCochain.basisVec_apply_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Basis expansion of `f_0(x)` for `x ≠ a`: `f_0(x) = w(x) e_{(a)} - w(a) e_{(x)}`. -/
theorem eigBasisZero_ne_eq_sub (w : PositiveSeqWeight V) {a x : V} (hx : x ≠ a) :
    eigBasisZero w a x =
      w.vertexWeight x • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) -
        w.vertexWeight a • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell x) := by
  ext τ
  rw [eigBasisZero_apply, WeightedCochain.sub_apply, WeightedCochain.smul_apply,
    WeightedCochain.smul_apply]
  set y := fullSeqCellEquiv V 0 τ 0
  have hτ : τ = vertexCell y := (vertexCell_fullSeqCellEquiv τ).symm
  rw [hτ]
  by_cases hya : y = a
  · subst hya
    rw [eigBasisZeroVal_ne_apply_base w hx, WeightedCochain.basisVec_apply_self,
      WeightedCochain.basisVec_apply_of_ne (vertexCell_injective.ne hx)]
    ring
  · by_cases hyx : y = x
    · subst hyx
      rw [eigBasisZeroVal_ne_apply_self w hx,
        WeightedCochain.basisVec_apply_of_ne (vertexCell_injective.ne (Ne.symm hx)),
        WeightedCochain.basisVec_apply_self]
      ring
    · rw [eigBasisZeroVal_ne_apply_other w hx hya hyx,
        WeightedCochain.basisVec_apply_of_ne (vertexCell_injective.ne (Ne.symm hya)),
        WeightedCochain.basisVec_apply_of_ne (vertexCell_injective.ne (Ne.symm hyx))]
      ring

/-- The `n`-cochain `f^{a,w}(η) = f_0(η_0) ⊗ ⋯ ⊗ f_0(η_n) ∈ C^n(X)` (`def:eig basis`,
Section 4.2), evaluated pointwise as `∏_{i : Fin (n + 1)} f_0(η_i)(τ_i)`. -/
noncomputable def eigBasisVec (w : PositiveSeqWeight V) (a : V) (n : ℕ)
    (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    WeightedCochain (fullSeqCellComplex V) w.toCellWeight (n : ℤ) :=
  (WeightedCochain.toFunLinearEquiv (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).symm fun τ ↦
    ∏ i : Fin (n + 1), eigBasisZeroVal w a (fullSeqCellEquiv V n η i) (fullSeqCellEquiv V n τ i)

@[simp]
theorem eigBasisVec_apply (w : PositiveSeqWeight V) (a : V) (n : ℕ)
    (η τ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    eigBasisVec w a n η τ =
      ∏ i : Fin (n + 1),
        eigBasisZeroVal w a (fullSeqCellEquiv V n η i) (fullSeqCellEquiv V n τ i) := by
  simp [eigBasisVec]

/-- At degree `n = 0`, `f((x)) = f_0(x)`. -/
theorem eigBasisVec_zero (w : PositiveSeqWeight V) (a x : V) :
    eigBasisVec w a 0 (vertexCell x) = eigBasisZero w a x := by
  ext τ
  rw [eigBasisVec_apply, Fin.prod_univ_one, fullSeqCellEquiv_vertexCell, eigBasisZero_apply]

/-- Tensor-product factorization `f(η) = f(η|_{[0:k]}) ⊗ f(η|_{[k+1:k+l+1]})` (`def:eig basis`). -/
theorem eigBasisVec_eq_cochainTensor (w : PositiveSeqWeight V) (a : V) (k l : ℕ)
    (η : (fullSeqCellComplex V).CellAt ((k + l + 1 : ℕ) : ℤ)) :
    eigBasisVec w a (k + l + 1) η =
      cochainTensor w.toCellWeight k l
        (eigBasisVec w a k (restrictLeft k l η))
        (eigBasisVec w a l (restrictRight k l η)) := by
  ext τ
  rw [cochainTensor_apply, eigBasisVec_apply, eigBasisVec_apply, eigBasisVec_apply]
  simp_rw [fullSeqCellEquiv_restrictLeft, fullSeqCellEquiv_restrictRight]
  let e : Fin (k + 1) ⊕ Fin (l + 1) ≃ Fin (k + l + 1 + 1) :=
    (finSumFinEquiv (m := k + 1) (n := l + 1)).trans (finCongr (by omega))
  rw [← Fintype.prod_equiv e (fun s : Fin (k + 1) ⊕ Fin (l + 1) ↦
      eigBasisZeroVal w a (fullSeqCellEquiv V (k + l + 1) η (e s))
        (fullSeqCellEquiv V (k + l + 1) τ (e s)))
      (fun i : Fin (k + l + 1 + 1) ↦
      eigBasisZeroVal w a (fullSeqCellEquiv V (k + l + 1) η i)
        (fullSeqCellEquiv V (k + l + 1) τ i)) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  have hL : ∀ i : Fin (k + 1), e (Sum.inl i) = ⟨i.1, by omega⟩ := fun i ↦ by
    ext; simp [e, finSumFinEquiv_apply_left]
  have hR : ∀ j : Fin (l + 1), e (Sum.inr j) = ⟨k + 1 + j.1, by omega⟩ := fun j ↦ by
    ext; simp [e, finSumFinEquiv_apply_right]
  simp_rw [hL, hR]

/-- Head-tail tensor factorization `f(concat(x, η')) = f_0(x) ⊗ f(η')`. -/
theorem eigBasisVec_concat_zero (w : PositiveSeqWeight V) (a : V) (n : ℕ)
    (x : V) (η' : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    eigBasisVec w a (0 + n + 1) (concatCell 0 n (vertexCell x) η') =
      cochainTensor w.toCellWeight 0 n (eigBasisZero w a x) (eigBasisVec w a n η') := by
  rw [eigBasisVec_eq_cochainTensor, restrictLeft_concatCell, restrictRight_concatCell,
    eigBasisVec_zero]

private lemma basisVec_mem_span_eigBasisZero (w : PositiveSeqWeight V) (a y : V) :
    WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell y) ∈
      Submodule.span ℝ (Set.range (eigBasisZero w a)) := by
  have hwa : w.vertexWeight a ≠ 0 := ne_of_gt (w.pos a)
  have hcomb :
      eigBasisZero w a a +
        ∑ x ∈ Finset.univ.erase a, (w.vertexWeight a)⁻¹ • eigBasisZero w a x =
      (w.vertexWeight a)⁻¹ •
        WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) := by
    rw [eigBasisZero_base_eq_sum]
    have hterm : ∀ x ∈ Finset.univ.erase a,
        (w.vertexWeight a)⁻¹ • eigBasisZero w a x =
          ((w.vertexWeight a)⁻¹ * w.vertexWeight x) •
            WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) -
          WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell x) := fun x hx ↦ by
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [eigBasisZero_ne_eq_sub w hxa, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hwa,
        one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
    have hsum_er : ∑ x ∈ Finset.univ.erase a, w.vertexWeight x = 1 - w.vertexWeight a := by
      have h := Finset.add_sum_erase Finset.univ w.vertexWeight (Finset.mem_univ a)
      rw [w.sum_eq_one] at h; linarith
    rw [hsum_er, ← Finset.add_sum_erase Finset.univ
      (fun x ↦ WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell x)) (Finset.mem_univ a)]
    have hcoeff : (1 : ℝ) + (w.vertexWeight a)⁻¹ * (1 - w.vertexWeight a) =
        (w.vertexWeight a)⁻¹ := by
      field_simp; ring
    have hcancel :
        WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) +
          ∑ x ∈ Finset.univ.erase a,
            WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell x) +
          (((w.vertexWeight a)⁻¹ * (1 - w.vertexWeight a)) •
            WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) -
          ∑ x ∈ Finset.univ.erase a,
            WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell x)) =
        (1 + (w.vertexWeight a)⁻¹ * (1 - w.vertexWeight a)) •
          WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) := by
      rw [add_smul, one_smul]; abel
    rw [hcancel, hcoeff]
  have hmem_comb :
      (w.vertexWeight a)⁻¹ • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) ∈
        Submodule.span ℝ (Set.range (eigBasisZero w a)) := by
    rw [← hcomb]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨a, rfl⟩)
      (Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
  have ha_mem :
      WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) ∈
        Submodule.span ℝ (Set.range (eigBasisZero w a)) := by
    have hsm := Submodule.smul_mem _ (w.vertexWeight a) hmem_comb
    rwa [smul_smul, mul_inv_cancel₀ hwa, one_smul] at hsm
  by_cases hya : y = a
  · subst hya; exact ha_mem
  · have hy_eq :
        WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell y) =
          -(w.vertexWeight a)⁻¹ •
            (eigBasisZero w a y -
              w.vertexWeight y •
                WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a)) := by
      rw [eigBasisZero_ne_eq_sub w hya]
      have hsub :
          w.vertexWeight y • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) -
            w.vertexWeight a • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell y) -
            w.vertexWeight y • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell a) =
          -(w.vertexWeight a • WeightedCochain.basisVec (w := w.toCellWeight) (vertexCell y)) := by
        abel
      rw [hsub, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hwa, one_smul]
    rw [hy_eq]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span ⟨y, rfl⟩) (Submodule.smul_mem _ _ ha_mem))

/-- Basis Lemma (Section 4.2, L1108–1166): the cochains `{f^{a,w}(η)}_{η ∈ X_n}` span `C^n(X)`. -/
theorem span_eigBasisVec_eq_top (w : PositiveSeqWeight V) (a : V) (n : ℕ) :
    Submodule.span ℝ (Set.range (eigBasisVec w a n)) = ⊤ := by
  induction n with
  | zero =>
    rw [eq_top_iff]
    intro f _
    rw [WeightedCochain.eq_sum_smul_basisVec f]
    refine Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ ?_
    have hrange : Set.range (eigBasisZero w a) = Set.range (eigBasisVec w a 0) := by
      ext g
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨vertexCell x, eigBasisVec_zero w a x⟩
      · rintro ⟨η, rfl⟩
        refine ⟨fullSeqCellEquiv V 0 η 0, ?_⟩
        rw [← eigBasisVec_zero, vertexCell_fullSeqCellEquiv]
    rw [← hrange, ← vertexCell_fullSeqCellEquiv τ]
    exact basisVec_mem_span_eigBasisZero w a (fullSeqCellEquiv V 0 τ 0)
  | succ k ih =>
    have hsucc : 0 + k + 1 = k + 1 := by omega
    rw [← hsucc, eq_top_iff]
    intro f _
    rw [WeightedCochain.eq_sum_smul_basisVec f]
    refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
    have hmem_head :
        WeightedCochain.basisVec (w := w.toCellWeight) (restrictLeft 0 k σ) ∈
          Submodule.span ℝ (Set.range (eigBasisZero w a)) := by
      rw [← vertexCell_fullSeqCellEquiv (restrictLeft 0 k σ)]
      exact basisVec_mem_span_eigBasisZero w a _
    have hmem_tail :
        WeightedCochain.basisVec (w := w.toCellWeight) (restrictRight 0 k σ) ∈
          Submodule.span ℝ (Set.range (eigBasisVec w a k)) := by
      rw [ih]; trivial
    have htensor_mem : ∀ u, u ∈ Submodule.span ℝ (Set.range (eigBasisZero w a)) →
        ∀ v, v ∈ Submodule.span ℝ (Set.range (eigBasisVec w a k)) →
        cochainTensor w.toCellWeight 0 k u v ∈
          Submodule.span ℝ (Set.range (eigBasisVec w a (0 + k + 1))) := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, rfl⟩ v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨η', rfl⟩
          rw [← eigBasisVec_concat_zero]
          exact Submodule.subset_span ⟨concatCell 0 k (vertexCell x) η', rfl⟩
        · have h0 : cochainTensor w.toCellWeight 0 k (eigBasisZero w a x) 0 = 0 := by
            ext τ
            rw [cochainTensor_apply, WeightedCochain.zero_apply, WeightedCochain.zero_apply,
              mul_zero]
          rw [h0]; exact Submodule.zero_mem _
        · intro v₁ v₂ _ _ ih₁ ih₂
          rw [cochainTensor_add_right]; exact Submodule.add_mem _ ih₁ ih₂
        · intro c v₁ _ ih₁
          rw [cochainTensor_smul_right]; exact Submodule.smul_mem _ _ ih₁
      · intro v _
        have h0 : cochainTensor w.toCellWeight 0 k 0 v = 0 := by
          ext τ
          rw [cochainTensor_apply, WeightedCochain.zero_apply, WeightedCochain.zero_apply,
            zero_mul]
        rw [h0]; exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ ih₁ ih₂ v hv
        rw [cochainTensor_add_left]; exact Submodule.add_mem _ (ih₁ v hv) (ih₂ v hv)
      · intro c u₁ _ ih₁ v hv
        rw [cochainTensor_smul_left]; exact Submodule.smul_mem _ _ (ih₁ v hv)
    have hσ_eq : WeightedCochain.basisVec (w := w.toCellWeight) σ =
        cochainTensor w.toCellWeight 0 k
          (WeightedCochain.basisVec (w := w.toCellWeight) (restrictLeft 0 k σ))
          (WeightedCochain.basisVec (w := w.toCellWeight) (restrictRight 0 k σ)) := by
      rw [cochainTensor_basisVec, concatCell_restrict]
    rw [hσ_eq]
    exact htensor_mem _ hmem_head _ hmem_tail

/-- Basis Lemma (Section 4.2, L1108–1166): the cochains `{f^{a,w}(η)}_{η ∈ X_n}` are linearly
independent in `C^n(X)`. -/
theorem linearIndependent_eigBasisVec (w : PositiveSeqWeight V) (a : V) (n : ℕ) :
    LinearIndependent ℝ (eigBasisVec w a n) := by
  let e := WeightedCochain.cochainBasis (fullSeqCellComplex V) w.toCellWeight (n : ℤ)
  let Φ : WeightedCochain (fullSeqCellComplex V) w.toCellWeight (n : ℤ) →ₗ[ℝ]
      WeightedCochain (fullSeqCellComplex V) w.toCellWeight (n : ℤ) :=
    e.constr ℝ (eigBasisVec w a n)
  have hΦ : ∀ η, Φ (e η) = eigBasisVec w a n η := fun η ↦ e.constr_basis ℝ (eigBasisVec w a n) η
  have hrange : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff, ← span_eigBasisVec_eq_top w a n, Submodule.span_le]
    rintro _ ⟨η, rfl⟩
    exact ⟨e η, hΦ η⟩
  have hinj : Function.Injective Φ :=
    LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hrange)
  have hli : LinearIndependent ℝ (Φ ∘ e) :=
    e.linearIndependent.map' Φ (LinearMap.ker_eq_bot.mpr hinj)
  have hfun : (Φ ∘ e) = eigBasisVec w a n := funext hΦ
  rwa [hfun] at hli

/-- Basis Lemma (Section 4.2, L1108–1166): the family `{f^{a,w}(η)}_{η ∈ X_n}` forms a basis for
`C^n(X)` for every `n : ℕ`. -/
noncomputable def eigBasis (w : PositiveSeqWeight V) (a : V) (n : ℕ) :
    Module.Basis ((fullSeqCellComplex V).CellAt (n : ℤ)) ℝ
      (WeightedCochain (fullSeqCellComplex V) w.toCellWeight (n : ℤ)) :=
  Module.Basis.mk (linearIndependent_eigBasisVec w a n)
    (by rw [span_eigBasisVec_eq_top])

@[simp]
theorem eigBasis_apply (w : PositiveSeqWeight V) (a : V) (n : ℕ)
    (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    eigBasis w a n η = eigBasisVec w a n η := by
  simp [eigBasis]

end Eigenbasis

/-! ### 3. Main Theorem (`bigThm`), Example, and Trivial Cohomology Corollary -/

section MainSpectrumTheorem

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Number `# {a ∈ η}` of positions in the `n`-sequence `η` equal to the fixed vertex `a`. -/
def countVertex (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ fullSeqCellEquiv V n η i = a).card

theorem countVertex_def (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    countVertex n a η =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ fullSeqCellEquiv V n η i = a).card := by rfl

theorem countVertex_le (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    countVertex n a η ≤ n + 1 := by
  rw [countVertex_def]
  simpa using Finset.card_le_univ
    (Finset.univ.filter fun i : Fin (n + 1) ↦ fullSeqCellEquiv V n η i = a)

/-- The eigenvalue `λ(η) = n + 2 - #{a ∈ η}` associated to `f^{a,w}(η)` in Theorem `bigThm`. -/
def eigValOfCell (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) : ℕ :=
  n + 2 - countVertex n a η

theorem eigValOfCell_def (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    eigValOfCell n a η = n + 2 - countVertex n a η := by rfl

theorem one_le_eigValOfCell (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    1 ≤ eigValOfCell n a η := by
  have := countVertex_le n a η; rw [eigValOfCell_def]; omega

theorem eigValOfCell_le (n : ℕ) (a : V) (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    eigValOfCell n a η ≤ n + 2 := by
  rw [eigValOfCell_def]; omega

/-- Core eigenvector computation (Section 4.2, L2168–2312): every basis cochain `f^{a,w}(η)` is an
eigenvector of `L_n` with integer eigenvalue `n + 2 - #{a ∈ η}`. -/
theorem hodgeLaplacian_indSeq_eigBasisVec (w : PositiveSeqWeight V) (a : V) (n : ℕ)
    (η : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ) (eigBasisVec w a n η) =
      ((eigValOfCell n a η : ℕ) : ℝ) • eigBasisVec w a n η := by
  ext τ
  rw [hodgeLaplacian_indSeq_apply_sum_all, WeightedCochain.smul_apply]
  have hinner : ∀ i : Fin (n + 1),
      ∑ y : V, w.vertexWeight y * eigBasisVec w a n η (swapCellNat τ i y) =
        (if fullSeqCellEquiv V n η i = a then (1 : ℝ) else 0) * eigBasisVec w a n η τ :=
    fun i ↦ by
    have hswap : ∀ y : V,
        eigBasisVec w a n η (swapCellNat τ i y) =
          eigBasisZeroVal w a (fullSeqCellEquiv V n η i) y *
            ∏ s ∈ Finset.univ.erase i,
              eigBasisZeroVal w a (fullSeqCellEquiv V n η s) (fullSeqCellEquiv V n τ s) :=
      fun y ↦ by
      rw [eigBasisVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        fullSeqCellEquiv_swapCellNat, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    simp_rw [hswap, ← mul_assoc, ← Finset.sum_mul, sum_vertexWeight_mul_eigBasisZeroVal]
    by_cases hηi : fullSeqCellEquiv V n η i = a
    · simp only [hηi, ↓reduceIte, one_mul]
      rw [eigBasisVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hηi,
        eigBasisZeroVal_self_left, one_mul]
    · simp [hηi]
  simp_rw [hinner, ← Finset.sum_mul]
  have hcount :
      (∑ i : Fin (n + 1), if fullSeqCellEquiv V n η i = a then (1 : ℝ) else 0) =
        (countVertex n a η : ℝ) := by
    rw [countVertex_def, Finset.sum_boole]
  rw [hcount, ← sub_mul]
  congr 1
  have hle : countVertex n a η ≤ n + 2 := le_trans (countVertex_le n a η) (by omega)
  rw [eigValOfCell_def, Nat.cast_sub hle]
  push_cast
  ring

private lemma eigenspace_eq_span_of_basis_eigenvalues
    {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (T : E →ₗ[ℝ] E) (ev : ι → ℝ)
    (heig : ∀ i, T (b i) = ev i • b i) (μ : ℝ) :
    Module.End.eigenspace T μ = Submodule.span ℝ (b '' {i : ι | ev i = μ}) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  apply le_antisymm
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have hv_exp := (b.sum_repr v).symm
    have hcoeff : ∀ i : ι, ev i * b.repr v i = μ * b.repr v i := fun i ↦ by
      have hTv : T v = ∑ j : ι, (b.repr v j * ev j) • b j := by
        conv_lhs => rw [hv_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, heig j, smul_smul]
      have hμv : μ • v = ∑ j : ι, (μ * b.repr v j) • b j := by
        conv_lhs => rw [hv_exp]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      have hsub : ∑ j : ι, (b.repr v j * ev j - μ * b.repr v j) • b j = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (hTv.symm.trans (hv.trans hμv))
      have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsub i
      linarith
    rw [hv_exp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : ev i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hzero : b.repr v i = 0 := by
        have h1 : (ev i - μ) * b.repr v i = 0 := by linarith [hcoeff i]
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hi)
      rw [hzero, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, heig i, hi]

/-- Theorem `bigThm` (full eigenspace characterization, Section 4.2, L1171–1185): for any real
`μ`, `E(μ, L_n) = span { f^{a,w}(η) | η ∈ X_n, ((n + 2 - #{a ∈ η} : ℕ) : ℝ) = μ }`. -/
theorem eigenspace_hodgeLaplacian_indSeq_real (w : PositiveSeqWeight V) (a : V) (n : ℕ) (μ : ℝ) :
    Module.End.eigenspace
        (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap μ =
      Submodule.span ℝ (eigBasisVec w a n ''
        {η : (fullSeqCellComplex V).CellAt (n : ℤ) | ((eigValOfCell n a η : ℕ) : ℝ) = μ}) := by
  classical
  have h := eigenspace_eq_span_of_basis_eigenvalues (eigBasis w a n)
    (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap
    (fun η ↦ ((eigValOfCell n a η : ℕ) : ℝ))
    (fun η ↦ by
      rw [eigBasis_apply]
      exact hodgeLaplacian_indSeq_eigBasisVec w a n η) μ
  simpa only [eigBasis_apply] using h

/-- Theorem `bigThm` (full eigenspace characterization for integer `1 ≤ lam ≤ n + 2`, Section 4.2):
`E(lam, L_n) = span { f^{a,w}(η) | η ∈ X_n, #{a ∈ η} = n + 2 - lam }`. -/
theorem eigenspace_hodgeLaplacian_indSeq (w : PositiveSeqWeight V) (a : V) (n lam : ℕ)
    (hlo : 1 ≤ lam) (hhi : lam ≤ n + 2) :
    Module.End.eigenspace
        (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap (lam : ℝ) =
      Submodule.span ℝ (eigBasisVec w a n ''
        {η : (fullSeqCellComplex V).CellAt (n : ℤ) | countVertex n a η = n + 2 - lam}) := by
  rw [eigenspace_hodgeLaplacian_indSeq_real w a n (lam : ℝ)]
  congr 2
  ext η
  simp only [Set.mem_ofPred_eq, Nat.cast_inj, eigValOfCell_def]
  have hle := countVertex_le n a η
  omega

/-- Combinatorial count of sequences `η ∈ X_n` having exactly `n + 2 - lam` occurrences of `a`:
`#{η ∈ X_n | #{a ∈ η} = n + 2 - lam} = Nat.choose (n + 1) (lam - 1) * (|V| - 1)^(lam - 1)`. -/
theorem card_filter_countVertex_eq (a : V) (n lam : ℕ) (hlo : 1 ≤ lam) (hhi : lam ≤ n + 2) :
    (Finset.univ.filter fun η : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
        countVertex n a η = n + 2 - lam).card =
      Nat.choose (n + 1) (lam - 1) * (Fintype.card V - 1) ^ (lam - 1) := by
  let k := lam - 1
  have hk_le : k ≤ n + 1 := by omega
  have htarget : n + 2 - lam = (n + 1) - k := by omega
  rw [htarget]
  have hcard_equiv :
      (Finset.univ.filter fun η : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
          countVertex n a η = (n + 1) - k).card =
        (Finset.univ.filter fun g : Fin (n + 1) → V ↦
          (Finset.univ.filter fun i : Fin (n + 1) ↦ g i ≠ a).card = k).card := by
    refine Finset.card_bij (fun η _ ↦ fullSeqCellEquiv V n η) ?_ ?_ ?_
    · intro η hη
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, countVertex_def] at hη ⊢
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i ↦ fullSeqCellEquiv V n η i = a)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      change (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬ fullSeqCellEquiv V n η i = a).card = k
      omega
    · intro _ _ _ _ h; exact (fullSeqCellEquiv V n).injective h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨(fullSeqCellEquiv V n).symm g, ?_, Equiv.apply_symm_apply _ g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, countVertex_def,
        Equiv.apply_symm_apply]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i ↦ g i = a)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      change (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬ g i = a).card = k at hg
      omega
  rw [hcard_equiv]
  let S := Finset.powersetCard k (Finset.univ : Finset (Fin (n + 1)))
  have hfiber :
      (Finset.univ.filter fun g : Fin (n + 1) → V ↦
          (Finset.univ.filter fun i : Fin (n + 1) ↦ g i ≠ a).card = k) =
        S.biUnion (fun I ↦ Finset.univ.filter fun g : Fin (n + 1) → V ↦
          (Finset.univ.filter fun i : Fin (n + 1) ↦ g i ≠ a) = I) := by
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro hg; exact ⟨Finset.univ.filter fun i ↦ g i ≠ a, ⟨Finset.subset_univ _, hg⟩, rfl⟩
    · rintro ⟨I, ⟨_, hIc⟩, hEq⟩; rw [hEq, hIc]
  rw [hfiber, Finset.card_biUnion]
  · have hIcard : ∀ I ∈ S,
        (Finset.univ.filter fun g : Fin (n + 1) → V ↦
            (Finset.univ.filter fun i : Fin (n + 1) ↦ g i ≠ a) = I).card =
          (Fintype.card V - 1) ^ k := fun I hI ↦ by
      have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
      have hcard_sub : Fintype.card {v : V // v ≠ a} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl]
        have h1 : Fintype.card {v : V // v = a} = 1 := Fintype.card_unique
        rw [h1]
      have heq_card :
          (Finset.univ.filter fun g : Fin (n + 1) → V ↦
              (Finset.univ.filter fun i : Fin (n + 1) ↦ g i ≠ a) = I).card =
            Fintype.card (I → {v : V // v ≠ a}) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun g hg ↦ fun i : I ↦ ⟨g i.1, by
            have hEq := (Finset.mem_filter.mp hg).2
            have : i.1 ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ g j ≠ a := hEq.symm ▸ i.2
            exact (Finset.mem_filter.mp this).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hg₁).2
            have h2 := (Finset.mem_filter.mp hg₂).2
            funext i
            by_cases hi : i ∈ I
            · exact congrArg Subtype.val (congrFun hEq ⟨i, hi⟩)
            · have hi1 : g₁ i = a := by
                by_contra hne
                exact hi (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              have hi2 : g₂ i = a := by
                by_contra hne
                exact hi (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [hi1, hi2])
          (fun φ _ ↦ by
            refine ⟨fun i ↦ if hi : i ∈ I then (φ ⟨i, hi⟩).1 else a, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ I
              · simp [hi, (φ ⟨i, hi⟩).2]
              · simp [hi]
            · funext i; ext; simp [i.2])
      rw [heq_card, Fintype.card_fun, hcard_sub, Fintype.card_coe, hIc]
    rw [Finset.sum_congr rfl hIcard, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    exact hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)

omit [DecidableEq V] in
/-- Theorem `bigThm` (eigenspace dimension for `1 ≤ lam ≤ n + 2`, Section 3 & Section 4.2):
`dim E(lam, L_n) = Nat.choose (n + 1) (lam - 1) * (|V| - 1)^(lam - 1)`. -/
theorem finrank_eigenspace_hodgeLaplacian_indSeq (w : PositiveSeqWeight V) (n lam : ℕ)
    (hlo : 1 ≤ lam) (hhi : lam ≤ n + 2) :
    Module.finrank ℝ
        (Module.End.eigenspace
          (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap (lam : ℝ)) =
      Nat.choose (n + 1) (lam - 1) * (Fintype.card V - 1) ^ (lam - 1) := by
  classical
  obtain ⟨a⟩ := w.nonempty
  rw [eigenspace_hodgeLaplacian_indSeq w a n lam hlo hhi]
  let S : Finset ((fullSeqCellComplex V).CellAt (n : ℤ)) :=
    Finset.univ.filter fun η ↦ countVertex n a η = n + 2 - lam
  have hset :
      eigBasisVec w a n ''
          {η : (fullSeqCellComplex V).CellAt (n : ℤ) | countVertex n a η = n + 2 - lam} =
        Set.range (fun η : S ↦ eigBasisVec w a n η.1) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, S, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  rw [hset]
  have hli : LinearIndependent ℝ (fun η : S ↦ eigBasisVec w a n η.1) :=
    (linearIndependent_eigBasisVec w a n).comp (fun η : S ↦ η.1) Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe]
  exact card_filter_countVertex_eq a n lam hlo hhi

omit [DecidableEq V] in
/-- Every eigenvalue of `L_n` on the independent-vertices full sequence complex is an integer
`lam ∈ {1, ..., n + 2}`: for all other `μ : ℝ`, `E(μ, L_n) = ⊥`. -/
theorem eigenspace_hodgeLaplacian_indSeq_eq_bot (w : PositiveSeqWeight V) (n : ℕ) {μ : ℝ}
    (hμ : ∀ lam : ℕ, 1 ≤ lam → lam ≤ n + 2 → μ ≠ (lam : ℝ)) :
    Module.End.eigenspace
      (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap μ = ⊥ := by
  classical
  obtain ⟨a⟩ := w.nonempty
  rw [eigenspace_hodgeLaplacian_indSeq_real w a n μ]
  have hempty : {η : (fullSeqCellComplex V).CellAt (n : ℤ) |
      ((eigValOfCell n a η : ℕ) : ℝ) = μ} = ∅ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hμ (eigValOfCell n a η) (one_le_eigValOfCell n a η) (eigValOfCell_le n a η) h.symm
  rw [hempty, Set.image_empty, Submodule.span_empty]

omit [DecidableEq V] in
/-- Theorem `bigThm` (eigenvalue multiplicity in `posSpectrum (hodgeLaplacian ...)`, Section 3 &
Section 4.2): the multiplicity of `μ : ℝ` in `Spec_*(L_n)` equals
`Nat.choose (n + 1) (lam - 1) * (|V| - 1)^(lam - 1)` when `μ = lam` for `1 ≤ lam ≤ n + 2`, and `0`
otherwise. -/
theorem count_posSpectrum_hodgeLaplacian_indSeq (w : PositiveSeqWeight V) (n : ℕ) (μ : ℝ) :
    Multiset.count μ
        (posSpectrum (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ))) =
      by classical exact
        if h : ∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ n + 2 ∧ μ = (lam : ℝ) then
          Nat.choose (n + 1) (h.choose - 1) * (Fintype.card V - 1) ^ (h.choose - 1)
        else 0 := by
  classical
  rw [count_posSpectrum_eq_finrank_eigenspace
    (isSymmetric_hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ))]
  by_cases hex : ∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ n + 2 ∧ μ = (lam : ℝ)
  · rcases hex with ⟨lam, hlo, hhi, rfl⟩
    have hex' : ∃ l : ℕ, 1 ≤ l ∧ l ≤ n + 2 ∧ (lam : ℝ) = (l : ℝ) := ⟨lam, hlo, hhi, rfl⟩
    have hpos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [hpos, hex', ↓reduceIte, ↓reduceDIte]
    have hlam_eq : hex'.choose = lam := by
      have h := hex'.choose_spec.2.2
      exact_mod_cast h.symm
    rw [hlam_eq]
    exact finrank_eigenspace_hodgeLaplacian_indSeq w n lam hlo hhi
  · simp only [hex, ↓reduceDIte]
    split_ifs with hpos
    · rw [eigenspace_hodgeLaplacian_indSeq_eq_bot w n fun lam hlo hhi hEq ↦
        hex ⟨lam, hlo, hhi, hEq⟩, finrank_bot]
    · rfl

omit [DecidableEq V] in
/-- Theorem `bigThm` (complete multiset spectrum formula, Section 3 & Section 4.2):
`Spec_*(L_n) = ∑_{k=0}^{n+1} replicate (choose (n+1) k * (|V| - 1)^k) ((k + 1 : ℕ) : ℝ)`. -/
theorem posSpectrum_hodgeLaplacian_indSeq (w : PositiveSeqWeight V) (n : ℕ) :
    posSpectrum (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)) =
      ∑ k ∈ Finset.range (n + 2),
        Multiset.replicate (Nat.choose (n + 1) k * (Fintype.card V - 1) ^ k)
          (((k + 1 : ℕ) : ℝ)) := by
  classical
  ext μ
  rw [count_posSpectrum_hodgeLaplacian_indSeq, Multiset.count_sum']
  by_cases hex : ∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ n + 2 ∧ μ = (lam : ℝ)
  · simp only [hex, ↓reduceDIte]
    rcases hex with ⟨lam, hlo, hhi, rfl⟩
    have hex' : ∃ l : ℕ, 1 ≤ l ∧ l ≤ n + 2 ∧ (lam : ℝ) = (l : ℝ) := ⟨lam, hlo, hhi, rfl⟩
    have hlam_eq : hex'.choose = lam := by
      have h := hex'.choose_spec.2.2
      exact_mod_cast h.symm
    rw [hlam_eq]
    have hmem : lam - 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (lam - 1)]
    · have hk1 : lam - 1 + 1 = lam := by omega
      simp [hk1]
    · intro k _ hk
      have hne : ((k + 1 : ℕ) : ℝ) ≠ (lam : ℝ) := fun hEq ↦ by
        have hnat : k + 1 = lam := by exact_mod_cast hEq
        exact hk (by omega)
      rw [Multiset.count_replicate, ite_eq_right_iff]
      intro hEq
      exact absurd hEq hne
    · intro hnot; exact absurd hmem hnot
  · simp only [hex, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : ((k + 1 : ℕ) : ℝ) ≠ μ := fun hEq ↦
      hex ⟨k + 1, by omega, by have := Finset.mem_range.mp hk; omega, hEq.symm⟩
    rw [Multiset.count_replicate, ite_eq_right_iff]
    intro hEq
    exact absurd hEq hne

omit [DecidableEq V] in
/-- Theorem `bigThm` (eigenvalue membership for `|V| ≥ 2`): when `2 ≤ Fintype.card V`, every
integer `lam ∈ {1, ..., n + 2}` occurs with strictly positive multiplicity in `Spec_*(L_n)`. -/
theorem mem_posSpectrum_hodgeLaplacian_indSeq_iff (w : IndSeqWeight V) (n : ℕ) (μ : ℝ) :
    μ ∈ posSpectrum (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)) ↔
      ∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ n + 2 ∧ μ = (lam : ℝ) := by
  classical
  rw [← Multiset.count_pos, count_posSpectrum_hodgeLaplacian_indSeq]
  by_cases hex : ∃ lam : ℕ, 1 ≤ lam ∧ lam ≤ n + 2 ∧ μ = (lam : ℝ)
  · simp only [hex, ↓reduceDIte, iff_true]
    have h2 := w.two_le_card
    have hchoose : 0 < Nat.choose (n + 1) (hex.choose - 1) :=
      Nat.choose_pos (by have := hex.choose_spec.2.1; omega)
    have hpow : 0 < (Fintype.card V - 1) ^ (hex.choose - 1) :=
      pow_pos (by omega) _
    exact mul_pos hchoose hpow
  · simp [hex]

omit [DecidableEq V] in
/-- Example (Section 3, L506–510): the `λ = 1` eigenspace of `L_n` is spanned by the constant-one
cochain `∑_{σ ∈ X_n} e_σ`. -/
theorem eigenspace_one_hodgeLaplacian_indSeq (w : PositiveSeqWeight V) (n : ℕ) :
    Module.End.eigenspace
        (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap (1 : ℝ) =
      Submodule.span ℝ
        {∑ σ : (fullSeqCellComplex V).CellAt (n : ℤ),
          WeightedCochain.basisVec (w := w.toCellWeight) σ} := by
  classical
  obtain ⟨a⟩ := w.nonempty
  have h1 := eigenspace_hodgeLaplacian_indSeq w a n 1 (by omega) (by omega)
  simp only [Nat.cast_one] at h1
  rw [h1]
  let constA : (fullSeqCellComplex V).CellAt (n : ℤ) := (fullSeqCellEquiv V n).symm fun _ ↦ a
  have hset :
      {η : (fullSeqCellComplex V).CellAt (n : ℤ) | countVertex n a η = n + 2 - 1} = {constA} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, countVertex_def]
    constructor
    · intro hcard
      have hall : Finset.univ.filter (fun i : Fin (n + 1) ↦ fullSeqCellEquiv V n η i = a) =
          Finset.univ := Finset.eq_univ_of_card _ (by simp [hcard])
      apply (fullSeqCellEquiv V n).injective
      funext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ fullSeqCellEquiv V n η j = a) := by
        rw [hall]; exact Finset.mem_univ i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [constA, hi]
    · rintro rfl
      have hall : Finset.univ.filter (fun i : Fin (n + 1) ↦ fullSeqCellEquiv V n constA i = a) =
          Finset.univ := by ext i; simp [constA]
      rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
  have hval :
      eigBasisVec w a n constA =
        ∑ σ : (fullSeqCellComplex V).CellAt (n : ℤ),
          WeightedCochain.basisVec (w := w.toCellWeight) σ := by
    ext τ
    rw [eigBasisVec_apply, WeightedCochain.sum_apply, Finset.sum_eq_single τ]
    · simp [constA]
    · intro σ _ hσ; rw [WeightedCochain.basisVec_apply_of_ne hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hset, Set.image_singleton, hval]

private lemma eigBasisVec_single_nonbase (w : PositiveSeqWeight V) (a : V) (n : ℕ)
    (η : (fullSeqCellComplex V).CellAt (n : ℤ)) (i : Fin (n + 1)) (x : V)
    (hx : x ≠ a) (hηi : fullSeqCellEquiv V n η i = x)
    (hother : ∀ s : Fin (n + 1), s ≠ i → fullSeqCellEquiv V n η s = a) :
    eigBasisVec w a n η =
      (∑ σ ∈ Finset.univ.filter (fun σ : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
            fullSeqCellEquiv V n σ i = a),
          w.vertexWeight x • WeightedCochain.basisVec (w := w.toCellWeight) σ) -
      (∑ τ ∈ Finset.univ.filter (fun τ : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
            fullSeqCellEquiv V n τ i = x),
          w.vertexWeight a • WeightedCochain.basisVec (w := w.toCellWeight) τ) := by
  ext τ
  rw [eigBasisVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_eq_one fun s hs ↦ by
      rw [hother s (Finset.mem_erase.mp hs).1, eigBasisZeroVal_self_left],
    mul_one, hηi, WeightedCochain.sub_apply, WeightedCochain.sum_apply, WeightedCochain.sum_apply]
  by_cases hτa : fullSeqCellEquiv V n τ i = a
  · have hτx : fullSeqCellEquiv V n τ i ≠ x := hτa ▸ hx.symm
    have hmemA : τ ∈ Finset.univ.filter (fun σ : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
        fullSeqCellEquiv V n σ i = a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτa⟩
    rw [hτa, eigBasisZeroVal_ne_apply_base w hx,
      Finset.sum_eq_single τ
        (fun σ _ hσ ↦ by simp [WeightedCochain.basisVec_apply_of_ne hσ])
        (fun hnot ↦ absurd hmemA hnot),
      Finset.sum_eq_zero fun σ hσ ↦ by
        have hσx := (Finset.mem_filter.mp hσ).2
        have hne_στ : σ ≠ τ := fun h ↦ hτx (h ▸ hσx)
        simp [WeightedCochain.basisVec_apply_of_ne hne_στ]]
    simp
  · by_cases hτx : fullSeqCellEquiv V n τ i = x
    · have hmemX : τ ∈ Finset.univ.filter (fun σ : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
          fullSeqCellEquiv V n σ i = x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτx⟩
      rw [hτx, eigBasisZeroVal_ne_apply_self w hx,
        Finset.sum_eq_zero fun σ hσ ↦ by
          have hσa := (Finset.mem_filter.mp hσ).2
          have hne_στ : σ ≠ τ := fun h ↦ hτa (h ▸ hσa)
          simp [WeightedCochain.basisVec_apply_of_ne hne_στ],
        Finset.sum_eq_single τ
          (fun σ _ hσ ↦ by simp [WeightedCochain.basisVec_apply_of_ne hσ])
          (fun hnot ↦ absurd hmemX hnot)]
      simp
    · rw [eigBasisZeroVal_ne_apply_other w hx hτa hτx,
        Finset.sum_eq_zero fun σ hσ ↦ by
          have hσa := (Finset.mem_filter.mp hσ).2
          have hne_στ : σ ≠ τ := fun h ↦ hτa (h ▸ hσa)
          simp [WeightedCochain.basisVec_apply_of_ne hne_στ],
        Finset.sum_eq_zero fun σ hσ ↦ by
          have hσx := (Finset.mem_filter.mp hσ).2
          have hne_στ : σ ≠ τ := fun h ↦ hτx (h ▸ hσx)
          simp [WeightedCochain.basisVec_apply_of_ne hne_στ], sub_self]

/-- Example (Section 3, L506–523): for a fixed vertex `a ∈ V`, the `λ = 2` eigenspace of `L_n` is
spanned by `∑_{σ_i = a} w(x) e_σ - ∑_{τ_i = x} w(a) e_τ` over `i ∈ [0:n]` and `x ∈ V \ {a}`. -/
theorem eigenspace_two_hodgeLaplacian_indSeq (w : PositiveSeqWeight V) (a : V) (n : ℕ) :
    Module.End.eigenspace
        (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap (2 : ℝ) =
      Submodule.span ℝ
        {v | ∃ (i : Fin (n + 1)) (x : V), x ≠ a ∧
          v = (∑ σ ∈ Finset.univ.filter (fun σ : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
                  fullSeqCellEquiv V n σ i = a),
                w.vertexWeight x • WeightedCochain.basisVec (w := w.toCellWeight) σ) -
              (∑ τ ∈ Finset.univ.filter (fun τ : (fullSeqCellComplex V).CellAt (n : ℤ) ↦
                  fullSeqCellEquiv V n τ i = x),
                w.vertexWeight a • WeightedCochain.basisVec (w := w.toCellWeight) τ)} := by
  have h2 := eigenspace_hodgeLaplacian_indSeq w a n 2 (by omega) (by omega)
  simp only [Nat.cast_ofNat] at h2
  rw [h2]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨η, hcount, rfl⟩
    have hnot_card :
        (Finset.univ.filter fun i : Fin (n + 1) ↦ fullSeqCellEquiv V n η i ≠ a).card = 1 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i ↦ fullSeqCellEquiv V n η i = a)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      rw [countVertex_def] at hcount
      change (Finset.univ.filter fun i : Fin (n + 1) ↦ ¬ fullSeqCellEquiv V n η i = a).card = 1
      omega
    rcases Finset.card_eq_one.mp hnot_card with ⟨i, hi_eq⟩
    have hne : fullSeqCellEquiv V n η i ≠ a := by
      have : i ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ fullSeqCellEquiv V n η j ≠ a) :=
        hi_eq.symm ▸ Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    have hother : ∀ s : Fin (n + 1), s ≠ i → fullSeqCellEquiv V n η s = a := fun s hs ↦ by
      by_contra hne_s
      have hmem : s ∈ ({i} : Finset (Fin (n + 1))) :=
        hi_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_s⟩
      exact hs (Finset.mem_singleton.mp hmem)
    exact ⟨i, fullSeqCellEquiv V n η i, hne,
      eigBasisVec_single_nonbase w a n η i (fullSeqCellEquiv V n η i) hne rfl hother⟩
  · rintro ⟨i, x, hx, rfl⟩
    let η : (fullSeqCellComplex V).CellAt (n : ℤ) :=
      (fullSeqCellEquiv V n).symm fun j ↦ if j = i then x else a
    refine ⟨η, ?_, ?_⟩
    · rw [countVertex_def]
      have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ fullSeqCellEquiv V n η j = a) =
          Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, η,
          Equiv.apply_symm_apply]
        by_cases hji : j = i
        · simp [hji, hx]
        · simp [hji]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    · exact eigBasisVec_single_nonbase w a n η i x hx (by simp [η])
        fun s hs ↦ by simp [η, hs]

omit [DecidableEq V] in
/-- Corollary (Section 3, L527–536): for any nonempty finite vertex set `V`, the full sequence
complex has trivial cohomology `H^n(X) = {0}` for all `n ≥ -1`. -/
theorem subsingleton_cohomology_fullSeq [Nonempty V] (n : ℤ) (hn : -1 ≤ n) :
    Subsingleton (Cohomology (fullSeqCellComplex V) n) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : PositiveSeqWeight V :=
    { vertexWeight := fun _ ↦ (Fintype.card V : ℝ)⁻¹
      pos := fun _ ↦ inv_pos.mpr hcard_pos
      sum_eq_one := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (ne_of_gt hcard_pos)] }
  rw [subsingleton_cohomology_iff_ker_hodgeLaplacian_eq_bot (fullSeqCellComplex V) w.toCellWeight n]
  by_cases hn1 : n = -1
  · subst hn1
    rw [hodgeLaplacian_indSeq_neg_one w]
    exact LinearMap.ker_id
  · have hnn : 0 ≤ n := by omega
    lift n to ℕ using hnn
    have hker :
        LinearMap.ker
            (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap =
          Module.End.eigenspace
            (hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)).toLinearMap (0 : ℝ) := by
      ext f
      simp
    rw [hker]
    exact eigenspace_hodgeLaplacian_indSeq_eq_bot w n fun lam hlo _ hEq ↦ by
      have hpos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith

/-- Concrete non-vacuity check on `Fin 3` with asymmetric independent vertex weights
`w = (1/2, 1/3, 1/6)`: `L_1` has eigenvalues `{1, 2, 3}` with multiplicities `1, 4, 4`, and
`H^1 = {0}`. -/
theorem nonvacuity_fullSeq_fin3 :
    let w : IndSeqWeight (Fin 3) :=
      { vertexWeight := ![1 / 2, 1 / 3, 1 / 6]
        pos := fun i ↦ by fin_cases i <;> norm_num
        sum_eq_one := by simp [Fin.sum_univ_three]; norm_num
        lt_one := fun i ↦ by fin_cases i <;> norm_num }
    Module.finrank ℝ
        (Module.End.eigenspace
          (hodgeLaplacian (fullSeqCellComplex (Fin 3)) w.toCellWeight (1 : ℤ)).toLinearMap
            (1 : ℝ)) = 1 ∧
    Module.finrank ℝ
        (Module.End.eigenspace
          (hodgeLaplacian (fullSeqCellComplex (Fin 3)) w.toCellWeight (1 : ℤ)).toLinearMap
            (2 : ℝ)) = 4 ∧
    Module.finrank ℝ
        (Module.End.eigenspace
          (hodgeLaplacian (fullSeqCellComplex (Fin 3)) w.toCellWeight (1 : ℤ)).toLinearMap
            (3 : ℝ)) = 4 ∧
    Subsingleton (Cohomology (fullSeqCellComplex (Fin 3)) 1) := by
  intro w
  refine ⟨?_, ?_, ?_, subsingleton_cohomology_fullSeq 1 (by omega)⟩
  · have h := finrank_eigenspace_hodgeLaplacian_indSeq w.toPositiveSeqWeight 1 1
      (by omega) (by omega)
    rw [show ((1 : ℕ) : ℤ) = (1 : ℤ) from rfl, Nat.cast_one] at h
    norm_num at h
    exact h
  · have h := finrank_eigenspace_hodgeLaplacian_indSeq w.toPositiveSeqWeight 1 2
      (by omega) (by omega)
    push_cast at h
    norm_num at h
    exact h
  · have h := finrank_eigenspace_hodgeLaplacian_indSeq w.toPositiveSeqWeight 1 3
      (by omega) (by omega)
    push_cast at h
    norm_num at h
    exact h

end MainSpectrumTheorem

end

end Papers.arxiv_2310_10969
