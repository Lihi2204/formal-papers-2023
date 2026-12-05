module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Order.Hom.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.LinearAlgebra.FreeModule.PID

import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Simplicial Complexes, Ordered Homology, and Multiparameter Filtrations

This module formalizes Section 2 (`\label{sect:prelim}`, lines 160–275) of Fritz Grimpen and
Anastasios Stefanou, *Cofiltrations of spanning trees in multiparameter persistent homology*
(`arXiv:2312.00235v1`, <https://arxiv.org/abs/2312.00235v1>).

## Main declarations

- **Ordered simplicial chains, boundaries, cycles, and homology**:
  - `Papers.arxiv_2312_00235.SimplicialChain`,
    `Papers.arxiv_2312_00235.Simplex.vertexEmbedding`,
    `Papers.arxiv_2312_00235.Simplex.face`,
    `Papers.arxiv_2312_00235.simplicialBoundaryCell`,
    `Papers.arxiv_2312_00235.simplicialBoundary`,
    `Papers.arxiv_2312_00235.simplicialBoundary_comp_simplicialBoundary`: oriented simplicial
    `n`-chains on `PreAbstractSimplicialComplex V`, alternating boundary maps, and
    `∂_n ∘ ∂_{n+1} = 0`.
  - `Papers.arxiv_2312_00235.cycleSubmodule`, `Papers.arxiv_2312_00235.boundarySubmodule`,
    `Papers.arxiv_2312_00235.free_cycleSubmodule`,
    `Papers.arxiv_2312_00235.free_boundarySubmodule`,
    `Papers.arxiv_2312_00235.SimplicialHomologyMod`: `n`-cycles `Z_n(X; k)`, `n`-boundaries
    `B_n(X; k)`, freeness over principal ideal domains, and `n`-th simplicial homology
    `H_n(X; k) = Z_n(X; k) / B_n(X; k)`.
  - `Papers.arxiv_2312_00235.simplexEquivRealizationCell`,
    `Papers.arxiv_2312_00235.simplicialHomologyEquiv`: canonical bridge to
    `TauCeti.OrderedSimplicialChain` and `AbstractSimplicialComplex.SimplicialHomology`.
- **Subcomplex inclusions and simplicial maps**:
  - `Papers.arxiv_2312_00235.subcomplexChainIncl`,
    `Papers.arxiv_2312_00235.subcomplexChainSubmodule`,
    `Papers.arxiv_2312_00235.subcomplexCycleIncl`,
    `Papers.arxiv_2312_00235.subcomplexBoundaryIncl`,
    `Papers.arxiv_2312_00235.subcomplexHomologyMap`,
    `Papers.arxiv_2312_00235.simplicialChainMap`,
    `Papers.arxiv_2312_00235.simplicialHomologyMap`,
    `Papers.arxiv_2312_00235.simplicialChainMapOfOrdered`: functorial chain, cycle, and
    homology maps for arbitrary simplicial maps and for order- and dimension-preserving maps.
- **Ordered simplicial complexes and persistence modules of filtrations**:
  - `Papers.arxiv_2312_00235.IsFaceMonotoneOrder`,
    `Papers.arxiv_2312_00235.IsSimplicialWellOrder`,
    `Papers.arxiv_2312_00235.isSimplicialWellOrder_of_finite`,
    `Papers.arxiv_2312_00235.vertexLinearOrderOfSimplexOrder`,
    `Papers.arxiv_2312_00235.IsOrderPreservingSimplicialMap`: face-monotone simplex orders
    and order-preserving simplicial maps.
  - `Papers.arxiv_2312_00235.SimplicialFiltration`,
    `Papers.arxiv_2312_00235.chainPersistenceModule`,
    `Papers.arxiv_2312_00235.cyclePersistenceModule`,
    `Papers.arxiv_2312_00235.persistentHomologyModule`: `Q`-indexed filtrations and their
    chain, cycle, and persistent homology functors `Q ⥤ ModuleCat.{u} k`.

## Source correspondence

* `arXiv:2312.00235v1` (`stp.tex`, Section 2 `\label{sect:prelim}`,
  lines 160–275):
  - Definition 2.1 (lines 165–175): represented by Mathlib `PartialOrder`, `LinearOrder`, and
    `WellFounded`.
  - Definition 2.2 & Remark 2.3 (lines 179–196): represented by
    `PreAbstractSimplicialComplex V`, `PreAbstractSimplicialComplex.Simplex`,
    `PreAbstractSimplicialComplex.skeleton`, and `PreAbstractSimplicialComplex.SimplicialMap`.
  - Definition 2.4 (`\label{defn:simp-hom}`, lines 205–220) & Remark 2.5 (lines 222–227):
    `SimplicialChain`, `simplicialBoundary`, `cycleSubmodule`, `boundarySubmodule`,
    `free_cycleSubmodule`, `free_boundarySubmodule`, `SimplicialHomologyMod`,
    `simplicialChainMap`, `simplicialHomologyMap`, `simplicialHomologyMap_id`,
    `simplicialHomologyMap_comp`, `simplicialChainMapOfOrdered`.
  - Section 2.2 & Remark 2.6 (lines 229–246): `IsFaceMonotoneOrder`, `IsSimplicialWellOrder`,
    `IsOrderPreservingSimplicialMap`.
  - Definition 2.7 (lines 252–275): `SimplicialFiltration`, `chainPersistenceModule`,
    `cyclePersistenceModule`, `persistentHomologyModule`, `cycleToPersistentHomology`,
    `epi_cycleToPersistentHomology`.

## Formalization Notes

None (note: Definition 2.4 line 213 prints `(-1)^n` as a typographical slip for the standard
alternating sign `(-1)^i` in `simplicialBoundaryCell`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Finsupp PreAbstractSimplicialComplex

universe v u

section OrientedSimplicialChains

variable {V : Type u} [LinearOrder V]

/-- The increasing vertex enumeration `Fin (n + 1) ↪o V` of an `n`-simplex `σ : X.Simplex n`. -/
@[expose] def Simplex.vertexEmbedding {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex n) : Fin (n + 1) ↪o V :=
  σ.1.orderEmbOfFin σ.2.2

/-- Every enumerated vertex belongs to the simplex `σ`. -/
@[simp]
lemma Simplex.vertexEmbedding_mem {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex n) (j : Fin (n + 1)) : Simplex.vertexEmbedding σ j ∈ σ.1 :=
  Finset.orderEmbOfFin_mem σ.1 σ.2.2 j

/-- The image of `Simplex.vertexEmbedding σ` equals `σ.1`. -/
@[simp]
lemma Simplex.image_vertexEmbedding {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex n) : Finset.univ.image (Simplex.vertexEmbedding σ) = σ.1 :=
  Finset.image_orderEmbOfFin_univ σ.1 σ.2.2

/-- The codimension-one face obtained by deleting the `j`-th vertex in increasing order. -/
@[expose] def Simplex.face {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex (n + 1)) (j : Fin (n + 2)) : X.Simplex n := by
  let τ := σ.1.erase (Simplex.vertexEmbedding σ j)
  have hcard : τ.card = n + 1 := by
    dsimp [τ]
    rw [Finset.card_erase_of_mem (Simplex.vertexEmbedding_mem σ j), σ.2.2]
    omega
  refine ⟨τ, ⟨X.isRelLowerSet_faces.mem_of_le σ.2.1 (Finset.erase_subset _ _) ?_, hcard⟩⟩
  exact Finset.card_pos.mp (hcard.trans_gt (Nat.zero_lt_succ n))

/-- Underlying vertex set of `Simplex.face σ j`. -/
@[simp]
lemma Simplex.face_val {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex (n + 1)) (j : Fin (n + 2)) :
    (Simplex.face σ j).1 = σ.1.erase (Simplex.vertexEmbedding σ j) :=
  rfl

/-- Deleting distinct enumerated vertices yields distinct faces. -/
lemma Simplex.face_injective {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex (n + 1)) : Function.Injective (Simplex.face σ) := by
  intro i j hij
  have herase : σ.1.erase (Simplex.vertexEmbedding σ i) =
      σ.1.erase (Simplex.vertexEmbedding σ j) :=
    congrArg Subtype.val hij
  exact (Simplex.vertexEmbedding σ).injective
    ((Finset.erase_inj σ.1 (Simplex.vertexEmbedding_mem σ i)).mp herase)

/-- The increasing enumeration of `Simplex.face σ j` skips index `j`. -/
lemma Simplex.vertexEmbedding_face {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex (n + 1)) (j : Fin (n + 2)) :
    ⇑(Simplex.vertexEmbedding (Simplex.face σ j)) =
      (Simplex.vertexEmbedding σ) ∘ j.succAbove := by
  symm
  apply Finset.orderEmbOfFin_unique (Simplex.face σ j).2.2
  · intro i
    rw [Simplex.face_val, Finset.mem_erase]
    exact ⟨fun h ↦ j.succAbove_ne i ((Simplex.vertexEmbedding σ).injective h),
      Simplex.vertexEmbedding_mem σ (j.succAbove i)⟩
  · exact (Simplex.vertexEmbedding σ).strictMono.comp (Fin.strictMono_succAbove j)

/-- Semisimplicial face identity for `Simplex.face`. -/
lemma Simplex.face_face {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex (n + 2)) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    Simplex.face (Simplex.face σ i) j =
      Simplex.face (Simplex.face σ (i.succAbove j)) (j.predAbove i) := by
  apply Subtype.ext
  rw [Simplex.face_val, Simplex.face_val, Simplex.face_val, Simplex.face_val,
    congrFun (Simplex.vertexEmbedding_face σ i) j,
    congrFun (Simplex.vertexEmbedding_face σ (i.succAbove j)) (j.predAbove i)]
  simp only [Function.comp_apply, Fin.succAbove_succAbove_predAbove]
  exact Finset.erase_right_comm

/-- Free `k`-module `C_n(X; k)` of ordered simplicial `n`-chains of `X`. -/
abbrev SimplicialChain (X : PreAbstractSimplicialComplex V) (k : Type v) [Semiring k]
    (n : ℕ) : Type (max u v) :=
  X.Simplex n →₀ k

/-- Boundary `n`-chain of a single `(n + 1)`-simplex `σ`. -/
@[expose] def simplicialBoundaryCell {X : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {n : ℕ} (σ : X.Simplex (n + 1)) : SimplicialChain X k n :=
  ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • single (Simplex.face σ j) 1

/-- Definitional unfolding of `simplicialBoundaryCell`. -/
lemma simplicialBoundaryCell_def {X : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {n : ℕ} (σ : X.Simplex (n + 1)) :
    simplicialBoundaryCell k σ =
      ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • single (Simplex.face σ j) 1 :=
  rfl

/-- Coefficient of a codimension-one face in `simplicialBoundaryCell`. -/
@[simp]
lemma simplicialBoundaryCell_apply_face {X : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {n : ℕ} (σ : X.Simplex (n + 1)) (j : Fin (n + 2)) :
    simplicialBoundaryCell k σ (Simplex.face σ j) = (-1 : k) ^ (j : ℕ) := by
  classical
  rw [simplicialBoundaryCell, finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : Simplex.face σ i ≠ Simplex.face σ j := fun h ↦ hij (Simplex.face_injective σ h)
    simp [hne]
  · simp

/-- Any `n`-simplex not contained in `σ` has coefficient `0` in `simplicialBoundaryCell k σ`. -/
lemma simplicialBoundaryCell_apply_eq_zero_of_not_subset {X : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {n : ℕ} (σ : X.Simplex (n + 1)) (τ : X.Simplex n)
    (h : ¬ τ.1 ⊆ σ.1) : simplicialBoundaryCell k σ τ = 0 := by
  classical
  rw [simplicialBoundaryCell, finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hne : Simplex.face σ j ≠ τ := by
    intro hj
    apply h
    rw [← hj, Simplex.face_val]
    exact Finset.erase_subset _ _
  simp [hne]

/-- A face `τ : X.Simplex n` is a deleted-vertex face of `σ : X.Simplex (n + 1)` iff `τ.1 ⊆ σ.1`. -/
lemma exists_face_eq_iff_subset {X : PreAbstractSimplicialComplex V} {n : ℕ}
    (σ : X.Simplex (n + 1)) (τ : X.Simplex n) :
    (∃ j : Fin (n + 2), Simplex.face σ j = τ) ↔ τ.1 ⊆ σ.1 := by
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.erase_subset _ _
  · intro hτσ
    have hss : τ.1 ⊂ σ.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, fun heq ↦ by
      have hc := congrArg Finset.card heq
      simp only [τ.2.2, σ.2.2] at hc
      omega⟩
    obtain ⟨a, ha, hsa⟩ := Finset.ssubset_iff_exists_subset_erase.mp hss
    have ha' : a ∈ Finset.univ.image (Simplex.vertexEmbedding σ) := by simpa using ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha'
    refine ⟨j, Subtype.ext ?_⟩
    exact (Finset.eq_of_subset_of_card_le hsa (by
      simp only [τ.2.2, Finset.card_erase_of_mem (Simplex.vertexEmbedding_mem σ j), σ.2.2]
      omega)).symm

/-- The ordered simplicial boundary map `∂_n : C_{n+1}(X; k) →ₗ[k] C_n(X; k)`. -/
@[expose] def simplicialBoundary (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    (n : ℕ) : SimplicialChain X k (n + 1) →ₗ[k] SimplicialChain X k n :=
  linearCombination k (simplicialBoundaryCell k)

/-- Definitional unfolding of `simplicialBoundary`. -/
lemma simplicialBoundary_def (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    simplicialBoundary X k n = linearCombination k (simplicialBoundaryCell k) :=
  rfl

/-- Evaluation of `simplicialBoundary` on a basis simplex `single σ a`. -/
@[simp]
lemma simplicialBoundary_single {X : PreAbstractSimplicialComplex V} (k : Type v) [Ring k]
    {n : ℕ} (σ : X.Simplex (n + 1)) (a : k) :
    simplicialBoundary X k n (single σ a) =
      ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • single (Simplex.face σ j) a := by
  have hc : ∀ j : ℕ, a * (-1 : k) ^ j = (-1) ^ j * a := fun j ↦
    ((Commute.neg_one_right a).pow_right j).eq
  simp only [simplicialBoundary, linearCombination_single, simplicialBoundaryCell,
    Finset.smul_sum, smul_single, smul_eq_mul, mul_one, hc]

/-- Composition of consecutive simplicial boundary maps vanishes: `∂_n ∘ ∂_{n+1} = 0`. -/
@[simp]
theorem simplicialBoundary_comp_simplicialBoundary (X : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) :
    (simplicialBoundary X k n).comp (simplicialBoundary X k (n + 1)) = 0 := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.zero_apply,
    simplicialBoundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ single (Simplex.face (Simplex.face σ i) j) (1 : k)) fun i j hij ↦ by
        exact congrArg (fun d ↦ single d (1 : k))
          (by simpa [Fin.succAbove_castSucc_of_le i j hij,
              Fin.predAbove_castSucc_of_le j i hij] using
            (Simplex.face_face σ i.castSucc j).symm)
  simp_rw [← Int.cast_smul_eq_zsmul k] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

/-- Explicit boundary formula for a `1`-simplex `e : X.Simplex 1` with vertices
`Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1`. -/
lemma simplicialBoundary_zero_single {X : PreAbstractSimplicialComplex V} (k : Type v) [Ring k]
    (e : X.Simplex 1) (a : k) :
    simplicialBoundary X k 0 (single e a) =
      single (Simplex.face e 0) a - single (Simplex.face e 1) a := by
  rw [simplicialBoundary_single, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The `0`-simplex `Simplex.face e 0` of an edge `e` has vertex set
`{Simplex.vertexEmbedding e 1}`. -/
lemma Simplex.face_zero_one_val {X : PreAbstractSimplicialComplex V} (e : X.Simplex 1) :
    (Simplex.face e 0).1 = {Simplex.vertexEmbedding e 1} := by
  ext x
  rw [Simplex.face_val, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hx⟩
    have hx' : x ∈ Finset.univ.image (Simplex.vertexEmbedding e) := by simpa using hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'
    fin_cases j
    · exact (hne rfl).elim
    · rfl
  · rintro rfl
    exact ⟨(Simplex.vertexEmbedding e).injective.ne (by decide), Simplex.vertexEmbedding_mem e 1⟩

/-- The `0`-simplex `Simplex.face e 1` of an edge `e` has vertex set
`{Simplex.vertexEmbedding e 0}`. -/
lemma Simplex.face_one_one_val {X : PreAbstractSimplicialComplex V} (e : X.Simplex 1) :
    (Simplex.face e 1).1 = {Simplex.vertexEmbedding e 0} := by
  ext x
  rw [Simplex.face_val, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hx⟩
    have hx' : x ∈ Finset.univ.image (Simplex.vertexEmbedding e) := by simpa using hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'
    fin_cases j
    · rfl
    · exact (hne rfl).elim
  · rintro rfl
    exact ⟨(Simplex.vertexEmbedding e).injective.ne (by decide), Simplex.vertexEmbedding_mem e 0⟩

/-- The `n`-cycle submodule `Z_n(X; k)` of `SimplicialChain X k n` (`C_0(X; k)` for `n = 0`, and
`ker ∂_{n-1}` for `n ≥ 1`). -/
@[expose] def cycleSubmodule (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] :
    (n : ℕ) → Submodule k (SimplicialChain X k n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (simplicialBoundary X k n)

/-- Definitional unfolding of `cycleSubmodule` in degree `0`. -/
lemma cycleSubmodule_zero (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] :
    cycleSubmodule X k 0 = ⊤ :=
  rfl

/-- Definitional unfolding of `cycleSubmodule` in degree `n + 1`. -/
lemma cycleSubmodule_succ (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    cycleSubmodule X k (n + 1) = LinearMap.ker (simplicialBoundary X k n) :=
  rfl

/-- The `n`-boundary submodule `B_n(X; k) = range ∂_n` of `SimplicialChain X k n`. -/
@[expose] def boundarySubmodule (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    (n : ℕ) : Submodule k (SimplicialChain X k n) :=
  LinearMap.range (simplicialBoundary X k n)

/-- Definitional unfolding of `boundarySubmodule`. -/
lemma boundarySubmodule_def (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    boundarySubmodule X k n = LinearMap.range (simplicialBoundary X k n) :=
  rfl

/-- Every `n`-boundary of `X` is an `n`-cycle: `B_n(X; k) ≤ Z_n(X; k)`. -/
theorem boundarySubmodule_le_cycleSubmodule (X : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) :
    boundarySubmodule X k n ≤ cycleSubmodule X k n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rw [boundarySubmodule, cycleSubmodule_succ, LinearMap.range_le_ker_iff]
    exact simplicialBoundary_comp_simplicialBoundary X k m

/-- Over any principal ideal domain `k`, the `n`-cycle submodule `Z_n(X; k)` is a free
`k`-module. -/
theorem free_cycleSubmodule (X : PreAbstractSimplicialComplex V) (k : Type v)
    [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] (n : ℕ) :
    Module.Free k (cycleSubmodule X k n) :=
  Submodule.free_of_isPrincipalIdealRing (cycleSubmodule X k n)

/-- Over any principal ideal domain `k`, the `n`-boundary submodule `B_n(X; k)` is a free
`k`-module. -/
theorem free_boundarySubmodule (X : PreAbstractSimplicialComplex V) (k : Type v)
    [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] (n : ℕ) :
    Module.Free k (boundarySubmodule X k n) :=
  Submodule.free_of_isPrincipalIdealRing (boundarySubmodule X k n)

/-- The `n`-th simplicial homology module `H_n(X; k) = Z_n(X; k) / B_n(X; k)`. -/
abbrev SimplicialHomologyMod (X : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) : Type (max u v) :=
  cycleSubmodule X k n ⧸ (boundarySubmodule X k n).comap (cycleSubmodule X k n).subtype

end OrientedSimplicialChains

section BridgeToAbstractSimplicialComplex

variable {V : Type u}

/-- Canonical equivalence between `K.toPreAbstractSimplicialComplex.Simplex n` and
`K.RealizationCell n` for an `AbstractSimplicialComplex V`. -/
@[expose] def simplexEquivRealizationCell (K : AbstractSimplicialComplex V) (n : ℕ) :
    K.toPreAbstractSimplicialComplex.Simplex n ≃ K.RealizationCell n where
  toFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  invFun c := ⟨c.1.1, ⟨c.1.2, c.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `k`-linear equivalence between `SimplicialChain K.toPreAbstractSimplicialComplex k n`
and `TauCeti.OrderedSimplicialChain K k n`. -/
@[expose] def simplicialChainEquivOrdered (K : AbstractSimplicialComplex V)
    (k : Type v) [Semiring k] (n : ℕ) :
    SimplicialChain K.toPreAbstractSimplicialComplex k n ≃ₗ[k]
      TauCeti.OrderedSimplicialChain K k n :=
  Finsupp.domLCongr (simplexEquivRealizationCell K n)

/-- For `K : AbstractSimplicialComplex V`,
`SimplicialHomologyMod K.toPreAbstractSimplicialComplex k n` is canonically `k`-linearly isomorphic
to `K.SimplicialHomology k n`. -/
def simplicialHomologyEquiv [LinearOrder V] (K : AbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) :
    SimplicialHomologyMod K.toPreAbstractSimplicialComplex k n ≃ₗ[k] K.SimplicialHomology k n := by
  have hbound : ∀ m (σ : K.toPreAbstractSimplicialComplex.Simplex (m + 1)),
      simplicialChainEquivOrdered K k m (simplicialBoundaryCell k σ) =
        TauCeti.OrderedSimplicialChain.boundaryCell k
          (simplexEquivRealizationCell K (m + 1) σ) := by
    intro m σ
    ext d
    let τ : K.toPreAbstractSimplicialComplex.Simplex m := (simplexEquivRealizationCell K m).symm d
    have hd : d = simplexEquivRealizationCell K m τ :=
      ((simplexEquivRealizationCell K m).apply_symm_apply d).symm
    rw [hd]
    change simplicialBoundaryCell k σ τ =
      TauCeti.OrderedSimplicialChain.boundaryCell k
        (simplexEquivRealizationCell K (m + 1) σ) (simplexEquivRealizationCell K m τ)
    by_cases hsub : τ.1 ⊆ σ.1
    · obtain ⟨j, hj⟩ := (exists_face_eq_iff_subset σ τ).mpr hsub
      rw [← hj]
      have hface : simplexEquivRealizationCell K m (Simplex.face σ j) =
          (simplexEquivRealizationCell K (m + 1) σ).face j := by
        have hver : (simplexEquivRealizationCell K (m + 1) σ).vertexEmbedding j =
            Simplex.vertexEmbedding σ j := by
          have huniq := (Finset.orderEmbOfFin_unique (s := σ.1) (h := σ.2.2)
            (f := (simplexEquivRealizationCell K (m + 1) σ).vertexEmbedding)
            (fun i ↦ (simplexEquivRealizationCell K (m + 1) σ).vertexEmbedding_mem i)
            (simplexEquivRealizationCell K (m + 1) σ).strictMono_vertexEmbedding).symm
          exact (congrFun huniq j).symm
        refine AbstractSimplicialComplex.RealizationCell.ext ?_
        change (Simplex.face σ j).1 = ((simplexEquivRealizationCell K (m + 1) σ).face j).1.1
        rw [Simplex.face_val, AbstractSimplicialComplex.RealizationCell.face_val, hver]
        rfl
      rw [simplicialBoundaryCell_apply_face, hface,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    · rw [simplicialBoundaryCell_apply_eq_zero_of_not_subset k σ τ hsub,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset k _ _ hsub]
  have hcomm : ∀ m,
      (simplicialChainEquivOrdered K k m).toLinearMap.comp
          (simplicialBoundary K.toPreAbstractSimplicialComplex k m) =
        (TauCeti.OrderedSimplicialChain.boundary k m).comp
          (simplicialChainEquivOrdered K k (m + 1)).toLinearMap := by
    intro m
    refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, lsingle_apply,
      simplicialBoundary, linearCombination_single, one_smul, hbound]
    rw [simplicialChainEquivOrdered, Finsupp.domLCongr_single,
      ← TauCeti.OrderedSimplicialChain.boundary_single_one]
  let fZ : cycleSubmodule K.toPreAbstractSimplicialComplex k n ≃ₗ[k]
      LinearMap.ker (K.orderedOutBoundary k n) :=
    match n with
    | 0 =>
      (LinearEquiv.ofTop _ rfl).trans
        ((simplicialChainEquivOrdered K k 0).trans
          (LinearEquiv.ofTop _ (LinearMap.ker_eq_top.mpr rfl)).symm)
    | m + 1 =>
      LinearEquiv.ofBijective
        { toFun := fun z ↦ ⟨simplicialChainEquivOrdered K k (m + 1) z.1, by
            rw [LinearMap.mem_ker]
            have h : (simplicialChainEquivOrdered K k m)
                ((simplicialBoundary K.toPreAbstractSimplicialComplex k m) z.1) =
                (TauCeti.OrderedSimplicialChain.boundary k m)
                  (simplicialChainEquivOrdered K k (m + 1) z.1) :=
              congrFun (congrArg DFunLike.coe (hcomm m)) z.1
            have hz : simplicialBoundary K.toPreAbstractSimplicialComplex k m z.1 = 0 :=
              LinearMap.mem_ker.mp z.2
            change (TauCeti.OrderedSimplicialChain.boundary k m)
              (simplicialChainEquivOrdered K k (m + 1) z.1) = 0
            rw [← h, hz, map_zero]⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        ⟨fun z₁ z₂ h ↦ Subtype.ext ((simplicialChainEquivOrdered K k (m + 1)).injective
            (congrArg Subtype.val h)),
         fun y ↦ by
           refine ⟨⟨(simplicialChainEquivOrdered K k (m + 1)).symm y.1, ?_⟩,
             Subtype.ext ((simplicialChainEquivOrdered K k (m + 1)).apply_symm_apply y.1)⟩
           rw [cycleSubmodule_succ, LinearMap.mem_ker]
           apply (simplicialChainEquivOrdered K k m).injective
           have h : (simplicialChainEquivOrdered K k m)
               ((simplicialBoundary K.toPreAbstractSimplicialComplex k m)
                 ((simplicialChainEquivOrdered K k (m + 1)).symm y.1)) =
               (TauCeti.OrderedSimplicialChain.boundary k m)
                 ((simplicialChainEquivOrdered K k (m + 1))
                   ((simplicialChainEquivOrdered K k (m + 1)).symm y.1)) :=
             congrFun (congrArg DFunLike.coe (hcomm m))
               ((simplicialChainEquivOrdered K k (m + 1)).symm y.1)
           have hy : TauCeti.OrderedSimplicialChain.boundary k m y.1 = 0 :=
             LinearMap.mem_ker.mp y.2
           rw [h, (simplicialChainEquivOrdered K k (m + 1)).apply_symm_apply, hy, map_zero]⟩
  refine Submodule.Quotient.equiv _ _ fZ ?_
  apply SetLike.ext
  intro ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, boundarySubmodule,
    LinearMap.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩, hzy⟩
    refine ⟨simplicialChainEquivOrdered K k (n + 1) w, ?_⟩
    have h := congrFun (congrArg DFunLike.coe (hcomm n)) w
    have hval : fZ ⟨z, hz⟩ = ⟨y, hy⟩ := hzy
    have hyz : simplicialChainEquivOrdered K k n z = y := by
      cases n <;> exact congrArg Subtype.val hval
    have hw' : simplicialBoundary K.toPreAbstractSimplicialComplex k n w = z := hw
    rw [← hyz, ← hw']
    exact h.symm
  · rintro ⟨u, hu⟩
    let w := (simplicialChainEquivOrdered K k (n + 1)).symm u
    have hbw : simplicialBoundary K.toPreAbstractSimplicialComplex k n w =
        (simplicialChainEquivOrdered K k n).symm y := by
      apply (simplicialChainEquivOrdered K k n).injective
      have h := congrFun (congrArg DFunLike.coe (hcomm n)) w
      simpa [w, hu] using h
    refine ⟨⟨(simplicialChainEquivOrdered K k n).symm y,
        boundarySubmodule_le_cycleSubmodule _ k n ⟨w, hbw⟩⟩,
      ⟨w, hbw⟩, Subtype.ext ?_⟩
    cases n <;> exact (simplicialChainEquivOrdered K k _).apply_symm_apply y

end BridgeToAbstractSimplicialComplex

section SubcomplexInclusions

variable {V : Type u}

/-- Chain inclusion `C_n(A; k) →ₗ[k] C_n(X; k)` induced by a subcomplex inclusion `h : A ≤ X`. -/
@[expose] def subcomplexChainIncl {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] (n : ℕ) : SimplicialChain A k n →ₗ[k] SimplicialChain X k n :=
  Finsupp.lmapDomain k k (Simplex.mapOfLE h)

/-- Definitional unfolding of `subcomplexChainIncl`. -/
lemma subcomplexChainIncl_def {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] (n : ℕ) :
    subcomplexChainIncl h k n = Finsupp.lmapDomain k k (Simplex.mapOfLE h) :=
  rfl

/-- Evaluation of `subcomplexChainIncl` on a basis simplex `single σ a`. -/
@[simp]
lemma subcomplexChainIncl_single {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] {n : ℕ} (σ : A.Simplex n) (a : k) :
    subcomplexChainIncl h k n (single σ a) = single (Simplex.mapOfLE h σ) a := by
  rw [subcomplexChainIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `subcomplexChainIncl h k n` is injective for every subcomplex inclusion `h : A ≤ X`. -/
theorem subcomplexChainIncl_injective {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] (n : ℕ) : Function.Injective (subcomplexChainIncl h k n) :=
  Finsupp.mapDomain_injective (Simplex.mapOfLE_injective h)

/-- Coefficient of `subcomplexChainIncl h k n c` on a simplex `τ : X.Simplex n` inside `A`. -/
lemma subcomplexChainIncl_apply_of_mem {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] {n : ℕ} (c : SimplicialChain A k n) (σ : A.Simplex n) :
    subcomplexChainIncl h k n c (Simplex.mapOfLE h σ) = c σ := by
  classical
  rw [subcomplexChainIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply,
    Finsupp.sum, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne
    simp [(Simplex.mapOfLE_injective h).eq_iff, hne]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

/-- Coefficient of `subcomplexChainIncl h k n c` on a simplex `τ : X.Simplex n` outside `A`. -/
lemma subcomplexChainIncl_apply_of_notMem {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] {n : ℕ} (c : SimplicialChain A k n) {τ : X.Simplex n}
    (hτ : τ.1 ∉ A) : subcomplexChainIncl h k n c τ = 0 := by
  rw [subcomplexChainIncl, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range (x := c) (a := τ) (by rintro ⟨σ, rfl⟩; exact hτ σ.2.1)

/-- `subcomplexChainIncl` on `le_rfl` is the identity linear map. -/
@[simp]
lemma subcomplexChainIncl_refl (X : PreAbstractSimplicialComplex V) (k : Type v) [Semiring k]
    (n : ℕ) : subcomplexChainIncl (le_refl X) k n = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  ext σ
  exact subcomplexChainIncl_apply_of_mem (le_refl X) k c σ

/-- `subcomplexChainIncl` commutes with composition of subcomplex inclusions. -/
@[simp]
lemma subcomplexChainIncl_trans {A B X : PreAbstractSimplicialComplex V}
    (hAB : A ≤ B) (hBX : B ≤ X) (k : Type v) [Semiring k] (n : ℕ) :
    (subcomplexChainIncl hBX k n).comp (subcomplexChainIncl hAB k n) =
      subcomplexChainIncl (hAB.trans hBX) k n := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp

/-- Submodule of `C_n(X; k)` consisting of chains supported on the subcomplex `A ≤ X`. -/
@[expose] def subcomplexChainSubmodule {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    (k : Type v) [Semiring k] (n : ℕ) : Submodule k (SimplicialChain X k n) :=
  LinearMap.range (subcomplexChainIncl h k n)

/-- Membership in `subcomplexChainSubmodule h k n` holds iff support lies in `A`. -/
theorem mem_subcomplexChainSubmodule_iff {A X : PreAbstractSimplicialComplex V} (h : A ≤ X)
    {k : Type v} [Semiring k] {n : ℕ} {c : SimplicialChain X k n} :
    c ∈ subcomplexChainSubmodule h k n ↔ ∀ σ : X.Simplex n, c σ ≠ 0 → σ.1 ∈ A := by
  constructor
  · rintro ⟨c', rfl⟩ σ hne
    by_contra hnot
    exact hne (subcomplexChainIncl_apply_of_notMem h k c' hnot)
  · intro hsupp
    classical
    let c' : SimplicialChain A k n :=
      Finsupp.ofSupportFinite (fun σ : A.Simplex n ↦ c (Simplex.mapOfLE h σ))
        ((c.support.finite_toSet.preimage (Simplex.mapOfLE_injective h).injOn).subset
          fun σ hσ ↦ by simpa [Finsupp.mem_support_iff] using hσ)
    refine ⟨c', ?_⟩
    ext τ
    by_cases hτ : τ.1 ∈ A
    · let σ : A.Simplex n := ⟨τ.1, ⟨hτ, τ.2.2⟩⟩
      have hστ : Simplex.mapOfLE h σ = τ := Subtype.ext rfl
      rw [← hστ, subcomplexChainIncl_apply_of_mem]
      rfl
    · rw [subcomplexChainIncl_apply_of_notMem h k c' hτ]
      by_contra hne
      exact hτ (hsupp τ (Ne.symm hne))

/-- Boundary maps commute with subcomplex chain inclusions. -/
theorem simplicialBoundary_comp_subcomplexChainIncl [LinearOrder V]
    {A X : PreAbstractSimplicialComplex V} (h : A ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    (simplicialBoundary X k n).comp (subcomplexChainIncl h k (n + 1)) =
      (subcomplexChainIncl h k n).comp (simplicialBoundary A k n) := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, subcomplexChainIncl_single,
    simplicialBoundary_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1

/-- Induced `k`-linear inclusion of `n`-cycles `Z_n(A; k) →ₗ[k] Z_n(X; k)`. -/
@[expose] def subcomplexCycleIncl [LinearOrder V]
    {A X : PreAbstractSimplicialComplex V} (h : A ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    cycleSubmodule A k n →ₗ[k] cycleSubmodule X k n where
  toFun z := ⟨subcomplexChainIncl h k n z.1, by
    cases n with
    | zero => trivial
    | succ m =>
      rw [cycleSubmodule_succ, LinearMap.mem_ker]
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl h k m)) z.1
      have hz : simplicialBoundary A k m z.1 = 0 := LinearMap.mem_ker.mp z.2
      simpa [hz] using hcomm⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- `subcomplexCycleIncl` is injective. -/
theorem subcomplexCycleIncl_injective [LinearOrder V]
    {A X : PreAbstractSimplicialComplex V} (h : A ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    Function.Injective (subcomplexCycleIncl h k n) :=
  fun _ _ hxy ↦ Subtype.ext (subcomplexChainIncl_injective h k n (congrArg Subtype.val hxy))

/-- `subcomplexCycleIncl` on `le_rfl` is the identity. -/
@[simp]
lemma subcomplexCycleIncl_refl [LinearOrder V] (X : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) :
    subcomplexCycleIncl (le_refl X) k n = LinearMap.id := by
  ext z
  simp [subcomplexCycleIncl]

/-- `subcomplexCycleIncl` commutes with composition. -/
@[simp]
lemma subcomplexCycleIncl_trans [LinearOrder V] {A B X : PreAbstractSimplicialComplex V}
    (hAB : A ≤ B) (hBX : B ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    (subcomplexCycleIncl hBX k n).comp (subcomplexCycleIncl hAB k n) =
      subcomplexCycleIncl (hAB.trans hBX) k n := by
  refine LinearMap.ext fun z ↦ Subtype.ext ?_
  exact congrFun (congrArg DFunLike.coe (subcomplexChainIncl_trans hAB hBX k n)) z.1

/-- Induced `k`-linear inclusion of `n`-boundaries `B_n(A; k) →ₗ[k] B_n(X; k)`. -/
@[expose] def subcomplexBoundaryIncl [LinearOrder V]
    {A X : PreAbstractSimplicialComplex V} (h : A ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    boundarySubmodule A k n →ₗ[k] boundarySubmodule X k n where
  toFun b := ⟨subcomplexChainIncl h k n b.1, by
    obtain ⟨c, hc⟩ := b.2
    refine ⟨subcomplexChainIncl h k (n + 1) c, ?_⟩
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl h k n)) c
    exact hcomm.trans (congrArg (subcomplexChainIncl h k n) hc)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Induced `k`-linear map on simplicial homology `H_n(A; k) →ₗ[k] H_n(X; k)`. -/
@[expose] def subcomplexHomologyMap [LinearOrder V]
    {A X : PreAbstractSimplicialComplex V} (h : A ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    SimplicialHomologyMod A k n →ₗ[k] SimplicialHomologyMod X k n :=
  Submodule.mapQ _ _ (subcomplexCycleIncl h k n) fun z hz ↦ by
    rw [Submodule.mem_comap] at hz ⊢
    exact (subcomplexBoundaryIncl h k n ⟨z.1, hz⟩).2

/-- `subcomplexHomologyMap` on `le_rfl` is the identity. -/
@[simp]
lemma subcomplexHomologyMap_refl [LinearOrder V] (X : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (n : ℕ) :
    subcomplexHomologyMap (le_refl X) k n = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H z => simp [subcomplexHomologyMap]

/-- `subcomplexHomologyMap` commutes with composition. -/
@[simp]
lemma subcomplexHomologyMap_trans [LinearOrder V] {A B X : PreAbstractSimplicialComplex V}
    (hAB : A ≤ B) (hBX : B ≤ X) (k : Type v) [Ring k] (n : ℕ) :
    (subcomplexHomologyMap hBX k n).comp (subcomplexHomologyMap hAB k n) =
      subcomplexHomologyMap (hAB.trans hBX) k n := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    simp only [LinearMap.coe_comp, Function.comp_apply, subcomplexHomologyMap, Submodule.mapQ_apply]
    congr 1
    exact congrFun (congrArg DFunLike.coe (subcomplexCycleIncl_trans hAB hBX k n)) z

end SubcomplexInclusions

section GeneralSimplicialMap

@[ext]
private structure VertexOf {V : Type u} (X : PreAbstractSimplicialComplex V) : Type u where
  val : V
  mem : ({val} : Finset V) ∈ X

private instance instLinearOrderVertexOf {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) : LinearOrder (VertexOf X) :=
  LinearOrder.lift' VertexOf.val (fun _ _ ↦ VertexOf.ext)

private def vertexAbstractComplex {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) : AbstractSimplicialComplex (VertexOf X) where
  faces := {s : Finset (VertexOf X) | s.image VertexOf.val ∈ X}
  isRelLowerSet_faces := fun {_} hs ↦
    ⟨Finset.image_nonempty.mp (X.isRelLowerSet_faces hs).1, fun _ hts ht ↦
      X.isRelLowerSet_faces.mem_of_le hs (Finset.image_subset_image hts)
        (Finset.image_nonempty.mpr ht)⟩
  singleton_mem v := by simpa using v.mem

private def toVertexOfEmb {V : Type u} (X : PreAbstractSimplicialComplex V)
    {σ : Finset V} (hσ : σ ∈ X) : {x : V // x ∈ σ} ↪ VertexOf X where
  toFun x := ⟨x.1, X.singleton_mem_of_mem hσ x.2⟩
  inj' _ _ h := Subtype.ext (congrArg VertexOf.val h)

private lemma mem_map_toVertexOfEmb {V : Type u}
    (X : PreAbstractSimplicialComplex V) {σ : Finset V} (hσ : σ ∈ X) (x : VertexOf X) :
    x ∈ σ.attach.map (toVertexOfEmb X hσ) ↔ x.val ∈ σ := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact a.2
  · intro hx
    exact ⟨⟨x.val, hx⟩, Finset.mem_attach _ _, VertexOf.ext rfl⟩

private def simplexEquivVertexCell {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) (n : ℕ) :
    X.Simplex n ≃ (vertexAbstractComplex X).RealizationCell n where
  toFun σ :=
    ⟨⟨σ.1.attach.map (toVertexOfEmb X σ.2.1), by
        change (σ.1.attach.map (toVertexOfEmb X σ.2.1)).image VertexOf.val ∈ X
        have himg : (σ.1.attach.map (toVertexOfEmb X σ.2.1)).image VertexOf.val = σ.1 := by
          ext v
          rw [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact (mem_map_toVertexOfEmb X σ.2.1 x).mp hx
          · intro hv
            exact ⟨⟨v, X.singleton_mem_of_mem σ.2.1 hv⟩,
              (mem_map_toVertexOfEmb X σ.2.1 _).mpr hv, rfl⟩
        rw [himg]
        exact σ.2.1⟩,
      by simpa using σ.2.2⟩
  invFun c :=
    ⟨c.1.1.image VertexOf.val,
      ⟨c.1.2, (Finset.card_image_of_injective _ (fun _ _ ↦ VertexOf.ext)).trans c.2⟩⟩
  left_inv σ := by
    apply Subtype.ext
    ext v
    change v ∈ (σ.1.attach.map (toVertexOfEmb X σ.2.1)).image VertexOf.val ↔ v ∈ σ.1
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_map_toVertexOfEmb X σ.2.1 x).mp hx
    · intro hv
      exact ⟨⟨v, X.singleton_mem_of_mem σ.2.1 hv⟩,
        (mem_map_toVertexOfEmb X σ.2.1 _).mpr hv, rfl⟩
  right_inv c := by
    refine AbstractSimplicialComplex.RealizationCell.ext ?_
    ext x
    change x ∈ (c.1.1.image VertexOf.val).attach.map (toVertexOfEmb X _) ↔ x ∈ c.1.1
    rw [mem_map_toVertexOfEmb, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ VertexOf.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private def chainEquivVertexOrdered {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) (k : Type v) [Semiring k] (n : ℕ) :
    SimplicialChain X k n ≃ₗ[k] TauCeti.OrderedSimplicialChain (vertexAbstractComplex X) k n :=
  Finsupp.domLCongr (simplexEquivVertexCell X n)

private lemma chainEquivVertexOrdered_comp_boundary {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    (chainEquivVertexOrdered X k n).toLinearMap.comp (simplicialBoundary X k n) =
      (TauCeti.OrderedSimplicialChain.boundary k n).comp
        (chainEquivVertexOrdered X k (n + 1)).toLinearMap := by
  have hbound : ∀ σ : X.Simplex (n + 1),
      chainEquivVertexOrdered X k n (simplicialBoundaryCell k σ) =
        TauCeti.OrderedSimplicialChain.boundaryCell k (simplexEquivVertexCell X (n + 1) σ) := by
    intro σ
    ext d
    let τ : X.Simplex n := (simplexEquivVertexCell X n).symm d
    have hd : d = simplexEquivVertexCell X n τ :=
      ((simplexEquivVertexCell X n).apply_symm_apply d).symm
    rw [hd]
    have hlhs : chainEquivVertexOrdered X k n (simplicialBoundaryCell k σ)
        (simplexEquivVertexCell X n τ) = simplicialBoundaryCell k σ τ := by
      simp [chainEquivVertexOrdered]
    rw [hlhs]
    have hsub_iff :
        (simplexEquivVertexCell X n τ).1.1 ⊆ (simplexEquivVertexCell X (n + 1) σ).1.1 ↔
          τ.1 ⊆ σ.1 := by
      constructor
      · intro h v hv
        have hv' : (⟨v, X.singleton_mem_of_mem τ.2.1 hv⟩ : VertexOf X) ∈
            (simplexEquivVertexCell X n τ).1.1 :=
          (mem_map_toVertexOfEmb X τ.2.1 _).mpr hv
        exact (mem_map_toVertexOfEmb X σ.2.1 _).mp (h hv')
      · intro h x hx
        have hx' : x.val ∈ τ.1 := (mem_map_toVertexOfEmb X τ.2.1 x).mp hx
        exact (mem_map_toVertexOfEmb X σ.2.1 x).mpr (h hx')
    by_cases hsub : τ.1 ⊆ σ.1
    · obtain ⟨j, hj⟩ := (exists_face_eq_iff_subset σ τ).mpr hsub
      rw [← hj]
      have hver : ∀ i : Fin (n + 2),
          ((simplexEquivVertexCell X (n + 1) σ).vertexEmbedding i).val =
            Simplex.vertexEmbedding σ i := by
        intro i
        let c := simplexEquivVertexCell X (n + 1) σ
        have hmono : StrictMono (fun r : Fin (n + 2) ↦ (c.vertexEmbedding r).val) :=
          fun a b hab ↦ c.strictMono_vertexEmbedding hab
        have hmem : ∀ r : Fin (n + 2), (c.vertexEmbedding r).val ∈ σ.1 := fun r ↦
          (mem_map_toVertexOfEmb X σ.2.1 (c.vertexEmbedding r)).mp (c.vertexEmbedding_mem r)
        have huniq := (Finset.orderEmbOfFin_unique (s := σ.1) (h := σ.2.2)
          (f := Function.Embedding.mk (fun r ↦ (c.vertexEmbedding r).val) hmono.injective)
          hmem hmono).symm
        exact (congrFun huniq i).symm
      have hface : simplexEquivVertexCell X n (Simplex.face σ j) =
          (simplexEquivVertexCell X (n + 1) σ).face j := by
        refine AbstractSimplicialComplex.RealizationCell.ext ?_
        ext x
        change x ∈ (Simplex.face σ j).1.attach.map (toVertexOfEmb X _) ↔
          x ∈ ((simplexEquivVertexCell X (n + 1) σ).face j).1.1
        rw [mem_map_toVertexOfEmb, Simplex.face_val, Finset.mem_erase,
          AbstractSimplicialComplex.RealizationCell.face_val, Finset.mem_erase, ← hver j]
        exact and_congr (not_congr VertexOf.ext_iff.symm)
          (mem_map_toVertexOfEmb X σ.2.1 x).symm
      rw [simplicialBoundaryCell_apply_face, hface,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    · have hsub' : ¬ ((simplexEquivVertexCell X n τ).1.1 ⊆
          (simplexEquivVertexCell X (n + 1) σ).1.1) := mt hsub_iff.mp hsub
      rw [simplicialBoundaryCell_apply_eq_zero_of_not_subset k σ τ hsub,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset k _ _ hsub']
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, lsingle_apply,
    simplicialBoundary, linearCombination_single, one_smul, hbound]
  rw [chainEquivVertexOrdered, Finsupp.domLCongr_single,
    ← TauCeti.OrderedSimplicialChain.boundary_single_one]

private def vertexSimplicialMap {V W : Type u} [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) :
    SimplicialMap (vertexAbstractComplex X).toPreAbstractSimplicialComplex
      (vertexAbstractComplex Y).toPreAbstractSimplicialComplex where
  toFun v := ⟨f v.val, by simpa using f.map_face v.mem⟩
  map_face' {s} hs := by
    have himg :
        (s.image (fun v : VertexOf X ↦
          (⟨f v.val, by simpa using f.map_face v.mem⟩ : VertexOf Y))).image VertexOf.val =
          (s.image VertexOf.val).image f := by
      ext w
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v.val, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨⟨f v.val, by simpa using f.map_face v.mem⟩, ⟨v, hv, rfl⟩, rfl⟩
    change (s.image _).image VertexOf.val ∈ Y
    rw [himg]
    exact f.map_face hs

/-- Induced `k`-linear map on oriented simplicial `n`-chains `C_n(X; k) →ₗ[k] C_n(Y; k)` for an
arbitrary simplicial map `f : X → Y`, sending an `n`-simplex `[v_0, …, v_n]` to `0` if `f`
identifies two vertices and to `±[f(v_0), …, f(v_n)]` sorted with the permutation sign otherwise. -/
def simplicialChainMap {V W : Type u} [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (k : Type v) [Ring k] (n : ℕ) :
    SimplicialChain X k n →ₗ[k] SimplicialChain Y k n :=
  (chainEquivVertexOrdered Y k n).symm.toLinearMap.comp
    ((TauCeti.OrderedSimplicialChain.map k (vertexSimplicialMap f) n).comp
      (chainEquivVertexOrdered X k n).toLinearMap)

/-- The identity simplicial map induces the identity on oriented simplicial chains. -/
@[simp]
theorem simplicialChainMap_id {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    simplicialChainMap (SimplicialMap.id X) k n = LinearMap.id := by
  have hid : vertexSimplicialMap (SimplicialMap.id X) =
      SimplicialMap.id (vertexAbstractComplex X).toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun _ ↦ VertexOf.ext (by simp [vertexSimplicialMap])
  refine LinearMap.ext fun c ↦ ?_
  simp [simplicialChainMap, hid]

/-- The induced chain map preserves composition of simplicial maps. -/
theorem simplicialChainMap_comp {U V W : Type u} [LinearOrder U] [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex U} {Y : PreAbstractSimplicialComplex V}
    {Z : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (g : SimplicialMap Y Z) (k : Type v) [Ring k] (n : ℕ) :
    simplicialChainMap (g.comp f) k n =
      (simplicialChainMap g k n).comp (simplicialChainMap f k n) := by
  have hcomp : vertexSimplicialMap (g.comp f) =
      (vertexSimplicialMap g).comp (vertexSimplicialMap f) :=
    DFunLike.ext _ _ fun _ ↦ VertexOf.ext (by simp [vertexSimplicialMap])
  refine LinearMap.ext fun c ↦ ?_
  simp [simplicialChainMap, hcomp, TauCeti.OrderedSimplicialChain.map_comp]

/-- Induced chain maps commute with the alternating simplicial boundary. -/
theorem simplicialBoundary_comp_simplicialChainMap {V W : Type u} [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (k : Type v) [Ring k] (n : ℕ) :
    (simplicialBoundary Y k n).comp (simplicialChainMap f k (n + 1)) =
      (simplicialChainMap f k n).comp (simplicialBoundary X k n) := by
  apply LinearMap.ext
  intro c
  apply (chainEquivVertexOrdered Y k n).injective
  have hY := congrFun (congrArg DFunLike.coe (chainEquivVertexOrdered_comp_boundary Y k n))
    (simplicialChainMap f k (n + 1) c)
  have hX := congrFun (congrArg DFunLike.coe (chainEquivVertexOrdered_comp_boundary X k n)) c
  have hmap := congrFun (congrArg DFunLike.coe
    (TauCeti.OrderedSimplicialChain.boundary_comp_map (R := k) (vertexSimplicialMap f) n))
    (chainEquivVertexOrdered X k (n + 1) c)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    simplicialChainMap, LinearEquiv.apply_symm_apply] at hY hX hmap ⊢
  rw [hY, hmap, ← hX]

/-- Induced `k`-linear map on `n`-cycles `Z_n(X; k) →ₗ[k] Z_n(Y; k)` for any simplicial map
`f : X → Y`. -/
def simplicialCycleMap {V W : Type u} [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (k : Type v) [Ring k] (n : ℕ) :
    cycleSubmodule X k n →ₗ[k] cycleSubmodule Y k n where
  toFun z := ⟨simplicialChainMap f k n z.1, by
    cases n with
    | zero => trivial
    | succ m =>
      rw [cycleSubmodule_succ, LinearMap.mem_ker]
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_simplicialChainMap f k m)) z.1
      have hz : simplicialBoundary X k m z.1 = 0 := LinearMap.mem_ker.mp z.2
      simpa [hz] using hcomm⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Induced `k`-linear map on simplicial homology `H_n(X; k) →ₗ[k] H_n(Y; k)` for an arbitrary
simplicial map `f : X → Y`. -/
def simplicialHomologyMap {V W : Type u} [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (k : Type v) [Ring k] (n : ℕ) :
    SimplicialHomologyMod X k n →ₗ[k] SimplicialHomologyMod Y k n :=
  Submodule.mapQ _ _ (simplicialCycleMap f k n) fun z hz ↦ by
    rw [Submodule.mem_comap] at hz ⊢
    obtain ⟨c, hc⟩ := hz
    refine ⟨simplicialChainMap f k (n + 1) c, ?_⟩
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_simplicialChainMap f k n)) c
    exact hcomm.trans (congrArg (simplicialChainMap f k n) hc)

/-- Simplicial homology sends the identity simplicial map to the identity homomorphism. -/
@[simp]
theorem simplicialHomologyMap_id {V : Type u} [LinearOrder V]
    (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] (n : ℕ) :
    simplicialHomologyMap (SimplicialMap.id X) k n = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    simp only [simplicialHomologyMap, Submodule.mapQ_apply, LinearMap.id_apply]
    congr 1
    apply Subtype.ext
    simp [simplicialCycleMap]

/-- Simplicial homology preserves composition of simplicial maps. -/
theorem simplicialHomologyMap_comp {U V W : Type u} [LinearOrder U] [LinearOrder V] [LinearOrder W]
    {X : PreAbstractSimplicialComplex U} {Y : PreAbstractSimplicialComplex V}
    {Z : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (g : SimplicialMap Y Z) (k : Type v) [Ring k] (n : ℕ) :
    simplicialHomologyMap (g.comp f) k n =
      (simplicialHomologyMap g k n).comp (simplicialHomologyMap f k n) := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialHomologyMap, Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    simpa [simplicialCycleMap] using
      congrFun (congrArg DFunLike.coe (simplicialChainMap_comp f g k n)) z.1

end GeneralSimplicialMap

section OrderedSimplicialComplexes

variable {V : Type u}

/-- A linear order `ord` on `Finset V` is face-monotone if `σ ⊆ τ → σ ≤ τ` for all finite
subsets. -/
@[expose] def IsFaceMonotoneOrder (V : Type u) (ord : LinearOrder (Finset V)) : Prop :=
  ∀ ⦃σ τ : Finset V⦄, σ ⊆ τ → @LE.le (Finset V) ord.toLE σ τ

/-- Strict subset implies strict inequality under `IsFaceMonotoneOrder`. -/
lemma IsFaceMonotoneOrder.lt_of_ssubset {ord : LinearOrder (Finset V)}
    (hmono : IsFaceMonotoneOrder V ord) {σ τ : Finset V} (h : σ ⊂ τ) :
    @LT.lt (Finset V) ord.toLT σ τ :=
  @lt_of_le_of_ne (Finset V) ord.toPartialOrder _ _
    (hmono h.1) (Finset.ssubset_iff_subset_ne.mp h).2

/-- A simplicial well-order on `Finset V` is a face-monotone well-founded linear order `ord`. -/
structure IsSimplicialWellOrder (V : Type u) (ord : LinearOrder (Finset V)) : Prop where
  /-- Every subset precedes its superset in the simplex order. -/
  mono_of_subset : IsFaceMonotoneOrder V ord
  /-- Strict order `<` on `Finset V` is well-founded. -/
  wf : WellFounded (α := Finset V) (fun σ τ ↦ @LT.lt (Finset V) ord.toLT σ τ)

/-- Every finite vertex type with a face-monotone linear order on `Finset V` automatically
satisfies `IsSimplicialWellOrder V ord`. -/
theorem isSimplicialWellOrder_of_finite [Finite V] (ord : LinearOrder (Finset V))
    (hmono : IsFaceMonotoneOrder V ord) : IsSimplicialWellOrder V ord where
  mono_of_subset := hmono
  wf := @Finite.wellFounded_of_trans_of_irrefl (Finset V) _
    (fun σ τ ↦ @LT.lt (Finset V) ord.toLT σ τ)
    ⟨fun _ _ _ h₁ h₂ ↦ @lt_trans (Finset V) ord.toPreorder _ _ _ h₁ h₂⟩
    ⟨fun _ h ↦ @lt_irrefl (Finset V) ord.toPreorder _ h⟩

/-- The vertex linear order induced from a linear order `ord` on `Finset V` via singletons
`v ↦ {v}`. -/
@[expose, instance_reducible] def vertexLinearOrderOfSimplexOrder
    (ord : LinearOrder (Finset V)) : LinearOrder V :=
  let _ := ord
  LinearOrder.lift' (fun v : V ↦ ({v} : Finset V)) Finset.singleton_injective

/-- A simplicial map `f : X → Y` between ordered simplicial complexes is order-preserving if
`σ ≤ τ → σ.image f ≤ τ.image f` for all faces `σ, τ ∈ X`. -/
@[expose] def IsOrderPreservingSimplicialMap {W : Type*} [DecidableEq W]
    (ordV : LinearOrder (Finset V)) (ordW : LinearOrder (Finset W))
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) : Prop :=
  ∀ ⦃σ τ : Finset V⦄, σ ∈ X → τ ∈ X →
    @LE.le (Finset V) ordV.toLE σ τ → @LE.le (Finset W) ordW.toLE (σ.image f) (τ.image f)

/-- A simplicial map `f : X → Y` is dimension-preserving if `(σ.image f).card = σ.card` for all
faces `σ ∈ X`. -/
@[expose] def IsDimensionPreservingSimplicialMap {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) : Prop :=
  ∀ ⦃σ : Finset V⦄, σ ∈ X → (σ.image f).card = σ.card

/-- Image of a simplex under a dimension-preserving simplicial map. -/
@[expose] def Simplex.mapOfDimPreserving {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (hf : IsDimensionPreservingSimplicialMap f)
    {n : ℕ} (σ : X.Simplex n) : Y.Simplex n :=
  ⟨σ.1.image f, ⟨f.map_face σ.2.1, (hf σ.2.1).trans σ.2.2⟩⟩

/-- Induced chain map `C_n(X; k) →ₗ[k] C_n(Y; k)` for a dimension-preserving simplicial map. -/
@[expose] def simplicialChainMapOfOrdered {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (hfdim : IsDimensionPreservingSimplicialMap f)
    (k : Type v) [Semiring k] (n : ℕ) : SimplicialChain X k n →ₗ[k] SimplicialChain Y k n :=
  Finsupp.lmapDomain k k (Simplex.mapOfDimPreserving f hfdim)

/-- Evaluation of `simplicialChainMapOfOrdered` on a basis simplex `single σ a`. -/
@[simp]
lemma simplicialChainMapOfOrdered_single {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (hfdim : IsDimensionPreservingSimplicialMap f)
    (k : Type v) [Semiring k] {n : ℕ} (σ : X.Simplex n) (a : k) :
    simplicialChainMapOfOrdered f hfdim k n (single σ a) =
      single (Simplex.mapOfDimPreserving f hfdim σ) a := by
  rw [simplicialChainMapOfOrdered, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- For an order- and dimension-preserving simplicial map (under `vertexLinearOrderOfSimplexOrder`),
the induced chain map commutes with the simplicial boundary. -/
theorem simplicialBoundary_comp_simplicialChainMapOfOrdered {W : Type*} [DecidableEq W]
    (ordV : LinearOrder (Finset V)) (ordW : LinearOrder (Finset W))
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (hfdim : IsDimensionPreservingSimplicialMap f)
    (hford : IsOrderPreservingSimplicialMap ordV ordW f) (k : Type v) [Ring k] (n : ℕ) :
    let _ := vertexLinearOrderOfSimplexOrder ordV
    let _ := vertexLinearOrderOfSimplexOrder ordW
    (simplicialBoundary Y k n).comp (simplicialChainMapOfOrdered f hfdim k (n + 1)) =
      (simplicialChainMapOfOrdered f hfdim k n).comp (simplicialBoundary X k n) := by
  let linV : LinearOrder V := vertexLinearOrderOfSimplexOrder ordV
  let linW : LinearOrder W := vertexLinearOrderOfSimplexOrder ordW
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
    simplicialChainMapOfOrdered_single, simplicialBoundary_single, map_sum, map_smul]
  let τ : Y.Simplex (n + 1) := Simplex.mapOfDimPreserving f hfdim σ
  have hmono : @StrictMono (Fin (n + 2)) W _ linW.toPreorder
      (fun j : Fin (n + 2) ↦ f (Simplex.vertexEmbedding σ j)) := by
    refine fun i j hij ↦ lt_of_le_of_ne ?_ ?_
    · have hle_finset : @LE.le (Finset V) ordV.toLE
          {Simplex.vertexEmbedding σ i} {Simplex.vertexEmbedding σ j} :=
        @le_of_lt V linV.toPreorder _ _ ((Simplex.vertexEmbedding σ).strictMono hij)
      have hi_mem : ({Simplex.vertexEmbedding σ i} : Finset V) ∈ X :=
        X.singleton_mem_of_mem σ.2.1 (Simplex.vertexEmbedding_mem σ i)
      have hj_mem : ({Simplex.vertexEmbedding σ j} : Finset V) ∈ X :=
        X.singleton_mem_of_mem σ.2.1 (Simplex.vertexEmbedding_mem σ j)
      exact hford hi_mem hj_mem hle_finset
    · intro heq
      have hinj_on : Set.InjOn f ↑σ.1 := Finset.card_image_iff.mp (hfdim σ.2.1)
      have hij_eq := hinj_on (Simplex.vertexEmbedding_mem σ i)
        (Simplex.vertexEmbedding_mem σ j) heq
      exact hij.ne ((Simplex.vertexEmbedding σ).injective hij_eq)
  have hemb : ∀ j : Fin (n + 2),
      Simplex.vertexEmbedding τ j = f (Simplex.vertexEmbedding σ j) := by
    intro j
    have huniq := (Finset.orderEmbOfFin_unique (s := τ.1) (h := τ.2.2)
      (f := Function.Embedding.mk (fun i ↦ f (Simplex.vertexEmbedding σ i)) hmono.injective)
      (fun i ↦ Finset.mem_image_of_mem f (Simplex.vertexEmbedding_mem σ i)) hmono).symm
    exact congrFun huniq j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  apply Subtype.ext
  have h1 : (Simplex.mapOfDimPreserving f hfdim (Simplex.face σ j)).1 =
      (σ.1.erase (Simplex.vertexEmbedding σ j)).image f := by
    change (Simplex.face σ j).1.image f = _
    rw [Simplex.face_val]
  rw [h1, Simplex.face_val, hemb j]
  have hinj_on : Set.InjOn f ↑σ.1 := Finset.card_image_iff.mp (hfdim σ.2.1)
  have hdec : ‹DecidableEq W› = linW.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  ext y
  simp only [Simplex.mapOfDimPreserving, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hyne, x, hxσ, rfl⟩
    exact ⟨x, ⟨fun hx ↦ hyne (congrArg f hx), hxσ⟩, rfl⟩
  · rintro ⟨x, ⟨hxne, hxσ⟩, rfl⟩
    exact ⟨fun hfx ↦ hxne (hinj_on hxσ (Simplex.vertexEmbedding_mem σ j) hfx), x, hxσ, rfl⟩

end OrderedSimplicialComplexes

section PersistenceFiltrations

/-- A `P`-indexed filtration of simplicial complexes over vertex type `V` is a monotone map
`P →o PreAbstractSimplicialComplex V`. -/
abbrev SimplicialFiltration (P : Type u) [Preorder P] (V : Type u) : Type u :=
  P →o PreAbstractSimplicialComplex V

variable {Q : Type u} [Preorder Q] {V : Type u} [LinearOrder V]

/-- The `n`-chain persistence module `C_n(X; k) : Q ⥤ ModuleCat.{u} k` of a filtration `X`. -/
@[expose] def chainPersistenceModule (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) : Q ⥤ ModuleCat.{u} k where
  obj q := ModuleCat.of k (SimplicialChain (X q) k n)
  map {_ q'} f := ModuleCat.ofHom (subcomplexChainIncl (X.monotone (leOfHom f)) k n)
  map_id q := by
    apply ModuleCat.hom_ext
    exact subcomplexChainIncl_refl (X q) k n
  map_comp {_ q' q''} f g := by
    apply ModuleCat.hom_ext
    exact (subcomplexChainIncl_trans (X.monotone (leOfHom f))
      (X.monotone (leOfHom g)) k n).symm

/-- The `n`-cycle persistence module `Z_n(X; k) : Q ⥤ ModuleCat.{u} k` of a filtration `X`. -/
@[expose] def cyclePersistenceModule (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) : Q ⥤ ModuleCat.{u} k where
  obj q := ModuleCat.of k (cycleSubmodule (X q) k n)
  map {_ q'} f := ModuleCat.ofHom (subcomplexCycleIncl (X.monotone (leOfHom f)) k n)
  map_id q := by
    apply ModuleCat.hom_ext
    exact subcomplexCycleIncl_refl (X q) k n
  map_comp {_ q' q''} f g := by
    apply ModuleCat.hom_ext
    exact (subcomplexCycleIncl_trans (X.monotone (leOfHom f))
      (X.monotone (leOfHom g)) k n).symm

/-- Object evaluation of `cyclePersistenceModule`. -/
@[simp]
lemma cyclePersistenceModule_obj (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) (q : Q) :
    (cyclePersistenceModule X k n).obj q = ModuleCat.of k (cycleSubmodule (X q) k n) :=
  rfl

/-- Morphism evaluation of `cyclePersistenceModule`. -/
@[simp]
lemma cyclePersistenceModule_map (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) {q q' : Q} (f : q ⟶ q') :
    (cyclePersistenceModule X k n).map f =
      ModuleCat.ofHom (subcomplexCycleIncl (X.monotone (leOfHom f)) k n) :=
  rfl

/-- The `n`-th persistent homology module `H_n(X; k) : Q ⥤ ModuleCat.{u} k` of a filtration `X`. -/
@[expose] def persistentHomologyModule (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) : Q ⥤ ModuleCat.{u} k where
  obj q := ModuleCat.of k (SimplicialHomologyMod (X q) k n)
  map {_ q'} f := ModuleCat.ofHom (subcomplexHomologyMap (X.monotone (leOfHom f)) k n)
  map_id q := by
    apply ModuleCat.hom_ext
    exact subcomplexHomologyMap_refl (X q) k n
  map_comp {_ q' q''} f g := by
    apply ModuleCat.hom_ext
    exact (subcomplexHomologyMap_trans (X.monotone (leOfHom f))
      (X.monotone (leOfHom g)) k n).symm

/-- Canonical pointwise surjection `Z_n(X; k) ⟶ H_n(X; k)` of persistence modules. -/
@[expose] def cycleToPersistentHomology (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) : cyclePersistenceModule X k n ⟶ persistentHomologyModule X k n where
  app q := ModuleCat.ofHom (Submodule.mkQ _)
  naturality {_ _} _ := by
    apply ModuleCat.hom_ext
    rfl

/-- Every component of `cycleToPersistentHomology` is surjective, so `cycleToPersistentHomology`
is an epimorphism in `Q ⥤ ModuleCat.{u} k`. -/
theorem epi_cycleToPersistentHomology (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (n : ℕ) : Epi (cycleToPersistentHomology X k n) := by
  have happ : ∀ q : Q, Epi ((cycleToPersistentHomology X k n).app q) := fun q ↦
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  exact NatTrans.epi_of_epi_app _

end PersistenceFiltrations

end Papers.arxiv_2312_00235
