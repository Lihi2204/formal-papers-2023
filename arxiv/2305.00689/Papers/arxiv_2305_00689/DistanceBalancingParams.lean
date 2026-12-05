module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Wills, Ting-Chun Lin, Min-Hsiu Hsieh,
   "General Distance Balancing for Quantum Locally Testable Codes", arXiv:2305.00689,
   https://arxiv.org/abs/2305.00689. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2305_00689.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Pivot Decomposition and Lemma 2.2

This file develops the systematic pivot decomposition `PivotData` for a full-row-rank binary
parity-check matrix `H : Matrix E V (ZMod 2)` (shared between Lemma 2.2 and the soundness proofs
in Lemmas 3.1 and 3.2) and proves Lemma 2.2 (`\label{DBresults}`, `main.tex:313-319`, citing
Evra–Kaufman–Zémor Theorem 4.2):

* **Pivot decomposition**: `PivotData H` extracts a pivot column subset `S : Finset V` with
  `eS : E ≃ S` and inverse `Hinv : Matrix E E (ZMod 2)` of the `E × S` submatrix, providing a
  right inverse `liftS`, systematic kernel basis `pivotKerVec`, and systematic row basis
  `pivotRowVec`.
* **Dimension** (`logicalDim_distanceBalanced`):
  `(distanceBalanced C H).logicalDim = C.logicalDim * Module.finrank (ZMod 2) H.checkedBy`.
* **`X`-distance** (`xDistENat_distanceBalanced`, `xDist_distanceBalanced`):
  `(distanceBalanced C H).xDist = C.xDist * (H.checkedBy : Set (V → ZMod 2)).hammingMinDist`.
* **`Z`-distance** (`zDistENat_distanceBalanced`, `zDist_distanceBalanced`):
  `(distanceBalanced C H).zDist = C.zDist` whenever `0 < Module.finrank (ZMod 2) H.checkedBy`.

## Main definitions

* `Papers.arxiv_2305_00689.PivotData`: systematic pivot-column decomposition of a matrix with
  linearly independent rows.

## Main results

* `Papers.arxiv_2305_00689.exists_pivotData`
* `Papers.arxiv_2305_00689.logicalDim_distanceBalanced`
* `Papers.arxiv_2305_00689.xDistENat_distanceBalanced`
* `Papers.arxiv_2305_00689.xDist_distanceBalanced`
* `Papers.arxiv_2305_00689.zDistENat_distanceBalanced`
* `Papers.arxiv_2305_00689.zDist_distanceBalanced`
-/

public section

noncomputable section

open Finset Matrix QuantumCoding TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_00689

/-! ### 1. Systematic Pivot Decomposition for Full-Row-Rank Binary Matrices -/

section PivotDecomposition

/-- A systematic pivot-column decomposition of a binary matrix `H : Matrix E V (ZMod 2)`:
a subset `S : Finset V` of pivot columns indexed by `eS : E ≃ S`, together with a two-sided
inverse `Hinv` of the square pivot submatrix `subH e₁ e₂ = H e₁ (eS e₂)`. -/
@[ext]
structure PivotData {E V : Type*} [Fintype E] [DecidableEq E]
    (H : Matrix E V (ZMod 2)) where
  /-- The pivot column subset `V' ⊆ V`. -/
  S : Finset V
  /-- Bijection between check indices `E` and pivot columns `S`. -/
  eS : E ≃ S
  /-- Inverse of the square pivot submatrix `H|_{E × S}`. -/
  Hinv : Matrix E E (ZMod 2)
  /-- Right-inverse identity `H|_{E × S} * Hinv = 1`. -/
  subH_mul_Hinv : (Matrix.of fun e₁ e₂ : E ↦ H e₁ (eS e₂)) * Hinv = 1
  /-- Left-inverse identity `Hinv * H|_{E × S} = 1`. -/
  Hinv_mul_subH : Hinv * (Matrix.of fun e₁ e₂ : E ↦ H e₁ (eS e₂)) = 1

/-- The square pivot submatrix `H|_{E × S}` associated with `P : PivotData H`. -/
def PivotData.subH {E V : Type*} [Fintype E] [DecidableEq E] {H : Matrix E V (ZMod 2)}
    (P : PivotData H) : Matrix E E (ZMod 2) :=
  Matrix.of fun e₁ e₂ ↦ H e₁ (P.eS e₂)

/-- Entry formula for `P.subH`. -/
@[simp]
theorem PivotData.subH_apply {E V : Type*} [Fintype E] [DecidableEq E] {H : Matrix E V (ZMod 2)}
    (P : PivotData H) (e₁ e₂ : E) :
    P.subH e₁ e₂ = H e₁ (P.eS e₂) := by rfl

/-- Right-inverse identity for `P.subH`. -/
theorem PivotData.mul_Hinv {E V : Type*} [Fintype E] [DecidableEq E] {H : Matrix E V (ZMod 2)}
    (P : PivotData H) : P.subH * P.Hinv = 1 := P.subH_mul_Hinv

/-- Left-inverse identity for `P.subH`. -/
theorem PivotData.Hinv_mul {E V : Type*} [Fintype E] [DecidableEq E] {H : Matrix E V (ZMod 2)}
    (P : PivotData H) : P.Hinv * P.subH = 1 := P.Hinv_mul_subH

/-- Cardinality of the pivot column set equals `Fintype.card E`. -/
theorem PivotData.card_S {E V : Type*} [Fintype E] [DecidableEq E] {H : Matrix E V (ZMod 2)}
    (P : PivotData H) : P.S.card = Fintype.card E := by
  have h := Fintype.card_congr P.eS
  simpa using h.symm

/-- Cardinality of the non-pivot column set `P.Sᶜ` equals `Fintype.card V - Fintype.card E`. -/
theorem PivotData.card_compl_S {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) :
    P.Sᶜ.card = Fintype.card V - Fintype.card E := by
  rw [Finset.card_compl, P.card_S]

/-- Every matrix `H : Matrix E V (ZMod 2)` with linearly independent rows admits a `PivotData`. -/
theorem exists_pivotData {E V : Type*} [Fintype E] [Finite V] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H) :
    Nonempty (PivotData H) := by
  classical
  let _ := Fintype.ofFinite V
  have hsurj : Function.Surjective H.mulVec := hH.surjective_mulVec
  have hspan_top : Submodule.span (ZMod 2) (Set.range H.col) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    have hmul : H *ᵥ x = ∑ v : V, x v • H.col v := by
      ext e
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' (K := ZMod 2) H.col
  have hspan_a_top : Submodule.span (ZMod 2) (Set.range (H.col ∘ a)) = ⊤ := by
    rw [hspan_a, hspan_top]
  have _ : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ (ZMod 2) (E → ZMod 2) :=
    Module.Basis.mk hli_a (le_of_eq hspan_a_top.symm)
  have hcard_κ : Fintype.card κ = Fintype.card E := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let S : Finset V := Finset.univ.image a
  have hmemS : ∀ k : κ, a k ∈ S := fun k ↦ Finset.mem_image_of_mem a (Finset.mem_univ k)
  let eκS : κ ≃ S := Equiv.ofBijective (fun k ↦ ⟨a k, hmemS k⟩) ⟨
    fun k₁ k₂ h ↦ ha_inj (congrArg Subtype.val h),
    fun ⟨v, hv⟩ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨k, rfl⟩⟩
  let eEκ : E ≃ κ := (Fintype.equivOfCardEq hcard_κ).symm
  let eS : E ≃ S := eEκ.trans eκS
  let subH : Matrix E E (ZMod 2) := Matrix.of fun e₁ e₂ ↦ H e₁ (eS e₂)
  have hli_sub : LinearIndependent (ZMod 2) subH.col := by
    have hcol : subH.col = (H.col ∘ a) ∘ eEκ := by
      ext e₂ e₁
      rfl
    rw [hcol]
    exact hli_a.comp eEκ eEκ.injective
  have hinj : Function.Injective subH.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : ∑ e : E, x e • subH.col e = 0 := by
      ext e₁
      have h1 := congrFun hx e₁
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using h1
    have hzero := Fintype.linearIndependent_iff.mp hli_sub x hsum
    ext e
    exact hzero e
  have hbij : Function.Bijective subH.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let fEquiv := LinearEquiv.ofBijective subH.mulVecLin hbij
  let Hinv : Matrix E E (ZMod 2) := LinearMap.toMatrix' fEquiv.symm.toLinearMap
  have hHinv_lin : Hinv.mulVecLin = fEquiv.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul_right : subH * Hinv = 1 := by
    ext e₁ e₂
    have hlhs : ((subH * Hinv) *ᵥ Pi.single e₂ (1 : ZMod 2)) e₁ = (subH * Hinv) e₁ e₂ := by
      simp [Matrix.mulVec_single]
    rw [← hlhs, ← Matrix.mulVec_mulVec]
    have h1 : subH *ᵥ (Hinv *ᵥ Pi.single e₂ (1 : ZMod 2)) =
        fEquiv (fEquiv.symm (Pi.single e₂ (1 : ZMod 2))) := by
      change subH.mulVecLin (Hinv.mulVecLin (Pi.single e₂ 1)) = _
      rw [hHinv_lin]
      rfl
    rw [h1, fEquiv.apply_symm_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  have hmul_left : Hinv * subH = 1 := by
    ext e₁ e₂
    have hlhs : ((Hinv * subH) *ᵥ Pi.single e₂ (1 : ZMod 2)) e₁ = (Hinv * subH) e₁ e₂ := by
      simp [Matrix.mulVec_single]
    rw [← hlhs, ← Matrix.mulVec_mulVec]
    have h1 : Hinv *ᵥ (subH *ᵥ Pi.single e₂ (1 : ZMod 2)) =
        fEquiv.symm (fEquiv (Pi.single e₂ (1 : ZMod 2))) := by
      change Hinv.mulVecLin (subH.mulVecLin (Pi.single e₂ 1)) = _
      rw [hHinv_lin]
      rfl
    rw [h1, fEquiv.symm_apply_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  exact ⟨⟨S, eS, Hinv, hmul_right, hmul_left⟩⟩

/-- Right inverse of `H.mulVec` supported strictly on the pivot columns `P.S`. -/
def PivotData.liftS {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (y : E → ZMod 2) : V → ZMod 2 :=
  fun v ↦ if hv : v ∈ P.S then (P.Hinv *ᵥ y) (P.eS.symm ⟨v, hv⟩) else 0

/-- `P.liftS y` vanishes outside `P.S`. -/
theorem PivotData.liftS_of_notMem {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (y : E → ZMod 2) {v : V} (hv : v ∉ P.S) :
    P.liftS y v = 0 := by
  simp [PivotData.liftS, hv]

/-- `P.liftS y` at a pivot column `P.eS e` equals `(P.Hinv *ᵥ y) e`. -/
@[simp]
theorem PivotData.liftS_pivot {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (y : E → ZMod 2) (e : E) :
    P.liftS y (P.eS e) = (P.Hinv *ᵥ y) e := by
  simp [PivotData.liftS]

/-- `P.liftS` is a right inverse of `H.mulVec`. -/
@[simp]
theorem PivotData.mulVec_liftS {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (y : E → ZMod 2) :
    H *ᵥ P.liftS y = y := by
  ext e
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∑ v : V, H e v * P.liftS y v = ∑ v ∈ P.S, H e v * P.liftS y v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    simp [P.liftS_of_notMem y hv]
  rw [hsum]
  have hbij : ∑ v ∈ P.S, H e v * P.liftS y v = ∑ e' : E, P.subH e e' * (P.Hinv *ᵥ y) e' := by
    rw [← Finset.sum_coe_sort P.S (fun v ↦ H e v * P.liftS y v)]
    refine (Fintype.sum_equiv P.eS (fun e' ↦ P.subH e e' * (P.Hinv *ᵥ y) e')
      (fun v ↦ H e v.1 * P.liftS y v.1) fun e' ↦ ?_).symm
    simp
  rw [hbij]
  have hmul : (P.subH *ᵥ (P.Hinv *ᵥ y)) e = y e := by
    rw [Matrix.mulVec_mulVec, P.mul_Hinv, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using hmul

/-- Any vector `x : V → ZMod 2` supported on `P.S` is recovered from `H *ᵥ x` via `P.liftS`. -/
theorem PivotData.liftS_mulVec_of_supp {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {H : Matrix E V (ZMod 2)} (P : PivotData H)
    {x : V → ZMod 2} (hx : ∀ v ∉ P.S, x v = 0) : P.liftS (H *ᵥ x) = x := by
  ext v
  by_cases hv : v ∈ P.S
  · obtain ⟨e, he⟩ := P.eS.surjective ⟨v, hv⟩
    have hv_eq : v = (P.eS e).1 := by rw [he]
    rw [hv_eq, P.liftS_pivot]
    have hmul : H *ᵥ x = P.subH *ᵥ (fun e' ↦ x (P.eS e')) := by
      ext e₁
      simp only [Matrix.mulVec, dotProduct]
      have hsum : ∑ u : V, H e₁ u * x u = ∑ u ∈ P.S, H e₁ u * x u := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        simp [hx u hu]
      rw [hsum, ← Finset.sum_coe_sort P.S (fun u ↦ H e₁ u * x u)]
      refine (Fintype.sum_equiv P.eS (fun e' ↦ P.subH e₁ e' * x (P.eS e'))
        (fun u ↦ H e₁ u.1 * x u.1) fun e' ↦ by simp).symm
    rw [hmul, Matrix.mulVec_mulVec, P.Hinv_mul, Matrix.one_mulVec]
  · rw [P.liftS_of_notMem _ hv, hx v hv]

/-- If `x ∈ H.checkedBy` vanishes outside `P.S`, then `x = 0`. -/
theorem PivotData.eq_zero_of_mulVec_eq_zero_of_supp {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] {H : Matrix E V (ZMod 2)} (P : PivotData H)
    {x : V → ZMod 2} (hker : H *ᵥ x = 0) (hx : ∀ v ∉ P.S, x v = 0) : x = 0 := by
  classical
  have h := P.liftS_mulVec_of_supp hx
  rw [hker] at h
  rw [← h]
  ext v
  by_cases hv : v ∈ P.S
  · simp [PivotData.liftS, hv]
  · simp [PivotData.liftS, hv]

/-- Systematic kernel basis vector `y_v ∈ ker H` (from `main.tex:385-392`): for `v ∉ P.S`, its
restriction to `P.Sᶜ` is the standard basis vector at `v`. -/
def PivotData.pivotKerVec {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (v : V) : V → ZMod 2 :=
  Pi.single v 1 + P.liftS (H.col v)

/-- Every `P.pivotKerVec v` lies in `H.checkedBy = ker H`. -/
theorem PivotData.pivotKerVec_mem_checkedBy {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {H : Matrix E V (ZMod 2)} (P : PivotData H) (v : V) :
    P.pivotKerVec v ∈ H.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, PivotData.pivotKerVec, Matrix.mulVec_add, P.mulVec_liftS]
  have hcol : H *ᵥ Pi.single v (1 : ZMod 2) = H.col v := by
    ext e
    simp [Matrix.mulVec_single]
  rw [hcol, fun_zmod2_add_self]

/-- On non-pivot coordinates `u ∉ P.S`, `P.pivotKerVec v u = if u = v then 1 else 0`. -/
theorem PivotData.pivotKerVec_of_notMem {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (v : V) {u : V} (hu : u ∉ P.S) :
    P.pivotKerVec v u = if u = v then 1 else 0 := by
  simp only [PivotData.pivotKerVec, Pi.add_apply, P.liftS_of_notMem _ hu, add_zero,
    Pi.single_apply]

/-- On pivot coordinates `P.eS e`, for `v ∉ P.S`,
`P.pivotKerVec v (P.eS e) = (P.Hinv *ᵥ H.col v) e`. -/
theorem PivotData.pivotKerVec_pivot {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) {v : V} (hv : v ∉ P.S) (e : E) :
    P.pivotKerVec v (P.eS e) = (P.Hinv *ᵥ H.col v) e := by
  have hne : (P.eS e).1 ≠ v := fun h ↦ hv (h ▸ (P.eS e).2)
  simp [PivotData.pivotKerVec, hne]

/-- Every codeword `w ∈ H.checkedBy` expands uniquely in the systematic basis `P.pivotKerVec`. -/
theorem PivotData.eq_sum_pivotKerVec {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {H : Matrix E V (ZMod 2)} (P : PivotData H)
    {w : V → ZMod 2} (hw : w ∈ H.checkedBy) :
    w = ∑ v ∈ P.Sᶜ, w v • P.pivotKerVec v := by
  have hdiff_ker : H *ᵥ (w + ∑ v ∈ P.Sᶜ, w v • P.pivotKerVec v) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hw, zero_add]
    ext e
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    calc ∑ u : V, H e u * ∑ v ∈ P.Sᶜ, w v * P.pivotKerVec v u
        = ∑ u : V, ∑ v ∈ P.Sᶜ, w v * (H e u * P.pivotKerVec v u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ v ∈ P.Sᶜ, w v * (H *ᵥ P.pivotKerVec v) e := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun v _ ↦ by
            rw [Matrix.mem_checkedBy_iff.mp (P.pivotKerVec_mem_checkedBy v)]; simp
  have hdiff_supp : ∀ u ∉ P.S, (w + ∑ v ∈ P.Sᶜ, w v • P.pivotKerVec v) u = 0 := by
    intro u hu
    have hu_mem : u ∈ P.Sᶜ := Finset.mem_compl.mpr hu
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      P.pivotKerVec_of_notMem _ hu]
    rw [Finset.sum_eq_single u]
    · simp [zmod2_add_self]
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro h; exact absurd hu_mem h
  have h0 := P.eq_zero_of_mulVec_eq_zero_of_supp hdiff_ker hdiff_supp
  calc w = (w + ∑ v ∈ P.Sᶜ, w v • P.pivotKerVec v) + ∑ v ∈ P.Sᶜ, w v • P.pivotKerVec v := by
        rw [add_assoc, fun_zmod2_add_self, add_zero]
    _ = ∑ v ∈ P.Sᶜ, w v • P.pivotKerVec v := by rw [h0, zero_add]

/-- Linear equivalence between `H.checkedBy` and functions on the non-pivot coordinates `P.Sᶜ`. -/
def PivotData.kerEquiv {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) :
    H.checkedBy ≃ₗ[ZMod 2] ({v : V // v ∉ P.S} → ZMod 2) :=
  LinearEquiv.ofLinearMap
    { toFun := fun w u ↦ w.1 u.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    { toFun := fun f ↦
        ⟨∑ u : {v : V // v ∉ P.S}, f u • P.pivotKerVec u.1,
          Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (P.pivotKerVec_mem_checkedBy u.1)⟩
      map_add' := fun f g ↦ by
        ext v; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c f ↦ by
        ext v; simp [Finset.mul_sum, mul_assoc] }
    (by
      ext f u
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P.pivotKerVec_of_notMem _ u.2]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; simp [show u.1 ≠ u'.1 from fun h ↦ hu' (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ u) h)
    (by
      ext ⟨w, hw⟩ v
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      have h1 := congrFun (P.eq_sum_pivotKerVec hw) v
      have hsum : (∑ u : {v : V // v ∉ P.S}, w u.1 • P.pivotKerVec u.1) v =
          (∑ u ∈ P.Sᶜ, w u • P.pivotKerVec u) v := by
        simp only [Finset.sum_apply]
        rw [← Finset.sum_coe_sort P.Sᶜ (fun u ↦ (w u • P.pivotKerVec u) v)]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl.symm)
          _ _ fun _ ↦ rfl
      rw [hsum, ← h1])

/-- Systematic row-space basis vector `L_e ∈ im Hᵀ` (from `main.tex:430-437`): on pivot columns
`P.S`, `P.pivotRowVec e` is the standard basis vector at `P.eS e`. -/
def PivotData.pivotRowVec {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (e : E) : V → ZMod 2 :=
  P.Hinv.row e ᵥ* H

/-- `P.pivotRowVec e` belongs to the row space `H.generatedBy`. -/
theorem PivotData.pivotRowVec_mem_generatedBy {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (e : E) :
    P.pivotRowVec e ∈ H.generatedBy :=
  Matrix.mem_generatedBy_iff.mpr ⟨P.Hinv.row e, rfl⟩

/-- Entry formula `P.pivotRowVec e v = (P.Hinv *ᵥ H.col v) e`. -/
theorem PivotData.pivotRowVec_apply {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (e : E) (v : V) :
    P.pivotRowVec e v = (P.Hinv *ᵥ H.col v) e := by
  simp [PivotData.pivotRowVec, Matrix.vecMul, Matrix.mulVec, dotProduct]

/-- On pivot columns `P.eS e'`, `P.pivotRowVec e (P.eS e') = if e = e' then 1 else 0`. -/
theorem PivotData.pivotRowVec_pivot {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (e e' : E) :
    P.pivotRowVec e (P.eS e') = if e = e' then 1 else 0 := by
  rw [P.pivotRowVec_apply]
  have h := congrFun (congrFun P.Hinv_mul e) e'
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using h

/-- On non-pivot columns `v ∉ P.S`, `P.pivotRowVec e v = P.pivotKerVec v (P.eS e)`. -/
theorem PivotData.pivotRowVec_nonpivot {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (e : E) {v : V} (hv : v ∉ P.S) :
    P.pivotRowVec e v = P.pivotKerVec v (P.eS e) := by
  rw [P.pivotRowVec_apply, P.pivotKerVec_pivot hv]

/-- If `a ᵥ* H` vanishes on all pivot columns `P.S`, then `a = 0`. -/
theorem PivotData.eq_zero_of_vecMul_pivot_zero {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) {a : E → ZMod 2}
    (ha : ∀ e : E, (a ᵥ* H) (P.eS e) = 0) : a = 0 := by
  have hsub : a ᵥ* P.subH = 0 := by
    ext e
    simpa [Matrix.vecMul, dotProduct] using ha e
  calc a = a ᵥ* (1 : Matrix E E (ZMod 2)) := (Matrix.vecMul_one a).symm
    _ = a ᵥ* (P.subH * P.Hinv) := by rw [P.mul_Hinv]
    _ = (a ᵥ* P.subH) ᵥ* P.Hinv := (Matrix.vecMul_vecMul a P.subH P.Hinv).symm
    _ = 0 := by rw [hsub, Matrix.zero_vecMul]

/-- Recovering `a` from the pivot entries of `a ᵥ* H`:
`(fun e ↦ (a ᵥ* H) (P.eS e)) ᵥ* P.Hinv = a`. -/
theorem PivotData.vecMul_Hinv_recover {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (a : E → ZMod 2) :
    (fun e ↦ (a ᵥ* H) (P.eS e)) ᵥ* P.Hinv = a := by
  have hsub : (fun e ↦ (a ᵥ* H) (P.eS e)) = a ᵥ* P.subH := by
    ext e; simp [Matrix.vecMul, dotProduct]
  rw [hsub, Matrix.vecMul_vecMul, P.mul_Hinv, Matrix.vecMul_one]

/-- Every element `a ᵥ* H` of `im Hᵀ` is a linear combination of `P.pivotRowVec e` weighted by its
pivot entries `(a ᵥ* H) (P.eS e)`. -/
theorem PivotData.vecMul_eq_sum_pivotRowVec {E V : Type*} [Fintype E] [DecidableEq E]
    {H : Matrix E V (ZMod 2)} (P : PivotData H) (a : E → ZMod 2) :
    a ᵥ* H = ∑ e : E, (a ᵥ* H) (P.eS e) • P.pivotRowVec e := by
  ext v
  let d : E → ZMod 2 := fun e ↦ (a ᵥ* H) (P.eS e)
  calc (a ᵥ* H) v
      = ((d ᵥ* P.Hinv) ᵥ* H) v := by rw [P.vecMul_Hinv_recover a]
    _ = ∑ e : E, d e * P.pivotRowVec e v := by
        calc ∑ e' : E, (d ᵥ* P.Hinv) e' * H e' v
            = ∑ e' : E, ∑ e : E, d e * (P.Hinv e e' * H e' v) := by
                refine Finset.sum_congr rfl fun e' _ ↦ ?_
                simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ = ∑ e : E, d e * ∑ e' : E, P.Hinv e e' * H e' v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ e : E, d e * P.pivotRowVec e v := rfl
    _ = (∑ e : E, (a ᵥ* H) (P.eS e) • P.pivotRowVec e) v := by simp [d]

end PivotDecomposition

/-! ### 2. Lemma 2.2: Dimension, `X`-Distance, and `Z`-Distance -/

section Lemma22

private lemma mem_dbXNormalizer_iff {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) :
    Sum.elim α β ∈ (distanceBalanced C H).xNormalizerCode ↔
      (∀ v : V, (fun q ↦ α (q, v)) ∈ C.xNormalizerCode) ∧
      (∀ (q : Q) (e : E),
        (H *ᵥ fun v ↦ α (q, v)) e + (C.hXᵀ *ᵥ fun j ↦ β (j, e)) q = 0) := by
  rw [CSSCode.mem_xNormalizerCode_iff, distanceBalanced_hZ]
  constructor
  · intro h
    refine ⟨fun v ↦ ?_, fun q e ↦ ?_⟩
    · rw [CSSCode.mem_xNormalizerCode_iff]
      ext k
      have hk := congrFun h (.inl (k, v))
      rwa [dbHZ_mulVec_inl] at hk
    · have hqe := congrFun h (.inr (q, e))
      rwa [dbHZ_mulVec_inr] at hqe
  · rintro ⟨h1, h2⟩
    ext (⟨k, v⟩ | ⟨q, e⟩)
    · rw [dbHZ_mulVec_inl]
      exact congrFun ((CSSCode.mem_xNormalizerCode_iff C _).mp (h1 v)) k
    · rw [dbHZ_mulVec_inr]
      exact h2 q e

private lemma mem_dbXStabilizer_iff {Q C_X C_Z E V : Type*}
    [Fintype C_X] [Fintype V] [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) :
    Sum.elim α β ∈ (distanceBalanced C H).xStabilizerCode ↔
      ∃ c : C_X × V → ZMod 2,
        (∀ q v, α (q, v) = (C.hXᵀ *ᵥ fun j ↦ c (j, v)) q) ∧
        (∀ j e, β (j, e) = (H *ᵥ fun v ↦ c (j, v)) e) := by
  rw [CSSCode.mem_xStabilizerCode_iff, distanceBalanced_hX]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun q v ↦ ?_, fun j e ↦ ?_⟩
    · have h := congrFun hc (.inl (q, v))
      rw [← Matrix.mulVec_transpose, dbHX_transpose_mulVec_inl] at h
      exact h.symm
    · have h := congrFun hc (.inr (j, e))
      rw [← Matrix.mulVec_transpose, dbHX_transpose_mulVec_inr] at h
      exact h.symm
  · rintro ⟨c, hα, hβ⟩
    refine ⟨c, ?_⟩
    ext (⟨q, v⟩ | ⟨j, e⟩)
    · rw [← Matrix.mulVec_transpose, dbHX_transpose_mulVec_inl]
      exact (hα q v).symm
    · rw [← Matrix.mulVec_transpose, dbHX_transpose_mulVec_inr]
      exact (hβ j e).symm

private lemma mem_dbZNormalizer_iff {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) :
    Sum.elim α β ∈ (distanceBalanced C H).zNormalizerCode ↔
      ∀ (j : C_X) (v : V),
        (C.hX *ᵥ fun q ↦ α (q, v)) j + (Hᵀ *ᵥ fun e ↦ β (j, e)) v = 0 := by
  rw [CSSCode.mem_zNormalizerCode_iff, distanceBalanced_hX]
  constructor
  · intro h j v
    have hjv := congrFun h (j, v)
    rwa [dbHX_mulVec_apply] at hjv
  · intro h
    ext ⟨j, v⟩
    rw [dbHX_mulVec_apply]
    exact h j v

private lemma mem_dbZStabilizer_iff {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) :
    Sum.elim α β ∈ (distanceBalanced C H).zStabilizerCode ↔
      ∃ (a : C_Z × V → ZMod 2) (b : Q × E → ZMod 2),
        (∀ q v, α (q, v) = (C.hZᵀ *ᵥ fun k ↦ a (k, v)) q + (Hᵀ *ᵥ fun e ↦ b (q, e)) v) ∧
        (∀ j e, β (j, e) = (C.hX *ᵥ fun q ↦ b (q, e)) j) := by
  rw [CSSCode.mem_zStabilizerCode_iff, distanceBalanced_hZ]
  constructor
  · rintro ⟨ab, hab⟩
    have heq : ab = Sum.elim (ab ∘ Sum.inl) (ab ∘ Sum.inr) := by
      ext (x | y) <;> rfl
    refine ⟨ab ∘ Sum.inl, ab ∘ Sum.inr, fun q v ↦ ?_, fun j e ↦ ?_⟩
    · have h := congrFun hab (.inl (q, v))
      rw [heq, ← Matrix.mulVec_transpose, dbHZ_transpose_mulVec_inl] at h
      exact h.symm
    · have h := congrFun hab (.inr (j, e))
      rw [heq, ← Matrix.mulVec_transpose, dbHZ_transpose_mulVec_inr] at h
      exact h.symm
  · rintro ⟨a, b, hα, hβ⟩
    refine ⟨Sum.elim a b, ?_⟩
    ext (⟨q, v⟩ | ⟨j, e⟩)
    · rw [← Matrix.mulVec_transpose, dbHZ_transpose_mulVec_inl]
      exact (hα q v).symm
    · rw [← Matrix.mulVec_transpose, dbHZ_transpose_mulVec_inr]
      exact (hβ j e).symm

/-- Embedding `u ⊗ w` into the `X`-normalizer of `distanceBalanced C H` for `u ∈ C.xNormalizerCode`
and `w ∈ H.checkedBy`. -/
private lemma outerProd_inl_mem_dbXNormalizer {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    {u : Q → ZMod 2} (hu : u ∈ C.xNormalizerCode) {w : V → ZMod 2} (hw : w ∈ H.checkedBy) :
    Sum.elim (fun p : Q × V ↦ u p.1 * w p.2) (0 : C_X × E → ZMod 2) ∈
      (distanceBalanced C H).xNormalizerCode := by
  rw [mem_dbXNormalizer_iff]
  refine ⟨fun v ↦ ?_, fun q e ↦ ?_⟩
  · rw [CSSCode.mem_xNormalizerCode_iff]
    have hmul : (fun q ↦ u q * w v) = w v • u := by ext q; simp [mul_comm]
    rw [hmul, Matrix.mulVec_smul, (CSSCode.mem_xNormalizerCode_iff C u).mp hu, smul_zero]
  · have hmul : (fun v ↦ u q * w v) = u q • w := by ext v; simp
    rw [hmul, Matrix.mulVec_smul, Matrix.mem_checkedBy_iff.mp hw, smul_zero, Pi.zero_apply,
      zero_add]
    change (C.hXᵀ *ᵥ (0 : C_X → ZMod 2)) q = 0
    simp

/-- Key homological characterization of `C'.xStabilizerCode` inside `C'.xNormalizerCode`:
an element `x = Sum.elim α β ∈ C'.xNormalizerCode` belongs to `C'.xStabilizerCode` iff for every
non-pivot column `u ∉ P.S`, the column `fun q ↦ α (q, u)` belongs to `C.xStabilizerCode`. -/
private lemma mem_dbXStabilizer_iff_nonpivot_cols {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (P : PivotData H)
    {α : Q × V → ZMod 2} {β : C_X × E → ZMod 2}
    (hx : Sum.elim α β ∈ (distanceBalanced C H).xNormalizerCode) :
    Sum.elim α β ∈ (distanceBalanced C H).xStabilizerCode ↔
      ∀ u ∉ P.S, (fun q ↦ α (q, u)) ∈ C.xStabilizerCode := by
  constructor
  · intro hstab u _
    rw [mem_dbXStabilizer_iff] at hstab
    obtain ⟨c, hα, _⟩ := hstab
    rw [CSSCode.mem_xStabilizerCode_iff]
    refine ⟨fun j ↦ c (j, u), ?_⟩
    ext q
    rw [← Matrix.mulVec_transpose]
    exact (hα q u).symm
  · intro hcols
    let c₁ : C_X × V → ZMod 2 := fun p ↦ P.liftS (fun e ↦ β (p.1, e)) p.2
    let α₁ : Q × V → ZMod 2 := fun p ↦ α p + (C.hXᵀ *ᵥ fun j ↦ c₁ (j, p.2)) p.1
    have hα₁_nonpivot : ∀ u ∉ P.S, (fun q ↦ α₁ (q, u)) = fun q ↦ α (q, u) := by
      intro u hu
      ext q
      have hc1 : (fun j ↦ c₁ (j, u)) = 0 := by
        ext j; exact P.liftS_of_notMem _ hu
      simp [α₁, hc1]
    have hker_α₁ : ∀ q : Q, (fun v ↦ α₁ (q, v)) ∈ H.checkedBy := by
      intro q
      rw [Matrix.mem_checkedBy_iff]
      ext e
      have hmul : H *ᵥ (fun v ↦ α₁ (q, v)) =
          (H *ᵥ fun v ↦ α (q, v)) + (H *ᵥ fun v ↦ (C.hXᵀ *ᵥ fun j ↦ c₁ (j, v)) q) :=
        Matrix.mulVec_add _ _ _
      rw [hmul, Pi.add_apply]
      have hswap : (H *ᵥ fun v ↦ (C.hXᵀ *ᵥ fun j ↦ c₁ (j, v)) q) e =
          (C.hXᵀ *ᵥ fun j ↦ β (j, e)) q := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ v : V, H e v * ∑ j : C_X, C.hX j q * c₁ (j, v)
            = ∑ v : V, ∑ j : C_X, C.hX j q * (H e v * c₁ (j, v)) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : C_X, C.hX j q * ∑ v : V, H e v * c₁ (j, v) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ j : C_X, C.hX j q * β (j, e) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hlift := congrFun (P.mulVec_liftS (fun e' ↦ β (j, e'))) e
                simpa [c₁, Matrix.mulVec, dotProduct] using congrArg (C.hX j q * ·) hlift
      rw [hswap]
      exact ((mem_dbXNormalizer_iff C H α β).mp hx).2 q e
    have ha_exists : ∀ u : {v : V // v ∉ P.S},
        ∃ a : C_X → ZMod 2, C.hXᵀ *ᵥ a = fun q ↦ α (q, u.1) := by
      intro u
      have hu := hcols u.1 u.2
      rw [CSSCode.mem_xStabilizerCode_iff] at hu
      obtain ⟨a, ha⟩ := hu
      exact ⟨a, by rwa [Matrix.mulVec_transpose]⟩
    choose a ha using ha_exists
    let c₂ : C_X × V → ZMod 2 := fun p ↦
      ∑ u : {v : V // v ∉ P.S}, a u p.1 * P.pivotKerVec u.1 p.2
    rw [mem_dbXStabilizer_iff]
    refine ⟨c₁ + c₂, fun q v ↦ ?_, fun j e ↦ ?_⟩
    · have hα₁_exp : α₁ (q, v) = (C.hXᵀ *ᵥ fun j ↦ c₂ (j, v)) q := by
        have hexp := congrFun (P.eq_sum_pivotKerVec (hker_α₁ q)) v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
        rw [hexp, ← Finset.sum_coe_sort P.Sᶜ (fun u ↦ α₁ (q, u) * P.pivotKerVec u v)]
        have hsum_eq :
            ∑ u : {x // x ∈ P.Sᶜ}, α₁ (q, u.1) * P.pivotKerVec u.1 v =
            ∑ u : {x : V // x ∉ P.S}, α (q, u.1) * P.pivotKerVec u.1 v := by
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl) _ _ fun u ↦ ?_
          have hq := congrFun (hα₁_nonpivot u.1 (Finset.mem_compl.mp u.2)) q
          rw [hq]; rfl
        rw [hsum_eq]
        simp only [c₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ u : {x : V // x ∉ P.S}, α (q, u.1) * P.pivotKerVec u.1 v
            = ∑ u : {x : V // x ∉ P.S}, (∑ j : C_X, C.hX j q * a u j) * P.pivotKerVec u.1 v := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                have hq := congrFun (ha u) q
                simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
                  congrArg (· * P.pivotKerVec u.1 v) hq.symm
          _ = ∑ u : {x : V // x ∉ P.S}, ∑ j : C_X, C.hX j q * (a u j * P.pivotKerVec u.1 v) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : C_X, C.hX j q * ∑ u : {x : V // x ∉ P.S}, a u j * P.pivotKerVec u.1 v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      have hadd : (fun j ↦ (c₁ + c₂) (j, v)) = (fun j ↦ c₁ (j, v)) + (fun j ↦ c₂ (j, v)) := rfl
      rw [hadd, Matrix.mulVec_add, Pi.add_apply, ← hα₁_exp]
      simp only [α₁]
      rw [add_left_comm, zmod2_add_self, add_zero]
    · have hadd : (fun v ↦ (c₁ + c₂) (j, v)) = (fun v ↦ c₁ (j, v)) + (fun v ↦ c₂ (j, v)) := rfl
      rw [hadd, Matrix.mulVec_add, Pi.add_apply]
      have h1 : (H *ᵥ fun v ↦ c₁ (j, v)) e = β (j, e) :=
        congrFun (P.mulVec_liftS (fun e' ↦ β (j, e'))) e
      have h2 : (H *ᵥ fun v ↦ c₂ (j, v)) e = 0 := by
        simp only [Matrix.mulVec, dotProduct, c₂]
        calc ∑ v : V, H e v * ∑ u : {x : V // x ∉ P.S}, a u j * P.pivotKerVec u.1 v
            = ∑ v : V, ∑ u : {x : V // x ∉ P.S}, a u j * (H e v * P.pivotKerVec u.1 v) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ by ring
          _ = ∑ u : {x : V // x ∉ P.S}, a u j * (H *ᵥ P.pivotKerVec u.1) e := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 0 := Finset.sum_eq_zero fun u _ ↦ by
                rw [Matrix.mem_checkedBy_iff.mp (P.pivotKerVec_mem_checkedBy u.1)]; simp
      rw [h1, h2, add_zero]

/-- **Lemma 2.2, dimension formula** (`\label{DBresults}`, `main.tex:315`, citing Evra–Kaufman–Zémor
Theorem 4.2): if `C` is a commuting CSS code and `H` has independent checks, then
`(distanceBalanced C H).logicalDim = C.logicalDim * Module.finrank (ZMod 2) H.checkedBy`. -/
theorem logicalDim_distanceBalanced {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H) :
    (distanceBalanced C H).logicalDim = C.logicalDim * Module.finrank (ZMod 2) H.checkedBy := by
  obtain ⟨P⟩ := exists_pivotData hH
  have hC' : (distanceBalanced C H).Commutes := distanceBalanced_commutes hC H
  rw [hC'.logicalDim_eq_finrank_xQuotient, hC.logicalDim_eq_finrank_xQuotient,
    P.kerEquiv.finrank_eq, Module.finrank_pi]
  let HQ := C.xNormalizerCode ⧸ C.xStabilizerCode.comap C.xNormalizerCode.subtype
  let HQ' := (distanceBalanced C H).xNormalizerCode ⧸
    (distanceBalanced C H).xStabilizerCode.comap (distanceBalanced C H).xNormalizerCode.subtype
  let qC := Submodule.mkQ (C.xStabilizerCode.comap C.xNormalizerCode.subtype)
  let qC' := Submodule.mkQ ((distanceBalanced C H).xStabilizerCode.comap
    (distanceBalanced C H).xNormalizerCode.subtype)
  have hsum_elim : ∀ z : (Q × V) ⊕ (C_X × E) → ZMod 2,
      Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := fun z ↦ by
    ext (p | p) <;> rfl
  let colMap : (distanceBalanced C H).xNormalizerCode →ₗ[ZMod 2] ({v : V // v ∉ P.S} → HQ) :=
    { toFun := fun x u ↦ qC ⟨fun q ↦ x.1 (.inl (q, u.1)),
        ((mem_dbXNormalizer_iff C H (x.1 ∘ Sum.inl) (x.1 ∘ Sum.inr)).mp
          (by rw [hsum_elim x.1]; exact x.2)).1 u.1⟩
      map_add' := fun x y ↦ by
        ext u
        exact map_add qC
          ⟨fun q ↦ x.1 (.inl (q, u.1)),
            ((mem_dbXNormalizer_iff C H (x.1 ∘ Sum.inl) (x.1 ∘ Sum.inr)).mp
              (by rw [hsum_elim x.1]; exact x.2)).1 u.1⟩
          ⟨fun q ↦ y.1 (.inl (q, u.1)),
            ((mem_dbXNormalizer_iff C H (y.1 ∘ Sum.inl) (y.1 ∘ Sum.inr)).mp
              (by rw [hsum_elim y.1]; exact y.2)).1 u.1⟩
      map_smul' := fun c x ↦ by
        ext u
        exact map_smul qC c
          ⟨fun q ↦ x.1 (.inl (q, u.1)),
            ((mem_dbXNormalizer_iff C H (x.1 ∘ Sum.inl) (x.1 ∘ Sum.inr)).mp
              (by rw [hsum_elim x.1]; exact x.2)).1 u.1⟩ }
  have hker_colMap : (distanceBalanced C H).xStabilizerCode.comap
      (distanceBalanced C H).xNormalizerCode.subtype ≤ LinearMap.ker colMap := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext u
    have hx' : Sum.elim (x.1 ∘ Sum.inl) (x.1 ∘ Sum.inr) ∈
        (distanceBalanced C H).xStabilizerCode := by
      rw [hsum_elim x.1]; exact hx
    have hxn : Sum.elim (x.1 ∘ Sum.inl) (x.1 ∘ Sum.inr) ∈
        (distanceBalanced C H).xNormalizerCode := by
      rw [hsum_elim x.1]; exact x.2
    have hcol := (mem_dbXStabilizer_iff_nonpivot_cols C H P hxn).mp hx' u.1 u.2
    exact (Submodule.Quotient.mk_eq_zero _).mpr hcol
  let Ψ : HQ' →ₗ[ZMod 2] ({v : V // v ∉ P.S} → HQ) :=
    Submodule.liftQ _ colMap hker_colMap
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hcol0 : colMap x = 0 := hy
    have hxn : Sum.elim (x.1 ∘ Sum.inl) (x.1 ∘ Sum.inr) ∈
        (distanceBalanced C H).xNormalizerCode := by
      rw [hsum_elim x.1]; exact x.2
    have hcols : ∀ u ∉ P.S, (fun q ↦ (x.1 ∘ Sum.inl) (q, u)) ∈ C.xStabilizerCode := by
      intro u hu
      have h0 : colMap x ⟨u, hu⟩ = 0 := congrFun hcol0 ⟨u, hu⟩
      exact (Submodule.Quotient.mk_eq_zero
        (C.xStabilizerCode.comap C.xNormalizerCode.subtype)).mp h0
    have hstab := (mem_dbXStabilizer_iff_nonpivot_cols C H P hxn).mpr hcols
    rw [hsum_elim x.1] at hstab
    exact (Submodule.Quotient.mk_eq_zero _).mpr hstab
  have hΨ_surj : Function.Surjective Ψ := by
    intro f
    have hrep : ∀ u : {v : V // v ∉ P.S}, ∃ x : C.xNormalizerCode, qC x = f u :=
      fun u ↦ Submodule.Quotient.mk_surjective _ (f u)
    choose g hg using hrep
    let α : Q × V → ZMod 2 := fun p ↦ ∑ u : {v : V // v ∉ P.S}, (g u).1 p.1 * P.pivotKerVec u.1 p.2
    have hmem : Sum.elim α (0 : C_X × E → ZMod 2) ∈ (distanceBalanced C H).xNormalizerCode := by
      have hsum_eq : Sum.elim α (0 : C_X × E → ZMod 2) =
          ∑ u : {v : V // v ∉ P.S},
            Sum.elim (fun p : Q × V ↦ (g u).1 p.1 * P.pivotKerVec u.1 p.2) 0 := by
        ext (⟨q, v⟩ | ⟨j, e⟩) <;> simp [α]
      rw [hsum_eq]
      exact Submodule.sum_mem _ fun u _ ↦
        outerProd_inl_mem_dbXNormalizer C H (g u).2 (P.pivotKerVec_mem_checkedBy u.1)
    refine ⟨qC' ⟨Sum.elim α 0, hmem⟩, ?_⟩
    ext u
    change qC ⟨fun q ↦ α (q, u.1), _⟩ = f u
    have hcol : (fun q ↦ α (q, u.1)) = (g u).1 := by
      ext q
      simp only [α, P.pivotKerVec_of_notMem _ u.2]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'
        simp [show u.1 ≠ u'.1 from fun h ↦ hu' (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hsub : (⟨fun q ↦ α (q, u.1),
        ((mem_dbXNormalizer_iff C H (Sum.elim α 0 ∘ Sum.inl) (Sum.elim α 0 ∘ Sum.inr)).mp
          (by rwa [hsum_elim])).1 u.1⟩ : C.xNormalizerCode) = g u := Subtype.ext hcol
    rw [hsub, hg u]
  have hequiv : HQ' ≃ₗ[ZMod 2] ({v : V // v ∉ P.S} → HQ) :=
    LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  rw [hequiv.finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rfl

/-- A finite nontrivial binary linear code attains its minimum Hamming distance on a nonzero
codeword. -/
private lemma exists_nonzero_mem_hammingNorm_eq_hammingMinDist {V : Type*} [Fintype V]
    {W : Submodule (ZMod 2) (V → ZMod 2)} (hW : 0 < Module.finrank (ZMod 2) W) :
    ∃ w ∈ W, w ≠ 0 ∧ hammingNorm w = (W : Set (V → ZMod 2)).hammingMinDist := by
  have hnt : (W : Set (V → ZMod 2)).Nontrivial := by
    have hne : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hW
      exact lt_irrefl 0 hW
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨w, hw, 0, Submodule.zero_mem W, hw0⟩
  let S : Set ℕ := {d | ∃ x ∈ (W : Set (V → ZMod 2)), ∃ y ∈ (W : Set (V → ZMod 2)),
    x ≠ y ∧ hammingDist x y = d}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    exact ⟨hammingDist x y, x, hx, y, hy, hxy, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hS_ne
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := hmem
  refine ⟨x + y, W.add_mem hx hy, ?_, ?_⟩
  · intro h0
    apply hxy
    calc x = (x + y) + y := by rw [add_assoc, fun_zmod2_add_self, add_zero]
      _ = y := by rw [h0, zero_add]
  · rw [Set.hammingMinDist_def, ← hdist, hammingDist_eq_hammingNorm_add]

/-- Every nonzero codeword of a linear code has weight at least its minimum distance. -/
private lemma hammingMinDist_le_hammingNorm {V : Type*} [Fintype V]
    {W : Submodule (ZMod 2) (V → ZMod 2)} {w : V → ZMod 2} (hw : w ∈ W) (hw0 : w ≠ 0) :
    (W : Set (V → ZMod 2)).hammingMinDist ≤ hammingNorm w := by
  have h := Set.hammingMinDist_le (C := (W : Set (V → ZMod 2))) hw (Submodule.zero_mem W) hw0
  simpa [hammingDist_zero_right] using h

/-- A commuting CSS code with `0 < C.logicalDim` attains `C.xDist` on a logical `X`-operator. -/
private lemma exists_mem_xNormalizer_sdiff_hammingNorm_eq_xDist {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z}
    (hC : C.Commutes) (hk : 0 < C.logicalDim) :
    ∃ u ∈ C.xNormalizerCode, u ∉ C.xStabilizerCode ∧ hammingNorm u = C.xDist := by
  have hne : ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode).Nonempty :=
    hC.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos.mpr hk
  let T : Set ℕ := (fun v : Q → ZMod 2 ↦ hammingNorm v) ''
    ((C.xNormalizerCode : Set (Q → ZMod 2)) \ C.xStabilizerCode)
  have hT_ne : T.Nonempty := hne.image _
  have hmem : sInf T ∈ T := Nat.sInf_mem hT_ne
  obtain ⟨u, ⟨huN, huS⟩, huwt⟩ := hmem
  refine ⟨u, huN, huS, ?_⟩
  have hle : C.xDist ≤ hammingNorm u := by
    have h1 : C.xDistENat ≤ (hammingNorm u : ℕ∞) := CSSCode.xDistENat_le_hammingNorm huN huS
    rw [CSSCode.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk)] at h1
    exact_mod_cast h1
  have hge : hammingNorm u ≤ C.xDist := by
    rw [show hammingNorm u = sInf T from huwt]
    have h1 : ((sInf T : ℕ) : ℕ∞) ≤ C.xDistENat := by
      rw [CSSCode.le_xDistENat_iff]
      intro v hvN hvS
      have hmemT : hammingNorm v ∈ T := ⟨v, ⟨hvN, hvS⟩, rfl⟩
      exact_mod_cast Nat.sInf_le hmemT
    rw [CSSCode.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk)] at h1
    exact_mod_cast h1
  exact le_antisymm hge hle

/-- **Lemma 2.2, `X`-distance in `ℕ∞`** (`\label{DBresults}`, `main.tex:316`, citing
Evra–Kaufman–Zémor Theorem 4.2): if `C.Commutes`, `HasIndependentChecks H`, `0 < C.logicalDim`,
and `0 < Module.finrank (ZMod 2) H.checkedBy`, then `(distanceBalanced C H).xDistENat` equals
`(C.xDist * (H.checkedBy : Set (V → ZMod 2)).hammingMinDist : ℕ)`. -/
theorem xDistENat_distanceBalanced {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H)
    (hk : 0 < C.logicalDim) (hHdim : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (distanceBalanced C H).xDistENat =
      ((C.xDist * (H.checkedBy : Set (V → ZMod 2)).hammingMinDist : ℕ) : ℕ∞) := by
  obtain ⟨P⟩ := exists_pivotData hH
  set dH : ℕ := (H.checkedBy : Set (V → ZMod 2)).hammingMinDist
  apply le_antisymm
  · obtain ⟨u, huN, huS, huwt⟩ := exists_mem_xNormalizer_sdiff_hammingNorm_eq_xDist hC hk
    obtain ⟨w, hw, hw0, hwwt⟩ := exists_nonzero_mem_hammingNorm_eq_hammingMinDist hHdim
    let x : (Q × V) ⊕ (C_X × E) → ZMod 2 := Sum.elim (fun p ↦ u p.1 * w p.2) 0
    have hxN : x ∈ (distanceBalanced C H).xNormalizerCode :=
      outerProd_inl_mem_dbXNormalizer C H huN hw
    have hxS : x ∉ (distanceBalanced C H).xStabilizerCode := by
      intro hstab
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hw0
      have hv₀1 : w v₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hv₀
      rw [mem_dbXStabilizer_iff] at hstab
      obtain ⟨c, hα, _⟩ := hstab
      apply huS
      rw [CSSCode.mem_xStabilizerCode_iff]
      refine ⟨fun j ↦ c (j, v₀), ?_⟩
      ext q
      have hq := hα q v₀
      rw [hv₀1, mul_one, Matrix.mulVec_transpose] at hq
      exact hq.symm
    have hwt : hammingNorm x = C.xDist * dH := by
      simp only [x, hammingNorm_sum_elim, hammingNorm_zero, add_zero, hammingNorm_outerProd,
        huwt, hwwt]
      rfl
    have hle := CSSCode.xDistENat_le_hammingNorm hxN hxS
    rwa [hwt] at hle
  · rw [CSSCode.le_xDistENat_iff]
    intro x hxN hxS
    let α : Q × V → ZMod 2 := x ∘ Sum.inl
    let β : C_X × E → ZMod 2 := x ∘ Sum.inr
    have hx_eq : x = Sum.elim α β := by ext (p | p) <;> rfl
    rw [hx_eq] at hxN hxS ⊢
    have hnot_all : ¬ ∀ u ∉ P.S, (fun q ↦ α (q, u)) ∈ C.xStabilizerCode :=
      fun h ↦ hxS ((mem_dbXStabilizer_iff_nonpivot_cols C H P hxN).mpr h)
    push Not at hnot_all
    obtain ⟨u₀, _, hu₀S⟩ := hnot_all
    have hcolN : ∀ v : V, (fun q ↦ α (q, v)) ∈ C.xNormalizerCode :=
      ((mem_dbXNormalizer_iff C H α β).mp hxN).1
    let HQ := C.xNormalizerCode ⧸ C.xStabilizerCode.comap C.xNormalizerCode.subtype
    let qC := Submodule.mkQ (C.xStabilizerCode.comap C.xNormalizerCode.subtype)
    have hy0_ne : qC ⟨fun q ↦ α (q, u₀), hcolN u₀⟩ ≠ 0 := by
      intro h0
      exact hu₀S ((Submodule.Quotient.mk_eq_zero
        (C.xStabilizerCode.comap C.xNormalizerCode.subtype)).mp h0)
    let bHQ := Module.Basis.ofVectorSpace (ZMod 2) HQ
    have hcoord_ne : ∃ i, bHQ.coord i (qC ⟨fun q ↦ α (q, u₀), hcolN u₀⟩) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy0_ne
      apply bHQ.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i₀, hφ⟩ := hcoord_ne
    let φ : HQ →ₗ[ZMod 2] ZMod 2 := bHQ.coord i₀
    let w : V → ZMod 2 := fun v ↦ φ (qC ⟨fun q ↦ α (q, v), hcolN v⟩)
    have hw_ne : w ≠ 0 := fun h0 ↦ hφ (by simpa [w, φ] using congrFun h0 u₀)
    have hw_ker : w ∈ H.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext e
      have hlin : (H *ᵥ w) e =
          φ (qC (∑ v : V, H e v • ⟨fun q ↦ α (q, v), hcolN v⟩)) := by
        rw [map_sum, map_sum]
        simp only [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul, w]
      rw [hlin]
      have hmemS : (∑ v : V, H e v • (⟨fun q ↦ α (q, v), hcolN v⟩ : C.xNormalizerCode)).1 ∈
          C.xStabilizerCode := by
        rw [CSSCode.mem_xStabilizerCode_iff]
        refine ⟨fun j ↦ β (j, e), ?_⟩
        ext q
        have hqe := ((mem_dbXNormalizer_iff C H α β).mp hxN).2 q e
        have hsum : (∑ v : V, H e v • (⟨fun q ↦ α (q, v), hcolN v⟩ : C.xNormalizerCode)).1 q =
            (H *ᵥ fun v ↦ α (q, v)) e := by
          simp [Matrix.mulVec, dotProduct]
        rw [hsum, ← Matrix.mulVec_transpose]
        calc (C.hXᵀ *ᵥ fun j ↦ β (j, e)) q
            = ((H *ᵥ fun v ↦ α (q, v)) e + (C.hXᵀ *ᵥ fun j ↦ β (j, e)) q) +
                (H *ᵥ fun v ↦ α (q, v)) e := by
              rw [add_right_comm, zmod2_add_self, zero_add]
          _ = (H *ᵥ fun v ↦ α (q, v)) e := by rw [hqe, zero_add]
      have hq0 : qC (∑ v : V, H e v • ⟨fun q ↦ α (q, v), hcolN v⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero
          (C.xStabilizerCode.comap C.xNormalizerCode.subtype)).mpr hmemS
      rw [hq0, map_zero]
      rfl
    have hdH_le : dH ≤ hammingNorm w := hammingMinDist_le_hammingNorm hw_ker hw_ne
    have hnat : C.xDist * dH ≤ hammingNorm (Sum.elim α β) := by
      calc C.xDist * dH
          ≤ C.xDist * hammingNorm w := Nat.mul_le_mul_left _ hdH_le
        _ = ∑ _v ∈ Finset.univ.filter fun v : V ↦ w v ≠ 0, C.xDist := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∑ v ∈ Finset.univ.filter fun v : V ↦ w v ≠ 0, hammingNorm (fun q ↦ α (q, v)) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hwv : w v ≠ 0 := (Finset.mem_filter.mp hv).2
            have hnotS : (fun q ↦ α (q, v)) ∉ C.xStabilizerCode := by
              intro hS
              have hq0 : qC ⟨fun q ↦ α (q, v), hcolN v⟩ = 0 :=
                (Submodule.Quotient.mk_eq_zero _).mpr hS
              exact hwv (by simp [w, hq0])
            have hle_e := CSSCode.xDistENat_le_hammingNorm (hcolN v) hnotS
            rw [CSSCode.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk)] at hle_e
            exact_mod_cast hle_e
        _ ≤ ∑ v : V, hammingNorm (fun q ↦ α (q, v)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = hammingNorm α := (hammingNorm_prod_right α).symm
        _ ≤ hammingNorm α + hammingNorm β := Nat.le_add_right _ _
        _ = hammingNorm (Sum.elim α β) := (hammingNorm_sum_elim α β).symm
    exact_mod_cast hnat

/-- **Lemma 2.2, `X`-distance in `ℕ`** (`\label{DBresults}`, `main.tex:316`, citing
Evra–Kaufman–Zémor Theorem 4.2): unconditionally for any commuting CSS code `C` and any
parity-check matrix `H` with independent checks,
`(distanceBalanced C H).xDist = C.xDist * (H.checkedBy : Set (V → ZMod 2)).hammingMinDist`. -/
theorem xDist_distanceBalanced {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H) :
    (distanceBalanced C H).xDist =
      C.xDist * (H.checkedBy : Set (V → ZMod 2)).hammingMinDist := by
  by_cases hk : 0 < C.logicalDim
  · by_cases hHdim : 0 < Module.finrank (ZMod 2) H.checkedBy
    · rw [CSSCode.xDist_def, xDistENat_distanceBalanced hC hH hk hHdim]; rfl
    · have hH0 : Module.finrank (ZMod 2) H.checkedBy = 0 := by omega
      have hbot : H.checkedBy = ⊥ := Submodule.finrank_eq_zero.mp hH0
      have hd0 : (H.checkedBy : Set (V → ZMod 2)).hammingMinDist = 0 := by
        rw [Set.hammingMinDist_eq_zero_iff, hbot]
        exact Set.subsingleton_singleton
      have hdim0 : (distanceBalanced C H).logicalDim = 0 := by
        rw [logicalDim_distanceBalanced hC hH, hH0, mul_zero]
      have hC' : (distanceBalanced C H).Commutes := distanceBalanced_commutes hC H
      have htop : (distanceBalanced C H).xDistENat = ⊤ := by
        rw [CSSCode.xDistENat_eq_top_iff, ← Set.not_nonempty_iff_eq_empty,
          hC'.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos]
        omega
      rw [CSSCode.xDist_def, htop, hd0, mul_zero]; rfl
  · have hk0 : C.logicalDim = 0 := by omega
    have hdim0 : (distanceBalanced C H).logicalDim = 0 := by
      rw [logicalDim_distanceBalanced hC hH, hk0, zero_mul]
    have hC' : (distanceBalanced C H).Commutes := distanceBalanced_commutes hC H
    have htopC : C.xDistENat = ⊤ := by
      rw [CSSCode.xDistENat_eq_top_iff, ← Set.not_nonempty_iff_eq_empty,
        hC.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos]
      omega
    have htopC' : (distanceBalanced C H).xDistENat = ⊤ := by
      rw [CSSCode.xDistENat_eq_top_iff, ← Set.not_nonempty_iff_eq_empty,
        hC'.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos]
      omega
    rw [CSSCode.xDist_def, CSSCode.xDist_def, htopC, htopC']; simp

/-- Contracting a `Z`-normalizer `(α, β)` of `distanceBalanced C H` with any codeword
`w ∈ H.checkedBy` produces a `Z`-normalizer of `C`. -/
private lemma contract_mem_zNormalizer {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    {α : Q × V → ZMod 2} {β : C_X × E → ZMod 2}
    (hz : Sum.elim α β ∈ (distanceBalanced C H).zNormalizerCode)
    {w : V → ZMod 2} (hw : w ∈ H.checkedBy) :
    (fun q ↦ ∑ v : V, w v * α (q, v)) ∈ C.zNormalizerCode := by
  rw [CSSCode.mem_zNormalizerCode_iff]
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hswap : ∑ q : Q, C.hX j q * ∑ v : V, w v * α (q, v) =
      ∑ v : V, w v * (C.hX *ᵥ fun q ↦ α (q, v)) j := by
    calc ∑ q : Q, C.hX j q * ∑ v : V, w v * α (q, v)
        = ∑ q : Q, ∑ v : V, w v * (C.hX j q * α (q, v)) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ v : V, w v * ∑ q : Q, C.hX j q * α (q, v) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ v : V, w v * (C.hX *ᵥ fun q ↦ α (q, v)) j := rfl
  rw [hswap]
  have hrel : ∀ v : V, (C.hX *ᵥ fun q ↦ α (q, v)) j = (Hᵀ *ᵥ fun e ↦ β (j, e)) v := fun v ↦ by
    have hv := (mem_dbZNormalizer_iff C H α β).mp hz j v
    calc (C.hX *ᵥ fun q ↦ α (q, v)) j
        = ((C.hX *ᵥ fun q ↦ α (q, v)) j + (Hᵀ *ᵥ fun e ↦ β (j, e)) v) +
            (Hᵀ *ᵥ fun e ↦ β (j, e)) v := by
          rw [add_assoc, zmod2_add_self, add_zero]
      _ = (Hᵀ *ᵥ fun e ↦ β (j, e)) v := by rw [hv, zero_add]
  simp_rw [hrel]
  calc ∑ v : V, w v * (Hᵀ *ᵥ fun e ↦ β (j, e)) v
      = ∑ v : V, w v * ∑ e : E, H e v * β (j, e) := rfl
    _ = ∑ e : E, β (j, e) * ∑ v : V, H e v * w v := by
          calc ∑ v : V, w v * ∑ e : E, H e v * β (j, e)
              = ∑ v : V, ∑ e : E, β (j, e) * (H e v * w v) := by
                  refine Finset.sum_congr rfl fun v _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun e _ ↦ by ring
            _ = ∑ e : E, β (j, e) * ∑ v : V, H e v * w v := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ e : E, β (j, e) * (H *ᵥ w) e := rfl
    _ = 0 := by
          rw [Matrix.mem_checkedBy_iff.mp hw]
          simp

/-- Contracting a `Z`-normalizer `(α, β)` with `P.pivotKerVec u` (`u ∉ P.S`) detects membership
in `C'.zStabilizerCode`: if every such contraction lies in `C.zStabilizerCode`, then
`(α, β) ∈ C'.zStabilizerCode`. -/
private lemma mem_dbZStabilizer_of_contract_nonpivot {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    (H : Matrix E V (ZMod 2)) (P : PivotData H) {α : Q × V → ZMod 2} {β : C_X × E → ZMod 2}
    (hz : Sum.elim α β ∈ (distanceBalanced C H).zNormalizerCode)
    (hcon : ∀ u ∉ P.S, (fun q ↦ ∑ v : V, P.pivotKerVec u v * α (q, v)) ∈ C.zStabilizerCode) :
    Sum.elim α β ∈ (distanceBalanced C H).zStabilizerCode := by
  let b : Q × E → ZMod 2 := fun p ↦ ((fun e' ↦ α (p.1, P.eS e')) ᵥ* P.Hinv) p.2
  have hb_pivot : ∀ q : Q, ∀ e₀ : E, (Hᵀ *ᵥ fun e ↦ b (q, e)) (P.eS e₀) = α (q, P.eS e₀) := by
    intro q e₀
    rw [Matrix.mulVec_transpose]
    have h1 : (fun e ↦ b (q, e)) = (fun e' ↦ α (q, P.eS e')) ᵥ* P.Hinv := rfl
    rw [h1]
    have h2 : (((fun e' ↦ α (q, P.eS e')) ᵥ* P.Hinv) ᵥ* H) (P.eS e₀) =
        (((fun e' ↦ α (q, P.eS e')) ᵥ* P.Hinv) ᵥ* P.subH) e₀ := by
      simp [Matrix.vecMul, dotProduct]
    rw [h2, Matrix.vecMul_vecMul, P.Hinv_mul, Matrix.vecMul_one]
  have hb_nonpivot : ∀ q : Q, ∀ u ∉ P.S,
      (Hᵀ *ᵥ fun e ↦ b (q, e)) u =
        ∑ e' : E, α (q, P.eS e') * P.pivotKerVec u (P.eS e') := by
    intro q u hu
    rw [Matrix.mulVec_transpose]
    simp only [b, Matrix.vecMul, dotProduct]
    calc ∑ e : E, (∑ e' : E, α (q, P.eS e') * P.Hinv e' e) * H e u
        = ∑ e : E, ∑ e' : E, α (q, P.eS e') * (P.Hinv e' e * H e u) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e' _ ↦ by ring
      _ = ∑ e' : E, α (q, P.eS e') * ∑ e : E, P.Hinv e' e * H e u := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ e' : E, α (q, P.eS e') * P.pivotKerVec u (P.eS e') := by
            refine Finset.sum_congr rfl fun e' _ ↦ ?_
            rw [P.pivotKerVec_pivot hu]
            rfl
  let α' : Q × V → ZMod 2 := fun p ↦ α p + (Hᵀ *ᵥ fun e ↦ b (p.1, e)) p.2
  let β' : C_X × E → ZMod 2 := fun p ↦ β p + (C.hX *ᵥ fun q ↦ b (q, p.2)) p.1
  have hshift_stab :
      Sum.elim (fun p : Q × V ↦ (Hᵀ *ᵥ fun e ↦ b (p.1, e)) p.2)
               (fun p : C_X × E ↦ (C.hX *ᵥ fun q ↦ b (q, p.2)) p.1) ∈
        (distanceBalanced C H).zStabilizerCode := by
    rw [mem_dbZStabilizer_iff]
    refine ⟨0, b, fun q v ↦ ?_, fun j e ↦ rfl⟩
    have h0 : (C.hZᵀ *ᵥ (0 : C_Z → ZMod 2)) q = 0 := by simp
    change (Hᵀ *ᵥ fun e ↦ b (q, e)) v =
      (C.hZᵀ *ᵥ (0 : C_Z → ZMod 2)) q + (Hᵀ *ᵥ fun e ↦ b (q, e)) v
    rw [h0, zero_add]
  have hshift_norm :
      Sum.elim (fun p : Q × V ↦ (Hᵀ *ᵥ fun e ↦ b (p.1, e)) p.2)
               (fun p : C_X × E ↦ (C.hX *ᵥ fun q ↦ b (q, p.2)) p.1) ∈
        (distanceBalanced C H).zNormalizerCode :=
    (distanceBalanced_commutes hC H).zStabilizerCode_le_zNormalizerCode hshift_stab
  have hz' : Sum.elim α' β' ∈ (distanceBalanced C H).zNormalizerCode := by
    have heq : Sum.elim α' β' = Sum.elim α β +
        Sum.elim (fun p : Q × V ↦ (Hᵀ *ᵥ fun e ↦ b (p.1, e)) p.2)
                 (fun p : C_X × E ↦ (C.hX *ᵥ fun q ↦ b (q, p.2)) p.1) := by
      ext (p | p) <;> rfl
    rw [heq]
    exact Submodule.add_mem _ hz hshift_norm
  have hα'_pivot : ∀ q : Q, ∀ v ∈ P.S, α' (q, v) = 0 := by
    intro q v hv
    obtain ⟨e₀, he₀⟩ := P.eS.surjective ⟨v, hv⟩
    have hv_eq : v = (P.eS e₀).1 := by rw [he₀]
    rw [hv_eq]
    simp only [α', hb_pivot q e₀, zmod2_add_self]
  have hβ'_zero : β' = 0 := by
    ext ⟨j, e⟩
    have hzero : (fun e' ↦ β' (j, e')) = 0 := by
      apply P.eq_zero_of_vecMul_pivot_zero
      intro e₀
      have hjv := (mem_dbZNormalizer_iff C H α' β').mp hz' j (P.eS e₀)
      have hcol0 : (fun q ↦ α' (q, P.eS e₀)) = 0 := by
        ext q; exact hα'_pivot q (P.eS e₀) (P.eS e₀).2
      rw [hcol0, Matrix.mulVec_zero, Pi.zero_apply, zero_add, Matrix.mulVec_transpose] at hjv
      exact hjv
    exact congrFun hzero e
  have hα'_nonpivot : ∀ u ∉ P.S, ∀ q : Q,
      α' (q, u) = ∑ v : V, P.pivotKerVec u v * α (q, v) := by
    intro u hu q
    have hsplit : ∑ v : V, P.pivotKerVec u v * α (q, v) =
        (∑ v ∈ P.S, P.pivotKerVec u v * α (q, v)) +
        (∑ v ∈ P.Sᶜ, P.pivotKerVec u v * α (q, v)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hS : ∑ v ∈ P.S, P.pivotKerVec u v * α (q, v) =
        ∑ e' : E, α (q, P.eS e') * P.pivotKerVec u (P.eS e') := by
      rw [← Finset.sum_coe_sort P.S (fun v ↦ P.pivotKerVec u v * α (q, v))]
      refine (Fintype.sum_equiv P.eS
        (fun e' ↦ α (q, P.eS e') * P.pivotKerVec u (P.eS e'))
        (fun v ↦ P.pivotKerVec u v.1 * α (q, v.1)) fun e' ↦ mul_comm _ _).symm
    have hSc : ∑ v ∈ P.Sᶜ, P.pivotKerVec u v * α (q, v) = α (q, u) := by
      rw [Finset.sum_eq_single u]
      · simp [P.pivotKerVec_of_notMem _ hu]
      · intro v hv hvu
        simp [P.pivotKerVec_of_notMem _ (Finset.mem_compl.mp hv), hvu]
      · intro h; exact absurd (Finset.mem_compl.mpr hu) h
    rw [hsplit, hS, hSc, add_comm]
    simp only [α', hb_nonpivot q u hu]
  have ha_exists : ∀ u : {v : V // v ∉ P.S},
      ∃ a : C_Z → ZMod 2, C.hZᵀ *ᵥ a = fun q ↦ α' (q, u.1) := by
    intro u
    have hu := hcon u.1 u.2
    rw [CSSCode.mem_zStabilizerCode_iff] at hu
    obtain ⟨a, ha⟩ := hu
    refine ⟨a, ?_⟩
    ext q
    rw [hα'_nonpivot u.1 u.2 q, Matrix.mulVec_transpose, ha]
  choose a ha using ha_exists
  let aFull : C_Z × V → ZMod 2 := fun p ↦ if hp : p.2 ∈ P.S then 0 else a ⟨p.2, hp⟩ p.1
  rw [mem_dbZStabilizer_iff]
  refine ⟨aFull, b, fun q v ↦ ?_, fun j e ↦ ?_⟩
  · have hα'_eq : α' (q, v) = (C.hZᵀ *ᵥ fun k ↦ aFull (k, v)) q := by
      by_cases hv : v ∈ P.S
      · have h0 : (fun k ↦ aFull (k, v)) = 0 := by ext k; simp [aFull, hv]
        rw [h0, Matrix.mulVec_zero, Pi.zero_apply, hα'_pivot q v hv]
      · have heq : (fun k ↦ aFull (k, v)) = a ⟨v, hv⟩ := by ext k; simp [aFull, hv]
        rw [heq, ha ⟨v, hv⟩]
    calc α (q, v) = α' (q, v) + (Hᵀ *ᵥ fun e ↦ b (q, e)) v := by
            simp only [α', add_assoc, zmod2_add_self, add_zero]
      _ = (C.hZᵀ *ᵥ fun k ↦ aFull (k, v)) q + (Hᵀ *ᵥ fun e ↦ b (q, e)) v := by rw [hα'_eq]
  · have h0 : β' (j, e) = 0 := congrFun hβ'_zero (j, e)
    calc β (j, e) = β' (j, e) + (C.hX *ᵥ fun q ↦ b (q, e)) j := by
            simp only [β', add_assoc, zmod2_add_self, add_zero]
      _ = (C.hX *ᵥ fun q ↦ b (q, e)) j := by rw [h0, zero_add]

/-- **Lemma 2.2, `Z`-distance in `ℕ∞`** (`\label{DBresults}`, `main.tex:317`, citing
Evra–Kaufman–Zémor Theorem 4.2): if `C` is a commuting CSS code, `H` has independent checks, and
`0 < Module.finrank (ZMod 2) H.checkedBy`, then `(distanceBalanced C H).zDistENat = C.zDistENat`. -/
theorem zDistENat_distanceBalanced {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H)
    (hHdim : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (distanceBalanced C H).zDistENat = C.zDistENat := by
  obtain ⟨P⟩ := exists_pivotData hH
  have hSc_nonempty : P.Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard0 : P.Sᶜ.card = 0 := by simp [hemp]
    rw [P.card_compl_S] at hcard0
    rw [hH.finrank_checkedBy] at hHdim
    omega
  apply le_antisymm
  · rw [CSSCode.le_zDistENat_iff]
    intro u huN huS
    obtain ⟨v₀, hv₀⟩ := hSc_nonempty
    have hv₀_not : v₀ ∉ P.S := Finset.mem_compl.mp hv₀
    let z : (Q × V) ⊕ (C_X × E) → ZMod 2 :=
      Sum.elim (fun p : Q × V ↦ if p.2 = v₀ then u p.1 else 0) 0
    have hzN : z ∈ (distanceBalanced C H).zNormalizerCode := by
      rw [mem_dbZNormalizer_iff]
      intro j v
      have hH0 : (Hᵀ *ᵥ (0 : E → ZMod 2)) v = 0 := by simp
      change (C.hX *ᵥ fun q ↦ if v = v₀ then u q else 0) j + (Hᵀ *ᵥ (0 : E → ZMod 2)) v = 0
      rw [hH0, add_zero]
      by_cases hvv : v = v₀
      · subst hvv
        simpa using congrFun ((CSSCode.mem_zNormalizerCode_iff C u).mp huN) j
      · have h0 : (fun q ↦ if v = v₀ then u q else 0) = 0 := by ext q; simp [hvv]
        rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
    have hzS : z ∉ (distanceBalanced C H).zStabilizerCode := by
      intro hstab
      rw [mem_dbZStabilizer_iff] at hstab
      obtain ⟨a, b, hα, _⟩ := hstab
      apply huS
      rw [CSSCode.mem_zStabilizerCode_iff]
      refine ⟨fun k ↦ ∑ v : V, P.pivotKerVec v₀ v * a (k, v), ?_⟩
      ext q
      have hcon : ∑ v : V, P.pivotKerVec v₀ v * (if v = v₀ then u q else 0) = u q := by
        rw [Finset.sum_eq_single v₀]
        · simp [P.pivotKerVec_of_notMem _ hv₀_not]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ v₀) h
      rw [← hcon]
      simp_rw [hα q]
      simp only [mul_add, Finset.sum_add_distrib]
      have hb0 : ∑ v : V, P.pivotKerVec v₀ v * (Hᵀ *ᵥ fun e ↦ b (q, e)) v = 0 := by
        calc ∑ v : V, P.pivotKerVec v₀ v * ∑ e : E, H e v * b (q, e)
            = ∑ v : V, ∑ e : E, b (q, e) * (H e v * P.pivotKerVec v₀ v) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ = ∑ e : E, b (q, e) * (H *ᵥ P.pivotKerVec v₀) e := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 0 := by
                rw [Matrix.mem_checkedBy_iff.mp (P.pivotKerVec_mem_checkedBy v₀)]
                simp
      rw [hb0, add_zero, ← Matrix.mulVec_transpose]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ k : C_Z, C.hZ k q * ∑ v : V, P.pivotKerVec v₀ v * a (k, v)
          = ∑ k : C_Z, ∑ v : V, P.pivotKerVec v₀ v * (C.hZ k q * a (k, v)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ v : V, P.pivotKerVec v₀ v * ∑ k : C_Z, C.hZ k q * a (k, v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    have hwt : hammingNorm z = hammingNorm u := by
      simp only [z, hammingNorm_sum_elim, hammingNorm_zero, add_zero, hammingNorm_prod_right]
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro v _ hv
        have h0 : (fun q : Q ↦ if v = v₀ then u q else 0) = 0 := by ext q; simp [hv]
        rw [h0, hammingNorm_zero]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    have hle := CSSCode.zDistENat_le_hammingNorm hzN hzS
    rwa [hwt] at hle
  · rw [CSSCode.le_zDistENat_iff]
    intro z hzN hzS
    let α : Q × V → ZMod 2 := z ∘ Sum.inl
    let β : C_X × E → ZMod 2 := z ∘ Sum.inr
    have hz_eq : z = Sum.elim α β := by ext (p | p) <;> rfl
    rw [hz_eq] at hzN hzS ⊢
    have hnot : ¬ ∀ u ∉ P.S,
        (fun q ↦ ∑ v : V, P.pivotKerVec u v * α (q, v)) ∈ C.zStabilizerCode :=
      fun h ↦ hzS (mem_dbZStabilizer_of_contract_nonpivot hC H P hzN h)
    push Not at hnot
    obtain ⟨u₀, _, hu₀S⟩ := hnot
    let uw : Q → ZMod 2 := fun q ↦ ∑ v : V, P.pivotKerVec u₀ v * α (q, v)
    have huwN : uw ∈ C.zNormalizerCode :=
      contract_mem_zNormalizer C H hzN (P.pivotKerVec_mem_checkedBy u₀)
    have hwt : hammingNorm uw ≤ hammingNorm (Sum.elim α β) := by
      calc hammingNorm uw
          = hammingNorm (∑ v : V, fun q : Q ↦ P.pivotKerVec u₀ v * α (q, v)) := by
              congr 1; ext q; simp [uw]
        _ ≤ ∑ v : V, hammingNorm (fun q : Q ↦ P.pivotKerVec u₀ v * α (q, v)) :=
              hammingNorm_sum_le Finset.univ _
        _ ≤ ∑ v : V, hammingNorm (fun q : Q ↦ α (q, v)) :=
              Finset.sum_le_sum fun v _ ↦ hammingNorm_smul_le _ _
        _ = hammingNorm α := (hammingNorm_prod_right α).symm
        _ ≤ hammingNorm α + hammingNorm β := Nat.le_add_right _ _
        _ = hammingNorm (Sum.elim α β) := (hammingNorm_sum_elim α β).symm
    exact (CSSCode.zDistENat_le_hammingNorm huwN hu₀S).trans (by exact_mod_cast hwt)

/-- **Lemma 2.2, `Z`-distance in `ℕ`** (`\label{DBresults}`, `main.tex:317`, citing
Evra–Kaufman–Zémor Theorem 4.2): if `C` is a commuting CSS code, `H` has independent checks, and
`0 < Module.finrank (ZMod 2) H.checkedBy`, then `(distanceBalanced C H).zDist = C.zDist`. -/
theorem zDist_distanceBalanced {Q C_X C_Z E V : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {H : Matrix E V (ZMod 2)} (hH : HasIndependentChecks H)
    (hHdim : 0 < Module.finrank (ZMod 2) H.checkedBy) :
    (distanceBalanced C H).zDist = C.zDist := by
  rw [CSSCode.zDist_def, CSSCode.zDist_def, zDistENat_distanceBalanced hC hH hHdim]

end Lemma22

end Papers.arxiv_2305_00689
