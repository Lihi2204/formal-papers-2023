/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Lalin, Anwesh Ray, "On the
   distribution of eigenvalues in families of Cayley graphs", arXiv:2303.11822v2,
   https://arxiv.org/abs/2303.11822, DOI: https://doi.org/10.1007/s40879-024-00763-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.Graph.Regular

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Cayley Graphs of Odd Cyclic Groups and Their Multiset Spectra

This module formalizes the family $\mathcal{F}_r$ of undirected $r$-regular Cayley multigraphs
(with self-loops when $r$ is odd) over odd cyclic groups $C_n \cong \mathbb{Z}/n\mathbb{Z}$,
their adjacency matrices and characteristic-polynomial spectra, Fourier diagonalization via
Pontryagin characters of $\mathbb{Z}/n\mathbb{Z}$, and the parameterization of spectra by ordered
integer tuples $A_k(n)$ and eigenvalue slices $\mathcal{S}(n, k, m)$.

## Main declarations

* `cayleyGraph`: the undirected Cayley multigraph on `ZMod n` with edges `Sym2 (ZMod n)` for a
  symmetric generating set `S : Finset (ZMod n)`.
* `isRegularOfDegree_cayleyGraph`: `cayleyGraph n S hS` is `S.card`-regular in the sense of
  `Graph.IsRegularOfDegree` (each loop incident at a vertex counts once).
* `cayleyGraph_injective`: distinct symmetric subsets of `ZMod n` yield distinct Cayley graphs.
* `cayleyAdjMatrix`, `cayleySpectrum`: adjacency matrix (counting each undirected loop once) and
  characteristic-polynomial root multiset `((cayleyAdjMatrix n S ℝ).charpoly).roots`.
* `cayleySpectrum_eq_map`: Fourier character diagonalization showing `cayleySpectrum n S` equals the
  multiset of character eigenvalues `cayleyEig n S m` over `m : ZMod n`.
* `iharaDetPoly_eq`, `iharaQuadFactor_eval_root`: three-term Ihara determinant polynomial identity
  over the multiset spectrum and quadratic factor root verification.
* `symmSubsets`, `orderedTuples`, `symmSubsetOfTuple`: bijection between symmetric `r`-element
  subsets of `ZMod n` (odd `n`) and ordered tuples `A_k(n)` where `k = r / 2`.
* `tauSum`, `lambdaEig`, `sliceSet`, `allSlices`, `sliceIntervalSet`, `allSlicesIntervalSet`,
  `probInterval`, `probSlice`: slice parameterization and `(3.2)`/`(3.3)` identifications.
* `erratum_doubled_loop_adj_eigenvalue_gt_deg`, `erratum_laplacian_ne_sub_one_smul_id`,
  `erratum_cayley_eigenvalues_not_distinct`: Section 2.1 statement-discrepancy counterexamples on
  genuine Cayley graphs.

## Source correspondence

Corresponds to `main.tex` Sections 1.1, 2.1, and 3:
* Definition of $\mathcal{F}_r$, height $h$, and $\mathrm{Sp}(X)$ (Section 1.1, Section 2.1).
* Character eigenvalues $\lambda_m(\gamma)$, equation `(3.1)`, $A_k(n)$, $\tau_m(\vec{a})$,
  $\mathcal{S}(n, k, m)$, $\mathcal{S}_I(n, k)$, identifications `(3.2)`, and `(3.3)` (Section 3).

## Formalization Notes

Documents and refutes three Section 2.1 conventions on genuine Cayley graphs:
1. Doubling diagonal loop entries in `A` (`a_{i,i} = 2` for a single loop) yields eigenvalues
   exceeding `r` (witnessed at `n = 5, S = {0, 1, 4}`, `r = 3`, eigenvalue `4 ∉ [-3, 3]`).
2. Defining `Q := D - A` contradicts `Q = (r - 1) Id` for `r`-regular graphs (`K_3` at
   `n = 3, S = {1, 2}`).
3. Character eigenvalues `λ_χ` are not pairwise distinct for `n ≥ 3` (`C_3` at `n = 3, S = {1, 2}`
   has `λ_1 = λ_2 = -1`, set-spectrum size `2 ≠ 3`, and set-product `h_X` degree `4 ≠ 6`).
-/

public section

open Finset Function
open scoped BigOperators Graph Matrix Polynomial

namespace Papers.arxiv_2303_11822

/-! ### 1. Undirected Cayley Multigraphs on `ZMod n` and Regularity -/

section CayleyMultigraph

/-- The undirected Cayley multigraph on `ZMod n` associated to a symmetric subset `S`
(`∀ s ∈ S, -s ∈ S`), with edges modeled as unordered pairs `Sym2 (ZMod n)` so that `0 ∈ S`
yields one undirected self-loop at each vertex. -/
@[expose, nolint defsWithUnderscore]
def cayleyGraph (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    Graph (ZMod n) (Sym2 (ZMod n)) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ x y : ZMod n, e = s(x, y) ∧ x - y ∈ S}
  IsLink e x y := e = s(x, y) ∧ x - y ∈ S
  isLink_symm _ _ := ⟨fun x y h ↦ ⟨h.1.trans Sym2.eq_swap, by simpa using hS (x - y) h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ x y _ _ h h' := by
    have hx : x ∈ s(x, y) := Sym2.mem_mk_left x y
    rw [← h.1, h'.1] at hx
    exact Sym2.mem_iff.mp hx
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional unfolding of `cayleyGraph`. -/
lemma cayleyGraph_def (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    cayleyGraph n S hS =
      { vertexSet := Set.univ
        edgeSet := {e | ∃ x y : ZMod n, e = s(x, y) ∧ x - y ∈ S}
        IsLink := fun e x y ↦ e = s(x, y) ∧ x - y ∈ S
        isLink_symm := fun _ _ ↦
          ⟨fun x y h ↦ ⟨h.1.trans Sym2.eq_swap, by simpa using hS (x - y) h.2⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ x y _ _ h h' ↦ by
          have hx : x ∈ s(x, y) := Sym2.mem_mk_left x y
          rw [← h.1, h'.1] at hx
          exact Sym2.mem_iff.mp hx
        edge_mem_iff_exists_isLink := fun _ ↦ Iff.rfl
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ } := rfl

/-- The vertex set of `cayleyGraph n S hS` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_cayleyGraph (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    V(cayleyGraph n S hS) = Set.univ := rfl

/-- Link characterization for `cayleyGraph n S hS`. -/
@[simp, grind =]
theorem isLink_cayleyGraph_iff (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (e : Sym2 (ZMod n)) (x y : ZMod n) :
    (cayleyGraph n S hS).IsLink e x y ↔ e = s(x, y) ∧ x - y ∈ S := Iff.rfl

/-- Adjacency characterization for `cayleyGraph n S hS`. -/
@[simp, grind =]
theorem adj_cayleyGraph_iff (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (x y : ZMod n) :
    (cayleyGraph n S hS).Adj x y ↔ x - y ∈ S := by
  simp [Graph.Adj]

/-- Loop characterization at vertex `x` in `cayleyGraph n S hS`. -/
@[simp, grind =]
theorem isLoopAt_cayleyGraph_iff (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (e : Sym2 (ZMod n)) (x : ZMod n) :
    (cayleyGraph n S hS).IsLoopAt e x ↔ e = s(x, x) ∧ (0 : ZMod n) ∈ S := by
  simp only [Graph.IsLoopAt, isLink_cayleyGraph_iff, sub_self]

/-- For `[NeZero n]`, `cayleyGraph n S hS` has finitely many edges. -/
theorem finite_edgeSet_cayleyGraph (n : ℕ) [NeZero n] (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) :
    E(cayleyGraph n S hS).Finite :=
  Set.toFinite _

private lemma sym2_mk_sub_injective {n : ℕ} (x : ZMod n) :
    Function.Injective (fun s : ZMod n ↦ s(x, x - s)) := by
  intro s₁ s₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, hs⟩ | ⟨h₁, h₂⟩
  · exact sub_right_injective hs
  · have hs₂ : s₂ = 0 := sub_eq_self.mp h₁.symm
    have hs₁ : s₁ = 0 := sub_eq_self.mp h₂
    exact hs₁.trans hs₂.symm

/-- The incidence set of `x` in `cayleyGraph n S hS` is the injective image of `S` under
`s ↦ s(x, x - s)`. -/
theorem incidenceSet_cayleyGraph_eq (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (x : ZMod n) :
    (cayleyGraph n S hS).incidenceSet x = (fun s ↦ s(x, x - s)) '' (S : Set (ZMod n)) := by
  ext e
  simp only [Graph.mem_incidenceSet, Graph.Inc, isLink_cayleyGraph_iff, Set.mem_image,
    Finset.mem_coe]
  refine ⟨fun ⟨y, he, hmem⟩ ↦ ⟨x - y, hmem, ?_⟩, fun ⟨s, hs, he⟩ ↦ ⟨x - s, he.symm, by simp [hs]⟩⟩
  simpa [sub_sub_cancel] using he.symm

/-- Every undirected Cayley multigraph `cayleyGraph n S hS` is `S.card`-regular in the sense of
`Graph.IsRegularOfDegree` (each undirected edge, including a loop when `0 ∈ S`, counts once). -/
theorem isRegularOfDegree_cayleyGraph (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    (cayleyGraph n S hS).IsRegularOfDegree S.card := by
  rw [Graph.isRegularOfDegree_def]
  intro x _
  rw [incidenceSet_cayleyGraph_eq, (sym2_mk_sub_injective x).encard_image,
    Set.encard_coe_eq_coe_finsetCard]

/-- Two Cayley multigraphs on `ZMod n` coincide only if their generating sets are equal. -/
theorem cayleyGraph_injective {n : ℕ} {S₁ S₂ : Finset (ZMod n)}
    {h₁ : ∀ s ∈ S₁, -s ∈ S₁} {h₂ : ∀ s ∈ S₂, -s ∈ S₂}
    (h : cayleyGraph n S₁ h₁ = cayleyGraph n S₂ h₂) : S₁ = S₂ := by
  ext s
  have hadj : (cayleyGraph n S₁ h₁).Adj s 0 ↔ (cayleyGraph n S₂ h₂).Adj s 0 := by rw [h]
  simpa using hadj

/-- The link edge set between `x` and `y` in `cayleyGraph n S hS` has cardinality `1` if `x - y ∈ S`
and `0` otherwise. -/
theorem ncard_linkEdgeSet_cayleyGraph (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (x y : ZMod n) :
    {e | (cayleyGraph n S hS).IsLink e x y}.ncard = if x - y ∈ S then 1 else 0 := by
  by_cases hxy : x - y ∈ S
  · have hset : {e | (cayleyGraph n S hS).IsLink e x y} = ({s(x, y)} : Set (Sym2 (ZMod n))) := by
      ext e
      simp [hxy]
    simp only [hxy, ↓reduceIte, hset, Set.ncard_singleton]
  · have hset : {e | (cayleyGraph n S hS).IsLink e x y} = ∅ := by
      ext e
      simp [hxy]
    simp only [hxy, ↓reduceIte, hset, Set.ncard_empty]

end CayleyMultigraph

/-! ### 2. Adjacency Matrix, Spectrum Multiset, and Fourier Diagonalization -/

section AdjacencyAndSpectrum

/-- The adjacency matrix of the Cayley graph `(ZMod n, S)` over `R`, with `(x, y)`-entry `1`
if `x - y ∈ S` and `0` otherwise (counting each undirected loop at `x` once). -/
@[expose, nolint defsWithUnderscore]
def cayleyAdjMatrix (n : ℕ) (S : Finset (ZMod n)) (R : Type*) [Zero R] [One R] :
    Matrix (ZMod n) (ZMod n) R :=
  Matrix.of fun x y ↦ if x - y ∈ S then 1 else 0

/-- Definitional unfolding of `cayleyAdjMatrix`. -/
lemma cayleyAdjMatrix_def (n : ℕ) (S : Finset (ZMod n)) (R : Type*) [Zero R] [One R] :
    cayleyAdjMatrix n S R = Matrix.of fun x y ↦ if x - y ∈ S then 1 else 0 := rfl

/-- Entrywise evaluation of `cayleyAdjMatrix`. -/
@[simp, grind =]
theorem cayleyAdjMatrix_apply (n : ℕ) (S : Finset (ZMod n)) (R : Type*) [Zero R] [One R]
    (x y : ZMod n) :
    cayleyAdjMatrix n S R x y = if x - y ∈ S then 1 else 0 := rfl

/-- Each entry of `cayleyAdjMatrix n S ℝ` equals the link-edge multiplicity of `cayleyGraph`. -/
theorem cayleyAdjMatrix_eq_edgeMultiplicity (n : ℕ) (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) (x y : ZMod n) :
    cayleyAdjMatrix n S ℝ x y = ({e | (cayleyGraph n S hS).IsLink e x y}.ncard : ℝ) := by
  rw [cayleyAdjMatrix_apply, ncard_linkEdgeSet_cayleyGraph]
  split_ifs <;> norm_num

/-- When `S` is symmetric, `cayleyAdjMatrix n S R` is a symmetric matrix. -/
theorem isSymm_cayleyAdjMatrix (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (R : Type*) [Zero R] [One R] :
    (cayleyAdjMatrix n S R).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, cayleyAdjMatrix_apply]
  have hiff : y - x ∈ S ↔ x - y ∈ S :=
    ⟨fun h ↦ by simpa using hS (y - x) h, fun h ↦ by simpa using hS (x - y) h⟩
  simp [hiff]

/-- Over `ℝ`, `cayleyAdjMatrix n S ℝ` is Hermitian when `S` is symmetric. -/
theorem isHermitian_cayleyAdjMatrix (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    (cayleyAdjMatrix n S ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_cayleyAdjMatrix n S hS ℝ

/-- The spectrum multiset `Sp(X)` of the Cayley graph `(ZMod n, S)`, given by the roots of
the characteristic polynomial of `cayleyAdjMatrix n S ℝ` counted with multiplicity. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cayleySpectrum (n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Multiset ℝ :=
  (cayleyAdjMatrix n S ℝ).charpoly.roots

/-- Definitional unfolding of `cayleySpectrum`. -/
lemma cayleySpectrum_def (n : ℕ) [NeZero n] (S : Finset (ZMod n)) :
    cayleySpectrum n S = (cayleyAdjMatrix n S ℝ).charpoly.roots := rfl

/-- Complex additive character `χ_m : ZMod n → ℂ` sending `x` to `exp(2π i m x / n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cayleyChar (n : ℕ) [NeZero n] (m : ZMod n) : AddChar (ZMod n) ℂ :=
  AddChar.circleEquivComplex (AddChar.zmod n m)

/-- Definitional unfolding of `cayleyChar`. -/
lemma cayleyChar_def (n : ℕ) [NeZero n] (m : ZMod n) :
    cayleyChar n m = AddChar.circleEquivComplex (AddChar.zmod n m) := rfl

/-- Evaluation of `cayleyChar n m` at `x : ZMod n` via `m.val` and `x.val`. -/
theorem cayleyChar_apply (n : ℕ) [NeZero n] (m x : ZMod n) :
    cayleyChar n m x =
      Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) * (x.val : ℂ) / (n : ℂ))) := by
  have hm : ((m.val : ℤ) : ZMod n) = m := by norm_cast; exact ZMod.natCast_zmod_val m
  have hx : ((x.val : ℤ) : ZMod n) = x := by norm_cast; exact ZMod.natCast_zmod_val x
  rw [cayleyChar_def]
  change ((AddChar.zmod n m x : Circle) : ℂ) = _
  conv_lhs => rw [← hm, ← hx, AddChar.zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Real part of `cayleyChar n m x`. -/
theorem cayleyChar_re (n : ℕ) [NeZero n] (m x : ZMod n) :
    (cayleyChar n m x).re = Real.cos (2 * Real.pi * (m.val : ℝ) * (x.val : ℝ) / (n : ℝ)) := by
  rw [cayleyChar_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((m.val : ℂ) * (x.val : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (m.val : ℝ) * (x.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Character eigenvalue `λ_m(X) = ∑ s ∈ S, cos(2π m s / n)` associated to `cayleyChar n m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cayleyEig (n : ℕ) (S : Finset (ZMod n)) (m : ZMod n) : ℝ :=
  ∑ s ∈ S, Real.cos (2 * Real.pi * (m.val : ℝ) * (s.val : ℝ) / (n : ℝ))

/-- Definitional unfolding of `cayleyEig`. -/
lemma cayleyEig_def (n : ℕ) (S : Finset (ZMod n)) (m : ZMod n) :
    cayleyEig n S m = ∑ s ∈ S, Real.cos (2 * Real.pi * (m.val : ℝ) * (s.val : ℝ) / (n : ℝ)) :=
  rfl

/-- Every character `cayleyChar n m` is an eigenvector of `cayleyAdjMatrix n S ℂ` with real
eigenvalue `cayleyEig n S m` when `S` is symmetric. -/
theorem cayleyAdjMatrix_mulVec_cayleyChar (n : ℕ) [NeZero n] (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) (m : ZMod n) :
    cayleyAdjMatrix n S ℂ *ᵥ ⇑(cayleyChar n m) = (cayleyEig n S m : ℂ) • ⇑(cayleyChar n m) := by
  ext x
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have heq_sub :
      ∑ y : ZMod n, cayleyAdjMatrix n S ℂ x y * cayleyChar n m y =
        ∑ s ∈ S, cayleyChar n m (x - s) := by
    rw [← Equiv.sum_comp (Equiv.subLeft x)]
    simp only [Equiv.subLeft_apply]
    have hite : ∀ s : ZMod n,
        cayleyAdjMatrix n S ℂ x (x - s) * cayleyChar n m (x - s) =
          if s ∈ S then cayleyChar n m (x - s) else 0 := fun s ↦ by
      rw [cayleyAdjMatrix_apply, sub_sub_cancel]
      split_ifs
      · exact one_mul _
      · exact zero_mul _
    simp_rw [hite]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_neg : ∑ s ∈ S, cayleyChar n m (x - s) =
      (∑ s ∈ S, cayleyChar n m s) * cayleyChar n m x := by
    have hmul : ∀ s ∈ S, cayleyChar n m (x - s) = cayleyChar n m (-s) * cayleyChar n m x :=
      fun s _ ↦ by rw [sub_eq_neg_add, (cayleyChar n m).map_add_eq_mul]
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul]
    congr 1
    exact Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hS s hs)
      (fun _ _ _ _ h ↦ neg_injective h) (fun s hs ↦ ⟨-s, hS s hs, neg_neg s⟩)
      fun _ _ ↦ rfl
  have him : (∑ s ∈ S, cayleyChar n m s).im = 0 := by
    rw [Complex.im_sum]
    have hneg : ∑ s ∈ S, (cayleyChar n m s).im = -∑ s ∈ S, (cayleyChar n m s).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hS s hs)
        (fun _ _ _ _ h ↦ neg_injective h) (fun s hs ↦ ⟨-s, hS s hs, neg_neg s⟩)
        fun s _ ↦ ?_
      have hconj : cayleyChar n m (-s) = starRingEnd ℂ (cayleyChar n m s) := by
        rw [cayleyChar_def]
        change ((AddChar.zmod n m (-s) : Circle) : ℂ) =
          starRingEnd ℂ ((AddChar.zmod n m s : Circle) : ℂ)
        rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
      rw [hconj, Complex.conj_im, neg_neg]
    linarith
  have hsum_real : ∑ s ∈ S, cayleyChar n m s = (cayleyEig n S m : ℂ) := by
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re, cayleyEig_def]
      exact Finset.sum_congr rfl fun s _ ↦ cayleyChar_re n m s
    · simpa [Complex.im_sum] using him
  rw [heq_sub, hsum_neg, hsum_real]

private lemma cayleyAdjMatrix_map_ofReal (n : ℕ) (S : Finset (ZMod n)) :
    (cayleyAdjMatrix n S ℝ).map (algebraMap ℝ ℂ) = cayleyAdjMatrix n S ℂ := by
  ext x y
  simp only [Matrix.map_apply, cayleyAdjMatrix_apply]
  split_ifs <;> simp

private lemma fourier_conj_cayleyAdjMatrix (n : ℕ) [NeZero n] (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) :
    ∃ P Q : Matrix (ZMod n) (ZMod n) ℂ,
      Q * P = 1 ∧ P * Q = 1 ∧
        Q * cayleyAdjMatrix n S ℂ * P = Matrix.diagonal (fun m ↦ (cayleyEig n S m : ℂ)) := by
  let P : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun x m ↦ cayleyChar n m x
  let Q : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun m x ↦ (n : ℂ)⁻¹ * star (cayleyChar n m x)
  have hQP : Q * P = 1 := by
    ext m₁ m₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ x : ZMod n, Q m₁ x * P x m₂ =
        (n : ℂ)⁻¹ * ∑ x : ZMod n, star (cayleyChar n m₁ x) * cayleyChar n m₂ x := by
      simp only [Q, P, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    have hcard : (Fintype.card (ZMod n) : ℂ) = (n : ℂ) := by simp
    have hLHS :
        (n : ℂ)⁻¹ * ∑ x : ZMod n, star (cayleyChar n m₁ x) * cayleyChar n m₂ x =
          ⟪(⇑(cayleyChar n m₁) : ZMod n → ℂ), ⇑(cayleyChar n m₂)⟫ₙ_[ℂ] := by
      rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card, hcard]
      simp only [RCLike.inner_apply, div_eq_mul_inv, mul_comm _ (n : ℂ)⁻¹, starRingEnd_apply]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hbool : ⟪(⇑(cayleyChar n m₁) : ZMod n → ℂ), ⇑(cayleyChar n m₂)⟫ₙ_[ℂ] =
        if cayleyChar n m₁ = cayleyChar n m₂ then 1 else 0 := by
      simpa [cayleyChar_def] using
        AddChar.wInner_cWeight_eq_boole (cayleyChar n m₁) (cayleyChar n m₂)
    have hinj : (cayleyChar n m₁ = cayleyChar n m₂) ↔ (m₁ = m₂) := by
      rw [cayleyChar_def, cayleyChar_def, AddEquiv.apply_eq_iff_eq, AddChar.zmod_inj]
    rw [hinner, hLHS, hbool]
    simp only [hinj]
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hAP : cayleyAdjMatrix n S ℂ * P =
      P * Matrix.diagonal (fun m ↦ (cayleyEig n S m : ℂ)) := by
    ext x m
    have hv := congrFun (cayleyAdjMatrix_mulVec_cayleyChar n S hS m) x
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] at hv
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact hv
  exact ⟨P, Q, hQP, hPQ, by rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]⟩

/-- **Fourier diagonalization of `cayleySpectrum`**: for any `[NeZero n]` and symmetric `S`,
the multiset of characteristic polynomial roots `cayleySpectrum n S` equals the multiset of
character eigenvalues `cayleyEig n S m` as `m` ranges over `ZMod n`. -/
theorem cayleySpectrum_eq_map (n : ℕ) [NeZero n] (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) :
    cayleySpectrum n S = Finset.univ.val.map (cayleyEig n S) := by
  obtain ⟨P, Q, _, hPQ, hdiag⟩ := fourier_conj_cayleyAdjMatrix n S hS
  have hcharC : (cayleyAdjMatrix n S ℂ).charpoly =
      ∏ m : ZMod n, (Polynomial.X - Polynomial.C (cayleyEig n S m : ℂ)) := by
    calc (cayleyAdjMatrix n S ℂ).charpoly
        = (cayleyAdjMatrix n S ℂ * (P * Q)).charpoly := by rw [hPQ, Matrix.mul_one]
      _ = (Q * cayleyAdjMatrix n S ℂ * P).charpoly := by
          rw [← Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun m ↦ (cayleyEig n S m : ℂ))).charpoly := by rw [hdiag]
      _ = ∏ m : ZMod n, (Polynomial.X - Polynomial.C (cayleyEig n S m : ℂ)) := by
          rw [Matrix.charpoly_diagonal]
  have hcharMap :
      ((cayleyAdjMatrix n S ℝ).charpoly).map (algebraMap ℝ ℂ) =
        (∏ m : ZMod n, (Polynomial.X - Polynomial.C (cayleyEig n S m))).map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map, cayleyAdjMatrix_map_ofReal, hcharC, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ by simp
  have hcharR : (cayleyAdjMatrix n S ℝ).charpoly =
      ∏ m : ZMod n, (Polynomial.X - Polynomial.C (cayleyEig n S m)) :=
    Polynomial.map_injective _ Complex.ofReal_injective hcharMap
  rw [cayleySpectrum_def, hcharR, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ Polynomial.X_sub_C_ne_zero _

/-- Every Cayley graph on `ZMod n` (`[NeZero n]`) has `n` eigenvalues counted with multiplicity. -/
theorem cayleySpectrum_card (n : ℕ) [NeZero n] (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    (cayleySpectrum n S).card = n := by
  rw [cayleySpectrum_eq_map n S hS, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    ZMod.card]

/-- Membership in `cayleySpectrum n S` holds iff `α = cayleyEig n S m` for some `m : ZMod n`. -/
theorem mem_cayleySpectrum_iff (n : ℕ) [NeZero n] (S : Finset (ZMod n))
    (hS : ∀ s ∈ S, -s ∈ S) (α : ℝ) :
    α ∈ cayleySpectrum n S ↔ ∃ m : ZMod n, cayleyEig n S m = α := by
  rw [cayleySpectrum_eq_map n S hS, Multiset.mem_map]
  simp

/-- Every character eigenvalue `cayleyEig n S m` lies in `[-r, r]`, where `r = S.card`. -/
theorem cayleyEig_mem_Icc (n : ℕ) (S : Finset (ZMod n)) (m : ZMod n) :
    cayleyEig n S m ∈ Set.Icc (-(S.card : ℝ)) (S.card : ℝ) := by
  have hbd : |cayleyEig n S m| ≤ (S.card : ℝ) := by
    calc |cayleyEig n S m|
        ≤ ∑ s ∈ S, |Real.cos (2 * Real.pi * (m.val : ℝ) * (s.val : ℝ) / (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ Real.abs_cos_le_one _
      _ = (S.card : ℝ) := by simp
  exact abs_le.mp hbd

/-- At `m = 0`, the character eigenvalue `cayleyEig n S 0` equals the degree `S.card`. -/
@[simp]
theorem cayleyEig_zero (n : ℕ) (S : Finset (ZMod n)) :
    cayleyEig n S 0 = (S.card : ℝ) := by
  simp [cayleyEig_def]

/-- For `S = {0}`, every eigenvalue in `cayleySpectrum n {0}` equals `1` with multiplicity `n`. -/
theorem cayleySpectrum_singleton_zero (n : ℕ) [NeZero n] :
    cayleySpectrum n ({0} : Finset (ZMod n)) = Multiset.replicate n (1 : ℝ) := by
  have hS : ∀ s ∈ ({0} : Finset (ZMod n)), -s ∈ ({0} : Finset (ZMod n)) := by simp
  rw [cayleySpectrum_eq_map n {0} hS]
  have hconst : ∀ m ∈ (Finset.univ : Finset (ZMod n)).val,
      cayleyEig n ({0} : Finset (ZMod n)) m = 1 := fun m _ ↦ by
    simp [cayleyEig_def]
  rw [Multiset.map_congr rfl hconst, Multiset.map_const', ← Finset.card_def, Finset.card_univ,
    ZMod.card]

/-- Ihara three-term determinant identity using the multiset spectrum `cayleySpectrum`:
`det(I - u A + (r - 1) I u^2) = ∏_{α ∈ Sp(X)} (1 - α u + (r - 1) u^2)`. -/
theorem iharaDetPoly_eq (n : ℕ) [NeZero n] (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S) :
    (Matrix.diagonal (fun _ : ZMod n ↦
        (1 : ℝ[X]) + Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2) -
      (Polynomial.X : ℝ[X]) •
        ((cayleyAdjMatrix n S ℝ).map (Polynomial.C : ℝ →+* ℝ[X]))).det =
      ((cayleySpectrum n S).map fun α : ℝ ↦
        (1 : ℝ[X]) - Polynomial.C α * Polynomial.X +
          Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2).prod := by
  obtain ⟨P, Q, hQP, _, hdiag⟩ := fourier_conj_cayleyAdjMatrix n S hS
  let cMap : ℂ →+* ℂ[X] := Polynomial.C
  let rMap : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  let PC := P.map cMap
  let QC := Q.map cMap
  have hQPC : QC * PC = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one cMap (map_zero _) (map_one _)]
  have hdetQPC : QC.det * PC.det = 1 := by
    rw [← Matrix.det_mul, hQPC, Matrix.det_one]
  let qR : ℝ[X] := 1 + Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2
  let M : Matrix (ZMod n) (ZMod n) ℝ[X] :=
    Matrix.diagonal (fun _ : ZMod n ↦ qR) -
      (Polynomial.X : ℝ[X]) • ((cayleyAdjMatrix n S ℝ).map (Polynomial.C : ℝ →+* ℝ[X]))
  have hconj :
      QC * M.map rMap * PC =
        Matrix.diagonal fun m : ZMod n ↦
          rMap (1 - Polynomial.C (cayleyEig n S m) * Polynomial.X +
            Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2) := by
    have hM : M.map rMap =
        Matrix.diagonal (fun _ : ZMod n ↦ rMap qR) -
          (Polynomial.X : ℂ[X]) • (cayleyAdjMatrix n S ℂ).map cMap := by
      ext i j
      simp only [M, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        smul_eq_mul, map_sub, map_mul, rMap, cMap]
      by_cases hij : i = j <;> simp [hij, cayleyAdjMatrix_apply]
    rw [hM, Matrix.mul_sub, Matrix.sub_mul]
    have hleft : (Matrix.diagonal fun _ : ZMod n ↦ rMap qR) * PC =
        PC * Matrix.diagonal fun _ : ZMod n ↦ rMap qR := by
      ext i j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    have hQPC_diag :
        QC * (Matrix.diagonal fun _ : ZMod n ↦ rMap qR) * PC =
          Matrix.diagonal fun _ : ZMod n ↦ rMap qR := by
      rw [Matrix.mul_assoc, hleft, ← Matrix.mul_assoc, hQPC, Matrix.one_mul]
    have hQAPC :
        QC * ((Polynomial.X : ℂ[X]) • (cayleyAdjMatrix n S ℂ).map cMap) * PC =
          (Polynomial.X : ℂ[X]) •
            Matrix.diagonal (fun m ↦ cMap (cayleyEig n S m : ℂ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hdiag]
      ext i j
      by_cases hij : i = j <;> simp [hij, cMap]
    rw [hQPC_diag, hQAPC]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        rMap, qR, cMap]
      simp [sub_eq_add_neg]; ring
    · simp [hij]
  have hdetC : rMap M.det =
      rMap (∏ m : ZMod n, (1 - Polynomial.C (cayleyEig n S m) * Polynomial.X +
        Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2)) := by
    calc rMap M.det
        = (M.map rMap).det := by
          change rMap M.det = (rMap.mapMatrix M).det
          exact RingHom.map_det rMap M
      _ = 1 * (M.map rMap).det := (one_mul _).symm
      _ = (QC.det * PC.det) * (M.map rMap).det := by rw [hdetQPC]
      _ = (QC * M.map rMap * PC).det := by rw [Matrix.det_mul, Matrix.det_mul]; ring
      _ = (Matrix.diagonal fun m : ZMod n ↦
            rMap (1 - Polynomial.C (cayleyEig n S m) * Polynomial.X +
              Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2)).det := by rw [hconj]
      _ = ∏ m : ZMod n, rMap (1 - Polynomial.C (cayleyEig n S m) * Polynomial.X +
            Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2) := Matrix.det_diagonal
      _ = rMap (∏ m : ZMod n, (1 - Polynomial.C (cayleyEig n S m) * Polynomial.X +
            Polynomial.C ((S.card : ℝ) - 1) * Polynomial.X ^ 2)) := (map_prod rMap _ _).symm
  have hrMap_inj : Function.Injective rMap := Polynomial.map_injective _ Complex.ofReal_injective
  have hdetR := hrMap_inj hdetC
  rw [cayleySpectrum_eq_map n S hS, Multiset.map_map]
  exact hdetR.trans (Finset.prod_eq_multiset_prod Finset.univ _)

/-- For `2 ≤ r`, both reciprocal quadratic-formula values
`((α : ℂ) ± w) / (2 * (r - 1))` with `w ^ 2 = α ^ 2 - 4 * (r - 1)` are roots of
`1 - α u + (r - 1) u ^ 2`. -/
theorem iharaQuadFactor_eval_root {r : ℕ} (hr : 2 ≤ r) (α : ℝ) (w : ℂ)
    (hw : w ^ 2 = (α : ℂ) ^ 2 - 4 * ((r : ℂ) - 1)) :
    let q : ℂ[X] := 1 - Polynomial.C (α : ℂ) * Polynomial.X +
      Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ 2
    q.eval (((α : ℂ) + w) / (2 * ((r : ℂ) - 1))) = 0 ∧
      q.eval (((α : ℂ) - w) / (2 * ((r : ℂ) - 1))) = 0 := by
  have hr1 : ((r : ℂ) - 1) ≠ 0 := by
    have hr1R : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have h2r1 : (2 * ((r : ℂ) - 1)) ≠ 0 := mul_ne_zero two_ne_zero hr1
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  constructor
  · field_simp [h2r1]
    ring_nf
    rw [hw]
    ring
  · field_simp [h2r1]
    ring_nf
    rw [hw]
    ring

end AdjacencyAndSpectrum

/-! ### 3. Ordered Tuples `A_k(n)`, Symmetric Subsets, and Spectral Slices -/

section SlicesAndParameterization

/-- The finite set `A_k(n)` of strictly increasing integer tuples
`1 ≤ a₀ < ... < a_{k-1} ≤ (n - 1) / 2`. -/
@[expose, nolint defsWithUnderscore] def orderedTuples (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 ((n - 1) / 2)).filter StrictMono

/-- Definitional unfolding of `orderedTuples`. -/
lemma orderedTuples_def (n k : ℕ) :
    orderedTuples n k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 ((n - 1) / 2)).filter StrictMono := rfl

/-- Membership characterization for `orderedTuples n k`. -/
@[simp, grind =]
theorem mem_orderedTuples_iff (n k : ℕ) (a : Fin k → ℕ) :
    a ∈ orderedTuples n k ↔ StrictMono a ∧ ∀ i : Fin k, 1 ≤ a i ∧ a i ≤ (n - 1) / 2 := by
  simp [orderedTuples_def, Fintype.mem_piFinset, and_comm]

/-- The cardinality of `A_k(n)` is `((n - 1) / 2).choose k`. -/
theorem card_orderedTuples (n k : ℕ) :
    (orderedTuples n k).card = ((n - 1) / 2).choose k := by
  have hcard : (Finset.Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by simp
  rw [← hcard, ← Finset.card_powersetCard]
  refine Finset.card_bij
    (fun a _ ↦ Finset.univ.image a)
    (fun a ha ↦ ?_)
    (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun s hs ↦ ?_)
  · rw [mem_orderedTuples_iff] at ha
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_Icc.mpr (ha.2 i), ?_⟩
    rw [Finset.card_image_of_injective _ ha.1.injective, Finset.card_fin]
  · rw [mem_orderedTuples_iff] at ha₁ ha₂
    have h1 : Set.range a₁ = Set.range a₂ := by
      have hc : ((Finset.univ.image a₁ : Finset ℕ) : Set ℕ) = Finset.univ.image a₂ := by rw [h]
      simpa [Finset.coe_image] using hc
    exact (ha₁.1.range_inj_of_wellFoundedLT ha₂.1).mp h1
  · rw [Finset.mem_powersetCard] at hs
    let f : Fin k → ℕ := fun i ↦ (s.orderEmbOfFin hs.2) i
    refine ⟨f, ?_, ?_⟩
    · rw [mem_orderedTuples_iff]
      refine ⟨(s.orderEmbOfFin hs.2).strictMono, fun i ↦ Finset.mem_Icc.mp (hs.1 ?_)⟩
      exact Finset.orderEmbOfFin_mem s hs.2 i
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem s hs.2 i, fun hx ↦ by
        obtain ⟨i, hi⟩ := (s.orderIsoOfFin hs.2).surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩⟩

/-- Symmetric `r`-element subsets of `ZMod n`. -/
@[expose, nolint defsWithUnderscore]
def symmSubsets (n r : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  Finset.univ.filter fun S ↦ S.card = r ∧ ∀ s ∈ S, -s ∈ S

/-- Definitional unfolding of `symmSubsets`. -/
lemma symmSubsets_def (n r : ℕ) [NeZero n] :
    symmSubsets n r = Finset.univ.filter fun S ↦ S.card = r ∧ ∀ s ∈ S, -s ∈ S := rfl

/-- Membership characterization for `symmSubsets`. -/
@[simp, grind =]
theorem mem_symmSubsets_iff (n r : ℕ) [NeZero n] (S : Finset (ZMod n)) :
    S ∈ symmSubsets n r ↔ S.card = r ∧ ∀ s ∈ S, -s ∈ S := by
  simp [symmSubsets_def]

/-- The symmetric generating set `S_{\vec{a}} \subseteq \mathbb{Z}/n\mathbb{Z}` of cardinality `r`
associated to a tuple `a : Fin (r / 2) → ℕ` (including `0` iff `Odd r`). -/
@[expose, nolint defsWithUnderscore]
def symmSubsetOfTuple (n r : ℕ) (a : Fin (r / 2) → ℕ) : Finset (ZMod n) :=
  let base := (Finset.univ.image fun i ↦ (a i : ZMod n)) ∪
    (Finset.univ.image fun i ↦ -(a i : ZMod n))
  if Even r then base else insert 0 base

/-- Definitional unfolding of `symmSubsetOfTuple`. -/
lemma symmSubsetOfTuple_def (n r : ℕ) (a : Fin (r / 2) → ℕ) :
    symmSubsetOfTuple n r a =
      let base := (Finset.univ.image fun i ↦ (a i : ZMod n)) ∪
        (Finset.univ.image fun i ↦ -(a i : ZMod n))
      if Even r then base else insert 0 base := rfl

private lemma zmod_pos_pair_properties {n : ℕ} (hodd : Odd n) {u v : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ (n - 1) / 2) (hv1 : 1 ≤ v) (hv2 : v ≤ (n - 1) / 2) :
    (u : ZMod n) ≠ 0 ∧ (u : ZMod n) ≠ -(v : ZMod n) ∧ ((u : ZMod n) = (v : ZMod n) → u = v) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hodd.pos.ne'
  have hu_lt : u < n := by omega
  have hv_lt : v < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_zero] at hval
    omega
  · intro hneg
    have hsum : ((u + v : ℕ) : ZMod n) = 0 := by
      push_cast
      exact add_eq_zero_iff_eq_neg.mpr hneg
    have hsum_lt : u + v < n := by obtain ⟨t, ht⟩ := hodd; omega
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_zero] at hval
    omega
  · intro heq
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hv_lt] at hval

/-- When `n` is odd and `a ∈ orderedTuples n (r / 2)`, `symmSubsetOfTuple n r a` belongs to
`symmSubsets n r`. -/
theorem symmSubsetOfTuple_mem_symmSubsets {n r : ℕ} [NeZero n] (hodd : Odd n)
    {a : Fin (r / 2) → ℕ} (ha : a ∈ orderedTuples n (r / 2)) :
    symmSubsetOfTuple n r a ∈ symmSubsets n r := by
  rw [mem_orderedTuples_iff] at ha
  rw [mem_symmSubsets_iff]
  let Tpos : Finset (ZMod n) := Finset.univ.image fun i ↦ (a i : ZMod n)
  let Tneg : Finset (ZMod n) := Finset.univ.image fun i ↦ -(a i : ZMod n)
  have hdisj : Disjoint Tpos Tneg := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Tpos, Tneg, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 j).1 (ha.2 j).2).2.1 hj.symm
  have hcard_pos : Tpos.card = r / 2 := by
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ ha.1.injective
      ((zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 j).1 (ha.2 j).2).2.2 hij)),
      Finset.card_fin]
  have hcard_neg : Tneg.card = r / 2 := by
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ ha.1.injective
      ((zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 j).1 (ha.2 j).2).2.2
        (neg_injective hij))), Finset.card_fin]
  have h0_pos : (0 : ZMod n) ∉ Tpos := by
    simp only [Tpos, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 i).1 (ha.2 i).2).1 hi
  have h0_neg : (0 : ZMod n) ∉ Tneg := by
    simp only [Tneg, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 i).1 (ha.2 i).2).1
      (neg_eq_zero.mp hi)
  have hsymm_base : ∀ s ∈ Tpos ∪ Tneg, -s ∈ Tpos ∪ Tneg := by
    intro s hs
    simp only [Finset.mem_union, Tpos, Tneg, Finset.mem_image, Finset.mem_univ, true_and] at hs ⊢
    rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, (neg_neg _).symm⟩
  refine ⟨?_, ?_⟩
  · rw [symmSubsetOfTuple_def]
    split_ifs with heven
    · rw [Finset.card_union_of_disjoint hdisj, hcard_pos, hcard_neg]
      obtain ⟨m, rfl⟩ := heven; omega
    · have h0_not : (0 : ZMod n) ∉ Tpos ∪ Tneg := by
        rw [Finset.mem_union]
        push Not
        exact ⟨h0_pos, h0_neg⟩
      rw [Finset.card_insert_of_notMem h0_not,
        Finset.card_union_of_disjoint hdisj, hcard_pos, hcard_neg]
      have hodd_r : Odd r := Nat.not_even_iff_odd.mp heven
      obtain ⟨m, rfl⟩ := hodd_r; omega
  · intro s hs
    rw [symmSubsetOfTuple_def] at hs ⊢
    split_ifs at hs ⊢ with heven
    · exact hsymm_base s hs
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · rw [neg_zero]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsymm_base s hs')

private lemma symmSubsetOfTuple_injOn {n r : ℕ} (hodd : Odd n) :
    Set.InjOn (symmSubsetOfTuple n r) (orderedTuples n (r / 2) : Set (Fin (r / 2) → ℕ)) := by
  intro a₁ ha₁ a₂ ha₂ heq
  rw [Finset.mem_coe, mem_orderedTuples_iff] at ha₁ ha₂
  have himg : Finset.univ.image a₁ = Finset.univ.image a₂ := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hmem_iff (a : Fin (r / 2) → ℕ)
        (ha : StrictMono a ∧ ∀ i, 1 ≤ a i ∧ a i ≤ (n - 1) / 2) (v : ℕ)
        (hv : 1 ≤ v ∧ v ≤ (n - 1) / 2) :
        (∃ i, a i = v) ↔ (v : ZMod n) ∈ symmSubsetOfTuple n r a := by
      constructor
      · rintro ⟨i, rfl⟩
        rw [symmSubsetOfTuple_def]
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · intro hvmem
        have hbase : (v : ZMod n) ∈ (Finset.univ.image fun i ↦ (a i : ZMod n)) ∪
            (Finset.univ.image fun i ↦ -(a i : ZMod n)) := by
          rw [symmSubsetOfTuple_def] at hvmem
          split_ifs at hvmem
          · exact hvmem
          · rcases Finset.mem_insert.mp hvmem with h0 | hb
            · exact absurd h0 (zmod_pos_pair_properties hodd hv.1 hv.2 hv.1 hv.2).1
            · exact hb
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hbase
        rcases hbase with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨i, (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 hv.1 hv.2).2.2 hi⟩
        · exact absurd hi.symm
            (zmod_pos_pair_properties hodd hv.1 hv.2 (ha.2 i).1 (ha.2 i).2).2.1
    constructor
    · rintro ⟨i, rfl⟩
      exact (hmem_iff a₂ ha₂ (a₁ i) (ha₁.2 i)).mpr
        (heq ▸ (hmem_iff a₁ ha₁ (a₁ i) (ha₁.2 i)).mp ⟨i, rfl⟩)
    · rintro ⟨i, rfl⟩
      exact (hmem_iff a₁ ha₁ (a₂ i) (ha₂.2 i)).mpr
        (heq.symm ▸ (hmem_iff a₂ ha₂ (a₂ i) (ha₂.2 i)).mp ⟨i, rfl⟩)
  have hrange : Set.range a₁ = Set.range a₂ := by
    have hc := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) himg
    simpa [Finset.coe_image] using hc
  exact (ha₁.1.range_inj_of_wellFoundedLT ha₂.1).mp hrange

private lemma symmSubsetOfTuple_surjOn {n r : ℕ} [NeZero n] (hodd : Odd n) :
    Set.SurjOn (symmSubsetOfTuple n r) (orderedTuples n (r / 2) : Set (Fin (r / 2) → ℕ))
      (symmSubsets n r : Set (Finset (ZMod n))) := by
  intro S hS
  rw [Finset.mem_coe, mem_symmSubsets_iff] at hS
  obtain ⟨hScard, hSsymm⟩ := hS
  let P := (S.erase 0).filter fun s : ZMod n ↦ 1 ≤ s.val ∧ s.val ≤ (n - 1) / 2
  have hbij_neg : ∀ s ∈ P, -s ∈ (S.erase 0) \ P := by
    intro s hs
    obtain ⟨hs_erase, hs_val⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs0, hsS⟩ := Finset.mem_erase.mp hs_erase
    have hns_erase : -s ∈ S.erase 0 := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hs0, hSsymm s hsS⟩
    refine Finset.mem_sdiff.mpr ⟨hns_erase, fun hnsP ↦ ?_⟩
    obtain ⟨_, hns_val⟩ := Finset.mem_filter.mp hnsP
    have hval_sum : (-s).val = n - s.val := by simp [ZMod.neg_val, hs0]
    obtain ⟨t, ht⟩ := hodd
    omega
  have hsplit : P.card + ((S.erase 0) \ P).card = (S.erase 0).card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Nat.add_sub_cancel' (Finset.card_le_card (Finset.filter_subset _ _))]
  have hP_card_eq : P.card = ((S.erase 0) \ P).card := by
    refine Finset.card_bij (fun s _ ↦ -s) hbij_neg (fun _ _ _ _ h ↦ neg_injective h)
      fun x hx ↦ ?_
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hx_erase, hx_notP⟩ := hx
    obtain ⟨hx0, hxS⟩ := Finset.mem_erase.mp hx_erase
    have hnx_erase : -x ∈ S.erase 0 := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hx0, hSsymm x hxS⟩
    have hval_x : ¬ (1 ≤ x.val ∧ x.val ≤ (n - 1) / 2) := fun h ↦
      hx_notP (Finset.mem_filter.mpr ⟨hx_erase, h⟩)
    have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 ↦ hx0 (ZMod.val_eq_zero x |>.mp h0)
    have hx_lt : x.val < n := ZMod.val_lt x
    have hnx_val : (-x).val = n - x.val := by simp [ZMod.neg_val, hx0]
    obtain ⟨t, ht⟩ := hodd
    exact ⟨-x, Finset.mem_filter.mpr ⟨hnx_erase, by omega⟩, neg_neg x⟩
  have heven_erase : Even (S.erase 0).card := ⟨P.card, by omega⟩
  have h0_iff : (0 : ZMod n) ∈ S ↔ Odd r := by
    by_cases h0 : (0 : ZMod n) ∈ S
    · refine ⟨fun _ ↦ ?_, fun _ ↦ h0⟩
      have hsucc := Finset.card_erase_add_one h0
      rw [hScard] at hsucc
      obtain ⟨m, hm⟩ := heven_erase
      exact ⟨m, by omega⟩
    · refine ⟨fun h ↦ absurd h h0, fun hr ↦ ?_⟩
      rw [Finset.erase_eq_of_notMem h0, hScard] at heven_erase
      exact absurd heven_erase (Nat.not_even_iff_odd.mpr hr)
  have hPcard : P.card = r / 2 := by
    rw [← hP_card_eq] at hsplit
    by_cases h0 : (0 : ZMod n) ∈ S
    · have hsucc := Finset.card_erase_add_one h0
      rw [hScard] at hsucc
      omega
    · rw [Finset.erase_eq_of_notMem h0, hScard] at hsplit
      omega
  let Pnat := P.image ZMod.val
  have hPnat_card : Pnat.card = r / 2 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective n), hPcard]
  let a : Fin (r / 2) → ℕ := fun i ↦ (Pnat.orderEmbOfFin hPnat_card) i
  refine ⟨a, ?_, ?_⟩
  · rw [Finset.mem_coe, mem_orderedTuples_iff]
    refine ⟨(Pnat.orderEmbOfFin hPnat_card).strictMono, fun i ↦ ?_⟩
    have hai : a i ∈ Pnat := Finset.orderEmbOfFin_mem Pnat hPnat_card i
    obtain ⟨s, hs, hval⟩ := Finset.mem_image.mp hai
    rw [← hval]
    exact (Finset.mem_filter.mp hs).2
  · have himg_a : (Finset.univ.image fun i ↦ (a i : ZMod n)) = P := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, a]
      constructor
      · rintro ⟨i, hi⟩
        have hai := Finset.orderEmbOfFin_mem Pnat hPnat_card i
        obtain ⟨s, hs, hval⟩ := Finset.mem_image.mp hai
        have hxs : s = x := by rw [← hi, ← hval, ZMod.natCast_zmod_val]
        exact hxs ▸ hs
      · intro hx
        have hxnat : x.val ∈ Pnat := Finset.mem_image_of_mem _ hx
        obtain ⟨i, hi⟩ := (Pnat.orderIsoOfFin hPnat_card).surjective ⟨x.val, hxnat⟩
        refine ⟨i, ?_⟩
        have hval : ((Pnat.orderEmbOfFin hPnat_card) i : ℕ) = x.val := congrArg Subtype.val hi
        rw [hval, ZMod.natCast_zmod_val]
    have himg_neg : (Finset.univ.image fun i ↦ -(a i : ZMod n)) = (S.erase 0) \ P := by
      have hmap : (Finset.univ.image fun i ↦ -(a i : ZMod n)) = P.image Neg.neg := by
        rw [← himg_a, Finset.image_image]
        rfl
      rw [hmap]
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hbij_neg s hs
      · intro hx
        rw [Finset.mem_sdiff] at hx
        obtain ⟨hy_er, hy_notP⟩ := hx
        obtain ⟨hy0, hyS⟩ := Finset.mem_erase.mp hy_er
        have hny_er : -x ∈ S.erase 0 :=
          Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hy0, hSsymm x hyS⟩
        have hy_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 ↦ hy0 (ZMod.val_eq_zero x |>.mp h0)
        have hy_lt : x.val < n := ZMod.val_lt x
        have hny_val : (-x).val = n - x.val := by simp [ZMod.neg_val, hy0]
        have hy_not_le : ¬ (1 ≤ x.val ∧ x.val ≤ (n - 1) / 2) := fun h ↦
          hy_notP (Finset.mem_filter.mpr ⟨hy_er, h⟩)
        obtain ⟨t, ht⟩ := hodd
        exact ⟨-x, Finset.mem_filter.mpr ⟨hny_er, by omega⟩, neg_neg x⟩
    rw [symmSubsetOfTuple_def, himg_a, himg_neg,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    split_ifs with heven
    · have h0_not : (0 : ZMod n) ∉ S := fun h0 ↦
        Nat.not_even_iff_odd.mpr (h0_iff.mp h0) heven
      exact Finset.erase_eq_of_notMem h0_not
    · have h0_mem : (0 : ZMod n) ∈ S := h0_iff.mpr (Nat.not_even_iff_odd.mp heven)
      exact Finset.insert_erase h0_mem

/-- Exact bijection between `orderedTuples n (r / 2)` and `symmSubsets n r` for odd `n`. -/
theorem bijOn_symmSubsetOfTuple {n r : ℕ} [NeZero n] (hodd : Odd n) :
    Set.BijOn (symmSubsetOfTuple n r) (orderedTuples n (r / 2)) (symmSubsets n r) :=
  ⟨fun _ ha ↦ symmSubsetOfTuple_mem_symmSubsets hodd ha,
    symmSubsetOfTuple_injOn hodd, symmSubsetOfTuple_surjOn hodd⟩

/-- The number of symmetric `r`-element subsets of `ZMod n` (odd `n`) is
`((n - 1) / 2).choose (r / 2)`. -/
theorem card_symmSubsets {n r : ℕ} [NeZero n] (hodd : Odd n) :
    (symmSubsets n r).card = ((n - 1) / 2).choose (r / 2) := by
  rw [← card_orderedTuples n (r / 2)]
  exact ((bijOn_symmSubsetOfTuple hodd).finsetCard_eq).symm

/-- The cosine half-eigenvalue sum `τ_m(a) = ∑ i, cos(2π m a_i / n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def tauSum (n k m : ℕ) (a : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (a i : ℝ) / (n : ℝ))

/-- Definitional unfolding of `tauSum`. -/
lemma tauSum_def (n k m : ℕ) (a : Fin k → ℕ) :
    tauSum n k m a = ∑ i : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (a i : ℝ) / (n : ℝ)) := rfl

/-- The Cayley graph eigenvalue `λ_m(a)` (`2 τ_m(a)` for even `r`, `1 + 2 τ_m(a)` for odd `r`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaEig (r n k m : ℕ) (a : Fin k → ℕ) : ℝ :=
  if Even r then 2 * tauSum n k m a else 1 + 2 * tauSum n k m a

/-- Definitional unfolding of `lambdaEig`. -/
lemma lambdaEig_def (r n k m : ℕ) (a : Fin k → ℕ) :
    lambdaEig r n k m a = if Even r then 2 * tauSum n k m a else 1 + 2 * tauSum n k m a := rfl

/-- `tauSum n k m a` always lies in `[-k, k]`. -/
theorem tauSum_mem_Icc (n k m : ℕ) (a : Fin k → ℕ) :
    tauSum n k m a ∈ Set.Icc (-(k : ℝ)) (k : ℝ) := by
  have hbd : |tauSum n k m a| ≤ (k : ℝ) := by
    calc |tauSum n k m a|
        ≤ ∑ i : Fin k, |Real.cos (2 * Real.pi * (m : ℝ) * (a i : ℝ) / (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
      _ = (k : ℝ) := by simp
  exact abs_le.mp hbd

/-- `lambdaEig r n k m a` lies in `[-(2 * k), 2 * k]` when `Even r` and `[1 - 2 * k, 1 + 2 * k]`
(hence `[-(2 * k + 1), 2 * k + 1]`) when `Odd r`. -/
theorem lambdaEig_mem_Icc (r n k m : ℕ) (a : Fin k → ℕ) :
    lambdaEig r n k m a ∈ Set.Icc (-((if Even r then 2 * k else 2 * k + 1 : ℕ) : ℝ))
      ((if Even r then 2 * k else 2 * k + 1 : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tauSum_mem_Icc n k m a
  rw [lambdaEig_def]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- At `m = 0`, `tauSum n k 0 a = k`. -/
@[simp]
theorem tauSum_zero (n k : ℕ) (a : Fin k → ℕ) : tauSum n k 0 a = (k : ℝ) := by
  simp [tauSum_def]

/-- At `m = 0`, `lambdaEig r n (r / 2) 0 a = r`. -/
theorem lambdaEig_zero (r n : ℕ) (a : Fin (r / 2) → ℕ) :
    lambdaEig r n (r / 2) 0 a = (r : ℝ) := by
  rw [lambdaEig_def, tauSum_zero]
  split_ifs with heven
  · obtain ⟨m, rfl⟩ := heven
    rw [show (m + m) / 2 = m by omega]
    push_cast
    ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
    rw [hm, show (2 * m + 1) / 2 = m by omega]; push_cast; ring

private lemma cos_two_pi_zmod_mul {n : ℕ} (hn : 0 < n) (m a : ℕ) :
    Real.cos (2 * Real.pi * (((m : ZMod n).val : ℝ) * ((a : ZMod n).val : ℝ)) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) * (a : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmod : (m : ZMod n).val * (a : ZMod n).val ≡ m * a [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ (((m : ZMod n).val * (a : ZMod n).val : ℕ) : ℤ) - (m * a : ℕ) :=
    Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm)
  have hsub :
      ((m : ZMod n).val : ℝ) * ((a : ZMod n).val : ℝ) = (m : ℝ) * (a : ℝ) + (q : ℝ) * (n : ℝ) := by
    have heqZ : ((m : ZMod n).val : ℤ) * (a : ZMod n).val = (m : ℤ) * a + (n : ℤ) * q := by
      push_cast at hq
      linarith
    have heqR :
        ((m : ZMod n).val : ℝ) * ((a : ZMod n).val : ℝ) =
          (m : ℝ) * (a : ℝ) + (n : ℝ) * (q : ℝ) := by
      exact_mod_cast heqZ
    linarith
  rw [show 2 * Real.pi * (((m : ZMod n).val : ℝ) * ((a : ZMod n).val : ℝ)) / (n : ℝ) =
      2 * Real.pi * (m : ℝ) * (a : ℝ) / (n : ℝ) + (q : ℤ) * (2 * Real.pi) by
    rw [hsub]; field_simp [hn_ne], Real.cos_add_int_mul_two_pi]

/-- Agreement between `cayleyEig n (symmSubsetOfTuple n r a) m` and `lambdaEig r n (r / 2) m a`
for `Odd n` and `a ∈ orderedTuples n (r / 2)`. -/
theorem cayleyEig_symmSubsetOfTuple {n r : ℕ} [NeZero n] (hodd : Odd n)
    {a : Fin (r / 2) → ℕ} (ha : a ∈ orderedTuples n (r / 2)) (m : ℕ) :
    cayleyEig n (symmSubsetOfTuple n r a) (m : ZMod n) = lambdaEig r n (r / 2) m a := by
  rw [mem_orderedTuples_iff] at ha
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let Tpos : Finset (ZMod n) := Finset.univ.image fun i ↦ (a i : ZMod n)
  let Tneg : Finset (ZMod n) := Finset.univ.image fun i ↦ -(a i : ZMod n)
  have hdisj : Disjoint Tpos Tneg := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Tpos, Tneg, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, hj⟩ := hy
    exact (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 j).1 (ha.2 j).2).2.1 hj.symm
  have hinj_pos : Function.Injective fun i : Fin (r / 2) ↦ (a i : ZMod n) := fun i j hij ↦
    ha.1.injective
      ((zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 j).1 (ha.2 j).2).2.2 hij)
  have hsum_pos :
      ∑ s ∈ Tpos, Real.cos (2 * Real.pi * ((m : ZMod n).val : ℝ) * (s.val : ℝ) / (n : ℝ)) =
        tauSum n (r / 2) m a := by
    dsimp only [Tpos]
    rw [Finset.sum_image (fun i _ j _ h ↦ hinj_pos h), tauSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_assoc (2 * Real.pi)]
      exact cos_two_pi_zmod_mul hn_pos m (a i)
  have hsum_neg :
      ∑ s ∈ Tneg, Real.cos (2 * Real.pi * ((m : ZMod n).val : ℝ) * (s.val : ℝ) / (n : ℝ)) =
        tauSum n (r / 2) m a := by
    have hbij :
        ∑ s ∈ Tneg, Real.cos (2 * Real.pi * ((m : ZMod n).val : ℝ) * (s.val : ℝ) / (n : ℝ)) =
          ∑ s ∈ Tpos,
            Real.cos (2 * Real.pi * ((m : ZMod n).val : ℝ) * ((-s).val : ℝ) / (n : ℝ)) := by
      refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ neg_injective h)
        (fun s hs ↦ ⟨-s, ?_, neg_neg s⟩) fun s _ ↦ by rw [neg_neg]
      · simp only [Tneg, Tpos, Finset.mem_image, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨i, rfl⟩ := hs; exact ⟨i, (neg_neg _).symm⟩
      · simp only [Tpos, Tneg, Finset.mem_image, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨i, rfl⟩ := hs; exact ⟨i, rfl⟩
    dsimp only [Tpos] at hbij
    rw [hbij, Finset.sum_image (fun i _ j _ h ↦ hinj_pos h), tauSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne0 : (a i : ZMod n) ≠ 0 :=
      (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 i).1 (ha.2 i).2).1
    simp only [ZMod.neg_val, hne0, ↓reduceIte]
    have ha_lt : a i < n := by have := (ha.2 i).2; omega
    have hval_ai : (a i : ZMod n).val = a i := ZMod.val_natCast_of_lt ha_lt
    rw [hval_ai]
    have harg : 2 * Real.pi * ((m : ZMod n).val : ℝ) * ((n - a i : ℕ) : ℝ) / (n : ℝ) =
        ((m : ZMod n).val : ℤ) * (2 * Real.pi) -
          2 * Real.pi * ((m : ZMod n).val : ℝ) * (a i : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub ha_lt.le]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hn_ne]
      push_cast
      ring
    rw [harg, Real.cos_int_mul_two_pi_sub]
    conv_lhs => rw [← hval_ai]
    rw [mul_assoc (2 * Real.pi), cos_two_pi_zmod_mul hn_pos m (a i)]
  have h0_not : (0 : ZMod n) ∉ Tpos ∪ Tneg := by
    simp only [Finset.mem_union, Tpos, Tneg, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 i).1 (ha.2 i).2).1 hi
    · exact (zmod_pos_pair_properties hodd (ha.2 i).1 (ha.2 i).2 (ha.2 i).1 (ha.2 i).2).1
        (neg_eq_zero.mp hi)
  rw [cayleyEig_def, symmSubsetOfTuple_def, lambdaEig_def]
  change ∑ s ∈ (if Even r then Tpos ∪ Tneg else insert 0 (Tpos ∪ Tneg)), _ = _
  split_ifs
  · rw [Finset.sum_union hdisj, hsum_pos, hsum_neg, two_mul]
  · rw [Finset.sum_insert h0_not, Finset.sum_union hdisj, hsum_pos, hsum_neg]
    simp [two_mul]

/-- The affine shift of `[a, b]` sending `λ_m` to `τ_m`: `[a / 2, b / 2]` when `r` is even and
`[(a - 1) / 2, (b - 1) / 2]` when `r` is odd. -/
@[expose, nolint defsWithUnderscore]
noncomputable def halfShiftInterval (r : ℕ) (a b : ℝ) : Set ℝ :=
  if Even r then Set.Icc (a / 2) (b / 2) else Set.Icc ((a - 1) / 2) ((b - 1) / 2)

/-- Definitional unfolding of `halfShiftInterval`. -/
lemma halfShiftInterval_def (r : ℕ) (a b : ℝ) :
    halfShiftInterval r a b =
      if Even r then Set.Icc (a / 2) (b / 2) else Set.Icc ((a - 1) / 2) ((b - 1) / 2) := rfl

/-- `lambdaEig r n k m a ∈ [a₀, b₀] ↔ tauSum n k m a ∈ halfShiftInterval r a₀ b₀`. -/
theorem lambdaEig_mem_Icc_iff (r n k m : ℕ) (t : Fin k → ℕ) (a b : ℝ) :
    lambdaEig r n k m t ∈ Set.Icc a b ↔ tauSum n k m t ∈ halfShiftInterval r a b := by
  rw [lambdaEig_def, halfShiftInterval_def]
  split_ifs <;> simp only [Set.mem_Icc] <;> constructor <;> intro h <;> constructor <;> linarith

/-- The `m`-slice `S(n, k, m)`, identified with `orderedTuples n k`. -/
@[expose, nolint defsWithUnderscore] def sliceSet (n k _m : ℕ) : Finset (Fin k → ℕ) :=
  orderedTuples n k

/-- Definitional unfolding of `sliceSet`. -/
lemma sliceSet_def (n k m : ℕ) : sliceSet n k m = orderedTuples n k := rfl

/-- The total parameter set `S(n, k) = A_k(n) × [0, n - 1]`. -/
@[expose, nolint defsWithUnderscore] def allSlices (n k : ℕ) : Finset ((Fin k → ℕ) × ℕ) :=
  orderedTuples n k ×ˢ Finset.range n

/-- Definitional unfolding of `allSlices`. -/
lemma allSlices_def (n k : ℕ) : allSlices n k = orderedTuples n k ×ˢ Finset.range n := rfl

/-- The `m`-slice subset `S_I(n, k, m)` where `tauSum n k m a ∈ I`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sliceIntervalSet (n k m : ℕ) (I : Set ℝ) : Finset (Fin k → ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (orderedTuples n k).filter fun a ↦ tauSum n k m a ∈ I

/-- Definitional unfolding of `sliceIntervalSet`. -/
lemma sliceIntervalSet_def (n k m : ℕ) (I : Set ℝ) :
    sliceIntervalSet n k m I =
      let _ := Classical.decPred (· ∈ I)
      (orderedTuples n k).filter fun a ↦ tauSum n k m a ∈ I := rfl

/-- Membership characterization for `sliceIntervalSet`. -/
@[simp, grind =]
theorem mem_sliceIntervalSet_iff (n k m : ℕ) (I : Set ℝ) (a : Fin k → ℕ) :
    a ∈ sliceIntervalSet n k m I ↔ a ∈ orderedTuples n k ∧ tauSum n k m a ∈ I := by
  classical
  simp [sliceIntervalSet_def]

/-- The union `S_I(n, k)` of all `m`-slices `S_I(n, k, m)` for `0 ≤ m < n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def allSlicesIntervalSet (n k : ℕ) (I : Set ℝ) : Finset ((Fin k → ℕ) × ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (allSlices n k).filter fun p ↦ tauSum n k p.2 p.1 ∈ I

/-- Definitional unfolding of `allSlicesIntervalSet`. -/
lemma allSlicesIntervalSet_def (n k : ℕ) (I : Set ℝ) :
    allSlicesIntervalSet n k I =
      let _ := Classical.decPred (· ∈ I)
      (allSlices n k).filter fun p ↦ tauSum n k p.2 p.1 ∈ I := rfl

/-- Membership characterization for `allSlicesIntervalSet`. -/
@[simp, grind =]
theorem mem_allSlicesIntervalSet_iff (n k : ℕ) (I : Set ℝ) (p : (Fin k → ℕ) × ℕ) :
    p ∈ allSlicesIntervalSet n k I ↔
      p.1 ∈ orderedTuples n k ∧ p.2 < n ∧ tauSum n k p.2 p.1 ∈ I := by
  classical
  simp [allSlicesIntervalSet_def, allSlices_def, and_assoc]

/-- `#S(n, k, m) = ((n - 1) / 2).choose k`. -/
theorem card_sliceSet (n k m : ℕ) : (sliceSet n k m).card = ((n - 1) / 2).choose k :=
  card_orderedTuples n k

/-- `#S(n, k) = n * ((n - 1) / 2).choose k`. -/
theorem card_allSlices (n k : ℕ) : (allSlices n k).card = n * ((n - 1) / 2).choose k := by
  rw [allSlices_def, Finset.card_product, card_orderedTuples, Finset.card_range, mul_comm]

/-- `#S_I(n, k) = ∑ m ∈ range n, #S_I(n, k, m)`. -/
theorem card_allSlicesIntervalSet_eq_sum (n k : ℕ) (I : Set ℝ) :
    (allSlicesIntervalSet n k I).card = ∑ m ∈ Finset.range n, (sliceIntervalSet n k m I).card := by
  classical
  have hmaps : ((allSlicesIntervalSet n k I : Finset _) : Set ((Fin k → ℕ) × ℕ)).MapsTo
      Prod.snd (Finset.range n : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, mem_allSlicesIntervalSet_iff] at hp
    exact Finset.mem_range.mpr hp.2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, mem_allSlicesIntervalSet_iff] at hp
    exact (mem_sliceIntervalSet_iff n k m I p.1).mpr ⟨hp.1.1, hp.2 ▸ hp.1.2.2⟩
  · simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · rw [mem_sliceIntervalSet_iff] at ha
    exact ⟨(a, m), Finset.mem_filter.mpr
      ⟨(mem_allSlicesIntervalSet_iff n k I (a, m)).mpr ⟨ha.1, Finset.mem_range.mp hm, ha.2⟩, rfl⟩,
      rfl⟩

/-- The empirical probability `Prob_I(n, k) = #S_I(n, k) / #S(n, k)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def probInterval (n k : ℕ) (I : Set ℝ) : ℝ :=
  ((allSlicesIntervalSet n k I).card : ℝ) / ((allSlices n k).card : ℝ)

/-- Definitional unfolding of `probInterval`. -/
lemma probInterval_def (n k : ℕ) (I : Set ℝ) :
    probInterval n k I = ((allSlicesIntervalSet n k I).card : ℝ) / ((allSlices n k).card : ℝ) :=
  rfl

/-- The `m`-slice probability `Prob_I(n, k, m) = #S_I(n, k, m) / #S(n, k, m)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def probSlice (n k m : ℕ) (I : Set ℝ) : ℝ :=
  ((sliceIntervalSet n k m I).card : ℝ) / ((orderedTuples n k).card : ℝ)

/-- Definitional unfolding of `probSlice`. -/
lemma probSlice_def (n k m : ℕ) (I : Set ℝ) :
    probSlice n k m I = ((sliceIntervalSet n k m I).card : ℝ) / ((orderedTuples n k).card : ℝ) :=
  rfl

/-- `Prob_I(n, k)` is the average over `0 ≤ m < n` of `Prob_I(n, k, m)`. -/
theorem probInterval_eq_average_probSlice (n k : ℕ) (I : Set ℝ) :
    probInterval n k I = (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, probSlice n k m I := by
  rw [probInterval_def, card_allSlicesIntervalSet_eq_sum, allSlices_def, Finset.card_product,
    Finset.card_range, card_orderedTuples]
  simp only [probSlice_def, card_orderedTuples, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.sum_div]
  ring

/-- Counting pairs `(S, α)` with `S ∈ symmSubsets n r`, `α ∈ Sp(X_S)`, and `α ∈ [a, b]`
equals `#S_I(n, r / 2)` for `I = halfShiftInterval r a b`. -/
theorem sum_count_cayleySpectrum_filter_eq {n r : ℕ} [NeZero n] (hodd : Odd n)
    (a b : ℝ) :
    ∑ S ∈ symmSubsets n r,
        ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card =
      (allSlicesIntervalSet n (r / 2) (halfShiftInterval r a b)).card := by
  classical
  have hmap_sum :
      ∑ S ∈ symmSubsets n r,
          ((cayleySpectrum n S).filter (fun α ↦ α ∈ Set.Icc a b)).card =
        ∑ S ∈ symmSubsets n r,
          ((Finset.univ : Finset (ZMod n)).filter fun m ↦ cayleyEig n S m ∈ Set.Icc a b).card := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [mem_symmSubsets_iff] at hS
    rw [cayleySpectrum_eq_map n S hS.2, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hmap_sum]
  have hbij_S :
      ∑ t ∈ orderedTuples n (r / 2),
          ((Finset.range n).filter fun m ↦
            tauSum n (r / 2) m t ∈ halfShiftInterval r a b).card =
        ∑ S ∈ symmSubsets n r,
          ((Finset.univ : Finset (ZMod n)).filter fun m ↦ cayleyEig n S m ∈ Set.Icc a b).card := by
    refine Finset.sum_bij (fun t _ ↦ symmSubsetOfTuple n r t)
      (fun t ht ↦ symmSubsetOfTuple_mem_symmSubsets hodd ht)
      (fun t₁ ht₁ t₂ ht₂ h ↦ (bijOn_symmSubsetOfTuple hodd).injOn ht₁ ht₂ h)
      (fun S hS ↦ by
        obtain ⟨t, ht, rfl⟩ := (bijOn_symmSubsetOfTuple hodd).surjOn hS
        exact ⟨t, ht, rfl⟩)
      fun t ht ↦ ?_
    refine (Finset.card_bij (fun m _ ↦ m.val)
      (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ h ↦ ZMod.val_injective n h)
      (fun m hm ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt m), ?_⟩
      rw [← lambdaEig_mem_Icc_iff, ← cayleyEig_symmSubsetOfTuple hodd ht m.val,
        ZMod.natCast_zmod_val]
      exact hm
    · simp only [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨(m : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_natCast_of_lt hm.1⟩
      rw [cayleyEig_symmSubsetOfTuple hodd ht m, lambdaEig_mem_Icc_iff]
      exact hm.2
  rw [← hbij_S]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hslice_eq :
      ∑ m ∈ Finset.range n, ∑ t ∈ orderedTuples n (r / 2),
          (if tauSum n (r / 2) m t ∈ halfShiftInterval r a b then 1 else 0) =
        ∑ m ∈ Finset.range n, (sliceIntervalSet n (r / 2) m (halfShiftInterval r a b)).card := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.card_filter, sliceIntervalSet_def]
  rw [hslice_eq, ← card_allSlicesIntervalSet_eq_sum]

/-- Counting pairs `(S, α)` with `S ∈ symmSubsets n r` and `α ∈ Sp(X_S)` equals
`#allSlices n (r / 2)`. -/
theorem sum_card_cayleySpectrum_eq {n r : ℕ} [NeZero n] (hodd : Odd n) :
    ∑ S ∈ symmSubsets n r, (cayleySpectrum n S).card =
      (allSlices n (r / 2)).card := by
  have hsum : ∑ S ∈ symmSubsets n r, (cayleySpectrum n S).card =
      ∑ S ∈ symmSubsets n r, n := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [mem_symmSubsets_iff] at hS
    exact cayleySpectrum_card n S hS.2
  rw [hsum, Finset.sum_const, smul_eq_mul, card_symmSubsets hodd, mul_comm, card_allSlices]

end SlicesAndParameterization

/-! ### 4. Section 2.1 Statement-Discrepancy Counterexamples -/

section Section2Errata

/-- Adjacency matrix in which off-diagonal entries count edges between distinct vertices and
diagonal entries are twice the number of undirected self-loops. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cayleyDoubledLoopAdjMatrix (n : ℕ) (S : Finset (ZMod n)) (hS : ∀ s ∈ S, -s ∈ S)
    (R : Type*) [Mul R] [OfNat R 2] [NatCast R] :
    Matrix (ZMod n) (ZMod n) R :=
  Matrix.of fun x y ↦
    if x = y then 2 * ({e | (cayleyGraph n S hS).IsLoopAt e x}.ncard : R)
    else ({e | (cayleyGraph n S hS).IsLink e x y}.ncard : R)

private lemma symm_zmod5_014 :
    ∀ s ∈ ({0, 1, 4} : Finset (ZMod 5)), -s ∈ ({0, 1, 4} : Finset (ZMod 5)) := by
  decide

private lemma symm_zmod3_12 :
    ∀ s ∈ ({1, 2} : Finset (ZMod 3)), -s ∈ ({1, 2} : Finset (ZMod 3)) := by
  decide

/-- On the `3`-regular Cayley graph `(ZMod 5, {0, 1, 4})`, doubling diagonal self-loop entries
produces an adjacency matrix with eigenvalue `4 ∉ [-3, 3]`. -/
theorem erratum_doubled_loop_adj_eigenvalue_gt_deg :
    let S : Finset (ZMod 5) := {0, 1, 4}
    let hS : ∀ s ∈ S, -s ∈ S := by decide
    (cayleyGraph 5 S hS).IsRegularOfDegree 3 ∧
      (4 : ℝ) ∈ (cayleyDoubledLoopAdjMatrix 5 S hS ℝ).charpoly.roots ∧
      (4 : ℝ) ∉ Set.Icc (-3 : ℝ) 3 := by
  let S : Finset (ZMod 5) := {0, 1, 4}
  let hS : ∀ s ∈ S, -s ∈ S := symm_zmod5_014
  let A := cayleyDoubledLoopAdjMatrix 5 S hS ℝ
  refine ⟨?_, ?_, ?_⟩
  · simpa [show S.card = 3 by decide] using isRegularOfDegree_cayleyGraph 5 S hS
  · let v : ZMod 5 → ℝ := fun _ ↦ 1
    have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hmul : A *ᵥ v = (4 : ℝ) • v := by
      ext x
      have hdiag : {e | (cayleyGraph 5 S hS).IsLoopAt e x}.ncard = 1 := by
        have hset : {e | (cayleyGraph 5 S hS).IsLoopAt e x} = {s(x, x)} := by
          ext e; simp [S]
        rw [hset, Set.ncard_singleton]
      have hrow : ∑ y : ZMod 5, A x y = 4 := by
        have hlink : ∀ y : ZMod 5,
            {e | (cayleyGraph 5 S hS).IsLink e x y}.ncard =
              if x - y ∈ S then 1 else 0 :=
          ncard_linkEdgeSet_cayleyGraph 5 S hS x
        have hnat : ∑ y : ZMod 5,
            (if x = y then 2 * 1 else if x - y ∈ S then 1 else 0) = 4 := by
          fin_cases x <;> decide
        have hsumR : ∑ y : ZMod 5, A x y =
            ((∑ y : ZMod 5, if x = y then 2 * 1 else if x - y ∈ S then 1 else 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [A, cayleyDoubledLoopAdjMatrix, Matrix.of_apply]
          by_cases hxy : x = y
          · simp only [hxy, ↓reduceIte]
            rw [show {e | (cayleyGraph 5 S hS).IsLoopAt e y}.ncard = 1 by
              have hset : {e | (cayleyGraph 5 S hS).IsLoopAt e y} = {s(y, y)} := by
                ext e; simp [S]
              rw [hset, Set.ncard_singleton]]
            norm_num
          · simp only [hxy, ↓reduceIte, hlink y]
        rw [hsumR, hnat]
        norm_num
      simpa [Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul, mul_one] using hrow
    have hsub : (Matrix.scalar (ZMod 5) (4 : ℝ) - A) *ᵥ v = 0 := by
      have hsc : Matrix.scalar (ZMod 5) (4 : ℝ) = (4 : ℝ) • (1 : Matrix (ZMod 5) (ZMod 5) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsc, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_self]
    have hdet0 : (Matrix.scalar (ZMod 5) (4 : ℝ) - A).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hsub⟩
    have heval : A.charpoly.eval (4 : ℝ) = 0 := by
      rw [Matrix.eval_charpoly]
      exact hdet0
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr (Polynomial.IsRoot.def.mpr heval)
  · simp only [Set.mem_Icc, not_and, not_le]
    intro _; norm_num

/-- On the `2`-regular Cayley graph `K_3 = (ZMod 3, {1, 2})`, `D - A ≠ (2 - 1) • I`. -/
theorem erratum_laplacian_ne_sub_one_smul_id :
    let S : Finset (ZMod 3) := {1, 2}
    let hS : ∀ s ∈ S, -s ∈ S := by decide
    let D : Matrix (ZMod 3) (ZMod 3) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
    let A := cayleyAdjMatrix 3 S ℝ
    (cayleyGraph 3 S hS).IsRegularOfDegree 2 ∧
      D - A ≠ ((2 - 1 : ℝ)) • (1 : Matrix (ZMod 3) (ZMod 3) ℝ) := by
  let S : Finset (ZMod 3) := {1, 2}
  let hS : ∀ s ∈ S, -s ∈ S := symm_zmod3_12
  let D : Matrix (ZMod 3) (ZMod 3) ℝ := Matrix.diagonal fun _ ↦ (2 : ℝ)
  let A := cayleyAdjMatrix 3 S ℝ
  refine ⟨?_, ?_⟩
  · simpa [show S.card = 2 by decide] using isRegularOfDegree_cayleyGraph 3 S hS
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have h01_lhs : (D - A) 0 1 = -1 := by
      have hmem : (-1 : ZMod 3) ∈ S := by dsimp [S]; decide
      simp [D, A, cayleyAdjMatrix_apply, hmem]
    have h01_rhs : (((2 - 1 : ℝ)) • (1 : Matrix (ZMod 3) (ZMod 3) ℝ)) 0 1 = 0 := by
      simp
    rw [h01_lhs, h01_rhs] at h01
    norm_num at h01

/-- On `(ZMod 3, {1, 2})`, distinct characters `1 ≠ 2 : ZMod 3` share the eigenvalue `-1`, so the
set of distinct eigenvalues has cardinality `2` and the deduplicated Ihara product has
degree `4`. -/
theorem erratum_cayley_eigenvalues_not_distinct :
    let S : Finset (ZMod 3) := {1, 2}
    (1 : ZMod 3) ≠ 2 ∧
      cayleyEig 3 S 1 = cayleyEig 3 S 2 ∧
      (cayleySpectrum 3 S).toFinset.card = 2 ∧
      (∏ α ∈ (cayleySpectrum 3 S).toFinset,
        ((1 : ℝ[X]) - Polynomial.C α * Polynomial.X + Polynomial.X ^ 2)).natDegree = 4 := by
  let S : Finset (ZMod 3) := {1, 2}
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hcos2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.cos_two_pi_sub,
      hcos1]
  have heig1 : cayleyEig 3 S 1 = -1 := by
    rw [cayleyEig_def, Finset.sum_pair h12]
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    rw [hv1, hv2]
    norm_num
    rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, hcos1, hcos2]
    ring
  have heig2 : cayleyEig 3 S 2 = -1 := by
    rw [cayleyEig_def, Finset.sum_pair h12]
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    rw [hv1, hv2]
    norm_num
    rw [show 2 * Real.pi * 2 * 2 / 3 = 2 * Real.pi / 3 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, hcos1, hcos2]
    ring
  have hset : (cayleySpectrum 3 S).toFinset = {2, -1} := by
    rw [cayleySpectrum_eq_map 3 S symm_zmod3_12]
    ext α
    simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩
      fin_cases m
      · left
        change cayleyEig 3 S 0 = 2
        rw [cayleyEig_zero, Finset.card_pair h12]; norm_num
      · right; exact heig1
      · right; exact heig2
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [cayleyEig_zero, Finset.card_pair h12]; norm_num⟩
      · exact ⟨1, heig1⟩
  have hcard : (cayleySpectrum 3 S).toFinset.card = 2 := by
    rw [hset, Finset.card_pair (by norm_num)]
  have hdeg : (∏ α ∈ (cayleySpectrum 3 S).toFinset,
      ((1 : ℝ[X]) - Polynomial.C α * Polynomial.X + Polynomial.X ^ 2)).natDegree = 4 := by
    rw [hset, Finset.prod_pair (by norm_num)]
    have hp1 : ((1 : ℝ[X]) - Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.X ^ 2) =
        Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-2) * Polynomial.X + Polynomial.C 1 := by
      simp only [map_one, one_mul, map_neg, map_ofNat]
      ring
    have hp2 : ((1 : ℝ[X]) - Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.X ^ 2) =
        Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
      simp only [map_neg, map_one, neg_mul, sub_neg_eq_add, one_mul]
      ring
    rw [hp1, hp2]
    have hm1 : (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (-2) * Polynomial.X +
        Polynomial.C 1).Monic :=
      Polynomial.leadingCoeff_quadratic (one_ne_zero)
    have hm2 : (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
        Polynomial.C 1).Monic :=
      Polynomial.leadingCoeff_quadratic (one_ne_zero)
    rw [hm1.natDegree_mul hm2, Polynomial.natDegree_quadratic one_ne_zero,
      Polynomial.natDegree_quadratic one_ne_zero]
  exact ⟨h12, heig1.trans heig2.symm, hcard, hdeg⟩

end Section2Errata

end Papers.arxiv_2303_11822
