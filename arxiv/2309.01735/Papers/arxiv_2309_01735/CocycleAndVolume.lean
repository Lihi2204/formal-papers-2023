module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "The
   Dijkgraaf-Witten invariant is a partial case of the photography method", arXiv:2309.01735,
   https://arxiv.org/abs/2309.01735. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Group $n$-Cocycles and Signed Simplex Volume Coboundaries

This module formalizes the inhomogeneous group $n$-cocycle condition and the signed Euclidean
simplex volume coboundary lemma from Sections 2 and 3 of Vassily Olegovich Manturov,
*"The Dijkgraaf-Witten invariant is a partial case of the photography method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.IsGroupCocycle`, `Papers.arxiv_2309_01735.IsAddGroupCocycle`:
  multiplicative and additive inhomogeneous group $n$-cocycle conditions on `Fin n → G`.
- `Papers.arxiv_2309_01735.isGroupCocycle_iff_inhomogeneousCochains_d_eq_zero`:
  equivalence between `IsGroupCocycle` and vanishing of Mathlib's inhomogeneous group cochain
  differential `inhomogeneousCochains.d` for trivial coefficients.
- `Papers.arxiv_2309_01735.isGroupCocycle_three_pachner23_eq`,
  `Papers.arxiv_2309_01735.isGroupCocycle_three_pachner14_eq`,
  `Papers.arxiv_2309_01735.isAddGroupCocycle_three_pachner23_eq`,
  `Papers.arxiv_2309_01735.isAddGroupCocycle_three_pachner14_eq`:
  explicit 3-cocycle algebraic identities with exact induced boundary signs corresponding to the
  Pachner 2-3 and 1-4 moves.
- `Papers.arxiv_2309_01735.not_forall_addGroupCocycle_three_unsigned_pachner23_eq`,
  `Papers.arxiv_2309_01735.not_forall_addGroupCocycle_three_unsigned_pachner14_eq`,
  `Papers.arxiv_2309_01735.signedVolumeCocycle_three_unsigned_pachner23_counterexample`,
  `Papers.arxiv_2309_01735.signedVolumeCocycle_three_unsigned_pachner14_counterexample`:
  counterexamples showing that the literal sign-omitted 3-cocycle displays in the source paper fail
  for general finite-group additive 3-cocycles and for `signedVolumeCocycle 3`, alongside the
  signed repairs.
- `Papers.arxiv_2309_01735.signedSimplexVolume`,
  `Papers.arxiv_2309_01735.abs_signedSimplexVolume_eq_simplexVolume`,
  `Papers.arxiv_2309_01735.signedVolume_projected_simplex_boundary_sum_eq_zero`,
  `Papers.arxiv_2309_01735.signedArea_projected_tetrahedron_eq_zero`,
  `Papers.arxiv_2309_01735.signedVolumeCocycle_isAddGroupCocycle`:
  signed $n$-volume of a simplex in `EuclideanSpace ℝ (Fin n)` agreeing in absolute value with
  Mathlib's `Affine.Simplex.volume`, vanishing of the alternating sum of signed facet volumes of
  any projected $(n+1)$-simplex (and $n=2$ quadrilateral remark), and the resulting additive group
  $n$-cocycle.
- `Papers.arxiv_2309_01735.zmodTwoTypeICocycle`,
  `Papers.arxiv_2309_01735.zmodTwoTypeICocycle_isGroupCocycle`,
  `Papers.arxiv_2309_01735.zmodTwoTypeICocycle_nontrivial`:
  nontrivial 3-cocycle on `Multiplicative (ZMod 2)` valued in `ℤˣ`.

## Source correspondence

- Cocycle condition eq. (1) (`DW-photography-3.tex`, lines 546--549):
  `IsGroupCocycle`, `isGroupCocycle_iff_inhomogeneousCochains_d_eq_zero`.
- Lemma 3.1 (`DW-photography-3.tex`, lines 586--595):
  `signedSimplexVolume`, `abs_signedSimplexVolume_eq_simplexVolume`,
  `signedVolume_projected_boundary_sum_eq_zero`,
  `signedVolume_projected_simplex_boundary_sum_eq_zero`, `signedArea_projected_tetrahedron_eq_zero`,
  `signedVolumeCocycle_isAddGroupCocycle`.
- Displayed 3-cocycle equations (`DW-photography-3.tex`,
  lines 609--612): `isGroupCocycle_three_pachner23_eq`, `isGroupCocycle_three_pachner14_eq`,
  `isAddGroupCocycle_three_pachner23_eq`, `isAddGroupCocycle_three_pachner14_eq`,
  `not_forall_addGroupCocycle_three_unsigned_pachner23_eq`,
  `not_forall_addGroupCocycle_three_unsigned_pachner14_eq`,
  `signedVolumeCocycle_three_unsigned_pachner23_counterexample`,
  `signedVolumeCocycle_three_unsigned_pachner14_counterexample`.

## Formalization Notes

- Displayed 3-cocycle equations (`DW-photography-3.tex`, lines 609--612) omit the alternating
  signs from the 3-cocycle condition (eq. (1), "up to a sign");
  `not_forall_addGroupCocycle_three_unsigned_pachner23_eq`,
  `not_forall_addGroupCocycle_three_unsigned_pachner14_eq`,
  `signedVolumeCocycle_three_unsigned_pachner23_counterexample`, and
  `signedVolumeCocycle_three_unsigned_pachner14_counterexample` refute the literal sign-omitted
  formulas, while `isAddGroupCocycle_three_pachner23_eq` and
  `isAddGroupCocycle_three_pachner14_eq` state the sharp signed forms.
-/

public section

open Finset Matrix MeasureTheory

namespace Papers.arxiv_2309_01735

section GroupCocycles

universe u v

/-- A map $\alpha : G^n \to A$ into a multiplicative abelian group $A$ is an inhomogeneous group
$n$-cocycle if for every $(n+1)$-tuple $(g_0, \dots, g_n) \in G^{n+1}$,
$$\alpha(g_1, \dots, g_n) \prod_{j=0}^{n} \alpha(\partial_j(g_0, \dots, g_n))^{(-1)^{j+1}} = 1,$$
where $\partial_j$ multiplies adjacent entries for $0 \le j < n$ and drops $g_n$ for $j = n$. -/
def IsGroupCocycle {G : Type u} {A : Type v} [Mul G] [CommGroup A] (n : ℕ)
    (α : (Fin n → G) → A) : Prop :=
  ∀ g : Fin (n + 1) → G,
    α (fun i ↦ g i.succ) *
      ∏ j : Fin (n + 1), α (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) = 1

/-- Definitional characterization of `IsGroupCocycle`. -/
theorem isGroupCocycle_def {G : Type u} {A : Type v} [Mul G] [CommGroup A] (n : ℕ)
    (α : (Fin n → G) → A) :
    IsGroupCocycle n α ↔
      ∀ g : Fin (n + 1) → G,
        α (fun i ↦ g i.succ) *
          ∏ j : Fin (n + 1), α (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) = 1 :=
  Iff.rfl

/-- Additive version of the inhomogeneous group $n$-cocycle condition for maps into an additive
abelian group $M$. -/
def IsAddGroupCocycle {G : Type u} {M : Type v} [Mul G] [AddCommGroup M] (n : ℕ)
    (α : (Fin n → G) → M) : Prop :=
  ∀ g : Fin (n + 1) → G,
    α (fun i ↦ g i.succ) +
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • α (Fin.contractNth j (· * ·) g) = 0

/-- Definitional characterization of `IsAddGroupCocycle`. -/
theorem isAddGroupCocycle_def {G : Type u} {M : Type v} [Mul G] [AddCommGroup M] (n : ℕ)
    (α : (Fin n → G) → M) :
    IsAddGroupCocycle n α ↔
      ∀ g : Fin (n + 1) → G,
        α (fun i ↦ g i.succ) +
          ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • α (Fin.contractNth j (· * ·) g) = 0 :=
  Iff.rfl

/-- An additive group $n$-cocycle is equivalent to a multiplicative group $n$-cocycle valued in
`Multiplicative M`. -/
theorem isAddGroupCocycle_iff_isGroupCocycle {G : Type u} {M : Type v} [Mul G] [AddCommGroup M]
    (n : ℕ) (α : (Fin n → G) → M) :
    IsAddGroupCocycle n α ↔ IsGroupCocycle n (fun x ↦ Multiplicative.ofAdd (α x)) := by
  simp only [isAddGroupCocycle_def, isGroupCocycle_def]
  refine forall_congr' fun g ↦ ?_
  have hprod :
      (∏ j : Fin (n + 1),
        Multiplicative.ofAdd (α (Fin.contractNth j (· * ·) g)) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) =
      Multiplicative.ofAdd
        (∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • α (Fin.contractNth j (· * ·) g)) := by
    rw [ofAdd_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ofAdd_zsmul]
  rw [hprod, ← ofAdd_add]
  exact ⟨fun h ↦ by rw [h, ofAdd_zero], fun h ↦ Multiplicative.ofAdd.injective (by simpa using h)⟩

/-- The multiplicative inhomogeneous $n$-cocycle condition agrees with vanishing of Mathlib's
inhomogeneous group cochain differential `inhomogeneousCochains.d` for the trivial
`ℤ[G]`-module `Additive A`. -/
theorem isGroupCocycle_iff_inhomogeneousCochains_d_eq_zero {G : Type} {A : Type v}
    [Monoid G] [CommGroup A] (n : ℕ) (α : (Fin n → G) → A) :
    IsGroupCocycle n α ↔
      inhomogeneousCochains.d (Rep.trivial ℤ G (Additive A)) n
        (fun x ↦ show (Rep.trivial ℤ G (Additive A)).V from Additive.ofMul (α x)) = 0 := by
  constructor
  · intro hα
    funext g
    have hg : (Additive.ofMul
        (α (fun i ↦ g i.succ) *
          ∏ j : Fin (n + 1), α (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) :
        Additive A) = Additive.ofMul (1 : A) := congrArg Additive.ofMul (hα g)
    simp only [ofMul_mul, ofMul_prod, ofMul_zpow, ofMul_one] at hg
    exact hg
  · intro hd g
    have hg := congrFun hd g
    have hg' : (Additive.ofMul
        (α (fun i ↦ g i.succ) *
          ∏ j : Fin (n + 1), α (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) :
        Additive A) = Additive.ofMul (1 : A) := by
      simp only [ofMul_mul, ofMul_prod, ofMul_zpow, ofMul_one]
      exact hg
    exact Additive.ofMul.injective hg'

/-- The constant unit function is a group $n$-cocycle for every $n \in \mathbb{N}$. -/
theorem isGroupCocycle_one {G : Type u} {A : Type v} [Mul G] [CommGroup A] (n : ℕ) :
    IsGroupCocycle n (fun _ : Fin n → G ↦ (1 : A)) := by
  intro g
  simp

private lemma contractNth_four_zero {G : Type*} [Mul G] (g h k l : G) :
    Fin.contractNth (0 : Fin 4) (· * ·) ![g, h, k, l] = ![g * h, k, l] := by
  ext i
  fin_cases i <;> rfl

private lemma contractNth_four_one {G : Type*} [Mul G] (g h k l : G) :
    Fin.contractNth (1 : Fin 4) (· * ·) ![g, h, k, l] = ![g, h * k, l] := by
  ext i
  fin_cases i <;> rfl

private lemma contractNth_four_two {G : Type*} [Mul G] (g h k l : G) :
    Fin.contractNth (2 : Fin 4) (· * ·) ![g, h, k, l] = ![g, h, k * l] := by
  ext i
  fin_cases i <;> rfl

private lemma contractNth_four_three {G : Type*} [Mul G] (g h k l : G) :
    Fin.contractNth (3 : Fin 4) (· * ·) ![g, h, k, l] = ![g, h, k] := by
  ext i
  fin_cases i <;> rfl

private lemma succ_four_vec {G : Type*} (g h k l : G) :
    (fun i : Fin 3 ↦ (![g, h, k, l] : Fin 4 → G) i.succ) = ![h, k, l] := by
  ext i
  fin_cases i <;> rfl

private lemma vec_four_eq {G : Type*} (x : Fin 4 → G) :
    x = ![x 0, x 1, x 2, x 3] := by
  ext i
  fin_cases i <;> rfl

/-- Explicit five-term expansion of the multiplicative 3-cocycle condition. -/
theorem isGroupCocycle_three_iff {G : Type u} {A : Type v} [Mul G] [CommGroup A]
    (α : (Fin 3 → G) → A) :
    IsGroupCocycle 3 α ↔ ∀ g h k l : G,
      α ![h, k, l] * (α ![g * h, k, l])⁻¹ * α ![g, h * k, l] *
        (α ![g, h, k * l])⁻¹ * α ![g, h, k] = 1 := by
  constructor
  · intro hα g h k l
    have h0 := hα ![g, h, k, l]
    rw [Fin.prod_univ_four, succ_four_vec, contractNth_four_zero, contractNth_four_one,
      contractNth_four_two, contractNth_four_three] at h0
    simpa [_root_.zpow_neg_one, mul_assoc] using h0
  · intro hα x
    rw [vec_four_eq x, Fin.prod_univ_four, succ_four_vec, contractNth_four_zero,
      contractNth_four_one, contractNth_four_two, contractNth_four_three]
    simpa [_root_.zpow_neg_one, mul_assoc] using hα (x 0) (x 1) (x 2) (x 3)

/-- Multiplicative 3-cocycle identity with exact induced boundary orientations for the Pachner
2-3 move on a 4-simplex with consecutive edge labels $g, h, k, l$:
$$\alpha[g|h|k] \cdot \alpha[g|hk|l] \cdot \alpha[h|k|l] = \alpha[gh|k|l] \cdot \alpha[g|h|kl].$$ -/
theorem isGroupCocycle_three_pachner23_eq {G : Type u} {A : Type v} [Mul G] [CommGroup A]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (g h k l : G) :
    α ![g, h, k] * α ![g, h * k, l] * α ![h, k, l] =
      α ![g * h, k, l] * α ![g, h, k * l] := by
  have h5 : Additive.ofMul
      (α ![h, k, l] * (α ![g * h, k, l])⁻¹ * α ![g, h * k, l] *
        (α ![g, h, k * l])⁻¹ * α ![g, h, k]) = Additive.ofMul (1 : A) :=
    congrArg Additive.ofMul ((isGroupCocycle_three_iff α).mp hα g h k l)
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h5
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul]
  have h5' :=
    congrArg (· + Additive.ofMul (α ![g * h, k, l]) + Additive.ofMul (α ![g, h, k * l])) h5
  have hl :
      (Additive.ofMul (α ![h, k, l]) + -Additive.ofMul (α ![g * h, k, l]) +
        Additive.ofMul (α ![g, h * k, l]) + -Additive.ofMul (α ![g, h, k * l]) +
        Additive.ofMul (α ![g, h, k])) +
        Additive.ofMul (α ![g * h, k, l]) + Additive.ofMul (α ![g, h, k * l]) =
      Additive.ofMul (α ![g, h, k]) + Additive.ofMul (α ![g, h * k, l]) +
        Additive.ofMul (α ![h, k, l]) := by abel
  have hr :
      (0 : Additive A) + Additive.ofMul (α ![g * h, k, l]) + Additive.ofMul (α ![g, h, k * l]) =
        Additive.ofMul (α ![g * h, k, l]) + Additive.ofMul (α ![g, h, k * l]) := by abel
  rw [hl, hr] at h5'
  exact h5'

/-- Multiplicative 3-cocycle identity for the Pachner 1-4 move subdividing a 3-simplex with
consecutive edge labels $g, h, k$ by a new edge label $l$:
$$\alpha[g|h|k] = \alpha[g|h|kl] \alpha[g|hk|l]^{-1} \alpha[gh|k|l] \alpha[h|k|l]^{-1}.$$ -/
theorem isGroupCocycle_three_pachner14_eq {G : Type u} {A : Type v} [Mul G] [CommGroup A]
    {α : (Fin 3 → G) → A} (hα : IsGroupCocycle 3 α) (g h k l : G) :
    α ![g, h, k] =
      α ![g, h, k * l] * (α ![g, h * k, l])⁻¹ * α ![g * h, k, l] * (α ![h, k, l])⁻¹ := by
  have h23 : Additive.ofMul (α ![g, h, k] * α ![g, h * k, l] * α ![h, k, l]) =
      Additive.ofMul (α ![g * h, k, l] * α ![g, h, k * l]) :=
    congrArg Additive.ofMul (isGroupCocycle_three_pachner23_eq hα g h k l)
  simp only [ofMul_mul] at h23
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv]
  have h23' :=
    congrArg (· + -Additive.ofMul (α ![g, h * k, l]) +
      -Additive.ofMul (α ![h, k, l])) h23
  have hl :
      (Additive.ofMul (α ![g, h, k]) + Additive.ofMul (α ![g, h * k, l]) +
        Additive.ofMul (α ![h, k, l])) +
        -Additive.ofMul (α ![g, h * k, l]) + -Additive.ofMul (α ![h, k, l]) =
      Additive.ofMul (α ![g, h, k]) := by abel
  have hr :
      (Additive.ofMul (α ![g * h, k, l]) + Additive.ofMul (α ![g, h, k * l])) +
        -Additive.ofMul (α ![g, h * k, l]) + -Additive.ofMul (α ![h, k, l]) =
      Additive.ofMul (α ![g, h, k * l]) + -Additive.ofMul (α ![g, h * k, l]) +
        Additive.ofMul (α ![g * h, k, l]) + -Additive.ofMul (α ![h, k, l]) := by abel
  rw [hl, hr] at h23'
  exact h23'

/-- Additive 3-cocycle identity with exact induced boundary signs for the Pachner 2-3 move:
$\alpha[g|h|k] + \alpha[g|hk|l] + \alpha[h|k|l] = \alpha[gh|k|l] + \alpha[g|h|kl]$. -/
theorem isAddGroupCocycle_three_pachner23_eq {G : Type u} {M : Type v} [Mul G] [AddCommGroup M]
    {α : (Fin 3 → G) → M} (hα : IsAddGroupCocycle 3 α) (g h k l : G) :
    α ![g, h, k] + α ![g, h * k, l] + α ![h, k, l] =
      α ![g * h, k, l] + α ![g, h, k * l] := by
  have hmul := isGroupCocycle_three_pachner23_eq
    ((isAddGroupCocycle_iff_isGroupCocycle 3 α).mp hα) g h k l
  have hadd : Multiplicative.ofAdd (α ![g, h, k] + α ![g, h * k, l] + α ![h, k, l]) =
      Multiplicative.ofAdd (α ![g * h, k, l] + α ![g, h, k * l]) := by
    simpa [ofAdd_add] using hmul
  exact Multiplicative.ofAdd.injective hadd

/-- Additive 3-cocycle identity with exact alternating orientation signs for the Pachner 1-4 move:
$\alpha[g|h|k] = \alpha[g|h|kl] - \alpha[g|hk|l] + \alpha[gh|k|l] - \alpha[h|k|l]$. -/
theorem isAddGroupCocycle_three_pachner14_eq {G : Type u} {M : Type v} [Mul G] [AddCommGroup M]
    {α : (Fin 3 → G) → M} (hα : IsAddGroupCocycle 3 α) (g h k l : G) :
    α ![g, h, k] =
      α ![g, h, k * l] - α ![g, h * k, l] + α ![g * h, k, l] - α ![h, k, l] := by
  have h23 := isAddGroupCocycle_three_pachner23_eq hα g h k l
  have h23' := congrArg (· - α ![g, h * k, l] - α ![h, k, l]) h23
  simp only [sub_eq_add_neg] at h23' ⊢
  have hl :
      (α ![g, h, k] + α ![g, h * k, l] + α ![h, k, l]) +
        -α ![g, h * k, l] + -α ![h, k, l] = α ![g, h, k] := by abel
  have hr :
      (α ![g * h, k, l] + α ![g, h, k * l]) +
        -α ![g, h * k, l] + -α ![h, k, l] =
      α ![g, h, k * l] + -α ![g, h * k, l] + α ![g * h, k, l] + -α ![h, k, l] := by abel
  rw [hl, hr] at h23'
  exact h23'

end GroupCocycles

section SignedSimplexVolume

/-- Edge-displacement matrix of an $(n+1)$-tuple of points $p_0, \dots, p_n \in \mathbb{R}^n$,
whose $j$-th column is $p_{j+1} - p_0$. -/
def simplexEdgeMatrix (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ p j.succ i - p 0 i

/-- Definitional equation for `simplexEdgeMatrix`. -/
theorem simplexEdgeMatrix_def (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    simplexEdgeMatrix n p = Matrix.of fun i j ↦ p j.succ i - p 0 i := by rfl

/-- Entrywise evaluation of `simplexEdgeMatrix`. -/
@[simp]
theorem simplexEdgeMatrix_apply (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    simplexEdgeMatrix n p i j = p j.succ i - p 0 i := by rfl

/-- Signed $n$-dimensional Euclidean volume of an ordered $(n+1)$-tuple of vertices
$p_0, \dots, p_n \in \mathbb{R}^n$, given by $\frac{1}{n!} \det(p_1 - p_0, \dots, p_n - p_0)$. -/
noncomputable def signedSimplexVolume (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Nat.factorial n : ℝ))⁻¹ * (simplexEdgeMatrix n p).det

/-- Definitional equation for `signedSimplexVolume`. -/
theorem signedSimplexVolume_def (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    signedSimplexVolume n p = ((Nat.factorial n : ℝ))⁻¹ * (simplexEdgeMatrix n p).det := by rfl

/-- Signed simplex volume is invariant under simultaneous translation of all vertices. -/
theorem signedSimplexVolume_translate (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    signedSimplexVolume n (fun k ↦ p k + c) = signedSimplexVolume n p := by
  rw [signedSimplexVolume_def, signedSimplexVolume_def]
  congr 2
  ext i j
  simp [simplexEdgeMatrix_apply, PiLp.add_apply, sub_eq_add_neg, add_assoc, add_left_comm]

/-- Homogeneous coordinate matrix of an $(n+1)$-tuple of points $p_0, \dots, p_n \in \mathbb{R}^n$,
with top row identically $1$ and lower rows given by the coordinates of $p_0, \dots, p_n$. -/
def homogeneousVertexMatrix (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun i' ↦ p j i') i

/-- Definitional equation for `homogeneousVertexMatrix`. -/
theorem homogeneousVertexMatrix_def (n : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    homogeneousVertexMatrix n p =
      Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun i' ↦ p j i') i := by rfl

private def colZeroSubUnitriangular (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) else if i = 0 then (-1 : ℝ) else 0

private lemma det_colZeroSubUnitriangular (n : ℕ) :
    (colZeroSubUnitriangular n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [colZeroSubUnitriangular]
  · intro i j hij
    have hne : i ≠ j := Fin.ne_of_gt hij
    have hi0 : i ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
    simp [colZeroSubUnitriangular, hne, hi0]

/-- The determinant of the $(n+1) \times (n+1)$ homogeneous coordinate matrix equals the
determinant of the $n \times n$ edge-displacement matrix. -/
theorem det_homogeneousVertexMatrix_eq_det_simplexEdgeMatrix (n : ℕ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    (homogeneousVertexMatrix n p).det = (simplexEdgeMatrix n p).det := by
  have hmul : (homogeneousVertexMatrix n p * colZeroSubUnitriangular n).det =
      (homogeneousVertexMatrix n p).det := by
    rw [Matrix.det_mul, det_colZeroSubUnitriangular, mul_one]
  rw [← hmul, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : (homogeneousVertexMatrix n p * colZeroSubUnitriangular n) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [homogeneousVertexMatrix, colZeroSubUnitriangular]
  have h0succ : ∀ j : Fin n,
      (homogeneousVertexMatrix n p * colZeroSubUnitriangular n) 0 j.succ = 0 := by
    intro j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest :
        ∑ x : Fin n,
          homogeneousVertexMatrix n p 0 x.succ * colZeroSubUnitriangular n x.succ j.succ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [homogeneousVertexMatrix, colZeroSubUnitriangular]
      · intro x _ hxj
        have hxne : x.succ ≠ j.succ := (Fin.succ_injective _).ne hxj
        simp [colZeroSubUnitriangular, hxne]
      · simp
    have hfirst : homogeneousVertexMatrix n p 0 0 * colZeroSubUnitriangular n 0 j.succ = -1 := by
      simp [homogeneousVertexMatrix, colZeroSubUnitriangular, (Fin.succ_ne_zero j).symm]
    rw [hfirst, hrest]
    ring
  have hsub : (homogeneousVertexMatrix n p * colZeroSubUnitriangular n).submatrix
      Fin.succ Fin.succ = simplexEdgeMatrix n p := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest :
        ∑ x : Fin n,
          homogeneousVertexMatrix n p i.succ x.succ * colZeroSubUnitriangular n x.succ j.succ =
            p j.succ i := by
      rw [Finset.sum_eq_single j]
      · simp [homogeneousVertexMatrix, colZeroSubUnitriangular]
      · intro x _ hxj
        have hxne : x.succ ≠ j.succ := (Fin.succ_injective _).ne hxj
        simp [colZeroSubUnitriangular, hxne]
      · simp
    have hfirst :
        homogeneousVertexMatrix n p i.succ 0 * colZeroSubUnitriangular n 0 j.succ = -p 0 i := by
      simp [homogeneousVertexMatrix, colZeroSubUnitriangular, (Fin.succ_ne_zero j).symm]
    rw [hfirst, hrest]
    simp [simplexEdgeMatrix, sub_eq_add_neg, add_comm]
  simp [h00, h0succ, hsub]

/-- Augmented $(n+2) \times (n+2)$ matrix with two identical top rows of ones above the
coordinates of $n + 2$ points in $\mathbb{R}^n$. -/
private def augmentedVertexMatrix (n : ℕ) (q : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun i' ↦ Fin.cases (1 : ℝ) (fun r ↦ q j r) i') i

private lemma det_augmentedVertexMatrix_eq_zero (n : ℕ)
    (q : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) :
    (augmentedVertexMatrix n q).det = 0 := by
  refine Matrix.det_zero_of_row_eq (i := 0) (j := (1 : Fin (n + 2)))
    (fun h ↦ absurd (congrArg Fin.val h) (by simp)) ?_
  ext col
  change (1 : ℝ) = Fin.cases (1 : ℝ) (fun r ↦ q col r) (0 : Fin (n + 1))
  simp

private lemma augmentedVertexMatrix_submatrix_succ_succAbove (n : ℕ)
    (q : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (n + 2)) :
    (augmentedVertexMatrix n q).submatrix Fin.succ k.succAbove =
      homogeneousVertexMatrix n (q ∘ k.succAbove) := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    change Fin.cases (1 : ℝ) (fun r ↦ q (k.succAbove j) r) (0 : Fin (n + 1)) = (1 : ℝ)
    simp
  | succ r =>
    rfl

/-- For any $n + 2$ points $q_0, \dots, q_{n+1} \in \mathbb{R}^n$, the alternating sum of the
signed $n$-volumes of the $n + 2$ codimension-one faces vanishes:
$$\sum_{k=0}^{n+1} (-1)^k \mathrm{Vol}_n(q_0, \dots, \widehat{q_k}, \dots, q_{n+1}) = 0.$$ -/
theorem signedVolume_boundary_sum_eq_zero (n : ℕ)
    (q : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * signedSimplexVolume n (q ∘ k.succAbove) = 0 := by
  have hdet0 := det_augmentedVertexMatrix_eq_zero n q
  rw [Matrix.det_succ_row_zero] at hdet0
  have hdet_sum :
      ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * (simplexEdgeMatrix n (q ∘ k.succAbove)).det = 0 := by
    have h1 : ∀ k : Fin (n + 2),
        (-1 : ℝ) ^ (k : ℕ) * augmentedVertexMatrix n q 0 k *
            ((augmentedVertexMatrix n q).submatrix Fin.succ k.succAbove).det =
          (-1 : ℝ) ^ (k : ℕ) * (simplexEdgeMatrix n (q ∘ k.succAbove)).det := by
      intro k
      have h0k : augmentedVertexMatrix n q 0 k = 1 := rfl
      rw [h0k, mul_one, augmentedVertexMatrix_submatrix_succ_succAbove,
        det_homogeneousVertexMatrix_eq_det_simplexEdgeMatrix]
    simpa only [h1] using hdet0
  calc
    ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * signedSimplexVolume n (q ∘ k.succAbove)
      = ((Nat.factorial n : ℝ))⁻¹ *
          ∑ k : Fin (n + 2),
            (-1 : ℝ) ^ (k : ℕ) * (simplexEdgeMatrix n (q ∘ k.succAbove)).det := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [signedSimplexVolume_def]
        ring
    _ = 0 := by rw [hdet_sum, mul_zero]

/-- Given an $(n+1)$-simplex $\Delta^{n+1}$ in a real vector space $V$ and any linear projection
$\pi : V \to_{\mathbb{R}} \mathbb{R}^n$, the alternating sum of the signed $n$-volumes of the
codimension-one faces of the projected simplex $\pi(\Delta^{n+1})$ vanishes. -/
theorem signedVolume_projected_boundary_sum_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (v : Fin (n + 2) → V) (π : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin (n + 2),
        (-1 : ℝ) ^ (k : ℕ) * signedSimplexVolume n (fun i ↦ π (v (k.succAbove i))) = 0 :=
  signedVolume_boundary_sum_eq_zero n (fun j ↦ π (v j))

/-- Specialization of `signedVolume_projected_boundary_sum_eq_zero` to a genuine
$(n+1)$-simplex `s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)` projected onto
`EuclideanSpace ℝ (Fin n)`. -/
theorem signedVolume_projected_simplex_boundary_sum_eq_zero (n : ℕ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1))
    (π : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin (n + 2),
        (-1 : ℝ) ^ (k : ℕ) * signedSimplexVolume n (fun i ↦ π (s.points (k.succAbove i))) = 0 :=
  signedVolume_projected_boundary_sum_eq_zero n s.points π

/-- Dimension-$2$ quadrilateral identity: projecting a 3-simplex `s` in $\mathbb{R}^3$ onto
$\mathbb{R}^2$ gives a quadrilateral whose two diagonal triangle decompositions have equal sums of
signed areas. -/
theorem signedArea_projected_tetrahedron_eq_zero
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (π : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    signedSimplexVolume 2 (fun i ↦ π (s.points ((0 : Fin 4).succAbove i))) +
        signedSimplexVolume 2 (fun i ↦ π (s.points ((2 : Fin 4).succAbove i))) =
      signedSimplexVolume 2 (fun i ↦ π (s.points ((1 : Fin 4).succAbove i))) +
        signedSimplexVolume 2 (fun i ↦ π (s.points ((3 : Fin 4).succAbove i))) := by
  have hsum := signedVolume_projected_simplex_boundary_sum_eq_zero 2 s π
  rw [Fin.sum_univ_four] at hsum
  have hpow3 : (-1 : ℝ) ^ ((3 : Fin 4) : ℕ) = -1 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_mul]
    at hsum
  have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hsq, one_mul, hpow3, neg_one_mul] at hsum
  linarith

section SimplexVolumeBridge

private noncomputable def stdSimplexPoints (n : ℕ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cases 0 (fun j ↦ EuclideanSpace.single j (1 : ℝ))

private lemma stdSimplexPoints_zero (n : ℕ) : stdSimplexPoints n 0 = 0 := rfl

private lemma stdSimplexPoints_succ (n : ℕ) (j : Fin n) :
    stdSimplexPoints n j.succ = EuclideanSpace.single j (1 : ℝ) := rfl

private lemma affineIndependent_stdSimplexPoints (n : ℕ) :
    AffineIndependent ℝ (stdSimplexPoints n) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (stdSimplexPoints n) 0]
  have hli : LinearIndependent ℝ (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single.linearIndependent
  have heq :
      (fun p : {x : Fin (n + 1) // x ≠ 0} ↦ stdSimplexPoints n p -ᵥ stdSimplexPoints n 0) =
        (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) ∘
          fun p : {x : Fin (n + 1) // x ≠ 0} ↦ p.1.pred p.2 := by
    ext p i
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr p.2
    have hp : p.1.pred p.2 = j := Fin.succ_injective _ (by simpa using hj.symm)
    rw [Function.comp_apply, hp, stdSimplexPoints_zero, vsub_eq_sub, sub_zero, ← hj,
      stdSimplexPoints_succ]
  rw [heq]
  refine hli.comp _ ?_
  intro a b hab
  exact Subtype.ext (Fin.pred_inj.mp hab)

private noncomputable def stdSimplex (n : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := stdSimplexPoints n
  independent := affineIndependent_stdSimplexPoints n

private noncomputable def snocZeroLinearIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (fun i ↦ x i) 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp

private lemma faceOpposite_last_points (n : ℕ) (i : Fin (n + 1)) :
    ((stdSimplex (n + 1)).faceOpposite (Fin.last (n + 1))).points i =
      (stdSimplex (n + 1)).points ((Fin.last (n + 1)).succAbove i) := by
  rw [Affine.Simplex.faceOpposite, Affine.Simplex.face_points]
  congr 1
  have hcard : ({Fin.last (n + 1)}ᶜ : Finset (Fin (n + 2))).card = n + 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  have h1 : ⇑(({Fin.last (n + 1)}ᶜ : Finset (Fin (n + 2))).orderEmbOfFin hcard) =
      ⇑(Fin.succAboveOrderEmb (Fin.last (n + 1))) :=
    (Finset.orderEmbOfFin_unique hcard
      (fun j ↦ Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr (Fin.succAbove_ne _ j)))
      (Fin.succAboveOrderEmb (Fin.last (n + 1))).strictMono).symm
  exact congrFun h1 i

private lemma stdSimplex_faceOpposite_last (n : ℕ) :
    (stdSimplex (n + 1)).faceOpposite (Fin.last (n + 1)) =
      (stdSimplex n).map (snocZeroLinearIsometry n).toAffineIsometry.toAffineMap
        (snocZeroLinearIsometry n).injective := by
  ext i k
  rw [faceOpposite_last_points]
  dsimp only [Affine.Simplex.map]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hl : ((Fin.last (n + 1)).succAbove (0 : Fin (n + 1))) = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last 0)
    change (stdSimplexPoints (n + 1) ((Fin.last (n + 1)).succAbove 0)).ofLp k =
      ((snocZeroLinearIsometry n) (stdSimplexPoints n 0)).ofLp k
    rw [hl, stdSimplexPoints_zero, stdSimplexPoints_zero, map_zero]
  · change (stdSimplexPoints (n + 1) ((Fin.last (n + 1)).succAbove j.succ)).ofLp k =
      ((snocZeroLinearIsometry n) (stdSimplexPoints n j.succ)).ofLp k
    have hs : (Fin.last (n + 1)).succAbove j.succ = j.succ.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j.succ)
    have hjc : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hs, hjc, stdSimplexPoints_succ, stdSimplexPoints_succ]
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp [snocZeroLinearIsometry, PiLp.single_apply]
    · simp [snocZeroLinearIsometry, PiLp.single_apply, Fin.castSucc_inj]

private lemma stdSimplex_height_last (n : ℕ) :
    (stdSimplex (n + 1)).height (Fin.last (n + 1)) = 1 := by
  have hfoot : (stdSimplex (n + 1)).altitudeFoot (Fin.last (n + 1)) = 0 := by
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        affineSpan ℝ
          (Set.range ((stdSimplex (n + 1)).faceOpposite (Fin.last (n + 1))).points) := by
      rw [stdSimplex_faceOpposite_last]
      refine mem_affineSpan ℝ ⟨0, ?_⟩
      change snocZeroLinearIsometry n (stdSimplexPoints n 0) = 0
      rw [stdSimplexPoints_zero, map_zero]
    have hortho :
        (stdSimplex (n + 1)).points (Fin.last (n + 1)) -ᵥ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          (affineSpan ℝ (Set.range
            ((stdSimplex (n + 1)).faceOpposite (Fin.last (n + 1))).points)).directionᗮ := by
      rw [direction_affineSpan, Submodule.mem_orthogonal]
      intro v hv
      have hlast : v (Fin.last n) = 0 := by
        have hsub : vectorSpan ℝ (Set.range
            ((stdSimplex (n + 1)).faceOpposite (Fin.last (n + 1))).points) ≤
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) ∘ₗ
              (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap).ker := by
          rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (Set.mem_range_self (0 : Fin (n + 1)))]
          refine Submodule.span_le.mpr ?_
          rintro y ⟨_, ⟨⟨i, rfl⟩, _⟩, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, LinearMap.proj_apply, WithLp.linearEquiv_apply]
          dsimp only
          rw [vsub_eq_sub, stdSimplex_faceOpposite_last]
          change (snocZeroLinearIsometry n (stdSimplexPoints n i) -
            snocZeroLinearIsometry n (stdSimplexPoints n 0)) (Fin.last n) = 0
          simp [snocZeroLinearIsometry]
        exact LinearMap.mem_ker.mp (hsub hv)
      have hpt : (stdSimplex (n + 1)).points (Fin.last (n + 1)) =
          EuclideanSpace.single (Fin.last n) (1 : ℝ) := rfl
      rw [vsub_eq_sub, sub_zero, hpt, EuclideanSpace.inner_single_right]
      simp [hlast]
    have hproj := EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mpr ⟨hzero_mem, hortho⟩
    exact hproj
  rw [Affine.Simplex.height, hfoot, dist_zero_right]
  have hpt : (stdSimplex (n + 1)).points (Fin.last (n + 1)) =
      EuclideanSpace.single (Fin.last n) (1 : ℝ) := rfl
  rw [hpt, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.single_apply]

private lemma stdSimplex_volume (n : ℕ) :
    (stdSimplex n).volume = ((Nat.factorial n : ℝ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Affine.Simplex.volume_eq (stdSimplex (n + 1)) (Fin.last (n + 1)),
      stdSimplex_height_last, stdSimplex_faceOpposite_last,
      Affine.Simplex.volume_map (stdSimplex n) (snocZeroLinearIsometry n).toAffineIsometry,
      ih, Nat.factorial_succ, Nat.cast_mul]
    field_simp

/-- The absolute value of `signedSimplexVolume n s.points` agrees with Mathlib's canonical
Euclidean simplex volume `s.volume` for every `s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n`.
-/
theorem abs_signedSimplexVolume_eq_simplexVolume {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    |signedSimplexVolume n s.points| = s.volume := by
  let A : Matrix (Fin n) (Fin n) ℝ := simplexEdgeMatrix n s.points
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A.toEuclideanLin
  have hT_single : ∀ j : Fin n,
      T (EuclideanSpace.single j (1 : ℝ)) = s.points j.succ - s.points 0 := by
    intro j
    ext i
    simp only [T, A, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [← EuclideanSpace.basisFun_apply (Fin n) ℝ j]
    change ((Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (simplexEdgeMatrix n s.points))
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)).ofLp i =
        (s.points j.succ - s.points 0).ofLp i
    rw [Matrix.toLin_self]
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [PiLp.smul_apply, simplexEdgeMatrix_apply]
    · intro k _ hki
      simp [PiLp.smul_apply, hki.symm]
    · simp
  have hT_inj : Function.Injective T := by
    have hli_edges : LinearIndependent ℝ (fun j : Fin n ↦ s.points j.succ -ᵥ s.points 0) := by
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
      refine hli.comp (fun j : Fin n ↦ ⟨j.succ, Fin.succ_ne_zero j⟩) ?_
      intro a b hab
      exact Fin.succ_injective _ (congrArg Subtype.val hab)
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hrepr : x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm
    have hlin : (∑ j : Fin n, x j • (s.points j.succ -ᵥ s.points 0)) = 0 := by
      have hx' := congrArg T hrepr
      rw [hx, map_sum] at hx'
      simp only [map_smul, hT_single] at hx'
      exact hx'.symm
    have hzero := (linearIndependent_iff'.mp hli_edges) Finset.univ x hlin
    ext j
    exact hzero j (Finset.mem_univ j)
  let f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ T x + s.points 0
      linear := T
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, map_add]
        abel }
  have hf_inj : Function.Injective f := (add_left_injective (s.points 0)).comp hT_inj
  have hf_pts : ∀ k : Fin (n + 1), f ((stdSimplex n).points k) = s.points k := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change T (stdSimplexPoints n 0) + s.points 0 = s.points 0
      rw [stdSimplexPoints_zero, map_zero, zero_add]
    · change T (stdSimplexPoints n j.succ) + s.points 0 = s.points j.succ
      rw [stdSimplexPoints_succ, hT_single]
      abel
  have hs_map : s = (stdSimplex n).map f hf_inj := by
    ext k i
    exact (hf_pts k ▸ rfl)
  have hvol_s : s.volume = MeasureSpace.volume.real s.closedInterior :=
    s.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin
  have hvol_std : (stdSimplex n).volume = MeasureSpace.volume.real (stdSimplex n).closedInterior :=
    (stdSimplex n).volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin
  have hmeas_eq : MeasureSpace.volume s.closedInterior =
      ENNReal.ofReal |A.det| * MeasureSpace.volume (stdSimplex n).closedInterior := by
    rw [hs_map, Affine.Simplex.closedInterior_map (stdSimplex n) hf_inj]
    have himg : f '' (stdSimplex n).closedInterior =
        (fun y ↦ y + (-s.points 0)) ⁻¹' (T '' (stdSimplex n).closedInterior) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, f, AffineMap.coe_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by abel⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, by rw [hxy]; abel⟩
    rw [himg, MeasureTheory.measure_preimage_add_right]
    have hdet : LinearMap.det T = A.det := by
      rw [show T = Matrix.toEuclideanLin A from rfl, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        LinearMap.det_toLin]
    simp [hdet]
  rw [hvol_s, measureReal_def, hmeas_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, ← hvol_std, stdSimplex_volume,
    signedSimplexVolume_def, abs_mul, abs_of_nonneg (by positivity), mul_comm]

end SimplexVolumeBridge

/-- Partial-sum vertices in $\mathbb{R}^n$ generated by a sequence of $m$ edge steps. -/
def partialSumVertices (n m : ℕ) (g : Fin m → Multiplicative (EuclideanSpace ℝ (Fin n)))
    (k : Fin (m + 1)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)), Multiplicative.toAdd (g i)

/-- Definitional equation for `partialSumVertices`. -/
theorem partialSumVertices_def (n m : ℕ) (g : Fin m → Multiplicative (EuclideanSpace ℝ (Fin n)))
    (k : Fin (m + 1)) :
    partialSumVertices n m g k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)),
        Multiplicative.toAdd (g i) := by rfl

/-- The signed $n$-volume cocycle on `Multiplicative (EuclideanSpace ℝ (Fin n))`,
evaluating `signedSimplexVolume` on the cumulative vertex path $0, g_0, g_0 + g_1, \dots$. -/
noncomputable def signedVolumeCocycle (n : ℕ)
    (g : Fin n → Multiplicative (EuclideanSpace ℝ (Fin n))) : ℝ :=
  signedSimplexVolume n (partialSumVertices n n g)

/-- Definitional equation for `signedVolumeCocycle`. -/
theorem signedVolumeCocycle_def (n : ℕ)
    (g : Fin n → Multiplicative (EuclideanSpace ℝ (Fin n))) :
    signedVolumeCocycle n g = signedSimplexVolume n (partialSumVertices n n g) := by rfl

/-- Partial sums start at `0` at index `0`. -/
@[simp]
theorem partialSumVertices_zero (n m : ℕ)
    (g : Fin m → Multiplicative (EuclideanSpace ℝ (Fin n))) :
    partialSumVertices n m g 0 = 0 := by
  rw [partialSumVertices_def]
  simp

/-- Stepping to `r.succ` adds `Multiplicative.toAdd (g r)` to the partial sum. -/
@[simp]
theorem partialSumVertices_succ (n m : ℕ)
    (g : Fin m → Multiplicative (EuclideanSpace ℝ (Fin n))) (r : Fin m) :
    partialSumVertices n m g r.succ =
      partialSumVertices n m g r.castSucc + Multiplicative.toAdd (g r) := by
  rw [partialSumVertices_def, partialSumVertices_def]
  have hfilter :
      Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (r.succ : ℕ)) =
        insert r (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (r.castSucc : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have hnotmem :
      r ∉ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (r.castSucc : ℕ)) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

private lemma partialSumVertices_comp_succAbove_zero (n : ℕ)
    (g : Fin (n + 1) → Multiplicative (EuclideanSpace ℝ (Fin n))) :
    partialSumVertices n (n + 1) g ∘ (0 : Fin (n + 2)).succAbove =
      fun k ↦ partialSumVertices n n (fun i ↦ g i.succ) k + Multiplicative.toAdd (g 0) := by
  funext k
  induction k using Fin.induction with
  | zero =>
    change partialSumVertices n (n + 1) g (0 : Fin (n + 1)).succ =
      partialSumVertices n n (fun i ↦ g i.succ) 0 + Multiplicative.toAdd (g 0)
    rw [partialSumVertices_succ, Fin.castSucc_zero, partialSumVertices_zero,
      partialSumVertices_zero, zero_add]
  | succ k ih =>
    have hk : ((0 : Fin (n + 2)).succAbove k.succ) = k.succ.succ := rfl
    have hk' : ((0 : Fin (n + 2)).succAbove k.castSucc) = k.succ.castSucc := rfl
    simp only [Function.comp_apply] at ih ⊢
    rw [hk, partialSumVertices_succ, ← hk', ih, partialSumVertices_succ]
    abel

private lemma partialSumVertices_comp_succAbove_succ (n : ℕ)
    (g : Fin (n + 1) → Multiplicative (EuclideanSpace ℝ (Fin n))) (j : Fin (n + 1)) :
    partialSumVertices n (n + 1) g ∘ j.succ.succAbove =
      partialSumVertices n n (Fin.contractNth j (· * ·) g) := by
  funext k
  induction k using Fin.induction with
  | zero =>
    have h0 : j.succ.succAbove (0 : Fin (n + 1)) = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
    simp only [Function.comp_apply, h0, partialSumVertices_zero]
  | succ k ih =>
    simp only [Function.comp_apply] at ih ⊢
    rcases lt_trichotomy (k : ℕ) (j : ℕ) with hlt | heq | hgt
    · have hkj : k.castSucc < j := by simpa [Fin.lt_def] using hlt
      have hk1 : k.castSucc.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hkj.le
      have hk2 : k.succ.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hkj
      rw [Fin.succAbove_of_castSucc_lt _ _ hk1] at ih
      rw [Fin.succAbove_of_castSucc_lt _ _ hk2, ← Fin.succ_castSucc, partialSumVertices_succ, ih,
        partialSumVertices_succ, Fin.contractNth_apply_of_lt j (· * ·) g k hlt]
    · have hj_eq : j = k.castSucc := Fin.ext heq.symm
      subst hj_eq
      have hk1 : k.castSucc.castSucc < k.castSucc.succ := Fin.castSucc_lt_succ
      have hk2 : k.castSucc.succ ≤ k.succ.castSucc := le_rfl
      rw [Fin.succAbove_of_castSucc_lt _ _ hk1] at ih
      rw [Fin.succAbove_of_le_castSucc _ _ hk2, partialSumVertices_succ, ← Fin.succ_castSucc,
        partialSumVertices_succ, ih, partialSumVertices_succ,
        Fin.contractNth_apply_of_eq k.castSucc (· * ·) g k rfl, toAdd_mul, add_assoc]
    · have hjk : j < k.castSucc := by simpa [Fin.lt_def] using hgt
      have hk1 : j.succ ≤ k.castSucc.castSucc := Fin.succ_le_castSucc_iff.mpr hjk
      have hk2 : j.succ ≤ k.succ.castSucc :=
        Fin.succ_le_castSucc_iff.mpr (lt_trans hjk Fin.castSucc_lt_succ)
      rw [Fin.succAbove_of_le_castSucc _ _ hk1] at ih
      rw [Fin.succAbove_of_le_castSucc _ _ hk2]
      have hstep : k.succ.succ = (k.succ).succ := rfl
      rw [hstep, partialSumVertices_succ, ← Fin.succ_castSucc, ih, partialSumVertices_succ,
        Fin.contractNth_apply_of_gt j (· * ·) g k hgt]

/-- The signed $n$-volume functional on consecutive edge displacements in $\mathbb{R}^n$ is an
additive group $n$-cocycle on `Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
theorem signedVolumeCocycle_isAddGroupCocycle (n : ℕ) :
    IsAddGroupCocycle n (signedVolumeCocycle n) := by
  intro g
  have hsum := signedVolume_boundary_sum_eq_zero n (partialSumVertices n (n + 1) g)
  rw [Fin.sum_univ_succ] at hsum
  have h0 :
      signedSimplexVolume n (partialSumVertices n (n + 1) g ∘ (0 : Fin (n + 2)).succAbove) =
        signedVolumeCocycle n (fun i ↦ g i.succ) := by
    rw [partialSumVertices_comp_succAbove_zero, signedSimplexVolume_translate]
    rfl
  have htail : ∀ j : Fin (n + 1),
      (-1 : ℝ) ^ ((j.succ : ℕ)) *
          signedSimplexVolume n (partialSumVertices n (n + 1) g ∘ j.succ.succAbove) =
        ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
          signedVolumeCocycle n (Fin.contractNth j (· * ·) g) := by
    intro j
    rw [partialSumVertices_comp_succAbove_succ, Fin.val_succ, zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    rfl
  simp only [Fin.val_zero, pow_zero, one_mul, h0, htail] at hsum
  exact hsum

end SignedSimplexVolume

section CocycleDisplaysAndExamples

private lemma partialSumVertices_three_one
    (g : Fin 3 → Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    partialSumVertices 3 3 g 1 = Multiplicative.toAdd (g 0) := by
  change partialSumVertices 3 3 g (0 : Fin 3).succ = _
  rw [partialSumVertices_succ, Fin.castSucc_zero, partialSumVertices_zero, zero_add]

private lemma partialSumVertices_three_two
    (g : Fin 3 → Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    partialSumVertices 3 3 g 2 = Multiplicative.toAdd (g 0) + Multiplicative.toAdd (g 1) := by
  change partialSumVertices 3 3 g (1 : Fin 3).succ = _
  rw [partialSumVertices_succ]
  change partialSumVertices 3 3 g 1 + Multiplicative.toAdd (g 1) = _
  rw [partialSumVertices_three_one]

private lemma partialSumVertices_three_three
    (g : Fin 3 → Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    partialSumVertices 3 3 g 3 =
      Multiplicative.toAdd (g 0) + Multiplicative.toAdd (g 1) + Multiplicative.toAdd (g 2) := by
  change partialSumVertices 3 3 g (2 : Fin 3).succ = _
  rw [partialSumVertices_succ]
  change partialSumVertices 3 3 g 2 + Multiplicative.toAdd (g 2) = _
  rw [partialSumVertices_three_two]

private lemma signedVolumeCocycle_three_basis_eq_sixth :
    signedVolumeCocycle 3
        ![Multiplicative.ofAdd (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
          Multiplicative.ofAdd (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
          Multiplicative.ofAdd (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))] =
      (6 : ℝ)⁻¹ := by
  rw [signedVolumeCocycle_def, signedSimplexVolume_def]
  have hmat :
      simplexEdgeMatrix 3
        (partialSumVertices 3 3
          ![Multiplicative.ofAdd (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
            Multiplicative.ofAdd (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
            Multiplicative.ofAdd (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))]) =
      Matrix.of fun i j : Fin 3 ↦ if (i : ℕ) ≤ (j : ℕ) then (1 : ℝ) else 0 := by
    ext i j
    rw [simplexEdgeMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.succ, partialSumVertices_zero, partialSumVertices_three_one,
        partialSumVertices_three_two, partialSumVertices_three_three]
  rw [hmat, Matrix.det_of_isUpperTriangular]
  · norm_num
  · intro i j hij
    have hlt : j < i := hij
    simp [hlt.not_ge]

private lemma signedVolumeCocycle_three_zero_first
    (b c : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    signedVolumeCocycle 3 ![1, b, c] = 0 := by
  rw [signedVolumeCocycle_def, signedSimplexVolume_def]
  have hcol0 : ∀ i : Fin 3,
      simplexEdgeMatrix 3 (partialSumVertices 3 3 ![1, b, c]) i 0 = 0 := by
    intro i
    rw [simplexEdgeMatrix_apply]
    change (partialSumVertices 3 3 ![1, b, c] 1).ofLp i -
      (partialSumVertices 3 3 ![1, b, c] 0).ofLp i = 0
    rw [partialSumVertices_three_one, partialSumVertices_zero]
    simp
  have hdet : (simplexEdgeMatrix 3 (partialSumVertices 3 3 ![1, b, c])).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
  rw [hdet, mul_zero]

private lemma signedVolumeCocycle_three_zero_last
    (a b : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    signedVolumeCocycle 3 ![a, b, 1] = 0 := by
  rw [signedVolumeCocycle_def, signedSimplexVolume_def]
  have hcol : ∀ i : Fin 3,
      simplexEdgeMatrix 3 (partialSumVertices 3 3 ![a, b, 1]) i 1 =
        simplexEdgeMatrix 3 (partialSumVertices 3 3 ![a, b, 1]) i 2 := by
    intro i
    rw [simplexEdgeMatrix_apply, simplexEdgeMatrix_apply]
    change (partialSumVertices 3 3 ![a, b, 1] 2).ofLp i -
        (partialSumVertices 3 3 ![a, b, 1] 0).ofLp i =
      (partialSumVertices 3 3 ![a, b, 1] 3).ofLp i -
        (partialSumVertices 3 3 ![a, b, 1] 0).ofLp i
    rw [partialSumVertices_three_two, partialSumVertices_three_three, partialSumVertices_zero]
    simp
  have hdet : (simplexEdgeMatrix 3 (partialSumVertices 3 3 ![a, b, 1])).det = 0 :=
    Matrix.det_zero_of_column_eq (by decide : (1 : Fin 3) ≠ 2) hcol
  rw [hdet, mul_zero]

private lemma signedVolumeCocycle_three_zero_mid
    (a c : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    signedVolumeCocycle 3 ![a, 1, c] = 0 := by
  rw [signedVolumeCocycle_def, signedSimplexVolume_def]
  have hcol : ∀ i : Fin 3,
      simplexEdgeMatrix 3 (partialSumVertices 3 3 ![a, 1, c]) i 0 =
        simplexEdgeMatrix 3 (partialSumVertices 3 3 ![a, 1, c]) i 1 := by
    intro i
    rw [simplexEdgeMatrix_apply, simplexEdgeMatrix_apply]
    change (partialSumVertices 3 3 ![a, 1, c] 1).ofLp i -
        (partialSumVertices 3 3 ![a, 1, c] 0).ofLp i =
      (partialSumVertices 3 3 ![a, 1, c] 2).ofLp i -
        (partialSumVertices 3 3 ![a, 1, c] 0).ofLp i
    rw [partialSumVertices_three_one, partialSumVertices_three_two, partialSumVertices_zero]
    simp
  have hdet : (simplexEdgeMatrix 3 (partialSumVertices 3 3 ![a, 1, c])).det = 0 :=
    Matrix.det_zero_of_column_eq (by decide : (0 : Fin 3) ≠ 1) hcol
  rw [hdet, mul_zero]

private def zmodTwoCoboundaryBeta (a b : Multiplicative (ZMod 2)) : ℤ :=
  if Multiplicative.toAdd a = 1 ∧ Multiplicative.toAdd b = 0 then 1 else 0

private def zmodTwoSigned3Cocycle (x : Fin 3 → Multiplicative (ZMod 2)) : ℤ :=
  zmodTwoCoboundaryBeta (x 1) (x 2) - zmodTwoCoboundaryBeta (x 0 * x 1) (x 2) +
    zmodTwoCoboundaryBeta (x 0) (x 1 * x 2) - zmodTwoCoboundaryBeta (x 0) (x 1)

private lemma zmodTwoSigned3Cocycle_isAddGroupCocycle :
    IsAddGroupCocycle 3 zmodTwoSigned3Cocycle := by
  intro g
  rw [vec_four_eq g, Fin.sum_univ_four, succ_four_vec, contractNth_four_zero,
    contractNth_four_one, contractNth_four_two, contractNth_four_three]
  generalize g 0 = a; generalize g 1 = b; generalize g 2 = c; generalize g 3 = d
  revert a b c d
  decide

/-- **Counterexample (`DW-photography-3.tex:610`)**: even over finite groups
`[Group G] [Fintype G]`, the literal signless 2-3 display
$\alpha[g|h|k] + \alpha[gh|k|l] + \alpha[g|h|kl] = \alpha[g|hk|l] + \alpha[h|k|l]$ fails for an
additive 3-cocycle; the exact identity is `isAddGroupCocycle_three_pachner23_eq`. -/
theorem not_forall_addGroupCocycle_three_unsigned_pachner23_eq :
    ¬ (∀ {G M : Type} [Group G] [Fintype G] [AddCommGroup M] (α : (Fin 3 → G) → M),
        IsAddGroupCocycle 3 α → ∀ g h k l : G,
          α ![g, h, k] + α ![g * h, k, l] + α ![g, h, k * l] =
            α ![g, h * k, l] + α ![h, k, l]) := by
  intro H
  have hbad := H zmodTwoSigned3Cocycle zmodTwoSigned3Cocycle_isAddGroupCocycle
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)
  revert hbad
  decide

/-- **Counterexample (`DW-photography-3.tex:612`)**: even over finite groups
`[Group G] [Fintype G]`, the literal signless 1-4 display
$\alpha[g|h|k] = \alpha[g|h|kl] + \alpha[gh|k|l] + \alpha[g|hk|l] + \alpha[h|k|l]$ fails for an
additive 3-cocycle; the exact alternating identity is `isAddGroupCocycle_three_pachner14_eq`. -/
theorem not_forall_addGroupCocycle_three_unsigned_pachner14_eq :
    ¬ (∀ {G M : Type} [Group G] [Fintype G] [AddCommGroup M] (α : (Fin 3 → G) → M),
        IsAddGroupCocycle 3 α → ∀ g h k l : G,
          α ![g, h, k] =
            α ![g, h, k * l] + α ![g * h, k, l] + α ![g, h * k, l] + α ![h, k, l]) := by
  intro H
  have hbad := H zmodTwoSigned3Cocycle zmodTwoSigned3Cocycle_isAddGroupCocycle
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  revert hbad
  decide

/-- Explicit `signedVolumeCocycle 3` counterexample showing that the literal signless 2-3 display
(`DW-photography-3.tex:610`) fails for signed Euclidean 3-volume. -/
theorem signedVolumeCocycle_three_unsigned_pachner23_counterexample :
    IsAddGroupCocycle 3 (signedVolumeCocycle 3) ∧
      ∃ g h k l : Multiplicative (EuclideanSpace ℝ (Fin 3)),
        signedVolumeCocycle 3 ![g, h, k] + signedVolumeCocycle 3 ![g * h, k, l] +
            signedVolumeCocycle 3 ![g, h, k * l] ≠
          signedVolumeCocycle 3 ![g, h * k, l] + signedVolumeCocycle 3 ![h, k, l] := by
  refine ⟨signedVolumeCocycle_isAddGroupCocycle 3, ?_⟩
  let e0 : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 0 (1 : ℝ))
  let e1 : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 1 (1 : ℝ))
  let e2 : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 2 (1 : ℝ))
  refine ⟨e0, e1, e2, 1, fun hbad ↦ ?_⟩
  simp only [mul_one] at hbad
  rw [signedVolumeCocycle_three_zero_last (e0 * e1) e2,
    signedVolumeCocycle_three_zero_last e0 (e1 * e2),
    signedVolumeCocycle_three_zero_last e1 e2,
    signedVolumeCocycle_three_basis_eq_sixth] at hbad
  norm_num at hbad

/-- Explicit `signedVolumeCocycle 3` counterexample showing that the literal signless 1-4 display
(`DW-photography-3.tex:612`) fails for signed Euclidean 3-volume. -/
theorem signedVolumeCocycle_three_unsigned_pachner14_counterexample :
    IsAddGroupCocycle 3 (signedVolumeCocycle 3) ∧
      ∃ g h k l : Multiplicative (EuclideanSpace ℝ (Fin 3)),
        signedVolumeCocycle 3 ![g, h, k] ≠
          signedVolumeCocycle 3 ![g, h, k * l] + signedVolumeCocycle 3 ![g * h, k, l] +
            signedVolumeCocycle 3 ![g, h * k, l] + signedVolumeCocycle 3 ![h, k, l] := by
  refine ⟨signedVolumeCocycle_isAddGroupCocycle 3, ?_⟩
  let e0 : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 0 (1 : ℝ))
  let e1 : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 1 (1 : ℝ))
  let e2 : Multiplicative (EuclideanSpace ℝ (Fin 3)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 2 (1 : ℝ))
  refine ⟨e0, e1, 1, e2, fun hbad ↦ ?_⟩
  simp only [one_mul, mul_one] at hbad
  rw [signedVolumeCocycle_three_zero_last e0 e1,
    signedVolumeCocycle_three_zero_mid (e0 * e1) e2,
    signedVolumeCocycle_three_zero_mid e1 e2,
    signedVolumeCocycle_three_basis_eq_sixth] at hbad
  norm_num at hbad

/-- The nontrivial Type-I group 3-cocycle on `Multiplicative (ZMod 2)` valued in `ℤˣ`, given by
$\alpha[a|b|c] = (-1)^{a \cdot b \cdot c}$. -/
def zmodTwoTypeICocycle (x : Fin 3 → Multiplicative (ZMod 2)) : ℤˣ :=
  (-1 : ℤˣ) ^
    ((Multiplicative.toAdd (x 0)).val * (Multiplicative.toAdd (x 1)).val *
      (Multiplicative.toAdd (x 2)).val)

/-- Definitional equation for `zmodTwoTypeICocycle`. -/
theorem zmodTwoTypeICocycle_def (x : Fin 3 → Multiplicative (ZMod 2)) :
    zmodTwoTypeICocycle x =
      (-1 : ℤˣ) ^
        ((Multiplicative.toAdd (x 0)).val * (Multiplicative.toAdd (x 1)).val *
          (Multiplicative.toAdd (x 2)).val) := by rfl

/-- `zmodTwoTypeICocycle` is a genuine multiplicative group 3-cocycle on `Multiplicative (ZMod 2)`.
-/
theorem zmodTwoTypeICocycle_isGroupCocycle : IsGroupCocycle 3 zmodTwoTypeICocycle := by
  rw [isGroupCocycle_three_iff]
  intro g h k l
  revert g h k l
  decide

/-- `zmodTwoTypeICocycle` is nontrivial: it takes the value `-1 ≠ 1` on `(1, 1, 1)`. -/
theorem zmodTwoTypeICocycle_nontrivial :
    zmodTwoTypeICocycle ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1] ≠
      1 := by
  decide

end CocycleDisplaysAndExamples

end Papers.arxiv_2309_01735
