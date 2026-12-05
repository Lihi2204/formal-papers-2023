module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Decompositions of \(q\)-Matroids Using Cyclic Flats", arXiv:2302.02260,
   https://arxiv.org/abs/2302.02260, DOI: https://doi.org/10.1137/23m156358x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Irreducible
public import PaperLib.Combinatorics.QMatroid.PartialSpread
public import PaperLib.Combinatorics.QMatroid.Representable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases

/-!
# Desarguesian and Hall 2-Spread Q-Matroids in $\mathbb{F}_3^4$

This module formalizes the two 2-spread $q$-matroids $\mathcal{M}_1$ (Desarguesian) and
$\mathcal{M}_2$ (Hall) on $\mathbb{F}_3^4$ from Gluesing-Luerssen and Jany (2023):

1. **Spread sets and 2-spreads**: construction of the 9-element matrix spread sets `dim4A1`
   (a subspace of $\mathbb{F}_3^{2 \times 2}$) and `dim4A2` (not additively closed), the
   associated 2-spreads `dim4V1` and `dim4V2` of cardinality $10 = 3^2 + 1$ in $\mathbb{F}_3^4$,
   and the resulting irreducible rank-2 $q$-matroids `dim4M1` and `dim4M2`.
2. **Non-equivalence and non-lattice-equivalence**: proof via the purely lattice-theoretic
   regulus-transversal property (`HasRegulusProperty`) — verified for `dim4V1` via `fin4ToGF9Prod`
   and refuted for `dim4V2` by two explicit 2-dimensional transversals — that
   `¬ Nonempty (dim4M1.LatticeEquiv dim4M2)` and `¬ dim4M1.IsEquiv dim4M2`.
3. **Flats, open spaces, cyclic flats, and flat-lattice isomorphism**: verification that flats,
   open spaces, and cyclic flats of both `dim4M1` and `dim4M2` equal
   $\mathcal{V}_i \cup \{0, \mathbb{F}_3^4\}$ with meet and join given by intersection and sum,
   plus a rank- and dimension-preserving isomorphism `dim4M1.Flat ≃o dim4M2.Flat`.
4. **Representability separation**: proof that `dim4M1 = QMatroid.ofMatrix (ZMod 3) dim4G` is
   representable over $\mathbb{F}_9 = \mathbb{F}_3[\omega]/(\omega^2 + 2\omega + 2)$, whereas
   `dim4M2` is not representable over any field extension `K` of $\mathbb{F}_3$.

## Main declarations

- `dim4A1`, `dim4A2`, `mem_dim4A1_iff`, `dim4A1_isSpreadSet`, `dim4A2_isSpreadSet`,
  `dim4A1_add_mem`, `dim4A1_exists_submodule`, `dim4A2_not_add_closed`,
  `dim4A2_not_exists_submodule`, `spreadPlaneInf`, `spreadPlane`, `mem_spreadPlaneInf_iff`,
  `mem_spreadPlane_iff`, `spreadPlaneInf_finrank`, `spreadPlane_finrank`, `spreadPlane_injective`,
  `spreadPlane_ne_inf`, `spreadPlane_inf_eq_bot_of_det_ne_zero`.
- `dim4V1`, `dim4V2`, `dim4V1_isPartialSpread`, `dim4V2_isPartialSpread`, `dim4V1_ncard`,
  `dim4V2_ncard`, `dim4V1_isSpread`, `dim4V2_isSpread`, `dim4M1`, `dim4M2`, `dim4M1_rank`,
  `dim4M2_rank`, `dim4M1_isIrreducible`, `dim4M2_isIrreducible`.
- `gf9Poly`, `gf9Poly_irreducible`, `GF9`, `ω9`, `ω9_def`, `α9`, `α9_def`, `fin4ToGF9Prod`,
  `mem_dim4V1_iff_exists_gf9_line`, `orderIso_finrank_eq`, `HasRegulusProperty`,
  `dim4V1_hasRegulusProperty`, `dim4V2_not_hasRegulusProperty`, `dim4M1_not_latticeEquiv_dim4M2`,
  `dim4M1_not_isEquiv_dim4M2`, `dim4V1_not_exists_linearEquiv_dim4V2`.
- `dim4M1_isFlat_iff`, `dim4M1_isOpen_iff`, `dim4M1_isCyclicFlat_iff`, `dim4M2_isFlat_iff`,
  `dim4M2_isOpen_iff`, `dim4M2_isCyclicFlat_iff`, `dim4M1_flat_carrier_inf`,
  `dim4M1_flat_carrier_sup`, `dim4M2_flat_carrier_inf`, `dim4M2_flat_carrier_sup`,
  `dim4M1_cyclicFlat_carrier_inf`, `dim4M1_cyclicFlat_carrier_sup`,
  `dim4M2_cyclicFlat_carrier_inf`, `dim4M2_cyclicFlat_carrier_sup`,
  `dim4M1_exists_flat_orderIso_dim4M2`, `dim4M1_exists_cyclicFlat_orderIso_dim4M2`.
- `dim4G`, `dim4M1_eq_ofMatrix`, `dim4M1_isRepresentable_GF9`, `dim4M2_not_isRepresentable`.

## Source correspondence

In `DirectSumCyclicFlats1.tex` (`\label{E-Dim4}`, lines 2066–2130):
- Spread sets, 2-spreads, and irreducible $q$-matroids: `dim4A1`, `dim4A2`, `dim4A1_isSpreadSet`,
  `dim4A2_isSpreadSet`, `dim4A1_exists_submodule`, `dim4A2_not_exists_submodule`,
  `dim4V1_isSpread`, `dim4V2_isSpread`, `dim4M1_isIrreducible`, `dim4M2_isIrreducible`.
- Part (1): `dim4M1_not_latticeEquiv_dim4M2`, `dim4M1_not_isEquiv_dim4M2`,
  `dim4V1_not_exists_linearEquiv_dim4V2`.
- Part (2): `dim4M1_isFlat_iff`, `dim4M1_isOpen_iff`, `dim4M1_isCyclicFlat_iff`,
  `dim4M2_isFlat_iff`, `dim4M2_isOpen_iff`, `dim4M2_isCyclicFlat_iff`, `dim4M1_flat_carrier_inf`,
  `dim4M1_flat_carrier_sup`, `dim4M2_flat_carrier_inf`, `dim4M2_flat_carrier_sup`,
  `dim4M1_cyclicFlat_carrier_inf`, `dim4M1_cyclicFlat_carrier_sup`,
  `dim4M2_cyclicFlat_carrier_inf`, `dim4M2_cyclicFlat_carrier_sup`,
  `dim4M1_exists_flat_orderIso_dim4M2`, `dim4M1_exists_cyclicFlat_orderIso_dim4M2`.
- Part (3): `dim4G`, `dim4M1_eq_ofMatrix`, `dim4M1_isRepresentable_GF9`,
  `dim4M2_not_isRepresentable`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02260

open Submodule QMatroid

/-! ### 1. Spread Sets in $\mathbb{F}_3^{2 \times 2}$ and 2-Spreads in $\mathbb{F}_3^4$ -/

/-- The 9-element Desarguesian matrix spread set in $\mathbb{F}_3^{2 \times 2}$. -/
def dim4A1 : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  { !![0, 0; 0, 0], !![1, 0; 0, 1], !![1, 1; 2, 1],
    !![0, 2; 1, 0], !![1, 2; 1, 1], !![2, 0; 0, 2],
    !![2, 2; 1, 2], !![0, 1; 2, 0], !![2, 1; 2, 2] }

/-- The 9-element Hall matrix spread set in $\mathbb{F}_3^{2 \times 2}$. -/
def dim4A2 : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  { !![0, 0; 0, 0], !![1, 0; 0, 1], !![2, 0; 0, 2],
    !![1, 1; 1, 2], !![2, 2; 2, 1], !![0, 1; 2, 0],
    !![0, 2; 1, 0], !![1, 2; 2, 2], !![2, 1; 1, 1] }

/-- Unfolded definition of `dim4A1`. -/
theorem dim4A1_def : dim4A1 =
    { !![0, 0; 0, 0], !![1, 0; 0, 1], !![1, 1; 2, 1], !![0, 2; 1, 0], !![1, 2; 1, 1],
      !![2, 0; 0, 2], !![2, 2; 1, 2], !![0, 1; 2, 0], !![2, 1; 2, 2] } := rfl

/-- Unfolded definition of `dim4A2`. -/
theorem dim4A2_def : dim4A2 =
    { !![0, 0; 0, 0], !![1, 0; 0, 1], !![2, 0; 0, 2], !![1, 1; 1, 2], !![2, 2; 2, 1],
      !![0, 1; 2, 0], !![0, 2; 1, 0], !![1, 2; 2, 2], !![2, 1; 1, 1] } := rfl

/-- Exact algebraic characterization of `dim4A1`: a $2 \times 2$ matrix over $\mathbb{F}_3$ belongs
to `dim4A1` iff `A 1 0 = 2 * A 0 1` and `A 1 1 = A 0 0`. -/
theorem mem_dim4A1_iff (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    A ∈ dim4A1 ↔ A 1 0 = 2 * A 0 1 ∧ A 1 1 = A 0 0 := by
  have h : ∀ a b c d : ZMod 3,
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ dim4A1 ↔ c = 2 * b ∧ d = a := by decide
  have hA : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  conv_lhs => rw [hA]
  exact h (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- Cardinality of `dim4A1` is `9`. -/
@[simp] theorem dim4A1_card : dim4A1.card = 9 := by decide

/-- Cardinality of `dim4A2` is `9`. -/
@[simp] theorem dim4A2_card : dim4A2.card = 9 := by decide

/-- `dim4A1` is a spread set: it has cardinality `9` and every nonzero difference of elements is
invertible. -/
theorem dim4A1_isSpreadSet :
    dim4A1.card = 9 ∧ ∀ A ∈ dim4A1, ∀ B ∈ dim4A1, A ≠ B → (A - B).det ≠ 0 := by
  refine ⟨dim4A1_card, fun A hA B hB hne ↦ ?_⟩
  obtain ⟨hA10, hA11⟩ := (mem_dim4A1_iff A).mp hA
  obtain ⟨hB10, hB11⟩ := (mem_dim4A1_iff B).mp hB
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, hA10, hA11, hB10, hB11]
  have hne' : A 0 0 ≠ B 0 0 ∨ A 0 1 ≠ B 0 1 := by
    by_contra hall; push Not at hall
    refine hne (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp [hall.1, hall.2, hA10, hA11, hB10, hB11]
  have hdet : ∀ a b c d : ZMod 3, (a ≠ c ∨ b ≠ d) →
      (a - c) * (a - c) - (b - d) * (2 * b - 2 * d) ≠ 0 := by decide
  exact hdet (A 0 0) (A 0 1) (B 0 0) (B 0 1) hne'

private def dim4A2Nat : Fin 9 → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 => (1, 0, 0, 1)
  | 2 => (2, 0, 0, 2)
  | 3 => (1, 1, 1, 2)
  | 4 => (2, 2, 2, 1)
  | 5 => (0, 1, 2, 0)
  | 6 => (0, 2, 1, 0)
  | 7 => (1, 2, 2, 2)
  | 8 => (2, 1, 1, 1)

private lemma exists_dim4A2Nat {A : Matrix (Fin 2) (Fin 2) (ZMod 3)} (hA : A ∈ dim4A2) :
    ∃ i : Fin 9, let p := dim4A2Nat i
      A = !![(p.1 : ZMod 3), (p.2.1 : ZMod 3); (p.2.2.1 : ZMod 3), (p.2.2.2 : ZMod 3)] := by
  simp only [dim4A2, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩]

/-- `dim4A2` is a spread set: it has cardinality `9` and every nonzero difference of elements is
invertible. -/
theorem dim4A2_isSpreadSet :
    dim4A2.card = 9 ∧ ∀ A ∈ dim4A2, ∀ B ∈ dim4A2, A ≠ B → (A - B).det ≠ 0 := by
  have hmod : ∀ i j : Fin 9, i ≠ j →
      let p := dim4A2Nat i; let q := dim4A2Nat j
      ((p.1 + 2 * q.1) * (p.2.2.2 + 2 * q.2.2.2) +
        2 * (p.2.1 + 2 * q.2.1) * (p.2.2.1 + 2 * q.2.2.1)) % 3 ≠ 0 := by decide
  refine ⟨dim4A2_card, fun A hA B hB hne ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_dim4A2Nat hA; obtain ⟨j, rfl⟩ := exists_dim4A2Nat hB
  set p := dim4A2Nat i; set q := dim4A2Nat j
  have hcast : ((!![(p.1 : ZMod 3), (p.2.1 : ZMod 3); (p.2.2.1 : ZMod 3), (p.2.2.2 : ZMod 3)] -
      !![(q.1 : ZMod 3), (q.2.1 : ZMod 3); (q.2.2.1 : ZMod 3), (q.2.2.2 : ZMod 3)] :
      Matrix (Fin 2) (Fin 2) (ZMod 3)).det) =
      (((p.1 + 2 * q.1) * (p.2.2.2 + 2 * q.2.2.2) +
        2 * (p.2.1 + 2 * q.2.1) * (p.2.2.1 + 2 * q.2.2.1) : ℕ) : ZMod 3) := by
    rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    have hneg : ∀ x : ZMod 3, -x = 2 * x := by decide
    simp only [sub_eq_add_neg, hneg]; ring
  rw [hcast, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  exact hmod i j fun h ↦ hne (by subst h; rfl)

/-- The zero matrix belongs to `dim4A1`. -/
theorem dim4A1_zero_mem : (0 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ dim4A1 := by
  rw [mem_dim4A1_iff]; simp

/-- `dim4A1` is closed under matrix addition. -/
theorem dim4A1_add_mem {A B : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hA : A ∈ dim4A1) (hB : B ∈ dim4A1) : A + B ∈ dim4A1 := by
  rw [mem_dim4A1_iff] at hA hB ⊢
  simp only [Matrix.add_apply, hA.1, hA.2, hB.1, hB.2]
  exact ⟨by ring, trivial⟩

/-- `dim4A1` is closed under scalar multiplication by `ZMod 3`. -/
theorem dim4A1_smul_mem (c : ZMod 3) {A : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hA : A ∈ dim4A1) : c • A ∈ dim4A1 := by
  rw [mem_dim4A1_iff] at hA ⊢
  simp only [Matrix.smul_apply, smul_eq_mul, hA.1, hA.2]
  exact ⟨by ring, trivial⟩

/-- `dim4A1` is the underlying set of an $\mathbb{F}_3$-subspace of
$\mathbb{F}_3^{2 \times 2}$. -/
theorem dim4A1_exists_submodule :
    ∃ S : Submodule (ZMod 3) (Matrix (Fin 2) (Fin 2) (ZMod 3)),
      (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) = (dim4A1 : Set _) :=
  ⟨{ carrier := (dim4A1 : Set _)
     zero_mem' := dim4A1_zero_mem
     add_mem' := fun hA hB ↦ dim4A1_add_mem hA hB
     smul_mem' := fun c _ hA ↦ dim4A1_smul_mem c hA }, rfl⟩

/-- `dim4A2` is not closed under matrix addition. -/
theorem dim4A2_not_add_closed : ¬ ∀ A ∈ dim4A2, ∀ B ∈ dim4A2, A + B ∈ dim4A2 := fun h ↦
  (by decide : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) + !![0, 1; 2, 0] ∉ dim4A2)
    (h _ (by decide) _ (by decide))

/-- `dim4A2` is not the underlying set of any $\mathbb{F}_3$-subspace of
$\mathbb{F}_3^{2 \times 2}$. -/
theorem dim4A2_not_exists_submodule :
    ¬ ∃ S : Submodule (ZMod 3) (Matrix (Fin 2) (Fin 2) (ZMod 3)),
      (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) = (dim4A2 : Set _) := by
  rintro ⟨S, hS⟩
  refine dim4A2_not_add_closed fun A hA B hB ↦ ?_
  have hsum : A + B ∈ (S : Set _) :=
    S.add_mem (by change A ∈ (S : Set _); rw [hS]; exact hA)
      (by change B ∈ (S : Set _); rw [hS]; exact hB)
  rwa [hS] at hsum

/-- The plane at infinity $\mathrm{rowsp}(0 \mid I_2)$ in $\mathbb{F}_3^4$. -/
def spreadPlaneInf : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  Submodule.span (ZMod 3) ({![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → ZMod 3))

/-- The row space $\mathrm{rowsp}(I_2 \mid A)$ in $\mathbb{F}_3^4$ for
`A : Matrix (Fin 2) (Fin 2) (ZMod 3)`. -/
def spreadPlane (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  Submodule.span (ZMod 3)
    ({![1, 0, A 0 0, A 0 1], ![0, 1, A 1 0, A 1 1]} : Set (Fin 4 → ZMod 3))

/-- Unfolded definition of `spreadPlaneInf`. -/
theorem spreadPlaneInf_def :
    spreadPlaneInf =
      Submodule.span (ZMod 3) ({![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → ZMod 3)) := rfl

/-- Unfolded definition of `spreadPlane`. -/
theorem spreadPlane_def (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    spreadPlane A =
      Submodule.span (ZMod 3)
        ({![1, 0, A 0 0, A 0 1], ![0, 1, A 1 0, A 1 1]} : Set (Fin 4 → ZMod 3)) := rfl

/-- Coordinate characterization of `spreadPlaneInf`. -/
@[simp, grind =] theorem mem_spreadPlaneInf_iff (v : Fin 4 → ZMod 3) :
    v ∈ spreadPlaneInf ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [spreadPlaneInf_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨c, d, h⟩ ↦ ?_,
    fun ⟨h0, h1⟩ ↦ ⟨v 2, v 3, funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp at h0 h1; exact ⟨h0.symm, h1.symm⟩

/-- Coordinate characterization of `spreadPlane A`. -/
@[simp, grind =] theorem mem_spreadPlane_iff (A : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (v : Fin 4 → ZMod 3) :
    v ∈ spreadPlane A ↔
      v 2 = v 0 * A 0 0 + v 1 * A 1 0 ∧ v 3 = v 0 * A 0 1 + v 1 * A 1 1 := by
  rw [spreadPlane_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨c, d, h⟩ ↦ ?_,
    fun ⟨h2, h3⟩ ↦ ⟨v 0, v 1, funext fun i ↦ by fin_cases i <;> simp [h2, h3]⟩⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one,
    mul_zero, add_zero, zero_add] at h0 h1 h2 h3
  rw [← h0, ← h1]; exact ⟨h2.symm, h3.symm⟩

private def spreadPlaneInfEquiv : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] spreadPlaneInf where
  toFun u := ⟨![0, 0, u 0, u 1], (mem_spreadPlaneInf_iff _).mpr ⟨rfl, rfl⟩⟩
  invFun v := ![v.1 2, v.1 3]
  left_inv u := funext fun i ↦ by fin_cases i <;> rfl
  right_inv v := Subtype.ext <| funext fun i ↦ by
    obtain ⟨h0, h1⟩ := (mem_spreadPlaneInf_iff v.1).mp v.2; fin_cases i <;> simp [h0, h1]
  map_add' _ _ := Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp

private def spreadPlaneEquiv (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] spreadPlane A where
  toFun u :=
    ⟨![u 0, u 1, u 0 * A 0 0 + u 1 * A 1 0, u 0 * A 0 1 + u 1 * A 1 1],
      (mem_spreadPlane_iff A _).mpr ⟨rfl, rfl⟩⟩
  invFun v := ![v.1 0, v.1 1]
  left_inv u := funext fun i ↦ by fin_cases i <;> rfl
  right_inv v := Subtype.ext <| funext fun i ↦ by
    obtain ⟨h2, h3⟩ := (mem_spreadPlane_iff A v.1).mp v.2; fin_cases i <;> simp [h2, h3]
  map_add' _ _ := Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' _ _ := Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring

/-- `spreadPlaneInf` has dimension `2` over `ZMod 3`. -/
@[simp] theorem spreadPlaneInf_finrank : Module.finrank (ZMod 3) spreadPlaneInf = 2 := by
  rw [← spreadPlaneInfEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Every `spreadPlane A` has dimension `2` over `ZMod 3`. -/
@[simp] theorem spreadPlane_finrank (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    Module.finrank (ZMod 3) (spreadPlane A) = 2 := by
  rw [← (spreadPlaneEquiv A).finrank_eq, Module.finrank_fin_fun]

/-- Distinct $2 \times 2$ matrices determine distinct planes `spreadPlane A`. -/
theorem spreadPlane_injective : Function.Injective spreadPlane := by
  intro A B hEq
  have h0 : (![1, 0, A 0 0, A 0 1] : Fin 4 → ZMod 3) ∈ spreadPlane B := by
    rw [← hEq, mem_spreadPlane_iff]; simp
  have h1 : (![0, 1, A 1 0, A 1 1] : Fin 4 → ZMod 3) ∈ spreadPlane B := by
    rw [← hEq, mem_spreadPlane_iff]; simp
  rw [mem_spreadPlane_iff] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero, zero_add] at h0 h1
  ext i j; fin_cases i <;> fin_cases j <;> first | exact h0.1 | exact h0.2 | exact h1.1 | exact h1.2

/-- No finite plane `spreadPlane A` equals `spreadPlaneInf`. -/
theorem spreadPlane_ne_inf (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    spreadPlane A ≠ spreadPlaneInf := by
  intro hEq
  have hmem : (![1, 0, A 0 0, A 0 1] : Fin 4 → ZMod 3) ∈ spreadPlaneInf := by
    rw [← hEq, mem_spreadPlane_iff]; simp
  exact one_ne_zero ((mem_spreadPlaneInf_iff _).mp hmem).1

/-- Every finite plane `spreadPlane A` meets `spreadPlaneInf` trivially. -/
theorem spreadPlane_inf_spreadPlaneInf (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    spreadPlane A ⊓ spreadPlaneInf = ⊥ := by
  rw [eq_bot_iff]; intro v ⟨hA, hInf⟩
  obtain ⟨h0, h1⟩ := (mem_spreadPlaneInf_iff v).mp hInf
  obtain ⟨h2, h3⟩ := (mem_spreadPlane_iff A v).mp hA
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- If `(A - B).det ≠ 0`, then `spreadPlane A` and `spreadPlane B` intersect trivially. -/
theorem spreadPlane_inf_eq_bot_of_det_ne_zero {A B : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hdet : (A - B).det ≠ 0) : spreadPlane A ⊓ spreadPlane B = ⊥ := by
  rw [Matrix.det_fin_two] at hdet; simp only [Matrix.sub_apply] at hdet
  rw [eq_bot_iff]; intro v ⟨hA, hB⟩
  obtain ⟨hA2, hA3⟩ := (mem_spreadPlane_iff A v).mp hA
  obtain ⟨hB2, hB3⟩ := (mem_spreadPlane_iff B v).mp hB
  have h2 : v 0 * (A 0 0 - B 0 0) + v 1 * (A 1 0 - B 1 0) = 0 := by
    linear_combination hB2 - hA2
  have h3 : v 0 * (A 0 1 - B 0 1) + v 1 * (A 1 1 - B 1 1) = 0 := by
    linear_combination hB3 - hA3
  have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
    linear_combination (A 1 1 - B 1 1) * h2 - (A 1 0 - B 1 0) * h3)).resolve_right hdet
  have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (A 0 0 - B 0 0) * h3 - (A 0 1 - B 0 1) * h2)).resolve_right hdet
  ext i; fin_cases i <;> simp [hv0, hv1, hA2, hA3]

/-- The Desarguesian 2-spread in $\mathbb{F}_3^4$ associated to `dim4A1`. -/
def dim4V1 : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3)) :=
  {spreadPlaneInf} ∪ spreadPlane '' (dim4A1 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)))

/-- The Hall 2-spread in $\mathbb{F}_3^4$ associated to `dim4A2`. -/
def dim4V2 : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3)) :=
  {spreadPlaneInf} ∪ spreadPlane '' (dim4A2 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)))

/-- Unfolded definition of `dim4V1`. -/
theorem dim4V1_def :
    dim4V1 =
      {spreadPlaneInf} ∪ spreadPlane '' (dim4A1 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) := rfl

/-- Unfolded definition of `dim4V2`. -/
theorem dim4V2_def :
    dim4V2 =
      {spreadPlaneInf} ∪ spreadPlane '' (dim4A2 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) := rfl

private lemma spreadSet_isPartialSpread {𝒜 : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A - B).det ≠ 0) :
    IsPartialSpread 2 ({spreadPlaneInf} ∪ spreadPlane '' (𝒜 : Set _)) := by
  rw [isPartialSpread_iff]
  refine ⟨by rintro V (rfl | ⟨A, _, rfl⟩); exacts [spreadPlaneInf_finrank, spreadPlane_finrank A],
    ?_⟩
  rintro V (rfl | ⟨A, hA, rfl⟩) W (rfl | ⟨B, hB, rfl⟩) hne
  · exact absurd rfl hne
  · rw [inf_comm]; exact spreadPlane_inf_spreadPlaneInf B
  · exact spreadPlane_inf_spreadPlaneInf A
  · exact spreadPlane_inf_eq_bot_of_det_ne_zero
      (h𝒜 A hA B hB fun hAB ↦ hne (congrArg spreadPlane hAB))

private lemma spreadSet_ncard {𝒜 : Finset (Matrix (Fin 2) (Fin 2) (ZMod 3))} :
    ({spreadPlaneInf} ∪ spreadPlane '' (𝒜 : Set _)).ncard = 𝒜.card + 1 := by
  have hnot : spreadPlaneInf ∉ spreadPlane '' (𝒜 : Set _) :=
    fun ⟨A, _, hEq⟩ ↦ spreadPlane_ne_inf A hEq
  rw [Set.singleton_union, Set.ncard_insert_of_notMem hnot (Set.Finite.image _ 𝒜.finite_toSet),
    Set.ncard_image_of_injective _ spreadPlane_injective, Set.ncard_coe_finset]

/-- `dim4V1` is a partial 2-spread in `Fin 4 → ZMod 3`. -/
theorem dim4V1_isPartialSpread : IsPartialSpread 2 dim4V1 :=
  spreadSet_isPartialSpread dim4A1_isSpreadSet.2

/-- `dim4V2` is a partial 2-spread in `Fin 4 → ZMod 3`. -/
theorem dim4V2_isPartialSpread : IsPartialSpread 2 dim4V2 :=
  spreadSet_isPartialSpread dim4A2_isSpreadSet.2

/-- `dim4V1` has cardinality `10 = 3^2 + 1`. -/
@[simp] theorem dim4V1_ncard : dim4V1.ncard = 10 := by
  rw [dim4V1_def, spreadSet_ncard, dim4A1_card]

/-- `dim4V2` has cardinality `10 = 3^2 + 1`. -/
@[simp] theorem dim4V2_ncard : dim4V2.ncard = 10 := by
  rw [dim4V2_def, spreadSet_ncard, dim4A2_card]

/-- `dim4V1` is a 2-spread in `Fin 4 → ZMod 3`. -/
theorem dim4V1_isSpread : IsSpread 2 dim4V1 :=
  (isSpread_two_iff_ncard_eq (Module.finrank_fin_fun (ZMod 3))).mpr
    ⟨dim4V1_isPartialSpread, by rw [dim4V1_ncard, ZMod.card]; decide⟩

/-- `dim4V2` is a 2-spread in `Fin 4 → ZMod 3`. -/
theorem dim4V2_isSpread : IsSpread 2 dim4V2 :=
  (isSpread_two_iff_ncard_eq (Module.finrank_fin_fun (ZMod 3))).mpr
    ⟨dim4V2_isPartialSpread, by rw [dim4V2_ncard, ZMod.card]; decide⟩

/-- The Desarguesian 2-spread $q$-matroid on $\mathbb{F}_3^4$. -/
noncomputable def dim4M1 : QMatroid (ZMod 3) (Fin 4 → ZMod 3) :=
  ofPartialTwoSpread (Module.finrank_fin_fun (ZMod 3)) dim4V1_isPartialSpread

/-- The Hall 2-spread $q$-matroid on $\mathbb{F}_3^4$. -/
noncomputable def dim4M2 : QMatroid (ZMod 3) (Fin 4 → ZMod 3) :=
  ofPartialTwoSpread (Module.finrank_fin_fun (ZMod 3)) dim4V2_isPartialSpread

/-- Unfolded definition of `dim4M1`. -/
theorem dim4M1_def :
    dim4M1 = ofPartialTwoSpread (Module.finrank_fin_fun (ZMod 3)) dim4V1_isPartialSpread := rfl

/-- Unfolded definition of `dim4M2`. -/
theorem dim4M2_def :
    dim4M2 = ofPartialTwoSpread (Module.finrank_fin_fun (ZMod 3)) dim4V2_isPartialSpread := rfl

/-- `dim4M1` has rank `2`. -/
@[simp] theorem dim4M1_rank : dim4M1.rank = 2 :=
  ofPartialTwoSpread_rank (Module.finrank_fin_fun (ZMod 3)) dim4V1_isPartialSpread

/-- `dim4M2` has rank `2`. -/
@[simp] theorem dim4M2_rank : dim4M2.rank = 2 :=
  ofPartialTwoSpread_rank (Module.finrank_fin_fun (ZMod 3)) dim4V2_isPartialSpread

private lemma ofPartialTwoSpread_isIrreducible_of_ncard_ne_two
    {𝒱 : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))} (h𝒱 : IsPartialSpread 2 𝒱)
    (hne : 𝒱.ncard ≠ 2) :
    (ofPartialTwoSpread (Module.finrank_fin_fun (ZMod 3)) h𝒱).IsIrreducible := by
  have hdim : Module.finrank (ZMod 3) (Fin 4 → ZMod 3) = 4 := Module.finrank_fin_fun (ZMod 3)
  rw [isIrreducible_iff_isFull_and_not_exists_splitting (by omega : 1 < _)]
  refine ⟨⟨ofPartialTwoSpread_closure_bot hdim h𝒱, ofPartialTwoSpread_cyc_top hdim h𝒱⟩, ?_⟩
  rintro ⟨Z₁, Z₂, hZ₁0, hZ₂0, hZ₁, hZ₂, hcompl, _, hcf_iff⟩
  have hmem : ∀ {Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)},
      Z ≠ ⊥ → Z ≠ ⊤ → (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Z → Z ∈ 𝒱 :=
    fun h0 ht hcf ↦ ((ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 _).mp hcf).resolve_left h0
      |>.resolve_left ht
  have hZ₁mem : Z₁ ∈ 𝒱 := hmem hZ₁0 (fun h ↦ hZ₂0 (by simpa [h] using hcompl.inf_eq_bot)) hZ₁
  have hZ₂mem : Z₂ ∈ 𝒱 := hmem hZ₂0 (fun h ↦ hZ₁0 (by simpa [h] using hcompl.inf_eq_bot)) hZ₂
  have hsub_eq : ∀ {W Y : Submodule (ZMod 3) (Fin 4 → ZMod 3)},
      W ∈ 𝒱 → Y ≤ W → (ofPartialTwoSpread hdim h𝒱).IsCyclicFlat Y → Y = ⊥ ∨ Y = W := by
    intro W Y hW hYW hY
    rcases (ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Y).mp hY with rfl | rfl | hYmem
    · exact Or.inl rfl
    · exfalso; have := Submodule.finrank_mono hYW; rw [finrank_top, hdim, h𝒱.finrank_eq hW] at this
      omega
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hYW
        ((h𝒱.finrank_eq hYmem).trans (h𝒱.finrank_eq hW).symm))
  have h𝒱eq : 𝒱 = {Z₁, Z₂} := by
    ext Z; refine ⟨fun hZ ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
    obtain ⟨Y₁, Y₂, hY₁le, hY₁, hY₂le, hY₂, rfl⟩ := (hcf_iff Z).mp
      ((ofPartialTwoSpread_isCyclicFlat_iff hdim h𝒱 Z).mpr (Or.inr (Or.inr hZ)))
    rcases hsub_eq hZ₁mem hY₁le hY₁ with rfl | rfl <;>
      rcases hsub_eq hZ₂mem hY₂le hY₂ with rfl | rfl
    · exfalso; have := h𝒱.finrank_eq hZ; rw [bot_sup_eq, finrank_bot] at this; omega
    · simp
    · simp
    · exfalso; have := h𝒱.finrank_eq hZ; rw [hcompl.sup_eq_top, finrank_top, hdim] at this; omega
  have hZ₁₂ : Z₁ ≠ Z₂ := fun hEq ↦ hZ₁0 (by simpa [hEq] using hcompl.inf_eq_bot)
  rw [h𝒱eq, Set.ncard_pair hZ₁₂] at hne; exact hne rfl

/-- `dim4M1` is irreducible. -/
theorem dim4M1_isIrreducible : dim4M1.IsIrreducible :=
  ofPartialTwoSpread_isIrreducible_of_ncard_ne_two dim4V1_isPartialSpread
    (by rw [dim4V1_ncard]; omega)

/-- `dim4M2` is irreducible. -/
theorem dim4M2_isIrreducible : dim4M2.IsIrreducible :=
  ofPartialTwoSpread_isIrreducible_of_ncard_ne_two dim4V2_isPartialSpread
    (by rw [dim4V2_ncard]; omega)

/-! ### 2. The Field $\mathbb{F}_9$ and Identification of `dim4V1` with $\mathbb{F}_9$-Lines -/

/-- The irreducible polynomial $X^2 + 2X + 2 \in \mathbb{F}_3[X]$ defining $\mathbb{F}_9$. -/
noncomputable def gf9Poly : Polynomial (ZMod 3) :=
  Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2

/-- Unfolded definition of `gf9Poly`. -/
theorem gf9Poly_def :
    gf9Poly = Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := rfl

/-- `gf9Poly` has degree `2`. -/
theorem gf9Poly_natDegree : gf9Poly.natDegree = 2 := by
  rw [gf9Poly_def, add_assoc]
  have hlt : (Polynomial.C (2 : ZMod 3) * Polynomial.X + Polynomial.C 2).natDegree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 3)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C (2 : ZMod 3) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    have h2 : (Polynomial.C (2 : ZMod 3)).natDegree ≤ 1 := by simp
    exact Nat.lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- `gf9Poly` is monic. -/
theorem gf9Poly_monic : gf9Poly.Monic := by
  rw [gf9Poly_def, add_assoc]
  have hlt : (Polynomial.C (2 : ZMod 3) * Polynomial.X + Polynomial.C 2).degree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 3)).degree := by
    rw [Polynomial.degree_X_pow]
    have h1 : (Polynomial.C (2 : ZMod 3) * Polynomial.X).degree ≤ 1 := by
      calc (Polynomial.C (2 : ZMod 3) * Polynomial.X).degree
          ≤ (Polynomial.C (2 : ZMod 3)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ = 1 := by simp
    have h2 : (Polynomial.C (2 : ZMod 3)).degree ≤ 1 := Polynomial.degree_C_le.trans (by decide)
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (lt_of_le_of_lt (max_le h1 h2) (by decide))
  exact (Polynomial.monic_X_pow 2).add_of_left hlt

/-- `gf9Poly` is irreducible over `ZMod 3`. -/
theorem gf9Poly_irreducible : Irreducible gf9Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [gf9Poly_natDegree]; decide)
    fun x hx ↦ ?_
  rw [Polynomial.IsRoot, gf9Poly_def] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hx
  fin_cases x <;> exact absurd hx (by decide)

/-- `Fact` instance witnessing irreducibility of `gf9Poly`, supplying `Field GF9`. -/
instance gf9PolyIrreducibleFact : Fact (Irreducible gf9Poly) := ⟨gf9Poly_irreducible⟩

/-- The finite field $\mathbb{F}_9 = \mathbb{F}_3[\omega] / (\omega^2 + 2\omega + 2)$. -/
abbrev GF9 : Type := AdjoinRoot gf9Poly

/-- The primitive root $\omega \in \mathbb{F}_9$ satisfying $\omega^2 + 2\omega + 2 = 0$. -/
noncomputable def ω9 : GF9 := AdjoinRoot.root gf9Poly

/-- The element $\alpha = \omega^2 \in \mathbb{F}_9$, satisfying $\alpha = \omega + 1$ and
$\alpha^2 = 2$. -/
noncomputable def α9 : GF9 := ω9 ^ 2

/-- Unfolded definition of `ω9`. -/
theorem ω9_def : ω9 = AdjoinRoot.root gf9Poly := rfl

/-- Unfolded definition of `α9`. -/
theorem α9_def : α9 = ω9 ^ 2 := rfl

private lemma three_eq_zero_GF9 : (3 : GF9) = 0 := by
  have h : algebraMap (ZMod 3) GF9 3 = 0 := by rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  rwa [map_ofNat] at h

/-- The defining quadratic relation $\omega^2 + 2\omega + 2 = 0$ in `GF9`. -/
theorem ω9_poly_eq_zero : ω9 ^ 2 + 2 * ω9 + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root gf9Poly
  rw [gf9Poly_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, map_ofNat] at h
  exact h

/-- In `GF9`, $\omega^2 = \omega + 1$. -/
theorem α9_eq_ω9_add_one : α9 = ω9 + 1 := by
  rw [α9_def]
  calc ω9 ^ 2 = (ω9 ^ 2 + 2 * ω9 + 2) + (ω9 + 1) - 3 * ω9 - 3 := by ring
    _ = ω9 + 1 := by rw [ω9_poly_eq_zero, three_eq_zero_GF9]; ring

/-- In `GF9`, $\alpha^2 = 2$. -/
theorem α9_sq : α9 ^ 2 = 2 := by
  rw [α9_eq_ω9_add_one]
  calc (ω9 + 1) ^ 2 = (ω9 ^ 2 + 2 * ω9 + 2) + 2 - 3 := by ring
    _ = 2 := by rw [ω9_poly_eq_zero, three_eq_zero_GF9]; ring

/-- `GF9` is a 2-dimensional vector space over `ZMod 3`. -/
theorem finrank_GF9 : Module.finrank (ZMod 3) GF9 = 2 := by
  rw [(AdjoinRoot.powerBasis' gf9Poly_monic).finrank, AdjoinRoot.powerBasis'_dim, gf9Poly_natDegree]

/-- `1` and `α9` are linearly independent over `ZMod 3`. -/
theorem algebraMap_add_mul_α9_eq_zero_iff (a b : ZMod 3) :
    algebraMap (ZMod 3) GF9 a + algebraMap (ZMod 3) GF9 b * α9 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; simp⟩
  by_cases hb : b = 0
  · subst hb; simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨(algebraMap (ZMod 3) GF9).injective (by simpa using h), rfl⟩
  · exfalso
    have hb' : algebraMap (ZMod 3) GF9 b ≠ 0 :=
      fun h0 ↦ hb ((algebraMap (ZMod 3) GF9).injective (by simpa using h0))
    have hα : α9 = algebraMap (ZMod 3) GF9 (-a * b⁻¹) := by
      rw [map_mul, map_neg, map_inv₀]
      apply mul_left_cancel₀ hb'
      calc algebraMap (ZMod 3) GF9 b * α9 = -algebraMap (ZMod 3) GF9 a :=
            eq_neg_of_add_eq_zero_right h
        _ = algebraMap (ZMod 3) GF9 b * (-algebraMap (ZMod 3) GF9 a *
              (algebraMap (ZMod 3) GF9 b)⁻¹) := by
            rw [mul_comm (-algebraMap (ZMod 3) GF9 a), ← mul_assoc, mul_inv_cancel₀ hb', one_mul]
    have hsq : algebraMap (ZMod 3) GF9 ((-a * b⁻¹) ^ 2) = algebraMap (ZMod 3) GF9 2 := by
      rw [map_pow, ← hα, α9_sq, map_ofNat]
    exact (by decide : ∀ c : ZMod 3, c ^ 2 ≠ 2) (-a * b⁻¹) ((algebraMap (ZMod 3) GF9).injective hsq)

/-- The $\mathbb{F}_3$-linear equivalence $\mathbb{F}_3^4 \simeq \mathbb{F}_9 \times \mathbb{F}_9$
sending `v` to `(v 0 + v 1 * α9, v 2 + v 3 * α9)`. -/
noncomputable def fin4ToGF9Prod : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] (GF9 × GF9) :=
  LinearEquiv.ofBijective
    ({ toFun := fun v ↦
        (algebraMap (ZMod 3) GF9 (v 0) + algebraMap (ZMod 3) GF9 (v 1) * α9,
         algebraMap (ZMod 3) GF9 (v 2) + algebraMap (ZMod 3) GF9 (v 3) * α9)
       map_add' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring)
       map_smul' := fun _ _ ↦ Prod.ext
         (by simp [Algebra.smul_def]; ring) (by simp [Algebra.smul_def]; ring) } :
      (Fin 4 → ZMod 3) →ₗ[ZMod 3] (GF9 × GF9))
    (by
      have _ : FiniteDimensional (ZMod 3) GF9 := gf9Poly_monic.finite_adjoinRoot
      have hcoord : ∀ a₁ b₁ a₂ b₂ : ZMod 3,
          algebraMap (ZMod 3) GF9 a₁ + algebraMap (ZMod 3) GF9 b₁ * α9 =
            algebraMap (ZMod 3) GF9 a₂ + algebraMap (ZMod 3) GF9 b₂ * α9 →
          a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ h ↦ by
        have h0 : algebraMap (ZMod 3) GF9 (a₁ - a₂) +
            algebraMap (ZMod 3) GF9 (b₁ - b₂) * α9 = 0 := by
          simp only [map_sub]; linear_combination h
        obtain ⟨ha, hb⟩ := (algebraMap_add_mul_α9_eq_zero_iff _ _).mp h0
        exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
      have hinj : Function.Injective (fun v : Fin 4 → ZMod 3 ↦
          (algebraMap (ZMod 3) GF9 (v 0) + algebraMap (ZMod 3) GF9 (v 1) * α9,
           algebraMap (ZMod 3) GF9 (v 2) + algebraMap (ZMod 3) GF9 (v 3) * α9)) := by
        intro u v huv
        obtain ⟨h0, h1⟩ := hcoord _ _ _ _ (congrArg Prod.fst huv)
        obtain ⟨h2, h3⟩ := hcoord _ _ _ _ (congrArg Prod.snd huv)
        ext i; fin_cases i <;> assumption
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_GF9])).mp hinj⟩)

/-- Pointwise evaluation of `fin4ToGF9Prod`. -/
@[simp, grind =] theorem fin4ToGF9Prod_apply (v : Fin 4 → ZMod 3) :
    fin4ToGF9Prod v =
      (algebraMap (ZMod 3) GF9 (v 0) + algebraMap (ZMod 3) GF9 (v 1) * α9,
       algebraMap (ZMod 3) GF9 (v 2) + algebraMap (ZMod 3) GF9 (v 3) * α9) := rfl

private lemma map_spreadPlaneInf_fin4ToGF9Prod :
    spreadPlaneInf.map fin4ToGF9Prod.toLinearMap =
      (GF9 ∙ ((0 : GF9), (1 : GF9))).restrictScalars (ZMod 3) := by
  ext w; obtain ⟨v, rfl⟩ := fin4ToGF9Prod.surjective w
  change (∃ u ∈ spreadPlaneInf, fin4ToGF9Prod u = fin4ToGF9Prod v) ↔
    fin4ToGF9Prod v ∈ GF9 ∙ ((0 : GF9), (1 : GF9))
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, hu, huv⟩
    obtain rfl := fin4ToGF9Prod.injective huv
    obtain ⟨h0, h1⟩ := (mem_spreadPlaneInf_iff u).mp hu
    exact ⟨(fin4ToGF9Prod u).2, Prod.ext (by simp [fin4ToGF9Prod_apply, h0, h1]) (by simp)⟩
  · rintro ⟨c, hc⟩
    refine ⟨v, (mem_spreadPlaneInf_iff v).mpr ?_, rfl⟩
    exact (algebraMap_add_mul_α9_eq_zero_iff (v 0) (v 1)).mp
      (by simpa using (congrArg Prod.fst hc).symm)

private lemma map_spreadPlane_fin4ToGF9Prod {A : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hA : A ∈ dim4A1) :
    (spreadPlane A).map fin4ToGF9Prod.toLinearMap =
      (GF9 ∙ ((1 : GF9),
        algebraMap (ZMod 3) GF9 (A 0 0) + algebraMap (ZMod 3) GF9 (A 0 1) * α9)).restrictScalars
        (ZMod 3) := by
  obtain ⟨hA10, hA11⟩ := (mem_dim4A1_iff A).mp hA
  set z : GF9 := algebraMap (ZMod 3) GF9 (A 0 0) + algebraMap (ZMod 3) GF9 (A 0 1) * α9
  have hmul (v : Fin 4 → ZMod 3) :
      (fin4ToGF9Prod v).1 * z =
        algebraMap (ZMod 3) GF9 (v 0 * A 0 0 + v 1 * A 1 0) +
          algebraMap (ZMod 3) GF9 (v 0 * A 0 1 + v 1 * A 1 1) * α9 := by
    simp only [fin4ToGF9Prod_apply, z, hA10, hA11, map_add, map_mul, map_ofNat]
    linear_combination algebraMap (ZMod 3) GF9 (v 1) * algebraMap (ZMod 3) GF9 (A 0 1) * α9_sq
  ext w; obtain ⟨v, rfl⟩ := fin4ToGF9Prod.surjective w
  change (∃ u ∈ spreadPlane A, fin4ToGF9Prod u = fin4ToGF9Prod v) ↔
    fin4ToGF9Prod v ∈ GF9 ∙ ((1 : GF9), z)
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, hu, huv⟩
    obtain rfl := fin4ToGF9Prod.injective huv
    obtain ⟨h2, h3⟩ := (mem_spreadPlane_iff A u).mp hu
    refine ⟨(fin4ToGF9Prod u).1, Prod.ext (by simp) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]; rw [hmul u, ← h2, ← h3, fin4ToGF9Prod_apply]
  · rintro ⟨c, hc⟩
    have hc1 : c = (fin4ToGF9Prod v).1 := by simpa using congrArg Prod.fst hc
    have hc2 : (fin4ToGF9Prod v).1 * z = (fin4ToGF9Prod v).2 := by
      simpa [hc1] using congrArg Prod.snd hc
    rw [hmul v, fin4ToGF9Prod_apply] at hc2
    have hdiff : algebraMap (ZMod 3) GF9 (v 2 - (v 0 * A 0 0 + v 1 * A 1 0)) +
        algebraMap (ZMod 3) GF9 (v 3 - (v 0 * A 0 1 + v 1 * A 1 1)) * α9 = 0 := by
      simp only [map_sub]; linear_combination -hc2
    obtain ⟨h2, h3⟩ := (algebraMap_add_mul_α9_eq_zero_iff _ _).mp hdiff
    exact ⟨v, (mem_spreadPlane_iff A v).mpr ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩, rfl⟩

/-- Under `fin4ToGF9Prod`, the members of `dim4V1` are precisely the 1-dimensional `GF9`-subspaces
of `GF9 × GF9`. -/
theorem mem_dim4V1_iff_exists_gf9_line (V : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    V ∈ dim4V1 ↔
      ∃ u : GF9 × GF9, u ≠ 0 ∧
        V.map fin4ToGF9Prod.toLinearMap = (GF9 ∙ u).restrictScalars (ZMod 3) := by
  constructor
  · rintro (rfl | ⟨A, hA, rfl⟩)
    · exact ⟨(0, 1), by simp, map_spreadPlaneInf_fin4ToGF9Prod⟩
    · exact ⟨(1, algebraMap (ZMod 3) GF9 (A 0 0) + algebraMap (ZMod 3) GF9 (A 0 1) * α9),
        by simp, map_spreadPlane_fin4ToGF9Prod hA⟩
  · rintro ⟨⟨u₁, u₂⟩, hu, hV⟩
    by_cases hu1 : u₁ = 0
    · subst hu1
      have hu2 : u₂ ≠ 0 := fun h0 ↦ hu (Prod.ext rfl h0)
      have hline : (GF9 ∙ ((0 : GF9), u₂)) = GF9 ∙ ((0 : GF9), (1 : GF9)) := by
        ext ⟨x, y⟩; simp only [Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_zero,
          mul_one, Prod.mk.injEq]
        refine ⟨fun ⟨c, hx, hy⟩ ↦ ⟨c * u₂, hx, hy⟩, fun ⟨c, hx, hy⟩ ↦ ⟨c * u₂⁻¹, hx, ?_⟩⟩
        rw [mul_assoc, inv_mul_cancel₀ hu2, mul_one]; exact hy
      rw [Submodule.map_injective_of_injective fin4ToGF9Prod.injective
        (hV.trans (by rw [hline, map_spreadPlaneInf_fin4ToGF9Prod]))]
      exact Or.inl rfl
    · set z : GF9 := u₁⁻¹ * u₂
      obtain ⟨v, hv⟩ := fin4ToGF9Prod.surjective (z, 0)
      have hz : z = algebraMap (ZMod 3) GF9 (v 0) + algebraMap (ZMod 3) GF9 (v 1) * α9 := by
        simpa only [fin4ToGF9Prod_apply] using (congrArg Prod.fst hv).symm
      let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![v 0, v 1; 2 * v 1, v 0]
      have hA : A ∈ dim4A1 := (mem_dim4A1_iff A).mpr ⟨rfl, rfl⟩
      have hline : (GF9 ∙ (u₁, u₂)) = GF9 ∙ ((1 : GF9), z) := by
        ext ⟨x, y⟩; simp only [Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_one,
          Prod.mk.injEq]
        refine ⟨fun ⟨c, hx, hy⟩ ↦ ⟨c * u₁, hx, ?_⟩, fun ⟨c, hx, hy⟩ ↦ ⟨c * u₁⁻¹, ?_, ?_⟩⟩
        · dsimp only [z]; rw [mul_assoc, mul_inv_cancel_left₀ hu1]; exact hy
        · rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one]; exact hx
        · dsimp only [z] at hy; rw [mul_assoc]; exact hy
      have hmap : V.map fin4ToGF9Prod.toLinearMap =
          (spreadPlane A).map fin4ToGF9Prod.toLinearMap := by
        rw [hV, hline, map_spreadPlane_fin4ToGF9Prod hA]; simp [A, hz]
      rw [Submodule.map_injective_of_injective fin4ToGF9Prod.injective hmap]
      exact Or.inr ⟨A, hA, rfl⟩

/-! ### 3. Part (1): Non-Equivalence and Non-Lattice-Equivalence via the Regulus Property -/

private lemma orderIso_finrank_le {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (φ : Submodule F E₁ ≃o Submodule F E₂) :
    ∀ n (V : Submodule F E₁), Module.finrank F V = n → n ≤ Module.finrank F (φ V)
  | 0, _, _ => Nat.zero_le _
  | n + 1, V, hn => by
    obtain ⟨W, hWV, hWdim⟩ :=
      Submodule.exists_le_and_finrank_eq V (by omega : n ≤ Module.finrank F V)
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (φ.strictMono (lt_of_le_of_ne hWV fun hEq ↦ by subst hEq; omega))
    have hih := orderIso_finrank_le φ n W hWdim
    omega

/-- Every order isomorphism between subspace lattices of finite-dimensional spaces preserves
dimension. -/
theorem orderIso_finrank_eq {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (φ : Submodule F E₁ ≃o Submodule F E₂) (V : Submodule F E₁) :
    Module.finrank F (φ V) = Module.finrank F V :=
  le_antisymm
    (by
      have h := orderIso_finrank_le φ.symm (Module.finrank F (φ V)) (φ V) rfl
      rwa [OrderIso.symm_apply_apply] at h)
    (orderIso_finrank_le φ (Module.finrank F V) V rfl)

/-- Purely lattice-theoretic regulus-transversal property for a family `S` of subspaces of
$\mathbb{F}_3^4$: for any three pairwise distinct members $P_1, P_2, P_3 \in S$, there is a fourth
distinct member $P_4 \in S$ meeting every 2-dimensional transversal of $(P_1, P_2, P_3)$. -/
def HasRegulusProperty (S : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))) : Prop :=
  ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ P₃ ∈ S, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
    ∃ P₄ ∈ S, P₄ ≠ P₁ ∧ P₄ ≠ P₂ ∧ P₄ ≠ P₃ ∧
      ∀ T : Submodule (ZMod 3) (Fin 4 → ZMod 3), Module.finrank (ZMod 3) T = 2 →
        T ⊓ P₁ ≠ ⊥ → T ⊓ P₂ ≠ ⊥ → T ⊓ P₃ ≠ ⊥ → T ⊓ P₄ ≠ ⊥

/-- Unfolded characterization of `HasRegulusProperty`. -/
theorem hasRegulusProperty_def (S : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))) :
    HasRegulusProperty S ↔
      ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ P₃ ∈ S, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
        ∃ P₄ ∈ S, P₄ ≠ P₁ ∧ P₄ ≠ P₂ ∧ P₄ ≠ P₃ ∧
          ∀ T : Submodule (ZMod 3) (Fin 4 → ZMod 3), Module.finrank (ZMod 3) T = 2 →
            T ⊓ P₁ ≠ ⊥ → T ⊓ P₂ ≠ ⊥ → T ⊓ P₃ ≠ ⊥ → T ⊓ P₄ ≠ ⊥ := Iff.rfl

private lemma gf9_pair_indep_of_ne {P₁ P₂ : Submodule (ZMod 3) (Fin 4 → ZMod 3)}
    (hP₁ : P₁ ∈ dim4V1) (hP₂ : P₂ ∈ dim4V1) (h₁₂ : P₁ ≠ P₂)
    {u₁ u₂ : GF9 × GF9} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hm₁ : P₁.map fin4ToGF9Prod.toLinearMap = (GF9 ∙ u₁).restrictScalars (ZMod 3))
    (hm₂ : P₂.map fin4ToGF9Prod.toLinearMap = (GF9 ∙ u₂).restrictScalars (ZMod 3))
    {c₁ c₂ : GF9} (hlin : c₁ • u₁ + c₂ • u₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have hinf : (GF9 ∙ u₁) ⊓ (GF9 ∙ u₂) = ⊥ := by
    rw [eq_bot_iff]; intro w ⟨hw₁, hw₂⟩
    have hmem : w ∈ (P₁ ⊓ P₂).map fin4ToGF9Prod.toLinearMap := by
      rw [Submodule.map_inf _ fin4ToGF9Prod.injective, hm₁, hm₂]; exact ⟨hw₁, hw₂⟩
    rwa [dim4V1_isPartialSpread.inf_eq_bot hP₁ hP₂ h₁₂, Submodule.map_bot] at hmem
  have hc1 : c₁ = 0 := by
    by_contra h0
    have hmem : c₁ • u₁ ∈ (GF9 ∙ u₁) ⊓ (GF9 ∙ u₂) :=
      ⟨Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩,
       Submodule.mem_span_singleton.mpr ⟨-c₂, by
         rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left hlin).symm⟩⟩
    rw [hinf, Submodule.mem_bot] at hmem
    exact (smul_eq_zero.mp hmem).elim h0 hu₁
  subst hc1; rw [zero_smul, zero_add] at hlin
  exact ⟨rfl, (smul_eq_zero.mp hlin).resolve_right hu₂⟩

private lemma gf9_pair_span_top {u₁ u₂ : GF9 × GF9}
    (hind : ∀ c₁ c₂ : GF9, c₁ • u₁ + c₂ • u₂ = 0 → c₁ = 0 ∧ c₂ = 0) (u₃ : GF9 × GF9) :
    ∃ c₁ c₂ : GF9, c₁ • u₁ + c₂ • u₂ = u₃ := by
  set d : GF9 := u₁.1 * u₂.2 - u₁.2 * u₂.1
  have hdet : d ≠ 0 := fun h0 ↦ by
    have h1 : u₂.2 • u₁ + (-u₁.2) • u₂ = 0 :=
      Prod.ext (by simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, Prod.fst_zero]
                   linear_combination h0) (by simp; ring)
    have h2 : (-u₂.1) • u₁ + u₁.1 • u₂ = 0 :=
      Prod.ext (by simp; ring)
        (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_zero]
            linear_combination h0)
    have hu10 : u₁ = 0 := Prod.ext (hind _ _ h2).2 (neg_eq_zero.mp (hind _ _ h1).2)
    exact one_ne_zero (hind 1 0 (by simp [hu10])).1
  refine ⟨(u₃.1 * u₂.2 - u₃.2 * u₂.1) / d, (u₁.1 * u₃.2 - u₁.2 * u₃.1) / d, Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    calc (u₃.1 * u₂.2 - u₃.2 * u₂.1) / d * u₁.1 + (u₁.1 * u₃.2 - u₁.2 * u₃.1) / d * u₂.1
        = u₃.1 * d / d := by dsimp only [d]; ring
      _ = u₃.1 := mul_div_cancel_right₀ u₃.1 hdet
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    calc (u₃.1 * u₂.2 - u₃.2 * u₂.1) / d * u₁.2 + (u₁.1 * u₃.2 - u₁.2 * u₃.1) / d * u₂.2
        = u₃.2 * d / d := by dsimp only [d]; ring
      _ = u₃.2 := mul_div_cancel_right₀ u₃.2 hdet

/-- The Desarguesian 2-spread `dim4V1` satisfies `HasRegulusProperty`. -/
theorem dim4V1_hasRegulusProperty : HasRegulusProperty dim4V1 := by
  have _ : FiniteDimensional (ZMod 3) GF9 := gf9Poly_monic.finite_adjoinRoot
  intro P₁ hP₁ P₂ hP₂ P₃ hP₃ h₁₂ h₁₃ h₂₃
  obtain ⟨u₁, hu₁, hm₁⟩ := (mem_dim4V1_iff_exists_gf9_line P₁).mp hP₁
  obtain ⟨u₂, hu₂, hm₂⟩ := (mem_dim4V1_iff_exists_gf9_line P₂).mp hP₂
  obtain ⟨u₃, hu₃, hm₃⟩ := (mem_dim4V1_iff_exists_gf9_line P₃).mp hP₃
  have hind_u := fun c₁ c₂ h ↦
    gf9_pair_indep_of_ne hP₁ hP₂ h₁₂ hu₁ hu₂ hm₁ hm₂ (c₁ := c₁) (c₂ := c₂) h
  obtain ⟨c₁, c₂, hu₃eq⟩ := gf9_pair_span_top hind_u u₃
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ by
    subst h0; rw [zero_smul, zero_add] at hu₃eq
    exact neg_ne_zero.mpr one_ne_zero (gf9_pair_indep_of_ne hP₂ hP₃ h₂₃ hu₂ hu₃ hm₂ hm₃
      (c₁ := c₂) (c₂ := -1) (by rw [neg_smul, one_smul, hu₃eq, add_neg_cancel])).2
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ by
    subst h0; rw [zero_smul, add_zero] at hu₃eq
    exact neg_ne_zero.mpr one_ne_zero (gf9_pair_indep_of_ne hP₁ hP₃ h₁₃ hu₁ hu₃ hm₁ hm₃
      (c₁ := c₁) (c₂ := -1) (by rw [neg_smul, one_smul, hu₃eq, add_neg_cancel])).2
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : GF9 × GF9, b₁ = c₁ • u₁ := ⟨c₁ • u₁, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : GF9 × GF9, b₂ = c₂ • u₂ := ⟨c₂ • u₂, rfl⟩
  have hb_ind : ∀ x₁ x₂ : GF9, x₁ • b₁ + x₂ • b₂ = 0 → x₁ = 0 ∧ x₂ = 0 := fun x₁ x₂ h ↦ by
    rw [hb₁, hb₂, smul_smul, smul_smul] at h
    obtain ⟨h1, h2⟩ := hind_u _ _ h
    exact ⟨(mul_eq_zero.mp h1).resolve_right hc₁, (mul_eq_zero.mp h2).resolve_right hc₂⟩
  have hspan_b1 : GF9 ∙ b₁ = GF9 ∙ u₁ :=
    hb₁ ▸ Submodule.span_singleton_smul_eq (IsUnit.mk0 c₁ hc₁) u₁
  have hspan_b2 : GF9 ∙ b₂ = GF9 ∙ u₂ :=
    hb₂ ▸ Submodule.span_singleton_smul_eq (IsUnit.mk0 c₂ hc₂) u₂
  have hspan_b3 : GF9 ∙ (b₁ + b₂) = GF9 ∙ u₃ := by rw [hb₁, hb₂, hu₃eq]
  set u₄ : GF9 × GF9 := b₁ + (2 : GF9) • b₂
  have hu₄ : u₄ ≠ 0 := fun h0 ↦ one_ne_zero (hb_ind 1 2 (by simpa [u₄] using h0)).1
  let P₄ : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
    ((GF9 ∙ u₄).restrictScalars (ZMod 3)).comap fin4ToGF9Prod.toLinearMap
  have hm₄ : P₄.map fin4ToGF9Prod.toLinearMap = (GF9 ∙ u₄).restrictScalars (ZMod 3) :=
    Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)
  have hP₄ : P₄ ∈ dim4V1 := (mem_dim4V1_iff_exists_gf9_line P₄).mpr ⟨u₄, hu₄, hm₄⟩
  have h2eq : algebraMap (ZMod 3) GF9 2 = (2 : GF9) := map_ofNat (algebraMap (ZMod 3) GF9) 2
  have htwo_ne : (2 : GF9) ≠ 0 := by
    have h := (algebraMap (ZMod 3) GF9).injective.ne (by decide : (2 : ZMod 3) ≠ 0)
    rwa [h2eq, map_zero] at h
  have hne_of : ∀ {P : Submodule (ZMod 3) (Fin 4 → ZMod 3)} {v : GF9 × GF9},
      P.map fin4ToGF9Prod.toLinearMap = (GF9 ∙ v).restrictScalars (ZMod 3) →
      (∀ z : GF9, z • v ≠ u₄) → P₄ ≠ P := by
    intro P v hm hno hEq
    have hmem : u₄ ∈ (GF9 ∙ v).restrictScalars (ZMod 3) := by
      rw [← hm, ← hEq, hm₄]; exact Submodule.mem_span_singleton_self u₄
    rcases Submodule.mem_span_singleton.mp hmem with ⟨z, hz⟩
    exact hno z hz
  have h₄₁ : P₄ ≠ P₁ := hne_of (hm₁.trans (by rw [hspan_b1])) fun z hz ↦ htwo_ne <|
    (hb_ind (1 - z) 2
      (by rw [sub_smul, one_smul, sub_add_eq_add_sub, sub_eq_zero]; exact hz.symm)).2
  have h₄₂ : P₄ ≠ P₂ := hne_of (hm₂.trans (by rw [hspan_b2])) fun z hz ↦ one_ne_zero <|
    (hb_ind 1 (2 - z) (by rw [one_smul, sub_smul, add_sub_assoc', sub_eq_zero]; exact hz.symm)).1
  have h₄₃ : P₄ ≠ P₃ := hne_of (hm₃.trans (by rw [hspan_b3])) fun z hz ↦ by
    have hlin : (1 - z) • b₁ + (2 - z) • b₂ = 0 := by
      rw [sub_smul, sub_smul, one_smul]
      calc b₁ - z • b₁ + ((2 : GF9) • b₂ - z • b₂)
          = (b₁ + (2 : GF9) • b₂) - z • (b₁ + b₂) := by rw [smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hz.symm
    obtain ⟨h1, h2⟩ := hb_ind _ _ hlin
    exact one_ne_zero (by calc (1 : GF9) = 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr ((sub_eq_zero.mp h2).trans (sub_eq_zero.mp h1).symm))
  refine ⟨P₄, hP₄, h₄₁, h₄₂, h₄₃, fun T hT hT₁ hT₂ hT₃ ↦ ?_⟩
  let T' : Submodule (ZMod 3) (GF9 × GF9) := T.map fin4ToGF9Prod.toLinearMap
  have hT'_dim : Module.finrank (ZMod 3) T' = 2 :=
    (Submodule.equivMapOfInjective fin4ToGF9Prod.toLinearMap fin4ToGF9Prod.injective
      T).finrank_eq.symm.trans hT
  have hpick : ∀ {P : Submodule (ZMod 3) (Fin 4 → ZMod 3)} {b : GF9 × GF9},
      P.map fin4ToGF9Prod.toLinearMap = (GF9 ∙ b).restrictScalars (ZMod 3) →
      T ⊓ P ≠ ⊥ → ∃ z : GF9, z ≠ 0 ∧ z • b ∈ T' := by
    intro P b hmP hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hmem : fin4ToGF9Prod x ∈ (GF9 ∙ b).restrictScalars (ZMod 3) := hmP ▸ ⟨x, hx.2, rfl⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨z, hz⟩
    exact ⟨z, fun h0 ↦ hx0 (fin4ToGF9Prod.injective (by rw [← hz, h0, zero_smul, map_zero])),
      hz ▸ ⟨x, hx.1, rfl⟩⟩
  obtain ⟨z₁, hz₁, hw₁⟩ := hpick (hm₁.trans (by rw [hspan_b1])) hT₁
  obtain ⟨z₂, hz₂, hw₂⟩ := hpick (hm₂.trans (by rw [hspan_b2])) hT₂
  obtain ⟨z₃, hz₃, hw₃⟩ := hpick (hm₃.trans (by rw [hspan_b3])) hT₃
  have hw₁₂_ind : ∀ r₁ r₂ : ZMod 3, r₁ • (z₁ • b₁) + r₂ • (z₂ • b₂) = 0 → r₁ = 0 ∧ r₂ = 0 := by
    intro r₁ r₂ h
    rw [← algebraMap_smul GF9 r₁, ← algebraMap_smul GF9 r₂, smul_smul, smul_smul] at h
    obtain ⟨h1, h2⟩ := hb_ind _ _ h
    exact ⟨(algebraMap (ZMod 3) GF9).injective
        (by simpa using (mul_eq_zero.mp h1).resolve_right hz₁),
      (algebraMap (ZMod 3) GF9).injective
        (by simpa using (mul_eq_zero.mp h2).resolve_right hz₂)⟩
  have hspan_le : Submodule.span (ZMod 3) ({z₁ • b₁, z₂ • b₂} : Set (GF9 × GF9)) ≤ T' :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hw₁, hw₂⟩)
  have hspan_dim : Module.finrank (ZMod 3)
      (Submodule.span (ZMod 3) ({z₁ • b₁, z₂ • b₂} : Set (GF9 × GF9))) = 2 := by
    have hw10 : z₁ • b₁ ≠ 0 := fun h0 ↦ one_ne_zero (hw₁₂_ind 1 0 (by simp [h0])).1
    have hw2not : z₂ • b₂ ∉ (ZMod 3) ∙ (z₁ • b₁) := by
      intro hm; rcases Submodule.mem_span_singleton.mp hm with ⟨r, hr⟩
      have h0 : r • (z₁ • b₁) + (2 : ZMod 3) • (z₂ • b₂) = 0 := by
        rw [hr]; conv_lhs => left; rw [← one_smul (ZMod 3) (z₂ • b₂)]
        rw [← add_smul, show (1 : ZMod 3) + 2 = 0 by decide, zero_smul]
      exact (by decide : (2 : ZMod 3) ≠ 0) (hw₁₂_ind r 2 h0).2
    rw [Submodule.span_insert, Submodule.finrank_sup_span_singleton hw2not,
      finrank_span_singleton hw10]
  have hspan_eq : Submodule.span (ZMod 3) ({z₁ • b₁, z₂ • b₂} : Set (GF9 × GF9)) = T' :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hT'_dim.symm)
  obtain ⟨r₁, r₂, hr⟩ := Submodule.mem_span_pair.mp (hspan_eq.symm ▸ hw₃)
  rw [← algebraMap_smul GF9 r₁, ← algebraMap_smul GF9 r₂, smul_smul, smul_smul, smul_add] at hr
  have hcmp : (algebraMap (ZMod 3) GF9 r₁ * z₁ - z₃) • b₁ +
      (algebraMap (ZMod 3) GF9 r₂ * z₂ - z₃) • b₂ = 0 := by
    rw [sub_smul, sub_smul]
    calc (algebraMap (ZMod 3) GF9 r₁ * z₁) • b₁ - z₃ • b₁ +
          ((algebraMap (ZMod 3) GF9 r₂ * z₂) • b₂ - z₃ • b₂)
        = ((algebraMap (ZMod 3) GF9 r₁ * z₁) • b₁ +
            (algebraMap (ZMod 3) GF9 r₂ * z₂) • b₂) - (z₃ • b₁ + z₃ • b₂) := by abel
      _ = 0 := sub_eq_zero.mpr hr
  obtain ⟨hcz1, hcz2⟩ := hb_ind _ _ hcmp
  have hrz1 : algebraMap (ZMod 3) GF9 r₁ * z₁ = z₃ := sub_eq_zero.mp hcz1
  have hrz2 : algebraMap (ZMod 3) GF9 r₂ * z₂ = z₃ := sub_eq_zero.mp hcz2
  have hw₄_mem : z₃ • u₄ ∈ T' := by
    have heq : r₁ • (z₁ • b₁) + (2 : ZMod 3) • (r₂ • (z₂ • b₂)) = z₃ • u₄ := by
      rw [← algebraMap_smul GF9 r₁, ← algebraMap_smul GF9 (2 : ZMod 3), ← algebraMap_smul GF9 r₂,
        smul_smul (algebraMap (ZMod 3) GF9 r₁) z₁ b₁,
        smul_smul (algebraMap (ZMod 3) GF9 r₂) z₂ b₂,
        smul_smul (algebraMap (ZMod 3) GF9 2) _ b₂, hrz1, hrz2, h2eq]
      change z₃ • b₁ + ((2 : GF9) * z₃) • b₂ = z₃ • (b₁ + (2 : GF9) • b₂)
      rw [smul_add, smul_smul, mul_comm z₃ 2]
    rw [← heq]; exact T'.add_mem (T'.smul_mem r₁ hw₁) (T'.smul_mem 2 (T'.smul_mem r₂ hw₂))
  intro hbot
  have hmem : z₃ • u₄ ∈ (T ⊓ P₄).map fin4ToGF9Prod.toLinearMap := by
    rw [Submodule.map_inf _ fin4ToGF9Prod.injective, hm₄]
    exact ⟨hw₄_mem, Submodule.mem_span_singleton.mpr ⟨z₃, rfl⟩⟩
  rw [hbot, Submodule.map_bot, Submodule.mem_bot] at hmem
  exact (smul_eq_zero.mp hmem).elim hz₃ hu₄

private lemma dim4V2_transversal_forces {P₁ P₂ P₃ P₄ Q : Submodule (ZMod 3) (Fin 4 → ZMod 3)}
    (hP₁ : P₁ ∈ dim4V2) (hP₂ : P₂ ∈ dim4V2) (hP₃ : P₃ ∈ dim4V2)
    (hP₄ : P₄ ∈ dim4V2) (hQ : Q ∈ dim4V2)
    (h₄₁ : P₄ ≠ P₁) (h₄₂ : P₄ ≠ P₂) (h₄₃ : P₄ ≠ P₃)
    {u w : Fin 4 → ZMod 3} (hu0 : u ≠ 0) (hw0 : w ≠ 0) (huw0 : u + w ≠ 0)
    (h2uw0 : (2 : ZMod 3) • u + w ≠ 0) (hnot : w ∉ (ZMod 3) ∙ u)
    (huP₁ : u ∈ P₁) (hwP₂ : w ∈ P₂) (huwP₃ : u + w ∈ P₃) (h2uwQ : (2 : ZMod 3) • u + w ∈ Q)
    (htrans : ∀ T : Submodule (ZMod 3) (Fin 4 → ZMod 3), Module.finrank (ZMod 3) T = 2 →
      T ⊓ P₁ ≠ ⊥ → T ⊓ P₂ ≠ ⊥ → T ⊓ P₃ ≠ ⊥ → T ⊓ P₄ ≠ ⊥) : P₄ = Q := by
  let T : Submodule (ZMod 3) (Fin 4 → ZMod 3) := Submodule.span (ZMod 3) {u, w}
  have hTdim : Module.finrank (ZMod 3) T = 2 := by
    rw [show T = ((ZMod 3) ∙ u) ⊔ ((ZMod 3) ∙ w) from Submodule.span_insert u {w},
      Submodule.finrank_sup_span_singleton hnot, finrank_span_singleton hu0]
  have hT₁ : T ⊓ P₁ ≠ ⊥ := fun hbot ↦ hu0 <| by
    have hm : u ∈ T ⊓ P₁ := ⟨Submodule.subset_span (Set.mem_insert _ _), huP₁⟩
    rwa [hbot, Submodule.mem_bot] at hm
  have hT₂ : T ⊓ P₂ ≠ ⊥ := fun hbot ↦ hw0 <| by
    have hm : w ∈ T ⊓ P₂ := ⟨Submodule.subset_span (Set.mem_insert_of_mem _ rfl), hwP₂⟩
    rwa [hbot, Submodule.mem_bot] at hm
  have hT₃ : T ⊓ P₃ ≠ ⊥ := fun hbot ↦ huw0 <| by
    have hm : u + w ∈ T ⊓ P₃ :=
      ⟨T.add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), huwP₃⟩
    rwa [hbot, Submodule.mem_bot] at hm
  obtain ⟨v, ⟨hvT, hvP₄⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (htrans T hTdim hT₁ hT₂ hT₃)
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hvT
  have hcases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases hcases a with rfl | rfl | rfl <;> rcases hcases b with rfl | rfl | rfl
  · simp at hv0
  · exact absurd (dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hP₂ hv0 hvP₄
      (by simpa using hwP₂)) h₄₂
  · exact absurd (dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hP₂ hv0 hvP₄
      (by simpa using P₂.smul_mem 2 hwP₂)) h₄₂
  · exact absurd (dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hP₁ hv0 hvP₄
      (by simpa using huP₁)) h₄₁
  · exact absurd (dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hP₃ hv0 hvP₄
      (by simpa using huwP₃)) h₄₃
  · have hmemQ : (1 : ZMod 3) • u + (2 : ZMod 3) • w ∈ Q := by
      have heq : (2 : ZMod 3) • ((2 : ZMod 3) • u + w) = (1 : ZMod 3) • u + (2 : ZMod 3) • w := by
        rw [smul_add, smul_smul, show (2 : ZMod 3) * 2 = 1 by decide]
      exact heq ▸ Q.smul_mem 2 h2uwQ
    exact dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hQ hv0 hvP₄ hmemQ
  · exact absurd (dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hP₁ hv0 hvP₄
      (by simpa using P₁.smul_mem 2 huP₁)) h₄₁
  · exact dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hQ h2uw0
      (by simpa only [one_smul, SetLike.mem_coe] using hvP₄) h2uwQ
  · exact absurd (dim4V2_isPartialSpread.eq_of_mem_of_ne_zero hP₄ hP₃ hv0 hvP₄
      (by rw [← smul_add]; exact P₃.smul_mem 2 huwP₃)) h₄₃

/-- The Hall 2-spread `dim4V2` fails `HasRegulusProperty`. -/
theorem dim4V2_not_hasRegulusProperty : ¬ HasRegulusProperty dim4V2 := by
  intro hreg
  let A₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 0; 0, 0]
  let A₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, 1]
  let A₃ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]
  let A₄ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 2, 0]
  let A₅ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 2; 1, 0]
  have hP₁ : spreadPlane A₁ ∈ dim4V2 := Or.inr ⟨A₁, by decide, rfl⟩
  have hP₂ : spreadPlane A₂ ∈ dim4V2 := Or.inr ⟨A₂, by decide, rfl⟩
  have hP₃ : spreadPlane A₃ ∈ dim4V2 := Or.inr ⟨A₃, by decide, rfl⟩
  have hQ₁ : spreadPlane A₄ ∈ dim4V2 := Or.inr ⟨A₄, by decide, rfl⟩
  have hQ₂ : spreadPlane A₅ ∈ dim4V2 := Or.inr ⟨A₅, by decide, rfl⟩
  obtain ⟨P₄, hP₄, h₄₁, h₄₂, h₄₃, htrans⟩ := hreg
    (spreadPlane A₁) hP₁ (spreadPlane A₂) hP₂ (spreadPlane A₃) hP₃
    (spreadPlane_injective.ne (by decide))
    (spreadPlane_injective.ne (by decide))
    (spreadPlane_injective.ne (by decide))
  have hnot₁ : (![1, 1, 1, 1] : Fin 4 → ZMod 3) ∉ (ZMod 3) ∙ (![0, 2, 0, 0] : Fin 4 → ZMod 3) := by
    intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
    have h0 := congrFun hc 0; simp at h0
  have hnot₂ : (![1, 0, 1, 0] : Fin 4 → ZMod 3) ∉ (ZMod 3) ∙ (![1, 2, 0, 0] : Fin 4 → ZMod 3) := by
    intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
    have h2 := congrFun hc 2; simp at h2
  have hP₄_eq₁ : P₄ = spreadPlane A₄ := dim4V2_transversal_forces hP₁ hP₂ hP₃ hP₄ hQ₁ h₄₁ h₄₂ h₄₃
    (by decide) (by decide) (by decide) (by decide) hnot₁
    ((mem_spreadPlane_iff A₁ _).mpr (by decide)) ((mem_spreadPlane_iff A₂ _).mpr (by decide))
    ((mem_spreadPlane_iff A₃ _).mpr (by decide)) ((mem_spreadPlane_iff A₄ _).mpr (by decide)) htrans
  have hP₄_eq₂ : P₄ = spreadPlane A₅ := dim4V2_transversal_forces hP₁ hP₂ hP₃ hP₄ hQ₂ h₄₁ h₄₂ h₄₃
    (by decide) (by decide) (by decide) (by decide) hnot₂
    ((mem_spreadPlane_iff A₁ _).mpr (by decide)) ((mem_spreadPlane_iff A₂ _).mpr (by decide))
    ((mem_spreadPlane_iff A₃ _).mpr (by decide)) ((mem_spreadPlane_iff A₅ _).mpr (by decide)) htrans
  exact spreadPlane_injective.ne (by decide : A₄ ≠ A₅) (hP₄_eq₁.symm.trans hP₄_eq₂)

private lemma mem_spread_iff_finrank_two_rk_one
    {𝒱 : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3))} (h𝒱 : IsPartialSpread 2 𝒱)
    (V : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    V ∈ 𝒱 ↔ Module.finrank (ZMod 3) V = 2 ∧
      (ofPartialTwoSpread (Module.finrank_fin_fun (ZMod 3)) h𝒱).rk V = 1 := by
  refine ⟨fun hV ↦ ⟨h𝒱.finrank_eq hV, ofPartialTwoSpread_rk_of_mem _ h𝒱 hV⟩, fun ⟨hdim, hrk⟩ ↦ ?_⟩
  by_contra hnot; rw [ofPartialTwoSpread_rk_of_not_mem _ h𝒱 hnot, hdim] at hrk; omega

/-- `dim4M1` and `dim4M2` are not lattice-equivalent. -/
theorem dim4M1_not_latticeEquiv_dim4M2 : ¬ Nonempty (dim4M1.LatticeEquiv dim4M2) := by
  rintro ⟨φ⟩
  apply dim4V2_not_hasRegulusProperty
  have hmem : ∀ V : Submodule (ZMod 3) (Fin 4 → ZMod 3),
      φ.toOrderIso V ∈ dim4V2 ↔ V ∈ dim4V1 := fun V ↦ by
    rw [mem_spread_iff_finrank_two_rk_one dim4V2_isPartialSpread,
      mem_spread_iff_finrank_two_rk_one dim4V1_isPartialSpread,
      orderIso_finrank_eq φ.toOrderIso V, ← dim4M1_def, ← dim4M2_def, φ.map_rk V]
  have hmem_symm : ∀ W : Submodule (ZMod 3) (Fin 4 → ZMod 3),
      φ.toOrderIso.symm W ∈ dim4V1 ↔ W ∈ dim4V2 := fun W ↦ by
    simpa using (hmem (φ.toOrderIso.symm W)).symm
  intro Q₁ hQ₁ Q₂ hQ₂ Q₃ hQ₃ h₁₂ h₁₃ h₂₃
  obtain ⟨P₄, hP₄, h₄₁, h₄₂, h₄₃, htrans⟩ := dim4V1_hasRegulusProperty
    (φ.toOrderIso.symm Q₁) ((hmem_symm Q₁).mpr hQ₁)
    (φ.toOrderIso.symm Q₂) ((hmem_symm Q₂).mpr hQ₂)
    (φ.toOrderIso.symm Q₃) ((hmem_symm Q₃).mpr hQ₃)
    (φ.toOrderIso.symm.injective.ne h₁₂)
    (φ.toOrderIso.symm.injective.ne h₁₃)
    (φ.toOrderIso.symm.injective.ne h₂₃)
  refine ⟨φ.toOrderIso P₄, (hmem P₄).mpr hP₄,
    fun h ↦ h₄₁ (by simpa using congrArg φ.toOrderIso.symm h),
    fun h ↦ h₄₂ (by simpa using congrArg φ.toOrderIso.symm h),
    fun h ↦ h₄₃ (by simpa using congrArg φ.toOrderIso.symm h),
    fun T hT hT₁ hT₂ hT₃ ↦ ?_⟩
  have hinf_ne : ∀ {A B : Submodule (ZMod 3) (Fin 4 → ZMod 3)},
      A ⊓ B ≠ ⊥ → φ.toOrderIso.symm A ⊓ φ.toOrderIso.symm B ≠ ⊥ := fun hne hbot ↦ by
    rw [← InfHomClass.map_inf φ.toOrderIso.symm] at hbot
    have h0 := congrArg φ.toOrderIso hbot
    simp only [OrderIso.apply_symm_apply, BotHomClass.map_bot] at h0; exact hne h0
  have hS₄ := htrans (φ.toOrderIso.symm T)
    ((orderIso_finrank_eq φ.toOrderIso.symm T).trans hT)
    (hinf_ne hT₁) (hinf_ne hT₂) (hinf_ne hT₃)
  intro hbot
  have h0 := congrArg φ.toOrderIso.symm hbot
  rw [InfHomClass.map_inf, OrderIso.symm_apply_apply, BotHomClass.map_bot] at h0
  exact hS₄ h0

/-- `dim4M1` and `dim4M2` are not linearly equivalent. -/
theorem dim4M1_not_isEquiv_dim4M2 : ¬ dim4M1.IsEquiv dim4M2 :=
  fun ⟨e⟩ ↦ dim4M1_not_latticeEquiv_dim4M2 ⟨e.toLatticeEquiv⟩

/-- No $\mathbb{F}_3$-linear automorphism of $\mathbb{F}_3^4$ carries `dim4V1` onto `dim4V2`. -/
theorem dim4V1_not_exists_linearEquiv_dim4V2 :
    ¬ ∃ α : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] (Fin 4 → ZMod 3),
      Submodule.map α.toLinearMap '' dim4V1 = dim4V2 := by
  rintro ⟨α, hα⟩
  apply dim4M1_not_isEquiv_dim4M2
  refine ⟨{ toLinearEquiv := α, map_rk' := fun V ↦ ?_ }⟩
  have hmem : V.map α.toLinearMap ∈ dim4V2 ↔ V ∈ dim4V1 := by
    rw [← hα]
    exact ⟨fun ⟨U, hU, hEq⟩ ↦ Submodule.map_injective_of_injective α.injective hEq ▸ hU,
      fun hV ↦ ⟨V, hV, rfl⟩⟩
  rw [dim4M1_def, dim4M2_def]
  by_cases hV : V ∈ dim4V1
  · rw [ofPartialTwoSpread_rk_of_mem _ dim4V1_isPartialSpread hV,
      ofPartialTwoSpread_rk_of_mem _ dim4V2_isPartialSpread (hmem.mpr hV)]
  · rw [ofPartialTwoSpread_rk_of_not_mem _ dim4V1_isPartialSpread hV,
      ofPartialTwoSpread_rk_of_not_mem _ dim4V2_isPartialSpread (mt hmem.mp hV),
      (Submodule.equivMapOfInjective α.toLinearMap α.injective V).finrank_eq]

/-! ### 4. Part (2): Flats, Open Spaces, Cyclic Flats, and Flat-Lattice Isomorphism -/

/-- Flats of `dim4M1` are precisely `⊥`, `⊤`, and the members of `dim4V1`. -/
theorem dim4M1_isFlat_iff (Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    dim4M1.IsFlat Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ dim4V1 :=
  ofPartialTwoSpread_isFlat_iff_of_isSpread (Module.finrank_fin_fun (ZMod 3)) dim4V1_isSpread Z

/-- Open subspaces of `dim4M1` are precisely `⊥`, `⊤`, and the members of `dim4V1`. -/
theorem dim4M1_isOpen_iff (Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    dim4M1.IsOpen Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ dim4V1 :=
  ofPartialTwoSpread_isOpen_iff_of_isSpread (Module.finrank_fin_fun (ZMod 3)) dim4V1_isSpread Z

/-- Cyclic flats of `dim4M1` are precisely `⊥`, `⊤`, and the members of `dim4V1`. -/
theorem dim4M1_isCyclicFlat_iff (Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    dim4M1.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ dim4V1 :=
  ofPartialTwoSpread_isCyclicFlat_iff (Module.finrank_fin_fun (ZMod 3)) dim4V1_isPartialSpread Z

/-- Flats of `dim4M2` are precisely `⊥`, `⊤`, and the members of `dim4V2`. -/
theorem dim4M2_isFlat_iff (Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    dim4M2.IsFlat Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ dim4V2 :=
  ofPartialTwoSpread_isFlat_iff_of_isSpread (Module.finrank_fin_fun (ZMod 3)) dim4V2_isSpread Z

/-- Open subspaces of `dim4M2` are precisely `⊥`, `⊤`, and the members of `dim4V2`. -/
theorem dim4M2_isOpen_iff (Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    dim4M2.IsOpen Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ dim4V2 :=
  ofPartialTwoSpread_isOpen_iff_of_isSpread (Module.finrank_fin_fun (ZMod 3)) dim4V2_isSpread Z

/-- Cyclic flats of `dim4M2` are precisely `⊥`, `⊤`, and the members of `dim4V2`. -/
theorem dim4M2_isCyclicFlat_iff (Z : Submodule (ZMod 3) (Fin 4 → ZMod 3)) :
    dim4M2.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤ ∨ Z ∈ dim4V2 :=
  ofPartialTwoSpread_isCyclicFlat_iff (Module.finrank_fin_fun (ZMod 3)) dim4V2_isPartialSpread Z

/-- In `dim4M1.Flat`, meet is subspace intersection. -/
theorem dim4M1_flat_carrier_inf (Z₁ Z₂ : dim4M1.Flat) :
    (Z₁ ⊓ Z₂).carrier = Z₁.carrier ⊓ Z₂.carrier := rfl

/-- In `dim4M1.Flat`, join is subspace sum. -/
theorem dim4M1_flat_carrier_sup (Z₁ Z₂ : dim4M1.Flat) :
    (Z₁ ⊔ Z₂).carrier = Z₁.carrier ⊔ Z₂.carrier :=
  (Flat.carrier_sup Z₁ Z₂).trans (ofPartialTwoSpread_closure_sup_eq
    (Module.finrank_fin_fun (ZMod 3)) dim4V1_isPartialSpread
    ((dim4M1_isCyclicFlat_iff _).mpr ((dim4M1_isFlat_iff _).mp Z₁.isFlat))
    ((dim4M1_isCyclicFlat_iff _).mpr ((dim4M1_isFlat_iff _).mp Z₂.isFlat)))

/-- In `dim4M2.Flat`, meet is subspace intersection. -/
theorem dim4M2_flat_carrier_inf (Z₁ Z₂ : dim4M2.Flat) :
    (Z₁ ⊓ Z₂).carrier = Z₁.carrier ⊓ Z₂.carrier := rfl

/-- In `dim4M2.Flat`, join is subspace sum. -/
theorem dim4M2_flat_carrier_sup (Z₁ Z₂ : dim4M2.Flat) :
    (Z₁ ⊔ Z₂).carrier = Z₁.carrier ⊔ Z₂.carrier :=
  (Flat.carrier_sup Z₁ Z₂).trans (ofPartialTwoSpread_closure_sup_eq
    (Module.finrank_fin_fun (ZMod 3)) dim4V2_isPartialSpread
    ((dim4M2_isCyclicFlat_iff _).mpr ((dim4M2_isFlat_iff _).mp Z₁.isFlat))
    ((dim4M2_isCyclicFlat_iff _).mpr ((dim4M2_isFlat_iff _).mp Z₂.isFlat)))

/-- In `dim4M1.CyclicFlat`, meet is subspace intersection. -/
theorem dim4M1_cyclicFlat_carrier_inf (Z₁ Z₂ : dim4M1.CyclicFlat) :
    (Z₁ ⊓ Z₂).carrier = Z₁.carrier ⊓ Z₂.carrier :=
  ofPartialTwoSpread_cyclicFlat_carrier_inf (Module.finrank_fin_fun (ZMod 3))
    dim4V1_isPartialSpread Z₁ Z₂

/-- In `dim4M1.CyclicFlat`, join is subspace sum. -/
theorem dim4M1_cyclicFlat_carrier_sup (Z₁ Z₂ : dim4M1.CyclicFlat) :
    (Z₁ ⊔ Z₂).carrier = Z₁.carrier ⊔ Z₂.carrier :=
  ofPartialTwoSpread_cyclicFlat_carrier_sup (Module.finrank_fin_fun (ZMod 3))
    dim4V1_isPartialSpread Z₁ Z₂

/-- In `dim4M2.CyclicFlat`, meet is subspace intersection. -/
theorem dim4M2_cyclicFlat_carrier_inf (Z₁ Z₂ : dim4M2.CyclicFlat) :
    (Z₁ ⊓ Z₂).carrier = Z₁.carrier ⊓ Z₂.carrier :=
  ofPartialTwoSpread_cyclicFlat_carrier_inf (Module.finrank_fin_fun (ZMod 3))
    dim4V2_isPartialSpread Z₁ Z₂

/-- In `dim4M2.CyclicFlat`, join is subspace sum. -/
theorem dim4M2_cyclicFlat_carrier_sup (Z₁ Z₂ : dim4M2.CyclicFlat) :
    (Z₁ ⊔ Z₂).carrier = Z₁.carrier ⊔ Z₂.carrier :=
  ofPartialTwoSpread_cyclicFlat_carrier_sup (Module.finrank_fin_fun (ZMod 3))
    dim4V2_isPartialSpread Z₁ Z₂

/-- There exists a rank- and dimension-preserving lattice isomorphism between `dim4M1.Flat` and
`dim4M2.Flat`. -/
theorem dim4M1_exists_flat_orderIso_dim4M2 :
    ∃ φ : dim4M1.Flat ≃o dim4M2.Flat,
      (∀ Z, Module.finrank (ZMod 3) (φ Z).carrier = Module.finrank (ZMod 3) Z.carrier) ∧
        ∀ Z, dim4M2.rk (φ Z).carrier = dim4M1.rk Z.carrier :=
  ofPartialTwoSpread_exists_flat_orderIso (Module.finrank_fin_fun (ZMod 3))
    dim4V1_isSpread dim4V2_isSpread

/-- There exists a rank- and dimension-preserving lattice isomorphism between `dim4M1.CyclicFlat`
and `dim4M2.CyclicFlat`. -/
theorem dim4M1_exists_cyclicFlat_orderIso_dim4M2 :
    ∃ φ : dim4M1.CyclicFlat ≃o dim4M2.CyclicFlat,
      (∀ Z, Module.finrank (ZMod 3) (φ Z).carrier = Module.finrank (ZMod 3) Z.carrier) ∧
        ∀ Z, dim4M2.rk (φ Z).carrier = dim4M1.rk Z.carrier :=
  ofPartialTwoSpread_exists_cyclicFlat_orderIso (Module.finrank_fin_fun (ZMod 3))
    dim4V1_isPartialSpread dim4V2_isPartialSpread (by rw [dim4V1_ncard, dim4V2_ncard])

/-! ### 5. Part (3): Representability of `dim4M1` over $\mathbb{F}_9$ and Non-Representability
of `dim4M2` over Every Field Extension -/

/-- The generator matrix $G \in \mathbb{F}_9^{2 \times 4}$ representing `dim4M1`. -/
noncomputable def dim4G : Matrix (Fin 2) (Fin 4) GF9 :=
  !![1, ω9 ^ 2, 0, 0; 0, 0, 1, ω9 ^ 2]

/-- Unfolded definition of `dim4G`. -/
theorem dim4G_def : dim4G = !![1, ω9 ^ 2, 0, 0; 0, 0, 1, ω9 ^ 2] := rfl

private def gf9ProdEquivFin2 : (GF9 × GF9) ≃ₗ[GF9] (Fin 2 → GF9) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

private lemma ofMatrix_dim4G_eq_ofLinearMap :
    ofMatrix (ZMod 3) dim4G = ofLinearMap GF9 fin4ToGF9Prod.toLinearMap := by
  have hcomp : ((gf9ProdEquivFin2.toLinearMap.restrictScalars (ZMod 3)).comp
      fin4ToGF9Prod.toLinearMap) = matrixToLinearMap (ZMod 3) dim4G := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp [gf9ProdEquivFin2, fin4ToGF9Prod_apply, matrixToLinearMap_apply, dim4G_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, α9_def, mul_comm]
  rw [ofMatrix_def, ← hcomp]
  exact ofLinearMap_postcomp_linearEquiv fin4ToGF9Prod.toLinearMap gf9ProdEquivFin2

private lemma finrank_zmod3_span_singleton_gf9 {u : GF9 × GF9} (hu : u ≠ 0) :
    Module.finrank (ZMod 3) ((GF9 ∙ u).restrictScalars (ZMod 3)) = 2 := by
  let e : GF9 ≃ₗ[ZMod 3] (GF9 ∙ u).restrictScalars (ZMod 3) :=
    { toFun := fun c ↦ ⟨c • u, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
      invFun := fun w ↦ (Submodule.mem_span_singleton.mp w.2).choose
      left_inv := fun c ↦ smul_left_injective GF9 hu
        (Submodule.mem_span_singleton.mp
          (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • u ∈ GF9 ∙ u)).choose_spec
      right_inv := fun w ↦ Subtype.ext (Submodule.mem_span_singleton.mp w.2).choose_spec
      map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ u)
      map_smul' := fun r c ↦ Subtype.ext (by
        change (r • c) • u = r • (c • u)
        rw [← algebraMap_smul GF9 r c, ← algebraMap_smul GF9 r (c • u), smul_eq_mul, smul_smul]) }
  rw [← e.finrank_eq, finrank_GF9]

/-- `dim4M1` equals the matrix $q$-matroid `QMatroid.ofMatrix (ZMod 3) dim4G`. -/
theorem dim4M1_eq_ofMatrix : dim4M1 = ofMatrix (ZMod 3) dim4G := by
  have _ : FiniteDimensional (ZMod 3) GF9 := gf9Poly_monic.finite_adjoinRoot
  rw [ofMatrix_dim4G_eq_ofLinearMap]
  set MG := ofLinearMap GF9 fin4ToGF9Prod.toLinearMap
  have hrk_top : MG.rank = 2 := by
    rw [ofLinearMap_rank, LinearEquiv.coe_coe,
      Set.range_eq_univ.mpr fin4ToGF9Prod.surjective, Submodule.span_univ,
      finrank_top, Module.finrank_prod, Module.finrank_self]
  have h1 : ∀ V : Submodule (ZMod 3) (Fin 4 → ZMod 3),
      Module.finrank (ZMod 3) V = 1 → MG.rk V = 1 := by
    intro V hV
    have hle : MG.rk V ≤ 1 := hV ▸ MG.rk_le_finrank V
    obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V)
      (fun h0 ↦ by rw [h0, finrank_bot] at hV; omega)
    have hfx : fin4ToGF9Prod x ≠ 0 := fun h0 ↦ hx0 (fin4ToGF9Prod.injective (by simpa using h0))
    have hsub : GF9 ∙ fin4ToGF9Prod x ≤ Submodule.span GF9 (fin4ToGF9Prod '' (V : Set _)) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨x, hxV, rfl⟩))
    have hge : 1 ≤ MG.rk V := by
      have := Submodule.finrank_mono hsub; rwa [finrank_span_singleton hfx] at this
    omega
  have h3 : ∀ V : Submodule (ZMod 3) (Fin 4 → ZMod 3),
      Module.finrank (ZMod 3) V = 3 → MG.rk V = 2 := by
    intro V hV
    have hle : MG.rk V ≤ 2 := hrk_top ▸ MG.rk_le_rank V
    by_contra hne
    set S : Submodule GF9 (GF9 × GF9) := Submodule.span GF9 (fin4ToGF9Prod '' (V : Set _))
    have hVle : V.map fin4ToGF9Prod.toLinearMap ≤ S.restrictScalars (ZMod 3) := by
      rintro _ ⟨x, hxV, rfl⟩; exact Submodule.subset_span ⟨x, hxV, rfl⟩
    have hVdim : Module.finrank (ZMod 3) (V.map fin4ToGF9Prod.toLinearMap) = 3 :=
      (Submodule.equivMapOfInjective fin4ToGF9Prod.toLinearMap fin4ToGF9Prod.injective
        V).finrank_eq.symm.trans hV
    have hSdim : Module.finrank GF9 S ≤ 1 := by change MG.rk V ≤ 1; omega
    have hS3 : Module.finrank (ZMod 3) (S.restrictScalars (ZMod 3)) ≤ 2 := by
      by_cases hS0 : S = ⊥
      · rw [hS0, Submodule.restrictScalars_bot, finrank_bot]; omega
      · obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
        have hleS : GF9 ∙ u ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huS)
        have h1le : 1 ≤ Module.finrank GF9 S := by
          have := Submodule.finrank_mono hleS; rwa [finrank_span_singleton hu0] at this
        have hSeq : GF9 ∙ u = S := Submodule.eq_of_le_of_finrank_eq hleS
          (by rw [finrank_span_singleton hu0]; omega)
        rw [← hSeq, finrank_zmod3_span_singleton_gf9 hu0]
    have := Submodule.finrank_mono hVle; omega
  have hset : {V : Submodule (ZMod 3) (Fin 4 → ZMod 3) |
      Module.finrank (ZMod 3) V = 2 ∧ MG.rk V = 1} = dim4V1 := by
    ext V; constructor
    · rintro ⟨hV2, hVrk⟩
      set S : Submodule GF9 (GF9 × GF9) := Submodule.span GF9 (fin4ToGF9Prod '' (V : Set _))
      have hS1 : Module.finrank GF9 S = 1 := hVrk
      obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S)
        (fun h0 ↦ by rw [h0, finrank_bot] at hS1; omega)
      have hSeq : GF9 ∙ u = S := Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huS))
        (by rw [finrank_span_singleton hu0, hS1])
      have hVle : V.map fin4ToGF9Prod.toLinearMap ≤ (GF9 ∙ u).restrictScalars (ZMod 3) := by
        rw [hSeq]; rintro _ ⟨x, hxV, rfl⟩; exact Submodule.subset_span ⟨x, hxV, rfl⟩
      have hVdim : Module.finrank (ZMod 3) (V.map fin4ToGF9Prod.toLinearMap) = 2 :=
        (Submodule.equivMapOfInjective fin4ToGF9Prod.toLinearMap fin4ToGF9Prod.injective
          V).finrank_eq.symm.trans hV2
      exact (mem_dim4V1_iff_exists_gf9_line V).mpr ⟨u, hu0,
        Submodule.eq_of_le_of_finrank_eq hVle
          (hVdim.trans (finrank_zmod3_span_singleton_gf9 hu0).symm)⟩
    · intro hV
      obtain ⟨u, hu0, hVeq⟩ := (mem_dim4V1_iff_exists_gf9_line V).mp hV
      refine ⟨dim4V1_isPartialSpread.finrank_eq hV, ?_⟩
      change Module.finrank GF9 (Submodule.span GF9 (fin4ToGF9Prod '' (V : Set _))) = 1
      have hsp : Submodule.span GF9 (fin4ToGF9Prod '' (V : Set _)) = GF9 ∙ u := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨x, hxV, rfl⟩
          have : fin4ToGF9Prod x ∈ V.map fin4ToGF9Prod.toLinearMap := ⟨x, hxV, rfl⟩
          rwa [hVeq] at this
        · rw [Set.singleton_subset_iff]
          obtain ⟨x, hxV, hxu⟩ : u ∈ V.map fin4ToGF9Prod.toLinearMap := by
            rw [hVeq]; exact Submodule.mem_span_singleton_self u
          exact Submodule.subset_span ⟨x, hxV, hxu⟩
      rw [hsp, finrank_span_singleton hu0]
  have hMG := eq_ofPartialTwoSpread_of_finrank_one_three (Module.finrank_fin_fun (ZMod 3))
    hrk_top h1 h3
  rw [hMG]; refine ext_rk fun V ↦ ?_
  rw [dim4M1_def, ofPartialTwoSpread_rk_apply, ofPartialTwoSpread_rk_apply, hset]

/-- `dim4M1` is representable over `GF9`. -/
theorem dim4M1_isRepresentable_GF9 : dim4M1.IsRepresentable GF9 :=
  dim4M1_eq_ofMatrix ▸ isRepresentable_ofMatrix dim4G

private lemma ofLinearMap_rk_span_pair {K W : Type*} [Field K] [Algebra (ZMod 3) K]
    [AddCommGroup W] [Module K W] [Module (ZMod 3) W] [IsScalarTower (ZMod 3) K W]
    (φ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] W) (x y : Fin 4 → ZMod 3) :
    (ofLinearMap K φ).rk (Submodule.span (ZMod 3) ({x, y} : Set (Fin 4 → ZMod 3))) =
      Module.finrank K (Submodule.span K ({φ x, φ y} : Set W)) := by
  rw [ofLinearMap_rk_apply]
  have hsp : Submodule.span K (φ '' (Submodule.span (ZMod 3) ({x, y} : Set _) : Set _)) =
      Submodule.span K ({φ x, φ y} : Set W) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
      rw [map_add, map_smul, map_smul, ← algebraMap_smul K a, ← algebraMap_smul K b]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rintro _ (rfl | rfl)
      · exact ⟨x, Submodule.subset_span (Set.mem_insert _ _), rfl⟩
      · exact ⟨y, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
  rw [hsp]

private lemma ofLinearMap_rk_span_singleton {K W : Type*} [Field K] [Algebra (ZMod 3) K]
    [AddCommGroup W] [Module K W] [Module (ZMod 3) W] [IsScalarTower (ZMod 3) K W]
    (φ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] W) (x : Fin 4 → ZMod 3) :
    (ofLinearMap K φ).rk ((ZMod 3) ∙ x) = Module.finrank K (K ∙ φ x) := by
  have h := ofLinearMap_rk_span_pair (K := K) φ x x
  rwa [Set.pair_eq_singleton, Set.pair_eq_singleton] at h

private lemma exists_smul_eq_of_finrank_span_pair_eq_one {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] {u w : W} (hu : u ≠ 0)
    (h1 : Module.finrank K (Submodule.span K ({u, w} : Set W)) = 1) :
    ∃ c : K, c • u = w := by
  have _ : FiniteDimensional K (Submodule.span K ({u, w} : Set W)) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hle : K ∙ u ≤ Submodule.span K ({u, w} : Set W) :=
    Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_insert _ _)))
  have hEq : K ∙ u = Submodule.span K ({u, w} : Set W) :=
    Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton hu).trans h1.symm)
  exact Submodule.mem_span_singleton.mp
    (hEq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

/-- `dim4M2` is not representable over any field extension `K` of `ZMod 3`. -/
theorem dim4M2_not_isRepresentable (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    ¬ dim4M2.IsRepresentable K := by
  intro hrepr
  obtain ⟨k, φ, hφ⟩ := hrepr.exists_ofLinearMap
  let e₀ : Fin 4 → ZMod 3 := ![1, 0, 0, 0]
  let e₁ : Fin 4 → ZMod 3 := ![0, 1, 0, 0]
  let e₂ : Fin 4 → ZMod 3 := ![0, 0, 1, 0]
  let e₃ : Fin 4 → ZMod 3 := ![0, 0, 0, 1]
  have hne_single : ∀ e : Fin 4 → ZMod 3, e ≠ 0 → φ e ≠ 0 := fun e he h0 ↦ by
    have hdim1 : Module.finrank (ZMod 3) ((ZMod 3) ∙ e) = 1 := finrank_span_singleton he
    have hrk : dim4M2.rk ((ZMod 3) ∙ e) = 1 := by
      rw [dim4M2_def, ofPartialTwoSpread_rk_of_finrank_ne_two _ dim4V2_isPartialSpread (by omega),
        hdim1]; rfl
    rw [hφ, ofLinearMap_rk_span_singleton, h0, Submodule.span_zero_singleton, finrank_bot] at hrk
    omega
  have hv₀_ne : φ e₀ ≠ 0 := hne_single e₀ (by decide)
  have hv₂_ne : φ e₂ ≠ 0 := hne_single e₂ (by decide)
  have hrk_span : ∀ (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) (r₀ r₁ : Fin 4 → ZMod 3),
      A ∈ dim4A2 → r₀ = ![1, 0, A 0 0, A 0 1] → r₁ = ![0, 1, A 1 0, A 1 1] →
      Module.finrank K (Submodule.span K ({φ r₀, φ r₁} : Set (Fin k → K))) = 1 := by
    rintro A r₀ r₁ hA rfl rfl
    have hrk := ofPartialTwoSpread_rk_of_mem (Module.finrank_fin_fun (ZMod 3))
      dim4V2_isPartialSpread (Or.inr ⟨A, hA, rfl⟩)
    rwa [← dim4M2_def, hφ, spreadPlane_def, ofLinearMap_rk_span_pair] at hrk
  have hrk_inf : Module.finrank K (Submodule.span K ({φ e₂, φ e₃} : Set (Fin k → K))) = 1 := by
    have hrk := ofPartialTwoSpread_rk_of_mem (Module.finrank_fin_fun (ZMod 3))
      dim4V2_isPartialSpread (Or.inl rfl)
    rwa [← dim4M2_def, hφ, spreadPlaneInf_def, ofLinearMap_rk_span_pair] at hrk
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_span_pair_eq_one hv₀_ne
    (hrk_span !![0, 0; 0, 0] e₀ e₁ (by decide) (by decide) (by decide))
  obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_span_pair_eq_one hv₂_ne hrk_inf
  have hv02_ind : ∀ r s : K, r • φ e₀ + s • φ e₂ = 0 → r = 0 ∧ s = 0 := by
    intro r s hlin
    by_cases hs : s = 0
    · subst hs; rw [zero_smul, add_zero] at hlin
      exact ⟨(smul_eq_zero.mp hlin).resolve_right hv₀_ne, rfl⟩
    · exfalso
      have hv₂_eq : φ e₂ = (-s⁻¹ * r) • φ e₀ := by
        have h1 : s • φ e₂ = (-r) • φ e₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hlin
        calc φ e₂ = s⁻¹ • (s • φ e₂) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
          _ = (-s⁻¹ * r) • φ e₀ := by rw [h1, smul_smul]; ring_nf
      have hrange_le : Submodule.span K (Set.range φ) ≤ K ∙ φ e₀ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, rfl⟩
        have hx : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ + x 3 • e₃ := by
          ext i; fin_cases i <;> simp [e₀, e₁, e₂, e₃]
        rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          ← algebraMap_smul K (x 0), ← algebraMap_smul K (x 1), ← algebraMap_smul K (x 2),
          ← algebraMap_smul K (x 3), ← ha, ← hb, hv₂_eq]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
        · exact Submodule.mem_span_singleton.mpr ⟨_, (smul_smul _ _ _).symm⟩
        · exact Submodule.mem_span_singleton.mpr ⟨_, (smul_smul _ _ _).symm⟩
        · exact Submodule.mem_span_singleton.mpr ⟨_, by rw [smul_smul, smul_smul]⟩
      have hrk2 : Module.finrank K (Submodule.span K (Set.range φ)) = 2 := by
        have h := ofPartialTwoSpread_rank (Module.finrank_fin_fun (ZMod 3)) dim4V2_isPartialSpread
        rwa [← dim4M2_def, hφ, ofLinearMap_rank] at h
      have hle := Submodule.finrank_mono hrange_le
      rw [hrk2, finrank_span_singleton hv₀_ne] at hle; omega
  have hrel : ∀ {s₁ s₂ : K},
      Module.finrank K (Submodule.span K
        ({φ e₀ + s₁ • φ e₂, a • φ e₀ + s₂ • φ e₂} : Set (Fin k → K))) = 1 →
      a * s₁ = s₂ := by
    intro s₁ s₂ h1
    have hu_ne : φ e₀ + s₁ • φ e₂ ≠ 0 := fun h0 ↦
      one_ne_zero (hv02_ind 1 s₁ (by simpa using h0)).1
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_span_pair_eq_one hu_ne h1
    have hcomb : (c - a) • φ e₀ + (c * s₁ - s₂) • φ e₂ = 0 := by
      rw [sub_smul, sub_smul, ← smul_smul]
      calc c • φ e₀ - a • φ e₀ + (c • (s₁ • φ e₂) - s₂ • φ e₂)
          = c • (φ e₀ + s₁ • φ e₂) - (a • φ e₀ + s₂ • φ e₂) := by rw [smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hc
    obtain ⟨hca, hcs⟩ := hv02_ind _ _ hcomb
    rw [← sub_eq_zero.mp hca]; exact sub_eq_zero.mp hcs
  have h2K : algebraMap (ZMod 3) K 2 = (2 : K) := map_ofNat (algebraMap (ZMod 3) K) 2
  have hba : a = b := by
    have h1 := hrk_span !![1, 0; 0, 1] (e₀ + e₂) (e₁ + e₃) (by decide) (by decide) (by decide)
    rw [map_add, map_add, ← ha, ← hb, show φ e₀ + φ e₂ = φ e₀ + (1 : K) • φ e₂ by rw [one_smul]]
      at h1
    simpa using hrel h1
  have ha_sq : a * a = 2 := by
    have h1 := hrk_span !![0, 1; 2, 0] (e₀ + e₃) (e₁ + (2 : ZMod 3) • e₂)
      (by decide) (by decide) (by decide)
    rw [map_add, map_add, map_smul, ← algebraMap_smul K (2 : ZMod 3), h2K, ← ha, ← hb, ← hba] at h1
    exact hrel h1
  have ha_lin : a * (1 + a) = 1 + 2 * a := by
    have h1 := hrk_span !![1, 1; 1, 2] (e₀ + e₂ + e₃) (e₁ + e₂ + (2 : ZMod 3) • e₃)
      (by decide) (by decide) (by decide)
    rw [map_add, map_add, map_add, map_add, map_smul, ← algebraMap_smul K (2 : ZMod 3), h2K,
      ← ha, ← hb, ← hba, add_assoc, add_assoc,
      show φ e₂ + a • φ e₂ = (1 + a) • φ e₂ by rw [add_smul, one_smul],
      show φ e₂ + (2 : K) • (a • φ e₂) = (1 + 2 * a) • φ e₂ by
        rw [smul_smul, add_smul, one_smul]] at h1
    exact hrel h1
  have ha1 : a = 1 := sub_eq_zero.mp <| by
    calc a - 1 = (1 + 2 * a) - (a + a * a) + (a * a - 2) := by ring
      _ = 0 := by rw [show a + a * a = a * (1 + a) by ring, ha_lin, ha_sq]; ring
  rw [ha1, one_mul] at ha_sq
  exact one_ne_zero (by calc (1 : K) = 2 - 1 := by ring
    _ = 0 := sub_eq_zero.mpr ha_sq.symm)

end Papers.arxiv_2302_02260
