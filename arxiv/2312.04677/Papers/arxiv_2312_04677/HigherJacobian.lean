module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wágner Badilla-Céspedes, Abel Castorena,
   Daniel Duarte, "Higher Jacobian matrix of weighted homogeneous polynomials and derivation
   algebras", arXiv:2312.04677, https://arxiv.org/abs/2312.04677. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Higher-order Jacobian matrix and weighted homogeneity

This module formalizes the multi-index sets, the higher-order Jacobian matrix `Jac_n(f)` and its
ideal of maximal minors `𝒥_n(f)`, the cusp example `x^3 - y^2`, and the weighted homogeneity of
`𝒥_n(f)` for weighted homogeneous polynomials.

## Main declarations

- `multiIdxB`, `multiIdxB1`, `multiIdxA`, `multiIdxA1`, `multiIdxC`: multi-index sets of bounded
  and exact degree.
- `card_multiIdxB`, `card_multiIdxA`, `card_multiIdxC`: binomial cardinality formulas.
- `iteratedPDeriv`, `multiFactorial`, `higherJacEntry`, `higherJacMatrix`, `higherJacSubmatrix`,
  `higherJacMinor`, `higherJacIdeal`: the higher-order Jacobian matrix and ideal of maximal minors.
- `IsWeightedHomogeneousIdeal`: weighted homogeneity of ideals in `MvPolynomial`.
- `example_cusp_higherJacMatrix`: explicit entry computation for `Jac_2(x^3 - y^2)`.
- `higherJacMinor_isWeightedHomogeneous`, `higherJacIdeal_isWeightedHomogeneous`: every maximal
  minor of `Jac_n(f)` is weighted homogeneous, and `𝒥_n(f)` is a weighted homogeneous ideal.

## Source correspondence

Corresponds to `arXiv:2312.04677`, Introduction (`theorem-main-1`) and Section 1 (`nota`, `card`,
`Jacn`, `e3-1`, `conjecture:Tjurina-graded`, `theorem:Tjurina-graded`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04677

open MvPolynomial

/-! ### Multi-index sets and cardinalities -/

/-- The set `C_n = {α ∈ ℕ^s | |α| = n}` of multi-indices of exact total degree `n`. -/
def multiIdxC (n s : ℕ) : Finset (Fin s →₀ ℕ) :=
  (Finset.univ : Finset (Fin s)).finsuppAntidiag n

/-- The set `B = {β ∈ ℕ^s | 0 ≤ |β| < n}` of multi-indices of total degree strictly less than `n`
(matching `0 ≤ |β| ≤ n - 1` for `n ≥ 1`, and empty for `n = 0`). -/
def multiIdxB (n s : ℕ) : Finset (Fin s →₀ ℕ) :=
  (Finset.range n).biUnion fun k ↦ multiIdxC k s

/-- The set `B_1 = {β ∈ ℕ^s | 1 ≤ |β| < n}`. -/
def multiIdxB1 (n s : ℕ) : Finset (Fin s →₀ ℕ) :=
  (multiIdxB n s).erase 0

/-- The set `A = {α ∈ ℕ^s | 0 ≤ |α| ≤ n}`. -/
def multiIdxA (n s : ℕ) : Finset (Fin s →₀ ℕ) :=
  multiIdxB (n + 1) s

/-- The set `A_1 = {α ∈ ℕ^s | 1 ≤ |α| ≤ n}`. -/
def multiIdxA1 (n s : ℕ) : Finset (Fin s →₀ ℕ) :=
  (multiIdxA n s).erase 0

private theorem finsupp_eq_zero_of_degree_zero {s : ℕ} {γ : Fin s →₀ ℕ}
    (hdeg : Finsupp.degree γ = 0) : γ = 0 := by
  ext i
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i ∈ γ.support
  · have hle : γ i ≤ Finsupp.degree γ := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    omega
  · exact Finsupp.notMem_support_iff.mp hi

@[simp]
theorem mem_multiIdxC {n s : ℕ} {γ : Fin s →₀ ℕ} :
    γ ∈ multiIdxC n s ↔ Finsupp.degree γ = n := by
  simp only [multiIdxC, Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  rfl

@[simp]
theorem mem_multiIdxB {n s : ℕ} {γ : Fin s →₀ ℕ} :
    γ ∈ multiIdxB n s ↔ Finsupp.degree γ < n := by
  simp only [multiIdxB, Finset.mem_biUnion, Finset.mem_range, mem_multiIdxC]
  exact ⟨fun ⟨k, hk, hdeg⟩ ↦ hdeg ▸ hk, fun h ↦ ⟨Finsupp.degree γ, h, rfl⟩⟩

@[simp]
theorem mem_multiIdxB1 {n s : ℕ} {γ : Fin s →₀ ℕ} :
    γ ∈ multiIdxB1 n s ↔ 1 ≤ Finsupp.degree γ ∧ Finsupp.degree γ < n := by
  simp only [multiIdxB1, Finset.mem_erase, mem_multiIdxB, ne_eq]
  constructor
  · rintro ⟨h0, hlt⟩
    refine ⟨?_, hlt⟩
    by_contra h
    exact h0 (finsupp_eq_zero_of_degree_zero (by omega))
  · rintro ⟨h1, hlt⟩
    refine ⟨?_, hlt⟩
    rintro rfl
    simp at h1

@[simp]
theorem mem_multiIdxA {n s : ℕ} {γ : Fin s →₀ ℕ} :
    γ ∈ multiIdxA n s ↔ Finsupp.degree γ ≤ n := by
  simp only [multiIdxA, mem_multiIdxB, Nat.lt_succ_iff]

@[simp]
theorem mem_multiIdxA1 {n s : ℕ} {γ : Fin s →₀ ℕ} :
    γ ∈ multiIdxA1 n s ↔ 1 ≤ Finsupp.degree γ ∧ Finsupp.degree γ ≤ n := by
  change γ ∈ multiIdxB1 (n + 1) s ↔ _
  rw [mem_multiIdxB1, Nat.lt_succ_iff]

theorem multiIdxB_zero (s : ℕ) : multiIdxB 0 s = ∅ := by
  simp [multiIdxB]

theorem zero_mem_multiIdxB {n s : ℕ} (hn : 1 ≤ n) : (0 : Fin s →₀ ℕ) ∈ multiIdxB n s := by
  rw [mem_multiIdxB, map_zero]
  omega

theorem multiIdxB_eq_insert_zero {n s : ℕ} (hn : 1 ≤ n) :
    multiIdxB n s = insert 0 (multiIdxB1 n s) := by
  ext γ
  simp only [multiIdxB1, Finset.mem_insert, Finset.mem_erase, ne_eq]
  by_cases h : γ = 0
  · subst h
    simp [zero_mem_multiIdxB hn]
  · simp [h]

theorem multiIdxB_succ (n s : ℕ) :
    multiIdxB (n + 1) s = multiIdxB n s ∪ multiIdxC n s := by
  ext γ
  simp only [mem_multiIdxB, Finset.mem_union, mem_multiIdxC]
  omega

theorem disjoint_multiIdxB_multiIdxC (n s : ℕ) :
    Disjoint (multiIdxB n s) (multiIdxC n s) := by
  rw [Finset.disjoint_left]
  intro γ hB hC
  rw [mem_multiIdxB] at hB
  rw [mem_multiIdxC] at hC
  omega

theorem disjoint_multiIdxB1_multiIdxC (n s : ℕ) :
    Disjoint (multiIdxB1 n s) (multiIdxC n s) :=
  (disjoint_multiIdxB_multiIdxC n s).mono_left (Finset.erase_subset 0 _)

theorem multiIdxA1_eq_union {n s : ℕ} (hn : 1 ≤ n) :
    multiIdxA1 n s = multiIdxB1 n s ∪ multiIdxC n s := by
  ext γ
  simp only [mem_multiIdxA1, Finset.mem_union, mem_multiIdxB1, mem_multiIdxC]
  omega

theorem card_multiIdxC (n s : ℕ) (hs : 1 ≤ s) :
    (multiIdxC n s).card = (n + s - 1).choose (s - 1) := by
  rw [multiIdxC, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have h1 : s + n - 1 = n + s - 1 := by omega
  rw [h1, ← Nat.choose_symm (by omega : n ≤ n + s - 1)]
  congr 1
  omega

theorem card_multiIdxB (n s : ℕ) (hn : 1 ≤ n) :
    (multiIdxB n s).card = (s + n - 1).choose s := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have : multiIdxB 1 s = {0} := by
        ext γ
        simp only [mem_multiIdxB, Finset.mem_singleton, Nat.lt_one_iff]
        exact ⟨finsupp_eq_zero_of_degree_zero, fun h ↦ by simp [h]⟩
      rw [this, Finset.card_singleton]
      simp
    | succ m =>
      rw [multiIdxB_succ, Finset.card_union_of_disjoint (disjoint_multiIdxB_multiIdxC _ _)]
      rw [ih (by omega)]
      cases s with
      | zero =>
        have hC : multiIdxC (m + 1) 0 = ∅ := by
          ext γ
          simp only [mem_multiIdxC, Finset.notMem_empty, iff_false]
          have h0 : γ = 0 := Subsingleton.elim _ _
          subst h0
          simp
        rw [hC, Finset.card_empty]
        simp
      | succ t =>
        rw [card_multiIdxC (m + 1) (t + 1) (by omega)]
        have h1 : t + 1 + (m + 1) - 1 = t + m + 1 := by omega
        have h2 : m + 1 + (t + 1) - 1 = t + m + 1 := by omega
        have h3 : t + 1 + (m + 1 + 1) - 1 = t + m + 2 := by omega
        rw [h1, h2, h3]
        simp only [Nat.add_sub_cancel]
        rw [add_comm, ← Nat.choose_succ_succ (t + m + 1) t]

theorem card_multiIdxA (n s : ℕ) :
    (multiIdxA n s).card = (s + n).choose s := by
  have h := card_multiIdxB (n + 1) s (by omega)
  have heq : s + (n + 1) - 1 = s + n := by omega
  rw [heq] at h
  exact h

theorem card_multiIdxC_eq_sub (n s : ℕ) :
    (multiIdxC n s).card = (multiIdxA n s).card - (multiIdxB n s).card := by
  have h : (multiIdxA n s).card = (multiIdxB n s).card + (multiIdxC n s).card := by
    rw [multiIdxA, multiIdxB_succ, Finset.card_union_of_disjoint (disjoint_multiIdxB_multiIdxC _ _)]
  omega

theorem card_multiIdxB1 (n s : ℕ) (hn : 1 ≤ n) :
    (multiIdxB1 n s).card = (multiIdxB n s).card - 1 := by
  rw [multiIdxB1, Finset.card_erase_of_mem (zero_mem_multiIdxB hn)]

theorem card_multiIdxA1 (n s : ℕ) :
    (multiIdxA1 n s).card = (multiIdxA n s).card - 1 := by
  change (multiIdxB1 (n + 1) s).card = (multiIdxB (n + 1) s).card - 1
  exact card_multiIdxB1 (n + 1) s (by omega)

theorem card_multiIdxB_le_card_multiIdxA1 (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (multiIdxB n s).card ≤ (multiIdxA1 n s).card := by
  rw [card_multiIdxA1, multiIdxA, multiIdxB_succ,
    Finset.card_union_of_disjoint (disjoint_multiIdxB_multiIdxC n s)]
  have hC : 1 ≤ (multiIdxC n s).card := by
    rw [card_multiIdxC n s hs]
    exact Nat.choose_pos (by omega)
  omega

/-! ### Iterated partial derivatives and higher-order Jacobian matrix -/

/-- The iterated partial derivative `∂^γ / ∂x^γ` on `MvPolynomial (Fin s) R`, defined by applying
`pderiv i` a total of `γ i` times for each coordinate `i : Fin s`. -/
noncomputable def iteratedPDeriv {s : ℕ} {R : Type*} [CommSemiring R] (γ : Fin s →₀ ℕ) :
    MvPolynomial (Fin s) R →ₗ[R] MvPolynomial (Fin s) R :=
  (List.finRange s).foldr
    (fun i acc ↦ ((MvPolynomial.pderiv (R := R) i).toLinearMap ^ (γ i)).comp acc)
    LinearMap.id

private theorem pderiv_comm_linearMap {s : ℕ} {R : Type*} [CommSemiring R] (i j : Fin s) :
    (MvPolynomial.pderiv (R := R) i).toLinearMap.comp
      (MvPolynomial.pderiv (R := R) j).toLinearMap =
    (MvPolynomial.pderiv (R := R) j).toLinearMap.comp
      (MvPolynomial.pderiv (R := R) i).toLinearMap :=
  LinearMap.ext fun f ↦ MvPolynomial.pderiv_comm i j f

private theorem pderiv_comm_pow_linearMap {s : ℕ} {R : Type*} [CommSemiring R]
    (i j : Fin s) (k : ℕ) :
    (MvPolynomial.pderiv (R := R) i).toLinearMap.comp
      ((MvPolynomial.pderiv (R := R) j).toLinearMap ^ k) =
    ((MvPolynomial.pderiv (R := R) j).toLinearMap ^ k).comp
      (MvPolynomial.pderiv (R := R) i).toLinearMap := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih,
      LinearMap.comp_assoc, pderiv_comm_linearMap, ← LinearMap.comp_assoc]

@[simp]
theorem iteratedPDeriv_zero {s : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin s) R) :
    iteratedPDeriv (0 : Fin s →₀ ℕ) f = f := by
  unfold iteratedPDeriv
  have h : ∀ l : List (Fin s),
      l.foldr (fun i acc ↦ ((MvPolynomial.pderiv (R := R) i).toLinearMap ^ 0).comp acc)
        LinearMap.id = LinearMap.id := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.foldr_cons, ih]
      simp [Module.End.one_eq_id]
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [h (List.finRange s)]
  rfl

theorem iteratedPDeriv_add_single {s : ℕ} {R : Type*} [CommSemiring R]
    (γ : Fin s →₀ ℕ) (i : Fin s) (f : MvPolynomial (Fin s) R) :
    iteratedPDeriv (γ + Finsupp.single i 1) f = MvPolynomial.pderiv i (iteratedPDeriv γ f) := by
  unfold iteratedPDeriv
  set γ' : Fin s →₀ ℕ := γ + Finsupp.single i 1 with hγ'
  suffices h : ∀ l : List (Fin s), l.Nodup → i ∈ l →
      l.foldr (fun j acc ↦ ((MvPolynomial.pderiv (R := R) j).toLinearMap ^ (γ' j)).comp acc)
        LinearMap.id =
      (MvPolynomial.pderiv (R := R) i).toLinearMap.comp
        (l.foldr (fun j acc ↦ ((MvPolynomial.pderiv (R := R) j).toLinearMap ^ (γ j)).comp acc)
          LinearMap.id) by
    exact DFunLike.congr_fun (h (List.finRange s) (List.nodup_finRange s) (List.mem_finRange i)) f
  intro l hnd hi
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases hai : a = i
    · subst hai
      have ht : ∀ j ∈ t, γ' j = γ j := by
        intro j hj
        have hja : j ≠ a := fun h ↦ hnd.1 (h ▸ hj)
        rw [hγ', Finsupp.add_apply, Finsupp.single_eq_of_ne hja, add_zero]
      have hfold :
          t.foldr (fun j acc ↦ ((MvPolynomial.pderiv (R := R) j).toLinearMap ^ (γ' j)).comp acc)
            LinearMap.id =
          t.foldr (fun j acc ↦ ((MvPolynomial.pderiv (R := R) j).toLinearMap ^ (γ j)).comp acc)
            LinearMap.id := by
        clear hnd hi ih
        induction t with
        | nil => rfl
        | cons b u ihu =>
          simp only [List.foldr_cons]
          rw [ht b (by simp), ihu (fun j hj ↦ ht j (by simp [hj]))]
      rw [hfold, hγ', Finsupp.add_apply, Finsupp.single_eq_same, pow_succ',
        Module.End.mul_eq_comp, LinearMap.comp_assoc]
    · have hi' : i ∈ t := by
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact absurd rfl hai
        · exact hmem
      rw [ih hnd.2 hi']
      have ha : γ' a = γ a := by
        rw [hγ', Finsupp.add_apply, Finsupp.single_eq_of_ne hai, add_zero]
      rw [ha, ← LinearMap.comp_assoc, ← pderiv_comm_pow_linearMap i a (γ a), LinearMap.comp_assoc]

@[simp]
theorem iteratedPDeriv_single_one {s : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin s) (f : MvPolynomial (Fin s) R) :
    iteratedPDeriv (Finsupp.single i 1) f = MvPolynomial.pderiv i f := by
  have h := iteratedPDeriv_add_single (0 : Fin s →₀ ℕ) i f
  simpa using h

theorem iteratedPDeriv_add {s : ℕ} {R : Type*} [CommSemiring R]
    (α β : Fin s →₀ ℕ) (f : MvPolynomial (Fin s) R) :
    iteratedPDeriv (α + β) f = iteratedPDeriv β (iteratedPDeriv α f) := by
  induction β using Finsupp.induction_linear generalizing α f with
  | zero => simp
  | single i k =>
    induction k with
    | zero => simp
    | succ k ihk =>
      have h1 : Finsupp.single i (k + 1) = Finsupp.single i k + Finsupp.single i 1 := by
        rw [← Finsupp.single_add]
      rw [h1, ← add_assoc, iteratedPDeriv_add_single, iteratedPDeriv_add_single, ihk]
  | add β₁ β₂ ih₁ ih₂ =>
    rw [← add_assoc, ih₂, ih₁, ih₂]

private theorem weight_single_one {s : ℕ} (w : Fin s → ℕ) (i : Fin s) :
    Finsupp.weight w (Finsupp.single i 1) = w i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]

theorem iteratedPDeriv_isWeightedHomogeneous {s : ℕ} {R : Type*} [CommSemiring R]
    {w : Fin s → ℕ} {d m : ℕ} {f : MvPolynomial (Fin s) R} {γ : Fin s →₀ ℕ}
    (hf : f.IsWeightedHomogeneous w d) (hdm : m + Finsupp.weight w γ = d) :
    (iteratedPDeriv γ f).IsWeightedHomogeneous w m := by
  induction γ using Finsupp.induction_linear generalizing d m f with
  | zero =>
    simp only [map_zero, add_zero] at hdm
    subst hdm
    simpa using hf
  | single i k =>
    induction k generalizing m with
    | zero =>
      simp only [Finsupp.single_zero, map_zero, add_zero] at hdm ⊢
      subst hdm
      simpa using hf
    | succ k ihk =>
      have hsplit : Finsupp.single i (k + 1) = Finsupp.single i k + Finsupp.single i 1 := by
        rw [← Finsupp.single_add]
      rw [hsplit, iteratedPDeriv_add_single]
      rw [hsplit, map_add, weight_single_one] at hdm
      exact (ihk (by omega)).pderiv rfl
  | add γ₁ γ₂ ih₁ ih₂ =>
    rw [iteratedPDeriv_add]
    rw [map_add] at hdm
    exact ih₂ (ih₁ hf (m := m + Finsupp.weight w γ₂) (by omega)) (by omega)

theorem iteratedPDeriv_eq_zero_of_weight_gt {s : ℕ} {R : Type*} [CommSemiring R]
    {w : Fin s → ℕ} {d : ℕ} {f : MvPolynomial (Fin s) R} {γ : Fin s →₀ ℕ}
    (hf : f.IsWeightedHomogeneous w d) (hgt : d < Finsupp.weight w γ) :
    iteratedPDeriv γ f = 0 := by
  have hpderiv_zero : ∀ {m : ℕ} {g : MvPolynomial (Fin s) R} {i : Fin s},
      g.IsWeightedHomogeneous w m → m < w i → MvPolynomial.pderiv i g = 0 := by
    intro m g i hg hlt
    ext δ
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hne : Finsupp.weight w (δ + Finsupp.single i 1) ≠ m := by
      rw [map_add, weight_single_one]
      omega
    rw [hg.coeff_eq_zero _ hne, zero_mul]
  induction γ using Finsupp.induction_linear generalizing d f with
  | zero =>
    simp at hgt
  | single i k =>
    induction k with
    | zero => simp at hgt
    | succ k ihk =>
      have hsplit : Finsupp.single i (k + 1) = Finsupp.single i k + Finsupp.single i 1 := by
        rw [← Finsupp.single_add]
      rw [hsplit, iteratedPDeriv_add_single]
      by_cases hk : d < Finsupp.weight w (Finsupp.single i k)
      · rw [ihk hk, map_zero]
      · have hle : Finsupp.weight w (Finsupp.single i k) ≤ d := Nat.le_of_not_lt hk
        have hhom := iteratedPDeriv_isWeightedHomogeneous hf
          (m := d - Finsupp.weight w (Finsupp.single i k)) (Nat.sub_add_cancel hle)
        rw [hsplit, map_add, weight_single_one] at hgt
        exact hpderiv_zero hhom (by omega)
  | add γ₁ γ₂ ih₁ ih₂ =>
    rw [iteratedPDeriv_add]
    by_cases h1 : d < Finsupp.weight w γ₁
    · rw [ih₁ hf h1, map_zero]
    · have hle : Finsupp.weight w γ₁ ≤ d := Nat.le_of_not_lt h1
      have hhom := iteratedPDeriv_isWeightedHomogeneous hf
        (m := d - Finsupp.weight w γ₁) (Nat.sub_add_cancel hle)
      rw [map_add] at hgt
      exact ih₂ hhom (by omega)

/-- The multi-index factorial `γ! = ∏ i, (γ i)!`. -/
def multiFactorial {s : ℕ} (γ : Fin s →₀ ℕ) : ℕ :=
  ∏ i : Fin s, (γ i).factorial

theorem multiFactorial_pos {s : ℕ} (γ : Fin s →₀ ℕ) : 0 < multiFactorial γ :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (γ i)

@[simp]
theorem multiFactorial_zero {s : ℕ} : multiFactorial (0 : Fin s →₀ ℕ) = 1 := by
  simp [multiFactorial]

@[simp]
theorem multiFactorial_single {s : ℕ} (i : Fin s) (k : ℕ) :
    multiFactorial (Finsupp.single i k) = k.factorial := by
  unfold multiFactorial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The `(β, α)` entry `(1 / (α - β)!) * ∂^(α - β) f / ∂x^(α - β)` of the higher-order Jacobian
matrix of `f`, defined to be `0` when `¬ (β ≤ α)`. -/
noncomputable def higherJacEntry {s : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin s) k)
    (β α : Fin s →₀ ℕ) : MvPolynomial (Fin s) k :=
  if β ≤ α then
    C ((multiFactorial (α - β) : k)⁻¹) * iteratedPDeriv (α - β) f
  else
    0

theorem higherJacEntry_def {s : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin s) k)
    (β α : Fin s →₀ ℕ) :
    higherJacEntry f β α =
      if β ≤ α then C ((multiFactorial (α - β) : k)⁻¹) * iteratedPDeriv (α - β) f else 0 := by
  rfl

theorem higherJacEntry_of_le {s : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin s) k)
    {β α : Fin s →₀ ℕ} (h : β ≤ α) :
    higherJacEntry f β α = C ((multiFactorial (α - β) : k)⁻¹) * iteratedPDeriv (α - β) f := by
  simp [higherJacEntry, h]

theorem higherJacEntry_of_not_le {s : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin s) k)
    {β α : Fin s →₀ ℕ} (h : ¬ β ≤ α) :
    higherJacEntry f β α = 0 := by
  simp [higherJacEntry, h]

theorem higherJacEntry_self {s : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin s) k)
    (β : Fin s →₀ ℕ) :
    higherJacEntry f β β = f := by
  simp [higherJacEntry]

theorem higherJacEntry_add_single {s : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin s) k)
    (β : Fin s →₀ ℕ) (i : Fin s) :
    higherJacEntry f β (β + Finsupp.single i 1) = MvPolynomial.pderiv i f := by
  have hle : β ≤ β + Finsupp.single i 1 := le_self_add
  rw [higherJacEntry_of_le f hle, add_tsub_cancel_left, multiFactorial_single]
  simp

theorem higherJacEntry_isWeightedHomogeneous {s : ℕ} {k : Type*} [Field k]
    {w : Fin s → ℕ} {d m : ℕ} {f : MvPolynomial (Fin s) k} {β α : Fin s →₀ ℕ}
    (hf : f.IsWeightedHomogeneous w d) (hβ : β ≤ α)
    (hdm : m + Finsupp.weight w (α - β) = d) :
    (higherJacEntry f β α).IsWeightedHomogeneous w m := by
  rw [higherJacEntry_of_le f hβ]
  exact (iteratedPDeriv_isWeightedHomogeneous hf hdm).C_mul _

theorem higherJacEntry_eq_zero_of_weight_gt {s : ℕ} {k : Type*} [Field k]
    {w : Fin s → ℕ} {d : ℕ} {f : MvPolynomial (Fin s) k} {β α : Fin s →₀ ℕ}
    (hf : f.IsWeightedHomogeneous w d) (hgt : d < Finsupp.weight w (α - β)) :
    higherJacEntry f β α = 0 := by
  by_cases hle : β ≤ α
  · rw [higherJacEntry_of_le f hle, iteratedPDeriv_eq_zero_of_weight_gt hf hgt, mul_zero]
  · exact higherJacEntry_of_not_le f hle

/-- The higher-order Jacobian matrix `Jac_n(f)` of order `n`, with rows indexed by `B` and columns
indexed by `A_1`. -/
noncomputable def higherJacMatrix {s : ℕ} {k : Type*} [Field k] (n : ℕ)
    (f : MvPolynomial (Fin s) k) :
    Matrix (multiIdxB n s) (multiIdxA1 n s) (MvPolynomial (Fin s) k) :=
  Matrix.of fun β α ↦ higherJacEntry f β.1 α.1

@[simp]
theorem higherJacMatrix_apply {s : ℕ} {k : Type*} [Field k] (n : ℕ) (f : MvPolynomial (Fin s) k)
    (β : multiIdxB n s) (α : multiIdxA1 n s) :
    higherJacMatrix n f β α = higherJacEntry f β.1 α.1 := by
  rfl

/-- The maximal square submatrix of `Jac_n(f)` determined by an injective column selection
`cols : B ↪ A_1`. -/
noncomputable def higherJacSubmatrix {s : ℕ} {k : Type*} [Field k] (n : ℕ)
    (f : MvPolynomial (Fin s) k) (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    Matrix (multiIdxB n s) (multiIdxB n s) (MvPolynomial (Fin s) k) :=
  (higherJacMatrix n f).submatrix id cols

@[simp]
theorem higherJacSubmatrix_apply {s : ℕ} {k : Type*} [Field k] (n : ℕ) (f : MvPolynomial (Fin s) k)
    (cols : multiIdxB n s ↪ multiIdxA1 n s) (β₁ β₂ : multiIdxB n s) :
    higherJacSubmatrix n f cols β₁ β₂ = higherJacEntry f β₁.1 (cols β₂).1 := by
  rfl

/-- The maximal minor of `Jac_n(f)` associated with an injective column selection `cols`. -/
noncomputable def higherJacMinor {s : ℕ} {k : Type*} [Field k] (n : ℕ) (f : MvPolynomial (Fin s) k)
    (cols : multiIdxB n s ↪ multiIdxA1 n s) : MvPolynomial (Fin s) k :=
  (higherJacSubmatrix n f cols).det

theorem higherJacMinor_def {s : ℕ} {k : Type*} [Field k] (n : ℕ) (f : MvPolynomial (Fin s) k)
    (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    higherJacMinor n f cols = (higherJacSubmatrix n f cols).det := by
  rfl

/-- The ideal `𝒥_n(f)` generated by all maximal minors of `Jac_n(f)`. -/
noncomputable def higherJacIdeal {s : ℕ} {k : Type*} [Field k] (n : ℕ)
    (f : MvPolynomial (Fin s) k) : Ideal (MvPolynomial (Fin s) k) :=
  Ideal.span (Set.range (higherJacMinor n f))

theorem higherJacIdeal_def {s : ℕ} {k : Type*} [Field k] (n : ℕ) (f : MvPolynomial (Fin s) k) :
    higherJacIdeal n f = Ideal.span (Set.range (higherJacMinor n f)) := by
  rfl

theorem higherJacMinor_mem_higherJacIdeal {s : ℕ} {k : Type*} [Field k] (n : ℕ)
    (f : MvPolynomial (Fin s) k) (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    higherJacMinor n f cols ∈ higherJacIdeal n f :=
  Ideal.subset_span ⟨cols, rfl⟩

/-- An ideal `I` of `MvPolynomial σ R` is weighted homogeneous with respect to weight `w` if it is
homogeneous for the weighted grading `MvPolynomial.weightedGradedAlgebra R w`. -/
def IsWeightedHomogeneousIdeal {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ R)) : Prop :=
  let _ := MvPolynomial.weightedGradedAlgebra R w
  I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule R w)

theorem isWeightedHomogeneousIdeal_iff {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {I : Ideal (MvPolynomial σ R)} :
    IsWeightedHomogeneousIdeal w I ↔
      ∀ p ∈ I, ∀ m : ℕ, MvPolynomial.weightedHomogeneousComponent w m p ∈ I := by
  let _ := MvPolynomial.weightedGradedAlgebra R w
  constructor
  · intro hI p hp m
    exact MvPolynomial.weightedHomogeneousComponent_mem_of_mem R w hI hp m
  · intro hI i p hp
    change ((MvPolynomial.weightedDecomposition R w).decompose' p i : MvPolynomial σ R) ∈ I
    rw [MvPolynomial.weightedDecomposition.decompose'_apply]
    exact hI p hp i

theorem isWeightedHomogeneousIdeal_span {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {S : Set (MvPolynomial σ R)}
    (hS : ∀ g ∈ S, ∃ m : ℕ, g.IsWeightedHomogeneous w m) :
    IsWeightedHomogeneousIdeal w (Ideal.span S) := by
  let _ := MvPolynomial.weightedGradedAlgebra R w
  apply Ideal.homogeneous_span
  intro g hg
  rcases hS g hg with ⟨m, hm⟩
  exact ⟨m, hm⟩

theorem isWeightedHomogeneousIdeal_sup {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {I J : Ideal (MvPolynomial σ R)}
    (hI : IsWeightedHomogeneousIdeal w I) (hJ : IsWeightedHomogeneousIdeal w J) :
    IsWeightedHomogeneousIdeal w (I ⊔ J) := by
  let _ := MvPolynomial.weightedGradedAlgebra R w
  exact Ideal.IsHomogeneous.sup hI hJ

theorem isWeightedHomogeneousIdeal_span_singleton {σ R : Type*} [CommSemiring R]
    {w : σ → ℕ} {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d) :
    IsWeightedHomogeneousIdeal w (Ideal.span {f}) :=
  isWeightedHomogeneousIdeal_span fun _ hg ↦ ⟨d, (Set.mem_singleton_iff.mp hg) ▸ hf⟩

/-! ### Example 1.5: `Jac_2(x^3 - y^2)` -/

/-- The multi-index `(a, b)` in `Fin 2 →₀ ℕ`. -/
noncomputable def pairIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
theorem pairIdx_zero_apply (a b : ℕ) : pairIdx a b 0 = a := by
  simp [pairIdx]

@[simp]
theorem pairIdx_one_apply (a b : ℕ) : pairIdx a b 1 = b := by
  simp [pairIdx]

@[simp]
theorem degree_pairIdx (a b : ℕ) : Finsupp.degree (pairIdx a b) = a + b := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_two]
  simp

@[simp]
theorem weight_pairIdx (w : Fin 2 → ℕ) (a b : ℕ) :
    Finsupp.weight w (pairIdx a b) = a * w 0 + b * w 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp

theorem pairIdx_ext {γ : Fin 2 →₀ ℕ} : γ = pairIdx (γ 0) (γ 1) := by
  ext i
  fin_cases i <;> simp

/-- Example 1.5 (`e3-1`): Explicit entries of `Jac_2(x^3 - y^2)` with rows ordered as
`(0,0), (1,0), (0,1)` and columns ordered as `(1,0), (0,1), (2,0), (1,1), (0,2)`. -/
theorem example_cusp_higherJacMatrix :
    let f : MvPolynomial (Fin 2) ℂ := X 0 ^ 3 - X 1 ^ 2
    let rows : Fin 3 → Fin 2 →₀ ℕ := ![pairIdx 0 0, pairIdx 1 0, pairIdx 0 1]
    let cols : Fin 5 → Fin 2 →₀ ℕ :=
      ![pairIdx 1 0, pairIdx 0 1, pairIdx 2 0, pairIdx 1 1, pairIdx 0 2]
    let entry (i : Fin 3) (j : Fin 5) := higherJacEntry f (rows i) (cols j)
    (entry 0 0 = 3 * X 0 ^ 2 ∧ entry 0 1 = -2 * X 1 ∧ entry 0 2 = 3 * X 0 ∧
      entry 0 3 = 0 ∧ entry 0 4 = -1) ∧
    (entry 1 0 = f ∧ entry 1 1 = 0 ∧ entry 1 2 = 3 * X 0 ^ 2 ∧
      entry 1 3 = -2 * X 1 ∧ entry 1 4 = 0) ∧
    (entry 2 0 = 0 ∧ entry 2 1 = f ∧ entry 2 2 = 0 ∧
      entry 2 3 = 3 * X 0 ^ 2 ∧ entry 2 4 = -2 * X 1) := by
  intro f rows cols entry
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) f = 3 * X 0 ^ 2 := by
    simp [f, map_sub]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) f = -2 * X 1 := by
    simp [f, map_sub]
  have hp_ofNat : ∀ (i : Fin 2) (k : ℕ) [k.AtLeastTwo],
      MvPolynomial.pderiv i (OfNat.ofNat k : MvPolynomial (Fin 2) ℂ) = 0 := by
    intro i k _
    rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) k, MvPolynomial.pderiv_C]
  have hp00 : iteratedPDeriv (pairIdx 2 0) f = 6 * X 0 := by
    have h20 : pairIdx 2 0 = Finsupp.single 0 1 + Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp
    rw [h20, iteratedPDeriv_add_single, iteratedPDeriv_single_one, hp0]
    simp [hp_ofNat]
    ring
  have hp11 : iteratedPDeriv (pairIdx 1 1) f = 0 := by
    have h11 : pairIdx 1 1 = Finsupp.single 0 1 + Finsupp.single 1 1 := rfl
    rw [h11, iteratedPDeriv_add_single, iteratedPDeriv_single_one, hp0]
    simp [hp_ofNat]
  have hp02 : iteratedPDeriv (pairIdx 0 2) f = -2 := by
    have h02 : pairIdx 0 2 = Finsupp.single 1 1 + Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [h02, iteratedPDeriv_add_single, iteratedPDeriv_single_one, hp1]
    simp [hp_ofNat]
  have hsub : ∀ a b c d : ℕ, pairIdx a b - pairIdx c d = pairIdx (a - c) (b - d) := by
    intro a b c d; ext i; fin_cases i <;> simp
  have hle_iff : ∀ a b c d : ℕ, pairIdx a b ≤ pairIdx c d ↔ a ≤ c ∧ b ≤ d := by
    intro a b c d
    simp only [Finsupp.le_def]
    constructor
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h1, h2⟩ i; fin_cases i <;> simpa
  have hmf : ∀ a b : ℕ, multiFactorial (pairIdx a b) = a.factorial * b.factorial := by
    intro a b; simp [multiFactorial, Fin.prod_univ_two]
  have he_le : ∀ {a b c d : ℕ}, a ≤ c → b ≤ d →
      higherJacEntry f (pairIdx a b) (pairIdx c d) =
        C (((c - a).factorial * (d - b).factorial : ℂ)⁻¹) *
          iteratedPDeriv (pairIdx (c - a) (d - b)) f := by
    intro a b c d hac hbd
    rw [higherJacEntry_of_le f ((hle_iff a b c d).mpr ⟨hac, hbd⟩), hsub, hmf, Nat.cast_mul]
  have he_not : ∀ {a b c d : ℕ}, ¬ (a ≤ c ∧ b ≤ d) →
      higherJacEntry f (pairIdx a b) (pairIdx c d) = 0 := by
    intro a b c d h
    exact higherJacEntry_of_not_le f (mt (hle_iff a b c d).mp h)
  have h10 : pairIdx 1 0 = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp
  have h01 : pairIdx 0 1 = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp
  have h00 : pairIdx 0 0 = 0 := by ext i; fin_cases i <;> simp
  have hC2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * (6 * X 0) = 3 * X 0 := by
    have h6 : (6 : MvPolynomial (Fin 2) ℂ) = C 6 := (map_ofNat C 6).symm
    have h3 : (3 : MvPolynomial (Fin 2) ℂ) = C 3 := (map_ofNat C 3).symm
    rw [h6, h3, ← mul_assoc, ← map_mul]
    norm_num
  have hC2' : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
    have h2 : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := (map_ofNat C 2).symm
    rw [h2, ← map_mul]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · change higherJacEntry f (pairIdx 0 0) (pairIdx 1 0) = _
    rw [he_le (by omega) (by omega)]; norm_num [h10, hp0]
  · change higherJacEntry f (pairIdx 0 0) (pairIdx 0 1) = _
    rw [he_le (by omega) (by omega)]; norm_num [h01, hp1]
  · change higherJacEntry f (pairIdx 0 0) (pairIdx 2 0) = _
    rw [he_le (by omega) (by omega)]; norm_num [hp00]; exact hC2
  · change higherJacEntry f (pairIdx 0 0) (pairIdx 1 1) = _
    rw [he_le (by omega) (by omega)]; norm_num [hp11]
  · change higherJacEntry f (pairIdx 0 0) (pairIdx 0 2) = _
    rw [he_le (by omega) (by omega)]; norm_num [hp02]; exact hC2'
  · change higherJacEntry f (pairIdx 1 0) (pairIdx 1 0) = _
    rw [he_le (by omega) (by omega)]; norm_num [h00]
  · change higherJacEntry f (pairIdx 1 0) (pairIdx 0 1) = _
    exact he_not (by omega)
  · change higherJacEntry f (pairIdx 1 0) (pairIdx 2 0) = _
    rw [he_le (by omega) (by omega)]; norm_num [h10, hp0]
  · change higherJacEntry f (pairIdx 1 0) (pairIdx 1 1) = _
    rw [he_le (by omega) (by omega)]; norm_num [h01, hp1]
  · change higherJacEntry f (pairIdx 1 0) (pairIdx 0 2) = _
    exact he_not (by omega)
  · change higherJacEntry f (pairIdx 0 1) (pairIdx 1 0) = _
    exact he_not (by omega)
  · change higherJacEntry f (pairIdx 0 1) (pairIdx 0 1) = _
    rw [he_le (by omega) (by omega)]; norm_num [h00]
  · change higherJacEntry f (pairIdx 0 1) (pairIdx 2 0) = _
    exact he_not (by omega)
  · change higherJacEntry f (pairIdx 0 1) (pairIdx 1 1) = _
    rw [he_le (by omega) (by omega)]; norm_num [h10, hp0]
  · change higherJacEntry f (pairIdx 0 1) (pairIdx 0 2) = _
    rw [he_le (by omega) (by omega)]; norm_num [h01, hp1]

/-! ### Theorem 1.7 and Theorem A: Weighted homogeneity of `𝒥_n(f)` -/

/-- The weight defect `c = ∑_{α ∈ 𝔄} (α · w) - ∑_{β ∈ B} (β · w)` (as an integer) associated to a
column subset `𝔄` of `A_1`. -/
noncomputable def minorWeightDefect {s : ℕ} (w : Fin s → ℕ) (n : ℕ)
    (𝔄 : Finset (Fin s →₀ ℕ)) : ℤ :=
  ∑ α ∈ 𝔄, (Finsupp.weight w α : ℤ) - ∑ β ∈ multiIdxB n s, (Finsupp.weight w β : ℤ)

theorem minorWeightDefect_def {s : ℕ} (w : Fin s → ℕ) (n : ℕ) (𝔄 : Finset (Fin s →₀ ℕ)) :
    minorWeightDefect w n 𝔄 =
      ∑ α ∈ 𝔄, (Finsupp.weight w α : ℤ) - ∑ β ∈ multiIdxB n s, (Finsupp.weight w β : ℤ) := by
  rfl

/-- The set of column multi-indices selected by `cols : multiIdxB n s ↪ multiIdxA1 n s`. -/
def colImage {s : ℕ} {n : ℕ} (cols : multiIdxB n s ↪ multiIdxA1 n s) : Finset (Fin s →₀ ℕ) :=
  Finset.univ.image fun β ↦ (cols β).1

theorem colImage_subset {s n : ℕ} (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    colImage cols ⊆ multiIdxA1 n s := by
  intro α hα
  rcases Finset.mem_image.mp hα with ⟨β, _, rfl⟩
  exact (cols β).2

theorem card_colImage {s n : ℕ} (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    (colImage cols).card = (multiIdxB n s).card := by
  rw [colImage, Finset.card_image_of_injective]
  · simp
  · intro β₁ β₂ h
    exact cols.injective (Subtype.ext h)

theorem sum_colImage {s n : ℕ} {M : Type*} [AddCommMonoid M]
    (cols : multiIdxB n s ↪ multiIdxA1 n s) (g : (Fin s →₀ ℕ) → M) :
    ∑ α ∈ colImage cols, g α = ∑ β : multiIdxB n s, g (cols β).1 := by
  rw [colImage, Finset.sum_image]
  intro β₁ _ β₂ _ h
  exact cols.injective (Subtype.ext h)

/-- Every maximal minor of `Jac_n(f)` for a weighted homogeneous polynomial `f` of weight `w` and
degree `d` is weighted homogeneous. Moreover, whenever the minor is nonzero, its weight defect `c`
satisfies `0 ≤ c ≤ d * M` and its weighted degree is `d * M - c`. -/
theorem higherJacMinor_isWeightedHomogeneous {s : ℕ} {k : Type*} [Field k]
    {w : Fin s → ℕ} {d : ℕ} {f : MvPolynomial (Fin s) k} (hf : f.IsWeightedHomogeneous w d)
    (n : ℕ) (cols : multiIdxB n s ↪ multiIdxA1 n s) :
    (∃ m : ℕ, (higherJacMinor n f cols).IsWeightedHomogeneous w m) ∧
      (higherJacMinor n f cols ≠ 0 →
        0 ≤ minorWeightDefect w n (colImage cols) ∧
        minorWeightDefect w n (colImage cols) ≤ (d : ℤ) * (multiIdxB n s).card ∧
        (higherJacMinor n f cols).IsWeightedHomogeneous w
          (((d : ℤ) * (multiIdxB n s).card - minorWeightDefect w n (colImage cols)).toNat)) := by
  classical
  set c : ℤ := minorWeightDefect w n (colImage cols) with hc_def
  set M : ℕ := (multiIdxB n s).card
  have hsum_perm : ∀ σ : Equiv.Perm (multiIdxB n s),
      (∀ β : multiIdxB n s, β.1 ≤ (cols (σ β)).1) →
      (∑ β : multiIdxB n s, (Finsupp.weight w ((cols (σ β)).1 - β.1) : ℤ)) = c := by
    intro σ hle
    have hterm : ∀ β : multiIdxB n s,
        (Finsupp.weight w ((cols (σ β)).1 - β.1) : ℤ) =
          (Finsupp.weight w (cols (σ β)).1 : ℤ) - (Finsupp.weight w β.1 : ℤ) := by
      intro β
      have hadd : (cols (σ β)).1 - β.1 + β.1 = (cols (σ β)).1 := tsub_add_cancel_of_le (hle β)
      have hw := congrArg (fun γ ↦ (Finsupp.weight w γ : ℤ)) hadd
      rw [map_add, Nat.cast_add] at hw
      omega
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hperm : ∑ β : multiIdxB n s, (Finsupp.weight w (cols (σ β)).1 : ℤ) =
        ∑ β : multiIdxB n s, (Finsupp.weight w (cols β).1 : ℤ) :=
      Equiv.sum_comp σ (fun β ↦ (Finsupp.weight w (cols β).1 : ℤ))
    rw [hperm, ← sum_colImage cols (fun α ↦ (Finsupp.weight w α : ℤ))]
    have hB : ∑ β : multiIdxB n s, (Finsupp.weight w β.1 : ℤ) =
        ∑ β ∈ multiIdxB n s, (Finsupp.weight w β : ℤ) :=
      Finset.sum_coe_sort (multiIdxB n s) (fun β ↦ (Finsupp.weight w β : ℤ))
    rw [hB, hc_def, minorWeightDefect_def]
  have hdet_eq : higherJacMinor n f cols =
      ∑ σ : Equiv.Perm (multiIdxB n s),
        Equiv.Perm.sign σ • ∏ β : multiIdxB n s, higherJacEntry f β.1 (cols (σ β)).1 := by
    rw [higherJacMinor_def, ← Matrix.det_transpose, Matrix.det_apply]
    rfl
  by_cases hzero : higherJacMinor n f cols = 0
  · refine ⟨⟨0, hzero ▸ MvPolynomial.isWeightedHomogeneous_zero k w 0⟩, fun h ↦ absurd hzero h⟩
  · have hex : ∃ σ : Equiv.Perm (multiIdxB n s),
        ∏ β : multiIdxB n s, higherJacEntry f β.1 (cols (σ β)).1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hzero
      rw [hdet_eq]
      exact Finset.sum_eq_zero fun σ _ ↦ by rw [hall σ, smul_zero]
    rcases hex with ⟨σ₀, hσ₀⟩
    have hσ₀_ne : ∀ β : multiIdxB n s, higherJacEntry f β.1 (cols (σ₀ β)).1 ≠ 0 := by
      intro β hβ
      exact hσ₀ (Finset.prod_eq_zero (Finset.mem_univ β) hβ)
    have hσ₀_le : ∀ β : multiIdxB n s, β.1 ≤ (cols (σ₀ β)).1 := by
      intro β
      by_contra hnot
      exact hσ₀_ne β (higherJacEntry_of_not_le f hnot)
    have hσ₀_wt : ∀ β : multiIdxB n s, Finsupp.weight w ((cols (σ₀ β)).1 - β.1) ≤ d := by
      intro β
      by_contra hnot
      exact hσ₀_ne β (higherJacEntry_eq_zero_of_weight_gt hf (Nat.lt_of_not_ge hnot))
    have hc_nonneg : 0 ≤ c := by
      rw [← hsum_perm σ₀ hσ₀_le]
      exact Finset.sum_nonneg fun β _ ↦ Nat.cast_nonneg _
    have hc_le : c ≤ (d : ℤ) * M := by
      rw [← hsum_perm σ₀ hσ₀_le]
      calc ∑ β : multiIdxB n s, (Finsupp.weight w ((cols (σ₀ β)).1 - β.1) : ℤ)
          ≤ ∑ _β : multiIdxB n s, (d : ℤ) :=
            Finset.sum_le_sum fun β _ ↦ Nat.cast_le.mpr (hσ₀_wt β)
        _ = (d : ℤ) * M := by
            simp [M, mul_comm]
    set deg : ℕ := ((d : ℤ) * M - c).toNat
    have hhom : (higherJacMinor n f cols).IsWeightedHomogeneous w deg := by
      rw [hdet_eq]
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro σ _
      by_cases hprod : ∏ β : multiIdxB n s, higherJacEntry f β.1 (cols (σ β)).1 = 0
      · rw [hprod, smul_zero]
        exact MvPolynomial.isWeightedHomogeneous_zero k w deg
      · have hne : ∀ β : multiIdxB n s, higherJacEntry f β.1 (cols (σ β)).1 ≠ 0 := fun β hβ ↦
          hprod (Finset.prod_eq_zero (Finset.mem_univ β) hβ)
        have hle : ∀ β : multiIdxB n s, β.1 ≤ (cols (σ β)).1 := fun β ↦ by
          by_contra hnot; exact hne β (higherJacEntry_of_not_le f hnot)
        have hwt : ∀ β : multiIdxB n s,
            Finsupp.weight w ((cols (σ β)).1 - β.1) ≤ d := fun β ↦ by
          by_contra hnot
          exact hne β (higherJacEntry_eq_zero_of_weight_gt hf (Nat.lt_of_not_ge hnot))
        have hterm_hom :
            (∏ β : multiIdxB n s, higherJacEntry f β.1 (cols (σ β)).1).IsWeightedHomogeneous w
              (∑ β : multiIdxB n s, (d - Finsupp.weight w ((cols (σ β)).1 - β.1))) :=
          MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ fun β _ ↦
            higherJacEntry_isWeightedHomogeneous hf (hle β) (Nat.sub_add_cancel (hwt β))
        have hdeg_eq :
            (∑ β : multiIdxB n s, (d - Finsupp.weight w ((cols (σ β)).1 - β.1))) = deg := by
          have hsum_nat :
              ((∑ β : multiIdxB n s, (d - Finsupp.weight w ((cols (σ β)).1 - β.1)) : ℕ) : ℤ) =
                (d : ℤ) * M - c := by
            rw [Nat.cast_sum]
            have hsub : ∀ β : multiIdxB n s,
                ((d - Finsupp.weight w ((cols (σ β)).1 - β.1) : ℕ) : ℤ) =
                  (d : ℤ) - (Finsupp.weight w ((cols (σ β)).1 - β.1) : ℤ) := fun β ↦
              Nat.cast_sub (hwt β)
            simp_rw [hsub, Finset.sum_sub_distrib, hsum_perm σ hle]
            simp [M, mul_comm]
          have hnonneg : 0 ≤ (d : ℤ) * M - c := sub_nonneg.mpr hc_le
          omega
        rw [hdeg_eq] at hterm_hom
        rw [Units.smul_def, zsmul_eq_mul]
        have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin s) k) =
            C (((Equiv.Perm.sign σ : ℤ) : k)) := by
          simp
        rw [hsign]
        exact hterm_hom.C_mul _
    exact ⟨⟨deg, hhom⟩, fun _ ↦ ⟨hc_nonneg, hc_le, hhom⟩⟩

/-- Theorem A (`theorem-main-1`) and Theorem 1.7 (`theorem:Tjurina-graded`):
For every weighted homogeneous polynomial `f ∈ ℂ[x_1, ..., x_s]` of weight `w ∈ ℕ^s` and degree `d`,
the higher-order Jacobian ideal `𝒥_n(f)` is a weighted homogeneous ideal for every `n ∈ ℕ`. -/
theorem higherJacIdeal_isWeightedHomogeneous {s : ℕ} {w : Fin s → ℕ} {d : ℕ}
    {f : MvPolynomial (Fin s) ℂ} (hf : f.IsWeightedHomogeneous w d) (n : ℕ) :
    IsWeightedHomogeneousIdeal w (higherJacIdeal n f) := by
  rw [higherJacIdeal_def]
  apply isWeightedHomogeneousIdeal_span
  rintro _ ⟨cols, rfl⟩
  exact (higherJacMinor_isWeightedHomogeneous hf n cols).1

end Papers.arxiv_2312_04677
