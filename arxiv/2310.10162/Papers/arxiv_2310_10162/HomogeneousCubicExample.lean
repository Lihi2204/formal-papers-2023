module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.HomogeneousCubic
public import Papers.arxiv_2310_10162.VectorExamples

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Homogeneous Cubic Bent 4-Concatenation in $\mathcal{B}_{10}$: Example 4

This module formalizes Example 4 from Section 5 of Polujan, Pasalic, Kudin, and Zhang,
*Bent functions satisfying the dual bent condition and permutations with the $(\mathcal{A}_m)$
property* (`arXiv:2310.10162v1`), inside `namespace Papers.«arxiv-2310.10162»` under standard Lean
axioms:

- **Explicit polynomials and conjugating matrix**: `ex52F1` (homogeneous cubic bent function in
  $\mathcal{B}_8$, 28 monomials), `ex52Q2` (9 quadratic monomials), `ex52Q3` (12 quadratic
  monomials), `ex52S` ($z_1 + z_4 + z_6 + z_8$), `ex52MatrixA`, and `ex52MatrixAInv`.
- **Homogeneous cubic bentness and EA-non-membership in $\mathcal{M}^{\#}$**:
  `example52_homogeneous_cubic_bent` (via Proposition 5 /
  `isHomogeneous_cubic_and_isBentZMod2_concat4_iff`) and `example52_not_mem_mmCompletedClass` (via
  extended-affine equivalence to Example 1).

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`),
Section 5, Example 4.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction
open scoped BigOperators

section Example52

/-- Homogeneous cubic bent function $f_1 \in \mathcal{B}_8$ with 28 cubic monomials. -/
def ex52F1 (z : Fin 8 → ZMod 2) : ZMod 2 :=
  z 0 * z 1 * z 4 + z 0 * z 1 * z 7 + z 0 * z 2 * z 3 + z 0 * z 2 * z 4 +
  z 0 * z 2 * z 5 + z 0 * z 2 * z 6 + z 0 * z 3 * z 4 + z 0 * z 3 * z 6 +
  z 0 * z 3 * z 7 + z 0 * z 4 * z 7 + z 0 * z 5 * z 7 + z 1 * z 2 * z 3 +
  z 1 * z 2 * z 4 + z 1 * z 3 * z 4 + z 1 * z 3 * z 5 + z 1 * z 3 * z 7 +
  z 1 * z 4 * z 5 + z 1 * z 5 * z 6 + z 1 * z 5 * z 7 + z 1 * z 6 * z 7 +
  z 2 * z 3 * z 5 + z 2 * z 3 * z 7 + z 2 * z 4 * z 5 + z 2 * z 4 * z 6 +
  z 2 * z 5 * z 7 + z 3 * z 6 * z 7 + z 4 * z 5 * z 6 + z 4 * z 5 * z 7

/-- Homogeneous quadratic function $q_2 \in \mathcal{B}_8$ with 9 quadratic monomials. -/
def ex52Q2 (z : Fin 8 → ZMod 2) : ZMod 2 :=
  z 0 * z 3 + z 0 * z 4 + z 0 * z 6 + z 4 * z 6 + z 0 * z 7 + z 3 * z 7 +
  z 5 * z 6 + z 5 * z 7 + z 6 * z 7

/-- Homogeneous quadratic function $q_3 \in \mathcal{B}_8$ with 12 quadratic monomials. -/
def ex52Q3 (z : Fin 8 → ZMod 2) : ZMod 2 :=
  z 0 * z 2 + z 0 * z 3 + z 0 * z 6 + z 0 * z 7 + z 1 * z 2 + z 1 * z 7 +
  z 2 * z 4 + z 2 * z 7 + z 3 * z 6 + z 4 * z 5 + z 5 * z 6 + z 6 * z 7

/-- Linear shift function $s(z) = z_1 + z_4 + z_6 + z_8 \in \mathcal{B}_8$. -/
def ex52S (z : Fin 8 → ZMod 2) : ZMod 2 := z 0 + z 3 + z 5 + z 7

/-- Non-degenerate $8 \times 8$ binary matrix $A$ conjugating $(f_1, f_2, f_3, f_4)$ to
Example 1. -/
def ex52MatrixA : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  ![![1, 0, 0, 1, 0, 1, 0, 1], ![0, 1, 0, 1, 0, 1, 1, 0],
    ![0, 0, 1, 1, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- Explicit inverse $A^{-1}$ of `ex52MatrixA` over $\mathbb{F}_2$. -/
def ex52MatrixAInv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  ![![1, 0, 0, 0, 1, 1, 0, 1], ![0, 1, 0, 0, 1, 1, 1, 0],
    ![0, 0, 1, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private lemma prod_list_mvX {n : ℕ} (u : List (Fin n)) (hu : u.Nodup) :
    ((u.map MvPolynomial.X).prod : MvPolynomial (Fin n) (ZMod 2)) =
      MvPolynomial.monomial (∑ i ∈ u.toFinset, Finsupp.single i 1) 1 := by
  induction u with
  | nil => simp [MvPolynomial.monomial_zero']
  | cons a t ih =>
    rcases List.nodup_cons.mp hu with ⟨ha, ht⟩
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih ht, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_nat_ex {n : ℕ} (U : Finset (Fin n)) (j : Fin n) :
    (∑ i ∈ U, Finsupp.single i (1 : ℕ)) j = if j ∈ U then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]; by_cases hja : j = a <;> simp [hja, ha]

private lemma ex52_isHomogeneous_of_lists {n d : ℕ} (L : List (List (Fin n)))
    (hL_ne : L ≠ []) (hL_nd : L.Nodup) (hL_len : ∀ u ∈ L, u.length = d)
    (hL_lt : ∀ u ∈ L, u.Pairwise (· < ·)) (f : (Fin n → ZMod 2) → ZMod 2)
    (hf : ∀ z : Fin n → ZMod 2, f z = (L.map fun u ↦ (u.map z).prod).sum) :
    IsHomogeneousOfDegree d f := by
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    (L.map fun u : List (Fin n) ↦ (u.map MvPolynomial.X).prod).sum
  have hP_ml : IsMultilinearPoly P := by
    have aux : ∀ K : List (List (Fin n)), (∀ u ∈ K, u.Pairwise (· < ·)) →
        IsMultilinearPoly (K.map fun u : List (Fin n) ↦ (u.map MvPolynomial.X).prod).sum :=
      fun K hK ↦ by induction K with
        | nil => intro m hm; simp at hm
        | cons u K ih =>
          intro m hm j; rw [List.map_cons, List.sum_cons] at hm
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm2
          · have hu := hK u List.mem_cons_self
            rw [prod_list_mvX u (hu.imp fun h ↦ h.ne)] at hm1
            have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm1)
            subst hmeq; rw [sum_single_nat_ex u.toFinset j]; split_ifs <;> omega
          · exact ih (fun v hv ↦ hK v (List.mem_cons_of_mem u hv)) m hm2 j
    exact aux L hL_lt
  have heval_sum : ∀ (K : List (List (Fin n))) (z : Fin n → ZMod 2),
      MvPolynomial.eval z (K.map fun u : List (Fin n) ↦ (u.map MvPolynomial.X).prod).sum =
        (K.map fun u ↦ (u.map z).prod).sum := fun K z ↦ by
    have hu : ∀ u : List (Fin n),
        MvPolynomial.eval z (u.map MvPolynomial.X).prod = (u.map z).prod := fun u ↦ by
      induction u <;> simp [*]
    induction K with
    | nil => simp
    | cons u t ih => simp [List.map_cons, List.sum_cons, map_add, hu, ih]
  have hP_eq : anfPoly f = P :=
    eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly f) hP_ml
      fun z ↦ by rw [eval_anfPoly, hf z, heval_sum]
  have hfin_eq : ∀ {u v : List (Fin n)}, u.Pairwise (· < ·) → v.Pairwise (· < ·) →
      u.toFinset = v.toFinset → u = v := fun hu hv h ↦
    ((List.perm_ext_iff_of_nodup (hu.imp fun h ↦ h.ne) (hv.imp fun h ↦ h.ne)).mpr fun x ↦ by
      simpa only [← List.mem_toFinset] using Finset.ext_iff.mp h x).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ absurd h2 (lt_asymm h1)) hu hv
  have hcoeff_add : ∀ (p q : MvPolynomial (Fin n) (ZMod 2)) (m : Fin n →₀ ℕ),
      (p + q).coeff m = p.coeff m + q.coeff m := fun p q m ↦ by
    have h : p + q = ∑ b : Bool, cond b p q := by rw [Fintype.sum_bool]; rfl
    rw [h, MvPolynomial.coeff_sum, Fintype.sum_bool]; rfl
  have hcoeff_list : ∀ (K : List (List (Fin n))) (S : Finset (Fin n)),
      K.Nodup → (∀ u ∈ K, u.Pairwise (· < ·)) →
      ((K.map fun u : List (Fin n) ↦ (u.map MvPolynomial.X).prod).sum :
          MvPolynomial (Fin n) (ZMod 2)).coeff (∑ i ∈ S, Finsupp.single i 1) =
        if ∃ u ∈ K, u.toFinset = S then 1 else 0 := fun K S hKnd hKlt ↦ by
    induction K with
    | nil => simp
    | cons u K ih =>
      rcases List.nodup_cons.mp hKnd with ⟨huK, hKnd'⟩
      have hu := hKlt u List.mem_cons_self
      have hK' := fun v hv ↦ hKlt v (List.mem_cons_of_mem u hv)
      rw [List.map_cons, List.sum_cons, hcoeff_add,
        prod_list_mvX u (hu.imp fun h ↦ h.ne), MvPolynomial.coeff_monomial, ih hKnd' hK']
      have heq_iff : (∑ i ∈ u.toFinset, Finsupp.single i (1 : ℕ) = ∑ i ∈ S, Finsupp.single i 1) ↔
          u.toFinset = S := ⟨fun h ↦ by
        ext k; have hk := DFunLike.congr_fun h k; rw [sum_single_nat_ex, sum_single_nat_ex] at hk
        split_ifs at hk <;> simp_all, fun h ↦ h ▸ rfl⟩
      by_cases huS : u.toFinset = S
      · have hnot : ¬ ∃ v ∈ K, v.toFinset = S := fun ⟨v, hvK, hvS⟩ ↦
          huK (hfin_eq hu (hK' v hvK) (huS.trans hvS.symm) ▸ hvK)
        simp [hnot, huS]
      · have h1 : (if ∑ i ∈ u.toFinset, Finsupp.single i 1 = ∑ i ∈ S, Finsupp.single i 1
            then (1 : ZMod 2) else 0) = 0 := by simp [heq_iff.not.mpr huS]
        rw [h1, zero_add]; simp [List.mem_cons, huS]
  have hcoeff : ∀ S : Finset (Fin n),
      anfCoeff f S = if ∃ u ∈ L, u.toFinset = S then 1 else 0 := fun S ↦ by
    rw [← coeff_anfPoly, hP_eq]; dsimp only [P]; exact hcoeff_list L S hL_nd hL_lt
  rw [isHomogeneousOfDegree_iff]
  rcases List.exists_mem_of_ne_nil L hL_ne with ⟨u, huL⟩
  refine ⟨⟨u.toFinset, ?_, ?_⟩, fun S hSne ↦ ?_⟩
  · rw [List.toFinset_card_of_nodup ((hL_lt u huL).imp fun h ↦ h.ne), hL_len u huL]
  · rw [hcoeff u.toFinset]; simp [show ∃ v ∈ L, v.toFinset = u.toFinset from ⟨u, huL, rfl⟩]
  · rw [hcoeff S] at hSne
    by_cases hex : ∃ v ∈ L, v.toFinset = S
    · rcases hex with ⟨v, hvL, rfl⟩
      rw [List.toFinset_card_of_nodup ((hL_lt v hvL).imp fun h ↦ h.ne), hL_len v hvL]
    · simp [hex] at hSne

private lemma bentDualZMod2_comp_linearEquiv {m : ℕ}
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} (hf : IsBentZMod2 f)
    (L : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
    (Lstar : (Fin (2 * m) → ZMod 2) → (Fin (2 * m) → ZMod 2))
    (hadj : ∀ u z : Fin (2 * m) → ZMod 2, dotProduct u (L.symm z) = dotProduct (Lstar u) z)
    (u : Fin (2 * m) → ZMod 2) :
    bentDualZMod2 (fun z ↦ f (L z)) u = bentDualZMod2 f (Lstar u) := by
  have hEA : IsEAEquivalent f (fun z ↦ f (L z)) := ⟨L, 0, 0, 0, fun _ ↦ by simp⟩
  have hcomp_bent : IsBentZMod2 (fun z ↦ f (L z)) := hEA.isBentZMod2_iff.mp hf
  have hW : walshHadamardInt (fun z ↦ f (L z)) u = walshHadamardInt f (Lstar u) := by
    rw [walshHadamardInt_def, walshHadamardInt_def, ← Equiv.sum_comp L.symm.toEquiv]
    exact Finset.sum_congr rfl fun z _ ↦ by
      simp only [LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply, hadj u z]
  have h1 := walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hcomp_bent u
  have h2 := walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf (Lstar u)
  rw [hW, h2] at h1
  exact zmod2SignInt_injective (mul_left_cancel₀ (pow_ne_zero m (by decide : (2 : ℤ) ≠ 0)) h1.symm)

private lemma ex52_vecMul_A (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ZMod 2) :
    Matrix.vecMul ![x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃] ex52MatrixA =
      ![x₀, x₁, x₂, x₀ + x₁ + x₂ + y₀, x₃, x₀ + x₁ + x₃ + y₁,
        x₁ + x₂ + x₃ + y₂, x₀ + x₂ + x₃ + y₃] := by
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_eight, ex52MatrixA]

private lemma ex52_conj_coords (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ZMod 2) :
    let x : Fin 4 → ZMod 2 := ![x₀, x₁, x₂, x₃]
    let y : Fin 4 → ZMod 2 := ![y₀, y₁, y₂, y₃]
    let w : Fin 8 → ZMod 2 := ![x₀, x₁, x₂, x₀ + x₁ + x₂ + y₀, x₃,
      x₀ + x₁ + x₃ + y₁, x₁ + x₂ + x₃ + y₂, x₀ + x₂ + x₃ + y₃]
    let f₂ := ex52F1 w + ex52Q2 w
    let f₃ := ex52F1 w + ex52Q3 w
    let f₄ := ex52F1 w + f₂ + f₃ + ex52S w
    ex52F1 w = dotProduct x (ex23Pi1Fun y) + ex23H1 y ∧
    f₂ = dotProduct x (ex23Pi2Fun y) + ex23H2 y ∧
    f₃ = dotProduct x (ex23Pi3Fun y) + ex23H3 y ∧
    f₄ = dotProduct x (ex23Pi4Fun y) + ex23H4 y := by
  revert x₂ x₃ y₀ y₁ y₂ y₃
  fin_cases x₀ <;> fin_cases x₁ <;> decide

private lemma equalBlockEquiv_symm_4_eq_ex52 (v : Fin 8 → ZMod 2) :
    (equalBlockEquiv 4).symm v = (![v 0, v 1, v 2, v 3], ![v 4, v 5, v 6, v 7]) :=
  Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma ex52_conj_equations :
    let f₂ := ex52F1 + ex52Q2; let f₃ := ex52F1 + ex52Q3; let f₄ := ex52F1 + f₂ + f₃ + ex52S
    ∀ z : Fin 8 → ZMod 2,
      ex52F1 (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi1 ex23H1 z ∧
      f₂ (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi2 ex23H2 z ∧
      f₃ (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi3 ex23H3 z ∧
      f₄ (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi4 ex23H4 z := by
  dsimp only; intro z
  have hz : z = ![z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7] := by ext i; fin_cases i <;> rfl
  have hlhs : Matrix.vecMul z ex52MatrixA = ![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 4, z 3,
      z 0 + z 1 + z 3 + z 5, z 1 + z 2 + z 3 + z 6, z 0 + z 2 + z 3 + z 7] := by
    conv_lhs => rw [hz]
    exact ex52_vecMul_A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)
  have hc := ex52_conj_coords (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)
  have hsp : (equalBlockEquiv 4).symm z = (![z 0, z 1, z 2, z 3], ![z 4, z 5, z 6, z 7]) :=
    equalBlockEquiv_symm_4_eq_ex52 z
  have h1 : (⇑ex23Pi1 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi1Fun := ex23Pi1_coe
  have h2 : (⇑ex23Pi2 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi2Fun := ex23Pi2_coe
  have h3 : (⇑ex23Pi3 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi3Fun := ex23Pi3_coe
  have h4 : (⇑ex23Pi4 : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2)) = ex23Pi4Fun := ex23Pi4_coe
  dsimp only at hc; rw [hlhs]
  simp only [equalMMForm_def, evenMMForm_def, mmProdForm_def, ← equalBlockEquiv_def, hsp,
    Pi.add_apply, h1, h2, h3, h4]
  exact hc

private lemma ex52_AAinv : ex52MatrixA * ex52MatrixAInv = 1 := by decide
private lemma ex52_AinvA : ex52MatrixAInv * ex52MatrixA = 1 := by decide

/-- Example 4: the linear bijection $z \mapsto z A$ conjugates $(f_1, f_2, f_3, f_4)$ to the
Example 1 Maiorana–McFarland functions, and the 10-variable 4-concatenation
$f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$ is homogeneous cubic and bent via
`isHomogeneous_cubic_and_isBentZMod2_concat4_iff`. -/
theorem example52_homogeneous_cubic_bent :
    let f₂ := ex52F1 + ex52Q2; let f₃ := ex52F1 + ex52Q3; let f₄ := ex52F1 + f₂ + f₃ + ex52S
    (∀ z : Fin 8 → ZMod 2,
        ex52F1 (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi1 ex23H1 z ∧
        f₂ (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi2 ex23H2 z ∧
        f₃ (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi3 ex23H3 z ∧
        f₄ (Matrix.vecMul z ex52MatrixA) = equalMMForm ex23Pi4 ex23H4 z) ∧
      IsHomogeneousOfDegree 3 (concat4 ex52F1 f₂ f₃ f₄) ∧
      IsBentZMod2 (n := 2 * 5) (concat4 ex52F1 f₂ f₃ f₄) := by
  dsimp only
  let f₂ := ex52F1 + ex52Q2; let f₃ := ex52F1 + ex52Q3; let f₄ := ex52F1 + f₂ + f₃ + ex52S
  have hconj := ex52_conj_equations; refine ⟨hconj, ?_⟩
  let L : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
    { toFun := fun z ↦ Matrix.vecMul z ex52MatrixAInv
      map_add' := fun x y ↦ Matrix.add_vecMul ex52MatrixAInv x y
      map_smul' := fun c x ↦ Matrix.smul_vecMul c x ex52MatrixAInv
      invFun := fun z ↦ Matrix.vecMul z ex52MatrixA
      left_inv := fun z ↦ by dsimp only; rw [Matrix.vecMul_vecMul, ex52_AinvA, Matrix.vecMul_one]
      right_inv := fun z ↦ by dsimp only; rw [Matrix.vecMul_vecMul, ex52_AAinv, Matrix.vecMul_one] }
  have hL : ∀ z : Fin 8 → ZMod 2, Matrix.vecMul (L z) ex52MatrixA = z := fun z ↦ by
    change Matrix.vecMul (Matrix.vecMul z ex52MatrixAInv) ex52MatrixA = z
    rw [Matrix.vecMul_vecMul, ex52_AinvA, Matrix.vecMul_one]
  have hf1_eq : ex52F1 = fun z ↦ equalMMForm ex23Pi1 ex23H1 (L z) := by
    ext z; have := (hconj (L z)).1; rwa [hL] at this
  have hf2_eq : f₂ = fun z ↦ equalMMForm ex23Pi2 ex23H2 (L z) := by
    ext z; have := (hconj (L z)).2.1; rwa [hL] at this
  have hf3_eq : f₃ = fun z ↦ equalMMForm ex23Pi3 ex23H3 (L z) := by
    ext z; have := (hconj (L z)).2.2.1; rwa [hL] at this
  have hf4_eq : f₄ = fun z ↦ equalMMForm ex23Pi4 ex23H4 (L z) := by
    ext z; have := (hconj (L z)).2.2.2; rwa [hL] at this
  have hf123_eq : (ex52F1 + f₂ + f₃) =
      fun z ↦ equalMMForm ex23Pi4 (ex23H1 + ex23H2 + ex23H3) (L z) := by
    ext z
    simp only [Pi.add_apply, hf1_eq, hf2_eq, hf3_eq, equalMMForm_def, evenMMForm_def,
      mmProdForm_def, ← equalBlockEquiv_def]
    have hpi4 : ex23Pi4 ((equalBlockEquiv 4).symm (L z)).2 =
        ex23Pi1 ((equalBlockEquiv 4).symm (L z)).2 +
          ex23Pi2 ((equalBlockEquiv 4).symm (L z)).2 +
          ex23Pi3 ((equalBlockEquiv 4).symm (L z)).2 := ex23Pi4_apply _
    rw [hpi4, dotProduct_add, dotProduct_add]; ring
  have hbent_comp : ∀ (π : Equiv.Perm (Fin 4 → ZMod 2)) (h : (Fin 4 → ZMod 2) → ZMod 2),
      IsBentZMod2 (fun z ↦ equalMMForm π h (L z)) := fun π h ↦ by
    have hbent : IsBentZMod2 (equalMMForm π h) := (isBentZMod2_equalMMForm_iff π h).mpr π.bijective
    have hEA : IsEAEquivalent (equalMMForm π h) (fun z ↦ equalMMForm π h (L z)) :=
      ⟨L, 0, 0, 0, fun _ ↦ by simp⟩
    exact hEA.isBentZMod2_iff.mp hbent
  let Lstar : (Fin 8 → ZMod 2) → (Fin 8 → ZMod 2) := fun u ↦ Matrix.mulVec ex52MatrixA u
  have hadj : ∀ u z : Fin 8 → ZMod 2, dotProduct u (L.symm z) = dotProduct (Lstar u) z :=
    fun u z ↦ by
      change dotProduct u (Matrix.vecMul z ex52MatrixA) = dotProduct (Matrix.mulVec ex52MatrixA u) z
      rw [dotProduct_comm _ z, Matrix.dotProduct_mulVec, dotProduct_comm]
  have hdual_ex23 := example23_hasAm_and_bent
  have hdual : ∀ u : Fin 8 → ZMod 2,
      bentDualZMod2 (m := 4) ex52F1 u + bentDualZMod2 (m := 4) f₂ u +
        bentDualZMod2 (m := 4) f₃ u = bentDualZMod2 (m := 4) f₄ u + 1 := fun u ↦ by
    have hbd : ∀ (π : Equiv.Perm (Fin 4 → ZMod 2)) (h : (Fin 4 → ZMod 2) → ZMod 2),
        bentDualZMod2 (m := 4) (fun z ↦ equalMMForm π h (L z)) u =
          dotProduct ((equalBlockEquiv 4).symm (Lstar u)).2
            (π.symm ((equalBlockEquiv 4).symm (Lstar u)).1) +
            h (π.symm ((equalBlockEquiv 4).symm (Lstar u)).1) := fun π h ↦ by
      rw [bentDualZMod2_comp_linearEquiv (m := 4)
        ((isBentZMod2_equalMMForm_iff π h).mpr π.bijective) L Lstar hadj u]
      conv_lhs => rw [← (equalBlockEquiv 4).apply_symm_apply (Lstar u)]
      rw [bentDualZMod2_equalMMForm π.bijective h]
      have hinv : (Equiv.ofBijective ⇑π π.bijective).symm
          ((equalBlockEquiv 4).symm (Lstar u)).1 =
          π.symm ((equalBlockEquiv 4).symm (Lstar u)).1 :=
        π.injective (by simp)
      rw [hinv]
    rw [hf1_eq, hf2_eq, hf3_eq, hf4_eq, hbd, hbd, hbd, hbd]
    set a := ((equalBlockEquiv 4).symm (Lstar u)).1
    set b := ((equalBlockEquiv 4).symm (Lstar u)).2
    have h4eq : hdual_ex23.1.pi4 = ex23Pi4 :=
      Equiv.ext fun y ↦ (hdual_ex23.1.pi4_apply y).trans (ex23Pi4_apply y).symm
    have hpi_inv := hdual_ex23.1.pi4_symm_apply a; rw [h4eq] at hpi_inv
    have hdot : dotProduct b (ex23Pi1.symm a) + dotProduct b (ex23Pi2.symm a) +
        dotProduct b (ex23Pi3.symm a) = dotProduct b (ex23Pi4.symm a) := by
      rw [hpi_inv, dotProduct_add, dotProduct_add]
    have hsumh := congrArg (· + ex23H4 (ex23Pi4.symm a)) (hdual_ex23.2.1 a)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm 1] at hsumh
    calc (dotProduct b (ex23Pi1.symm a) + ex23H1 (ex23Pi1.symm a)) +
            (dotProduct b (ex23Pi2.symm a) + ex23H2 (ex23Pi2.symm a)) +
            (dotProduct b (ex23Pi3.symm a) + ex23H3 (ex23Pi3.symm a))
        = (dotProduct b (ex23Pi1.symm a) + dotProduct b (ex23Pi2.symm a) +
              dotProduct b (ex23Pi3.symm a)) +
            (ex23H1 (ex23Pi1.symm a) + ex23H2 (ex23Pi2.symm a) + ex23H3 (ex23Pi3.symm a)) := by
          ring
      _ = dotProduct b (ex23Pi4.symm a) + ex23H4 (ex23Pi4.symm a) + 1 := by rw [hdot, hsumh]; ring
  let L1 : List (List (Fin 8)) :=
    [[0,1,4],[0,1,7],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,3,4],[0,3,6],[0,3,7],[0,4,7],
     [0,5,7],[1,2,3],[1,2,4],[1,3,4],[1,3,5],[1,3,7],[1,4,5],[1,5,6],[1,5,7],[1,6,7],
     [2,3,5],[2,3,7],[2,4,5],[2,4,6],[2,5,7],[3,6,7],[4,5,6],[4,5,7]]
  let L2 : List (List (Fin 8)) :=
    [[0,3],[0,4],[0,6],[4,6],[0,7],[3,7],[5,6],[5,7],[6,7]]
  let L3 : List (List (Fin 8)) :=
    [[0,2],[0,3],[0,6],[0,7],[1,2],[1,7],[2,4],[2,7],[3,6],[4,5],[5,6],[6,7]]
  have hf1_hom : IsHomogeneousOfDegree 3 ex52F1 :=
    ex52_isHomogeneous_of_lists L1 (by decide) (by decide) (by decide) (by decide) ex52F1
      fun z ↦ by simp [L1, ex52F1]; ring
  have hq2_hom : IsWeaklyHomogeneousOfDegree 2 ex52Q2 :=
    (ex52_isHomogeneous_of_lists L2 (by decide) (by decide) (by decide) (by decide) ex52Q2
      fun z ↦ by simp [L2, ex52Q2]; ring).weakly
  have hq3_hom : IsWeaklyHomogeneousOfDegree 2 ex52Q3 :=
    (ex52_isHomogeneous_of_lists L3 (by decide) (by decide) (by decide) (by decide) ex52Q3
      fun z ↦ by simp [L3, ex52Q3]; ring).weakly
  have hs_lin : IsLinearZMod ex52S := isLinearZMod_iff.mpr ⟨![1, 0, 0, 1, 0, 1, 0, 1], fun z ↦ by
    simp only [ex52S, dotProduct, Fin.sum_univ_eight, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero]⟩
  have hf1_bent : IsBentZMod2 ex52F1 := hf1_eq ▸ hbent_comp _ _
  have hf2_bent : IsBentZMod2 f₂ := hf2_eq ▸ hbent_comp _ _
  have hf3_bent : IsBentZMod2 f₃ := hf3_eq ▸ hbent_comp _ _
  have hf123_bent : IsBentZMod2 (ex52F1 + f₂ + f₃) := hf123_eq ▸ hbent_comp _ _
  exact (isHomogeneous_cubic_and_isBentZMod2_concat4_iff (m := 4) (s := ex52S) hf1_hom hf1_bent
    hq2_hom hq3_hom hf2_bent hf3_bent hf123_bent).mpr ⟨hs_lin, hdual⟩

/-- Example 4 is extended-affine equivalent to Example 1 and thus outside $\mathcal{M}^{\#}$. -/
theorem example52_not_mem_mmCompletedClass :
    let f₂ := ex52F1 + ex52Q2; let f₃ := ex52F1 + ex52Q3; let f₄ := ex52F1 + f₂ + f₃ + ex52S
    concat4 ex52F1 f₂ f₃ f₄ ∉ mmCompletedClass 5 := by
  dsimp only; intro hMM
  let f₂ := ex52F1 + ex52Q2; let f₃ := ex52F1 + ex52Q3; let f₄ := ex52F1 + f₂ + f₃ + ex52S
  let g₁ := equalMMForm ex23Pi1 ex23H1; let g₂ := equalMMForm ex23Pi2 ex23H2
  let g₃ := equalMMForm ex23Pi3 ex23H3; let g₄ := equalMMForm ex23Pi4 ex23H4
  let L8 : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
    { toFun := fun z ↦ Matrix.vecMul z ex52MatrixA
      map_add' := fun x y ↦ Matrix.add_vecMul ex52MatrixA x y
      map_smul' := fun c x ↦ Matrix.smul_vecMul c x ex52MatrixA
      invFun := fun z ↦ Matrix.vecMul z ex52MatrixAInv
      left_inv := fun z ↦ by dsimp only; rw [Matrix.vecMul_vecMul, ex52_AAinv, Matrix.vecMul_one]
      right_inv := fun z ↦ by dsimp only; rw [Matrix.vecMul_vecMul, ex52_AinvA, Matrix.vecMul_one] }
  let L10 : (Fin 10 → ZMod 2) ≃ₗ[ZMod 2] (Fin 10 → ZMod 2) := (splitLastTwo 8).trans
    ((L8.prodCongr (LinearEquiv.refl (ZMod 2) (ZMod 2 × ZMod 2))).trans (splitLastTwo 8).symm)
  have heq : IsEAEquivalent (concat4 ex52F1 f₂ f₃ f₄) (concat4 g₁ g₂ g₃ g₄) := by
    rw [isEAEquivalent_iff]; refine ⟨L10, 0, 0, 0, fun w ↦ ?_⟩
    simp only [add_zero, zero_dotProduct]
    have hsplit : splitLastTwo 8 (L10 w) = (L8 (splitLastTwo 8 w).1, (splitLastTwo 8 w).2) := by
      simp [L10]
    have hL8 : ∀ x : Fin 8 → ZMod 2, L8 x = Matrix.vecMul x ex52MatrixA := fun _ ↦ rfl
    rcases example52_homogeneous_cubic_bent.1 (splitLastTwo 8 w).1 with ⟨h1, h2, h3, h4⟩
    rw [concat4_def, concat4_def, hsplit]; dsimp only [f₂, f₃, f₄, g₁, g₂, g₃, g₄]
    rw [hL8, h1, h2, h3, h4]
  obtain ⟨k, hk_mm, hk_ea⟩ := mem_mmCompletedClass_iff_exists_isEAEquivalent.mp hMM
  exact example23_not_mem_mmCompletedClass
    (mem_mmCompletedClass_iff_exists_isEAEquivalent.mpr ⟨k, hk_mm, hk_ea.trans heq⟩)

end Example52

end Papers.arxiv_2310_10162
