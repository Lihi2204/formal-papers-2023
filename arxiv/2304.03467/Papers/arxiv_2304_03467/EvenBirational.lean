module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v5), https://arxiv.org/abs/2304.03467v5. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03467.Defs
public import Papers.arxiv_2304_03467.AffineWeylLifts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Even Periodic Reduction: Birational Coordinate Field and Weyl Generators

This module constructs the multivariate rational function field
$K(a_0, \dots, a_{2N-1}, b, f_1, \dots, f_{2N})$ and the birational $K$-automorphisms
$s_1, \dots, s_{2N-1}, w_1, r, \pi$ underlying the extended affine Weyl group representations
in Sections 3.1 and 3.2 of Nakazono (`arXiv:2304.03467v5`), together with their explicit
actions on coordinates, $q = \prod_{j=0}^{2N-1} a_j$, and the shift coefficient $C$.

## Main declarations

- `Papers.arxiv_2304_03467.EvenVar`, `Papers.arxiv_2304_03467.evenA`,
  `Papers.arxiv_2304_03467.evenB`, `Papers.arxiv_2304_03467.evenF`,
  `Papers.arxiv_2304_03467.evenQ`, `Papers.arxiv_2304_03467.evenPiCoeff`,
  `Papers.arxiv_2304_03467.evenPiCoeffW1`, `Papers.arxiv_2304_03467.evenPiCoeff_eq_paper`:
  coordinate generators, $q$, and shift coefficients of the even-reduction rational function field.
- `Papers.arxiv_2304_03467.evenSExp`, `Papers.arxiv_2304_03467.evenBiratS`,
  `Papers.arxiv_2304_03467.evenBiratW1`, `Papers.arxiv_2304_03467.evenBiratR`,
  `Papers.arxiv_2304_03467.evenBiratPi`: birational $K$-automorphisms realizing
  $s_1, \dots, s_{2N-1}, w_1, r, \pi$ over any field `K`, with full coordinate-action,
  involutivity, power, and conjugation (`evenBiratW1_conj_evenBiratS`,
  `evenBiratPi_conj_evenBiratS_succ`) APIs.

## Source correspondence

- `main.tex` (`arXiv:2304.03467v5`, Sections 3.1 & 3.2):
  - `\label{eqns:WA1_para_f}` ($N = 1$), `\label{eqns:WA2N-1_f}`:
    explicit generator formulas `evenBiratS`, `evenBiratW1`, `evenBiratR`, `evenBiratPi` and
    their coordinate-action and conjugation theorems.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2304_03467

section EvenCoordinates

/-- Index type for the $4N + 1$ generators $(a_0, \dots, a_{2N-1}, b, f_1, \dots, f_{2N})$ of the
even-reduction rational function field (`Fin (2 * N)` for $a_j$, `Unit` for $b$, and `Fin (2 * N)`
for $f_{j+1}$). -/
abbrev EvenVar (N : ℕ) : Type := Fin (2 * N) ⊕ Unit ⊕ Fin (2 * N)

/-- Parameter coordinate $a_j$ (`j : Fin (2 * N)`) in `RatFun K (EvenVar N)`. -/
noncomputable def evenA (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) : RatFun K (EvenVar N) :=
  MvPolynomial.fractionRingX K (EvenVar N) (Sum.inl j)

/-- Parameter coordinate $b$ in `RatFun K (EvenVar N)`. -/
noncomputable def evenB (K : Type*) [Field K] (N : ℕ) : RatFun K (EvenVar N) :=
  MvPolynomial.fractionRingX K (EvenVar N) (Sum.inr (Sum.inl ()))

/-- Dependent variable coordinate $f_{j+1}$ (`j : Fin (2 * N)`) in `RatFun K (EvenVar N)`. -/
noncomputable def evenF (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) : RatFun K (EvenVar N) :=
  MvPolynomial.fractionRingX K (EvenVar N) (Sum.inr (Sum.inr j))

/-- Product parameter $q = \prod_{j=0}^{2N-1} a_j$ in `RatFun K (EvenVar N)`. -/
noncomputable def evenQ (K : Type*) [Field K] (N : ℕ) : RatFun K (EvenVar N) :=
  ∏ j : Fin (2 * N), evenA K N j

/-- Definitional unfolding of `evenA`. -/
lemma evenA_def (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    evenA K N j = MvPolynomial.fractionRingX K (EvenVar N) (Sum.inl j) := rfl

/-- Definitional unfolding of `evenB`. -/
lemma evenB_def (K : Type*) [Field K] (N : ℕ) :
    evenB K N = MvPolynomial.fractionRingX K (EvenVar N) (Sum.inr (Sum.inl ())) := rfl

/-- Definitional unfolding of `evenF`. -/
lemma evenF_def (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    evenF K N j = MvPolynomial.fractionRingX K (EvenVar N) (Sum.inr (Sum.inr j)) := rfl

/-- Definitional unfolding of `evenQ`. -/
lemma evenQ_def (K : Type*) [Field K] (N : ℕ) :
    evenQ K N = ∏ j : Fin (2 * N), evenA K N j := rfl

/-- Each coordinate $a_j$ is non-zero in `RatFun K (EvenVar N)`. -/
lemma evenA_ne_zero (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    evenA K N j ≠ 0 := MvPolynomial.fractionRingX_ne_zero K (Sum.inl j)

/-- The coordinate $b$ is non-zero in `RatFun K (EvenVar N)`. -/
lemma evenB_ne_zero (K : Type*) [Field K] (N : ℕ) :
    evenB K N ≠ 0 := MvPolynomial.fractionRingX_ne_zero K (Sum.inr (Sum.inl ()))

/-- Each coordinate $f_{j+1}$ is non-zero in `RatFun K (EvenVar N)`. -/
lemma evenF_ne_zero (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    evenF K N j ≠ 0 := MvPolynomial.fractionRingX_ne_zero K (Sum.inr (Sum.inr j))

/-- The product parameter $q = \prod_{j=0}^{2N-1} a_j$ is non-zero in `RatFun K (EvenVar N)`. -/
lemma evenQ_ne_zero (K : Type*) [Field K] (N : ℕ) :
    evenQ K N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ evenA_ne_zero K N j

/-- The product $\prod_{j=1}^{2N} f_j$ is non-zero in `RatFun K (EvenVar N)`. -/
lemma evenF_prod_ne_zero (K : Type*) [Field K] (N : ℕ) :
    (∏ j : Fin (2 * N), evenF K N j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ evenF_ne_zero K N j

/-- The tail product $\prod_{j=2}^{2N} f_j$ is non-zero in `RatFun K (EvenVar N)`. -/
lemma evenF_tailProd_ne_zero (K : Type*) [Field K] (N : ℕ) :
    (∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ evenF_ne_zero K N ⟨k.1 + 1, by omega⟩

/-- Extensionality for $K$-algebra automorphisms of `RatFun K (EvenVar N)` on the coordinates
`evenA`, `evenB`, and `evenF`. -/
theorem evenBirat_ext {K : Type*} [Field K] {N : ℕ}
    {φ ψ : RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N)}
    (hA : ∀ j : Fin (2 * N), φ (evenA K N j) = ψ (evenA K N j))
    (hB : φ (evenB K N) = ψ (evenB K N))
    (hF : ∀ j : Fin (2 * N), φ (evenF K N j) = ψ (evenF K N j)) :
    φ = ψ := by
  refine ratFunAlgEquiv_ext fun v ↦ ?_
  rcases v with j | ⟨⟨⟩ | j⟩
  · exact hA j
  · exact hB
  · exact hF j

/-- The polynomial coefficient $C = b a_0^{2N} \prod_{j=1}^{2N-1} a_j^j$ appearing in the $\pi$
and $r$ birational actions. -/
noncomputable def evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    RatFun K (EvenVar N) :=
  evenB K N * evenA K N ⟨0, by omega⟩ ^ (2 * N) *
    ∏ j : Fin (2 * N - 1), evenA K N ⟨j.1 + 1, by omega⟩ ^ (j.1 + 1)

/-- The conjugate coefficient $w_1(C) = b \prod_{j=1}^{2N-1} a_j^j$. -/
noncomputable def evenPiCoeffW1 (K : Type*) [Field K] (N : ℕ) :
    RatFun K (EvenVar N) :=
  evenB K N * ∏ j : Fin (2 * N - 1), evenA K N ⟨j.1 + 1, by omega⟩ ^ (j.1 + 1)

/-- Definitional unfolding of `evenPiCoeff`. -/
lemma evenPiCoeff_def (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenPiCoeff K N hN =
      evenB K N * evenA K N ⟨0, by omega⟩ ^ (2 * N) *
        ∏ j : Fin (2 * N - 1), evenA K N ⟨j.1 + 1, by omega⟩ ^ (j.1 + 1) := rfl

/-- Definitional unfolding of `evenPiCoeffW1`. -/
lemma evenPiCoeffW1_def (K : Type*) [Field K] (N : ℕ) :
    evenPiCoeffW1 K N =
      evenB K N * ∏ j : Fin (2 * N - 1), evenA K N ⟨j.1 + 1, by omega⟩ ^ (j.1 + 1) := rfl

/-- Relation $C = a_0^{2N} w_1(C)$. -/
lemma evenPiCoeff_eq_pow_mul_w1 (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenPiCoeff K N hN = evenA K N ⟨0, by omega⟩ ^ (2 * N) * evenPiCoeffW1 K N := by
  rw [evenPiCoeff_def, evenPiCoeffW1_def]; ring

/-- Split off the index-`0` factor from a product over `Fin m` when `m = n + 1`. -/
lemma prod_fin_split_zero {M : Type*} [CommMonoid M] {m n : ℕ} (h : m = n + 1)
    (g : Fin m → M) :
    (∏ j : Fin m, g j) = g ⟨0, by omega⟩ * ∏ k : Fin n, g ⟨k.1 + 1, by omega⟩ := by
  subst h; rw [Fin.prod_univ_succ]; rfl

/-- Split off the last factor from a product over `Fin m` when `m = n + 1`. -/
lemma prod_fin_split_last {M : Type*} [CommMonoid M] {m n : ℕ} (h : m = n + 1)
    (g : Fin m → M) :
    (∏ j : Fin m, g j) = (∏ k : Fin n, g ⟨k.1, by omega⟩) * g ⟨n, by omega⟩ := by
  subst h; rw [Fin.prod_univ_castSucc]; rfl

private def evenPiExp (N : ℕ) (j : Fin (2 * N)) : ℕ :=
  if j.1 = 0 then 2 * N else j.1

private lemma evenPiCoeff_eq_prod_exp (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenPiCoeff K N hN = evenB K N * ∏ j : Fin (2 * N), evenA K N j ^ evenPiExp N j := by
  rw [evenPiCoeff_def, prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega)]
  simp [evenPiExp, mul_assoc]

/-- Identification of `evenPiCoeff` with Nakazono's quotient
$q^{2N-1} a_0 b / \prod_{k=1}^{2N-2} a_k^{2N-k-1}$. -/
theorem evenPiCoeff_eq_paper (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenPiCoeff K N hN =
      evenQ K N ^ (2 * N - 1) * evenA K N ⟨0, by omega⟩ * evenB K N /
        ∏ k : Fin (2 * N - 2), evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 2) := by
  have hden : (∏ k : Fin (2 * N - 2), evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (evenA_ne_zero K N _)
  rw [eq_div_iff hden, evenPiCoeff_def, evenQ_def,
    prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega), mul_pow, ← Finset.prod_pow,
    prod_fin_split_last (show 2 * N - 1 = (2 * N - 2) + 1 by omega)
      (fun j : Fin (2 * N - 1) ↦ evenA K N ⟨j.1 + 1, by omega⟩ ^ (j.1 + 1)),
    prod_fin_split_last (show 2 * N - 1 = (2 * N - 2) + 1 by omega)
      (fun j : Fin (2 * N - 1) ↦ evenA K N ⟨j.1 + 1, by omega⟩ ^ (2 * N - 1))]
  have hpow0 : evenA K N ⟨0, by omega⟩ ^ (2 * N) =
      evenA K N ⟨0, by omega⟩ ^ (2 * N - 1) * evenA K N ⟨0, by omega⟩ := by
    rw [← pow_succ]; congr 1; omega
  have hlast : evenA K N ⟨2 * N - 2 + 1, by omega⟩ ^ (2 * N - 2 + 1) =
      evenA K N ⟨2 * N - 2 + 1, by omega⟩ ^ (2 * N - 1) := by congr 1; omega
  have hprod : (∏ k : Fin (2 * N - 2), evenA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) *
      (∏ k : Fin (2 * N - 2), evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 2)) =
      ∏ k : Fin (2 * N - 2), evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_add]; congr 1; omega
  rw [hpow0, hlast, ← hprod]; ring

/-- Non-vanishing of `evenPiCoeff`. -/
lemma evenPiCoeff_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenPiCoeff K N hN ≠ 0 := by
  rw [evenPiCoeff_def]
  exact mul_ne_zero (mul_ne_zero (evenB_ne_zero K N) (pow_ne_zero _ (evenA_ne_zero K N _)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (evenA_ne_zero K N _))

/-- Non-vanishing of `evenPiCoeffW1`. -/
lemma evenPiCoeffW1_ne_zero (K : Type*) [Field K] (N : ℕ) :
    evenPiCoeffW1 K N ≠ 0 := by
  rw [evenPiCoeffW1_def]
  exact mul_ne_zero (evenB_ne_zero K N)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (evenA_ne_zero K N _))

/-- Constant evaluation map on `EvenVar N` assigning `aVal` to $a_j$, `bVal` to $b$, and `fVal`
to $f_j$. -/
def evalEven {K : Type*} {N : ℕ} (aVal bVal fVal : K) : EvenVar N → K
  | Sum.inl _ => aVal
  | Sum.inr (Sum.inl ()) => bVal
  | Sum.inr (Sum.inr _) => fVal

/-- Evaluation of `evalEven` on $a_j$. -/
@[simp] lemma evalEven_inl {K : Type*} {N : ℕ} (aVal bVal fVal : K) (j : Fin (2 * N)) :
    evalEven aVal bVal fVal (Sum.inl j) = aVal := rfl

/-- Evaluation of `evalEven` on $b$. -/
@[simp] lemma evalEven_inr_inl {K : Type*} {N : ℕ} (aVal bVal fVal : K) :
    evalEven (N := N) aVal bVal fVal (Sum.inr (Sum.inl ())) = bVal := rfl

/-- Evaluation of `evalEven` on $f_j$. -/
@[simp] lemma evalEven_inr_inr {K : Type*} {N : ℕ} (aVal bVal fVal : K) (j : Fin (2 * N)) :
    evalEven aVal bVal fVal (Sum.inr (Sum.inr j)) = fVal := rfl

private noncomputable def evenPiCoeffPoly (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    MvPolynomial (EvenVar N) K :=
  MvPolynomial.X (Sum.inr (Sum.inl ())) *
    MvPolynomial.X (Sum.inl ⟨0, by omega⟩) ^ (2 * N) *
    ∏ j : Fin (2 * N - 1), MvPolynomial.X (Sum.inl ⟨j.1 + 1, by omega⟩) ^ (j.1 + 1)

private lemma algebraMap_evenPiCoeffPoly (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenPiCoeffPoly K N hN) =
      evenPiCoeff K N hN := by
  simp only [evenPiCoeffPoly, evenPiCoeff, map_mul, map_pow, map_prod,
    evenA_def, evenB_def, MvPolynomial.fractionRingX_apply]

/-- Non-vanishing of $a_i^{2N} - f_{u+1} f_{v+1}$ in `RatFun K (EvenVar N)` over any field `K`. -/
lemma evenA_pow_sub_mul_ne_zero (K : Type*) [Field K] (N : ℕ) (i u v : Fin (2 * N)) :
    evenA K N i ^ (2 * N) - evenF K N u * evenF K N v ≠ 0 := by
  let P : MvPolynomial (EvenVar N) K :=
    MvPolynomial.X (Sum.inl i) ^ (2 * N) -
      MvPolynomial.X (Sum.inr (Sum.inr u)) * MvPolynomial.X (Sum.inr (Sum.inr v))
  have hP : P ≠ 0 := mvPolynomial_ne_zero_of_eval_ne_zero P (evalEven 1 0 0) (by simp [P])
  simpa [P, evenA_def, evenF_def, MvPolynomial.fractionRingX_apply] using
    algebraMap_mvPolynomial_ne_zero P hP

/-- Non-vanishing of $1 - a_i^{2N} f_{u+1} f_{v+1}$ in `RatFun K (EvenVar N)` over any field `K`.
-/
lemma one_sub_evenA_pow_mul_ne_zero (K : Type*) [Field K] (N : ℕ) (i u v : Fin (2 * N)) :
    1 - evenA K N i ^ (2 * N) * evenF K N u * evenF K N v ≠ 0 := by
  let P : MvPolynomial (EvenVar N) K :=
    1 - MvPolynomial.X (Sum.inl i) ^ (2 * N) *
      MvPolynomial.X (Sum.inr (Sum.inr u)) * MvPolynomial.X (Sum.inr (Sum.inr v))
  have hP : P ≠ 0 := mvPolynomial_ne_zero_of_eval_ne_zero P (evalEven 0 0 0) (by simp [P])
  simpa [P, evenA_def, evenF_def, MvPolynomial.fractionRingX_apply] using
    algebraMap_mvPolynomial_ne_zero P hP

private lemma evenF_tailProd_add_evenPiCoeff_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩) + evenPiCoeff K N hN ≠ 0 := by
  let P : MvPolynomial (EvenVar N) K :=
    (∏ k : Fin (2 * N - 1), MvPolynomial.X (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))) +
      evenPiCoeffPoly K N hN
  have hP : P ≠ 0 := mvPolynomial_ne_zero_of_eval_ne_zero P (evalEven 0 0 1) (by
    simp [P, evenPiCoeffPoly])
  have hmap : algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) P =
      (∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩) + evenPiCoeff K N hN := by
    simp only [P, map_add, map_prod, algebraMap_evenPiCoeffPoly, evenF_def,
      MvPolynomial.fractionRingX_apply]
  rw [← hmap]
  exact algebraMap_mvPolynomial_ne_zero P hP

/-- Cyclic adjacency multiplicity between `i` and `j` on the $2N$-cycle (`2` for the two adjacent
edges when $N = 1$ and `i ≠ j`, `1` for adjacent vertices when $N \ge 2$, and `0` otherwise). -/
def evenSExp (N : ℕ) (i j : Fin (2 * N)) : ℕ :=
  (if (i.1 + 1) % (2 * N) = j.1 then 1 else 0) +
    (if (j.1 + 1) % (2 * N) = i.1 then 1 else 0)

/-- Definitional unfolding of `evenSExp`. -/
lemma evenSExp_def (N : ℕ) (i j : Fin (2 * N)) :
    evenSExp N i j =
      (if (i.1 + 1) % (2 * N) = j.1 then 1 else 0) +
        (if (j.1 + 1) % (2 * N) = i.1 then 1 else 0) := rfl

end EvenCoordinates

end Papers.arxiv_2304_03467

end

public section

open PaperLib

namespace Papers.arxiv_2304_03467

section BirationalGenerators

private lemma evenSExp_self (N : ℕ) (i : Fin (2 * N)) :
    evenSExp N i i = 0 := by
  have hneq : (i.1 + 1) % (2 * N) ≠ i.1 := by
    have hi : i.1 < 2 * N := i.isLt
    by_cases h : i.1 + 1 < 2 * N
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show i.1 + 1 = 2 * N by omega, Nat.mod_self]; omega
  simp [evenSExp_def, hneq]

private lemma evenSExp_sum (N : ℕ) (hN : 1 ≤ N) (i : Fin (2 * N)) :
    (∑ j : Fin (2 * N), evenSExp N i j) = 2 := by
  simp only [evenSExp_def, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin (2 * N), if (i.1 + 1) % (2 * N) = j.1 then 1 else 0) = 1 := by
    let t : Fin (2 * N) := ⟨(i.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
    have hc : ∀ j : Fin (2 * N),
        (if (i.1 + 1) % (2 * N) = j.1 then 1 else 0) = if j = t then 1 else 0 := fun j ↦ by
      by_cases h : j = t
      · subst h; simp [t]
      · simp [h, show (i.1 + 1) % (2 * N) ≠ j.1 from fun heq ↦ h (Fin.ext heq.symm)]
    simp [hc]
  have h2 : (∑ j : Fin (2 * N), if (j.1 + 1) % (2 * N) = i.1 then 1 else 0) = 1 := by
    let t : Fin (2 * N) := ⟨(i.1 + (2 * N - 1)) % (2 * N), Nat.mod_lt _ (by omega)⟩
    have hc : ∀ j : Fin (2 * N),
        (if (j.1 + 1) % (2 * N) = i.1 then 1 else 0) = if j = t then 1 else 0 := fun j ↦ by
      have hj := j.isLt; have hi := i.isLt
      have hiff : (j.1 + 1) % (2 * N) = i.1 ↔ j = t := by
        rw [Fin.ext_iff]; dsimp [t]
        have hm1 : (j.1 + 1) % (2 * N) = if j.1 + 1 < 2 * N then j.1 + 1 else 0 := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [show j.1 + 1 = 2 * N by omega, Nat.mod_self]
        have hm2 : (i.1 + (2 * N - 1)) % (2 * N) = if i.1 = 0 then 2 * N - 1 else i.1 - 1 := by
          split_ifs with h
          · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
          · rw [show i.1 + (2 * N - 1) = (i.1 - 1) + 2 * N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]; split_ifs <;> omega
      by_cases h : j = t
      · subst h; simp [hiff.mpr rfl]
      · simp [h, mt hiff.mp h]
    simp [hc]
  omega

private lemma rat_pair_mul {L : Type*} [Field L] (A x y : L)
    (h1 : A - x * y ≠ 0) (h2 : 1 - A * x * y ≠ 0) :
    (x * (1 - A * x * y) / (A - x * y)) * (y * (A - x * y) / (1 - A * x * y)) = x * y := by
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h1 h2)]; ring

private lemma rat_pair_invol_fst {L : Type*} [Field L] (A x y : L)
    (hA : A ≠ 0) (h1 : A - x * y ≠ 0) (h2 : 1 - A * x * y ≠ 0) :
    (x * (1 - A * x * y) / (A - x * y)) * (1 - A⁻¹ * (x * y)) / (A⁻¹ - x * y) = x := by
  have h3 : 1 - A⁻¹ * (x * y) = (A - x * y) / A := by field_simp
  have h4 : A⁻¹ - x * y = (1 - A * x * y) / A := by field_simp
  rw [h3, h4, div_eq_iff (div_ne_zero h2 hA), div_mul_div_comm, ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero h1 hA) hA]
  ring

private lemma rat_pair_invol_snd {L : Type*} [Field L] (A x y : L)
    (hA : A ≠ 0) (h1 : A - x * y ≠ 0) (h2 : 1 - A * x * y ≠ 0) :
    (y * (A - x * y) / (1 - A * x * y)) * (A⁻¹ - x * y) / (1 - A⁻¹ * (x * y)) = y := by
  have h3 : 1 - A⁻¹ * (x * y) = (A - x * y) / A := by field_simp
  have h4 : A⁻¹ - x * y = (1 - A * x * y) / A := by field_simp
  rw [h3, h4, div_eq_iff (div_ne_zero h1 hA), div_mul_div_comm, ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero h2 hA) hA]
  ring

private noncomputable def evenSVal (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) : EvenVar N → RatFun K (EvenVar N)
  | Sum.inl j =>
    let i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
    if j = i then (evenA K N i)⁻¹
    else evenA K N j * evenA K N i ^ evenSExp N i j
  | Sum.inr (Sum.inl ()) => evenB K N
  | Sum.inr (Sum.inr j) =>
    let i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
    let f₀ : Fin (2 * N) := ⟨k.1, by omega⟩
    if j = f₀ then
      (evenF K N f₀ * (1 - evenA K N i ^ (2 * N) * evenF K N f₀ * evenF K N i)) /
        (evenA K N i ^ (2 * N) - evenF K N f₀ * evenF K N i)
    else if j = i then
      (evenF K N i * (evenA K N i ^ (2 * N) - evenF K N f₀ * evenF K N i)) /
        (1 - evenA K N i ^ (2 * N) * evenF K N f₀ * evenF K N i)
    else evenF K N j

private noncomputable def evenSP (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) : EvenVar N → MvPolynomial (EvenVar N) K
  | Sum.inl j =>
    let i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
    if j = i then 1
    else MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inl i) ^ evenSExp N i j
  | Sum.inr (Sum.inl ()) => MvPolynomial.X (Sum.inr (Sum.inl ()))
  | Sum.inr (Sum.inr j) =>
    let i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
    let f₀ : Fin (2 * N) := ⟨k.1, by omega⟩
    if j = f₀ then
      MvPolynomial.X (Sum.inr (Sum.inr f₀)) *
        (1 - MvPolynomial.X (Sum.inl i) ^ (2 * N) *
          MvPolynomial.X (Sum.inr (Sum.inr f₀)) * MvPolynomial.X (Sum.inr (Sum.inr i)))
    else if j = i then
      MvPolynomial.X (Sum.inr (Sum.inr i)) *
        (MvPolynomial.X (Sum.inl i) ^ (2 * N) -
          MvPolynomial.X (Sum.inr (Sum.inr f₀)) * MvPolynomial.X (Sum.inr (Sum.inr i)))
    else MvPolynomial.X (Sum.inr (Sum.inr j))

private noncomputable def evenSQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) : EvenVar N → MvPolynomial (EvenVar N) K
  | Sum.inl j =>
    let i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
    if j = i then MvPolynomial.X (Sum.inl i) else 1
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr j) =>
    let i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
    let f₀ : Fin (2 * N) := ⟨k.1, by omega⟩
    if j = f₀ then
      MvPolynomial.X (Sum.inl i) ^ (2 * N) -
        MvPolynomial.X (Sum.inr (Sum.inr f₀)) * MvPolynomial.X (Sum.inr (Sum.inr i))
    else if j = i then
      1 - MvPolynomial.X (Sum.inl i) ^ (2 * N) *
        MvPolynomial.X (Sum.inr (Sum.inr f₀)) * MvPolynomial.X (Sum.inr (Sum.inr i))
    else 1

private lemma evenSVal_eq_div (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (v : EvenVar N) :
    evenSVal K N hN k v =
      algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenSP K N hN k v) /
        algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenSQ K N hN k v) := by
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp only [evenSVal, evenSP, evenSQ]
    split_ifs <;> simp [evenA_def, MvPolynomial.fractionRingX_apply]
  · simp [evenSVal, evenSP, evenSQ, evenB_def, MvPolynomial.fractionRingX_apply]
  · simp only [evenSVal, evenSP, evenSQ]
    split_ifs <;> simp [evenA_def, evenF_def, MvPolynomial.fractionRingX_apply]

private lemma evenSVal_mul_pair (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenSVal K N hN k (Sum.inr (Sum.inr ⟨k.1, by omega⟩)) *
        evenSVal K N hN k (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩)) =
      evenF K N ⟨k.1, by omega⟩ * evenF K N ⟨k.1 + 1, by omega⟩ := by
  have hne : (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [evenSVal, ↓reduceIte, hne]
  exact rat_pair_mul (evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N))
    (evenF K N ⟨k.1, by omega⟩) (evenF K N ⟨k.1 + 1, by omega⟩)
    (evenA_pow_sub_mul_ne_zero K N _ _ _) (one_sub_evenA_pow_mul_ne_zero K N _ _ _)

private lemma evenSVal_aeval_Q_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (v : EvenVar N) :
    MvPolynomial.aeval (evenSVal K N hN k) (evenSQ K N hN k v) ≠ 0 := by
  set i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
  set f₀ : Fin (2 * N) := ⟨k.1, by omega⟩
  have ha : evenA K N i ≠ 0 := evenA_ne_zero K N i
  have ha2N : evenA K N i ^ (2 * N) ≠ 0 := pow_ne_zero _ ha
  have hd1 := evenA_pow_sub_mul_ne_zero K N i f₀ i
  have hd2 := one_sub_evenA_pow_mul_ne_zero K N i f₀ i
  have hmul : evenSVal K N hN k (Sum.inr (Sum.inr f₀)) *
      evenSVal K N hN k (Sum.inr (Sum.inr i)) = evenF K N f₀ * evenF K N i :=
    evenSVal_mul_pair K N hN k
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp only [evenSQ]
    split_ifs
    · simp only [MvPolynomial.aeval_X, evenSVal, ↓reduceIte]; exact inv_ne_zero ha
    · simp
  · simp [evenSQ]
  · simp only [evenSQ]
    split_ifs
    · simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_X]
      rw [hmul]; simp only [evenSVal, ↓reduceIte, inv_pow]
      have heq : (evenA K N i ^ (2 * N))⁻¹ - evenF K N f₀ * evenF K N i =
          (1 - evenA K N i ^ (2 * N) * evenF K N f₀ * evenF K N i) /
            evenA K N i ^ (2 * N) := by field_simp
      rw [heq]; exact div_ne_zero hd2 ha2N
    · simp only [map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X]
      rw [mul_assoc, hmul]; simp only [evenSVal, ↓reduceIte, inv_pow]
      have heq : 1 - (evenA K N i ^ (2 * N))⁻¹ * (evenF K N f₀ * evenF K N i) =
          (evenA K N i ^ (2 * N) - evenF K N f₀ * evenF K N i) /
            evenA K N i ^ (2 * N) := by field_simp
      rw [heq]; exact div_ne_zero hd1 ha2N
    · simp

private lemma evenSVal_aeval_inv (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (v : EvenVar N) :
    MvPolynomial.aeval (evenSVal K N hN k) (evenSP K N hN k v) /
        MvPolynomial.aeval (evenSVal K N hN k) (evenSQ K N hN k v) =
      MvPolynomial.fractionRingX K (EvenVar N) v := by
  set i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
  set f₀ : Fin (2 * N) := ⟨k.1, by omega⟩
  have ha : evenA K N i ≠ 0 := evenA_ne_zero K N i
  have ha2N : evenA K N i ^ (2 * N) ≠ 0 := pow_ne_zero _ ha
  have hd1 := evenA_pow_sub_mul_ne_zero K N i f₀ i
  have hd2 := one_sub_evenA_pow_mul_ne_zero K N i f₀ i
  have hmul : evenSVal K N hN k (Sum.inr (Sum.inr f₀)) *
      evenSVal K N hN k (Sum.inr (Sum.inr i)) = evenF K N f₀ * evenF K N i :=
    evenSVal_mul_pair K N hN k
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp only [evenSP, evenSQ]
    split_ifs with hj
    · rw [hj]
      simp only [map_one, MvPolynomial.aeval_X, evenSVal, ↓reduceIte, one_div, inv_inv, evenA_def]
    · simp only [map_mul, map_pow, map_one, div_one, MvPolynomial.aeval_X, evenSVal, hj,
        ↓reduceIte, inv_pow]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one, evenA_def]
  · simp [evenSP, evenSQ, evenSVal, evenB_def]
  · simp only [evenSP, evenSQ]
    split_ifs with hj0 hj1
    · rw [hj0]
      simp only [map_mul, map_sub, map_one, map_pow, MvPolynomial.aeval_X]
      rw [mul_assoc (evenSVal K N hN k (Sum.inl i) ^ (2 * N)), hmul]
      simp only [evenSVal, i, f₀, ↓reduceIte, inv_pow, ← evenF_def]
      exact rat_pair_invol_fst (evenA K N i ^ (2 * N)) (evenF K N f₀) (evenF K N i) ha2N hd1 hd2
    · rw [hj1]
      simp only [map_mul, map_sub, map_one, map_pow, MvPolynomial.aeval_X]
      rw [mul_assoc (evenSVal K N hN k (Sum.inl i) ^ (2 * N)), hmul]
      have hne : (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [evenSVal, i, f₀, ↓reduceIte, hne, inv_pow, ← evenF_def]
      exact rat_pair_invol_snd (evenA K N i ^ (2 * N)) (evenF K N f₀) (evenF K N i) ha2N hd1 hd2
    · simp [evenSVal, hj0, hj1, evenF_def]

/-- Birational simple reflection $s_{k+1}$ (`k : Fin (2 * N - 1)`) on `RatFun K (EvenVar N)`. -/
noncomputable def evenBiratS (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) : RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N) :=
  algEquivOfRatInvolutive (evenSVal K N hN k) (evenSP K N hN k) (evenSQ K N hN k)
    (evenSVal_eq_div K N hN k) (evenSVal_aeval_Q_ne_zero K N hN k) (evenSVal_aeval_inv K N hN k)

/-- Action of `evenBiratS` on $a_j$. -/
theorem evenBiratS_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (j : Fin (2 * N)) :
    evenBiratS K N hN k (evenA K N j) =
      if j = ⟨k.1 + 1, by omega⟩ then (evenA K N ⟨k.1 + 1, by omega⟩)⁻¹
      else evenA K N j * evenA K N ⟨k.1 + 1, by omega⟩ ^ evenSExp N ⟨k.1 + 1, by omega⟩ j := by
  rw [evenBiratS, evenA_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratS` on $b$. -/
@[simp] theorem evenBiratS_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratS K N hN k (evenB K N) = evenB K N := by
  rw [evenBiratS, evenB_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratS` on $f_{j+1}$. -/
theorem evenBiratS_evenF (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (j : Fin (2 * N)) :
    evenBiratS K N hN k (evenF K N j) =
      if j = ⟨k.1, by omega⟩ then
        evenF K N ⟨k.1, by omega⟩ *
          (1 - evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N) *
            evenF K N ⟨k.1, by omega⟩ * evenF K N ⟨k.1 + 1, by omega⟩) /
          (evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N) -
            evenF K N ⟨k.1, by omega⟩ * evenF K N ⟨k.1 + 1, by omega⟩)
      else if j = ⟨k.1 + 1, by omega⟩ then
        evenF K N ⟨k.1 + 1, by omega⟩ *
          (evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N) -
            evenF K N ⟨k.1, by omega⟩ * evenF K N ⟨k.1 + 1, by omega⟩) /
          (1 - evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N) *
            evenF K N ⟨k.1, by omega⟩ * evenF K N ⟨k.1 + 1, by omega⟩)
      else evenF K N j := by
  rw [evenBiratS, evenF_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Involutivity of `evenBiratS`. -/
@[simp] theorem evenBiratS_mul_self (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratS K N hN k * evenBiratS K N hN k = 1 :=
  algEquivOfRatInvolutive_mul_self _ _ _ _ _ _

/-- Square of `evenBiratS` is the identity. -/
@[simp] theorem evenBiratS_sq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratS K N hN k ^ 2 = 1 := by
  rw [sq, evenBiratS_mul_self]

/-- Inverse of `evenBiratS` equals itself. -/
@[simp] theorem evenBiratS_inv (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    (evenBiratS K N hN k)⁻¹ = evenBiratS K N hN k :=
  inv_eq_of_mul_eq_one_right (evenBiratS_mul_self K N hN k)

/-- `evenBiratS` fixes the product parameter $q$. -/
@[simp] theorem evenBiratS_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) : evenBiratS K N hN k (evenQ K N) = evenQ K N := by
  set i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩; rw [evenQ_def, map_prod]
  have hprod : (∏ j : Fin (2 * N), evenBiratS K N hN k (evenA K N j)) =
      (∏ j : Fin (2 * N), evenA K N j) * ((evenA K N i)⁻¹ * (evenA K N i)⁻¹ *
        ∏ j : Fin (2 * N), evenA K N i ^ evenSExp N i j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ evenA K N j) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ evenA K N i ^ evenSExp N i j)
        (Finset.mem_univ i),
      evenSExp_self N i, pow_zero, one_mul, evenBiratS_evenA]
    simp only [i, ↓reduceIte]
    rw [show (∏ j ∈ Finset.univ.erase i, evenBiratS K N hN k (evenA K N j)) =
        (∏ j ∈ Finset.univ.erase i, evenA K N j) *
          ∏ j ∈ Finset.univ.erase i, evenA K N i ^ evenSExp N i j by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [evenBiratS_evenA]; simp [i, (Finset.mem_erase.mp hj).1]]
    have ha : evenA K N i ≠ 0 := evenA_ne_zero K N i; dsimp only [i] at ha ⊢; field_simp
  rw [hprod, Finset.prod_pow_eq_pow_sum, evenSExp_sum N hN i]
  have ha : evenA K N i ≠ 0 := evenA_ne_zero K N i; field_simp

/-- `evenBiratS` preserves the total product $\prod_{j=1}^{2N} f_j$. -/
theorem evenBiratS_evenF_prod (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratS K N hN k (∏ j : Fin (2 * N), evenF K N j) = ∏ j : Fin (2 * N), evenF K N j := by
  set f₀ : Fin (2 * N) := ⟨k.1, by omega⟩; set f₁ : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
  have hne : f₁ ≠ f₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [f₀, f₁] at this; omega
  have hpair : evenBiratS K N hN k (evenF K N f₀) * evenBiratS K N hN k (evenF K N f₁) =
      evenF K N f₀ * evenF K N f₁ := by
    simpa [evenBiratS, evenF_def, algEquivOfRatInvolutive_fractionRingX] using
      evenSVal_mul_pair K N hN k
  have hrest : (∏ j ∈ (Finset.univ.erase f₀).erase f₁, evenBiratS K N hN k (evenF K N j)) =
      ∏ j ∈ (Finset.univ.erase f₀).erase f₁, evenF K N j :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [evenBiratS_evenF, ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
        ite_eq_right (Finset.mem_erase.mp hj).1]
  have hf1 : f₁ ∈ Finset.univ.erase f₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀),
    ← Finset.mul_prod_erase (Finset.univ.erase f₀) _ hf1,
    ← mul_assoc, hpair, hrest, mul_assoc,
    Finset.mul_prod_erase (Finset.univ.erase f₀) _ hf1,
    Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f₀)]

/-- Action of `evenBiratS` on `evenPiCoeff`: $s_1(C) = a_1^{2N} C$ and $s_{k+1}(C) = C$ for
$k \ge 1$. -/
theorem evenBiratS_evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratS K N hN k (evenPiCoeff K N hN) =
      if k.1 = 0 then evenA K N ⟨1, by omega⟩ ^ (2 * N) * evenPiCoeff K N hN
      else evenPiCoeff K N hN := by
  set i : Fin (2 * N) := ⟨k.1 + 1, by omega⟩
  have ha : evenA K N i ≠ 0 := evenA_ne_zero K N i
  rw [evenPiCoeff_eq_prod_exp K N hN, map_mul, evenBiratS_evenB, map_prod]
  have hprod : (∏ j : Fin (2 * N), evenBiratS K N hN k (evenA K N j ^ evenPiExp N j)) =
      (∏ j : Fin (2 * N), evenA K N j ^ evenPiExp N j) * ((evenA K N i ^ (2 * evenPiExp N i))⁻¹ *
        evenA K N i ^ (∑ j : Fin (2 * N), evenPiExp N j * evenSExp N i j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ evenA K N j ^ evenPiExp N j) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ evenPiExp N j * evenSExp N i j)
        (Finset.mem_univ i),
      evenSExp_self N i, mul_zero, zero_add, ← Finset.prod_pow_eq_pow_sum,
      show (∏ j ∈ Finset.univ.erase i, evenBiratS K N hN k (evenA K N j ^ evenPiExp N j)) =
          (∏ j ∈ Finset.univ.erase i, evenA K N j ^ evenPiExp N j) *
            ∏ j ∈ Finset.univ.erase i, evenA K N i ^ (evenPiExp N j * evenSExp N i j) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [map_pow, evenBiratS_evenA]
          simp only [i, (Finset.mem_erase.mp hj).1, ↓reduceIte, mul_pow, ← pow_mul,
            mul_comm (evenSExp N _ j)],
      map_pow, evenBiratS_evenA]
    simp only [i, ↓reduceIte, inv_pow, two_mul, pow_add]
    have hap : evenA K N ⟨k.1 + 1, by omega⟩ ^ evenPiExp N ⟨k.1 + 1, by omega⟩ ≠ 0 :=
      pow_ne_zero _ ha
    field_simp
  have hsum : (∑ j : Fin (2 * N), evenPiExp N j * evenSExp N i j) =
      2 * evenPiExp N i + if k.1 = 0 then 2 * N else 0 := by
    simp only [evenSExp_def, mul_add, Finset.sum_add_distrib]
    let t1 : Fin (2 * N) := ⟨(i.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
    let t2 : Fin (2 * N) := ⟨k.1, by omega⟩
    have h1 : (∑ j : Fin (2 * N), evenPiExp N j * if (i.1 + 1) % (2 * N) = j.1 then 1 else 0) =
        evenPiExp N t1 := by
      have hc : ∀ j : Fin (2 * N),
          (evenPiExp N j * if (i.1 + 1) % (2 * N) = j.1 then 1 else 0) =
            if j = t1 then evenPiExp N j else 0 := fun j ↦ by
        by_cases h : j = t1
        · subst h; simp [t1]
        · simp [h, show (i.1 + 1) % (2 * N) ≠ j.1 from fun heq ↦ h (Fin.ext heq.symm)]
      simp [hc]
    have h2 : (∑ j : Fin (2 * N), evenPiExp N j * if (j.1 + 1) % (2 * N) = i.1 then 1 else 0) =
        evenPiExp N t2 := by
      have hc : ∀ j : Fin (2 * N),
          (evenPiExp N j * if (j.1 + 1) % (2 * N) = i.1 then 1 else 0) =
            if j = t2 then evenPiExp N j else 0 := fun j ↦ by
        have hiff : (j.1 + 1) % (2 * N) = i.1 ↔ j = t2 := by
          rw [Fin.ext_iff]; dsimp [i, t2]; by_cases hja : j.1 + 1 < 2 * N
          · rw [Nat.mod_eq_of_lt hja]; omega
          · rw [show j.1 + 1 = 2 * N by omega, Nat.mod_self]; omega
        by_cases h : j = t2
        · subst h; simp [hiff.mpr rfl]
        · simp [h, mt hiff.mp h]
      simp [hc]
    rw [h1, h2, show evenPiExp N i = k.1 + 1 by simp [evenPiExp, i],
      show evenPiExp N t1 = if (k.1 + 2) % (2 * N) = 0 then 2 * N else (k.1 + 2) % (2 * N) from rfl,
      show evenPiExp N t2 = if k.1 = 0 then 2 * N else k.1 from rfl]
    by_cases hk : k.1 = 0
    · by_cases hN1 : N = 1
      · subst hN1; simp
      · simp [hk, Nat.mod_eq_of_lt (show 0 + 2 < 2 * N by omega)]
    · by_cases hlast : k.1 + 2 < 2 * N
      · simp only [Nat.mod_eq_of_lt hlast, hk, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
          and_false]; omega
      · simp only [show (k.1 + 2) % (2 * N) = 0 by rw [show k.1 + 2 = 2 * N by omega, Nat.mod_self],
          hk, ↓reduceIte]; omega
  rw [hprod, hsum, pow_add]
  have hap2 : evenA K N i ^ (2 * evenPiExp N i) ≠ 0 := pow_ne_zero _ ha
  split_ifs with hk
  · rw [show i = ⟨1, by omega⟩ by ext; dsimp [i]; omega] at hap2 ⊢; field_simp
  · rw [pow_zero, mul_one, inv_mul_cancel₀ hap2, mul_one]

private noncomputable def evenW1Val (K : Type*) [Field K] (N : ℕ) :
    EvenVar N → RatFun K (EvenVar N)
  | Sum.inl j => (evenA K N (finNeg j))⁻¹
  | Sum.inr (Sum.inl ()) => evenQ K N ^ (2 * N) * evenB K N
  | Sum.inr (Sum.inr j) => evenF K N (Fin.rev j)

private noncomputable def evenW1P (K : Type*) [Field K] (N : ℕ) :
    EvenVar N → MvPolynomial (EvenVar N) K
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl ()) =>
    (∏ j : Fin (2 * N), MvPolynomial.X (Sum.inl j)) ^ (2 * N) *
      MvPolynomial.X (Sum.inr (Sum.inl ()))
  | Sum.inr (Sum.inr j) => MvPolynomial.X (Sum.inr (Sum.inr (Fin.rev j)))

private noncomputable def evenW1Q (K : Type*) [Field K] (N : ℕ) :
    EvenVar N → MvPolynomial (EvenVar N) K
  | Sum.inl j => MvPolynomial.X (Sum.inl (finNeg j))
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr _) => 1

private def finSubFromEquiv (n c : ℕ) : Fin n ≃ Fin n where
  toFun := finSubFrom c
  invFun := finSubFrom c
  left_inv := finSubFrom_finSubFrom c
  right_inv := finSubFrom_finSubFrom c

private def finNegEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := finNeg
  invFun := finNeg
  left_inv := finNeg_finNeg
  right_inv := finNeg_finNeg

private lemma prod_evenA_finNeg_inv (K : Type*) [Field K] (N : ℕ) :
    (∏ j : Fin (2 * N), (evenA K N (finNeg j))⁻¹) = (evenQ K N)⁻¹ := by
  rw [Finset.prod_inv_distrib, evenQ_def]
  congr 1
  exact Fintype.prod_equiv (finNegEquiv (2 * N)) _ _ fun _ ↦ rfl

private lemma evenW1Val_eq_div (K : Type*) [Field K] (N : ℕ) (v : EvenVar N) :
    evenW1Val K N v =
      algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenW1P K N v) /
        algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenW1Q K N v) := by
  rcases v with j | ⟨⟨⟩ | j⟩ <;>
    simp [evenW1Val, evenW1P, evenW1Q, evenA_def, evenB_def, evenF_def, evenQ_def,
      MvPolynomial.fractionRingX_apply]

private lemma evenW1Val_aeval_Q_ne_zero (K : Type*) [Field K] (N : ℕ) (v : EvenVar N) :
    MvPolynomial.aeval (evenW1Val K N) (evenW1Q K N v) ≠ 0 := by
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp only [evenW1Q, MvPolynomial.aeval_X, evenW1Val]; exact inv_ne_zero (evenA_ne_zero K N _)
  · simp [evenW1Q]
  · simp [evenW1Q]

private lemma evenW1Val_aeval_inv (K : Type*) [Field K] (N : ℕ) (v : EvenVar N) :
    MvPolynomial.aeval (evenW1Val K N) (evenW1P K N v) /
        MvPolynomial.aeval (evenW1Val K N) (evenW1Q K N v) =
      MvPolynomial.fractionRingX K (EvenVar N) v := by
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp [evenW1P, evenW1Q, evenW1Val, evenA_def]
  · simp only [evenW1P, evenW1Q, map_mul, map_pow, map_prod, map_one, div_one,
      MvPolynomial.aeval_X, evenW1Val, prod_evenA_finNeg_inv, inv_pow]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (evenQ_ne_zero K N)), one_mul, evenB_def]
  · simp [evenW1P, evenW1Q, evenW1Val, evenF_def]

/-- Birational generator $w_1$ on `RatFun K (EvenVar N)`. -/
noncomputable def evenBiratW1 (K : Type*) [Field K] (N : ℕ) :
    RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N) :=
  algEquivOfRatInvolutive (evenW1Val K N) (evenW1P K N) (evenW1Q K N)
    (evenW1Val_eq_div K N) (evenW1Val_aeval_Q_ne_zero K N) (evenW1Val_aeval_inv K N)

/-- Action of `evenBiratW1` on $a_j$. -/
@[simp] theorem evenBiratW1_evenA (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    evenBiratW1 K N (evenA K N j) = (evenA K N (finNeg j))⁻¹ := by
  rw [evenBiratW1, evenA_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratW1` on $b$. -/
@[simp] theorem evenBiratW1_evenB (K : Type*) [Field K] (N : ℕ) :
    evenBiratW1 K N (evenB K N) = evenQ K N ^ (2 * N) * evenB K N := by
  rw [evenBiratW1, evenB_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratW1` on $f_{j+1}$. -/
@[simp] theorem evenBiratW1_evenF (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    evenBiratW1 K N (evenF K N j) = evenF K N (Fin.rev j) := by
  rw [evenBiratW1, evenF_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratW1` on $q$. -/
@[simp] theorem evenBiratW1_evenQ (K : Type*) [Field K] (N : ℕ) :
    evenBiratW1 K N (evenQ K N) = (evenQ K N)⁻¹ := by
  rw [evenQ_def, map_prod]
  exact (Finset.prod_congr rfl fun j _ ↦ evenBiratW1_evenA K N j).trans
    (prod_evenA_finNeg_inv K N)

/-- Involutivity of `evenBiratW1`. -/
@[simp] theorem evenBiratW1_mul_self (K : Type*) [Field K] (N : ℕ) :
    evenBiratW1 K N * evenBiratW1 K N = 1 :=
  algEquivOfRatInvolutive_mul_self _ _ _ _ _ _

/-- Square of `evenBiratW1` is the identity. -/
@[simp] theorem evenBiratW1_sq (K : Type*) [Field K] (N : ℕ) :
    evenBiratW1 K N ^ 2 = 1 := by
  rw [sq, evenBiratW1_mul_self]

/-- Inverse of `evenBiratW1` equals itself. -/
@[simp] theorem evenBiratW1_inv (K : Type*) [Field K] (N : ℕ) :
    (evenBiratW1 K N)⁻¹ = evenBiratW1 K N :=
  inv_eq_of_mul_eq_one_right (evenBiratW1_mul_self K N)

/-- `evenBiratW1` preserves the total product $\prod_{j=1}^{2N} f_j$. -/
theorem evenBiratW1_evenF_prod (K : Type*) [Field K] (N : ℕ) :
    evenBiratW1 K N (∏ j : Fin (2 * N), evenF K N j) = ∏ j : Fin (2 * N), evenF K N j := by
  rw [map_prod]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ evenBiratW1_evenF K N j

/-- Action of `evenBiratW1` on `evenPiCoeff`: $w_1(C) = b \prod_{j=1}^{2N-1} a_j^j$. -/
theorem evenBiratW1_evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratW1 K N (evenPiCoeff K N hN) = evenPiCoeffW1 K N := by
  rw [evenPiCoeff_eq_prod_exp K N hN, evenPiCoeffW1_def, map_mul, map_prod,
    evenBiratW1_evenB, evenQ_def, ← Finset.prod_pow]
  have hprod : (∏ j : Fin (2 * N), evenBiratW1 K N (evenA K N j ^ evenPiExp N j)) =
      ∏ j : Fin (2 * N), (evenA K N j ^ evenPiExp N (finNeg j))⁻¹ := by
    refine Fintype.prod_equiv (finNegEquiv (2 * N)) _ _ fun j ↦ ?_
    rw [map_pow, evenBiratW1_evenA, inv_pow]; dsimp [finNegEquiv]; rw [finNeg_finNeg]
  rw [hprod, mul_comm _ (evenB K N), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  rw [prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega)
    (fun j : Fin (2 * N) ↦ evenA K N j ^ (2 * N) * (evenA K N j ^ evenPiExp N (finNeg j))⁻¹)]
  have h0 : evenA K N ⟨0, by omega⟩ ^ (2 * N) *
      (evenA K N ⟨0, by omega⟩ ^ evenPiExp N (finNeg ⟨0, by omega⟩))⁻¹ = 1 := by
    have hn0 : finNeg (⟨0, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := by ext; simp
    rw [hn0]; simp [evenPiExp, mul_inv_cancel₀ (pow_ne_zero _ (evenA_ne_zero K N _))]
  rw [h0, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have ha := evenA_ne_zero K N ⟨j.1 + 1, by omega⟩
  have hexp : evenPiExp N (finNeg (⟨j.1 + 1, by omega⟩ : Fin (2 * N))) = 2 * N - (j.1 + 1) := by
    simp only [evenPiExp, finNeg_val, Nat.mod_eq_of_lt (show 2 * N - (j.1 + 1) < 2 * N by omega),
      show 2 * N - (j.1 + 1) ≠ 0 by omega, ↓reduceIte]
  have hpow : evenA K N ⟨j.1 + 1, by omega⟩ ^ (2 * N) =
      evenA K N ⟨j.1 + 1, by omega⟩ ^ (j.1 + 1) *
        evenA K N ⟨j.1 + 1, by omega⟩ ^ (2 * N - (j.1 + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp, hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]

/-- Action of `evenBiratW1` on `evenPiCoeffW1`: $w_1(w_1(C)) = C$. -/
theorem evenBiratW1_evenPiCoeffW1 (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratW1 K N (evenPiCoeffW1 K N) = evenPiCoeff K N hN := by
  rw [← evenBiratW1_evenPiCoeff K N hN]
  exact DFunLike.congr_fun (evenBiratW1_mul_self K N) (evenPiCoeff K N hN)

private def evenRIndex (N : ℕ) (j : Fin (2 * N)) : Fin (2 * N) :=
  if hj : j.1 = 0 then ⟨0, by omega⟩ else ⟨2 * N - j.1, by omega⟩

private lemma evenRIndex_succ (N : ℕ) (k : Fin (2 * N - 1)) :
    evenRIndex N ⟨k.1 + 1, by omega⟩ = ⟨(Fin.rev k).1 + 1, by omega⟩ := by
  ext; simp only [evenRIndex, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Fin.val_rev]
  omega

private lemma evenRIndex_invol (N : ℕ) (j : Fin (2 * N)) :
    evenRIndex N (evenRIndex N j) = j := by
  ext
  by_cases h1 : j.1 = 0
  · simp [evenRIndex, h1]
  · have h2 : 2 * N - j.1 ≠ 0 := by omega
    simp [evenRIndex, h1, h2]; omega

private noncomputable def evenRVal (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    EvenVar N → RatFun K (EvenVar N)
  | Sum.inl j => (evenA K N (finSubFrom 1 j))⁻¹
  | Sum.inr (Sum.inl ()) => evenQ K N ^ (2 * N + 1) * evenB K N
  | Sum.inr (Sum.inr j) =>
    if j.1 = 0 then
      -((∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩) + evenPiCoeff K N hN) /
        (evenF K N ⟨0, by omega⟩ * ∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩)
    else evenF K N (evenRIndex N j)

private noncomputable def evenRP (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    EvenVar N → MvPolynomial (EvenVar N) K
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl ()) =>
    (∏ j : Fin (2 * N), MvPolynomial.X (Sum.inl j)) ^ (2 * N + 1) *
      MvPolynomial.X (Sum.inr (Sum.inl ()))
  | Sum.inr (Sum.inr j) =>
    if j.1 = 0 then
      -((∏ k : Fin (2 * N - 1), MvPolynomial.X (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))) +
        evenPiCoeffPoly K N hN)
    else MvPolynomial.X (Sum.inr (Sum.inr (evenRIndex N j)))

private noncomputable def evenRQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    EvenVar N → MvPolynomial (EvenVar N) K
  | Sum.inl j => MvPolynomial.X (Sum.inl (finSubFrom 1 j))
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr j) =>
    if j.1 = 0 then
      MvPolynomial.X (Sum.inr (Sum.inr ⟨0, by omega⟩)) *
        ∏ k : Fin (2 * N - 1), MvPolynomial.X (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))
    else 1

private lemma prod_evenA_finSubFrom_one_inv (K : Type*) [Field K] (N : ℕ) :
    (∏ j : Fin (2 * N), (evenA K N (finSubFrom 1 j))⁻¹) = (evenQ K N)⁻¹ := by
  rw [Finset.prod_inv_distrib, evenQ_def]
  congr 1
  exact Fintype.prod_equiv (finSubFromEquiv (2 * N) 1) _ _ fun _ ↦ rfl

private lemma aeval_evenRVal_evenPiCoeffPoly (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    MvPolynomial.aeval (evenRVal K N hN) (evenPiCoeffPoly K N hN) = evenPiCoeff K N hN := by
  have hpoly : evenPiCoeffPoly K N hN =
      MvPolynomial.X (Sum.inr (Sum.inl ())) *
        ∏ j : Fin (2 * N), MvPolynomial.X (Sum.inl j) ^ evenPiExp N j := by
    rw [evenPiCoeffPoly, prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega)
      (fun j : Fin (2 * N) ↦ (MvPolynomial.X (Sum.inl j) : MvPolynomial (EvenVar N) K) ^
        evenPiExp N j)]
    simp [evenPiExp, mul_assoc]
  rw [hpoly, evenPiCoeff_eq_prod_exp K N hN, map_mul, map_prod, MvPolynomial.aeval_X,
    evenRVal, evenQ_def, ← Finset.prod_pow]
  have hprod : (∏ j : Fin (2 * N),
      MvPolynomial.aeval (evenRVal K N hN)
        ((MvPolynomial.X (Sum.inl j) : MvPolynomial (EvenVar N) K) ^ evenPiExp N j)) =
      ∏ j : Fin (2 * N), (evenA K N j ^ evenPiExp N (finSubFrom 1 j))⁻¹ := by
    refine Fintype.prod_equiv (finSubFromEquiv (2 * N) 1) _ _ fun j ↦ ?_
    rw [map_pow, MvPolynomial.aeval_X, evenRVal, inv_pow]
    dsimp [finSubFromEquiv]; rw [finSubFrom_finSubFrom]
  rw [hprod, mul_comm _ (evenB K N), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have ha := evenA_ne_zero K N j
  have hsum : evenPiExp N j + evenPiExp N (finSubFrom 1 j) = 2 * N + 1 := by
    have hj := j.isLt; simp only [evenPiExp, finSubFrom_val]
    by_cases hj0 : j.1 = 0
    · simp [hj0, Nat.mod_eq_of_lt (show 1 < 2 * N by omega)]
    · by_cases hj1 : j.1 = 1
      · simp [hj1, show 1 + (2 * N - 1) = 2 * N by omega]; omega
      · have hlt : 1 + (2 * N - j.1) < 2 * N := by omega
        simp [hj0, Nat.mod_eq_of_lt hlt]; omega
  have hpow : evenA K N j ^ (2 * N + 1) =
      evenA K N j ^ evenPiExp N j * evenA K N j ^ evenPiExp N (finSubFrom 1 j) := by
    rw [← pow_add, hsum]
  rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]

private lemma aeval_evenRVal_tailProd (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (∏ k : Fin (2 * N - 1), evenRVal K N hN (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))) =
      ∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩ := by
  refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [evenRVal, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    evenRIndex_succ, Fin.revPerm_apply]

private lemma evenRVal_eq_div (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (v : EvenVar N) :
    evenRVal K N hN v =
      algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenRP K N hN v) /
        algebraMap (MvPolynomial (EvenVar N) K) (RatFun K (EvenVar N)) (evenRQ K N hN v) := by
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp [evenRVal, evenRP, evenRQ, evenA_def, MvPolynomial.fractionRingX_apply]
  · simp [evenRVal, evenRP, evenRQ, evenB_def, evenQ_def, evenA_def,
      MvPolynomial.fractionRingX_apply]
  · simp only [evenRVal, evenRP, evenRQ]
    split_ifs <;> simp [evenF_def, algebraMap_evenPiCoeffPoly, MvPolynomial.fractionRingX_apply]

private lemma evenRVal_aeval_Q_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (v : EvenVar N) :
    MvPolynomial.aeval (evenRVal K N hN) (evenRQ K N hN v) ≠ 0 := by
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp only [evenRQ, MvPolynomial.aeval_X, evenRVal]; exact inv_ne_zero (evenA_ne_zero K N _)
  · simp [evenRQ]
  · simp only [evenRQ]
    split_ifs
    · simp only [map_mul, map_prod, MvPolynomial.aeval_X, aeval_evenRVal_tailProd]
      simp only [evenRVal, ↓reduceIte]
      have hnum : -((∏ k : Fin (2 * N - 1), evenF K N ⟨k.1 + 1, by omega⟩) +
          evenPiCoeff K N hN) ≠ 0 :=
        neg_ne_zero.mpr (evenF_tailProd_add_evenPiCoeff_ne_zero K N hN)
      have htail := evenF_tailProd_ne_zero K N
      have hf0 := evenF_ne_zero K N ⟨0, by omega⟩
      exact mul_ne_zero (div_ne_zero hnum (mul_ne_zero hf0 htail)) htail
    · simp

private lemma evenRVal_aeval_inv (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (v : EvenVar N) :
    MvPolynomial.aeval (evenRVal K N hN) (evenRP K N hN v) /
        MvPolynomial.aeval (evenRVal K N hN) (evenRQ K N hN v) =
      MvPolynomial.fractionRingX K (EvenVar N) v := by
  rcases v with j | ⟨⟨⟩ | j⟩
  · simp [evenRP, evenRQ, evenRVal, evenA_def]
  · simp only [evenRP, evenRQ, map_mul, map_pow, map_prod, map_one, div_one,
      MvPolynomial.aeval_X, evenRVal, prod_evenA_finSubFrom_one_inv, inv_pow]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (evenQ_ne_zero K N)), one_mul, evenB_def]
  · simp only [evenRP, evenRQ]
    split_ifs with hj
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0]
      simp only [map_neg, map_add, map_mul, map_prod, MvPolynomial.aeval_X,
        aeval_evenRVal_tailProd, aeval_evenRVal_evenPiCoeffPoly]
      simp only [evenRVal, ↓reduceIte, ← evenF_def]
      have hnum := evenF_tailProd_add_evenPiCoeff_ne_zero K N hN
      have htail := evenF_tailProd_ne_zero K N
      have hf0 := evenF_ne_zero K N ⟨0, by omega⟩
      field_simp
    · simp only [map_one, div_one, MvPolynomial.aeval_X, evenRVal]
      have hne : (evenRIndex N j).1 ≠ 0 := by
        simp only [evenRIndex, hj, ↓reduceDIte]; omega
      simp [hne, evenRIndex_invol, evenF_def]

/-- Birational diagram involution $r = \pi w_1$ on `RatFun K (EvenVar N)`. -/
noncomputable def evenBiratR (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N) :=
  algEquivOfRatInvolutive (evenRVal K N hN) (evenRP K N hN) (evenRQ K N hN)
    (evenRVal_eq_div K N hN) (evenRVal_aeval_Q_ne_zero K N hN) (evenRVal_aeval_inv K N hN)

/-- Action of `evenBiratR` on $a_j$. -/
@[simp] theorem evenBiratR_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N)) :
    evenBiratR K N hN (evenA K N j) = (evenA K N (finSubFrom 1 j))⁻¹ := by
  rw [evenBiratR, evenA_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratR` on $b$. -/
@[simp] theorem evenBiratR_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratR K N hN (evenB K N) = evenQ K N ^ (2 * N + 1) * evenB K N := by
  rw [evenBiratR, evenB_def, algEquivOfRatInvolutive_fractionRingX]; rfl

/-- Action of `evenBiratR` on $q$. -/
@[simp] theorem evenBiratR_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratR K N hN (evenQ K N) = (evenQ K N)⁻¹ := by
  rw [evenQ_def, map_prod]
  exact (Finset.prod_congr rfl fun j _ ↦ evenBiratR_evenA K N hN j).trans
    (prod_evenA_finSubFrom_one_inv K N)

/-- Action of `evenBiratR` on $f_1$. -/
theorem evenBiratR_evenF_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratR K N hN (evenF K N ⟨0, by omega⟩) =
      -((evenF K N ⟨0, by omega⟩)⁻¹) -
        evenPiCoeff K N hN / (∏ j : Fin (2 * N), evenF K N j) := by
  conv_lhs => rw [evenBiratR, evenF_def, algEquivOfRatInvolutive_fractionRingX]
  simp only [evenRVal, ↓reduceIte]
  rw [prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega)]
  have hf0 := evenF_ne_zero K N ⟨0, by omega⟩
  have htail := evenF_tailProd_ne_zero K N
  field_simp; ring

/-- Action of `evenBiratR` on $f_{k+2}$ (`k : Fin (2 * N - 1)`). -/
theorem evenBiratR_evenF_succ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratR K N hN (evenF K N ⟨k.1 + 1, by omega⟩) =
      evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩ := by
  rw [evenBiratR, evenF_def, algEquivOfRatInvolutive_fractionRingX]
  simp only [evenRVal, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, evenRIndex_succ]

/-- Involutivity of `evenBiratR`. -/
@[simp] theorem evenBiratR_mul_self (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratR K N hN * evenBiratR K N hN = 1 :=
  algEquivOfRatInvolutive_mul_self _ _ _ _ _ _

/-- Square of `evenBiratR` is the identity. -/
@[simp] theorem evenBiratR_sq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratR K N hN ^ 2 = 1 := by
  rw [sq, evenBiratR_mul_self]

/-- `evenBiratR` fixes `evenPiCoeff`. -/
@[simp] theorem evenBiratR_evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratR K N hN (evenPiCoeff K N hN) = evenPiCoeff K N hN := by
  conv_lhs => rw [← algebraMap_evenPiCoeffPoly K N hN, evenBiratR,
    algEquivOfRatInvolutive_algebraMap]
  exact aeval_evenRVal_evenPiCoeffPoly K N hN

/-- Birational cyclic shift generator $\pi = r w_1$ on `RatFun K (EvenVar N)`. -/
@[expose] noncomputable def evenBiratPi (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N) :=
  evenBiratR K N hN * evenBiratW1 K N

/-- Definitional unfolding of `evenBiratPi`. -/
lemma evenBiratPi_def (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN = evenBiratR K N hN * evenBiratW1 K N := rfl

/-- The relation $(\pi w_1)^2 = r^2 = 1$. -/
@[simp] theorem evenBiratPi_mul_w1_sq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (evenBiratPi K N hN * evenBiratW1 K N) ^ 2 = 1 := by
  rw [evenBiratPi_def, mul_assoc, evenBiratW1_mul_self, mul_one, evenBiratR_sq]

/-- Explicit inverse $\pi^{-1} = w_1 r$. -/
theorem evenBiratPi_inv_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (evenBiratPi K N hN)⁻¹ = evenBiratW1 K N * evenBiratR K N hN := by
  rw [evenBiratPi_def, mul_inv_rev, evenBiratW1_inv,
    inv_eq_of_mul_eq_one_right (evenBiratR_mul_self K N hN)]

private lemma finSubFrom_one_finNeg_eq_succ {m : ℕ} (j : Fin m) :
    finSubFrom 1 (finNeg j) = ⟨(j.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := by
  have hj : j.1 < m := j.isLt
  ext; simp only [finSubFrom_val, finNeg_val]
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · rw [Nat.mod_eq_of_lt (by omega : m - j.1 < m), show 1 + (m - (m - j.1)) = j.1 + 1 by omega]

/-- Action of `evenBiratPi` on $a_j$: $\pi(a_j) = a_{(j + 1) \bmod 2N}$. -/
@[simp] theorem evenBiratPi_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N)) :
    evenBiratPi K N hN (evenA K N j) =
      evenA K N ⟨(j.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ := by
  rw [evenBiratPi_def, AlgEquiv.mul_apply, evenBiratW1_evenA, map_inv₀, evenBiratR_evenA,
    inv_inv, finSubFrom_one_finNeg_eq_succ]

/-- Action of `evenBiratPi` on $b$: $\pi(b) = q b$. -/
@[simp] theorem evenBiratPi_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN (evenB K N) = evenQ K N * evenB K N := by
  rw [evenBiratPi_def, AlgEquiv.mul_apply, evenBiratW1_evenB, map_mul, map_pow,
    evenBiratR_evenQ, evenBiratR_evenB, inv_pow, pow_succ]
  have hq : evenQ K N ^ (2 * N) ≠ 0 := pow_ne_zero _ (evenQ_ne_zero K N)
  field_simp

/-- Action of `evenBiratPi` on $q$: $\pi(q) = q$. -/
@[simp] theorem evenBiratPi_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN (evenQ K N) = evenQ K N := by
  rw [evenBiratPi_def, AlgEquiv.mul_apply, evenBiratW1_evenQ, map_inv₀, evenBiratR_evenQ, inv_inv]

/-- Action of `evenBiratPi` on $f_{j+1}$ for $j + 1 < 2N$: $\pi(f_{j+1}) = f_{j+2}$. -/
theorem evenBiratPi_evenF_lt (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) (hj : j.1 + 1 < 2 * N) :
    evenBiratPi K N hN (evenF K N j) = evenF K N ⟨j.1 + 1, hj⟩ := by
  rw [evenBiratPi_def, AlgEquiv.mul_apply, evenBiratW1_evenF]
  have hrev : Fin.rev j = ⟨(2 * N - 2 - j.1) + 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev, evenBiratR_evenF_succ K N hN ⟨2 * N - 2 - j.1, by omega⟩]
  congr 1; ext; simp only [Fin.val_rev]; omega

/-- Action of `evenBiratPi` on $f_{2N}$. -/
theorem evenBiratPi_evenF_last (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN (evenF K N ⟨2 * N - 1, by omega⟩) =
      -(evenPiCoeff K N hN / (∏ k : Fin (2 * N), evenF K N k)) -
        (evenF K N ⟨0, by omega⟩)⁻¹ := by
  rw [evenBiratPi_def, AlgEquiv.mul_apply, evenBiratW1_evenF]
  have hrev : Fin.rev (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev, evenBiratR_evenF_zero]; ring

/-- Exact paper formula (`\eqref{eqns:WA2N-1_f}`) for $\pi(f_{2N})$. -/
theorem evenBiratPi_evenF_last_paper (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN (evenF K N ⟨2 * N - 1, by omega⟩) =
      -(evenQ K N ^ (2 * N - 1) * evenA K N ⟨0, by omega⟩ * evenB K N /
          ((∏ k : Fin (2 * N - 2), evenA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 2)) *
            ∏ k : Fin (2 * N), evenF K N k)) -
        (evenF K N ⟨0, by omega⟩)⁻¹ := by
  rw [evenBiratPi_evenF_last, evenPiCoeff_eq_paper, div_div]

/-- Action of $\pi^{-1}$ on $a_j$: $\pi^{-1}(a_j) = a_{(j + 2N - 1) \bmod 2N}$. -/
theorem evenBiratPi_inv_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N)) :
    (evenBiratPi K N hN)⁻¹ (evenA K N j) =
      evenA K N ⟨(j.1 + (2 * N - 1)) % (2 * N), Nat.mod_lt _ (by omega)⟩ := by
  change (evenBiratPi K N hN).symm (evenA K N j) = _
  rw [AlgEquiv.symm_apply_eq, evenBiratPi_evenA]
  congr 1; ext; dsimp only
  have hj : j.1 < 2 * N := j.isLt
  rw [Nat.add_mod ((j.1 + (2 * N - 1)) % (2 * N)) 1 (2 * N), Nat.mod_mod, ← Nat.add_mod,
    show j.1 + (2 * N - 1) + 1 = j.1 + 2 * N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Action of $\pi^{-1}$ on $b$: $\pi^{-1}(b) = q^{-1} b$. -/
@[simp] theorem evenBiratPi_inv_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (evenBiratPi K N hN)⁻¹ (evenB K N) = (evenQ K N)⁻¹ * evenB K N := by
  change (evenBiratPi K N hN).symm (evenB K N) = _
  rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, evenBiratPi_evenQ, evenBiratPi_evenB,
    ← mul_assoc, inv_mul_cancel₀ (evenQ_ne_zero K N), one_mul]

/-- Action of $\pi^{-1}$ on $q$: $\pi^{-1}(q) = q$. -/
@[simp] theorem evenBiratPi_inv_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (evenBiratPi K N hN)⁻¹ (evenQ K N) = evenQ K N := by
  change (evenBiratPi K N hN).symm (evenQ K N) = _
  rw [AlgEquiv.symm_apply_eq, evenBiratPi_evenQ]

/-- Action of $\pi^{-1}$ on $f_{k+2}$ (`k : Fin (2 * N - 1)`): $\pi^{-1}(f_{k+2}) = f_{k+1}$. -/
theorem evenBiratPi_inv_evenF_succ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    (evenBiratPi K N hN)⁻¹ (evenF K N ⟨k.1 + 1, by omega⟩) =
      evenF K N ⟨k.1, by omega⟩ := by
  change (evenBiratPi K N hN).symm (evenF K N ⟨k.1 + 1, by omega⟩) = _
  rw [AlgEquiv.symm_apply_eq,
    evenBiratPi_evenF_lt K N hN ⟨k.1, by omega⟩ (show (⟨k.1, by omega⟩ : Fin (2 * N)).1 + 1 < 2 * N
      by dsimp; omega)]

/-- Action of $\pi^{-1}$ on $f_1$. -/
theorem evenBiratPi_inv_evenF_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (evenBiratPi K N hN)⁻¹ (evenF K N ⟨0, by omega⟩) =
      -((evenF K N ⟨2 * N - 1, by omega⟩)⁻¹) -
        evenPiCoeffW1 K N / (∏ j : Fin (2 * N), evenF K N j) := by
  rw [evenBiratPi_inv_eq, AlgEquiv.mul_apply, evenBiratR_evenF_zero, map_sub, map_neg,
    map_inv₀, map_div₀, evenBiratW1_evenF, evenBiratW1_evenPiCoeff, evenBiratW1_evenF_prod]
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  rw [hrev0]

/-- Action of $\pi^{-1}$ on `evenPiCoeff`: $\pi^{-1}(C) = w_1(C)$. -/
theorem evenBiratPi_inv_evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (evenBiratPi K N hN)⁻¹ (evenPiCoeff K N hN) = evenPiCoeffW1 K N := by
  rw [evenBiratPi_inv_eq, AlgEquiv.mul_apply, evenBiratR_evenPiCoeff, evenBiratW1_evenPiCoeff]

/-- Action of $\pi$ on `evenPiCoeffW1`: $\pi(w_1(C)) = C$. -/
theorem evenBiratPi_evenPiCoeffW1 (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN (evenPiCoeffW1 K N) = evenPiCoeff K N hN := by
  rw [← evenBiratPi_inv_evenPiCoeff K N hN]
  exact AlgEquiv.apply_symm_apply _ _

/-- Action of $\pi$ on `evenPiCoeff`: $\pi(C) = a_1^{2N} C$. -/
theorem evenBiratPi_evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN (evenPiCoeff K N hN) =
      evenA K N ⟨1, by omega⟩ ^ (2 * N) * evenPiCoeff K N hN := by
  conv_lhs => rw [evenPiCoeff_eq_pow_mul_w1]
  rw [map_mul, map_pow, evenBiratPi_evenA, evenBiratPi_evenPiCoeffW1]
  have h1 : (⟨(0 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) = ⟨1, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

/-- Modular successor `(u + 1) % m` for `u < m` written as a conditional. -/
lemma evenModSucc_eq_ite {m u : ℕ} (hu : u < m) :
    (u + 1) % m = if u + 1 < m then u + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show u + 1 = m by omega, Nat.mod_self]

/-- Symmetry of the cyclic adjacency exponent `evenSExp`. -/
lemma evenSExp_symm (N : ℕ) (i j : Fin (2 * N)) : evenSExp N i j = evenSExp N j i := by
  simp [evenSExp_def, add_comm]

/-- Shift invariance of `evenSExp` under `i ↦ (i + 1) mod 2N`. -/
lemma evenSExp_shift (N : ℕ) (hN : 1 ≤ N) (i j : Fin (2 * N)) :
    evenSExp N ⟨(i.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
      ⟨(j.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ = evenSExp N i j := by
  have hstep : ∀ a b : Fin (2 * N),
      (((a.1 + 1) % (2 * N) + 1) % (2 * N) = (b.1 + 1) % (2 * N)) ↔
        ((a.1 + 1) % (2 * N) = b.1) := by
    intro a b; have ha := a.isLt; have hb := b.isLt
    rw [evenModSucc_eq_ite ha, evenModSucc_eq_ite hb]
    by_cases ha1 : a.1 + 1 < 2 * N <;> by_cases hb1 : b.1 + 1 < 2 * N <;>
      simp only [ha1, hb1, ↓reduceIte]
    · rw [evenModSucc_eq_ite ha1]; split_ifs <;> simp; omega
    · rw [evenModSucc_eq_ite ha1]; split_ifs <;> simp <;> omega
    · rw [Nat.mod_eq_of_lt (show 0 + 1 < 2 * N by omega)]; constructor <;> intro h <;> omega
    · rw [Nat.mod_eq_of_lt (show 0 + 1 < 2 * N by omega)]; constructor <;> intro h <;> omega
  simp only [evenSExp_def, hstep i j, hstep j i]

/-- Reflection invariance of `evenSExp` under `finNeg`. -/
lemma evenSExp_finNeg (N : ℕ) (i j : Fin (2 * N)) :
    evenSExp N (finNeg i) (finNeg j) = evenSExp N i j := by
  have hiff : ∀ a b : Fin (2 * N),
      ((finNeg a).1 + 1) % (2 * N) = (finNeg b).1 ↔ (b.1 + 1) % (2 * N) = a.1 := by
    intro a b; have ha := a.isLt; have hb := b.isLt; simp only [finNeg_val]
    have hneg : ∀ u, u < 2 * N → (2 * N - u) % (2 * N) = if u = 0 then 0 else 2 * N - u := by
      intro u hu; split_ifs with h
      · rw [h, Nat.sub_zero, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hneg a.1 ha, hneg b.1 hb, evenModSucc_eq_ite hb]
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0 <;> simp only [ha0, hb0, ↓reduceIte]
    · rw [Nat.mod_eq_of_lt (show 0 + 1 < 2 * N by omega)]
      split_ifs <;> simp; omega
    · rw [Nat.mod_eq_of_lt (show 0 + 1 < 2 * N by omega)]
      split_ifs <;> simp <;> omega
    · rw [evenModSucc_eq_ite (show 2 * N - a.1 < 2 * N by omega)]
      split_ifs <;> simp <;> omega
    · rw [evenModSucc_eq_ite (show 2 * N - a.1 < 2 * N by omega)]
      split_ifs <;> constructor <;> intro h <;> omega
  simp only [evenSExp_def, hiff i j, hiff j i]; ring

/-- Action of $\pi^m$ on $a_j$: $\pi^m(a_j) = a_{(j + m) \bmod 2N}$. -/
theorem evenBiratPi_pow_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (j : Fin (2 * N)) :
    (evenBiratPi K N hN ^ m) (evenA K N j) =
      evenA K N ⟨(j.1 + m) % (2 * N), Nat.mod_lt _ (by omega)⟩ := by
  induction m generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, evenBiratPi_evenA]; congr 1; ext; dsimp only
    rw [Nat.add_mod ((j.1 + m) % (2 * N)) 1 (2 * N), Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Action of $\pi^m$ on $b$: $\pi^m(b) = q^m b$. -/
theorem evenBiratPi_pow_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (evenBiratPi K N hN ^ m) (evenB K N) = evenQ K N ^ m * evenB K N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, evenBiratPi_evenQ, evenBiratPi_evenB]
    ring

/-- Action of $\pi^m$ on $q$: $\pi^m(q) = q$. -/
@[simp] theorem evenBiratPi_pow_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (evenBiratPi K N hN ^ m) (evenQ K N) = evenQ K N := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, evenBiratPi_evenQ]

/-- Action of $\pi^m$ on $f_{j+1}$ when $j + m < 2N$: $\pi^m(f_{j+1}) = f_{j+m+1}$. -/
theorem evenBiratPi_pow_evenF (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (j : Fin (2 * N)) (hjm : j.1 + m < 2 * N) :
    (evenBiratPi K N hN ^ m) (evenF K N j) = evenF K N ⟨j.1 + m, hjm⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih (by omega),
      evenBiratPi_evenF_lt K N hN _ (by dsimp; omega)]
    congr 1

/-- Conjugation of `evenBiratS` by `evenBiratW1`: $w_1 s_k w_1^{-1} = s_{2N - k}$. -/
theorem evenBiratW1_conj_evenBiratS (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratW1 K N * evenBiratS K N hN k * (evenBiratW1 K N)⁻¹ =
      evenBiratS K N hN (Fin.rev k) := by
  rw [evenBiratW1_inv]
  have hneg_ik : finNeg (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) = ⟨(Fin.rev k).1 + 1, by omega⟩ := by
    ext; simp only [finNeg_val, Fin.val_rev]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hneg_ir : finNeg (⟨(Fin.rev k).1 + 1, by omega⟩ : Fin (2 * N)) = ⟨k.1 + 1, by omega⟩ := by
    rw [← hneg_ik, finNeg_finNeg]
  refine evenBirat_ext (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · simp only [AlgEquiv.mul_apply, evenBiratW1_evenA, map_inv₀]
    have hiff : finNeg j = ⟨k.1 + 1, by omega⟩ ↔ j = ⟨(Fin.rev k).1 + 1, by omega⟩ :=
      ⟨fun h ↦ by rw [← finNeg_finNeg j, h, hneg_ik], fun h ↦ by rw [h, hneg_ir]⟩
    rw [evenBiratS_evenA, evenBiratS_evenA]
    by_cases hj : j = ⟨(Fin.rev k).1 + 1, by omega⟩
    · rw [hj, hneg_ir]; simp [hneg_ik]
    · simp only [hj, mt hiff.mp hj, ↓reduceIte, map_mul, map_pow, evenBiratW1_evenA,
        finNeg_finNeg, hneg_ik, mul_inv, inv_pow, inv_inv]
      have hexp := evenSExp_finNeg N ⟨(Fin.rev k).1 + 1, by omega⟩ j
      rw [hneg_ir] at hexp; rw [hexp]
  · simp only [AlgEquiv.mul_apply, evenBiratW1_evenB, map_mul, map_pow, evenBiratS_evenQ,
      evenBiratS_evenB, evenBiratW1_evenQ, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (evenQ_ne_zero K N)), one_mul]
  · simp only [AlgEquiv.mul_apply, evenBiratW1_evenF]
    have hrev0 : Fin.rev (⟨k.1, by omega⟩ : Fin (2 * N)) = ⟨(Fin.rev k).1 + 1, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    have hrev1 : Fin.rev (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) = ⟨(Fin.rev k).1, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    have hiff0 : Fin.rev j = ⟨k.1, by omega⟩ ↔ j = ⟨(Fin.rev k).1 + 1, by omega⟩ :=
      ⟨fun h ↦ by rw [← Fin.rev_rev j, h, hrev0], fun h ↦ by rw [h, ← hrev0, Fin.rev_rev]⟩
    have hiff1 : Fin.rev j = ⟨k.1 + 1, by omega⟩ ↔ j = ⟨(Fin.rev k).1, by omega⟩ :=
      ⟨fun h ↦ by rw [← Fin.rev_rev j, h, hrev1], fun h ↦ by rw [h, ← hrev1, Fin.rev_rev]⟩
    have hne : (⟨(Fin.rev k).1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨(Fin.rev k).1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hne_k : (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hA : evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N) ≠ 0 :=
      pow_ne_zero _ (evenA_ne_zero K N _)
    have hd1 := evenA_pow_sub_mul_ne_zero K N ⟨(Fin.rev k).1 + 1, by omega⟩
      ⟨(Fin.rev k).1, by omega⟩ ⟨(Fin.rev k).1 + 1, by omega⟩
    have hd2 := one_sub_evenA_pow_mul_ne_zero K N ⟨(Fin.rev k).1 + 1, by omega⟩
      ⟨(Fin.rev k).1, by omega⟩ ⟨(Fin.rev k).1 + 1, by omega⟩
    rw [evenBiratS_evenF, evenBiratS_evenF]
    by_cases hjr : j = ⟨(Fin.rev k).1, by omega⟩
    · rw [hjr, ← hrev1, Fin.rev_rev]
      simp only [hne_k, ↓reduceIte, map_div₀, map_mul, map_sub, map_one, map_pow,
        evenBiratW1_evenF, evenBiratW1_evenA, hrev0, hrev1, hneg_ik, inv_pow]
      rw [mul_comm (evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩) (evenF K N ⟨(Fin.rev k).1, by omega⟩)]
      have hden : 1 - (evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N))⁻¹ *
          evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩ * evenF K N ⟨(Fin.rev k).1, by omega⟩ =
          (evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N) -
            evenF K N ⟨(Fin.rev k).1, by omega⟩ * evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩) /
            evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N) := by field_simp
      rw [hden]; field_simp [hA, hd1, hd2]
    · by_cases hji : j = ⟨(Fin.rev k).1 + 1, by omega⟩
      · rw [hji, ← hrev0, Fin.rev_rev]
        simp only [hne, ↓reduceIte, map_div₀, map_mul, map_sub, map_one, map_pow,
          evenBiratW1_evenF, evenBiratW1_evenA, hrev0, hrev1, hneg_ik, inv_pow]
        rw [mul_comm (evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩)
          (evenF K N ⟨(Fin.rev k).1, by omega⟩)]
        have hden : (evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N))⁻¹ -
            evenF K N ⟨(Fin.rev k).1, by omega⟩ * evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩ =
            (1 - evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N) *
              evenF K N ⟨(Fin.rev k).1, by omega⟩ * evenF K N ⟨(Fin.rev k).1 + 1, by omega⟩) /
              evenA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N) := by field_simp
        rw [hden]; field_simp [hA, hd1, hd2]
      · rw [ite_eq_right (mt hiff0.mp hji), ite_eq_right (mt hiff1.mp hjr), ite_eq_right hjr,
          ite_eq_right hji, evenBiratW1_evenF, Fin.rev_rev]

/-- Conjugation of `evenBiratS` by `evenBiratPi`: $\pi s_{k+1} \pi^{-1} = s_{k+2}$ for
$k + 1 < 2N - 1$. -/
theorem evenBiratPi_conj_evenBiratS_succ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (hk : k.1 + 1 < 2 * N - 1) :
    evenBiratPi K N hN * evenBiratS K N hN k * (evenBiratPi K N hN)⁻¹ =
      evenBiratS K N hN ⟨k.1 + 1, hk⟩ := by
  have hpi_eq : evenBiratPi K N hN * evenBiratS K N hN k =
      evenBiratS K N hN ⟨k.1 + 1, hk⟩ * evenBiratPi K N hN := by
    refine evenBirat_ext (fun j ↦ ?_) (by simp) (fun j ↦ ?_)
    · simp only [AlgEquiv.mul_apply, evenBiratS_evenA, evenBiratPi_evenA]
      set j' : Fin (2 * N) := ⟨(j.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
      set i2 : Fin (2 * N) := ⟨k.1 + 1 + 1, by omega⟩
      have hk2 : (⟨(k.1 + 1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) = i2 := by
        ext; exact Nat.mod_eq_of_lt (by omega)
      have hiff : j = ⟨k.1 + 1, by omega⟩ ↔ j' = i2 := by
        have := j.isLt; simp only [Fin.ext_iff, j', i2, evenModSucc_eq_ite j.isLt]
        split_ifs <;> simp; omega
      have hexp : evenSExp N i2 j' = evenSExp N ⟨k.1 + 1, by omega⟩ j := by
        rw [← hk2]; exact evenSExp_shift N hN ⟨k.1 + 1, by omega⟩ j
      by_cases hj : j = ⟨k.1 + 1, by omega⟩
      · rw [ite_eq_left hj, ite_eq_left (hiff.mp hj), map_inv₀, evenBiratPi_evenA, hk2]
      · rw [ite_eq_right hj, ite_eq_right (mt hiff.mpr hj), map_mul, map_pow, evenBiratPi_evenA,
          evenBiratPi_evenA, hk2, hexp]
    · simp only [AlgEquiv.mul_apply]
      by_cases hlast : j.1 + 1 < 2 * N
      · rw [evenBiratPi_evenF_lt K N hN j hlast, evenBiratS_evenF, evenBiratS_evenF]; dsimp only
        have hiff0 : j = ⟨k.1, by omega⟩ ↔
            (⟨j.1 + 1, hlast⟩ : Fin (2 * N)) = ⟨k.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
        have hiff1 : j = ⟨k.1 + 1, by omega⟩ ↔
            (⟨j.1 + 1, hlast⟩ : Fin (2 * N)) = ⟨k.1 + 1 + 1, by omega⟩ := by simp [Fin.ext_iff]
        have hpi_a : evenBiratPi K N hN (evenA K N ⟨k.1 + 1, by omega⟩) =
            evenA K N ⟨k.1 + 1 + 1, by omega⟩ := by
          rw [evenBiratPi_evenA]; congr 1; ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        have hpi_f0 := evenBiratPi_evenF_lt K N hN ⟨k.1, by omega⟩ (by dsimp; omega)
        have hpi_f1 := evenBiratPi_evenF_lt K N hN ⟨k.1 + 1, by omega⟩ (by dsimp; omega)
        dsimp only at hpi_f0 hpi_f1
        by_cases hj0 : j = ⟨k.1, by omega⟩
        · rw [ite_eq_left hj0, ite_eq_left (hiff0.mp hj0)]
          simp only [map_div₀, map_mul, map_sub, map_one, map_pow, hpi_a, hpi_f0, hpi_f1]
        · by_cases hj1 : j = ⟨k.1 + 1, by omega⟩
          · rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right (mt hiff0.mpr hj0),
              ite_eq_left (hiff1.mp hj1)]
            simp only [map_div₀, map_mul, map_sub, map_one, map_pow, hpi_a, hpi_f0, hpi_f1]
          · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right (mt hiff0.mpr hj0),
              ite_eq_right (mt hiff1.mpr hj1), evenBiratPi_evenF_lt K N hN j hlast]
      · have hj_last : j = ⟨2 * N - 1, by omega⟩ := by ext; have := j.isLt; dsimp only; omega
        rw [hj_last, evenBiratS_evenF]
        have hne0 : (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne1 : (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hs_f0 : evenBiratS K N hN ⟨k.1 + 1, hk⟩ (evenF K N ⟨0, by omega⟩) =
            evenF K N ⟨0, by omega⟩ := by
          rw [evenBiratS_evenF,
            ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
            ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
        rw [ite_eq_right hne0, ite_eq_right hne1, evenBiratPi_evenF_last, map_sub, map_neg,
          map_div₀, map_inv₀, evenBiratS_evenPiCoeff, ite_eq_right (by dsimp; omega),
          evenBiratS_evenF_prod, hs_f0]
  rw [hpi_eq, mul_inv_cancel_right]

/-- Action of $s_0 = \pi^{-1} s_1 \pi$ on $a_j$. -/
theorem evenS0_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N)) :
    ((evenBiratPi K N hN)⁻¹ * evenBiratS K N hN ⟨0, by omega⟩ * evenBiratPi K N hN)
        (evenA K N j) =
      if j = ⟨0, by omega⟩ then (evenA K N ⟨0, by omega⟩)⁻¹
      else evenA K N j * evenA K N ⟨0, by omega⟩ ^ evenSExp N ⟨0, by omega⟩ j := by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, evenBiratPi_evenA, evenBiratS_evenA]
  set j' : Fin (2 * N) := ⟨(j.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
  have h0_eq : (⟨(0 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) = ⟨1, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  have h1_inv : (⟨(1 + (2 * N - 1)) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) =
      ⟨0, by omega⟩ := by ext; dsimp only; rw [show 1 + (2 * N - 1) = 2 * N by omega, Nat.mod_self]
  have hiff : j' = ⟨1, by omega⟩ ↔ j = ⟨0, by omega⟩ := by
    have := j.isLt; simp only [Fin.ext_iff, j', evenModSucc_eq_ite j.isLt]
    split_ifs <;> simp; omega
  have hback : (evenBiratPi K N hN)⁻¹ (evenA K N j') = evenA K N j := by
    rw [← evenBiratPi_evenA K N hN j]; exact AlgEquiv.symm_apply_apply _ _
  have hexp : evenSExp N ⟨1, by omega⟩ j' = evenSExp N ⟨0, by omega⟩ j := by
    rw [← h0_eq]; exact evenSExp_shift N hN ⟨0, by omega⟩ j
  by_cases hj : j = ⟨0, by omega⟩
  · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj, map_inv₀, evenBiratPi_inv_evenA, h1_inv]
  · rw [ite_eq_right (mt hiff.mp hj), ite_eq_right hj, map_mul, map_pow, hback,
      evenBiratPi_inv_evenA, h1_inv, hexp]

/-- Action of $s_0 = \pi^{-1} s_1 \pi$ on $b$. -/
theorem evenS0_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    ((evenBiratPi K N hN)⁻¹ * evenBiratS K N hN ⟨0, by omega⟩ * evenBiratPi K N hN)
        (evenB K N) = evenB K N := by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, evenBiratPi_evenB, map_mul, evenBiratS_evenQ,
    evenBiratS_evenB, map_mul, evenBiratPi_inv_evenQ, evenBiratPi_inv_evenB, ← mul_assoc,
    mul_inv_cancel₀ (evenQ_ne_zero K N), one_mul]

end BirationalGenerators

end Papers.arxiv_2304_03467

end
