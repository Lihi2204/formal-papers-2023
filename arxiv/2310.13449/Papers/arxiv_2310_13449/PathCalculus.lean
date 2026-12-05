module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Discrete Differential Calculus on Vertex Path Modules

Formalization of the first part of Section 2 (`\label{s2}`, lines 240–277) of Shiquan Ren,
*Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent
Homology* (`arXiv:2310.13449v1`, `main.tex`), covering elementary
$n$-paths and graded path chain modules ($\Lambda_n(V)$, $\Lambda_*(V)$), vertex partial
derivatives $\frac{\partial}{\partial v}$ and partial differentiations $dv$ with square-zero and
anticommutativity over general commutative rings, exterior algebra actions on $\Lambda_*(V)$, and
odd-degree multivector square-zero. All results are proved under standard Lean axioms.

## Main declarations

- **Elementary paths and path chain modules**: `ElementaryPath`, `PathChain`, `GradedPathChain`.
- **Discrete partial derivatives and differentiations**: `pathPartialDerivZero`,
  `pathPartialDerivSucc`, `gradedPathPartialDeriv`, `pathPartialDiff`, `gradedPathPartialDiff`,
  `pathPartialDerivSucc_comp_self`, `pathPartialDerivSucc_anticomm`,
  `gradedPathPartialDeriv_comp_self`, `gradedPathPartialDeriv_anticomm`,
  `pathPartialDiff_comp_self`, `pathPartialDiff_anticomm`, `gradedPathPartialDiff_comp_self`,
  `gradedPathPartialDiff_anticomm`.
- **Exterior algebra actions and odd-degree square-zero**: `vertexExtGen`,
  `vertexExtGen_mem_exteriorPower_one`, `linearCombination_gradedPathPartialDeriv_sq`,
  `linearCombination_gradedPathPartialDiff_sq`, `extLowerPathAction`, `extUpperPathAction`,
  `odd_exteriorPower_mul_self_eq_zero`.

## Source correspondence

- Lines 245–268:
  `ElementaryPath`, `PathChain`, `GradedPathChain`, `pathPartialDerivZero`, `pathPartialDerivSucc`,
  `gradedPathPartialDeriv`, `pathPartialDiff`, `gradedPathPartialDiff` (modeling
  $dv : \Lambda_n(V) \to \Lambda_{n+1}(V)$ in `\label{eq-2.x5}` on $(n+1)$-tuples $u_0 \ldots u_n$
  with $n + 2$ insertion indices $0 \le i \le n + 1$, where line 267 writes $u_0 \ldots u_{n-1}$
  and $\sum_{i=0}^n$).
- Lines 269–277: `pathPartialDerivSucc_comp_self`, `pathPartialDerivSucc_anticomm`,
  `gradedPathPartialDeriv_comp_self`, `gradedPathPartialDeriv_anticomm`,
  `pathPartialDiff_comp_self`, `pathPartialDiff_anticomm`, `gradedPathPartialDiff_comp_self`,
  `gradedPathPartialDiff_anticomm`, `vertexExtGen`, `extLowerPathAction`, `extUpperPathAction`,
  `odd_exteriorPower_mul_self_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open scoped BigOperators DirectSum

attribute [local instance] Classical.propDecidable

/-! ### 1. Elementary Paths and Graded Path Chain Modules -/

/-- An elementary $n$-path on `V` is an ordered $(n + 1)$-tuple of vertices in `V`. -/
abbrev ElementaryPath (V : Type*) (n : ℕ) : Type _ := Fin (n + 1) → V

/-- The free $R$-module $\Lambda_n(V)$ of formal $R$-linear combinations of elementary $n$-paths. -/
abbrev PathChain (V : Type*) (R : Type*) [Semiring R] (n : ℕ) : Type _ := ElementaryPath V n →₀ R

/-- The graded free $R$-module $\Lambda_*(V) = \bigoplus_{n \in \mathbb{N}} \Lambda_n(V)$. -/
abbrev GradedPathChain (V : Type*) (R : Type*) [Semiring R] : Type _ := ⨁ n : ℕ, PathChain V R n

/-! ### 2. Discrete Partial Derivatives and Partial Differentiations -/

section Semiring

variable {V : Type*} {R : Type*} [Semiring R]

/-- On degree $0$, the vertex partial derivative into `PUnit` is the zero linear map. -/
def pathPartialDerivZero (_ : V) : PathChain V R 0 →ₗ[R] PUnit.{1} := 0

/-- Definitional formula for `pathPartialDerivZero`. -/
theorem pathPartialDerivZero_def (v : V) : pathPartialDerivZero (R := R) v = 0 := by rfl

@[simp, grind =]
theorem pathPartialDerivZero_apply (v : V) (x : PathChain V R 0) :
    pathPartialDerivZero v x = 0 := by rfl

end Semiring

section Ring

variable {V : Type*} {R : Type*} [Ring R]

/-- The vertex partial derivative $\frac{\partial}{\partial v} : \Lambda_{n+1}(V) \to \Lambda_n(V)$
over any ring `R` (generalizing domain and $2$-invertibility assumptions). -/
def pathPartialDerivSucc (v : V) (n : ℕ) : PathChain V R (n + 1) →ₗ[R] PathChain V R n :=
  Finsupp.linearCombination R fun p : ElementaryPath V (n + 1) ↦
    ∑ i : Fin (n + 2),
      (if v = p i then (-1 : R) ^ (i : ℕ) else 0) • Finsupp.single (i.removeNth p) (1 : R)

/-- Definitional formula for `pathPartialDerivSucc`. -/
theorem pathPartialDerivSucc_def (v : V) (n : ℕ) :
    pathPartialDerivSucc (R := R) v n =
      Finsupp.linearCombination R fun p : ElementaryPath V (n + 1) ↦
        ∑ i : Fin (n + 2),
          (if v = p i then (-1 : R) ^ (i : ℕ) else 0) •
            Finsupp.single (i.removeNth p) (1 : R) := by rfl

@[simp, grind =]
theorem pathPartialDerivSucc_single (v : V) (n : ℕ) (p : ElementaryPath V (n + 1)) (r : R) :
    pathPartialDerivSucc v n (Finsupp.single p r) =
      r • ∑ i : Fin (n + 2),
        (if v = p i then (-1 : R) ^ (i : ℕ) else 0) • Finsupp.single (i.removeNth p) (1 : R) := by
  simp [pathPartialDerivSucc_def]

/-- Evaluation of `pathPartialDerivSucc` on a basis generator `Finsupp.single p 1`. -/
theorem pathPartialDerivSucc_single_one (v : V) (n : ℕ) (p : ElementaryPath V (n + 1)) :
    pathPartialDerivSucc (R := R) v n (Finsupp.single p 1) =
      ∑ i : Fin (n + 2),
        (if v = p i then (-1 : R) ^ (i : ℕ) else 0) • Finsupp.single (i.removeNth p) (1 : R) := by
  simp

/-- The graded vertex partial derivative
$\frac{\partial}{\partial v} : \Lambda_*(V) \to \Lambda_*(V)$ of degree $-1$, vanishing on degree
$0$. -/
def gradedPathPartialDeriv (v : V) : GradedPathChain V R →ₗ[R] GradedPathChain V R :=
  DirectSum.toModule R ℕ (GradedPathChain V R) fun
    | 0 => 0
    | n + 1 => DirectSum.lof R ℕ (fun k ↦ PathChain V R k) n ∘ₗ pathPartialDerivSucc v n

/-- Definitional formula for `gradedPathPartialDeriv`. -/
theorem gradedPathPartialDeriv_def (v : V) :
    gradedPathPartialDeriv (R := R) v = DirectSum.toModule R ℕ (GradedPathChain V R) fun
      | 0 => 0
      | n + 1 => DirectSum.lof R ℕ (fun k ↦ PathChain V R k) n ∘ₗ pathPartialDerivSucc v n := by rfl

@[simp, grind =]
theorem gradedPathPartialDeriv_lof_zero (v : V) (x : PathChain V R 0) :
    gradedPathPartialDeriv v (DirectSum.lof R ℕ (fun k ↦ PathChain V R k) 0 x) = 0 := by
  simp [gradedPathPartialDeriv_def]

@[simp, grind =]
theorem gradedPathPartialDeriv_lof_succ (v : V) (n : ℕ) (x : PathChain V R (n + 1)) :
    gradedPathPartialDeriv v (DirectSum.lof R ℕ (fun k ↦ PathChain V R k) (n + 1) x) =
      DirectSum.lof R ℕ (fun k ↦ PathChain V R k) n (pathPartialDerivSucc v n x) := by
  simp [gradedPathPartialDeriv_def]

/-- The vertex partial differentiation $dv : \Lambda_n(V) \to \Lambda_{n+1}(V)$ over any ring `R`,
given by alternating insertion of `v` across all `Fin (n + 2)` positions. -/
def pathPartialDiff (v : V) (n : ℕ) : PathChain V R n →ₗ[R] PathChain V R (n + 1) :=
  Finsupp.linearCombination R fun u : ElementaryPath V n ↦
    ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (i.insertNth v u) (1 : R)

/-- Definitional formula for `pathPartialDiff`. -/
theorem pathPartialDiff_def (v : V) (n : ℕ) :
    pathPartialDiff (R := R) v n =
      Finsupp.linearCombination R fun u : ElementaryPath V n ↦
        ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (i.insertNth v u) (1 : R) := by rfl

@[simp, grind =]
theorem pathPartialDiff_single (v : V) (n : ℕ) (u : ElementaryPath V n) (r : R) :
    pathPartialDiff v n (Finsupp.single u r) =
      r • ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (i.insertNth v u) (1 : R) := by
  simp [pathPartialDiff_def]

/-- Evaluation of `pathPartialDiff` on a basis generator `Finsupp.single u 1`. -/
theorem pathPartialDiff_single_one (v : V) (n : ℕ) (u : ElementaryPath V n) :
    pathPartialDiff (R := R) v n (Finsupp.single u 1) =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (i.insertNth v u) (1 : R) := by
  simp

/-- The graded vertex partial differentiation $dv : \Lambda_*(V) \to \Lambda_*(V)$ of degree $+1$.
-/
def gradedPathPartialDiff (v : V) : GradedPathChain V R →ₗ[R] GradedPathChain V R :=
  DirectSum.toModule R ℕ (GradedPathChain V R) fun n ↦
    DirectSum.lof R ℕ (fun k ↦ PathChain V R k) (n + 1) ∘ₗ pathPartialDiff v n

/-- Definitional formula for `gradedPathPartialDiff`. -/
theorem gradedPathPartialDiff_def (v : V) :
    gradedPathPartialDiff (R := R) v =
      DirectSum.toModule R ℕ (GradedPathChain V R) fun n ↦
        DirectSum.lof R ℕ (fun k ↦ PathChain V R k) (n + 1) ∘ₗ pathPartialDiff v n := by rfl

@[simp, grind =]
theorem gradedPathPartialDiff_lof (v : V) (n : ℕ) (x : PathChain V R n) :
    gradedPathPartialDiff v (DirectSum.lof R ℕ (fun k ↦ PathChain V R k) n x) =
      DirectSum.lof R ℕ (fun k ↦ PathChain V R k) (n + 1) (pathPartialDiff v n x) := by
  simp [gradedPathPartialDiff_def]

end Ring

/-! ### 3. Square-Zero, Anticommutativity, and Exterior Algebra Actions -/

namespace ElementaryPath

private lemma succ_succAbove_of_le {n : ℕ} {a b : Fin (n + 2)} (h : a ≤ b) :
    b.succ.succAbove a = a.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _
    (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)

private lemma castSucc_succAbove_of_le {n : ℕ} {a b : Fin (n + 2)} (h : a ≤ b) :
    a.castSucc.succAbove b = b.succ :=
  Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; exact h)

private def swapRemoveIdx {n : ℕ} (ij : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
  if h : (ij.2 : ℕ) < (ij.1 : ℕ) then (ij.2.castSucc, ⟨(ij.1 : ℕ) - 1, by omega⟩)
  else (ij.2.succ, ⟨ij.1, by omega⟩)

private lemma swapRemoveIdx_involutive {n : ℕ} : Function.Involutive (swapRemoveIdx (n := n)) := by
  intro ⟨i, j⟩
  by_cases h : (j : ℕ) < (i : ℕ)
  · simp only [swapRemoveIdx, h, ↓reduceDIte, Fin.val_castSucc, show ¬ ((i : ℕ) - 1 < (j : ℕ))
      by omega]
    exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
  · simp only [swapRemoveIdx, h, ↓reduceDIte, Fin.val_succ, show (i : ℕ) < (j : ℕ) + 1 by omega]
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))

private def swapRemoveEquiv (n : ℕ) : (Fin (n + 3) × Fin (n + 2)) ≃ (Fin (n + 3) × Fin (n + 2)) :=
  swapRemoveIdx_involutive.toPerm

private lemma removeNth_removeNth_swap {V : Type*} {n : ℕ} (p : ElementaryPath V (n + 2))
    (a b : Fin (n + 2)) (hab : a ≤ b) :
    a.removeNth (b.succ.removeNth p) = b.removeNth (a.castSucc.removeNth p) := by
  ext k; simp only [Fin.removeNth]; congr 1; ext; simp only [Fin.succAbove]
  split_ifs with h1 h2 h3 h4 h5 <;>
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private def swapInsertIdx {n : ℕ} (ij : Fin (n + 2) × Fin (n + 3)) : Fin (n + 2) × Fin (n + 3) :=
  if h : (ij.2 : ℕ) ≤ (ij.1 : ℕ) then (⟨ij.2, by omega⟩, ij.1.succ)
  else (⟨(ij.2 : ℕ) - 1, by omega⟩, ij.1.castSucc)

private lemma swapInsertIdx_involutive {n : ℕ} : Function.Involutive (swapInsertIdx (n := n)) := by
  intro ⟨i, j⟩
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · simp only [swapInsertIdx, h, ↓reduceDIte, Fin.val_succ, show ¬ ((i : ℕ) + 1 ≤ (j : ℕ)) by omega]
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · simp only [swapInsertIdx, h, ↓reduceDIte, Fin.val_castSucc, show (i : ℕ) ≤ (j : ℕ) - 1 by omega]
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))

private def swapInsertEquiv (n : ℕ) : (Fin (n + 2) × Fin (n + 3)) ≃ (Fin (n + 2) × Fin (n + 3)) :=
  swapInsertIdx_involutive.toPerm

private lemma insertNth_insertNth_swap {V : Type*} {n : ℕ} (u v : V) (p : ElementaryPath V n)
    (a b : Fin (n + 2)) (hab : a ≤ b) :
    a.castSucc.insertNth (α := fun _ ↦ V) v (b.insertNth (α := fun _ ↦ V) u p) =
      b.succ.insertNth (α := fun _ ↦ V) u (a.insertNth (α := fun _ ↦ V) v p) := by
  rw [Fin.insertNth_eq_iff]; refine ⟨?_, Fin.insertNth_eq_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← succ_succAbove_of_le hab, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rw [Fin.removeNth_apply, castSucc_succAbove_of_le hab, Fin.insertNth_apply_same]
  · rw [← removeNth_removeNth_swap _ a b hab, Fin.removeNth_insertNth, Fin.removeNth_insertNth]

end ElementaryPath

section Anticomm

private lemma sum_eq_zero_of_equiv_neg {α M : Type*} [Fintype α] [AddCommGroup M]
    (e : α ≃ α) (P : α → Prop) (hP : ∀ x, P x ↔ ¬ P (e x)) (he : ∀ x, e (e x) = x)
    (f : α → M) (hf : ∀ x, f (e x) = -f x) : ∑ x : α, f x = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  suffices hbij : ∑ x ∈ Finset.univ.filter P, f x =
      -∑ x ∈ Finset.univ.filter (fun x ↦ ¬ P x), f x by rw [hbij, neg_add_cancel]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun x _ ↦ e x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hP (e y)).mpr (by simpa [he y] using (Finset.mem_filter.mp hy).2)⟩, he y⟩)
    (fun x _ ↦ by rw [hf x, neg_neg])

variable {V : Type*} {R : Type*} [CommRing R]

private def derivDoubleTerm (u v : V) {n : ℕ} (p : ElementaryPath V (n + 2))
    (ij : Fin (n + 3) × Fin (n + 2)) : PathChain V R n :=
  (if u = p ij.1 ∧ v = ij.1.removeNth p ij.2 then
    (-1 : R) ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) else 0) •
    Finsupp.single (ij.2.removeNth (ij.1.removeNth p)) (1 : R)

private lemma pathPartialDerivSucc_comp_single (u v : V) (n : ℕ) (p : ElementaryPath V (n + 2)) :
    pathPartialDerivSucc (R := R) v n (pathPartialDerivSucc u (n + 1) (Finsupp.single p 1)) =
      ∑ ij : Fin (n + 3) × Fin (n + 2), derivDoubleTerm u v p ij := by
  rw [pathPartialDerivSucc_single_one, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, pathPartialDerivSucc_single_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, derivDoubleTerm]; congr 1
  by_cases hu : u = p i <;> by_cases hv : v = i.removeNth p j <;> simp [hu, hv, pow_add]

private lemma derivDoubleTerm_swapRemoveEquiv (u v : V) {n : ℕ}
    (p : ElementaryPath V (n + 2)) (ij : Fin (n + 3) × Fin (n + 2)) :
    derivDoubleTerm (R := R) u v p (ElementaryPath.swapRemoveEquiv n ij) =
      -derivDoubleTerm (R := R) v u p ij := by
  rcases ij with ⟨i, j⟩
  change derivDoubleTerm u v p (ElementaryPath.swapRemoveIdx (i, j)) =
    -derivDoubleTerm v u p (i, j)
  by_cases h : (j : ℕ) < (i : ℕ)
  · let b : Fin (n + 2) := ⟨(i : ℕ) - 1, by omega⟩
    have hi : i = b.succ := by ext; simp [b]; omega
    have hjb : j ≤ b := by simp only [Fin.le_def, b]; omega
    have hsign : (-1 : R) ^ ((j : ℕ) + (b : ℕ)) = -((-1 : R) ^ (((b : ℕ) + 1) + (j : ℕ))) := by
      rw [show ((b : ℕ) + 1) + (j : ℕ) = ((j : ℕ) + (b : ℕ)) + 1 by omega, pow_succ, mul_neg_one,
        neg_neg]
    simp only [ElementaryPath.swapRemoveIdx, h, ↓reduceDIte]
    change derivDoubleTerm u v p (j.castSucc, b) = -derivDoubleTerm v u p (i, j)
    rw [hi, derivDoubleTerm, derivDoubleTerm, Fin.removeNth_apply, Fin.removeNth_apply,
      ElementaryPath.succ_succAbove_of_le hjb, ElementaryPath.castSucc_succAbove_of_le hjb,
      ElementaryPath.removeNth_removeNth_swap p j b hjb]
    by_cases hc : u = p j.castSucc ∧ v = p b.succ
    · simp only [hc, and_self, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, hsign, neg_smul]
    · simp only [hc, show ¬ (v = p b.succ ∧ u = p j.castSucc) from fun h' ↦ hc ⟨h'.2, h'.1⟩,
        ↓reduceIte, zero_smul, neg_zero]
  · let a : Fin (n + 2) := ⟨(i : ℕ), by omega⟩
    have hi : i = a.castSucc := by ext; rfl
    have haj : a ≤ j := by simp only [Fin.le_def, a]; omega
    have hsign : (-1 : R) ^ (((j : ℕ) + 1) + (a : ℕ)) = -((-1 : R) ^ ((a : ℕ) + (j : ℕ))) := by
      rw [show ((j : ℕ) + 1) + (a : ℕ) = ((a : ℕ) + (j : ℕ)) + 1 by omega, pow_succ, mul_neg_one]
    simp only [ElementaryPath.swapRemoveIdx, h, ↓reduceDIte]
    change derivDoubleTerm u v p (j.succ, a) = -derivDoubleTerm v u p (i, j)
    rw [hi, derivDoubleTerm, derivDoubleTerm, Fin.removeNth_apply, Fin.removeNth_apply,
      ElementaryPath.succ_succAbove_of_le haj, ElementaryPath.castSucc_succAbove_of_le haj,
      ElementaryPath.removeNth_removeNth_swap p a j haj]
    by_cases hc : u = p j.succ ∧ v = p a.castSucc
    · simp only [hc, and_self, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, hsign, neg_smul]
    · simp only [hc, show ¬ (v = p a.castSucc ∧ u = p j.succ) from fun h' ↦ hc ⟨h'.2, h'.1⟩,
        ↓reduceIte, zero_smul, neg_zero]

/-- Over any commutative ring `R`,
$\frac{\partial}{\partial v} \circ \frac{\partial}{\partial v} = 0$ in all positive degrees. -/
theorem pathPartialDerivSucc_comp_self (v : V) (n : ℕ) :
    pathPartialDerivSucc (R := R) v n ∘ₗ pathPartialDerivSucc (R := R) v (n + 1) = 0 := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [pathPartialDerivSucc_comp_single]
  refine sum_eq_zero_of_equiv_neg (ElementaryPath.swapRemoveEquiv n)
    (fun ij ↦ (ij.2 : ℕ) < (ij.1 : ℕ)) (fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_)
    ElementaryPath.swapRemoveIdx_involutive _ (derivDoubleTerm_swapRemoveEquiv v v p)
  change j < i ↔ ¬ ((ElementaryPath.swapRemoveIdx (⟨i, hi⟩, ⟨j, hj⟩)).2 : ℕ) <
    ((ElementaryPath.swapRemoveIdx (⟨i, hi⟩, ⟨j, hj⟩)).1 : ℕ)
  by_cases h : j < i
  · exact iff_of_true h (by
      simp only [ElementaryPath.swapRemoveIdx, Fin.val_mk, Fin.val_castSucc, h, ↓reduceDIte]; omega)
  · exact iff_of_false h (not_not.mpr (by
      simp only [ElementaryPath.swapRemoveIdx, Fin.val_mk, Fin.val_succ, h, ↓reduceDIte]; omega))

@[simp, grind =]
theorem pathPartialDerivSucc_pathPartialDerivSucc (v : V) (n : ℕ) (x : PathChain V R (n + 2)) :
    pathPartialDerivSucc v n (pathPartialDerivSucc v (n + 1) x) = 0 :=
  LinearMap.congr_fun (pathPartialDerivSucc_comp_self v n) x

/-- Degreewise anticommutativity of vertex partial derivatives over any commutative ring `R`. -/
theorem pathPartialDerivSucc_anticomm (u v : V) (n : ℕ) :
    pathPartialDerivSucc (R := R) v n ∘ₗ pathPartialDerivSucc (R := R) u (n + 1) =
      -(pathPartialDerivSucc (R := R) u n ∘ₗ pathPartialDerivSucc (R := R) v (n + 1)) := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply]
  rw [pathPartialDerivSucc_comp_single, pathPartialDerivSucc_comp_single, ← Finset.sum_neg_distrib,
    ← (ElementaryPath.swapRemoveEquiv n).sum_comp]
  exact Fintype.sum_congr _ _ fun ij ↦ derivDoubleTerm_swapRemoveEquiv u v p ij

/-- The graded vertex partial derivative squares to zero on $\Lambda_*(V)$. -/
theorem gradedPathPartialDeriv_comp_self (v : V) :
    gradedPathPartialDeriv (R := R) v ∘ₗ gradedPathPartialDeriv (R := R) v = 0 :=
  DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun x ↦ by rcases k with _ | _ | n <;> simp

@[simp, grind =]
theorem gradedPathPartialDeriv_gradedPathPartialDeriv (v : V) (x : GradedPathChain V R) :
    gradedPathPartialDeriv v (gradedPathPartialDeriv v x) = 0 :=
  LinearMap.congr_fun (gradedPathPartialDeriv_comp_self v) x

/-- Graded vertex partial derivatives anticommute on $\Lambda_*(V)$. -/
theorem gradedPathPartialDeriv_anticomm (u v : V) :
    gradedPathPartialDeriv (R := R) v ∘ₗ gradedPathPartialDeriv (R := R) u =
      -(gradedPathPartialDeriv (R := R) u ∘ₗ gradedPathPartialDeriv (R := R) v) :=
  DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun x ↦ by
    rcases k with _ | _ | n
    · simp
    · simp
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
        gradedPathPartialDeriv_lof_succ]
      rw [← map_neg (DirectSum.lof R ℕ (fun k ↦ PathChain V R k) n)]
      exact congrArg _ (LinearMap.congr_fun (pathPartialDerivSucc_anticomm u v n) x)

private def diffDoubleTerm (u v : V) {n : ℕ} (p : ElementaryPath V n)
    (ij : Fin (n + 2) × Fin (n + 3)) : PathChain V R (n + 2) :=
  (-1 : R) ^ ((ij.1 : ℕ) + (ij.2 : ℕ)) •
    Finsupp.single (ij.2.insertNth (α := fun _ ↦ V) v (ij.1.insertNth (α := fun _ ↦ V) u p)) 1

private lemma pathPartialDiff_comp_single (u v : V) (n : ℕ) (p : ElementaryPath V n) :
    pathPartialDiff (R := R) v (n + 1) (pathPartialDiff u n (Finsupp.single p 1)) =
      ∑ ij : Fin (n + 2) × Fin (n + 3), diffDoubleTerm u v p ij := by
  rw [pathPartialDiff_single_one, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, pathPartialDiff_single_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← pow_add]; rfl

private lemma diffDoubleTerm_swapInsertEquiv (u v : V) {n : ℕ} (p : ElementaryPath V n)
    (ij : Fin (n + 2) × Fin (n + 3)) :
    diffDoubleTerm (R := R) u v p (ElementaryPath.swapInsertEquiv n ij) =
      -diffDoubleTerm (R := R) v u p ij := by
  rcases ij with ⟨i, j⟩
  change diffDoubleTerm u v p (ElementaryPath.swapInsertIdx (i, j)) =
    -diffDoubleTerm v u p (i, j)
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · let a : Fin (n + 2) := ⟨(j : ℕ), by omega⟩
    have hj : j = a.castSucc := by ext; rfl
    have hai : a ≤ i := by simp only [Fin.le_def, a]; omega
    have hsign : (-1 : R) ^ ((a : ℕ) + ((i : ℕ) + 1)) = -((-1 : R) ^ ((i : ℕ) + (a : ℕ))) := by
      rw [show (a : ℕ) + ((i : ℕ) + 1) = ((i : ℕ) + (a : ℕ)) + 1 by omega, pow_succ, mul_neg_one]
    simp only [ElementaryPath.swapInsertIdx, h, ↓reduceDIte]
    change diffDoubleTerm u v p (a, i.succ) = -diffDoubleTerm v u p (i, j)
    rw [hj, diffDoubleTerm, diffDoubleTerm, ← ElementaryPath.insertNth_insertNth_swap v u p a i hai]
    simp only [Fin.val_succ, Fin.val_castSucc, hsign, neg_smul]
  · let b : Fin (n + 2) := ⟨(j : ℕ) - 1, by omega⟩
    have hj : j = b.succ := by ext; simp [b]; omega
    have hib : i ≤ b := by simp only [Fin.le_def, b]; omega
    have hsign : (-1 : R) ^ ((b : ℕ) + (i : ℕ)) = -((-1 : R) ^ ((i : ℕ) + ((b : ℕ) + 1))) := by
      rw [show (i : ℕ) + ((b : ℕ) + 1) = ((b : ℕ) + (i : ℕ)) + 1 by omega, pow_succ, mul_neg_one,
        neg_neg]
    simp only [ElementaryPath.swapInsertIdx, h, ↓reduceDIte]
    change diffDoubleTerm u v p (b, i.castSucc) = -diffDoubleTerm v u p (i, j)
    rw [hj, diffDoubleTerm, diffDoubleTerm, ElementaryPath.insertNth_insertNth_swap u v p i b hib]
    simp only [Fin.val_succ, Fin.val_castSucc, hsign, neg_smul]

/-- Over any commutative ring `R`, $dv \circ dv = 0$ (including in characteristic $2$). -/
theorem pathPartialDiff_comp_self (v : V) (n : ℕ) :
    pathPartialDiff (R := R) v (n + 1) ∘ₗ pathPartialDiff (R := R) v n = 0 := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [pathPartialDiff_comp_single]
  refine sum_eq_zero_of_equiv_neg (ElementaryPath.swapInsertEquiv n)
    (fun ij ↦ (ij.2 : ℕ) ≤ (ij.1 : ℕ)) (fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_)
    ElementaryPath.swapInsertIdx_involutive _ (diffDoubleTerm_swapInsertEquiv v v p)
  change j ≤ i ↔ ¬ ((ElementaryPath.swapInsertIdx (⟨i, hi⟩, ⟨j, hj⟩)).2 : ℕ) ≤
    ((ElementaryPath.swapInsertIdx (⟨i, hi⟩, ⟨j, hj⟩)).1 : ℕ)
  by_cases h : j ≤ i
  · exact iff_of_true h (by
      simp only [ElementaryPath.swapInsertIdx, Fin.val_mk, Fin.val_succ, h, ↓reduceDIte]; omega)
  · exact iff_of_false h (not_not.mpr (by
      simp only [ElementaryPath.swapInsertIdx, Fin.val_mk, Fin.val_castSucc, h, ↓reduceDIte]
      omega))

@[simp, grind =]
theorem pathPartialDiff_pathPartialDiff (v : V) (n : ℕ) (x : PathChain V R n) :
    pathPartialDiff v (n + 1) (pathPartialDiff v n x) = 0 :=
  LinearMap.congr_fun (pathPartialDiff_comp_self v n) x

/-- Degreewise anticommutativity of vertex partial differentiations: $dv \circ du = -du \circ dv$.
-/
theorem pathPartialDiff_anticomm (u v : V) (n : ℕ) :
    pathPartialDiff (R := R) v (n + 1) ∘ₗ pathPartialDiff (R := R) u n =
      -(pathPartialDiff (R := R) u (n + 1) ∘ₗ pathPartialDiff (R := R) v n) := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply]
  rw [pathPartialDiff_comp_single, pathPartialDiff_comp_single, ← Finset.sum_neg_distrib,
    ← (ElementaryPath.swapInsertEquiv n).sum_comp]
  exact Fintype.sum_congr _ _ fun ij ↦ diffDoubleTerm_swapInsertEquiv u v p ij

/-- The graded vertex partial differentiation squares to zero on $\Lambda_*(V)$. -/
theorem gradedPathPartialDiff_comp_self (v : V) :
    gradedPathPartialDiff (R := R) v ∘ₗ gradedPathPartialDiff (R := R) v = 0 :=
  DirectSum.linearMap_ext _ fun _ ↦ LinearMap.ext fun _ ↦ by simp

@[simp, grind =]
theorem gradedPathPartialDiff_gradedPathPartialDiff (v : V) (x : GradedPathChain V R) :
    gradedPathPartialDiff v (gradedPathPartialDiff v x) = 0 :=
  LinearMap.congr_fun (gradedPathPartialDiff_comp_self v) x

/-- Graded vertex partial differentiations anticommute on $\Lambda_*(V)$:
$dv \circ du = -du \circ dv$. -/
theorem gradedPathPartialDiff_anticomm (u v : V) :
    gradedPathPartialDiff (R := R) v ∘ₗ gradedPathPartialDiff (R := R) u =
      -(gradedPathPartialDiff (R := R) u ∘ₗ gradedPathPartialDiff (R := R) v) :=
  DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
      gradedPathPartialDiff_lof]
    rw [← map_neg (DirectSum.lof R ℕ (fun k ↦ PathChain V R k) (n + 2))]
    exact congrArg _ (LinearMap.congr_fun (pathPartialDiff_anticomm u v n) x)

end Anticomm

section ExteriorAction

private lemma mul_self_eq_zero_of_mem_span {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {S : Set A} (hsq : ∀ a ∈ S, a * a = 0) (hanti : ∀ a ∈ S, ∀ b ∈ S, a * b + b * a = 0)
    {x : A} (hx : x ∈ Submodule.span R S) : x * x = 0 := by
  have hpair : ∀ u ∈ Submodule.span R S, ∀ w ∈ Submodule.span R S, u * w + w * u = 0 :=
    fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | zero => simp
      | smul r u _ ih =>
        exact fun w hw ↦ by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add, ih w hw, smul_zero]
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        intro w hw; rw [add_mul, mul_add]
        rw [show (u₁ * w + u₂ * w) + (w * u₁ + w * u₂) =
          (u₁ * w + w * u₁) + (u₂ * w + w * u₂) by abel, ih₁ w hw, ih₂ w hw, add_zero]
      | mem a ha =>
        intro w hw
        induction hw using Submodule.span_induction with
        | zero => simp
        | smul s w _ ih =>
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, ih, smul_zero]
        | add w₁ w₂ _ _ ih₁ ih₂ =>
          rw [mul_add, add_mul, show (a * w₁ + a * w₂) + (w₁ * a + w₂ * a) =
            (a * w₁ + w₁ * a) + (a * w₂ + w₂ * a) by abel, ih₁, ih₂, add_zero]
        | mem b hb => exact hanti a ha b hb
  induction hx using Submodule.span_induction with
  | zero => simp
  | smul r u _ ih => simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ih]
  | add u w hu hw ihu ihw =>
    rw [add_mul, mul_add, mul_add, show (u * u + u * w) + (w * u + w * w) =
      u * u + (u * w + w * u) + w * w by abel, ihu, hpair u hu w hw, ihw, add_zero, add_zero]
  | mem a ha => exact hsq a ha

variable {V : Type*} {R : Type*} [CommRing R]

variable (R) in
/-- The degree-$1$ generator in `ExteriorAlgebra R (V →₀ R)` attached to `v : V`. -/
def vertexExtGen (v : V) : ExteriorAlgebra R (V →₀ R) :=
  ExteriorAlgebra.ι R (Finsupp.single v 1)

/-- Definitional formula for `vertexExtGen`. -/
theorem vertexExtGen_def (v : V) :
    vertexExtGen R v = ExteriorAlgebra.ι R (Finsupp.single v 1) := by rfl

/-- Every vertex generator lies in `⋀[R]^1 (V →₀ R)`. -/
theorem vertexExtGen_mem_exteriorPower_one (v : V) : vertexExtGen R v ∈ ⋀[R]^1 (V →₀ R) :=
  TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (Finsupp.single v 1)

private lemma linearCombination_end_sq {M : Type*} [AddCommGroup M] [Module R M]
    (D : V → Module.End R M) (hsq : ∀ v, D v ∘ₗ D v = 0)
    (hanti : ∀ u v, D v ∘ₗ D u = -(D u ∘ₗ D v)) (x : V →₀ R) :
    (Finsupp.linearCombination R D x) ^ 2 = 0 := by
  rw [sq]
  refine mul_self_eq_zero_of_mem_span (R := R) (S := Set.range D)
    (by rintro _ ⟨v, rfl⟩; exact hsq v)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; change D u ∘ₗ D v + D v ∘ₗ D u = 0
        rw [hanti u v, add_neg_cancel])
    (by rw [← Finsupp.range_linearCombination R]; exact LinearMap.mem_range_self _ x)

/-- Over any commutative ring `R`, every finite $R$-linear combination of graded vertex partial
derivatives squares to zero in $\mathrm{End}_R(\Lambda_*(V))$. -/
theorem linearCombination_gradedPathPartialDeriv_sq (x : V →₀ R) :
    (Finsupp.linearCombination R (gradedPathPartialDeriv (V := V) (R := R)) x :
      Module.End R (GradedPathChain V R)) ^ 2 = 0 :=
  linearCombination_end_sq _ gradedPathPartialDeriv_comp_self gradedPathPartialDeriv_anticomm x

/-- Over any commutative ring `R`, every finite $R$-linear combination of graded vertex partial
differentiations squares to zero in $\mathrm{End}_R(\Lambda_*(V))$. -/
theorem linearCombination_gradedPathPartialDiff_sq (x : V →₀ R) :
    (Finsupp.linearCombination R (gradedPathPartialDiff (V := V) (R := R)) x :
      Module.End R (GradedPathChain V R)) ^ 2 = 0 :=
  linearCombination_end_sq _ gradedPathPartialDiff_comp_self gradedPathPartialDiff_anticomm x

/-- The $R$-algebra action of $\mathrm{Ext}_*(V)$ on $\Lambda_*(V)$ sending `vertexExtGen R v` to
`gradedPathPartialDeriv v`. -/
def extLowerPathAction : ExteriorAlgebra R (V →₀ R) →ₐ[R] Module.End R (GradedPathChain V R) :=
  ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (gradedPathPartialDeriv (V := V) (R := R)), fun x ↦ by
      simpa only [sq] using linearCombination_gradedPathPartialDeriv_sq x⟩

/-- Definitional formula for `extLowerPathAction`. -/
theorem extLowerPathAction_def : extLowerPathAction (V := V) (R := R) = ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (gradedPathPartialDeriv (V := V) (R := R)), fun x ↦ by
      simpa only [sq] using linearCombination_gradedPathPartialDeriv_sq x⟩ := by rfl

@[simp, grind =]
theorem extLowerPathAction_ι (x : V →₀ R) : extLowerPathAction (ExteriorAlgebra.ι R x) =
    Finsupp.linearCombination R (gradedPathPartialDeriv (V := V) (R := R)) x :=
  ExteriorAlgebra.lift_ι_apply R _ _ x

@[simp, grind =]
theorem extLowerPathAction_vertexExtGen (v : V) :
    extLowerPathAction (vertexExtGen R v) = gradedPathPartialDeriv v := by simp [vertexExtGen_def]

/-- The $R$-algebra action of $\mathrm{Ext}^*(V)$ on $\Lambda_*(V)$ sending `vertexExtGen R v` to
`gradedPathPartialDiff v`. -/
def extUpperPathAction : ExteriorAlgebra R (V →₀ R) →ₐ[R] Module.End R (GradedPathChain V R) :=
  ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (gradedPathPartialDiff (V := V) (R := R)), fun x ↦ by
      simpa only [sq] using linearCombination_gradedPathPartialDiff_sq x⟩

/-- Definitional formula for `extUpperPathAction`. -/
theorem extUpperPathAction_def : extUpperPathAction (V := V) (R := R) = ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (gradedPathPartialDiff (V := V) (R := R)), fun x ↦ by
      simpa only [sq] using linearCombination_gradedPathPartialDiff_sq x⟩ := by rfl

@[simp, grind =]
theorem extUpperPathAction_ι (x : V →₀ R) : extUpperPathAction (ExteriorAlgebra.ι R x) =
    Finsupp.linearCombination R (gradedPathPartialDiff (V := V) (R := R)) x :=
  ExteriorAlgebra.lift_ι_apply R _ _ x

@[simp, grind =]
theorem extUpperPathAction_vertexExtGen (v : V) :
    extUpperPathAction (vertexExtGen R v) = gradedPathPartialDiff v := by simp [vertexExtGen_def]

/-- Over any commutative ring `R` (including in characteristic $2$) and for any $R$-module `M`,
every odd-degree homogeneous multivector $\alpha \in \bigwedge^{2t+1}_R M$ squares to zero. -/
theorem odd_exteriorPower_mul_self_eq_zero {M : Type*}
    [AddCommGroup M] [Module R M] (t : ℕ) (α : ⋀[R]^(2 * t + 1) M) :
    (α : ExteriorAlgebra R M) * α = 0 := by
  refine mul_self_eq_zero_of_mem_span (R := R)
    (S := Set.range (ExteriorAlgebra.ιMulti R (2 * t + 1) : (Fin (2 * t + 1) → M) → _)) ?_ ?_ ?_
  · rintro _ ⟨m, rfl⟩
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    set rest := ExteriorAlgebra.ιMulti R (2 * t) (Matrix.vecTail m)
    have hrest : rest ∈ ⋀[R]^(2 * t) M := (exteriorPower.ιMulti R (2 * t) (Matrix.vecTail m)).2
    have hcomm : ExteriorAlgebra.ι R (m 0) * rest = rest * ExteriorAlgebra.ι R (m 0) := by
      rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul hrest, Even.neg_one_pow ⟨t, two_mul t⟩,
        one_smul]
    calc (ExteriorAlgebra.ι R (m 0) * rest) * (ExteriorAlgebra.ι R (m 0) * rest)
      _ = (rest * ExteriorAlgebra.ι R (m 0)) * (ExteriorAlgebra.ι R (m 0) * rest) := by rw [hcomm]
      _ = rest * (ExteriorAlgebra.ι R (m 0) * ExteriorAlgebra.ι R (m 0)) * rest := by
          simp only [mul_assoc]
      _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul]
  · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
    rw [TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
    rw [(Odd.mul ⟨t, rfl⟩ ⟨t, rfl⟩ : Odd ((2 * t + 1) * (2 * t + 1))).neg_one_pow, neg_one_smul,
      neg_add_cancel]
  · have hα : α ∈ (⊤ : Submodule R (⋀[R]^(2 * t + 1) M)) := Submodule.mem_top
    rw [← exteriorPower.ιMulti_span R (2 * t + 1) M] at hα
    have himg := Submodule.mem_map_of_mem (f := (⋀[R]^(2 * t + 1) M).subtype) hα
    have hset : ((⋀[R]^(2 * t + 1) M).subtype ''
        Set.range (exteriorPower.ιMulti R (2 * t + 1))) =
        Set.range (ExteriorAlgebra.ιMulti R (2 * t + 1) : (Fin (2 * t + 1) → M) → _) := by
      ext x; simp
    rwa [Submodule.map_span, hset] at himg

end ExteriorAction

end

end Papers.arxiv_2310_13449

end
