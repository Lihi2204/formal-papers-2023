module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_19369.NetworkRampingDispatch

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong LP Duality for Combined Network and Ramping Economic Dispatch `(6a)–(6h)`

Inequality-form LP matrix reduction and unconditional strong LP duality for the combined
network-and-ramping economic dispatch formulation `(6a)–(6h)` from Section III-D of
Cardona-Vasquez, Klatzer, and Wogrin
(`arXiv:2310.19369v1`), proved under standard Lean axioms via
`LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal`.

## Main declarations

- `Papers.arxiv_2310_19369.exists_rmpNwDualFeasible`,
  `Papers.arxiv_2310_19369.exists_rmpNwDualOptimal_of_isRmpNwFullOptimal`,
  `Papers.arxiv_2310_19369.rmpNw_duality_eq_of_optimal`.

## Source correspondence

- `bare_jrnl.tex`, Section III-D (`\label{ssec:flowLimRamping}`, lines 849–868): strong LP
  duality for `(6a)–(6h)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

open scoped Matrix

private abbrev RmpNwIneqRow (Node W Th : Type*) (N : ℕ) :=
  (((Fin (N + 1) × Node) ⊕ (Fin (N + 1) × Node)) ⊕ ((W × Fin (N + 1)) ⊕ (Th × Fin (N + 1)))) ⊕
    (((Th × Fin N) ⊕ (Th × Fin N)) ⊕ ((Fin (N + 1) × Node) ⊕ (Fin (N + 1) × Node)))

private abbrev RmpNwIneqCol (Node W Th : Type*) (N : ℕ) :=
  ((W × Fin (N + 1)) ⊕ (Th × Fin (N + 1))) ⊕
    ((Fin (N + 1) × Node) ⊕ (Fin (N + 1) × Node × Node))

private def rmpNwIneqMatrix {N : ℕ} {Node W Th : Type*}
    [DecidableEq Node] [DecidableEq W] [DecidableEq Th] (busW : W → Node) (busT : Th → Node) :
    Matrix (RmpNwIneqRow Node W Th N) (RmpNwIneqCol Node W Th N) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (.inl (.inl (k, i))), .inl (.inl (w', k')) =>
        if k = k' ∧ busW w' = i then 1 else 0
    | .inl (.inl (.inl (k, i))), .inl (.inr (t', k')) =>
        if k = k' ∧ busT t' = i then 1 else 0
    | .inl (.inl (.inl (k, i))), .inr (.inl (k', i')) =>
        if k = k' ∧ i = i' then 1 else 0
    | .inl (.inl (.inl (k, i))), .inr (.inr (k', a, b)) =>
        if k = k' then (if b = i then (1 : ℝ) else 0) - (if a = i then 1 else 0) else 0
    | .inl (.inl (.inr (k, i))), .inl (.inl (w', k')) =>
        if k = k' ∧ busW w' = i then -1 else 0
    | .inl (.inl (.inr (k, i))), .inl (.inr (t', k')) =>
        if k = k' ∧ busT t' = i then -1 else 0
    | .inl (.inl (.inr (k, i))), .inr (.inl (k', i')) =>
        if k = k' ∧ i = i' then -1 else 0
    | .inl (.inl (.inr (k, i))), .inr (.inr (k', a, b)) =>
        if k = k' then (if a = i then (1 : ℝ) else 0) - (if b = i then 1 else 0) else 0
    | .inl (.inr (.inl (w, k))), .inl (.inl (w', k')) =>
        if w = w' ∧ k = k' then -1 else 0
    | .inl (.inr (.inr (t, k))), .inl (.inr (t', k')) =>
        if t = t' ∧ k = k' then -1 else 0
    | .inr (.inl (.inl (t, j))), .inl (.inr (t', k')) =>
        if t = t' then (if k' = j.succ then -1 else 0) + (if k' = j.castSucc then 1 else 0) else 0
    | .inr (.inl (.inr (t, j))), .inl (.inr (t', k')) =>
        if t = t' then (if k' = j.castSucc then -1 else 0) + (if k' = j.succ then 1 else 0) else 0
    | .inr (.inr (.inl (k, i))), .inr (.inr (k', a, _)) =>
        if k = k' ∧ a = i then -1 else 0
    | .inr (.inr (.inr (k, i))), .inr (.inr (k', _, b)) =>
        if k = k' ∧ b = i then -1 else 0
    | _, _ => 0

private def rmpNwIneqRhs {N : ℕ} {Node W Th : Type*}
    [DecidableEq Node] [Fintype W] [Fintype Th] (busW : W → Node) (busT : Th → Node)
    (pMinW : W → ℝ) (pMaxW : W → Fin (N + 1) → ℝ) (pMinT : Th → ℝ) (pMaxT : Th → Fin (N + 1) → ℝ)
    (D : Fin (N + 1) → Node → ℝ) (ru rd : Th → ℝ) (fMaxOut fMaxIn : Node → ℝ) :
    RmpNwIneqRow Node W Th N → ℝ
  | .inl (.inl (.inl (k, i))) =>
      D k i - (∑ w with busW w = i, pMinW w) - ∑ t with busT t = i, pMinT t
  | .inl (.inl (.inr (k, i))) =>
      -(D k i - (∑ w with busW w = i, pMinW w) - ∑ t with busT t = i, pMinT t)
  | .inl (.inr (.inl (w, k))) => -(pMaxW w k - pMinW w)
  | .inl (.inr (.inr (t, k))) => -(pMaxT t k - pMinT t)
  | .inr (.inl (.inl (t, _))) => -ru t
  | .inr (.inl (.inr (t, _))) => -rd t
  | .inr (.inr (.inl (_, i))) => -fMaxOut i
  | .inr (.inr (.inr (_, i))) => -fMaxIn i

private def rmpNwIneqCost {N : ℕ} {Node W Th : Type*}
    (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp cN : ℝ) : RmpNwIneqCol Node W Th N → ℝ
  | .inl (.inl (w, _)) => vcW w
  | .inl (.inr (t, _)) => vcT t
  | .inr (.inl _) => vcNsp
  | .inr (.inr _) => cN

private lemma rmpNwIneqMatrix_balNeg {N : ℕ} {Node W Th : Type*}
    [DecidableEq Node] [DecidableEq W] [DecidableEq Th]
    (busW : W → Node) (busT : Th → Node) (k : Fin (N + 1)) (i : Node)
    (c : RmpNwIneqCol Node W Th N) :
    rmpNwIneqMatrix busW busT (.inl (.inl (.inr (k, i)))) c =
      -rmpNwIneqMatrix busW busT (.inl (.inl (.inl (k, i)))) c := by
  rcases c with ((⟨w', k'⟩ | ⟨t', k'⟩) | (⟨k', i'⟩ | ⟨k', a, b⟩)) <;>
    simp only [rmpNwIneqMatrix, Matrix.of_apply] <;> split_ifs <;> ring

private lemma sum_ite_const {β : Type*} [Fintype β] (P : Prop) [Decidable P] (f : β → ℝ) :
    (∑ b : β, if P then f b else 0) = if P then ∑ b : β, f b else 0 := by
  split_ifs <;> simp

private lemma rmpNwIneqMatrix_mulVec_eval {N : ℕ} {Node W Th : Type*}
    [Fintype Node] [DecidableEq Node] [Fintype W] [DecidableEq W] [Fintype Th] [DecidableEq Th]
    (busW : W → Node) (busT : Th → Node) (x : RmpNwIneqCol Node W Th N → ℝ) :
    (∀ k i, (rmpNwIneqMatrix busW busT *ᵥ x) (.inl (.inl (.inl (k, i)))) =
      (∑ j, x (.inr (.inr (k, j, i)))) - (∑ j, x (.inr (.inr (k, i, j)))) +
        x (.inr (.inl (k, i))) + (∑ w with busW w = i, x (.inl (.inl (w, k)))) +
        (∑ t with busT t = i, x (.inl (.inr (t, k))))) ∧
    (∀ k i, (rmpNwIneqMatrix busW busT *ᵥ x) (.inl (.inl (.inr (k, i)))) =
      -((∑ j, x (.inr (.inr (k, j, i)))) - (∑ j, x (.inr (.inr (k, i, j)))) +
        x (.inr (.inl (k, i))) + (∑ w with busW w = i, x (.inl (.inl (w, k)))) +
        (∑ t with busT t = i, x (.inl (.inr (t, k)))))) ∧
    (∀ w k, (rmpNwIneqMatrix busW busT *ᵥ x) (.inl (.inr (.inl (w, k)))) =
      -x (.inl (.inl (w, k)))) ∧
    (∀ t k, (rmpNwIneqMatrix busW busT *ᵥ x) (.inl (.inr (.inr (t, k)))) =
      -x (.inl (.inr (t, k)))) ∧
    (∀ t j, (rmpNwIneqMatrix busW busT *ᵥ x) (.inr (.inl (.inl (t, j)))) =
      -(x (.inl (.inr (t, j.succ))) - x (.inl (.inr (t, j.castSucc))))) ∧
    (∀ t j, (rmpNwIneqMatrix busW busT *ᵥ x) (.inr (.inl (.inr (t, j)))) =
      -(x (.inl (.inr (t, j.castSucc))) - x (.inl (.inr (t, j.succ))))) ∧
    (∀ k i, (rmpNwIneqMatrix busW busT *ᵥ x) (.inr (.inr (.inl (k, i)))) =
      -∑ j, x (.inr (.inr (k, i, j)))) ∧
    (∀ k i, (rmpNwIneqMatrix busW busT *ᵥ x) (.inr (.inr (.inr (k, i)))) =
      -∑ j, x (.inr (.inr (k, j, i)))) := by
  have hbalPos (k : Fin (N + 1)) (i : Node) :
      (rmpNwIneqMatrix busW busT *ᵥ x) (.inl (.inl (.inl (k, i)))) =
        (∑ j, x (.inr (.inr (k, j, i)))) - (∑ j, x (.inr (.inr (k, i, j)))) +
          x (.inr (.inl (k, i))) + (∑ w with busW w = i, x (.inl (.inl (w, k)))) +
          (∑ t with busT t = i, x (.inl (.inr (t, k)))) := by
    simp only [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and, ite_mul, one_mul, zero_mul]
    have hW :
        (∑ w, ∑ k', if k = k' then if busW w = i then x (.inl (.inl (w, k'))) else 0 else 0) =
          ∑ w with busW w = i, x (.inl (.inl (w, k))) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
    have hT :
        (∑ t, ∑ k', if k = k' then if busT t = i then x (.inl (.inr (t, k'))) else 0 else 0) =
          ∑ t with busT t = i, x (.inl (.inr (t, k))) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
    have hNsp :
        (∑ k', ∑ i', if k = k' then if i = i' then x (.inr (.inl (k', i'))) else 0 else 0) =
          x (.inr (.inl (k, i))) := by
      simp only [sum_ite_const, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hFl : (∑ k', ∑ a, ∑ b, (if k = k' then
          ((if b = i then (1 : ℝ) else 0) - if a = i then 1 else 0) *
            x (.inr (.inr (k', a, b))) else 0)) =
        (∑ j, x (.inr (.inr (k, j, i)))) - ∑ j, x (.inr (.inr (k, i, j))) := by
      simp only [sum_ite_const, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    rw [hW, hT, hNsp, hFl]; ring
  refine ⟨hbalPos, fun k i ↦ ?_, fun w k ↦ ?_, fun t k ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_,
    fun k i ↦ ?_, fun k i ↦ ?_⟩
  · rw [← hbalPos k i]; simp only [Matrix.mulVec, dotProduct, rmpNwIneqMatrix_balNeg, neg_mul,
      Finset.sum_neg_distrib]
  · simp [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and]
  · simp [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and]
  · simp [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, add_mul, ite_mul, Finset.sum_add_distrib]; ring
  · simp [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, add_mul, ite_mul, Finset.sum_add_distrib]; ring
  · simp only [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add, ite_and, ite_mul, neg_mul,
      one_mul, sum_ite_const, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
  · simp only [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add, ite_and, ite_mul, neg_mul,
      one_mul, sum_ite_const, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_neg_distrib]

private lemma rmpNwIneqMatrix_transpose_mulVec_eval {N : ℕ} {Node W Th : Type*}
    [Fintype Node] [DecidableEq Node] [Fintype W] [DecidableEq W] [Fintype Th] [DecidableEq Th]
    (busW : W → Node) (busT : Th → Node) (y : RmpNwIneqRow Node W Th N → ℝ) :
    (∀ k i, ((rmpNwIneqMatrix busW busT)ᵀ *ᵥ y) (.inr (.inl (k, i))) =
      y (.inl (.inl (.inl (k, i)))) - y (.inl (.inl (.inr (k, i))))) ∧
    (∀ k i j, ((rmpNwIneqMatrix busW busT)ᵀ *ᵥ y) (.inr (.inr (k, i, j))) =
      (y (.inl (.inl (.inl (k, j)))) - y (.inl (.inl (.inr (k, j))))) -
        (y (.inl (.inl (.inl (k, i)))) - y (.inl (.inl (.inr (k, i))))) -
        y (.inr (.inr (.inl (k, i)))) - y (.inr (.inr (.inr (k, j))))) ∧
    (∀ w k, ((rmpNwIneqMatrix busW busT)ᵀ *ᵥ y) (.inl (.inl (w, k))) =
      (y (.inl (.inl (.inl (k, busW w)))) - y (.inl (.inl (.inr (k, busW w))))) -
        y (.inl (.inr (.inl (w, k))))) ∧
    (∀ t k, ((rmpNwIneqMatrix busW busT)ᵀ *ᵥ y) (.inl (.inr (t, k))) =
      (y (.inl (.inl (.inl (k, busT t)))) - y (.inl (.inl (.inr (k, busT t))))) -
        y (.inl (.inr (.inr (t, k)))) -
        (rmpInDual (fun j ↦ y (.inr (.inl (.inl (t, j))))) k -
          rmpOutDual (fun j ↦ y (.inr (.inl (.inl (t, j))))) k) +
        (rmpInDual (fun j ↦ y (.inr (.inl (.inr (t, j))))) k -
          rmpOutDual (fun j ↦ y (.inr (.inl (.inr (t, j))))) k)) := by
  refine ⟨fun k i ↦ ?_, fun k i j ↦ ?_, fun w k ↦ ?_, fun t k ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and]; ring
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rmpNwIneqMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, ite_and, sub_mul, ite_mul, one_mul, neg_mul, sum_ite_const, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    ring
  · simp [Matrix.mulVec, dotProduct, rmpNwIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and]; ring
  · have hNeg (P : Fin N → Prop) [DecidablePred P] (f : Fin N → ℝ) :
        (∑ x : Fin N, if P x then -f x else 0) = -∑ x : Fin N, if P x then f x else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rmpNwIneqMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, ite_and, ite_mul, one_mul, neg_mul, add_mul, sum_ite_const, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
    rw [hNeg, hNeg]
    linarith [sum_if_succ_sub_castSucc_eq k (fun j ↦ y (.inr (.inl (.inl (t, j))))),
      sum_if_succ_sub_castSucc_eq k (fun j ↦ y (.inr (.inl (.inr (t, j)))))]

section StrongDuality

variable {N : ℕ} {Node W Th : Type*}

/-- The combined network-and-ramping ED dual is unconditionally feasible for arbitrary buses and
costs. -/
theorem exists_rmpNwDualFeasible (busW : W → Node) (busT : Th → Node)
    (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp cN : ℝ) :
    ∃ (mc : Fin (N + 1) → Node → ℝ) (muUp muDn : Th → Fin N → ℝ)
      (nuLoW nuHiW : W → Fin (N + 1) → ℝ) (nuLoT nuHiT : Th → Fin (N + 1) → ℝ)
      (lamOut lamIn : Fin (N + 1) → Node → ℝ),
      IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn := by
  refine ⟨fun _ _ ↦ vcNsp, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun w _ ↦ max (vcW w - vcNsp) 0, fun w _ ↦ max (vcNsp - vcW w) 0,
    fun t _ ↦ max (vcT t - vcNsp) 0, fun t _ ↦ max (vcNsp - vcT t) 0,
    fun _ _ ↦ max (-cN) 0, fun _ _ ↦ 0, ?_⟩
  rw [isRmpNwDualFeasible_iff]
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ by linarith [le_max_left (-cN) 0],
    fun w _ ↦ ?_, fun t _ ↦ ?_,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _,
    fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _,
    fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_rfl⟩
  · rcases le_total vcNsp (vcW w) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · simp only [rmpInDual_def, rmpOutDual_def]
    split_ifs <;>
      · rcases le_total vcNsp (vcT t) with h | h
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

variable [Fintype Node] [DecidableEq Node] [Fintype W] [Fintype Th]

private lemma sum_filter_bus_mul {ι : Type*} [Fintype ι] (bus : ι → Node) (a : Node → ℝ)
    (p : ι → ℝ) :
    ∑ i, a i * (∑ g with bus g = i, p g) = ∑ g, a (bus g) * p g := by
  simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ ↦
    (Finset.sum_eq_single (bus g) (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)).trans (by simp)

/-- **Strong LP duality** for `(6)`: every primal optimal dispatch admits a dual optimal
multiplier tuple achieving zero duality gap (`rmpNwDualObj = rmpNwFullObj`). -/
theorem exists_rmpNwDualOptimal_of_isRmpNwFullOptimal
    {busW : W → Node} {busT : Th → Node} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp cN : ℝ}
    {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
    {D : Fin (N + 1) → Node → ℝ} {ru rd : Th → ℝ} {fMaxOut fMaxIn : Node → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
    {nsp : Fin (N + 1) → Node → ℝ} {f : Fin (N + 1) → Node → Node → ℝ}
    (hopt : IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn pW pT nsp f) :
    ∃ mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn,
      IsRmpNwDualOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn ∧
      rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn =
        rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f := by
  classical
  rw [isRmpNwFullOptimal_iff] at hopt
  rcases hopt with ⟨hpFeas, hpMin⟩
  have hp := hpFeas; rw [isRmpNwFullFeasible_iff] at hp
  let A := rmpNwIneqMatrix busW busT (N := N)
  let b := rmpNwIneqRhs busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
  let c := rmpNwIneqCost vcW vcT vcNsp cN (N := N) (Node := Node)
  let x : RmpNwIneqCol Node W Th N → ℝ
    | .inl (.inl (w, k)) => pW w k - pMinW w
    | .inl (.inr (t, k)) => pT t k - pMinT t
    | .inr (.inl (k, i)) => nsp k i
    | .inr (.inr (k, i, j)) => f k i j
  have hCostOf (z : RmpNwIneqCol Node W Th N → ℝ) :
      c ⬝ᵥ z =
        rmpNwFullObj vcW vcT vcNsp cN
          (fun w k ↦ z (.inl (.inl (w, k))) + pMinW w)
          (fun t k ↦ z (.inl (.inr (t, k))) + pMinT t)
          (fun k i ↦ z (.inr (.inl (k, i))))
          (fun k i j ↦ z (.inr (.inr (k, i, j)))) -
        (∑ w, ∑ _k : Fin (N + 1), vcW w * pMinW w) -
        (∑ t, ∑ _k : Fin (N + 1), vcT t * pMinT t) := by
    simp only [c, dotProduct, rmpNwIneqCost, Fintype.sum_sum_type, Fintype.sum_prod_type,
      rmpNwFullObj_apply, mul_add, Finset.sum_add_distrib]
    have hfl : (∑ k, ∑ i, ∑ j, cN * z (.inr (.inr (k, i, j)))) =
        ∑ k, ∑ i, ∑ j, cN * z (.inr (.inr (k, j, i))) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    linarith [hfl]
  have hxFeas : LinearProgramming.IsIneqPrimalFeasible A b x := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    have hm := rmpNwIneqMatrix_mulVec_eval busW busT x
    refine ⟨?_, ?_⟩
    · rintro (((⟨k, i⟩ | ⟨k, i⟩) | (⟨w, k⟩ | ⟨t, k⟩)) | ((⟨t, j⟩ | ⟨t, j⟩) | (⟨k, i⟩ | ⟨k, i⟩)))
      · rw [hm.1 k i]
        simp only [b, rmpNwIneqRhs, x, Finset.sum_sub_distrib]; linarith [hp.2.2.1 k i]
      · rw [hm.2.1 k i]
        simp only [b, rmpNwIneqRhs, x, Finset.sum_sub_distrib]; linarith [hp.2.2.1 k i]
      · rw [hm.2.2.1 w k]; simp only [b, rmpNwIneqRhs, x]; linarith [(hp.1 w k).2]
      · rw [hm.2.2.2.1 t k]; simp only [b, rmpNwIneqRhs, x]; linarith [(hp.2.1 t k).2]
      · rw [hm.2.2.2.2.1 t j]; simp only [b, rmpNwIneqRhs, x]; linarith [hp.2.2.2.1 t j]
      · rw [hm.2.2.2.2.2.1 t j]; simp only [b, rmpNwIneqRhs, x]; linarith [hp.2.2.2.2.1 t j]
      · rw [hm.2.2.2.2.2.2.1 k i]; simp only [b, rmpNwIneqRhs, x]; linarith [hp.2.2.2.2.2.1 k i]
      · rw [hm.2.2.2.2.2.2.2 k i]; simp only [b, rmpNwIneqRhs, x]; linarith [hp.2.2.2.2.2.2.1 k i]
    · rintro ((⟨w, k⟩ | ⟨t, k⟩) | (⟨k, i⟩ | ⟨k, i, j⟩))
      · exact sub_nonneg.mpr (hp.1 w k).1
      · exact sub_nonneg.mpr (hp.2.1 t k).1
      · exact hp.2.2.2.2.2.2.2.1 k i
      · exact hp.2.2.2.2.2.2.2.2 k i j
  have hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c x := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]; refine ⟨hxFeas, fun x' hx' ↦ ?_⟩
    rw [LinearProgramming.isIneqPrimalFeasible_iff] at hx'
    have hm' := rmpNwIneqMatrix_mulVec_eval busW busT x'
    let pW' : W → Fin (N + 1) → ℝ := fun w k ↦ x' (.inl (.inl (w, k))) + pMinW w
    let pT' : Th → Fin (N + 1) → ℝ := fun t k ↦ x' (.inl (.inr (t, k))) + pMinT t
    let nsp' : Fin (N + 1) → Node → ℝ := fun k i ↦ x' (.inr (.inl (k, i)))
    let f' : Fin (N + 1) → Node → Node → ℝ := fun k i j ↦ x' (.inr (.inr (k, i, j)))
    have hFeas' : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd
        fMaxOut fMaxIn pW' pT' nsp' f' := by
      rw [isRmpNwFullFeasible_iff]
      refine ⟨fun w k ↦ ⟨le_add_of_nonneg_left (hx'.2 (.inl (.inl (w, k)))), ?_⟩,
        fun t k ↦ ⟨le_add_of_nonneg_left (hx'.2 (.inl (.inr (t, k)))), ?_⟩,
        fun k i ↦ le_antisymm ?_ ?_, fun t j ↦ ?_, fun t j ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_,
        fun k i ↦ hx'.2 (.inr (.inl (k, i))), fun k i j ↦ hx'.2 (.inr (.inr (k, i, j)))⟩
      · have := hx'.1 (.inl (.inr (.inl (w, k)))); rw [hm'.2.2.1 w k] at this
        simp only [b, rmpNwIneqRhs, pW'] at *; linarith
      · have := hx'.1 (.inl (.inr (.inr (t, k)))); rw [hm'.2.2.2.1 t k] at this
        simp only [b, rmpNwIneqRhs, pT'] at *; linarith
      · have := hx'.1 (.inl (.inl (.inr (k, i)))); rw [hm'.2.1 k i] at this
        simp only [b, rmpNwIneqRhs, pW', pT', nsp', f', Finset.sum_add_distrib] at *; linarith
      · have := hx'.1 (.inl (.inl (.inl (k, i)))); rw [hm'.1 k i] at this
        simp only [b, rmpNwIneqRhs, pW', pT', nsp', f', Finset.sum_add_distrib] at *; linarith
      · have := hx'.1 (.inr (.inl (.inl (t, j)))); rw [hm'.2.2.2.2.1 t j] at this
        simp only [b, rmpNwIneqRhs, pT'] at *; linarith
      · have := hx'.1 (.inr (.inl (.inr (t, j)))); rw [hm'.2.2.2.2.2.1 t j] at this
        simp only [b, rmpNwIneqRhs, pT'] at *; linarith
      · have := hx'.1 (.inr (.inr (.inl (k, i)))); rw [hm'.2.2.2.2.2.2.1 k i] at this
        simp only [b, rmpNwIneqRhs, f'] at *; linarith
      · have := hx'.1 (.inr (.inr (.inr (k, i)))); rw [hm'.2.2.2.2.2.2.2 k i] at this
        simp only [b, rmpNwIneqRhs, f'] at *; linarith
    have hle := hpMin pW' pT' nsp' f' hFeas'
    have hcx := hCostOf x
    simp only [x, sub_add_cancel] at hcx
    linarith [hcx, hCostOf x', hle]
  obtain ⟨y, hyOpt, hyEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hxOpt
  have hyFeas := hyOpt.isIneqDualFeasible; rw [LinearProgramming.isIneqDualFeasible_iff] at hyFeas
  have ht := rmpNwIneqMatrix_transpose_mulVec_eval busW busT y
  let mc : Fin (N + 1) → Node → ℝ :=
    fun k i ↦ y (.inl (.inl (.inl (k, i)))) - y (.inl (.inl (.inr (k, i))))
  let nuHiW : W → Fin (N + 1) → ℝ := fun w k ↦ y (.inl (.inr (.inl (w, k))))
  let nuHiT : Th → Fin (N + 1) → ℝ := fun t k ↦ y (.inl (.inr (.inr (t, k))))
  let muUp : Th → Fin N → ℝ := fun t j ↦ y (.inr (.inl (.inl (t, j))))
  let muDn : Th → Fin N → ℝ := fun t j ↦ y (.inr (.inl (.inr (t, j))))
  let lamOut : Fin (N + 1) → Node → ℝ := fun k i ↦ y (.inr (.inr (.inl (k, i))))
  let lamIn : Fin (N + 1) → Node → ℝ := fun k i ↦ y (.inr (.inr (.inr (k, i))))
  let nuLoW : W → Fin (N + 1) → ℝ := fun w k ↦ vcW w - mc k (busW w) + nuHiW w k
  let nuLoT : Th → Fin (N + 1) → ℝ := fun t k ↦ vcT t - mc k (busT t) +
    (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
    (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) + nuHiT t k
  have hdFeas : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn := by
    rw [isRmpNwDualFeasible_iff]
    refine ⟨fun k i ↦ ?_, fun k i j ↦ ?_, fun _ _ ↦ by ring, fun _ _ ↦ by ring,
      fun _ _ ↦ hyFeas.2 _, fun _ _ ↦ hyFeas.2 _, fun w k ↦ ?_, fun _ _ ↦ hyFeas.2 _,
      fun t k ↦ ?_, fun _ _ ↦ hyFeas.2 _, fun _ _ ↦ hyFeas.2 _, fun _ _ ↦ hyFeas.2 _⟩
    · have h := hyFeas.1 (.inr (.inl (k, i))); rw [ht.1 k i] at h; exact h
    · have h := hyFeas.1 (.inr (.inr (k, i, j))); rw [ht.2.1 k i j] at h
      simp only [mc, lamOut, lamIn, c, rmpNwIneqCost] at *; linarith
    · have h := hyFeas.1 (.inl (.inl (w, k))); rw [ht.2.2.1 w k] at h
      simp only [nuLoW, mc, nuHiW, c, rmpNwIneqCost] at *; linarith
    · have h := hyFeas.1 (.inl (.inr (t, k))); rw [ht.2.2.2 t k] at h
      simp only [nuLoT, mc, nuHiT, muUp, muDn, c, rmpNwIneqCost] at *; linarith
  have hzeroU : ∑ t, ∑ k, (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pMinT t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      simp_rw [← Finset.sum_mul, sum_rmpInDual_sub_rmpOutDual, zero_mul]
  have hzeroD : ∑ t, ∑ k, (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pMinT t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      simp_rw [← Finset.sum_mul, sum_rmpInDual_sub_rmpOutDual, zero_mul]
  have hGapEq : rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn =
      rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f := by
    have hby : b ⬝ᵥ y = (∑ k, ∑ i, mc k i * D k i) -
        (∑ w, ∑ k, mc k (busW w) * pMinW w) - (∑ t, ∑ k, mc k (busT t) * pMinT t) -
        (∑ w, ∑ k, nuHiW w k * pMaxW w k) + (∑ w, ∑ k, nuHiW w k * pMinW w) -
        (∑ t, ∑ k, nuHiT t k * pMaxT t k) + (∑ t, ∑ k, nuHiT t k * pMinT t) -
        (∑ t, ∑ j, muUp t j * ru t) - (∑ t, ∑ j, muDn t j * rd t) -
        (∑ k, ∑ i, lamOut k i * fMaxOut i) - (∑ k, ∑ i, lamIn k i * fMaxIn i) := by
      simp only [b, dotProduct, rmpNwIneqRhs, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hWsum : (∑ k, ∑ i, mc k i * ∑ w with busW w = i, pMinW w) =
          ∑ w, ∑ k, mc k (busW w) * pMinW w := by
        simp_rw [sum_filter_bus_mul busW (mc _) pMinW]; exact Finset.sum_comm
      have hTsum : (∑ k, ∑ i, mc k i * ∑ t with busT t = i, pMinT t) =
          ∑ t, ∑ k, mc k (busT t) * pMinT t := by
        simp_rw [sum_filter_bus_mul busT (mc _) pMinT]; exact Finset.sum_comm
      have hs1 : (∑ k, ∑ i, (D k i - (∑ w with busW w = i, pMinW w) -
            ∑ t with busT t = i, pMinT t) * y (.inl (.inl (.inl (k, i))))) +
          (∑ k, ∑ i, -(D k i - (∑ w with busW w = i, pMinW w) -
            ∑ t with busT t = i, pMinT t) * y (.inl (.inl (.inr (k, i))))) =
          (∑ k, ∑ i, mc k i * D k i) - (∑ w, ∑ k, mc k (busW w) * pMinW w) -
          (∑ t, ∑ k, mc k (busT t) * pMinT t) := by
        rw [← Finset.sum_add_distrib, ← hWsum, ← hTsum]
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          simp only [mc]; ring
      have hs2 : ∑ w, ∑ k, -(pMaxW w k - pMinW w) * y (.inl (.inr (.inl (w, k)))) =
          -(∑ w, ∑ k, nuHiW w k * pMaxW w k) + ∑ w, ∑ k, nuHiW w k * pMinW w := by
        simp only [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, nuHiW]
        simp_rw [mul_comm]; ring
      have hs3 : ∑ t, ∑ k, -(pMaxT t k - pMinT t) * y (.inl (.inr (.inr (t, k)))) =
          -(∑ t, ∑ k, nuHiT t k * pMaxT t k) + ∑ t, ∑ k, nuHiT t k * pMinT t := by
        simp only [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, nuHiT]
        simp_rw [mul_comm]; ring
      have hs4 : ∑ t, ∑ j, -ru t * y (.inr (.inl (.inl (t, j)))) =
          -(∑ t, ∑ j, muUp t j * ru t) := by
        simp only [neg_mul, Finset.sum_neg_distrib, muUp, mul_comm]
      have hs5 : ∑ t, ∑ j, -rd t * y (.inr (.inl (.inr (t, j)))) =
          -(∑ t, ∑ j, muDn t j * rd t) := by
        simp only [neg_mul, Finset.sum_neg_distrib, muDn, mul_comm]
      have hs6 : ∑ k, ∑ i, -fMaxOut i * y (.inr (.inr (.inl (k, i)))) =
          -(∑ k, ∑ i, lamOut k i * fMaxOut i) := by
        simp only [neg_mul, Finset.sum_neg_distrib, lamOut, mul_comm]
      have hs7 : ∑ k, ∑ i, -fMaxIn i * y (.inr (.inr (.inr (k, i)))) =
          -(∑ k, ∑ i, lamIn k i * fMaxIn i) := by
        simp only [neg_mul, Finset.sum_neg_distrib, lamIn, mul_comm]
      linarith [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    have hcx := hCostOf x; simp only [x, sub_add_cancel] at hcx
    have hLoW : ∑ w, ∑ k, nuLoW w k * pMinW w = (∑ w, ∑ _k : Fin (N + 1), vcW w * pMinW w) -
        (∑ w, ∑ k, mc k (busW w) * pMinW w) + ∑ w, ∑ k, nuHiW w k * pMinW w := by
      simp only [nuLoW, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hLoT : ∑ t, ∑ k, nuLoT t k * pMinT t = (∑ t, ∑ _k : Fin (N + 1), vcT t * pMinT t) -
        (∑ t, ∑ k, mc k (busT t) * pMinT t) + ∑ t, ∑ k, nuHiT t k * pMinT t := by
      rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
        show nuLoT t k * pMinT t = (vcT t * pMinT t - mc k (busT t) * pMinT t) +
          (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pMinT t -
          (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pMinT t +
          nuHiT t k * pMinT t from by simp only [nuLoT]; ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; rw [hzeroU, hzeroD]; ring
    rw [rmpNwDualObj_apply, hLoW, hLoT]; linarith [hyEq, hby, hcx]
  exact ⟨mc, muUp, muDn, nuLoW, nuHiW, nuLoT, nuHiT, lamOut, lamIn,
    isRmpNwDualOptimal_of_duality_eq hpFeas hdFeas hGapEq.symm, hGapEq⟩

/-- Any primal-optimal and dual-optimal pair for `(6)` has equal objective values. -/
theorem rmpNw_duality_eq_of_optimal
    {busW : W → Node} {busT : Th → Node} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp cN : ℝ}
    {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
    {D : Fin (N + 1) → Node → ℝ} {ru rd : Th → ℝ} {fMaxOut fMaxIn : Node → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
    {nsp : Fin (N + 1) → Node → ℝ} {f : Fin (N + 1) → Node → Node → ℝ}
    {mc : Fin (N + 1) → Node → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    {lamOut lamIn : Fin (N + 1) → Node → ℝ}
    (hp : IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn) :
    rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f =
      rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn := by
  obtain ⟨mc', muUp', muDn', nuLoW', nuHiW', nuLoT', nuHiT', lamOut', lamIn', hd', hEq'⟩ :=
    exists_rmpNwDualOptimal_of_isRmpNwFullOptimal hp
  rw [isRmpNwFullOptimal_iff] at hp
  rw [isRmpNwDualOptimal_iff] at hd hd'
  exact le_antisymm
    (hEq'.symm.trans_le (hd.2 mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' lamOut' lamIn' hd'.1))
    (rmpNw_weak_duality hp.1 hd.1)

end StrongDuality

end Papers.arxiv_2310_19369
