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

public import Papers.arxiv_2310_19369.RampingDispatch

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong LP Duality for Single-Bus Ramping Economic Dispatch `(4a)–(4e)`

Inequality-form LP matrix reduction and unconditional strong LP duality for the single-bus
ramping-constrained economic dispatch formulation `(4a)–(4e)` from Section III-B of
Cardona-Vasquez, Klatzer, and Wogrin
(`arXiv:2310.19369v1`), proved via
`LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal`.

## Main declarations

- `Papers.arxiv_2310_19369.exists_rmpDualFeasible`,
  `Papers.arxiv_2310_19369.exists_rmpDualOptimal_of_isRmpFullOptimal`,
  `Papers.arxiv_2310_19369.rmp_duality_eq_of_optimal`.

## Source correspondence

- `bare_jrnl.tex`, Section III-B (`\label{ssec:ramping}`, lines 767–785): strong LP duality for
  `(4a)–(4e)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

open scoped Matrix

private abbrev RmpIneqRow (W Th : Type*) (N : ℕ) :=
  Fin (N + 1) ⊕ Fin (N + 1) ⊕ (W × Fin (N + 1)) ⊕ (Th × Fin (N + 1)) ⊕ (Th × Fin N) ⊕ (Th × Fin N)

private abbrev RmpIneqCol (W Th : Type*) (N : ℕ) :=
  (W × Fin (N + 1)) ⊕ (Th × Fin (N + 1)) ⊕ Fin (N + 1)

private def rmpIneqMatrix {N : ℕ} (W Th : Type*) [DecidableEq W] [DecidableEq Th] :
    Matrix (RmpIneqRow W Th N) (RmpIneqCol W Th N) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl k, .inl (_, k') => if k = k' then 1 else 0
    | .inl k, .inr (.inl (_, k')) => if k = k' then 1 else 0
    | .inl k, .inr (.inr k') => if k = k' then 1 else 0
    | .inr (.inl k), .inl (_, k') => if k = k' then -1 else 0
    | .inr (.inl k), .inr (.inl (_, k')) => if k = k' then -1 else 0
    | .inr (.inl k), .inr (.inr k') => if k = k' then -1 else 0
    | .inr (.inr (.inl (w, k))), .inl (w', k') => if w = w' ∧ k = k' then -1 else 0
    | .inr (.inr (.inr (.inl (t, k)))), .inr (.inl (t', k')) => if t = t' ∧ k = k' then -1 else 0
    | .inr (.inr (.inr (.inr (.inl (t, j))))), .inr (.inl (t', k')) =>
        if t = t' then (if k' = j.succ then -1 else 0) + (if k' = j.castSucc then 1 else 0) else 0
    | .inr (.inr (.inr (.inr (.inr (t, j))))), .inr (.inl (t', k')) =>
        if t = t' then (if k' = j.castSucc then -1 else 0) + (if k' = j.succ then 1 else 0) else 0
    | _, _ => 0

private def rmpIneqRhs {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th]
    (pMinW : W → ℝ) (pMaxW : W → Fin (N + 1) → ℝ) (pMinT : Th → ℝ) (pMaxT : Th → Fin (N + 1) → ℝ)
    (D : Fin (N + 1) → ℝ) (ru rd : Th → ℝ) : RmpIneqRow W Th N → ℝ
  | .inl k => D k - (∑ w, pMinW w) - ∑ t, pMinT t
  | .inr (.inl k) => -(D k - (∑ w, pMinW w) - ∑ t, pMinT t)
  | .inr (.inr (.inl (w, k))) => -(pMaxW w k - pMinW w)
  | .inr (.inr (.inr (.inl (t, k)))) => -(pMaxT t k - pMinT t)
  | .inr (.inr (.inr (.inr (.inl (t, _))))) => -ru t
  | .inr (.inr (.inr (.inr (.inr (t, _))))) => -rd t

private def rmpIneqCost {N : ℕ} {W Th : Type*} (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp : ℝ) :
    RmpIneqCol W Th N → ℝ
  | .inl (w, _) => vcW w | .inr (.inl (t, _)) => vcT t | .inr (.inr _) => vcNsp

private lemma rmpIneqMatrix_mulVec_eval {N : ℕ} {W Th : Type*}
    [Fintype W] [Fintype Th] [DecidableEq W] [DecidableEq Th] (x : RmpIneqCol W Th N → ℝ) :
    (∀ k, (rmpIneqMatrix W Th *ᵥ x) (.inl k) =
      (∑ w, x (.inl (w, k))) + (∑ t, x (.inr (.inl (t, k)))) + x (.inr (.inr k))) ∧
    (∀ k, (rmpIneqMatrix W Th *ᵥ x) (.inr (.inl k)) =
      -((∑ w, x (.inl (w, k))) + (∑ t, x (.inr (.inl (t, k)))) + x (.inr (.inr k)))) ∧
    (∀ w k, (rmpIneqMatrix W Th *ᵥ x) (.inr (.inr (.inl (w, k)))) = -x (.inl (w, k))) ∧
    (∀ t k, (rmpIneqMatrix W Th *ᵥ x) (.inr (.inr (.inr (.inl (t, k))))) =
      -x (.inr (.inl (t, k)))) ∧
    (∀ t j, (rmpIneqMatrix W Th *ᵥ x) (.inr (.inr (.inr (.inr (.inl (t, j)))))) =
      -(x (.inr (.inl (t, j.succ))) - x (.inr (.inl (t, j.castSucc))))) ∧
    (∀ t j, (rmpIneqMatrix W Th *ᵥ x) (.inr (.inr (.inr (.inr (.inr (t, j)))))) =
      -(x (.inr (.inl (t, j.castSucc))) - x (.inr (.inl (t, j.succ))))) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun w k ↦ ?_, fun t k ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, rmpIneqMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, add_mul, ite_mul, Finset.sum_add_distrib, add_assoc] <;> ring

private lemma rmpIneqMatrix_transpose_mulVec_eval {N : ℕ} {W Th : Type*}
    [Fintype W] [Fintype Th] [DecidableEq W] [DecidableEq Th] (y : RmpIneqRow W Th N → ℝ) :
    (∀ k, ((rmpIneqMatrix W Th)ᵀ *ᵥ y) (.inr (.inr k)) = y (.inl k) - y (.inr (.inl k))) ∧
    (∀ w k, ((rmpIneqMatrix W Th)ᵀ *ᵥ y) (.inl (w, k)) =
      (y (.inl k) - y (.inr (.inl k))) - y (.inr (.inr (.inl (w, k))))) ∧
    (∀ t k, ((rmpIneqMatrix W Th)ᵀ *ᵥ y) (.inr (.inl (t, k))) =
      (y (.inl k) - y (.inr (.inl k))) - y (.inr (.inr (.inr (.inl (t, k))))) -
        (rmpInDual (fun j ↦ y (.inr (.inr (.inr (.inr (.inl (t, j))))))) k -
          rmpOutDual (fun j ↦ y (.inr (.inr (.inr (.inr (.inl (t, j))))))) k) +
        (rmpInDual (fun j ↦ y (.inr (.inr (.inr (.inr (.inr (t, j))))))) k -
          rmpOutDual (fun j ↦ y (.inr (.inr (.inr (.inr (.inr (t, j))))))) k)) := by
  refine ⟨fun k ↦ ?_, fun w k ↦ ?_, fun t k ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, rmpIneqMatrix, Fintype.sum_sum_type, sub_eq_add_neg]
  · simp [Matrix.mulVec, dotProduct, rmpIneqMatrix, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and]; ring
  · have hThN1 (g : Th → Fin (N + 1) → ℝ) :
        (∑ x : Th, ∑ i : Fin (N + 1), if x = t then g x i else 0) = ∑ i : Fin (N + 1), g t i :=
      (Finset.sum_eq_single t (fun x _ hx ↦ by simp [hx]) (by simp)).trans (by simp)
    have hThN (g : Th → Fin N → ℝ) :
        (∑ x : Th, ∑ i : Fin N, if x = t then g x i else 0) = ∑ i : Fin N, g t i :=
      (Finset.sum_eq_single t (fun x _ hx ↦ by simp [hx]) (by simp)).trans (by simp)
    have hFin (f : Fin (N + 1) → ℝ) : (∑ x : Fin (N + 1), if x = k then f x else 0) = f k :=
      (Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp)).trans (by simp)
    have hNeg (P : Fin N → Prop) [DecidablePred P] (f : Fin N → ℝ) :
        (∑ x : Fin N, if P x then -f x else 0) = -∑ x : Fin N, if P x then f x else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rmpIneqMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, one_mul, neg_mul,
      add_mul, Finset.sum_const_zero, zero_add]
    rw [hThN1, hThN, hThN]
    simp only [Finset.sum_add_distrib]
    rw [hFin, hFin, hFin, hNeg, hNeg]
    linarith [sum_if_succ_sub_castSucc_eq k
        (fun j ↦ y (.inr (.inr (.inr (.inr (.inl (t, j))))))),
      sum_if_succ_sub_castSucc_eq k
        (fun j ↦ y (.inr (.inr (.inr (.inr (.inr (t, j)))))))]

section StrongDuality

variable {N : ℕ} {W Th : Type*}

/-- The single-bus ramping ED dual is unconditionally feasible for arbitrary costs. -/
theorem exists_rmpDualFeasible (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp : ℝ) :
    ∃ (mc : Fin (N + 1) → ℝ) (muUp muDn : Th → Fin N → ℝ)
      (nuLoW nuHiW : W → Fin (N + 1) → ℝ) (nuLoT nuHiT : Th → Fin (N + 1) → ℝ),
      IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT := by
  refine ⟨fun _ ↦ vcNsp, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun w _ ↦ max (vcW w - vcNsp) 0, fun w _ ↦ max (vcNsp - vcW w) 0,
    fun t _ ↦ max (vcT t - vcNsp) 0, fun t _ ↦ max (vcNsp - vcT t) 0,
    fun _ ↦ le_rfl, fun w _ ↦ ?_, fun t _ ↦ ?_,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _,
    fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _⟩
  · dsimp only; rcases le_total vcNsp (vcW w) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · dsimp only; simp only [rmpInDual_def, rmpOutDual_def]
    split_ifs <;>
      · rcases le_total vcNsp (vcT t) with h | h
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

variable [Fintype W] [Fintype Th]

/-- **Strong LP duality** for `(4)`: every primal optimal dispatch admits a dual optimal
multiplier tuple achieving zero duality gap (`rmpDualObj = rmpFullObj`). -/
theorem exists_rmpDualOptimal_of_isRmpFullOptimal
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp : Fin (N + 1) → ℝ}
    (hopt : IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp) :
    ∃ mc muUp muDn nuLoW nuHiW nuLoT nuHiT,
      IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT ∧
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT =
        rmpFullObj vcW vcT vcNsp pW pT nsp := by
  classical
  let A := rmpIneqMatrix W Th (N := N); let b := rmpIneqRhs pMinW pMaxW pMinT pMaxT D ru rd
  let c := rmpIneqCost vcW vcT vcNsp (N := N)
  let x : RmpIneqCol W Th N → ℝ
    | .inl (w, k) => pW w k - pMinW w
    | .inr (.inl (t, k)) => pT t k - pMinT t
    | .inr (.inr k) => nsp k
  have hxFeas : LinearProgramming.IsIneqPrimalFeasible A b x := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]; have hm := rmpIneqMatrix_mulVec_eval x
    refine ⟨?_, ?_⟩
    · rintro (k | k | ⟨w, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩)
      · rw [hm.1 k]; simp only [b, rmpIneqRhs, x, Finset.sum_sub_distrib]; linarith [hopt.1.1 k]
      · rw [hm.2.1 k]; simp only [b, rmpIneqRhs, x, Finset.sum_sub_distrib]; linarith [hopt.1.1 k]
      · rw [hm.2.2.1 w k]; simp only [b, rmpIneqRhs, x]; linarith [(hopt.1.2.2.2.1 w k).2]
      · rw [hm.2.2.2.1 t k]; simp only [b, rmpIneqRhs, x]; linarith [(hopt.1.2.2.2.2.1 t k).2]
      · rw [hm.2.2.2.2.1 t j]; simp only [b, rmpIneqRhs, x]; linarith [hopt.1.2.1 t j]
      · rw [hm.2.2.2.2.2 t j]; simp only [b, rmpIneqRhs, x]; linarith [hopt.1.2.2.1 t j]
    · rintro (⟨w, k⟩ | ⟨t, k⟩ | k)
      · exact sub_nonneg.mpr (hopt.1.2.2.2.1 w k).1
      · exact sub_nonneg.mpr (hopt.1.2.2.2.2.1 t k).1
      · exact hopt.1.2.2.2.2.2 k
  have hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c x := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]; refine ⟨hxFeas, fun x' hx' ↦ ?_⟩
    rw [LinearProgramming.isIneqPrimalFeasible_iff] at hx'
    have hm' := rmpIneqMatrix_mulVec_eval x'
    let pW' : W → Fin (N + 1) → ℝ := fun w k ↦ x' (.inl (w, k)) + pMinW w
    let pT' : Th → Fin (N + 1) → ℝ := fun t k ↦ x' (.inr (.inl (t, k))) + pMinT t
    let nsp' : Fin (N + 1) → ℝ := fun k ↦ x' (.inr (.inr k))
    have hFeas' : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW' pT' nsp' := by
      refine ⟨fun k ↦ le_antisymm ?_ ?_, fun t j ↦ ?_, fun t j ↦ ?_,
        fun w k ↦ ⟨le_add_of_nonneg_left (hx'.2 (.inl (w, k))), ?_⟩,
        fun t k ↦ ⟨le_add_of_nonneg_left (hx'.2 (.inr (.inl (t, k)))), ?_⟩,
        fun k ↦ hx'.2 (.inr (.inr k))⟩
      · have := hx'.1 (.inr (.inl k)); rw [hm'.2.1 k] at this
        simp only [b, rmpIneqRhs, pW', pT', nsp', Finset.sum_add_distrib] at *; linarith
      · have := hx'.1 (.inl k); rw [hm'.1 k] at this
        simp only [b, rmpIneqRhs, pW', pT', nsp', Finset.sum_add_distrib] at *; linarith
      · have := hx'.1 (.inr (.inr (.inr (.inr (.inl (t, j)))))); rw [hm'.2.2.2.2.1 t j] at this
        simp only [b, rmpIneqRhs, pT'] at *; linarith
      · have := hx'.1 (.inr (.inr (.inr (.inr (.inr (t, j)))))); rw [hm'.2.2.2.2.2 t j] at this
        simp only [b, rmpIneqRhs, pT'] at *; linarith
      · have := hx'.1 (.inr (.inr (.inl (w, k)))); rw [hm'.2.2.1 w k] at this
        simp only [b, rmpIneqRhs, pW'] at *; linarith
      · have := hx'.1 (.inr (.inr (.inr (.inl (t, k))))); rw [hm'.2.2.2.1 t k] at this
        simp only [b, rmpIneqRhs, pT'] at *; linarith
    have hle := hopt.2 pW' pT' nsp' hFeas'
    simp only [c, dotProduct, rmpIneqCost, x, Fintype.sum_sum_type, Fintype.sum_prod_type,
      rmpFullObj_apply, pW', pT', nsp', mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib] at *; linarith
  obtain ⟨y, hyOpt, hyEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hxOpt
  have hyFeas := hyOpt.isIneqDualFeasible; rw [LinearProgramming.isIneqDualFeasible_iff] at hyFeas
  have ht := rmpIneqMatrix_transpose_mulVec_eval y
  let mc : Fin (N + 1) → ℝ := fun k ↦ y (.inl k) - y (.inr (.inl k))
  let nuHiW : W → Fin (N + 1) → ℝ := fun w k ↦ y (.inr (.inr (.inl (w, k))))
  let nuHiT : Th → Fin (N + 1) → ℝ := fun t k ↦ y (.inr (.inr (.inr (.inl (t, k)))))
  let muUp : Th → Fin N → ℝ := fun t j ↦ y (.inr (.inr (.inr (.inr (.inl (t, j))))))
  let muDn : Th → Fin N → ℝ := fun t j ↦ y (.inr (.inr (.inr (.inr (.inr (t, j))))))
  let nuLoW : W → Fin (N + 1) → ℝ := fun w k ↦ vcW w - mc k + nuHiW w k
  let nuLoT : Th → Fin (N + 1) → ℝ := fun t k ↦ vcT t - mc k +
    (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
    (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) + nuHiT t k
  have hdFeas : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT := by
    refine ⟨fun k ↦ ?_, fun _ _ ↦ by ring, fun _ _ ↦ by ring, fun _ _ ↦ hyFeas.2 _,
      fun _ _ ↦ hyFeas.2 _, fun w k ↦ ?_, fun _ _ ↦ hyFeas.2 _, fun t k ↦ ?_,
      fun _ _ ↦ hyFeas.2 _⟩
    · have h := hyFeas.1 (.inr (.inr k)); rw [ht.1 k] at h; exact h
    · have h := hyFeas.1 (.inl (w, k)); rw [ht.2.1 w k] at h
      simp only [nuLoW, mc, nuHiW, c, rmpIneqCost] at *; linarith
    · have h := hyFeas.1 (.inr (.inl (t, k))); rw [ht.2.2 t k] at h
      simp only [nuLoT, mc, nuHiT, muUp, muDn, c, rmpIneqCost] at *; linarith
  have hzeroU : ∑ t, ∑ k, (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pMinT t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      simp_rw [← Finset.sum_mul, sum_rmpInDual_sub_rmpOutDual, zero_mul]
  have hzeroD : ∑ t, ∑ k, (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pMinT t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      simp_rw [← Finset.sum_mul, sum_rmpInDual_sub_rmpOutDual, zero_mul]
  have hGapEq : rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT =
      rmpFullObj vcW vcT vcNsp pW pT nsp := by
    have hby : b ⬝ᵥ y = (∑ k, mc k * D k) - (∑ w, ∑ k, mc k * pMinW w) -
        (∑ t, ∑ k, mc k * pMinT t) - (∑ w, ∑ k, nuHiW w k * pMaxW w k) +
        (∑ w, ∑ k, nuHiW w k * pMinW w) - (∑ t, ∑ k, nuHiT t k * pMaxT t k) +
        (∑ t, ∑ k, nuHiT t k * pMinT t) - (∑ t, ∑ j, muUp t j * ru t) -
        (∑ t, ∑ j, muDn t j * rd t) := by
      simp only [b, dotProduct, rmpIneqRhs, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hWsum : ∑ k, mc k * ∑ w, pMinW w = ∑ w, ∑ k, mc k * pMinW w := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hTsum : ∑ k, mc k * ∑ t, pMinT t = ∑ t, ∑ k, mc k * pMinT t := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hs1 : (∑ k, (D k - (∑ w, pMinW w) - ∑ t, pMinT t) * y (.inl k)) +
          ∑ k, -(D k - (∑ w, pMinW w) - ∑ t, pMinT t) * y (.inr (.inl k)) =
          (∑ k, mc k * D k) - (∑ w, ∑ k, mc k * pMinW w) - ∑ t, ∑ k, mc k * pMinT t := by
        rw [← Finset.sum_add_distrib, ← hWsum, ← hTsum]; simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [mc]; ring
      have hs2 : ∑ w, ∑ k, -(pMaxW w k - pMinW w) * y (.inr (.inr (.inl (w, k)))) =
          -(∑ w, ∑ k, nuHiW w k * pMaxW w k) + ∑ w, ∑ k, nuHiW w k * pMinW w := by
        simp only [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, nuHiW]
        simp_rw [mul_comm]; ring
      have hs3 : ∑ t, ∑ k, -(pMaxT t k - pMinT t) * y (.inr (.inr (.inr (.inl (t, k))))) =
          -(∑ t, ∑ k, nuHiT t k * pMaxT t k) + ∑ t, ∑ k, nuHiT t k * pMinT t := by
        simp only [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, nuHiT]
        simp_rw [mul_comm]; ring
      have hs4 : ∑ t, ∑ j, -ru t * y (.inr (.inr (.inr (.inr (.inl (t, j)))))) =
          -(∑ t, ∑ j, muUp t j * ru t) := by
        simp only [neg_mul, Finset.sum_neg_distrib, muUp]
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hs5 : ∑ t, ∑ j, -rd t * y (.inr (.inr (.inr (.inr (.inr (t, j)))))) =
          -(∑ t, ∑ j, muDn t j * rd t) := by
        simp only [neg_mul, Finset.sum_neg_distrib, muDn]
        congr 1; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith [hs1, hs2, hs3, hs4, hs5]
    have hcx : c ⬝ᵥ x = rmpFullObj vcW vcT vcNsp pW pT nsp -
        (∑ w, ∑ _k : Fin (N + 1), vcW w * pMinW w) -
        (∑ t, ∑ _k : Fin (N + 1), vcT t * pMinT t) := by
      simp only [c, dotProduct, rmpIneqCost, x, Fintype.sum_sum_type, Fintype.sum_prod_type,
        rmpFullObj_apply, mul_sub, Finset.sum_sub_distrib]; ring
    have hLoW : ∑ w, ∑ k, nuLoW w k * pMinW w = (∑ w, ∑ _k : Fin (N + 1), vcW w * pMinW w) -
        (∑ w, ∑ k, mc k * pMinW w) + ∑ w, ∑ k, nuHiW w k * pMinW w := by
      simp only [nuLoW, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hLoT : ∑ t, ∑ k, nuLoT t k * pMinT t = (∑ t, ∑ _k : Fin (N + 1), vcT t * pMinT t) -
        (∑ t, ∑ k, mc k * pMinT t) + ∑ t, ∑ k, nuHiT t k * pMinT t := by
      rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
        show nuLoT t k * pMinT t = (vcT t * pMinT t - mc k * pMinT t) +
          (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pMinT t -
          (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pMinT t +
          nuHiT t k * pMinT t from by simp only [nuLoT]; ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; rw [hzeroU, hzeroD]; ring
    rw [rmpDualObj_apply, hLoW, hLoT]; linarith [hyEq, hby, hcx]
  exact ⟨mc, muUp, muDn, nuLoW, nuHiW, nuLoT, nuHiT,
    isRmpDualOptimal_of_duality_eq hopt.1 hdFeas hGapEq.symm, hGapEq⟩

/-- Any primal-optimal and dual-optimal pair for `(4)` has equal objective values. -/
theorem rmp_duality_eq_of_optimal
    {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ} {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ}
    {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ} {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp mc : Fin (N + 1) → ℝ}
    {muUp muDn : Th → Fin N → ℝ} {nuLoW nuHiW : W → Fin (N + 1) → ℝ}
    {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hp : IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT := by
  obtain ⟨mc', muUp', muDn', nuLoW', nuHiW', nuLoT', nuHiT', hd', hEq'⟩ :=
    exists_rmpDualOptimal_of_isRmpFullOptimal hp
  exact le_antisymm (hEq'.symm.trans_le (hd.2 mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' hd'.1))
    (rmp_weak_duality hp.1 hd.1)

end StrongDuality

end Papers.arxiv_2310_19369
