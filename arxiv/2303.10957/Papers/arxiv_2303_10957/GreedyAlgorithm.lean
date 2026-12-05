module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Salazar Celis, "Adaptive Thiele
   interpolation", arXiv:2303.10957 (v1), https://arxiv.org/abs/2303.10957v1, DOI:
   https://doi.org/10.1145/3594252.3594254. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10957.AdaptiveSelection

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy Adaptive Selection and Backward Evaluation

This module formalizes the breakdown observations, greedy adaptive ordering construction,
minimum-norm initial node choice, and backward continued-fraction evaluation algorithm for Oliver
Salazar Celis, *Adaptive Thiele interpolation* (`arXiv:2303.10957v1`).

## Main declarations

* `Papers.arxiv_2303_10957.thieleInvDiff_one_none_of_eq_val`: division by zero at
  $\varphi_1[x_0, x_1]$ when two successive points have equal values $f_1 = f_0$.
* `Papers.arxiv_2303_10957.thieleInvDiff_collinear_breakdown`: division by zero at
  $\varphi_1[x_0, x_1]$ or $\varphi_2[x_0, x_1, x_2]$ for three successive collinear points.
* `Papers.arxiv_2303_10957.exists_adaptive_ordering`: existence of a permutation $\sigma$ and step
  $m \le n$ yielding finite inverse differences, distinct consecutive convergents, non-vanishing
  denominators $B_i(x_{\sigma(i)}) \neq 0$, and exact interpolation.
* `Papers.arxiv_2303_10957.exists_min_norm_initial_node`,
  `Papers.arxiv_2303_10957.min_norm_initial_node_eq_zero_of_exists_zero`: Remark 1 minimum-norm
  initial node selection $x_0$ and exact zero capture when a root is present in the data.
* `Papers.arxiv_2303_10957.exists_greedy_next_node`,
  `Papers.arxiv_2303_10957.exists_greedy_adaptive_ordering`: full greedy adaptive ordering
  combining Remark 1 minimum-norm initial selection with Section 2 / Appendix A `cfrac_interpolate`
  error-maximizing next-node selection.
* `Papers.arxiv_2303_10957.cfracEval`, `Papers.arxiv_2303_10957.cfracEvalValid`,
  `Papers.arxiv_2303_10957.cfracEvalLoop`,
  `Papers.arxiv_2303_10957.cfracEval_eq_thieleConvergentEval`,
  `Papers.arxiv_2303_10957.cfracEvalLoop_eq_thieleConvergentEval`,
  `Papers.arxiv_2303_10957.cfracEval_nonvacuous_witness`: Appendix A
  backward continued-fraction evaluation (`cfrac_eval`) and equivalence with Wallis convergents.

## Source correspondence

`Thiele_Salazar.tex` (`arXiv:2303.10957v1`):
* Section 2 (`\label{greedy}`, line 138):
  `Papers.arxiv_2303_10957.thieleInvDiff_one_none_of_eq_val`,
  `Papers.arxiv_2303_10957.thieleInvDiff_collinear_breakdown`.
* Section 2 & Remark 1 (lines 145–148, 244–247):
  `Papers.arxiv_2303_10957.exists_adaptive_ordering`,
  `Papers.arxiv_2303_10957.exists_min_norm_initial_node`,
  `Papers.arxiv_2303_10957.min_norm_initial_node_eq_zero_of_exists_zero`,
  `Papers.arxiv_2303_10957.exists_greedy_next_node`,
  `Papers.arxiv_2303_10957.exists_greedy_adaptive_ordering`.
* Appendix A (`\label{sec:maple}`, `cfrac_eval` & `cfrac_interpolate`, lines 324–355):
  `Papers.arxiv_2303_10957.cfracEval`, `Papers.arxiv_2303_10957.cfracEvalValid`,
  `Papers.arxiv_2303_10957.cfracEvalLoop`,
  `Papers.arxiv_2303_10957.cfracEval_eq_thieleConvergentEval`,
  `Papers.arxiv_2303_10957.cfracEvalLoop_eq_thieleConvergentEval`,
  `Papers.arxiv_2303_10957.cfracEval_nonvacuous_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10957

open PaperLib.NumericalAnalysis
open scoped Polynomial Matrix

section MapleDocExamples

variable {K : Type*} [Field K]

open Classical in
/-- Two successive points with the same dependent value ($f_1 = f_0$) produce division by zero
at $\varphi_1[x_0, x_1]$. -/
theorem thieleInvDiff_one_none_of_eq_val (x f : ℕ → K) (hf : f 1 = f 0) :
    thieleDiagInvDiff x f 1 = none := by
  classical
  rw [thieleDiagInvDiff_def,
    thieleInvDiff_succ_of_some_some x f 0 1 (thieleInvDiff_zero x f 0) (thieleInvDiff_zero x f 1)]
  simp [hf]

open Classical in
/-- Three successive collinear points $f_i = \alpha x_i + \beta$ ($i = 0, 1, 2$) produce division by
zero ($\varphi_1[x_0, x_1] = \infty$ if $\alpha = 0$, or $\varphi_2[x_0, x_1, x_2] = \infty$ if
$\alpha \neq 0$). -/
theorem thieleInvDiff_collinear_breakdown (x f : ℕ → K) (α β : K)
    (hx01 : x 1 ≠ x 0) (hx02 : x 2 ≠ x 0)
    (hf0 : f 0 = α * x 0 + β) (hf1 : f 1 = α * x 1 + β) (hf2 : f 2 = α * x 2 + β) :
    thieleDiagInvDiff x f 1 = none ∨ thieleDiagInvDiff x f 2 = none := by
  classical
  by_cases hα : α = 0
  · left
    apply thieleInvDiff_one_none_of_eq_val
    rw [hf0, hf1, hα]
    ring
  · right
    have hf10 : f 1 ≠ f 0 := by
      rw [hf0, hf1]
      intro h
      exact hα (mul_right_cancel₀ (sub_ne_zero.mpr hx01) (by linear_combination h))
    have hf20 : f 2 ≠ f 0 := by
      rw [hf0, hf2]
      intro h
      exact hα (mul_right_cancel₀ (sub_ne_zero.mpr hx02) (by linear_combination h))
    have h11 : thieleInvDiff x f 1 1 = some (α⁻¹) := by
      rw [thieleInvDiff_succ_of_some_some x f 0 1
        (thieleInvDiff_zero x f 0) (thieleInvDiff_zero x f 1)]
      simp only [hf10, ↓reduceIte, Option.some.injEq]
      rw [div_eq_iff (sub_ne_zero.mpr hf10), hf0, hf1]
      field_simp [hα]
      ring
    have h12 : thieleInvDiff x f 1 2 = some (α⁻¹) := by
      rw [thieleInvDiff_succ_of_some_some x f 0 2
        (thieleInvDiff_zero x f 0) (thieleInvDiff_zero x f 2)]
      simp only [hf20, ↓reduceIte, Option.some.injEq]
      rw [div_eq_iff (sub_ne_zero.mpr hf20), hf0, hf2]
      field_simp [hα]
      ring
    rw [thieleDiagInvDiff_def, thieleInvDiff_succ_of_some_some x f 1 2 h11 h12]
    simp

end MapleDocExamples

section GreedyAndAdaptiveOrdering

private theorem finExtend_perm_swap_prefix {K : Type*} [Zero K] {n : ℕ}
    (v : Fin (n + 1) → K) (σ : Equiv.Perm (Fin (n + 1)))
    (i j : Fin (n + 1)) {r : ℕ} (hr_i : r < i.1) (hr_j : r < j.1) :
    finExtend (v ∘ (σ * Equiv.swap i j)) r = finExtend (v ∘ σ) r := by
  have hr_lt : r < n + 1 := Nat.lt_trans hr_i i.2
  rw [finExtend_lt _ hr_lt, finExtend_lt _ hr_lt]
  simp only [Function.comp_apply, Equiv.Perm.mul_apply]
  have hne_i : (⟨r, hr_lt⟩ : Fin (n + 1)) ≠ i := fun h ↦ by
    have : r = i.1 := congr_arg Fin.val h
    omega
  have hne_j : (⟨r, hr_lt⟩ : Fin (n + 1)) ≠ j := fun h ↦ by
    have : r = j.1 := congr_arg Fin.val h
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hne_i hne_j]

private theorem finExtend_perm_swap_at {K : Type*} [Zero K] {n : ℕ}
    (v : Fin (n + 1) → K) (σ : Equiv.Perm (Fin (n + 1)))
    (i j : Fin (n + 1)) :
    finExtend (v ∘ (σ * Equiv.swap i j)) i.1 = v (σ j) := by
  rw [finExtend_lt _ i.2]
  simp

private theorem perm_swap_tail_mem_iff {n : ℕ} (i j t : Fin (n + 1))
    (m : ℕ) (hi : m + 1 ≤ i.1) (hj : m + 1 ≤ j.1) :
    m + 1 ≤ (Equiv.swap i j t).1 ↔ m + 1 ≤ t.1 := by
  by_cases hti : t = i
  · subst hti
    simp [hi, hj]
  · by_cases htj : t = j
    · subst htj
      simp [hi, hj]
    · rw [Equiv.swap_apply_of_ne_of_ne hti htj]

open Classical in
private theorem thieleResidual_eq_zero_of_quot {K : Type*} [Field K]
    (x a : ℕ → K) (m : ℕ) (w y : K)
    (hquot : thielePolyQuot x a m w = some y) :
    thieleResidual x a m w y = 0 := by
  classical
  rw [thielePolyQuot_def] at hquot
  rw [thieleResidual_def]
  by_cases hb : (thieleDenPoly x a m).eval w = 0
  · simp [hb] at hquot
  · simp only [hb, ↓reduceIte, Option.some.injEq] at hquot
    rw [div_eq_iff hb] at hquot
    rw [sub_eq_zero, eq_comm]
    exact hquot

open Classical in
private theorem adaptive_ordering_finish {K : Type*} [Field K] {n : ℕ}
    {z g : Fin (n + 1) → K} (hz : Function.Injective z)
    {σ : Equiv.Perm (Fin (n + 1))} {m : ℕ} (hm : m ≤ n) {a : ℕ → K}
    (hdiag : ∀ i ≤ m, thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i))
    (hres : ∀ k : Fin (n + 1), thieleResidual (finExtend (z ∘ σ)) a m (z k) (g k) = 0) :
    m ≤ n ∧
    (∀ i ≤ m, thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i)) ∧
    (∀ j < m, ∀ w : K, (∀ k ≤ j, w ≠ finExtend (z ∘ σ) k) →
      thielePolyQuot (finExtend (z ∘ σ)) a j w ≠
        thielePolyQuot (finExtend (z ∘ σ)) a (j + 1) w) ∧
    (∀ j < m,
      thieleRatFunc (finExtend (z ∘ σ)) a j ≠ thieleRatFunc (finExtend (z ∘ σ)) a (j + 1)) ∧
    (∀ j < m,
      thieleHomRatFunc (finExtend (z ∘ σ))
        (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) j ≠
      thieleHomRatFunc (finExtend (z ∘ σ))
        (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) (j + 1)) ∧
    (∀ i ≤ m, (thieleDenPoly (finExtend (z ∘ σ)) a i).eval (finExtend (z ∘ σ) i) ≠ 0) ∧
    (∀ k : Fin (n + 1), thieleResidual (finExtend (z ∘ σ)) a m (z k) (g k) = 0) ∧
    (∀ k : Fin (n + 1), (thieleDenPoly (finExtend (z ∘ σ)) a m).eval (z k) ≠ 0 →
      thieleConvergentEval (finExtend (z ∘ σ)) a m (z k) = g k) := by
  have hz' : Function.Injective (z ∘ σ) := hz.comp σ.injective
  have hden_eval : ∀ i ≤ m,
      (thieleDenPoly (finExtend (z ∘ σ)) a i).eval (finExtend (z ∘ σ) i) ≠ 0 :=
    fun i hi ↦ (thieleConvergent_interpolates (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) a i
      (fun r s hr hs hrs ↦ finExtend_injOn hz' (by omega) (by omega) hrs)
      (fun r hr ↦ hdiag r (Nat.le_trans hr hi))).2.1
  have hrat_ne : ∀ j < m,
      thieleRatFunc (finExtend (z ∘ σ)) a j ≠ thieleRatFunc (finExtend (z ∘ σ)) a (j + 1) := by
    intro j hj
    have hb0 : thieleDenPoly (finExtend (z ∘ σ)) a j ≠ 0 :=
      fun h ↦ hden_eval j (Nat.le_of_lt hj) (by simp [h])
    have hb1 : thieleDenPoly (finExtend (z ∘ σ)) a (j + 1) ≠ 0 :=
      fun h ↦ hden_eval (j + 1) hj (by simp [h])
    exact thieleRatFunc_ne_succ (finExtend (z ∘ σ)) a j hb0 hb1
  have hhom_eq : ∀ i ≤ m,
      thieleHomRatFunc (finExtend (z ∘ σ))
        (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) i =
      thieleRatFunc (finExtend (z ∘ σ)) a i := by
    intro i hi
    rw [thieleHomRatFunc_def, thieleRatFunc_def,
      thieleHomNumPoly_eq_thieleNumPoly (finExtend (z ∘ σ)) a _ i
        (fun r hr ↦ hdiag r (Nat.le_trans hr hi)),
      thieleHomDenPoly_eq_thieleDenPoly (finExtend (z ∘ σ)) a _ i
        (fun r hr ↦ hdiag r (Nat.le_trans hr hi))]
  have hhom_ne : ∀ j < m,
      thieleHomRatFunc (finExtend (z ∘ σ))
        (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) j ≠
      thieleHomRatFunc (finExtend (z ∘ σ))
        (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) (j + 1) := by
    intro j hj
    rw [hhom_eq j (Nat.le_of_lt hj), hhom_eq (j + 1) hj]
    exact hrat_ne j hj
  refine ⟨hm, hdiag, fun j _ w hw ↦ thielePolyQuot_ne_succ (finExtend (z ∘ σ)) a j w hw,
    hrat_ne, hhom_ne, hden_eval, hres, fun k hden_k ↦ ?_⟩
  rw [thieleConvergentEval_def, div_eq_iff hden_k]
  have hrk := hres k
  rw [thieleResidual_def, sub_eq_zero] at hrk
  exact hrk.symm

open Classical in
private theorem exists_adaptive_chain_general {K : Type*} [Field K] {n : ℕ}
    {z g : Fin (n + 1) → K} (hz : Function.Injective z) (k₀ : Fin (n + 1))
    (P : Equiv.Perm (Fin (n + 1)) → (ℕ → K) → ℕ → Prop)
    (hP_congr : ∀ σ₁ σ₂ : Equiv.Perm (Fin (n + 1)), ∀ a₁ a₂ : ℕ → K, ∀ j : ℕ,
      (∀ r ≤ j, finExtend (z ∘ σ₁) r = finExtend (z ∘ σ₂) r) →
      (∀ r ≤ j, a₁ r = a₂ r) →
      finExtend (z ∘ σ₁) (j + 1) = finExtend (z ∘ σ₂) (j + 1) →
      finExtend (g ∘ σ₁) (j + 1) = finExtend (g ∘ σ₂) (j + 1) →
      (∃ τ : Equiv.Perm (Fin (n + 1)),
        σ₁ = σ₂ * τ ∧ ∀ t : Fin (n + 1), j + 1 ≤ (τ t).1 ↔ j + 1 ≤ t.1) →
      (P σ₁ a₁ j ↔ P σ₂ a₂ j))
    (hP_step : ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : ℕ → K) (m : ℕ), m < n →
      (∃ k : Fin (n + 1), m + 1 ≤ k.1 ∧
        thielePolyQuot (finExtend (z ∘ σ)) a m (z (σ k)) ≠ some (g (σ k))) →
      ∃ k_star : Fin (n + 1), m + 1 ≤ k_star.1 ∧
        thielePolyQuot (finExtend (z ∘ σ)) a m (z (σ k_star)) ≠ some (g (σ k_star)) ∧
        ∀ (σ' : Equiv.Perm (Fin (n + 1))) (a' : ℕ → K),
          (∀ r ≤ m, finExtend (z ∘ σ') r = finExtend (z ∘ σ) r) →
          (∀ r ≤ m, a' r = a r) →
          finExtend (z ∘ σ') (m + 1) = z (σ k_star) →
          finExtend (g ∘ σ') (m + 1) = g (σ k_star) →
          (∃ τ : Equiv.Perm (Fin (n + 1)),
            σ' = σ * τ ∧ ∀ t : Fin (n + 1), m + 1 ≤ (τ t).1 ↔ m + 1 ≤ t.1) →
          P σ' a' m) :
    ∀ m : ℕ, m ≤ n →
      (∃ (σ : Equiv.Perm (Fin (n + 1))) (m' : ℕ) (a : ℕ → K),
        m' ≤ m ∧ σ 0 = k₀ ∧ (∀ j < m', P σ a j) ∧
        (∀ i ≤ m', thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i)) ∧
        (∀ k : Fin (n + 1), thieleResidual (finExtend (z ∘ σ)) a m' (z (σ k)) (g (σ k)) = 0)) ∨
      (∃ (σ : Equiv.Perm (Fin (n + 1))) (a : ℕ → K),
        σ 0 = k₀ ∧ (∀ j < m, P σ a j) ∧
        (∀ i ≤ m, thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i)) ∧
        (∀ k : Fin (n + 1), k.1 ≤ m →
          thieleResidual (finExtend (z ∘ σ)) a m (z (σ k)) (g (σ k)) = 0))
  | 0, _ => by
    right
    let σ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
    refine ⟨σ₀, fun _ ↦ g k₀, ?_, fun j hj ↦ by omega, fun i hi ↦ ?_, fun k hk ↦ ?_⟩
    · simp [σ₀]
    · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simp [σ₀]
    · have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk)
      subst hk0
      simp [thieleResidual_def, σ₀]
  | m + 1, hmn => by
    rcases exists_adaptive_chain_general hz k₀ P hP_congr hP_step m (by omega) with
        ⟨σ, m', a, hm'm, hσ0, hP, hdiag, hres⟩ | ⟨σ, a, hσ0, hP, hdiag, hres⟩
    · exact Or.inl ⟨σ, m', a, Nat.le_succ_of_le hm'm, hσ0, hP, hdiag, hres⟩
    · by_cases hex : ∃ k : Fin (n + 1), m + 1 ≤ k.1 ∧
          thielePolyQuot (finExtend (z ∘ σ)) a m (z (σ k)) ≠ some (g (σ k))
      · obtain ⟨k_star, hk_ge, hk_ne, hk_P⟩ := hP_step σ a m (by omega) hex
        let idxNext : Fin (n + 1) := ⟨m + 1, by omega⟩
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap idxNext k_star
        let σ' : Equiv.Perm (Fin (n + 1)) := σ * τ
        have hσ'0 : σ' 0 = k₀ := by
          rw [← hσ0]
          simp only [σ', τ, Equiv.Perm.mul_apply]
          have h01 : (0 : Fin (n + 1)) ≠ idxNext := fun h ↦ by
            have : (0 : ℕ) = idxNext.1 := congr_arg Fin.val h
            simp [idxNext] at this
          have h02 : (0 : Fin (n + 1)) ≠ k_star := fun h ↦ by
            have : (0 : ℕ) = k_star.1 := congr_arg Fin.val h
            omega
          rw [Equiv.swap_apply_of_ne_of_ne h01 h02]
        have hpref_z : ∀ r ≤ m, finExtend (z ∘ σ') r = finExtend (z ∘ σ) r := fun r hr ↦
          finExtend_perm_swap_prefix z σ idxNext k_star (by simp [idxNext]; omega) (by omega)
        have hpref_g : ∀ r ≤ m, finExtend (g ∘ σ') r = finExtend (g ∘ σ) r := fun r hr ↦
          finExtend_perm_swap_prefix g σ idxNext k_star (by simp [idxNext]; omega) (by omega)
        have hdiag' : ∀ i ≤ m,
            thieleDiagInvDiff (finExtend (z ∘ σ')) (finExtend (g ∘ σ')) i = some (a i) := by
          intro i hi
          rw [thieleDiagInvDiff_congr_prefix (finExtend (z ∘ σ')) (finExtend (z ∘ σ))
            (finExtend (g ∘ σ')) (finExtend (g ∘ σ)) i
            (fun r hr ↦ hpref_z r (by omega)) (fun r hr ↦ hpref_g r (by omega))]
          exact hdiag i hi
        have hnext_z : finExtend (z ∘ σ') (m + 1) = z (σ k_star) :=
          finExtend_perm_swap_at z σ idxNext k_star
        have hnext_g : finExtend (g ∘ σ') (m + 1) = g (σ k_star) :=
          finExtend_perm_swap_at g σ idxNext k_star
        have hnum_eq : thieleNumPoly (finExtend (z ∘ σ')) a m =
            thieleNumPoly (finExtend (z ∘ σ)) a m :=
          thieleNumPoly_congr_prefix _ _ _ _ m hpref_z (fun _ _ ↦ rfl)
        have hden_eq : thieleDenPoly (finExtend (z ∘ σ')) a m =
            thieleDenPoly (finExtend (z ∘ σ)) a m :=
          thieleDenPoly_congr_prefix _ _ _ _ m hpref_z (fun _ _ ↦ rfl)
        have hquot_eq : ∀ w : K,
            thielePolyQuot (finExtend (z ∘ σ')) a m w =
              thielePolyQuot (finExtend (z ∘ σ)) a m w := by
          intro w
          rw [thielePolyQuot_def, thielePolyQuot_def, hnum_eq, hden_eq]
        have hadapt_m : thielePolyQuot (finExtend (z ∘ σ')) a m (finExtend (z ∘ σ') (m + 1)) ≠
            some (finExtend (g ∘ σ') (m + 1)) := by
          rw [hquot_eq, hnext_z, hnext_g]
          exact hk_ne
        have hz' : Function.Injective (z ∘ σ') := hz.comp σ'.injective
        obtain ⟨_, a_next, ha_next, _⟩ :=
          adaptive_step_properties hz' (show m < n by omega) hdiag' hadapt_m
        let a' : ℕ → K := Function.update a (m + 1) a_next
        have hdiag_all : ∀ i ≤ m + 1,
            thieleDiagInvDiff (finExtend (z ∘ σ')) (finExtend (g ∘ σ')) i = some (a' i) := by
          intro i hi
          rcases Nat.of_le_succ hi with him | rfl
          · simp [a', Function.update_of_ne (by omega : i ≠ m + 1), hdiag' i him]
          · simp [a', ha_next]
        have hτ_m : ∃ τ₀ : Equiv.Perm (Fin (n + 1)),
            σ' = σ * τ₀ ∧ ∀ t : Fin (n + 1), m + 1 ≤ (τ₀ t).1 ↔ m + 1 ≤ t.1 :=
          ⟨τ, rfl, fun t ↦ perm_swap_tail_mem_iff idxNext k_star t m (by simp [idxNext]) hk_ge⟩
        have hP_m : P σ' a' m :=
          hk_P σ' a' hpref_z
            (fun r hr ↦ by simp [a', Function.update_of_ne (by omega : r ≠ m + 1)])
            hnext_z hnext_g hτ_m
        have hP_all : ∀ j < m + 1, P σ' a' j := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
          · exact (hP_congr σ' σ a' a j
              (fun r hr ↦ hpref_z r (by omega))
              (fun r hr ↦ by simp [a', Function.update_of_ne (by omega : r ≠ m + 1)])
              (hpref_z (j + 1) (by omega))
              (hpref_g (j + 1) (by omega))
              ⟨τ, rfl, fun t ↦ perm_swap_tail_mem_iff idxNext k_star t j
                (by simp [idxNext]; omega) (by omega)⟩).mpr (hP j hjm)
          · exact hP_m
        have hinterp := thieleConvergent_interpolates (finExtend (z ∘ σ')) (finExtend (g ∘ σ')) a'
          (m + 1) (fun r s hr hs hrs ↦ finExtend_injOn hz' (by omega) (by omega) hrs) hdiag_all
        refine Or.inr ⟨σ', a', hσ'0, hP_all, hdiag_all, fun k hk ↦ ?_⟩
        have hres_k := hinterp.1 k.1 hk
        rwa [finExtend_fin, finExtend_fin] at hres_k
      · push Not at hex
        have hres_all : ∀ k : Fin (n + 1),
            thieleResidual (finExtend (z ∘ σ)) a m (z (σ k)) (g (σ k)) = 0 := by
          intro k
          by_cases hle : k.1 ≤ m
          · exact hres k hle
          · have hge : m + 1 ≤ k.1 := by omega
            exact thieleResidual_eq_zero_of_quot _ _ _ _ _ (hex k hge)
        exact Or.inl ⟨σ, m, a, Nat.le_succ m, hσ0, hP, hdiag, hres_all⟩

open Classical in
/-- Existence of an adaptive ordering (`\label{greedy}`, Theorem `\label{thm:different}`): for any
distinct interpolation nodes $(z_k)_{0 \le k \le n}$ and values $(g_k)_{0 \le k \le n}$ in a field
$K$, there exist a permutation $\sigma \in S_{n+1}$, a stopping step $m \le n$, and finite
coefficients $a_0, \dots, a_m \in K$ such that all diagonal inverse differences up to $m$ are
finite, consecutive convergents up to $m$ differ, $B_i(z_{\sigma(i)}) \neq 0$ for $i \le m$, and
$C_m$ interpolates $(z_k, g_k)$ for every $0 \le k \le n$. -/
theorem exists_adaptive_ordering {K : Type*} [Field K] {n : ℕ} {z g : Fin (n + 1) → K}
    (hz : Function.Injective z) :
    ∃ (σ : Equiv.Perm (Fin (n + 1))) (m : ℕ) (a : ℕ → K),
      m ≤ n ∧
      (∀ i ≤ m, thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i)) ∧
      (∀ j < m, ∀ w : K, (∀ k ≤ j, w ≠ finExtend (z ∘ σ) k) →
        thielePolyQuot (finExtend (z ∘ σ)) a j w ≠
          thielePolyQuot (finExtend (z ∘ σ)) a (j + 1) w) ∧
      (∀ j < m,
        thieleRatFunc (finExtend (z ∘ σ)) a j ≠ thieleRatFunc (finExtend (z ∘ σ)) a (j + 1)) ∧
      (∀ j < m,
        thieleHomRatFunc (finExtend (z ∘ σ))
          (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) j ≠
        thieleHomRatFunc (finExtend (z ∘ σ))
          (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) (j + 1)) ∧
      (∀ i ≤ m, (thieleDenPoly (finExtend (z ∘ σ)) a i).eval (finExtend (z ∘ σ) i) ≠ 0) ∧
      (∀ k : Fin (n + 1), thieleResidual (finExtend (z ∘ σ)) a m (z k) (g k) = 0) ∧
      (∀ k : Fin (n + 1), (thieleDenPoly (finExtend (z ∘ σ)) a m).eval (z k) ≠ 0 →
        thieleConvergentEval (finExtend (z ∘ σ)) a m (z k) = g k) := by
  let P : Equiv.Perm (Fin (n + 1)) → (ℕ → K) → ℕ → Prop := fun _ _ _ ↦ True
  have hchain := exists_adaptive_chain_general (g := g) hz (0 : Fin (n + 1)) P
    (fun _ _ _ _ _ _ _ _ _ _ ↦ Iff.rfl)
    (fun _ _ _ _ ⟨k, hk, hne⟩ ↦ ⟨k, hk, hne, fun _ _ _ _ _ _ _ ↦ trivial⟩) n le_rfl
  rcases hchain with ⟨σ, m, a, hm, _, _, hdiag, hres⟩ | ⟨σ, a, _, _, hdiag, hres⟩
  · refine ⟨σ, m, a, adaptive_ordering_finish hz hm hdiag (fun k ↦ ?_)⟩
    simpa using hres (σ.symm k)
  · refine ⟨σ, n, a, adaptive_ordering_finish hz le_rfl hdiag (fun k ↦ ?_)⟩
    simpa using hres (σ.symm k) (Nat.lt_succ_iff.mp (σ.symm k).2)

/-- Remark 1 minimum-norm initial node selection: for any nonempty finite vector of values
$(g_k)_{0 \le k \le n}$ in a normed field $K$, there exists an index $k_0$ minimizing $\|g_k\|$. -/
theorem exists_min_norm_initial_node {K : Type*} [NormedField K] {n : ℕ}
    (g : Fin (n + 1) → K) :
    ∃ k₀ : Fin (n + 1), ∀ k : Fin (n + 1), ‖g k₀‖ ≤ ‖g k‖ := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ ‖g k‖) Finset.univ_nonempty
  exact ⟨k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩

/-- Remark 1 exact zero capture: if $k_0$ minimizes $\|g_k\|$ across all $0 \le k \le n$ and $g$
vanishes at some node $k_1$, then $g_{k_0} = 0$. -/
theorem min_norm_initial_node_eq_zero_of_exists_zero {K : Type*} [NormedField K] {n : ℕ}
    {g : Fin (n + 1) → K} {k₀ : Fin (n + 1)}
    (hmin : ∀ k : Fin (n + 1), ‖g k₀‖ ≤ ‖g k‖)
    (hzero : ∃ k₁ : Fin (n + 1), g k₁ = 0) :
    g k₀ = 0 := by
  obtain ⟨k₁, hk₁⟩ := hzero
  have hle : ‖g k₀‖ ≤ 0 := by
    simpa [hk₁] using hmin k₁
  exact norm_le_zero_iff.mp hle

open Classical in
/-- Greedy next-node selection (`\label{greedy}`, Appendix A `cfrac_interpolate`): given a
nonempty subset $S$ of remaining nodes containing at least one node $k$ where $C_j(z_k) \neq g_k$,
there exists a greedy node $k^* \in S$ with $C_j(z_{k^*}) \neq g_{k^*}$ that either hits a pole
$B_j(z_{k^*}) = 0$ (maximal projective error $\infty$) or else $B_j(z_k) \neq 0$ on all of $S$ and
$k^*$ maximizes the interpolation error $\|C_j(z_k) - g_k\|$. -/
theorem exists_greedy_next_node {K : Type*} [NormedField K] {n : ℕ}
    (x a : ℕ → K) (j : ℕ) (z g : Fin (n + 1) → K)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (hex : ∃ k ∈ S, thielePolyQuot x a j (z k) ≠ some (g k)) :
    ∃ k_star ∈ S,
      thielePolyQuot x a j (z k_star) ≠ some (g k_star) ∧
      ((thieleDenPoly x a j).eval (z k_star) = 0 ∨
        ((∀ k ∈ S, (thieleDenPoly x a j).eval (z k) ≠ 0) ∧
          ∀ k ∈ S, ‖thieleConvergentEval x a j (z k) - g k‖ ≤
            ‖thieleConvergentEval x a j (z k_star) - g k_star‖)) := by
  by_cases hpole : ∃ k_pole ∈ S, (thieleDenPoly x a j).eval (z k_pole) = 0
  · obtain ⟨k_pole, hk_mem, hk_den⟩ := hpole
    refine ⟨k_pole, hk_mem, ?_, Or.inl hk_den⟩
    rw [thielePolyQuot_def]
    simp [hk_den]
  · push Not at hpole
    obtain ⟨k_star, hk_mem, hk_max⟩ :=
      Finset.exists_max_image S (fun k ↦ ‖thieleConvergentEval x a j (z k) - g k‖) hS
    refine ⟨k_star, hk_mem, ?_, Or.inr ⟨hpole, hk_max⟩⟩
    obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hex
    have hden_k₀ : (thieleDenPoly x a j).eval (z k₀) ≠ 0 := hpole k₀ hk₀_mem
    have hdiff_pos : 0 < ‖thieleConvergentEval x a j (z k₀) - g k₀‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      apply hk₀_ne
      rw [thielePolyQuot_def, thieleConvergentEval_def] at *
      simp [hden_k₀, heq]
    have hstar_pos : 0 < ‖thieleConvergentEval x a j (z k_star) - g k_star‖ :=
      lt_of_lt_of_le hdiff_pos (hk_max k₀ hk₀_mem)
    have hstar_ne : thieleConvergentEval x a j (z k_star) ≠ g k_star :=
      sub_ne_zero.mp (norm_pos_iff.mp hstar_pos)
    exact thielePolyQuot_ne_some_of_eval_ne x a j (z k_star) (g k_star)
      (hpole k_star hk_mem) hstar_ne

open Classical in
private def GreedyStepSpec {K : Type*} [NormedField K] {n : ℕ}
    (z g : Fin (n + 1) → K) (σ : Equiv.Perm (Fin (n + 1))) (a : ℕ → K) (j : ℕ) : Prop :=
  thielePolyQuot (finExtend (z ∘ σ)) a j (finExtend (z ∘ σ) (j + 1)) ≠
    some (finExtend (g ∘ σ) (j + 1)) ∧
  ((thieleDenPoly (finExtend (z ∘ σ)) a j).eval (finExtend (z ∘ σ) (j + 1)) = 0 ∨
    ((∀ k : Fin (n + 1), j + 1 ≤ k.1 →
      (thieleDenPoly (finExtend (z ∘ σ)) a j).eval (z (σ k)) ≠ 0) ∧
    ∀ k : Fin (n + 1), j + 1 ≤ k.1 →
      ‖thieleConvergentEval (finExtend (z ∘ σ)) a j (z (σ k)) - g (σ k)‖ ≤
        ‖thieleConvergentEval (finExtend (z ∘ σ)) a j (finExtend (z ∘ σ) (j + 1)) -
          finExtend (g ∘ σ) (j + 1)‖))

open Classical in
private theorem greedyStepSpec_congr_prefix {K : Type*} [NormedField K] {n : ℕ}
    {z g : Fin (n + 1) → K} (σ₁ σ₂ : Equiv.Perm (Fin (n + 1))) (a₁ a₂ : ℕ → K) (j : ℕ)
    (hpref_x : ∀ r ≤ j, finExtend (z ∘ σ₁) r = finExtend (z ∘ σ₂) r)
    (hpref_a : ∀ r ≤ j, a₁ r = a₂ r)
    (hnext_z : finExtend (z ∘ σ₁) (j + 1) = finExtend (z ∘ σ₂) (j + 1))
    (hnext_g : finExtend (g ∘ σ₁) (j + 1) = finExtend (g ∘ σ₂) (j + 1))
    (htail : ∃ τ : Equiv.Perm (Fin (n + 1)),
      σ₁ = σ₂ * τ ∧ ∀ t : Fin (n + 1), j + 1 ≤ (τ t).1 ↔ j + 1 ≤ t.1) :
    GreedyStepSpec z g σ₁ a₁ j ↔ GreedyStepSpec z g σ₂ a₂ j := by
  have hnum : thieleNumPoly (finExtend (z ∘ σ₁)) a₁ j =
      thieleNumPoly (finExtend (z ∘ σ₂)) a₂ j :=
    thieleNumPoly_congr_prefix _ _ _ _ j hpref_x hpref_a
  have hden : thieleDenPoly (finExtend (z ∘ σ₁)) a₁ j =
      thieleDenPoly (finExtend (z ∘ σ₂)) a₂ j :=
    thieleDenPoly_congr_prefix _ _ _ _ j hpref_x hpref_a
  have hquot : ∀ w : K,
      thielePolyQuot (finExtend (z ∘ σ₁)) a₁ j w =
        thielePolyQuot (finExtend (z ∘ σ₂)) a₂ j w := by
    intro w
    rw [thielePolyQuot_def, thielePolyQuot_def, hnum, hden]
  have heval : ∀ w : K,
      thieleConvergentEval (finExtend (z ∘ σ₁)) a₁ j w =
        thieleConvergentEval (finExtend (z ∘ σ₂)) a₂ j w := by
    intro w
    rw [thieleConvergentEval_def, thieleConvergentEval_def, hnum, hden]
  obtain ⟨τ, rfl, hτ⟩ := htail
  have htail_den :
      (∀ k : Fin (n + 1), j + 1 ≤ k.1 →
        (thieleDenPoly (finExtend (z ∘ σ₂)) a₂ j).eval (z ((σ₂ * τ) k)) ≠ 0) ↔
      (∀ k : Fin (n + 1), j + 1 ≤ k.1 →
        (thieleDenPoly (finExtend (z ∘ σ₂)) a₂ j).eval (z (σ₂ k)) ≠ 0) := by
    constructor
    · intro h k hk
      have h' := h (τ.symm k) ((hτ (τ.symm k)).mp (by simpa using hk))
      simpa using h'
    · intro h k hk
      exact h (τ k) ((hτ k).mpr hk)
  have htail_norm :
      (∀ k : Fin (n + 1), j + 1 ≤ k.1 →
        ‖thieleConvergentEval (finExtend (z ∘ σ₂)) a₂ j (z ((σ₂ * τ) k)) -
            g ((σ₂ * τ) k)‖ ≤
          ‖thieleConvergentEval (finExtend (z ∘ σ₂)) a₂ j (finExtend (z ∘ σ₂) (j + 1)) -
            finExtend (g ∘ σ₂) (j + 1)‖) ↔
      (∀ k : Fin (n + 1), j + 1 ≤ k.1 →
        ‖thieleConvergentEval (finExtend (z ∘ σ₂)) a₂ j (z (σ₂ k)) - g (σ₂ k)‖ ≤
          ‖thieleConvergentEval (finExtend (z ∘ σ₂)) a₂ j (finExtend (z ∘ σ₂) (j + 1)) -
            finExtend (g ∘ σ₂) (j + 1)‖) := by
    constructor
    · intro h k hk
      have h' := h (τ.symm k) ((hτ (τ.symm k)).mp (by simpa using hk))
      simpa using h'
    · intro h k hk
      exact h (τ k) ((hτ k).mpr hk)
  simp only [GreedyStepSpec, hquot, hden, heval, hnext_z, hnext_g, htail_den, htail_norm]

open Classical in
/-- Full greedy adaptive ordering (`\label{greedy}`, Remark 1, and Appendix A
`cfrac_interpolate`): for any distinct nodes $(z_k)_{0 \le k \le n}$ and values
$(g_k)_{0 \le k \le n}$ in a normed field $K$, there exist a permutation $\sigma \in S_{n+1}$, a
stopping step $m \le n$, and coefficients $a_0, \dots, a_m \in K$ such that:
1. $z_{\sigma(0)}$ minimizes $\|g_k\|$ across all $0 \le k \le n$ (Remark 1);
2. at every step $0 \le j < m$, $z_{\sigma(j+1)}$ is a greedy next node maximizing
   $\|C_j(z_{\sigma(k)}) - g_{\sigma(k)}\|$ among remaining nodes $k \ge j + 1$ (or hitting a
   pole $B_j(z_{\sigma(j+1)}) = 0$);
3. all diagonal inverse differences up to $m$ are finite, consecutive convergents up to $m$
   differ, $B_i(z_{\sigma(i)}) \neq 0$ for $i \le m$, and $C_m$ interpolates all $(z_k, g_k)$. -/
theorem exists_greedy_adaptive_ordering {K : Type*} [NormedField K] {n : ℕ}
    {z g : Fin (n + 1) → K} (hz : Function.Injective z) :
    ∃ (σ : Equiv.Perm (Fin (n + 1))) (m : ℕ) (a : ℕ → K),
      m ≤ n ∧
      (∀ k : Fin (n + 1), ‖g (σ 0)‖ ≤ ‖g k‖) ∧
      (∀ j < m,
        thielePolyQuot (finExtend (z ∘ σ)) a j (finExtend (z ∘ σ) (j + 1)) ≠
          some (finExtend (g ∘ σ) (j + 1)) ∧
        ((thieleDenPoly (finExtend (z ∘ σ)) a j).eval (finExtend (z ∘ σ) (j + 1)) = 0 ∨
          ((∀ k : Fin (n + 1), j + 1 ≤ k.1 →
            (thieleDenPoly (finExtend (z ∘ σ)) a j).eval (z (σ k)) ≠ 0) ∧
          ∀ k : Fin (n + 1), j + 1 ≤ k.1 →
            ‖thieleConvergentEval (finExtend (z ∘ σ)) a j (z (σ k)) - g (σ k)‖ ≤
              ‖thieleConvergentEval (finExtend (z ∘ σ)) a j (finExtend (z ∘ σ) (j + 1)) -
                finExtend (g ∘ σ) (j + 1)‖))) ∧
      (∀ i ≤ m, thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i)) ∧
      (∀ j < m, ∀ w : K, (∀ k ≤ j, w ≠ finExtend (z ∘ σ) k) →
        thielePolyQuot (finExtend (z ∘ σ)) a j w ≠
          thielePolyQuot (finExtend (z ∘ σ)) a (j + 1) w) ∧
      (∀ j < m,
        thieleRatFunc (finExtend (z ∘ σ)) a j ≠ thieleRatFunc (finExtend (z ∘ σ)) a (j + 1)) ∧
      (∀ j < m,
        thieleHomRatFunc (finExtend (z ∘ σ))
          (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) j ≠
        thieleHomRatFunc (finExtend (z ∘ σ))
          (thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ))) (j + 1)) ∧
      (∀ i ≤ m, (thieleDenPoly (finExtend (z ∘ σ)) a i).eval (finExtend (z ∘ σ) i) ≠ 0) ∧
      (∀ k : Fin (n + 1), thieleResidual (finExtend (z ∘ σ)) a m (z k) (g k) = 0) ∧
      (∀ k : Fin (n + 1), (thieleDenPoly (finExtend (z ∘ σ)) a m).eval (z k) ≠ 0 →
        thieleConvergentEval (finExtend (z ∘ σ)) a m (z k) = g k) := by
  obtain ⟨k₀, hk₀⟩ := exists_min_norm_initial_node g
  have hstep : ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : ℕ → K) (m : ℕ), m < n →
      (∃ k : Fin (n + 1), m + 1 ≤ k.1 ∧
        thielePolyQuot (finExtend (z ∘ σ)) a m (z (σ k)) ≠ some (g (σ k))) →
      ∃ k_star : Fin (n + 1), m + 1 ≤ k_star.1 ∧
        thielePolyQuot (finExtend (z ∘ σ)) a m (z (σ k_star)) ≠ some (g (σ k_star)) ∧
        ∀ (σ' : Equiv.Perm (Fin (n + 1))) (a' : ℕ → K),
          (∀ r ≤ m, finExtend (z ∘ σ') r = finExtend (z ∘ σ) r) →
          (∀ r ≤ m, a' r = a r) →
          finExtend (z ∘ σ') (m + 1) = z (σ k_star) →
          finExtend (g ∘ σ') (m + 1) = g (σ k_star) →
          (∃ τ : Equiv.Perm (Fin (n + 1)),
            σ' = σ * τ ∧ ∀ t : Fin (n + 1), m + 1 ≤ (τ t).1 ↔ m + 1 ≤ t.1) →
          GreedyStepSpec z g σ' a' m := by
    intro σ a m hm hex
    let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ m + 1 ≤ k.1)
    have hS : S.Nonempty := ⟨⟨m + 1, by omega⟩, by simp [S]⟩
    have hexS : ∃ k ∈ S, thielePolyQuot (finExtend (z ∘ σ)) a m (z (σ k)) ≠ some (g (σ k)) := by
      obtain ⟨k, hk, hne⟩ := hex
      exact ⟨k, by simp [S]; omega, hne⟩
    obtain ⟨k_star, hk_mem, hk_ne, hk_spec⟩ :=
      exists_greedy_next_node (finExtend (z ∘ σ)) a m (z ∘ σ) (g ∘ σ) S hS hexS
    have hk_ge : m + 1 ≤ k_star.1 := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k_star, hk_ge, hk_ne, fun σ' a' hpref_x hpref_a hnext_z hnext_g hτ ↦ ?_⟩
    have hnum : thieleNumPoly (finExtend (z ∘ σ')) a' m =
        thieleNumPoly (finExtend (z ∘ σ)) a m :=
      thieleNumPoly_congr_prefix _ _ _ _ m hpref_x hpref_a
    have hden : thieleDenPoly (finExtend (z ∘ σ')) a' m =
        thieleDenPoly (finExtend (z ∘ σ)) a m :=
      thieleDenPoly_congr_prefix _ _ _ _ m hpref_x hpref_a
    have hquot : ∀ w : K,
        thielePolyQuot (finExtend (z ∘ σ')) a' m w =
          thielePolyQuot (finExtend (z ∘ σ)) a m w := by
      intro w
      rw [thielePolyQuot_def, thielePolyQuot_def, hnum, hden]
    have heval : ∀ w : K,
        thieleConvergentEval (finExtend (z ∘ σ')) a' m w =
          thieleConvergentEval (finExtend (z ∘ σ)) a m w := by
      intro w
      rw [thieleConvergentEval_def, thieleConvergentEval_def, hnum, hden]
    refine ⟨?_, ?_⟩
    · rw [hquot, hnext_z, hnext_g]
      exact hk_ne
    · rcases hk_spec with hpole | ⟨hden_all, hnorm_all⟩
      · left
        rw [hden, hnext_z]
        exact hpole
      · right
        obtain ⟨τ, rfl, hτ_mem⟩ := hτ
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · rw [hden]
          exact hden_all (τ k) (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hτ_mem k).mpr hk)
        · rw [heval, heval, hnext_z, hnext_g]
          exact hnorm_all (τ k) (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hτ_mem k).mpr hk)
  have hchain := exists_adaptive_chain_general hz k₀ (GreedyStepSpec z g)
    (greedyStepSpec_congr_prefix (z := z) (g := g)) hstep n le_rfl
  rcases hchain with ⟨σ, m, a, hm, hσ0, hgreedy, hdiag, hres⟩ |
      ⟨σ, a, hσ0, hgreedy, hdiag, hres⟩
  · obtain ⟨_, _, hquot, hrat, hhom, hden_eval, hres_fin, heval_fin⟩ :=
      adaptive_ordering_finish hz hm hdiag (fun k ↦ by simpa using hres (σ.symm k))
    exact ⟨σ, m, a, hm, fun k ↦ by simpa [hσ0] using hk₀ k, hgreedy, hdiag, hquot, hrat, hhom,
      hden_eval, hres_fin, heval_fin⟩
  · obtain ⟨_, _, hquot, hrat, hhom, hden_eval, hres_fin, heval_fin⟩ :=
      adaptive_ordering_finish hz le_rfl hdiag
        (fun k ↦ by simpa using hres (σ.symm k) (Nat.lt_succ_iff.mp (σ.symm k).2))
    exact ⟨σ, n, a, le_rfl, fun k ↦ by simpa [hσ0] using hk₀ k, hgreedy, hdiag, hquot, hrat, hhom,
      hden_eval, hres_fin, heval_fin⟩

open Classical in
/-- Concrete non-degenerate real witness ($n = 2$, $K = \mathbb{R}$, $z = (0, 1, 2)$,
$g = (1, 0, 2)$) jointly inhabiting `exists_min_norm_initial_node`,
`min_norm_initial_node_eq_zero_of_exists_zero`, `exists_greedy_adaptive_ordering`, and showing
collinear breakdown (`thieleInvDiff_collinear_breakdown`) on $g_{\mathrm{lin}} = (1, 3, 5)$. -/
theorem greedy_adaptive_ordering_nonvacuous_witness :
    let z : Fin 3 → ℝ := ![0, 1, 2]
    let g : Fin 3 → ℝ := ![1, 0, 2]
    let gLin : Fin 3 → ℝ := ![1, 3, 5]
    Function.Injective z ∧
    (∃ k₀ : Fin 3, (∀ k : Fin 3, ‖g k₀‖ ≤ ‖g k‖) ∧ g k₀ = 0) ∧
    (∃ (σ : Equiv.Perm (Fin 3)) (m : ℕ) (a : ℕ → ℝ),
      m ≤ 2 ∧
      (∀ k : Fin 3, ‖g (σ 0)‖ ≤ ‖g k‖) ∧
      (∀ i ≤ m, thieleDiagInvDiff (finExtend (z ∘ σ)) (finExtend (g ∘ σ)) i = some (a i)) ∧
      (∀ k : Fin 3, thieleResidual (finExtend (z ∘ σ)) a m (z k) (g k) = 0)) ∧
    (thieleDiagInvDiff (finExtend z) (finExtend gLin) 1 = none ∨
      thieleDiagInvDiff (finExtend z) (finExtend gLin) 2 = none) := by
  intro z g gLin
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  obtain ⟨k₀, hk₀⟩ := exists_min_norm_initial_node g
  have hgk₀ : g k₀ = 0 :=
    min_norm_initial_node_eq_zero_of_exists_zero hk₀ ⟨1, by simp [g]⟩
  obtain ⟨σ, m, a, hm, hmin, _, hdiag, _, _, _, _, hres, _⟩ :=
    exists_greedy_adaptive_ordering (z := z) (g := g) hz
  have hcol :
      thieleDiagInvDiff (finExtend z) (finExtend gLin) 1 = none ∨
        thieleDiagInvDiff (finExtend z) (finExtend gLin) 2 = none :=
    thieleInvDiff_collinear_breakdown (finExtend z) (finExtend gLin) 2 1
      (by simp [z]) (by simp [z]) (by simp [z, gLin]) (by simp [z, gLin]; norm_num)
      (by simp [z, gLin]; norm_num)
  exact ⟨hz, ⟨k₀, hk₀, hgk₀⟩, ⟨σ, m, a, hm, hmin, hdiag, hres⟩, hcol⟩

end GreedyAndAdaptiveOrdering

section AppendixAlgorithm

variable {K : Type*} [Field K]

/-- Backward continued-fraction evaluation (`cfrac_eval`, Appendix A `\label{sec:maple}`):
evaluates the truncated Thiele continued fraction with coefficients $a_0, \dots, a_m$ and nodes
$z_0, \dots, z_{m-1}$ at $w \in K$ by backward substitution from $a_m$ down to $a_0$. -/
def cfracEval (a z : ℕ → K) : ℕ → K → K
  | 0, _ => a 0
  | m + 1, w => cfracEval (Function.update a m (a m + (w - z m) / a (m + 1))) z m w

@[simp]
theorem cfracEval_zero (a z : ℕ → K) (w : K) : cfracEval a z 0 w = a 0 := by
  simp [cfracEval]

theorem cfracEval_succ (a z : ℕ → K) (m : ℕ) (w : K) :
    cfracEval a z (m + 1) w =
      cfracEval (Function.update a m (a m + (w - z m) / a (m + 1))) z m w := by
  simp [cfracEval]

/-- Non-degeneracy predicate ensuring that every division performed during backward evaluation
`cfracEval a z m w` has a nonzero denominator. -/
def cfracEvalValid (a z : ℕ → K) : ℕ → K → Prop
  | 0, _ => True
  | m + 1, w =>
    a (m + 1) ≠ 0 ∧
      cfracEvalValid (Function.update a m (a m + (w - z m) / a (m + 1))) z m w

@[simp]
theorem cfracEvalValid_zero (a z : ℕ → K) (w : K) : cfracEvalValid a z 0 w ↔ True := by
  simp [cfracEvalValid]

theorem cfracEvalValid_succ (a z : ℕ → K) (m : ℕ) (w : K) :
    cfracEvalValid a z (m + 1) w ↔
      a (m + 1) ≠ 0 ∧
        cfracEvalValid (Function.update a m (a m + (w - z m) / a (m + 1))) z m w := by
  simp [cfracEvalValid]

/-- Tail-recursive accumulator loop implementing the `for i from N by -1 to 2` loop of `cfrac_eval`
in Appendix A. -/
def cfracEvalLoop (a z : ℕ → K) (w : K) : ℕ → K → K
  | 0, acc => a 0 + acc
  | k + 1, acc => cfracEvalLoop a z w k ((w - z k) / (a (k + 1) + acc))

@[simp]
theorem cfracEvalLoop_zero (a z : ℕ → K) (w acc : K) :
    cfracEvalLoop a z w 0 acc = a 0 + acc := by
  simp [cfracEvalLoop]

theorem cfracEvalLoop_succ (a z : ℕ → K) (w : K) (k : ℕ) (acc : K) :
    cfracEvalLoop a z w (k + 1) acc =
      cfracEvalLoop a z w k ((w - z k) / (a (k + 1) + acc)) := by
  simp [cfracEvalLoop]

private theorem cfracEval_congr (a₁ a₂ z : ℕ → K) (w : K) :
    ∀ m : ℕ, (∀ r ≤ m, a₁ r = a₂ r) → cfracEval a₁ z m w = cfracEval a₂ z m w
  | 0, ha => by
    simp [cfracEval, ha 0 le_rfl]
  | m + 1, ha => by
    rw [cfracEval_succ, cfracEval_succ]
    refine cfracEval_congr _ _ z w m fun r hr ↦ ?_
    by_cases hrm : r = m
    · subst hrm
      simp [ha r (by omega), ha (r + 1) le_rfl]
    · simp [hrm, ha r (by omega)]

theorem cfracEvalLoop_eq_cfracEval_update (a z : ℕ → K) (w : K) :
    ∀ k : ℕ, ∀ acc : K,
      cfracEvalLoop a z w k acc = cfracEval (Function.update a k (a k + acc)) z k w
  | 0, acc => by
    simp [cfracEvalLoop, cfracEval]
  | k + 1, acc => by
    rw [cfracEvalLoop_succ, cfracEvalLoop_eq_cfracEval_update a z w k, cfracEval_succ]
    refine cfracEval_congr _ _ z w k fun r hr ↦ ?_
    by_cases hrk : r = k
    · subst hrk
      simp
    · simp [hrk, show r ≠ k + 1 by omega]

theorem cfracEvalLoop_eq_cfracEval (a z : ℕ → K) (w : K) (m : ℕ) :
    cfracEvalLoop a z w m 0 = cfracEval a z m w := by
  rw [cfracEvalLoop_eq_cfracEval_update]
  simp

private theorem thieleNumPoly_denPoly_update_last (a z : ℕ → K) (w c : K) :
    ∀ m : ℕ,
      let a' := Function.update a m (a m + c)
      (thieleNumPoly z a' m).eval w =
        (thieleNumPoly z a m).eval w + c * (thieleExtNumPoly z a (m + 1)).eval w ∧
      (thieleDenPoly z a' m).eval w =
        (thieleDenPoly z a m).eval w + c * (thieleExtDenPoly z a (m + 1)).eval w
  | 0 => by
    simp [add_comm]
  | m + 1 => by
    dsimp only
    set a' := Function.update a (m + 1) (a (m + 1) + c)
    have hnum_prev : thieleExtNumPoly z a' (m + 2) = thieleExtNumPoly z a (m + 2) :=
      thieleExtNumPoly_congr_prefix z z a' a (m + 2) (fun _ _ ↦ rfl)
        (fun r hr ↦ Function.update_of_ne (by omega : r ≠ m + 1) (a (m + 1) + c) a)
    have hnum_prev2 : thieleExtNumPoly z a' (m + 1) = thieleExtNumPoly z a (m + 1) :=
      thieleExtNumPoly_congr_prefix z z a' a (m + 1) (fun _ _ ↦ rfl)
        (fun r hr ↦ Function.update_of_ne (by omega : r ≠ m + 1) (a (m + 1) + c) a)
    have hden_prev : thieleExtDenPoly z a' (m + 2) = thieleExtDenPoly z a (m + 2) :=
      thieleExtDenPoly_congr_prefix z z a' a (m + 2) (fun _ _ ↦ rfl)
        (fun r hr ↦ Function.update_of_ne (by omega : r ≠ m + 1) (a (m + 1) + c) a)
    have hden_prev2 : thieleExtDenPoly z a' (m + 1) = thieleExtDenPoly z a (m + 1) :=
      thieleExtDenPoly_congr_prefix z z a' a (m + 1) (fun _ _ ↦ rfl)
        (fun r hr ↦ Function.update_of_ne (by omega : r ≠ m + 1) (a (m + 1) + c) a)
    rw [thieleNumPoly_succ, thieleNumPoly_succ, thieleDenPoly_succ, thieleDenPoly_succ,
      hnum_prev, hnum_prev2, hden_prev, hden_prev2]
    simp only [a', Function.update_self, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    constructor <;> ring

/-- Equivalence between backward continued-fraction evaluation `cfracEval` (Appendix A
`\label{sec:maple}`) and the Wallis polynomial quotient `thieleConvergentEval`. -/
theorem cfracEval_eq_thieleConvergentEval (a z : ℕ → K) :
    ∀ m : ℕ, ∀ w : K,
      cfracEvalValid a z m w →
      (thieleDenPoly z a m).eval w ≠ 0 ∧
        cfracEval a z m w = thieleConvergentEval z a m w
  | 0, w, _ => by
    simp [cfracEval, thieleConvergentEval_def]
  | m + 1, w, hval => by
    rw [cfracEvalValid_succ] at hval
    obtain ⟨ha_ne, hval'⟩ := hval
    set a' := Function.update a m (a m + (w - z m) / a (m + 1))
    obtain ⟨hden', heval'⟩ := cfracEval_eq_thieleConvergentEval a' z m w hval'
    obtain ⟨hnum_upd, hden_upd⟩ :=
      thieleNumPoly_denPoly_update_last a z w ((w - z m) / a (m + 1)) m
    have hnum_rel : (thieleNumPoly z a (m + 1)).eval w =
        a (m + 1) * (thieleNumPoly z a' m).eval w := by
      rw [thieleNumPoly_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hupd : (thieleNumPoly z a' m).eval w =
          (thieleNumPoly z a m).eval w +
            ((w - z m) / a (m + 1)) * (thieleExtNumPoly z a (m + 1)).eval w := hnum_upd
      rw [hupd, ← thieleNumPoly_def]
      field_simp [ha_ne]
    have hden_rel : (thieleDenPoly z a (m + 1)).eval w =
        a (m + 1) * (thieleDenPoly z a' m).eval w := by
      rw [thieleDenPoly_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hupd : (thieleDenPoly z a' m).eval w =
          (thieleDenPoly z a m).eval w +
            ((w - z m) / a (m + 1)) * (thieleExtDenPoly z a (m + 1)).eval w := hden_upd
      rw [hupd, ← thieleDenPoly_def]
      field_simp [ha_ne]
    have hden_m1 : (thieleDenPoly z a (m + 1)).eval w ≠ 0 := by
      rw [hden_rel]
      exact mul_ne_zero ha_ne hden'
    refine ⟨hden_m1, ?_⟩
    rw [cfracEval_succ, heval', thieleConvergentEval_def, thieleConvergentEval_def,
      hnum_rel, hden_rel]
    exact (mul_div_mul_left _ _ ha_ne).symm

/-- Equivalence between the tail-recursive Maple loop `cfracEvalLoop` (Appendix A
`\label{sec:maple}`) and the Wallis polynomial quotient `thieleConvergentEval`. -/
theorem cfracEvalLoop_eq_thieleConvergentEval (a z : ℕ → K) (m : ℕ) (w : K)
    (hval : cfracEvalValid a z m w) :
    cfracEvalLoop a z w m 0 = thieleConvergentEval z a m w := by
  rw [cfracEvalLoop_eq_cfracEval]
  exact (cfracEval_eq_thieleConvergentEval a z m w hval).2

/-- Concrete non-vacuous rational witness for `cfracEval`, `cfracEvalValid`, `cfracEvalLoop`,
and `thieleConvergentEval` on three points $x = (0, 1, 2)$, $a = (0, 1, -2)$, $w = 4$, giving
$C_2(4) = -8$. -/
theorem cfracEval_nonvacuous_witness :
    let x : ℕ → ℚ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 2
    let a : ℕ → ℚ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else -2
    cfracEvalValid a x 2 4 ∧
      (thieleDenPoly x a 2).eval 4 ≠ 0 ∧
      cfracEvalLoop a x 4 2 0 = -8 ∧
      cfracEval a x 2 4 = thieleConvergentEval x a 2 4 := by
  intro x a
  have ha2 : a 2 = -2 := by simp [a]
  have hx1 : x 1 = 1 := by simp [x]
  have ha1 : a 1 = 1 := by simp [a]
  have hx0 : x 0 = 0 := by simp [x]
  have ha0 : a 0 = 0 := by simp [a]
  have hval : cfracEvalValid a x 2 4 := by
    rw [cfracEvalValid_succ, cfracEvalValid_succ, cfracEvalValid_zero]
    refine ⟨by rw [ha2]; norm_num, ?_, trivial⟩
    simp [ha1, hx1, ha2]
    norm_num
  obtain ⟨hden, heq⟩ := cfracEval_eq_thieleConvergentEval a x 2 4 hval
  have hloop : cfracEvalLoop a x 4 2 0 = -8 := by
    rw [cfracEvalLoop_succ, cfracEvalLoop_succ, cfracEvalLoop_zero]
    simp [ha0, hx0, ha1, hx1, ha2]
    norm_num
  exact ⟨hval, hden, hloop, heq⟩

end AppendixAlgorithm

end Papers.arxiv_2303_10957
