module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Constants
public import Papers.arxiv_2312_15774.LastSpinCavity

import Mathlib.Tactic

/-!
# Cavity Induction and Peeling Off `T_{k, l}` Factors

This module formalizes Section 4.1 (`\label{ssec:induct-Tkl}`) and Appendix A.1
(`\label{derivative T_kl}`) of Sheng–Wu (`arXiv:2312.15774v2`), proving that the off-diagonal
Talagrand basis components $T_{k, l}$ ($k < l$) decouple asymptotically from all remaining basis
factors as independent centered Gaussian random variables with variance $A_2^2 = A / (N M_3)$.

## Main declarations

- **Fresh-replica allocation and $T_{k, l}$ derivative/pair correlation**: `freshEmb`, `freshR1`,
  `freshR2`, `lem_derivative_Tkl_eq`, `lem_derivative_Tkl`, `nu0_basisLastSpinFactor_tkl_mul`,
  `tkl_one_step_recursion`.
- **Basis monomial and list/multiplicity bridges**: `basisProdEval`, `basisProdEval_def`,
  `basisFactorList`, `length_basisFactorList`, `count_basisFactorList`,
  `prod_list_get_eq_prod_count`, `prod_basisIdx_split`, `basisProdEval_nonTkl`,
  `isOrderNO_nuDisorderReplica_prod_list`, `isOrderNO_nuDisorderReplica_abs_prod`,
  `isOrderNO_stdGaussianMoment_scaledVarA2`.
- **General $T_{k, l}$ peel-off theorem**: `peel_one_tkl_pair`, `thm_general_T12`,
  `thm_general_T12_list`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 4.1 (`\label{ssec:induct-Tkl}`, `\label{thm: general T12}`,
    `\label{eq: constant T12}`, `\label{eq: recursive T12}`, lines 1331–1384):
    `nu0_basisLastSpinFactor_tkl_mul`, `tkl_one_step_recursion`, `thm_general_T12`,
    `thm_general_T12_list`.
  - Appendix A.1 (`\label{derivative T_kl}`, lines 1353–1356, 2275–2292):
    `lem_derivative_Tkl_eq`, `lem_derivative_Tkl`.

## Formalization notes

None.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Symmetric `tkl` Last-Spin Evaluations and `varA2` Nonnegativity -/

private lemma varA2_nonneg' (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 ≤ varA2 S β D h := by
  have hden : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
    rw [constM3_def, ← constA_eq_constF_sub_constG]
  rw [varA2_def, hden]
  exact div_nonneg (constA_nonneg S β D h) (constM3_pos S D h hβ0 hβ).le

private noncomputable def tklSpinExpr {S m : ℕ} (a₁ a₂ b₁ b₂ : Fin m)
    (s : Fin m → Spin S) : ℝ :=
  (Spin.toReal (s a₁) - Spin.toReal (s b₁)) * (Spin.toReal (s a₂) - Spin.toReal (s b₂))

private lemma tklSpinExpr_swap_left {S m : ℕ} {a₁ a₂ b₁ b₂ : Fin m}
    (ha₁₂ : a₁ ≠ a₂) (ha₂b₁ : a₂ ≠ b₁) (hb₁₂ : b₁ ≠ b₂) (ha₁b₂ : a₁ ≠ b₂)
    (s : Fin m → Spin S) :
    tklSpinExpr a₁ a₂ b₁ b₂ (s ∘ Equiv.swap a₁ b₁) = -tklSpinExpr a₁ a₂ b₁ b₂ s := by
  have heq : Equiv.swap a₁ b₁ a₂ = a₂ := Equiv.swap_apply_of_ne_of_ne ha₁₂.symm ha₂b₁
  have heq2 : Equiv.swap a₁ b₁ b₂ = b₂ := Equiv.swap_apply_of_ne_of_ne ha₁b₂.symm hb₁₂.symm
  simp only [tklSpinExpr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    heq, heq2]
  ring

private lemma tklSpinExpr_swap_right {S m : ℕ} {a₁ a₂ b₁ b₂ : Fin m}
    (ha₁₂ : a₁ ≠ a₂) (ha₁b₂ : a₁ ≠ b₂) (ha₂b₁ : a₂ ≠ b₁) (hb₁₂ : b₁ ≠ b₂)
    (s : Fin m → Spin S) :
    tklSpinExpr a₁ a₂ b₁ b₂ (s ∘ Equiv.swap a₂ b₂) = -tklSpinExpr a₁ a₂ b₁ b₂ s := by
  have heq : Equiv.swap a₂ b₂ a₁ = a₁ := Equiv.swap_apply_of_ne_of_ne ha₁₂ ha₁b₂
  have heq2 : Equiv.swap a₂ b₂ b₁ = b₁ := Equiv.swap_apply_of_ne_of_ne ha₂b₁.symm hb₁₂
  simp only [tklSpinExpr, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    heq, heq2]
  ring

private lemma nu0Fixed_eq_zero_of_neg_comp {S m : ℕ} (β D h : ℝ)
    (e : Fin m ≃ Fin m) (F : (Fin m → Spin S) → ℝ)
    (hF : ∀ s, F (s ∘ e) = -F s) :
    nu0Fixed (S := S) β D h F = 0 := by
  have h1 := nu0Single_comp_equiv (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) e F
  have h2 : (fun s : Fin m → Spin S ↦ F (s ∘ e)) = fun s ↦ -F s := funext hF
  rw [h2, nu0Single_neg] at h1
  change -nu0Fixed (S := S) β D h F = nu0Fixed (S := S) β D h F at h1
  linarith

private lemma nu0Fixed_swap_neg {S m : ℕ} (β D h : ℝ) (e : Fin m ≃ Fin m)
    (G H₁ H₂ : (Fin m → Spin S) → ℝ)
    (hG : ∀ s, G (s ∘ e) = -G s) (hH : ∀ s, H₁ (s ∘ e) = H₂ s) :
    nu0Fixed (S := S) β D h (fun s ↦ G s * H₁ s) =
      -nu0Fixed (S := S) β D h (fun s ↦ G s * H₂ s) := by
  have hsw := nu0Single_comp_equiv (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
    e (fun s ↦ G s * H₁ s)
  have hfun : (fun s : Fin m → Spin S ↦ G (s ∘ e) * H₁ (s ∘ e)) = fun s ↦ -(G s * H₂ s) := by
    ext s; rw [hG, hH]; ring
  rw [hfun, nu0Single_neg] at hsw
  exact hsw.symm

private lemma nu0Fixed_tklSpinExpr_mul_const {S m : ℕ} (β D h : ℝ)
    {a₁ a₂ b₁ b₂ : Fin m}
    (ha₁₂ : a₁ ≠ a₂) (ha₁b₂ : a₁ ≠ b₂) (ha₂b₁ : a₂ ≠ b₁) (hb₁₂ : b₁ ≠ b₂) (c : ℝ) :
    nu0Fixed (S := S) β D h (fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s * c) = 0 := by
  refine nu0Fixed_eq_zero_of_neg_comp β D h (Equiv.swap a₁ b₁) _ fun s ↦ ?_
  rw [tklSpinExpr_swap_left ha₁₂ ha₂b₁ hb₁₂ ha₁b₂]; ring

private lemma nu0Fixed_tklSpinExpr_a1_a2 {S m : ℕ} (β D h : ℝ)
    {a₁ a₂ b₁ b₂ : Fin m}
    (ha₁₂ : a₁ ≠ a₂) (ha₁b₁ : a₁ ≠ b₁) (ha₁b₂ : a₁ ≠ b₂)
    (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) (hb₁₂ : b₁ ≠ b₂) :
    nu0Fixed (S := S) β D h
        (fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s a₁) * Spin.toReal (s a₂))) =
      constA S β D h := by
  let emb : Fin 4 ↪ Fin m :=
    ⟨![a₁, a₂, b₁, b₂], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd hij ha₁₂
        | exact absurd hij ha₁₂.symm
        | exact absurd hij ha₁b₁
        | exact absurd hij ha₁b₁.symm
        | exact absurd hij ha₁b₂
        | exact absurd hij ha₁b₂.symm
        | exact absurd hij ha₂b₁
        | exact absurd hij ha₂b₁.symm
        | exact absurd hij ha₂b₂
        | exact absurd hij ha₂b₂.symm
        | exact absurd hij hb₁₂
        | exact absurd hij hb₁₂.symm⟩
  have hrew := nu0Single_reindex (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) emb
    (fun s : Fin 4 → Spin S ↦ (Spin.toReal (s 0) - Spin.toReal (s 2)) *
      (Spin.toReal (s 1) - Spin.toReal (s 3)) * (Spin.toReal (s 0) * Spin.toReal (s 1)))
  have hfun : (fun s : Fin m → Spin S ↦
      (Spin.toReal ((s ∘ emb) 0) - Spin.toReal ((s ∘ emb) 2)) *
        (Spin.toReal ((s ∘ emb) 1) - Spin.toReal ((s ∘ emb) 3)) *
        (Spin.toReal ((s ∘ emb) 0) * Spin.toReal ((s ∘ emb) 1))) =
      fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s a₁) * Spin.toReal (s a₂)) := by
    ext s; rfl
  rw [hfun] at hrew
  rw [nu0Fixed_def, hrew, ← nu0Fixed_def, constA_def]

private lemma nu0Fixed_tklSpinExpr_mul_spinProd {S m : ℕ} (β D h : ℝ)
    {a₁ a₂ b₁ b₂ : Fin m}
    (ha₁₂ : a₁ ≠ a₂) (ha₁b₁ : a₁ ≠ b₁) (ha₁b₂ : a₁ ≠ b₂)
    (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (x y : Fin m) :
    nu0Fixed (S := S) β D h
        (fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s x) * Spin.toReal (s y))) =
      (if x = a₁ ∧ y = a₂ then constA S β D h else 0) +
      (if x = b₁ ∧ y = b₂ then constA S β D h else 0) +
      (if x = a₂ ∧ y = a₁ then constA S β D h else 0) +
      (if x = b₂ ∧ y = b₁ then constA S β D h else 0) -
      (if x = a₁ ∧ y = b₂ then constA S β D h else 0) -
      (if x = b₁ ∧ y = a₂ then constA S β D h else 0) -
      (if x = a₂ ∧ y = b₁ then constA S β D h else 0) -
      (if x = b₂ ∧ y = a₁ then constA S β D h else 0) := by
  have haa : nu0Fixed (S := S) β D h (fun s ↦
      tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s a₁) * Spin.toReal (s a₂))) = constA S β D h :=
    nu0Fixed_tklSpinExpr_a1_a2 β D h ha₁₂ ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ hb₁₂
  have hba : nu0Fixed (S := S) β D h (fun s ↦
      tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s b₁) * Spin.toReal (s a₂))) = -constA S β D h := by
    rw [nu0Fixed_swap_neg β D h (Equiv.swap a₁ b₁) (tklSpinExpr a₁ a₂ b₁ b₂)
        (fun s ↦ Spin.toReal (s b₁) * Spin.toReal (s a₂))
        (fun s ↦ Spin.toReal (s a₁) * Spin.toReal (s a₂))
        (tklSpinExpr_swap_left ha₁₂ ha₂b₁ hb₁₂ ha₁b₂)
        (fun s ↦ by simp [Equiv.swap_apply_of_ne_of_ne ha₁₂.symm ha₂b₁]), haa]
  have hab : nu0Fixed (S := S) β D h (fun s ↦
      tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s a₁) * Spin.toReal (s b₂))) = -constA S β D h := by
    rw [nu0Fixed_swap_neg β D h (Equiv.swap a₂ b₂) (tklSpinExpr a₁ a₂ b₁ b₂)
        (fun s ↦ Spin.toReal (s a₁) * Spin.toReal (s b₂))
        (fun s ↦ Spin.toReal (s a₁) * Spin.toReal (s a₂))
        (tklSpinExpr_swap_right ha₁₂ ha₁b₂ ha₂b₁ hb₁₂)
        (fun s ↦ by simp [Equiv.swap_apply_of_ne_of_ne ha₁₂ ha₁b₂]), haa]
  have hbb : nu0Fixed (S := S) β D h (fun s ↦
      tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s b₁) * Spin.toReal (s b₂))) = constA S β D h := by
    rw [nu0Fixed_swap_neg β D h (Equiv.swap a₁ b₁) (tklSpinExpr a₁ a₂ b₁ b₂)
        (fun s ↦ Spin.toReal (s b₁) * Spin.toReal (s b₂))
        (fun s ↦ Spin.toReal (s a₁) * Spin.toReal (s b₂))
        (tklSpinExpr_swap_left ha₁₂ ha₂b₁ hb₁₂ ha₁b₂)
        (fun s ↦ by simp [Equiv.swap_apply_of_ne_of_ne ha₁b₂.symm hb₁₂.symm]), hab, neg_neg]
  have hcomm : ∀ u v : Fin m,
      nu0Fixed (S := S) β D h (fun s ↦
        tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s u) * Spin.toReal (s v))) =
      nu0Fixed (S := S) β D h (fun s ↦
        tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s v) * Spin.toReal (s u))) := fun u v ↦ by
    congr 1; ext s; ring
  by_cases h1 : x ≠ a₁ ∧ x ≠ b₁ ∧ y ≠ a₁ ∧ y ≠ b₁
  · have hzero : nu0Fixed (S := S) β D h
        (fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s x) * Spin.toReal (s y))) = 0 := by
      refine nu0Fixed_eq_zero_of_neg_comp β D h (Equiv.swap a₁ b₁) _ fun s ↦ ?_
      rw [tklSpinExpr_swap_left ha₁₂ ha₂b₁ hb₁₂ ha₁b₂]
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1.1 h1.2.1,
        Equiv.swap_apply_of_ne_of_ne h1.2.2.1 h1.2.2.2]; ring
    rw [hzero]
    simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, false_and, and_false, ↓reduceIte]; ring
  · by_cases h2 : x ≠ a₂ ∧ x ≠ b₂ ∧ y ≠ a₂ ∧ y ≠ b₂
    · have hzero : nu0Fixed (S := S) β D h
          (fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s * (Spin.toReal (s x) * Spin.toReal (s y))) = 0 := by
        refine nu0Fixed_eq_zero_of_neg_comp β D h (Equiv.swap a₂ b₂) _ fun s ↦ ?_
        rw [tklSpinExpr_swap_right ha₁₂ ha₁b₂ ha₂b₁ hb₁₂]
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h2.1 h2.2.1,
          Equiv.swap_apply_of_ne_of_ne h2.2.2.1 h2.2.2.2]; ring
      rw [hzero]
      simp only [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, false_and, and_false, ↓reduceIte]; ring
    · have h₁₂ := ha₁₂.symm; have h₁b₁ := ha₁b₁.symm; have h₁b₂ := ha₁b₂.symm
      have h₂b₁ := ha₂b₁.symm; have h₂b₂ := ha₂b₂.symm; have hb₁₂' := hb₁₂.symm
      rcases not_and_or.mp h1 with hxa1 | hxb1_or
      · have hx : x = a₁ := not_ne_iff.mp hxa1; subst hx
        rcases not_and_or.mp h2 with hna2 | hnb2_or
        · exact absurd ha₁₂ hna2
        · rcases not_and_or.mp hnb2_or with hnb2 | hya2_or
          · exact absurd ha₁b₂ hnb2
          · rcases not_and_or.mp hya2_or with hya2 | hyb2
            · have hy : y = a₂ := not_ne_iff.mp hya2; subst hy
              rw [haa]; simp_all
            · have hy : y = b₂ := not_ne_iff.mp hyb2; subst hy
              rw [hab]; simp_all
      · rcases not_and_or.mp hxb1_or with hxb1 | hya1_or
        · have hx : x = b₁ := not_ne_iff.mp hxb1; subst hx
          rcases not_and_or.mp h2 with hna2 | hnb2_or
          · exact absurd ha₂b₁.symm hna2
          · rcases not_and_or.mp hnb2_or with hnb2 | hya2_or
            · exact absurd hb₁₂ hnb2
            · rcases not_and_or.mp hya2_or with hya2 | hyb2
              · have hy : y = a₂ := not_ne_iff.mp hya2; subst hy
                rw [hba]; simp_all
              · have hy : y = b₂ := not_ne_iff.mp hyb2; subst hy
                rw [hbb]; simp_all
        · rcases not_and_or.mp hya1_or with hya1 | hyb1
          · have hy : y = a₁ := not_ne_iff.mp hya1; subst hy
            rcases not_and_or.mp h2 with hxa2 | hxb2_or
            · have hx : x = a₂ := not_ne_iff.mp hxa2; subst hx
              rw [hcomm, haa]; simp_all
            · rcases not_and_or.mp hxb2_or with hxb2 | hya2_or
              · have hx : x = b₂ := not_ne_iff.mp hxb2; subst hx
                rw [hcomm, hab]; simp_all
              · rcases not_and_or.mp hya2_or with hna2 | hnb2
                · exact absurd ha₁₂ hna2
                · exact absurd ha₁b₂ hnb2
          · have hy : y = b₁ := not_ne_iff.mp hyb1; subst hy
            rcases not_and_or.mp h2 with hxa2 | hxb2_or
            · have hx : x = a₂ := not_ne_iff.mp hxa2; subst hx
              rw [hcomm, hba]; simp_all
            · rcases not_and_or.mp hxb2_or with hxb2 | hya2_or
              · have hx : x = b₂ := not_ne_iff.mp hxb2; subst hx
                rw [hcomm, hbb]; simp_all
              · rcases not_and_or.mp hya2_or with hna2 | hnb2
                · exact absurd ha₂b₁.symm hna2
                · exact absurd hb₁₂ hnb2

/-! ### 2. Derivative Identity for `T_{k, l}` (`\label{derivative T_kl}`) -/

private lemma sum_double_ca_ite {M : ℕ} (x₀ y₀ : Fin M) (c : ℝ)
    (F : Fin (2 * M) → Fin (2 * M) → ℝ) :
    (∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
      replicaSign M a b *
        ((if (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) a)) =
                Fin.castLEEmb (by omega : M ≤ 4 * M) x₀ ∧
              (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) b)) =
                Fin.castLEEmb (by omega : M ≤ 4 * M) y₀
          then c else 0) * F a b)) =
      c * F ⟨x₀.1, by omega⟩ ⟨y₀.1, by omega⟩ := by
  have hz : ∀ z : Fin M, z.1 < 2 * M := fun z ↦ by have := z.isLt; omega
  have hiff : ∀ (a : Fin (2 * M)) (z : Fin M),
      (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) a) =
        Fin.castLEEmb (by omega : M ≤ 4 * M) z) ↔ a = ⟨z.1, hz z⟩ := fun a z ↦ by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.coe_castLEEmb, Fin.val_castLE] at hv
      exact Fin.ext hv
    · intro h; subst h; ext; simp
  have hsgn : replicaSign M ⟨x₀.1, hz x₀⟩ ⟨y₀.1, hz y₀⟩ = 1 := by
    simp [replicaSign_def, x₀.isLt, y₀.isLt]
  have hinner : ∀ a : Fin (2 * M),
      (∑ b : Fin (2 * M),
        replicaSign M a b *
          ((if (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) a)) =
                  Fin.castLEEmb (by omega : M ≤ 4 * M) x₀ ∧
                (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) b)) =
                  Fin.castLEEmb (by omega : M ≤ 4 * M) y₀
            then c else 0) * F a b)) =
        if a = ⟨x₀.1, hz x₀⟩ then c * F ⟨x₀.1, hz x₀⟩ ⟨y₀.1, hz y₀⟩ else 0 := fun a ↦ by
    by_cases ha : a = ⟨x₀.1, hz x₀⟩
    · subst ha
      simp only [hiff _ x₀, hiff _ y₀, true_and, ite_true]
      rw [Finset.sum_eq_single ⟨y₀.1, hz y₀⟩]
      · simp [hsgn]
      · intro b _ hb
        simp [hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hiff _ x₀, ha, false_and, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Embedding of the `n` original replicas into the `n + 2 * L` cavity-expanded space. -/
@[expose] def freshEmb (n L : ℕ) : Fin n ↪ Fin (n + 2 * L) :=
  Fin.castAddEmb (2 * L)

/-- First fresh replica index assigned to factor `v : Fin L` in `Fin (n + 2 * L)`. -/
@[expose] def freshR1 (n L : ℕ) (v : Fin L) : Fin (n + 2 * L) :=
  ⟨n + 2 * v.1, by omega⟩

/-- Second fresh replica index assigned to factor `v : Fin L` in `Fin (n + 2 * L)`. -/
@[expose] def freshR2 (n L : ℕ) (v : Fin L) : Fin (n + 2 * L) :=
  ⟨n + 2 * v.1 + 1, by omega⟩

private lemma freshR_ne {n L : ℕ} (v : Fin L) : freshR1 n L v ≠ freshR2 n L v := fun h ↦ by
  have := congrArg Fin.val h; dsimp only [freshR1, freshR2] at this; omega

private lemma freshR1_not_range {n L : ℕ} (v : Fin L) :
    freshR1 n L v ∉ Set.range (freshEmb n L) := fun ⟨k, hk⟩ ↦ by
  have := congrArg Fin.val hk; dsimp [freshEmb, freshR1] at this; have := k.isLt; omega

private lemma freshR2_not_range {n L : ℕ} (v : Fin L) :
    freshR2 n L v ∉ Set.range (freshEmb n L) := fun ⟨k, hk⟩ ↦ by
  have := congrArg Fin.val hk; dsimp [freshEmb, freshR2] at this; have := k.isLt; omega

/-- Exact $4M$-replica evaluation of the decoupled derivative
$\nu'_0(\epsilon(v_0) \prod_{v \in s \setminus \{v_0\}} U^-_v) =
\beta^2 A \cdot \nu_0(\prod_{v \in s} U^-_v)$ when $v_0 \in s$ has type $T_{k, l}$. -/
theorem lem_derivative_Tkl_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s)
    {pair₀ : {p : Fin n × Fin n // p.1 < p.2}}
    (hv₀_eq : factors.get v₀ = .tkl pair₀) :
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
            (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
          ∏ v ∈ s.erase v₀,
            basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
              (freshR1 n factors.length v) (freshR2 n factors.length v) σ) =
      β ^ 2 * constA S β D h *
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          ∏ v ∈ s,
            basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
              (freshR1 n factors.length v) (freshR2 n factors.length v) σ) := by
  dsimp only
  let L := factors.length
  let M := n + 2 * L
  let e : Fin n ↪ Fin M := freshEmb n L
  let r₁ : Fin L → Fin M := freshR1 n L
  let r₂ : Fin L → Fin M := freshR2 n L
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let a₁ : Fin M := e pair₀.1.1
  let a₂ : Fin M := e pair₀.1.2
  let b₁ : Fin M := r₁ v₀
  let b₂ : Fin M := r₂ v₀
  have ha₁_lt : a₁.1 < n := by dsimp only [a₁, e, freshEmb]; exact pair₀.1.1.isLt
  have ha₂_lt : a₂.1 < n := by dsimp only [a₂, e, freshEmb]; exact pair₀.1.2.isLt
  have hb₁_val : b₁.1 = n + 2 * v₀.1 := rfl
  have hb₂_val : b₂.1 = n + 2 * v₀.1 + 1 := rfl
  have ha₁₂ : a₁ ≠ a₂ := e.injective.ne pair₀.2.ne
  have ha₁b₁ : a₁ ≠ b₁ := Fin.ne_of_val_ne (by omega)
  have ha₁b₂ : a₁ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have ha₂b₁ : a₂ ≠ b₁ := Fin.ne_of_val_ne (by omega)
  have ha₂b₂ : a₂ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have hb₁₂ : b₁ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  let e4 : Fin M ↪ Fin (4 * M) := Fin.castLEEmb (by omega : M ≤ 4 * M)
  have he4_inj := e4.injective
  let G₀ : (Fin M → Config N S) → ℝ := fun σ ↦
    ∏ v ∈ s.erase v₀, basisOverlapFactorMinus hN p q e (factors.get v) (r₁ v) (r₂ v) σ
  have hG₀_init : ∀ σ τ : Fin M → Config N S,
      (∀ r : Fin M, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G₀ σ = G₀ τ :=
    fun σ τ hinit ↦ Finset.prod_congr rfl fun v _ ↦
      basisOverlapFactorMinus_eq_of_eq_init hN p q e (factors.get v) (r₁ v) (r₂ v) hinit
  have hterm : ∀ x y : Fin (4 * M),
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
            (basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) (σ ∘ e4) *
              G₀ (σ ∘ e4))) =
        ((if x = e4 a₁ ∧ y = e4 a₂ then constA S β D h else 0) +
          (if x = e4 b₁ ∧ y = e4 b₂ then constA S β D h else 0) +
          (if x = e4 a₂ ∧ y = e4 a₁ then constA S β D h else 0) +
          (if x = e4 b₂ ∧ y = e4 b₁ then constA S β D h else 0) -
          (if x = e4 a₁ ∧ y = e4 b₂ then constA S β D h else 0) -
          (if x = e4 b₁ ∧ y = e4 a₂ then constA S β D h else 0) -
          (if x = e4 a₂ ∧ y = e4 b₁ then constA S β D h else 0) -
          (if x = e4 b₂ ∧ y = e4 a₁ then constA S β D h else 0)) *
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          (overlapMinus hN x y σ - targetOverlap S β D h x y) * G₀ (σ ∘ e4)) := by
    intro x y
    let Fxy : (Fin (4 * M) → Spin S) → ℝ := fun τ ↦
      tklSpinExpr (e4 a₁) (e4 a₂) (e4 b₁) (e4 b₂) τ * (Spin.toReal (τ x) * Spin.toReal (τ y))
    let Gxy : (Fin (4 * M) → Config N S) → ℝ := fun σ ↦
      (overlapMinus hN x y σ - targetOverlap S β D h x y) * G₀ (σ ∘ e4)
    have hGxy : ∀ σ τ : Fin (4 * M) → Config N S,
        (∀ r : Fin (4 * M), ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → Gxy σ = Gxy τ :=
      fun σ τ hinit ↦ by
        dsimp only [Gxy]
        rw [overlapMinus_eq_of_eq_init hN x y hinit,
          hG₀_init (σ ∘ e4) (τ ∘ e4) fun r i hi ↦ hinit (e4 r) i hi]
    have hfun : (fun σ : Fin (4 * M) → Config N S ↦
        lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
          (basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) (σ ∘ e4) *
            G₀ (σ ∘ e4))) =
        fun σ ↦ Fxy (fun r ↦ σ r (lastSiteIdx hN)) * Gxy σ := by
      ext σ
      have hfac : basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) (σ ∘ e4) =
          tklSpinExpr (e4 a₁) (e4 a₂) (e4 b₁) (e4 b₂) (fun r ↦ σ r (lastSiteIdx hN)) := by
        rw [hv₀_eq, basisLastSpinFactor_tkl]
        simp only [tklSpinExpr, lastSpinProd_def, lastSpin_def, lastSiteIdx_def,
          Function.comp_apply]
        change Spin.toReal (σ (e4 a₁) _) * Spin.toReal (σ (e4 a₂) _) -
            Spin.toReal (σ (e4 a₁) _) * Spin.toReal (σ (e4 b₂) _) -
            Spin.toReal (σ (e4 b₁) _) * Spin.toReal (σ (e4 a₂) _) +
            Spin.toReal (σ (e4 b₁) _) * Spin.toReal (σ (e4 b₂) _) = _
        ring
      have hlp : lastSpinProd hN x y σ =
          Spin.toReal (σ x (lastSiteIdx hN)) * Spin.toReal (σ y (lastSiteIdx hN)) := by
        simp only [lastSpinProd_def, lastSpin_def, lastSiteIdx_def]
      rw [hfac, hlp]
      dsimp only [Fxy, Gxy]; ring
    rw [hfun, nu0_lastSpin_mul_eq hN β D h Fxy Gxy hGxy]
    congr 1
    exact nu0Fixed_tklSpinExpr_mul_spinProd β D h (he4_inj.ne ha₁₂) (he4_inj.ne ha₁b₁)
      (he4_inj.ne ha₁b₂) (he4_inj.ne ha₂b₁) (he4_inj.ne ha₂b₂) (he4_inj.ne hb₁₂) x y
  let f : (Fin M → Config N S) → ℝ := fun σ ↦
    basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ * G₀ σ
  rw [nu0Deriv_eq_sum_replicaSign hN β D h f]
  have hca_rew : ∀ a b : Fin (2 * M),
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          let ca := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) a)
          let cb := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) b)
          lastSpinProd hN ca cb σ * (overlapMinus hN ca cb σ - targetOverlap S β D h ca cb) *
            f (σ ∘ e4)) -
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          let na := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) a)
          let nb := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) b)
          lastSpinProd hN na nb σ * (overlapMinus hN na nb σ - targetOverlap S β D h na nb) *
            f (σ ∘ e4)) =
      (fun ca cb ↦
        ((if ca = e4 a₁ ∧ cb = e4 a₂ then constA S β D h else 0) +
          (if ca = e4 b₁ ∧ cb = e4 b₂ then constA S β D h else 0) +
          (if ca = e4 a₂ ∧ cb = e4 a₁ then constA S β D h else 0) +
          (if ca = e4 b₂ ∧ cb = e4 b₁ then constA S β D h else 0) -
          (if ca = e4 a₁ ∧ cb = e4 b₂ then constA S β D h else 0) -
          (if ca = e4 b₁ ∧ cb = e4 a₂ then constA S β D h else 0) -
          (if ca = e4 a₂ ∧ cb = e4 b₁ then constA S β D h else 0) -
          (if ca = e4 b₂ ∧ cb = e4 a₁ then constA S β D h else 0)) *
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          (overlapMinus hN ca cb σ - targetOverlap S β D h ca cb) * G₀ (σ ∘ e4)))
        (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) a))
        (Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) b)) := by
    intro a b
    dsimp only [f]
    have hna_ne : ∀ z : Fin M,
        Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) a) ≠ e4 z := fun z h0 ↦ by
      have hv := congrArg Fin.val h0
      simp only [Fin.val_cast, Fin.val_natAdd, e4, Fin.coe_castLEEmb, Fin.val_castLE] at hv
      omega
    have hna0 : nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
        let na := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) a)
        let nb := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) b)
        lastSpinProd hN na nb σ * (overlapMinus hN na nb σ - targetOverlap S β D h na nb) *
          (basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) (σ ∘ e4) *
            G₀ (σ ∘ e4))) = 0 := by
      rw [hterm]
      simp only [hna_ne, false_and, ↓reduceIte, add_zero, sub_zero, zero_mul]
    rw [hna0, sub_zero]
    exact hterm _ _
  have he4_def : ∀ z : Fin M, e4 z = Fin.castLEEmb (by omega : M ≤ 4 * M) z := fun _ ↦ rfl
  have hsplit8 : ∀ r c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ u : ℝ,
      r * ((c₁ + c₂ + c₃ + c₄ - c₅ - c₆ - c₇ - c₈) * u) =
        r * (c₁ * u) + r * (c₂ * u) + r * (c₃ * u) + r * (c₄ * u) -
          r * (c₅ * u) - r * (c₆ * u) - r * (c₇ * u) - r * (c₈ * u) :=
    fun _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    congrArg (replicaSign M a b * ·) (hca_rew a b)]
  beta_reduce
  simp_rw [hsplit8, Finset.sum_sub_distrib, Finset.sum_add_distrib, he4_def, sum_double_ca_ite]
  have hpair : ∀ x₀ y₀ : Fin M, x₀ ≠ y₀ →
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
        (overlapMinus hN
            (Fin.cast (by omega : 2 * M + 2 * M = 4 * M)
              (Fin.castAdd (2 * M) ⟨x₀.1, by omega⟩))
            (Fin.cast (by omega : 2 * M + 2 * M = 4 * M)
              (Fin.castAdd (2 * M) ⟨y₀.1, by omega⟩)) σ -
          targetOverlap S β D h
            (Fin.cast (by omega : 2 * M + 2 * M = 4 * M)
              (Fin.castAdd (2 * M) ⟨x₀.1, by omega⟩))
            (Fin.cast (by omega : 2 * M + 2 * M = 4 * M)
              (Fin.castAdd (2 * M) ⟨y₀.1, by omega⟩))) * G₀ (σ ∘ e4)) =
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
        (overlapMinus hN x₀ y₀ σ - q) * G₀ σ) := fun x₀ y₀ hxy ↦ by
    have hx : Fin.cast (by omega : 2 * M + 2 * M = 4 * M)
        (Fin.castAdd (2 * M) ⟨x₀.1, by omega⟩) = e4 x₀ := by ext; simp [e4]
    have hy : Fin.cast (by omega : 2 * M + 2 * M = 4 * M)
        (Fin.castAdd (2 * M) ⟨y₀.1, by omega⟩) = e4 y₀ := by ext; simp [e4]
    rw [hx, hy, targetOverlap_of_ne S β D h (he4_inj.ne hxy)]
    let Hxy : (Fin M → Config N S) → ℝ := fun τ ↦ (overlapMinus hN x₀ y₀ τ - q) * G₀ τ
    have hcomp : (fun σ : Fin (4 * M) → Config N S ↦
        (overlapMinus hN (e4 x₀) (e4 y₀) σ - q) * G₀ (σ ∘ e4)) =
        fun σ ↦ Hxy (σ ∘ e4) := by
      ext σ
      simp only [Hxy, Function.comp_apply, overlapMinus_def, overlap_def, lastSpinProd_def,
        lastSpin_def]
    rw [hcomp]
    exact nu0_reindex hN β D h e4 Hxy
  rw [hpair a₁ a₂ ha₁₂, hpair b₁ b₂ hb₁₂, hpair a₂ a₁ ha₁₂.symm, hpair b₂ b₁ hb₁₂.symm,
    hpair a₁ b₂ ha₁b₂, hpair b₁ a₂ ha₂b₁.symm, hpair a₂ b₁ ha₂b₁, hpair b₂ a₁ ha₁b₂.symm]
  have hcomm_nu : ∀ x₀ y₀ : Fin M,
      nu0 (N := N) (S := S) hN β D h
          (fun σ : Fin M → Config N S ↦ (overlapMinus hN y₀ x₀ σ - q) * G₀ σ) =
        nu0 (N := N) (S := S) hN β D h
          (fun σ : Fin M → Config N S ↦ (overlapMinus hN x₀ y₀ σ - q) * G₀ σ) := fun x₀ y₀ ↦ by
    congr 1; ext σ; rw [overlapMinus_comm]
  rw [hcomm_nu a₁ a₂, hcomm_nu b₁ b₂, hcomm_nu b₁ a₂, hcomm_nu a₁ b₂]
  have hprod : nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
        ∏ v ∈ s, basisOverlapFactorMinus hN p q e (factors.get v) (r₁ v) (r₂ v) σ) =
      nu0 hN β D h (fun σ ↦ (overlapMinus hN a₁ a₂ σ - q) * G₀ σ) -
      nu0 hN β D h (fun σ ↦ (overlapMinus hN a₁ b₂ σ - q) * G₀ σ) -
      nu0 hN β D h (fun σ ↦ (overlapMinus hN b₁ a₂ σ - q) * G₀ σ) +
      nu0 hN β D h (fun σ ↦ (overlapMinus hN b₁ b₂ σ - q) * G₀ σ) := by
    have hfun : (fun σ : Fin M → Config N S ↦
        ∏ v ∈ s, basisOverlapFactorMinus hN p q e (factors.get v) (r₁ v) (r₂ v) σ) =
        fun σ ↦ ((overlapMinus hN a₁ a₂ σ - q) * G₀ σ - (overlapMinus hN a₁ b₂ σ - q) * G₀ σ -
          (overlapMinus hN b₁ a₂ σ - q) * G₀ σ + (overlapMinus hN b₁ b₂ σ - q) * G₀ σ) := by
      ext σ
      rw [← Finset.mul_prod_erase s _ hv₀, hv₀_eq, basisOverlapFactorMinus_tkl]
      change (overlapMinus hN a₁ a₂ σ - overlapMinus hN a₁ b₂ σ -
          overlapMinus hN b₁ a₂ σ + overlapMinus hN b₁ b₂ σ) * G₀ σ = _
      ring
    rw [hfun, nu0_add, nu0_sub, nu0_sub]
  rw [hprod]
  ring

/-- Asymptotic form of Appendix A.1 (`\label{derivative T_kl}`):
$\nu'_0(\epsilon(v_0) \prod_{v \in s \setminus \{v_0\}} U^-_v) =
\beta^2 A \cdot \nu(\prod_{v \in s} U_v) + O_N(|s| + 1)$. -/
theorem lem_derivative_Tkl {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s)
    {pair₀ : {p : Fin n × Fin n // p.1 < p.2}}
    (hv₀_eq : factors.get v₀ = .tkl pair₀) :
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              ∏ v ∈ s.erase v₀,
                basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
                  (freshR1 n factors.length v) (freshR2 n factors.length v) σ) -
          β ^ 2 * constA S β D h *
            nuDisorderReplica (N := N) (S := S) β D h
              (fun g (σ : Fin n → Config N S) ↦
                ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ)
      else 0) := by
  dsimp only
  have hcor := isOrderNO_const_mul (β ^ 2 * constA S β D h)
    (cor_last_spin D h hβ0 hβ s (fun _ ↦ freshEmb n factors.length) (fun v ↦ factors.get v)
      (freshR1 n factors.length) (freshR2 n factors.length)
      (fun v _ ↦ freshR_ne v) (fun v _ ↦ freshR1_not_range v) (fun v _ ↦ freshR2_not_range v))
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hcor
  simp only [hN, ↓reduceDIte]
  rw [lem_derivative_Tkl_eq hN β D h factors s hv₀ hv₀_eq]
  dsimp only [freshEmb, freshR1, freshR2]
  rw [← nu_prod_basisOverlapFactor_eq_nuDisorderReplica β D h
      (fixedPointP S β D h) (fixedPointQ S β D h) factors s]
  ring

/-! ### 3. Pair Correlation and One-Step `T_{k, l}` Recursion -/

/-- Decoupled pair correlation (`\label{eq: constant T12}`): when `v₀` corresponds to `.tkl pair₀`
and `u ≠ v₀`, $\nu_0(\epsilon(v_0) \epsilon(u))$ equals $A$ if `factors.get u = .tkl pair₀` and
$0$ otherwise. -/
theorem nu0_basisLastSpinFactor_tkl_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (factors : List (BasisIdx n)) {v₀ u : Fin factors.length} (huv : u ≠ v₀)
    {pair₀ : {p : Fin n × Fin n // p.1 < p.2}} (hv₀_eq : factors.get v₀ = .tkl pair₀) :
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
            (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
          basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get u)
            (freshR1 n factors.length u) (freshR2 n factors.length u) σ) =
      if factors.get u = .tkl pair₀ then constA S β D h else 0 := by
  dsimp only
  let L := factors.length
  let M := n + 2 * L
  let e : Fin n ↪ Fin M := freshEmb n L
  let r₁ : Fin L → Fin M := freshR1 n L
  let r₂ : Fin L → Fin M := freshR2 n L
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let a₁ : Fin M := e pair₀.1.1
  let a₂ : Fin M := e pair₀.1.2
  let b₁ : Fin M := r₁ v₀
  let b₂ : Fin M := r₂ v₀
  let c₁ : Fin M := r₁ u
  let c₂ : Fin M := r₂ u
  have he_lt : ∀ k : Fin n, (e k).1 < n := fun k ↦ by dsimp only [e, freshEmb]; exact k.isLt
  have ha₁_lt : a₁.1 < n := he_lt pair₀.1.1
  have ha₂_lt : a₂.1 < n := he_lt pair₀.1.2
  have hb₁_val : b₁.1 = n + 2 * v₀.1 := rfl
  have hb₂_val : b₂.1 = n + 2 * v₀.1 + 1 := rfl
  have hc₁_val : c₁.1 = n + 2 * u.1 := rfl
  have hc₂_val : c₂.1 = n + 2 * u.1 + 1 := rfl
  have huv_val : u.1 ≠ v₀.1 := fun h0 ↦ huv (Fin.ext h0)
  have ha₁₂ : a₁ ≠ a₂ := e.injective.ne pair₀.2.ne
  have ha₁b₁ : a₁ ≠ b₁ := Fin.ne_of_val_ne (by omega)
  have ha₁b₂ : a₁ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have ha₂b₁ : a₂ ≠ b₁ := Fin.ne_of_val_ne (by omega)
  have ha₂b₂ : a₂ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have hb₁₂ : b₁ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have hc₁_a₁ : c₁ ≠ a₁ := Fin.ne_of_val_ne (by omega)
  have hc₁_a₂ : c₁ ≠ a₂ := Fin.ne_of_val_ne (by omega)
  have hc₂_a₁ : c₂ ≠ a₁ := Fin.ne_of_val_ne (by omega)
  have hc₂_a₂ : c₂ ≠ a₂ := Fin.ne_of_val_ne (by omega)
  have hc₁_b₁ : c₁ ≠ b₁ := Fin.ne_of_val_ne (by omega)
  have hc₁_b₂ : c₁ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have hc₂_b₁ : c₂ ≠ b₁ := Fin.ne_of_val_ne (by omega)
  have hc₂_b₂ : c₂ ≠ b₂ := Fin.ne_of_val_ne (by omega)
  have hk_b₁ : ∀ k : Fin n, e k ≠ b₁ := fun k ↦ Fin.ne_of_val_ne (by have := he_lt k; omega)
  have hk_b₂ : ∀ k : Fin n, e k ≠ b₂ := fun k ↦ Fin.ne_of_val_ne (by have := he_lt k; omega)
  let expr : (Fin M → Spin S) → ℝ := fun s ↦ tklSpinExpr a₁ a₂ b₁ b₂ s
  have hspin : ∀ x y : Fin M,
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN x y σ) =
        nu0Fixed (S := S) β D h
          (fun s ↦ expr s * (Spin.toReal (s x) * Spin.toReal (s y))) := fun x y ↦ by
    let Fxy : (Fin M → Spin S) → ℝ := fun s ↦ expr s * (Spin.toReal (s x) * Spin.toReal (s y))
    have hfun : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN x y σ) =
        fun σ ↦ Fxy (fun r ↦ σ r (lastSiteIdx hN)) := by
      ext σ
      rw [hv₀_eq, basisLastSpinFactor_tkl]
      simp only [Fxy, expr, tklSpinExpr, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]
      change (Spin.toReal (σ a₁ _) * Spin.toReal (σ a₂ _) -
          Spin.toReal (σ a₁ _) * Spin.toReal (σ b₂ _) -
          Spin.toReal (σ b₁ _) * Spin.toReal (σ a₂ _) +
          Spin.toReal (σ b₁ _) * Spin.toReal (σ b₂ _)) * _ = _
      ring
    rw [hfun, nu0_lastSpin_eq hN β D h Fxy]
  have hconst : ∀ c : ℝ,
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * c) = 0 := fun c ↦ by
    let Fc : (Fin M → Spin S) → ℝ := fun s ↦ expr s * c
    have hfun : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * c) =
        fun σ ↦ Fc (fun r ↦ σ r (lastSiteIdx hN)) := by
      ext σ
      rw [hv₀_eq, basisLastSpinFactor_tkl]
      simp only [Fc, expr, tklSpinExpr, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]
      change (Spin.toReal (σ a₁ _) * Spin.toReal (σ a₂ _) -
          Spin.toReal (σ a₁ _) * Spin.toReal (σ b₂ _) -
          Spin.toReal (σ b₁ _) * Spin.toReal (σ a₂ _) +
          Spin.toReal (σ b₁ _) * Spin.toReal (σ b₂ _)) * c = _
      ring
    rw [hfun, nu0_lastSpin_eq hN β D h Fc]
    exact nu0Fixed_tklSpinExpr_mul_const β D h ha₁₂ ha₁b₂ ha₂b₁ hb₁₂ c
  have hpair := nu0Fixed_tklSpinExpr_mul_spinProd (S := S) β D h
    ha₁₂ ha₁b₁ ha₁b₂ ha₂b₁ ha₂b₂ hb₁₂
  cases hu_eq : factors.get u with
  | tkl pair' =>
    have hsplit : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
          basisLastSpinFactor hN p q e (.tkl pair') c₁ c₂ σ) =
        fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
            lastSpinProd hN (e pair'.1.1) (e pair'.1.2) σ -
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
            lastSpinProd hN (e pair'.1.1) c₂ σ -
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
            lastSpinProd hN c₁ (e pair'.1.2) σ +
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
            lastSpinProd hN c₁ c₂ σ := by
      ext σ; rw [basisLastSpinFactor_tkl]; ring
    rw [hsplit, nu0_add, nu0_sub, nu0_sub, hspin, hspin, hspin, hspin]
    change nu0Fixed β D h _ - nu0Fixed β D h _ - nu0Fixed β D h _ + nu0Fixed β D h _ = _
    rw [hpair, hpair, hpair, hpair]
    have hlt_ne : ¬(e pair'.1.1 = a₂ ∧ e pair'.1.2 = a₁) := fun ⟨h1, h2⟩ ↦ by
      have hv1 := congrArg Fin.val (e.injective h1)
      have hv2 := congrArg Fin.val (e.injective h2)
      have hp1 := pair'.2; have hp0 := pair₀.2; omega
    have heq_iff : (e pair'.1.1 = a₁ ∧ e pair'.1.2 = a₂) ↔ pair' = pair₀ :=
      ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (e.injective h1) (e.injective h2)),
        fun h0 ↦ h0 ▸ ⟨rfl, rfl⟩⟩
    simp only [hk_b₁, hk_b₂, hc₁_a₁, hc₁_a₂, hc₁_b₁, hc₁_b₂, hc₂_a₁, hc₂_a₂, hc₂_b₁, hc₂_b₂,
      hlt_ne, and_false, false_and, ↓reduceIte, heq_iff]
    by_cases hp : pair' = pair₀
    · subst hp; simp
    · simp [hp]
  | tk k =>
    have hsplit : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
          basisLastSpinFactor hN p q e (.tk k) c₁ c₂ σ) =
        fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN (e k) c₂ σ -
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN c₁ c₂ σ := by
      ext σ; rw [basisLastSpinFactor_tk]; ring
    rw [hsplit, nu0_sub, hspin, hspin]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hpair, hpair]
    simp [hc₁_a₁, hc₁_a₂, hc₁_b₁, hc₁_b₂, hc₂_a₁, hc₂_a₂, hc₂_b₁, hc₂_b₂]
  | t =>
    have hsplit : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
          basisLastSpinFactor hN p q e .t c₁ c₂ σ) =
        fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN c₁ c₂ σ -
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * q := by
      ext σ; rw [basisLastSpinFactor_t]; ring
    rw [hsplit, nu0_sub, hspin, hconst]
    change nu0Fixed β D h _ - 0 = _
    rw [hpair]
    simp [hc₁_a₁, hc₁_a₂, hc₁_b₁, hc₁_b₂, hc₂_a₁, hc₂_a₂, hc₂_b₁, hc₂_b₂]
  | sk k =>
    have hsplit : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
          basisLastSpinFactor hN p q e (.sk k) c₁ c₂ σ) =
        fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
            lastSpinProd hN (e k) (e k) σ -
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN c₁ c₁ σ := by
      ext σ; rw [basisLastSpinFactor_sk]; ring
    rw [hsplit, nu0_sub, hspin, hspin]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hpair, hpair]
    have hne1 : ¬(e k = a₁ ∧ e k = a₂) := fun ⟨h1, h2⟩ ↦ ha₁₂ (h1.symm.trans h2)
    have hne2 : ¬(e k = a₂ ∧ e k = a₁) := fun ⟨h1, h2⟩ ↦ ha₁₂ (h2.symm.trans h1)
    simp [hk_b₁, hk_b₂, hc₁_a₁, hc₁_a₂, hc₁_b₁, hc₁_b₂, hne1, hne2]
  | s =>
    have hsplit : (fun σ : Fin M → Config N S ↦
        basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ *
          basisLastSpinFactor hN p q e .s c₁ c₂ σ) =
        fun σ ↦
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * lastSpinProd hN c₁ c₁ σ -
          basisLastSpinFactor hN p q e (factors.get v₀) b₁ b₂ σ * p := by
      ext σ; rw [basisLastSpinFactor_s]; ring
    rw [hsplit, nu0_sub, hspin, hconst]
    change nu0Fixed β D h _ - 0 = _
    rw [hpair]
    simp [hc₁_a₁, hc₁_a₂, hc₁_b₁, hc₁_b₂]

/-- One-step recursion (`\label{eq: recursive T12}`) for any subset `s` and `v₀ ∈ s` with
`factors.get v₀ = .tkl pair₀`. -/
theorem tkl_one_step_recursion {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s)
    {pair₀ : {p : Fin n × Fin n // p.1 < p.2}}
    (hv₀_eq : factors.get v₀ = .tkl pair₀) :
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ) -
          scaledVarA2 N S β D h *
            ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tkl pair₀),
              nuDisorderReplica (N := N) (S := S) β D h
                (fun g (σ : Fin n → Config N S) ↦
                  ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ)
      else 0) := by
  have hdec := general_cavity_decomp_decoupled_fresh D h hβ0 hβ factors s hv₀
  have hder := lem_derivative_Tkl D h hβ0 hβ factors s hv₀ hv₀_eq
  dsimp only [freshEmb, freshR1, freshR2] at hder
  have hcomb := isOrderNO_add hdec hder
  have hM3_pos := constM3_pos S D h hβ0 hβ
  have hM3_ne : constM3 S β D h ≠ 0 := hM3_pos.ne'
  have hdiv := isOrderNO_const_mul (constM3 S β D h)⁻¹ hcomb
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hdiv
  simp only [hN, ↓reduceDIte, ite_true]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have hsum_eq :
      (1 / (N : ℝ)) * (∑ u ∈ s.erase v₀,
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length))
                (factors.get v₀) ⟨n + 2 * v₀.1, by omega⟩ ⟨n + 2 * v₀.1 + 1, by omega⟩ σ *
              basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length))
                (factors.get u) ⟨n + 2 * u.1, by omega⟩ ⟨n + 2 * u.1 + 1, by omega⟩ σ) *
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
      (constA S β D h / (N : ℝ)) *
        ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tkl pair₀),
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ) := by
    have hcongr : (∑ u ∈ s.erase v₀,
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length))
                (factors.get v₀) ⟨n + 2 * v₀.1, by omega⟩ ⟨n + 2 * v₀.1 + 1, by omega⟩ σ *
              basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length))
                (factors.get u) ⟨n + 2 * u.1, by omega⟩ ⟨n + 2 * u.1 + 1, by omega⟩ σ) *
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ)) =
        constA S β D h * ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tkl pair₀),
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hmul := nu0_basisLastSpinFactor_tkl_mul (S := S) hN β D h factors
        (Finset.ne_of_mem_erase hu) hv₀_eq
      dsimp only [freshEmb, freshR1, freshR2] at hmul
      rw [hmul]
      split_ifs <;> ring
    rw [hcongr]; ring
  rw [hsum_eq]
  have hM3_eq : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
    rw [constM3_def, ← constA_eq_constF_sub_constG]
  have hvar : (constM3 S β D h)⁻¹ * (constA S β D h / (N : ℝ)) = scaledVarA2 N S β D h := by
    rw [scaledVarA2_def, varA2_def, hM3_eq]
    field_simp [hM3_ne, hN_ne]
  have h1 : (constM3 S β D h)⁻¹ * (1 - β ^ 2 * constA S β D h) = 1 := by
    rw [hM3_eq, inv_mul_cancel₀ hM3_ne]
  dsimp only [p, q]
  calc
    (constM3 S β D h)⁻¹ * _
      = (constM3 S β D h)⁻¹ * (1 - β ^ 2 * constA S β D h) *
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ s, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
                (factors.get v) g σ) -
        ((constM3 S β D h)⁻¹ * (constA S β D h / (N : ℝ))) *
          ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tkl pair₀),
            nuDisorderReplica (N := N) (S := S) β D h
              (fun g (σ : Fin n → Config N S) ↦
                ∏ v ∈ (s.erase v₀).erase u,
                  basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
                    (factors.get v) g σ) := by ring
    _ = _ := by rw [h1, one_mul, hvar]

/-! ### 4. Basis Monomial Multiplicity Bridge and `thm_general_T12` -/

/-- Monomial product of Talagrand basis variables indexed by multiplicity `m : BasisIdx n → ℕ`. -/
noncomputable def basisProdEval {N S n : ℕ} (β D h p q : ℝ) (m : BasisIdx n → ℕ)
    (g : Disorder N) (σ : Fin n → Config N S) : ℝ :=
  ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx

theorem basisProdEval_def {N S n : ℕ} (β D h p q : ℝ) (m : BasisIdx n → ℕ)
    (g : Disorder N) (σ : Fin n → Config N S) :
    basisProdEval β D h p q m g σ =
      ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx := by rfl

/-- Canonical list of `BasisIdx n` elements realizing the multiplicity function `m`. -/
noncomputable def basisFactorList {n : ℕ} (m : BasisIdx n → ℕ) : List (BasisIdx n) :=
  (Finset.univ : Finset (BasisIdx n)).toList.flatMap fun idx ↦ List.replicate (m idx) idx

private lemma length_flatMap_replicate {α : Type*} (m : α → ℕ) (l : List α) :
    (l.flatMap fun x ↦ List.replicate (m x) x).length = (l.map m).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] (m : α → ℕ)
    (l : List α) (hl : l.Nodup) (a : α) :
    (l.flatMap fun x ↦ List.replicate (m x) x).count a = if a ∈ l then m a else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    rw [List.flatMap_cons, List.count_append, ih hxs]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [List.count_replicate, hax, Ne.symm hax]

private lemma sum_map_nodup_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (m : α → ℕ) :
    (l.map m).sum = ∑ x ∈ l.toFinset, m x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hx), ih hxs]

theorem length_basisFactorList {n : ℕ} (m : BasisIdx n → ℕ) :
    (basisFactorList m).length = ∑ idx : BasisIdx n, m idx := by
  rw [basisFactorList, length_flatMap_replicate,
    sum_map_nodup_eq_sum_toFinset _ (Finset.nodup_toList _) m]
  simp

theorem count_basisFactorList {n : ℕ} (m : BasisIdx n → ℕ) (idx : BasisIdx n) :
    (basisFactorList m).count idx = m idx := by
  rw [basisFactorList, count_flatMap_replicate m _ (Finset.nodup_toList _)]
  simp

private lemma prod_finset_get_eq_prod_card_filter {α β : Type*} [Fintype α] [DecidableEq α]
    (s : Finset β) (g : β → α) (F : α → ℝ) :
    (∏ v ∈ s, F (g v)) = ∏ x : α, F x ^ (s.filter fun v ↦ g v = x).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := s) (t := (Finset.univ : Finset α))
    (g := g) (fun _ _ ↦ Finset.mem_univ _) (fun v ↦ F (g v))]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  calc
    ∏ v ∈ s.filter (fun v ↦ g v = x), F (g v)
      = ∏ _v ∈ s.filter (fun v ↦ g v = x), F x :=
        Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    _ = F x ^ (s.filter fun v ↦ g v = x).card := Finset.prod_const _

private lemma card_filter_list_get {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter (fun v : Fin l.length ↦ l.get v = x)).card = l.count x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [Finset.card_filter, List.count_cons]
    change (∑ v : Fin (ys.length + 1), if (y :: ys).get v = x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin ys.length, if (y :: ys).get i.succ = x then 1 else 0) =
        (Finset.univ.filter (fun v : Fin ys.length ↦ ys.get v = x)).card := by
      rw [Finset.card_filter]; rfl
    rw [htail, ih]
    change (if y = x then 1 else 0) + ys.count x = _
    by_cases hyx : y = x
    · subst hyx; simp [add_comm]
    · simp [hyx]

theorem prod_list_get_eq_prod_count {n : ℕ} (factors : List (BasisIdx n))
    (F : BasisIdx n → ℝ) :
    (∏ v : Fin factors.length, F (factors.get v)) =
      ∏ idx : BasisIdx n, F idx ^ factors.count idx := by
  rw [prod_finset_get_eq_prod_card_filter]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rw [card_filter_list_get]

private def basisIdxEquivSum' (n : ℕ) :
    BasisIdx n ≃ {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Unit where
  toFun
    | .tkl p => Sum.inl p
    | .tk k => Sum.inr (Sum.inl k)
    | .t => Sum.inr (Sum.inr (Sum.inl ()))
    | .sk k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl p => .tkl p
    | Sum.inr (Sum.inl k) => .tk k
    | Sum.inr (Sum.inr (Sum.inl ())) => .t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .sk k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | k | ⟨⟩ | k | ⟨⟩ <;> rfl

theorem prod_basisIdx_split {n : ℕ} (F : BasisIdx n → ℝ) :
    (∏ idx : BasisIdx n, F idx) =
      (∏ pair : {p : Fin n × Fin n // p.1 < p.2}, F (.tkl pair)) *
        (∏ k : Fin n, F (.tk k)) * F .t * (∏ k : Fin n, F (.sk k)) * F .s := by
  rw [← Equiv.prod_comp (basisIdxEquivSum' n).symm F]
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, basisIdxEquivSum',
    Equiv.coe_fn_symm_mk]
  ring

theorem basisProdEval_nonTkl {N S n : ℕ} (β D h p q : ℝ) {m : BasisIdx n → ℕ}
    (hm : ∀ pair, m (.tkl pair) = 0) (g : Disorder N) (σ : Fin n → Config N S) :
    basisProdEval β D h p q m g σ =
      (∏ k : Fin n, basisEvalGen β D h p q (.tk k) g σ ^ m (.tk k)) *
        (∏ k : Fin n, basisEvalGen β D h p q (.sk k) g σ ^ m (.sk k)) *
        basisEvalGen β D h p q .t g σ ^ m .t *
        basisEvalGen β D h p q .s g σ ^ m .s := by
  rw [basisProdEval_def, prod_basisIdx_split]
  have h1 : (∏ pair : {p : Fin n × Fin n // p.1 < p.2},
      basisEvalGen β D h p q (.tkl pair) g σ ^ m (.tkl pair)) = 1 :=
    Finset.prod_eq_one fun pair _ ↦ by rw [hm pair, pow_zero]
  rw [h1, one_mul]; ring

/-- Multi-factor `isOrderNO` bound for an arbitrary `List (BasisIdx n)` basis product. -/
theorem isOrderNO_nuDisorderReplica_prod_list {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (factors : List (BasisIdx n)) :
    isOrderNO (factors.length : ℝ) (fun N ↦
      if 1 ≤ N then
        nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦
            ∏ v : Fin factors.length,
              basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h)
                (factors.get v) g σ)
      else 0) := by
  have hord := isOrderNO_nu_abs_prod_basis_mixed (S := S) (n := n)
    (m := n + 2 * factors.length) D h hβ0 hβ
    (∅ : Finset (Fin factors.length)) (Finset.univ : Finset (Fin factors.length))
    (fun _ ↦ freshEmb n factors.length) (fun v ↦ factors.get v)
    (freshR1 n factors.length) (freshR2 n factors.length)
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ ↦ freshEmb n factors.length) (fun v ↦ factors.get v)
    (freshR1 n factors.length) (freshR2 n factors.length)
    (fun v _ ↦ freshR_ne v) (fun v _ ↦ freshR1_not_range v) (fun v _ ↦ freshR2_not_range v)
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  have hcard : ((∅ : Finset (Fin factors.length)).card +
      (Finset.univ : Finset (Fin factors.length)).card : ℕ) = factors.length := by simp
  rw [hcard] at hord
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hord
  simp only [hN, ↓reduceDIte, Finset.prod_empty, one_mul]
  exact (nuDisorderReplica_prod_basisEvalGen β D h
    (fixedPointP S β D h) (fixedPointQ S β D h) factors).symm

/-- Multi-factor `isOrderNO` bound for a basis monomial `basisProdEval ... m`. -/
theorem isOrderNO_nuDisorderReplica_abs_prod {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) (fun N ↦
      if 1 ≤ N then
        nuDisorderReplica (N := N) (S := S) β D h
          (basisProdEval β D h (fixedPointP S β D h) (fixedPointQ S β D h) m)
      else 0) := by
  have hord := isOrderNO_nuDisorderReplica_prod_list D h hβ0 hβ (basisFactorList m)
  rw [← length_basisFactorList m]
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hord
  simp only [hN, ↓reduceIte]
  congr 1; ext g σ
  rw [prod_list_get_eq_prod_count (basisFactorList m)
      (fun idx ↦ basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ),
    basisProdEval_def]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rw [count_basisFactorList]

theorem isOrderNO_stdGaussianMoment_scaledVarA2 {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (k : ℕ) :
    isOrderNO (k : ℝ) (fun N ↦
      if 1 ≤ N then
        stdGaussianMoment k * Real.sqrt (scaledVarA2 N S β D h) ^ k
      else 0) := by
  have hv := varA2_nonneg' S D h hβ0 hβ
  have hord := isOrderNO_const_mul (stdGaussianMoment k * Real.sqrt (varA2 S β D h) ^ k)
    (isOrderNO_inv_rpow (k : ℝ))
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hord
  simp only [hN, ↓reduceIte]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [scaledVarA2_def, Real.sqrt_div hv, div_pow, Real.sqrt_eq_rpow (N : ℝ),
    ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) k, ← Real.rpow_mul hN_pos.le,
    show -(k : ℝ) / 2 = -(1 / 2 * (k : ℝ)) by ring, Real.rpow_neg hN_pos.le]
  ring

/-- Peel off a single `T_{k, l}` pair (`pair₀`) from a basis monomial `m`. -/
theorem peel_one_tkl_pair {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ)
    (pair₀ : {p : Fin n × Fin n // p.1 < p.2}) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q m) -
          stdGaussianMoment (m (.tkl pair₀)) *
            Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl pair₀) *
            nuDisorderReplica (N := N) (S := S) β D h
              (basisProdEval β D h p q (Function.update m (.tkl pair₀) 0))
      else 0) := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let m₀ : BasisIdx n → ℕ := Function.update m (.tkl pair₀) 0
  let H_nat : ℕ := ∑ idx : BasisIdx n, m₀ idx
  let H : ℝ := (H_nat : ℝ)
  let f : ℕ → ℤ → ℝ := fun N k ↦
    if k < 0 then 0 else if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h
        (basisProdEval β D h p q (Function.update m (.tkl pair₀) k.toNat))
    else 0
  let M : ℕ → ℝ := fun N ↦
    if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q m₀)
    else 0
  let V : ℕ → ℝ := fun N ↦ scaledVarA2 N S β D h
  have hM : isOrderNO H M := isOrderNO_nuDisorderReplica_abs_prod D h hβ0 hβ m₀
  have hf0 : isOrderNO (H + 1) (fun N ↦ f N 0 - M N) := by
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_zero (H + 1))
    simp only [f, M, hN, ↓reduceIte, lt_self_iff_false, Int.toNat_zero]
    dsimp only [m₀]; rw [sub_self]
  have hv : 0 ≤ varA2 S β D h := varA2_nonneg' S D h hβ0 hβ
  have hV : ∀ N, 1 ≤ N → V N = varA2 S β D h / (N : ℝ) :=
    fun N _ ↦ scaledVarA2_def N S β D h
  have hdeg_split : ∀ kNat : ℕ,
      (∑ idx : BasisIdx n, Function.update m (.tkl pair₀) kNat idx) = kNat + H_nat := fun kNat ↦ by
    have hs1 := Finset.add_sum_erase Finset.univ (Function.update m (.tkl pair₀) kNat)
      (Finset.mem_univ (.tkl pair₀))
    have hs0 := Finset.add_sum_erase Finset.univ m₀ (Finset.mem_univ (.tkl pair₀))
    have hm0_val : m₀ (.tkl pair₀) = 0 := Function.update_self _ _ _
    have hrest : (∑ idx ∈ Finset.univ.erase (.tkl pair₀),
        Function.update m (.tkl pair₀) kNat idx) =
        ∑ idx ∈ Finset.univ.erase (.tkl pair₀), m₀ idx := by
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      simp [m₀, (Finset.mem_erase.mp hidx).1]
    rw [Function.update_self] at hs1
    rw [hm0_val, zero_add] at hs0
    dsimp only [H_nat]
    linarith [hs1, hs0, hrest]
  have hrec : ∀ k : ℤ, 1 ≤ k →
      isOrderNO ((k : ℝ) + H + 1)
        (fun N ↦ f N k - ((k - 1 : ℤ) : ℝ) * V N * f N (k - 2)) := fun k hk ↦ by
    obtain ⟨kNat, rfl⟩ : ∃ kNat : ℕ, k = kNat := ⟨k.toNat, by omega⟩
    have hk1 : 1 ≤ kNat := by omega
    let mk := Function.update m (.tkl pair₀) kNat
    let factors := basisFactorList mk
    have hcnt : factors.count (.tkl pair₀) = kNat := by
      dsimp only [factors, mk]; rw [count_basisFactorList, Function.update_self]
    have hmem : .tkl pair₀ ∈ factors := List.count_pos_iff.mp (by rw [hcnt]; omega)
    obtain ⟨v₀, hv₀_eq⟩ := List.mem_iff_get.mp hmem
    have hstep := tkl_one_step_recursion D h hβ0 hβ factors Finset.univ (Finset.mem_univ v₀)
      hv₀_eq
    have hcard : ((Finset.univ : Finset (Fin factors.length)).card : ℝ) + 1 =
        ((kNat : ℤ) : ℝ) + H + 1 := by
      rw [Finset.card_univ, Fintype.card_fin, length_basisFactorList, hdeg_split kNat]
      dsimp only [H]; push_cast; ring
    rw [hcard] at hstep
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hstep
    have hknneg : ¬((kNat : ℤ) < 0) := by omega
    simp only [f, V, hN, ↓reduceIte, hknneg, Int.toNat_natCast]
    have hlhs : nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦
            ∏ v : Fin factors.length, basisEvalGen β D h p q (factors.get v) g σ) =
        nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q mk) := by
      congr 1; ext g σ
      rw [prod_list_get_eq_prod_count factors (fun idx ↦ basisEvalGen β D h p q idx g σ),
        basisProdEval_def]
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      dsimp only [factors]; rw [count_basisFactorList]
    change nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ Finset.univ, basisEvalGen β D h p q (factors.get v) g σ) -
        scaledVarA2 N S β D h *
          ∑ u ∈ (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = .tkl pair₀),
            nuDisorderReplica (N := N) (S := S) β D h
              (fun g (σ : Fin n → Config N S) ↦
                ∏ v ∈ (Finset.univ.erase v₀).erase u,
                  basisEvalGen β D h p q (factors.get v) g σ) = _
    rw [hlhs]
    let s₁ := (Finset.univ.erase v₀).filter (fun u ↦ factors.get u = .tkl pair₀)
    have hs₁_insert : insert v₀ s₁ = Finset.univ.filter (fun u ↦ factors.get u = .tkl pair₀) := by
      ext u
      simp only [s₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true]
      exact ⟨by rintro (rfl | ⟨_, hu⟩); exacts [hv₀_eq, hu],
        fun hu ↦ by by_cases huv : u = v₀; exacts [Or.inl huv, Or.inr ⟨huv, hu⟩]⟩
    have hv₀_not : v₀ ∉ s₁ := fun hv ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 rfl
    have hs₁_card : s₁.card = kNat - 1 := by
      have h1 : s₁.card + 1 = (insert v₀ s₁).card := (Finset.card_insert_of_notMem hv₀_not).symm
      rw [hs₁_insert, card_filter_list_get, hcnt] at h1; omega
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hs₁_empty : s₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      change nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q mk) -
          scaledVarA2 N S β D h * ∑ u ∈ s₁, _ = _
      rw [hs₁_empty, Finset.sum_empty, mul_zero, sub_zero]
      simp [mk]
    · have hnonneg : ¬((kNat : ℤ) - 2 < 0) := by omega
      have htoNat : ((kNat : ℤ) - 2).toNat = kNat - 2 := by omega
      have hu_eq : ∀ u ∈ s₁,
          nuDisorderReplica (N := N) (S := S) β D h
              (fun g (σ : Fin n → Config N S) ↦
                ∏ v ∈ (Finset.univ.erase v₀).erase u,
                  basisEvalGen β D h p q (factors.get v) g σ) =
            nuDisorderReplica (N := N) (S := S) β D h
              (basisProdEval β D h p q (Function.update m (.tkl pair₀) (kNat - 2))) := by
        intro u hu
        have huv : u ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
        have hu_get : factors.get u = .tkl pair₀ := (Finset.mem_filter.mp hu).2
        congr 1; ext g σ
        rw [prod_finset_get_eq_prod_card_filter ((Finset.univ.erase v₀).erase u) factors.get
            (fun idx ↦ basisEvalGen β D h p q idx g σ), basisProdEval_def]
        refine Finset.prod_congr rfl fun idx _ ↦ ?_
        congr 1
        let A := Finset.univ.filter (fun v : Fin factors.length ↦ factors.get v = idx)
        have hflt : ((Finset.univ.erase v₀).erase u).filter (fun v ↦ factors.get v = idx) =
            (A.erase v₀).erase u := by
          ext v; simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          tauto
        rw [hflt]
        by_cases hidx : idx = .tkl pair₀
        · subst hidx
          have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_eq⟩
          have huA : u ∈ A.erase v₀ :=
            Finset.mem_erase.mpr ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_get⟩⟩
          rw [Finset.card_erase_of_mem huA, Finset.card_erase_of_mem hv₀A, card_filter_list_get,
            hcnt, Function.update_self]
          omega
        · have hv₀A : v₀ ∉ A := fun hv ↦ hidx ((Finset.mem_filter.mp hv).2.symm.trans hv₀_eq)
          have huA : u ∉ A.erase v₀ := fun hv ↦
            hidx ((Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2.symm.trans hu_get)
          rw [Finset.erase_eq_of_notMem huA, Finset.erase_eq_of_notMem hv₀A,
            card_filter_list_get]
          dsimp only [factors, mk]
          rw [count_basisFactorList, Function.update_of_ne hidx, Function.update_of_ne hidx]
      have hsum_s₁ : (∑ u ∈ s₁, nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ (Finset.univ.erase v₀).erase u,
                basisEvalGen β D h p q (factors.get v) g σ)) =
          (s₁.card : ℝ) * nuDisorderReplica (N := N) (S := S) β D h
            (basisProdEval β D h p q (Function.update m (.tkl pair₀) (kNat - 2))) := by
        rw [Finset.sum_congr rfl hu_eq, Finset.sum_const, nsmul_eq_mul]
      change _ - scaledVarA2 N S β D h * (∑ u ∈ s₁, _) = _
      rw [hsum_s₁, hs₁_card]
      simp only [hnonneg, ↓reduceIte, htoNat]
      have hcast : (((kNat : ℤ) - 1 : ℤ) : ℝ) = ((kNat - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; push_cast; ring
      rw [hcast]; ring
  have hres := (univar_moment_approx_of_recurse hM hf0 hv hV hrec (m (.tkl pair₀))).2
  have hdeg_m : ((m (.tkl pair₀) : ℝ) + H + 1) = ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) := by
    have hs := hdeg_split (m (.tkl pair₀))
    rw [Function.update_eq_self] at hs
    dsimp only [H]; rw [hs]; push_cast; ring
  rw [hdeg_m] at hres
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hres
  have hmnneg : ¬((m (.tkl pair₀) : ℤ) < 0) := by omega
  simp only [f, M, V, hN, ↓reduceIte, hmnneg, Int.toNat_natCast, Function.update_eq_self]
  rfl

private def zeroTklSet {n : ℕ} (T : Finset {p : Fin n × Fin n // p.1 < p.2})
    (m : BasisIdx n → ℕ) : BasisIdx n → ℕ
  | .tkl pair => if pair ∈ T then 0 else m (.tkl pair)
  | idx => m idx

private lemma zeroTklSet_empty {n : ℕ} (m : BasisIdx n → ℕ) :
    zeroTklSet ∅ m = m := by
  funext idx; cases idx <;> simp [zeroTklSet]

private lemma zeroTklSet_insert {n : ℕ} (T : Finset {p : Fin n × Fin n // p.1 < p.2})
    (pair₀ : {p : Fin n × Fin n // p.1 < p.2}) (m : BasisIdx n → ℕ) :
    zeroTklSet (insert pair₀ T) m = Function.update (zeroTklSet T m) (.tkl pair₀) 0 := by
  funext idx
  cases idx with
  | tkl pair => by_cases h : pair = pair₀ <;> simp [zeroTklSet, h]
  | tk _ | t | sk _ | s => simp [zeroTklSet]

private lemma sum_zeroTklSet_add_sum_mem {n : ℕ}
    (T : Finset {p : Fin n × Fin n // p.1 < p.2}) (m : BasisIdx n → ℕ) :
    (∑ pair ∈ T, m (.tkl pair)) + (∑ idx : BasisIdx n, zeroTklSet T m idx) =
      ∑ idx : BasisIdx n, m idx := by
  induction T using Finset.induction_on with
  | empty => simp [zeroTklSet_empty]
  | @insert pair₀ T hnot ih =>
    rw [Finset.sum_insert hnot, zeroTklSet_insert]
    have hdiff : (∑ idx : BasisIdx n, zeroTklSet T m idx) =
        m (.tkl pair₀) +
          ∑ idx : BasisIdx n, Function.update (zeroTklSet T m) (.tkl pair₀) 0 idx := by
      have hs1 := Finset.add_sum_erase Finset.univ (zeroTklSet T m) (Finset.mem_univ (.tkl pair₀))
      have hs0 := Finset.add_sum_erase Finset.univ
        (Function.update (zeroTklSet T m) (.tkl pair₀) 0) (Finset.mem_univ (.tkl pair₀))
      have hrest : (∑ idx ∈ Finset.univ.erase (.tkl pair₀),
          Function.update (zeroTklSet T m) (.tkl pair₀) 0 idx) =
          ∑ idx ∈ Finset.univ.erase (.tkl pair₀), zeroTklSet T m idx :=
        Finset.sum_congr rfl fun idx hidx ↦ by simp [(Finset.mem_erase.mp hidx).1]
      have hval : zeroTklSet T m (.tkl pair₀) = m (.tkl pair₀) := by simp [zeroTklSet, hnot]
      rw [Function.update_self, zero_add] at hs0
      rw [hval] at hs1
      linarith [hs1, hs0, hrest]
    linarith [ih, hdiff]

private lemma peel_tkl_finset {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (m : BasisIdx n → ℕ)
    (T : Finset {p : Fin n × Fin n // p.1 < p.2}) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h (basisProdEval β D h p q m) -
          (∏ pair ∈ T,
            stdGaussianMoment (m (.tkl pair)) *
              Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl pair)) *
            nuDisorderReplica (N := N) (S := S) β D h
              (basisProdEval β D h p q (zeroTklSet T m))
      else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr
      (isOrderNO_zero ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ))
    simp [hN, zeroTklSet_empty]
  | @insert pair₀ T hnot ih =>
    have hcoeff_ord : ∀ U : Finset {p : Fin n × Fin n // p.1 < p.2},
        isOrderNO ((∑ pair ∈ U, m (.tkl pair) : ℕ) : ℝ) (fun N ↦
          if 1 ≤ N then
            ∏ pair ∈ U, stdGaussianMoment (m (.tkl pair)) *
              Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl pair)
          else 0) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Nat.cast_zero]
        refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_const 1)
        simp [hN]
      | @insert x U hx ihU =>
        have hmul := isOrderNO_mul
          (isOrderNO_stdGaussianMoment_scaledVarA2 D h hβ0 hβ (m (.tkl x))) ihU
        have hdeg : ((m (.tkl x) : ℝ) + ((∑ pair ∈ U, m (.tkl pair) : ℕ) : ℝ)) =
            ((∑ pair ∈ insert x U, m (.tkl pair) : ℕ) : ℝ) := by
          rw [Finset.sum_insert hx]; push_cast; ring
        rw [hdeg] at hmul
        refine (isOrderNO_congr fun N hN ↦ ?_).mp hmul
        simp only [hN, ↓reduceIte, Finset.prod_insert hx]
    have hpeel := peel_one_tkl_pair D h hβ0 hβ (zeroTklSet T m) pair₀
    have hm_val : zeroTklSet T m (.tkl pair₀) = m (.tkl pair₀) := by simp [zeroTklSet, hnot]
    have hprod_step := isOrderNO_mul (hcoeff_ord T) hpeel
    have hdeg_tot : ((∑ pair ∈ T, m (.tkl pair) : ℕ) : ℝ) +
        ((∑ idx : BasisIdx n, zeroTklSet T m idx : ℕ) + 1 : ℝ) =
        ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) := by
      have hs : ((∑ pair ∈ T, m (.tkl pair) : ℕ) : ℝ) +
          ((∑ idx : BasisIdx n, zeroTklSet T m idx : ℕ) : ℝ) =
          ((∑ idx : BasisIdx n, m idx : ℕ) : ℝ) := by
        exact_mod_cast sum_zeroTklSet_add_sum_mem T m
      linarith
    rw [hdeg_tot] at hprod_step
    have htot := isOrderNO_add ih hprod_step
    refine (isOrderNO_congr fun N hN ↦ ?_).mp htot
    simp only [hN, ↓reduceIte, Finset.prod_insert hnot, hm_val, zeroTklSet_insert]
    ring

/-- General $T_{k, l}$ peel-off theorem (`\label{thm: general T12}`, lines 1333–1384):
for $\beta < \beta'$, every $T_{k, l}$ ($k < l$) decouples asymptotically as an independent
centered Gaussian variable with variance `scaledVarA2 N S β D h`. -/
theorem thm_general_T12 {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (m : BasisIdx n → ℕ) :
    isOrderNO ((∑ idx : BasisIdx n, m idx : ℕ) + 1 : ℝ) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ idx : BasisIdx n, basisEvalGen β D h p q idx g σ ^ m idx) -
          (∏ pair : {p : Fin n × Fin n // p.1 < p.2},
            stdGaussianMoment (m (.tkl pair)) *
              Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl pair)) *
            nuDisorderReplica (N := N) (S := S) β D h
              (fun g (σ : Fin n → Config N S) ↦
                (∏ k : Fin n, basisEvalGen β D h p q (.tk k) g σ ^ m (.tk k)) *
                  (∏ k : Fin n, basisEvalGen β D h p q (.sk k) g σ ^ m (.sk k)) *
                  basisEvalGen β D h p q .t g σ ^ m .t *
                  basisEvalGen β D h p q .s g σ ^ m .s)
      else 0) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hres := peel_tkl_finset D h hβ0 hβ' m Finset.univ
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hres
  simp only [hN, ↓reduceIte]
  have h1 : basisProdEval (N := N) (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) m =
      fun g (σ : Fin n → Config N S) ↦
        ∏ idx : BasisIdx n, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx g σ ^
          m idx :=
    funext fun g ↦ funext fun σ ↦ basisProdEval_def β D h _ _ m g σ
  have h2 : basisProdEval (N := N) (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (zeroTklSet Finset.univ m) =
      fun g (σ : Fin n → Config N S) ↦
        (∏ k : Fin n, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (.tk k) g σ ^
            m (.tk k)) *
          (∏ k : Fin n, basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) (.sk k) g σ ^
            m (.sk k)) *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .t g σ ^ m .t *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) .s g σ ^ m .s := by
    ext g σ
    rw [basisProdEval_nonTkl β D h (fixedPointP S β D h) (fixedPointQ S β D h)
      (m := zeroTklSet Finset.univ m) (fun pair ↦ by simp [zeroTklSet])]
    simp [zeroTklSet]
  rw [h1, h2]

/-- List-indexed form of `thm_general_T12` peeling off all `.tkl` factors from an arbitrary
`factors : List (BasisIdx n)`. -/
theorem thm_general_T12_list {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (factors : List (BasisIdx n)) :
    isOrderNO ((factors.length : ℝ) + 1) (fun N ↦
      if 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v : Fin factors.length, basisEvalGen β D h p q (factors.get v) g σ) -
          (∏ pair : {p : Fin n × Fin n // p.1 < p.2},
            stdGaussianMoment (factors.count (.tkl pair)) *
              Real.sqrt (scaledVarA2 N S β D h) ^ factors.count (.tkl pair)) *
            nuDisorderReplica (N := N) (S := S) β D h
              (fun g (σ : Fin n → Config N S) ↦
                (∏ k : Fin n, basisEvalGen β D h p q (.tk k) g σ ^ factors.count (.tk k)) *
                  (∏ k : Fin n, basisEvalGen β D h p q (.sk k) g σ ^ factors.count (.sk k)) *
                  basisEvalGen β D h p q .t g σ ^ factors.count .t *
                  basisEvalGen β D h p q .s g σ ^ factors.count .s)
      else 0) := by
  let m : BasisIdx n → ℕ := fun idx ↦ factors.count idx
  have hlen : (∑ idx : BasisIdx n, m idx) = factors.length := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin factors.length)))
      (t := (Finset.univ : Finset (BasisIdx n)))
      (f := fun v ↦ factors.get v) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl fun idx _ ↦ (card_filter_list_get factors idx).symm
  have h12 := thm_general_T12 D h hβ0 hβ m
  rw [hlen] at h12
  refine (isOrderNO_congr fun N hN ↦ ?_).mp h12
  simp only [hN, ↓reduceIte]
  congr 2; ext g σ
  exact (prod_list_get_eq_prod_count factors _).symm

end Papers.arxiv_2312_15774
