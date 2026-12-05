module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaïl Baaj, "Chebyshev distances
   associated to the second members of systems of Max-product/Lukasiewicz Fuzzy relational
   equations", arXiv:2302.08554 (v1), https://arxiv.org/abs/2302.08554v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08554.Formulas

/-!
# Worked Numerical Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes the six illustrative examples of Ismaïl Baaj, "Chebyshev distances
associated to the second members of systems of Max-product/Lukasiewicz Fuzzy relational
equations" (`arXiv:2302.08554v1`), providing concrete non-degenerate intended-domain
verifications of Theorems 1–5 and Corollaries 1–2:

1. **Example 1**: A consistent $3 \times 3$ system under both $T_P$ and
   $T_L$, verifying the exact potential greatest solutions $e_{T_P} = [61/94, 14/15, 73/76]^t$
   (rounded in the text to $[0.65, 0.93, 0.96]^t$) and $e_{T_L} = [0.67, 0.94, 0.97]^t$,
   consistency $A \Box_T^{\max} e_T = b$, and $\Delta = 0$.
2. **Example 2**: Consistency verification $F(c) = c$ for $c = [0.74, 0.66, 0.62]^t$ under both
   $T_P$ and $T_L$.
3. **Example 3**: Exact evaluation $\sigma_{GG}(0.2, 0.4, 0.3, 0.6) = 0.2$ and tightness
   $\underline{x}(0.2) = u \cdot (y \to_{GG} \overline{z}(0.2)) = 0.2$.
4. **Example 4**: Exact evaluation $\sigma_L(0.6, 0.4, 0.6, 0.3) = 0.15$ and tightness
   $\underline{x}(0.15) = \max(0, y \to_L \overline{z}(0.15) - u) = 0.25$.
5. **Example 5**: An inconsistent $4 \times 4$ $\max$-product system
   with exact Chebyshev distance $\Delta(T_P, A, b) = 36 / 85$ (rounded to $0.42$ in the text)
   and its greatest Chebyshev approximation $F_{T_P}(\overline{b}(\Delta))$.
6. **Example 6**: The same $4 \times 4$ system under $\max$-Łukasiewicz composition, with exact
   Chebyshev distance $\Delta(T_L, A, b) = 0.45$ and greatest Chebyshev approximation
   $F_{T_L}(\overline{b}(0.45)) = [0.85, 0.55, 0.65, 0.45]^t$.

## Main declarations

- `mkU`, `coe_mkU`: rational/real constructor for `unitInterval`.
- `example1A`, `example1b`, `example1_minResidProd_product`, `example1_minResidProd_lukasiewicz`,
  `example1_isConsistent_product`, `example1_isConsistent_lukasiewicz`,
  `example1_chebyshevDist_product_eq_zero`, `example1_chebyshevDist_lukasiewicz_eq_zero`:
  Example 1 consistency and $\Delta = 0$ checks.
- `example2c`, `example2_consistencyOp_product`, `example2_consistencyOp_lukasiewicz`,
  `example2_isConsistent_product`, `example2_isConsistent_lukasiewicz`:
  Example 2 fixed-point checks $F(c) = c$ and consistency conclusions.
- `example3_sigmaGG`, `example3_tightness`: Example 3 evaluation of $\sigma_{GG}$.
- `example4_sigmaL`, `example4_tightness`: Example 4 evaluation of $\sigma_L$.
- `example5A`, `example5b`, `example5_chebyshevDist_product`,
  `example5_chebyshevDist_product_approx`, `example5_not_isConsistent_product`,
  `example5_greatestApprox_eq`, `example5_greatestApprox_mem`:
  Example 5 inconsistent $\max$-product system.
- `example6_chebyshevDist_lukasiewicz`, `example6_not_isConsistent_lukasiewicz`,
  `example6_greatestApprox_eq`, `example6_greatestApprox_mem`: Example 6 inconsistent
  $\max$-Łukasiewicz system.

## Source correspondence

From `main.tex`:

- Example 1 (, lines 220–239): `example1A`, `example1b`,
  `example1_minResidProd_product`, `example1_minResidProd_lukasiewicz`,
  `example1_isConsistent_product`, `example1_isConsistent_lukasiewicz`,
  `example1_chebyshevDist_product_eq_zero`, `example1_chebyshevDist_lukasiewicz_eq_zero`.
- Example 2 (lines 295–298): `example2c`, `example2_consistencyOp_product`,
  `example2_consistencyOp_lukasiewicz`, `example2_isConsistent_product`,
  `example2_isConsistent_lukasiewicz`.
- Example 3 (lines 517–535): `example3_sigmaGG`, `example3_tightness`.
- Example 4 (lines 662–679): `example4_sigmaL`, `example4_tightness`.
- Example 5 (, lines 743–775): `example5A`, `example5b`,
  `example5_chebyshevDist_product`, `example5_chebyshevDist_product_approx`,
  `example5_not_isConsistent_product`, `example5_greatestApprox_eq`,
  `example5_greatestApprox_mem`.
- Example 6 (lines 832–850): `example6_chebyshevDist_lukasiewicz`,
  `example6_not_isConsistent_lukasiewicz`, `example6_greatestApprox_eq`,
  `example6_greatestApprox_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08554

open unitInterval

section WorkedExamples

/-- Helper constructor embedding a rational/real number $r \in [0, 1]$ into `unitInterval`. -/
def mkU (r : ℝ) (h0 : 0 ≤ r := by norm_num) (h1 : r ≤ 1 := by norm_num) : unitInterval :=
  ⟨r, h0, h1⟩

/-- Real coercion of `mkU r`. -/
@[simp]
lemma coe_mkU (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : (mkU r h0 h1 : ℝ) = r := rfl

/-! ### Example 1 and Example 2 -/

/-- The $3 \times 3$ matrix $A$ of Example 1. -/
noncomputable def example1A : Matrix (Fin 3) (Fin 3) unitInterval :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => mkU (31 / 100)
    | 0, 1 => mkU (49 / 100)
    | 0, 2 => mkU (76 / 100)
    | 1, 0 => mkU (34 / 100)
    | 1, 1 => mkU (90 / 100)
    | 1, 2 => mkU (15 / 100)
    | 2, 0 => mkU (94 / 100)
    | 2, 1 => mkU (47 / 100)
    | 2, 2 => mkU (5 / 100)

/-- The right-hand side vector $b = [0.73, 0.84, 0.61]^t$ of Example 1. -/
noncomputable def example1b : Fin 3 → unitInterval
  | 0 => mkU (73 / 100)
  | 1 => mkU (84 / 100)
  | 2 => mkU (61 / 100)

/-- Exact potential greatest solution $e_{T_P} = [61/94, 14/15, 73/76]^t$ for Example 1 under
$T_P$ (rounded in the paper to $[0.65, 0.93, 0.96]^t$). -/
theorem example1_minResidProd_product :
    minResidProd TNorm.product example1A example1b =
      fun j : Fin 3 ↦ match j with
        | 0 => mkU (61 / 94)
        | 1 => mkU (14 / 15)
        | 2 => mkU (73 / 76) := by
  funext j
  rw [minResidProd_apply_eq_inf']
  fin_cases j
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))).trans ?_
      rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
      split_ifs with h
      · rw [← Subtype.coe_le_coe] at h; simp [example1A, example1b] at h; norm_num at h
      · simp [example1A, example1b]; norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
          split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
            simp [example1A, example1b] at * <;> norm_num at *)
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans ?_
      rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
      split_ifs with h
      · rw [← Subtype.coe_le_coe] at h; simp [example1A, example1b] at h; norm_num at h
      · simp [example1A, example1b]; norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
          split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
            simp [example1A, example1b] at * <;> norm_num at *)
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans ?_
      rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
      split_ifs with h
      · rw [← Subtype.coe_le_coe] at h; simp [example1A, example1b] at h; norm_num at h
      · simp [example1A, example1b]; norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
          split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
            simp [example1A, example1b] at * <;> norm_num at *)

/-- Exact potential greatest solution $e_{T_L} = [0.67, 0.94, 0.97]^t$ for Example 1 under
$T_L$. -/
theorem example1_minResidProd_lukasiewicz :
    minResidProd TNorm.lukasiewicz example1A example1b =
      fun j : Fin 3 ↦ match j with
        | 0 => mkU (67 / 100)
        | 1 => mkU (94 / 100)
        | 2 => mkU (97 / 100) := by
  funext j
  rw [minResidProd_apply_eq_inf']
  fin_cases j
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))).trans ?_
      rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication]
      simp [example1A, example1b]; norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication];
          simp [example1A, example1b]; norm_num)
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans ?_
      rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication]
      simp [example1A, example1b]; norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication];
          simp [example1A, example1b]; norm_num)
  · apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans ?_
      rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication]
      simp [example1A, example1b]; norm_num
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication];
          simp [example1A, example1b]; norm_num)

/-- Consistency of $A \Box_{T_P}^{\max} x = b$ in Example 1. -/
theorem example1_isConsistent_product : IsConsistentMaxT TNorm.product example1A example1b := by
  rw [isConsistentMaxT_iff_maxTProd_minResidProd_eq TNorm.product TNorm.continuous_product,
    example1_minResidProd_product]
  funext i
  rw [maxTProd_apply_eq_sup']
  fin_cases i
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> simp [example1A, example1b] <;> norm_num
    · refine (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 3))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example1A, example1b]
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> simp [example1A, example1b] <;> norm_num
    · refine (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 3))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example1A, example1b]; norm_num
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> simp [example1A, example1b] <;> norm_num
    · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example1A, example1b]

/-- Consistency of $A \Box_{T_L}^{\max} x = b$ in Example 1. -/
theorem example1_isConsistent_lukasiewicz :
    IsConsistentMaxT TNorm.lukasiewicz example1A example1b := by
  rw [isConsistentMaxT_iff_maxTProd_minResidProd_eq TNorm.lukasiewicz TNorm.continuous_lukasiewicz,
    example1_minResidProd_lukasiewicz]
  funext i
  rw [maxTProd_apply_eq_sup']
  fin_cases i
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> (simp [TNorm.coe_lukasiewicz, example1A, example1b]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 3))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [TNorm.coe_lukasiewicz, example1A, example1b]; norm_num
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> (simp [TNorm.coe_lukasiewicz, example1A, example1b]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 3))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [TNorm.coe_lukasiewicz, example1A, example1b]; norm_num
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> (simp [TNorm.coe_lukasiewicz, example1A, example1b]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [TNorm.coe_lukasiewicz, example1A, example1b]; norm_num

/-- By Corollary 2, $\Delta(T_P, A, b) = 0$ in Example 1. -/
theorem example1_chebyshevDist_product_eq_zero :
    chebyshevDist TNorm.product example1A example1b = 0 :=
  (chebyshevDist_eq_zero_iff_isConsistentMaxT TNorm.product TNorm.continuous_product
    example1A example1b).mpr example1_isConsistent_product

/-- By Corollary 2, $\Delta(T_L, A, b) = 0$ in Example 1. -/
theorem example1_chebyshevDist_lukasiewicz_eq_zero :
    chebyshevDist TNorm.lukasiewicz example1A example1b = 0 :=
  (chebyshevDist_eq_zero_iff_isConsistentMaxT TNorm.lukasiewicz TNorm.continuous_lukasiewicz
    example1A example1b).mpr example1_isConsistent_lukasiewicz

/-- The consistent second member $c = [0.74, 0.66, 0.62]^t$ of Example 2. -/
noncomputable def example2c : Fin 3 → unitInterval
  | 0 => mkU (74 / 100)
  | 1 => mkU (66 / 100)
  | 2 => mkU (62 / 100)

/-- Example 2 fixed-point check $F_{T_P}(c) = c$. -/
theorem example2_consistencyOp_product :
    consistencyOp TNorm.product example1A example2c = example2c := by
  refine le_antisymm
    (consistencyOp_le TNorm.product TNorm.continuous_product example1A example2c) ?_
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true,
    consistencyOp_eq_maxTProd_minResidProd, maxTProd_apply_eq_sup']
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 3))).trans' ?_
    have hinf : mkU (74 / 76) ≤ minResidProd TNorm.product example1A example2c 2 := by
      rw [minResidProd_apply_eq_inf']
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
          split_ifs <;> simp [example1A, example2c] <;> norm_num)
    have hinf' : (74 / 76 : ℝ) ≤ (minResidProd TNorm.product example1A example2c 2 : ℝ) := hinf
    rw [← Subtype.coe_le_coe, TNorm.coe_product]
    have ha : (example1A 0 2 : ℝ) = 76 / 100 := by simp [example1A]
    have hc : (example2c 0 : ℝ) = 74 / 100 := by simp [example2c]
    rw [ha, hc]
    nlinarith
  · refine (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 3))).trans' ?_
    have hinf : mkU (66 / 90) ≤ minResidProd TNorm.product example1A example2c 1 := by
      rw [minResidProd_apply_eq_inf']
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
          split_ifs <;> simp [example1A, example2c] <;> norm_num)
    have hinf' : (66 / 90 : ℝ) ≤ (minResidProd TNorm.product example1A example2c 1 : ℝ) := hinf
    rw [← Subtype.coe_le_coe, TNorm.coe_product]
    have ha : (example1A 1 1 : ℝ) = 90 / 100 := by simp [example1A]
    have hc : (example2c 1 : ℝ) = 66 / 100 := by simp [example2c]
    rw [ha, hc]
    nlinarith
  · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3))).trans' ?_
    have hinf : mkU (62 / 94) ≤ minResidProd TNorm.product example1A example2c 0 := by
      rw [minResidProd_apply_eq_inf']
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
          split_ifs <;> simp [example1A, example2c] <;> norm_num)
    have hinf' : (62 / 94 : ℝ) ≤ (minResidProd TNorm.product example1A example2c 0 : ℝ) := hinf
    rw [← Subtype.coe_le_coe, TNorm.coe_product]
    have ha : (example1A 2 0 : ℝ) = 94 / 100 := by simp [example1A]
    have hc : (example2c 2 : ℝ) = 62 / 100 := by simp [example2c]
    rw [ha, hc]
    nlinarith

/-- Example 2 fixed-point check $F_{T_L}(c) = c$. -/
theorem example2_consistencyOp_lukasiewicz :
    consistencyOp TNorm.lukasiewicz example1A example2c = example2c := by
  refine le_antisymm
    (consistencyOp_le TNorm.lukasiewicz TNorm.continuous_lukasiewicz example1A example2c) ?_
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true,
    consistencyOp_eq_maxTProd_minResidProd, maxTProd_apply_eq_sup']
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 3))).trans' ?_
    have hinf : mkU (98 / 100) ≤ minResidProd TNorm.lukasiewicz example1A example2c 2 := by
      rw [minResidProd_apply_eq_inf']
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication];
          simp [example1A, example2c]; norm_num)
    have hinf' : (98 / 100 : ℝ) ≤ (minResidProd TNorm.lukasiewicz example1A example2c 2 : ℝ) := hinf
    rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
    have ha : (example1A 0 2 : ℝ) = 76 / 100 := by simp [example1A]
    have hc : (example2c 0 : ℝ) = 74 / 100 := by simp [example2c]
    rw [ha, hc]
    exact le_max_of_le_right (by linarith)
  · refine (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 3))).trans' ?_
    have hinf : mkU (76 / 100) ≤ minResidProd TNorm.lukasiewicz example1A example2c 1 := by
      rw [minResidProd_apply_eq_inf']
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication];
          simp [example1A, example2c]; norm_num)
    have hinf' : (76 / 100 : ℝ) ≤ (minResidProd TNorm.lukasiewicz example1A example2c 1 : ℝ) := hinf
    rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
    have ha : (example1A 1 1 : ℝ) = 90 / 100 := by simp [example1A]
    have hc : (example2c 1 : ℝ) = 66 / 100 := by simp [example2c]
    rw [ha, hc]
    exact le_max_of_le_right (by linarith)
  · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3))).trans' ?_
    have hinf : mkU (68 / 100) ≤ minResidProd TNorm.lukasiewicz example1A example2c 0 := by
      rw [minResidProd_apply_eq_inf']
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;>
        (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication];
          simp [example1A, example2c]; norm_num)
    have hinf' : (68 / 100 : ℝ) ≤ (minResidProd TNorm.lukasiewicz example1A example2c 0 : ℝ) := hinf
    rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
    have ha : (example1A 2 0 : ℝ) = 94 / 100 := by simp [example1A]
    have hc : (example2c 2 : ℝ) = 62 / 100 := by simp [example2c]
    rw [ha, hc]
    exact le_max_of_le_right (by linarith)

/-- Example 2 consistency conclusion for $A \Box_{T_P}^{\max} x = c$. -/
theorem example2_isConsistent_product :
    IsConsistentMaxT TNorm.product example1A example2c :=
  (consistencyOp_eq_self_iff_isConsistentMaxT TNorm.product TNorm.continuous_product
    example1A example2c).mp example2_consistencyOp_product

/-- Example 2 consistency conclusion for $A \Box_{T_L}^{\max} x = c$. -/
theorem example2_isConsistent_lukasiewicz :
    IsConsistentMaxT TNorm.lukasiewicz example1A example2c :=
  (consistencyOp_eq_self_iff_isConsistentMaxT TNorm.lukasiewicz TNorm.continuous_lukasiewicz
    example1A example2c).mp example2_consistencyOp_lukasiewicz

/-! ### Example 3 and Example 4 -/

/-- Example 3: $\sigma_{GG}(0.2, 0.4, 0.3, 0.6) = 0.2$. -/
theorem example3_sigmaGG :
    sigmaGG (mkU (2 / 10)) (mkU (4 / 10)) (mkU (3 / 10)) (mkU (6 / 10)) = mkU (2 / 10) := by
  apply Subtype.ext
  simp only [coe_sigmaGG, phiGG_def, posPart_def, mkU]
  norm_num

/-- Example 3 tightness:
$\underline{0.4}(0.2) = 0.2 \cdot (0.3 \to_{GG} \overline{0.6}(0.2)) = 0.2$. -/
theorem example3_tightness :
    (lowerShift (mkU (4 / 10)) (mkU (2 / 10)) : ℝ) =
      (mkU (2 / 10) : ℝ) *
        (goguenImplication (mkU (3 / 10)) (upperShift (mkU (6 / 10)) (mkU (2 / 10))) : ℝ) := by
  rw [goguenImplication_eq_ite]
  split_ifs with h
  · simp [coe_lowerShift]; norm_num
  · exact absurd (Subtype.coe_le_coe.mp (by simp [coe_upperShift]; norm_num)) h

/-- Example 4: $\sigma_L(0.6, 0.4, 0.6, 0.3) = 0.15$. -/
theorem example4_sigmaL :
    sigmaL (mkU (6 / 10)) (mkU (4 / 10)) (mkU (6 / 10)) (mkU (3 / 10)) = mkU (15 / 100) := by
  apply Subtype.ext
  simp only [coe_sigmaL, posPart_def, mkU]
  norm_num

/-- Example 4 tightness:
$\underline{0.4}(0.15) = \max(0, 0.6 \to_L \overline{0.3}(0.15) - 0.6) = 0.25$. -/
theorem example4_tightness :
    (lowerShift (mkU (4 / 10)) (mkU (15 / 100)) : ℝ) =
      max 0
        ((lukasiewiczImplication (mkU (6 / 10))
          (upperShift (mkU (3 / 10)) (mkU (15 / 100))) : ℝ) - (mkU (6 / 10) : ℝ)) := by
  simp only [coe_lowerShift, coe_lukasiewiczImplication, coe_upperShift, mkU]
  norm_num

/-! ### Example 5 and Example 6 -/

/-- The $4 \times 4$ Pedrycz–Cuninghame-Green–Cechlárová matrix $A$ of Examples 5–6. -/
noncomputable def example5A : Matrix (Fin 4) (Fin 4) unitInterval :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => mkU 1
    | 0, 1 => mkU (4 / 10)
    | 0, 2 => mkU (5 / 10)
    | 0, 3 => mkU (7 / 10)
    | 1, 0 => mkU (7 / 10)
    | 1, 1 => mkU (5 / 10)
    | 1, 2 => mkU (3 / 10)
    | 1, 3 => mkU (5 / 10)
    | 2, 0 => mkU (2 / 10)
    | 2, 1 => mkU 1
    | 2, 2 => mkU 1
    | 2, 3 => mkU (6 / 10)
    | 3, 0 => mkU (4 / 10)
    | 3, 1 => mkU (5 / 10)
    | 3, 2 => mkU (5 / 10)
    | 3, 3 => mkU (8 / 10)

/-- The right-hand side vector $b = [0.4, 1, 0.2, 0]^t$ of Examples 5–6. -/
noncomputable def example5b : Fin 4 → unitInterval
  | 0 => mkU (4 / 10)
  | 1 => mkU 1
  | 2 => mkU (2 / 10)
  | 3 => mkU 0

/-- Exact Chebyshev distance $\Delta(T_P, A, b) = 36 / 85$ in Example 5 (reported rounded to two
decimal places as $0.42$ in the paper). -/
theorem example5_chebyshevDist_product :
    chebyshevDist TNorm.product example5A example5b = mkU (36 / 85) := by
  rw [chebyshevDist_product_eq]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, phiGG_def, posPart_def]; norm_num)
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, phiGG_def, posPart_def]; norm_num)
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, phiGG_def, posPart_def]; norm_num)
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, phiGG_def, posPart_def]; norm_num)
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 4)))
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    fin_cases j
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, phiGG_def, posPart_def]; norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, phiGG_def, posPart_def]; norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, phiGG_def, posPart_def]; norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (3 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, phiGG_def, posPart_def]; norm_num

/-- Two-decimal-place approximation bound $|\Delta(T_P, A, b) - 0.42| < 0.005$ in Example 5. -/
theorem example5_chebyshevDist_product_approx :
    |(chebyshevDist TNorm.product example5A example5b : ℝ) - 42 / 100| < 5 / 1000 := by
  rw [example5_chebyshevDist_product]
  simp only [coe_mkU]
  norm_num

/-- Non-vacuity witness: Example 5 is a genuine inconsistent $\max$-product system
($\Delta > 0$). -/
theorem example5_not_isConsistent_product :
    ¬ IsConsistentMaxT TNorm.product example5A example5b := by
  rw [← chebyshevDist_eq_zero_iff_isConsistentMaxT TNorm.product TNorm.continuous_product,
    example5_chebyshevDist_product, Subtype.ext_iff]
  simp

/-- The greatest Chebyshev approximation $F_{T_P}(\overline{b}(\Delta))$ in Example 5 belongs to
$\mathcal{C}_b$. -/
theorem example5_greatestApprox_mem :
    consistencyOp TNorm.product example5A
        (upperShiftVec example5b (chebyshevDist TNorm.product example5A example5b)) ∈
      chebyshevApproxSet TNorm.product example5A example5b :=
  consistencyOp_upperShiftVec_chebyshevDist_mem TNorm.product TNorm.continuous_product
    example5A example5b

/-- Exact greatest Chebyshev approximation
$F_{T_P}(\overline{b}(36/85)) = [70/85, 49/85, 53/85, 36/85]^t$ in Example 5
(reported rounded to two decimal places as $[0.82, 0.57, 0.62, 0.42]^t$ in the paper). -/
theorem example5_greatestApprox_eq :
    consistencyOp TNorm.product example5A
        (upperShiftVec example5b (chebyshevDist TNorm.product example5A example5b)) =
      fun i : Fin 4 ↦ match i with
        | 0 => mkU (70 / 85)
        | 1 => mkU (49 / 85)
        | 2 => mkU (53 / 85)
        | 3 => mkU (36 / 85) := by
  rw [example5_chebyshevDist_product]
  have hcol : minResidProd TNorm.product example5A
      (upperShiftVec example5b (mkU (36 / 85))) =
      fun j : Fin 4 ↦ match j with
        | 0 => mkU (70 / 85)
        | 1 => mkU (53 / 85)
        | 2 => mkU (53 / 85)
        | 3 => mkU (45 / 85) := by
    funext j
    rw [minResidProd_apply_eq_inf']
    fin_cases j
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
        split_ifs with h
        · rw [← Subtype.coe_le_coe] at h
          simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at h
          norm_num at h
        · simp [example5A, example5b, upperShiftVec_apply, coe_upperShift]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
            split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
              simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at * <;>
              norm_num at *)
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
        split_ifs with h
        · rw [← Subtype.coe_le_coe] at h
          simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at h
          norm_num at h
        · simp [example5A, example5b, upperShiftVec_apply, coe_upperShift]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
            split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
              simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at * <;>
              norm_num at *)
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
        split_ifs with h
        · rw [← Subtype.coe_le_coe] at h
          simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at h
          norm_num at h
        · simp [example5A, example5b, upperShiftVec_apply, coe_upperShift]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
            split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
              simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at * <;>
              norm_num at *)
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (3 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite]
        split_ifs with h
        · rw [← Subtype.coe_le_coe] at h
          simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at h
          norm_num at h
        · simp [example5A, example5b, upperShiftVec_apply, coe_upperShift]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, product_resid_eq_goguen, goguenImplication_eq_ite];
            split_ifs with h <;> rw [← Subtype.coe_le_coe] at h <;>
              simp [example5A, example5b, upperShiftVec_apply, coe_upperShift] at * <;>
              norm_num at *)
  rw [consistencyOp_eq_maxTProd_minResidProd, hcol]
  funext i
  rw [maxTProd_apply_eq_sup']
  fin_cases i
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> simp [example5A] <;> norm_num
    · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example5A]
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> (simp [example5A]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example5A]; norm_num
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> simp [example5A] <;> norm_num
    · refine (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example5A]
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases j <;> (simp [example5A]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (3 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe]
      simp [example5A]; norm_num

/-- Exact Chebyshev distance $\Delta(T_L, A, b) = 0.45$ in Example 6. -/
theorem example6_chebyshevDist_lukasiewicz :
    chebyshevDist TNorm.lukasiewicz example5A example5b = mkU (45 / 100) := by
  rw [chebyshevDist_lukasiewicz_eq]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, posPart_def]; norm_num)
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, posPart_def]; norm_num)
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, posPart_def]; norm_num)
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [← Subtype.coe_le_coe]
      fin_cases k <;> (simp [example5A, example5b, posPart_def]; norm_num)
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 4)))
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    fin_cases j
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, posPart_def]; norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, posPart_def]; norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (2 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, posPart_def]; norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (3 : Fin 4)))
      rw [← Subtype.coe_le_coe]
      simp [example5A, example5b, posPart_def]; norm_num

/-- Non-vacuity witness: Example 6 is a genuine inconsistent $\max$-Łukasiewicz system
($\Delta = 0.45 > 0$). -/
theorem example6_not_isConsistent_lukasiewicz :
    ¬ IsConsistentMaxT TNorm.lukasiewicz example5A example5b := by
  rw [← chebyshevDist_eq_zero_iff_isConsistentMaxT TNorm.lukasiewicz TNorm.continuous_lukasiewicz,
    example6_chebyshevDist_lukasiewicz, Subtype.ext_iff]
  simp

/-- Exact greatest Chebyshev approximation
$F_{T_L}(\overline{b}(0.45)) = [0.85, 0.55, 0.65, 0.45]^t$ in Example 6. -/
theorem example6_greatestApprox_eq :
    consistencyOp TNorm.lukasiewicz example5A
        (upperShiftVec example5b (chebyshevDist TNorm.lukasiewicz example5A example5b)) =
      fun i : Fin 4 ↦ match i with
        | 0 => mkU (85 / 100)
        | 1 => mkU (55 / 100)
        | 2 => mkU (65 / 100)
        | 3 => mkU (45 / 100) := by
  rw [example6_chebyshevDist_lukasiewicz]
  have hcol : minResidProd TNorm.lukasiewicz example5A
      (upperShiftVec example5b (mkU (45 / 100))) =
      fun j : Fin 4 ↦ match j with
        | 0 => mkU (85 / 100)
        | 1 => mkU (65 / 100)
        | 2 => mkU (65 / 100)
        | 3 => mkU (65 / 100) := by
    funext j
    rw [minResidProd_apply_eq_inf']
    fin_cases j
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
          upperShiftVec_apply, coe_upperShift]
        simp [example5A, example5b]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
            upperShiftVec_apply, coe_upperShift]; simp [example5A, example5b]; norm_num)
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
          upperShiftVec_apply, coe_upperShift]
        simp [example5A, example5b]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
            upperShiftVec_apply, coe_upperShift]; simp [example5A, example5b]; norm_num)
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
          upperShiftVec_apply, coe_upperShift]
        simp [example5A, example5b]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
            upperShiftVec_apply, coe_upperShift]; simp [example5A, example5b]; norm_num)
    · apply le_antisymm
      · refine (Finset.inf'_le _ (Finset.mem_univ (3 : Fin 4))).trans ?_
        rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
          upperShiftVec_apply, coe_upperShift]
        simp [example5A, example5b]; norm_num
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        fin_cases k <;>
          (rw [← Subtype.coe_le_coe, lukasiewicz_resid_eq_lukasiewicz, coe_lukasiewiczImplication,
            upperShiftVec_apply, coe_upperShift]; simp [example5A, example5b]; norm_num)
  rw [consistencyOp_eq_maxTProd_minResidProd, hcol]
  funext i
  rw [maxTProd_apply_eq_sup']
  fin_cases i
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      fin_cases j <;> (simp [example5A]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      simp [example5A]
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      fin_cases j <;> (simp [example5A]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      simp [example5A]; norm_num
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      fin_cases j <;> (simp [example5A]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      simp [example5A]
  · apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      fin_cases j <;> (simp [example5A]; norm_num)
    · refine (Finset.le_sup' _ (Finset.mem_univ (3 : Fin 4))).trans' ?_
      rw [← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
      simp [example5A]; norm_num

/-- The greatest Chebyshev approximation in Example 6 belongs to $\mathcal{C}_b$. -/
theorem example6_greatestApprox_mem :
    consistencyOp TNorm.lukasiewicz example5A
        (upperShiftVec example5b (chebyshevDist TNorm.lukasiewicz example5A example5b)) ∈
      chebyshevApproxSet TNorm.lukasiewicz example5A example5b :=
  consistencyOp_upperShiftVec_chebyshevDist_mem TNorm.lukasiewicz TNorm.continuous_lukasiewicz
    example5A example5b

end WorkedExamples

end Papers.arxiv_2302_08554
