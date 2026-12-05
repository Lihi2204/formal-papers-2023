module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.NestedDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Two-Level Log-Sum-Exp Partition Functions and Nested Parisi Cascades

Formalizes the finite-state two-level log-sum-exp partition function, Gibbs probability weights,
nested Parisi log-moment and power-ratio cascades, multi-replica Gibbs expectation operators,
Lipschitz continuity and Gaussian integrability bounds, and uniform constant-shift invariance and
equivariance identities on configuration index pairs `Fin l × Fin l` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.innerExp`, `Papers.arxiv_2311_18106.rowPart`,
  `Papers.arxiv_2311_18106.liftedZ`, `Papers.arxiv_2311_18106.liftedLogZ`,
  `Papers.arxiv_2311_18106.gamma0`, `Papers.arxiv_2311_18106.gamma0SameRow`,
  `Papers.arxiv_2311_18106.gamma0PairPaper`: two-level partition function and Gibbs weights.
- `Papers.arxiv_2311_18106.liftedCascade`, `Papers.arxiv_2311_18106.liftedZeta`,
  `Papers.arxiv_2311_18106.liftedZeta_eq_exp_mul_liftedCascade`,
  `Papers.arxiv_2311_18106.inv_mul_log_liftedZeta_eq_liftedCascade`,
  `Papers.arxiv_2311_18106.liftedExpect`, `Papers.arxiv_2311_18106.liftedExpectSameRow`,
  `Papers.arxiv_2311_18106.liftedExpectSameRowPaper`,
  `Papers.arxiv_2311_18106.liftedExpectPair`, `Papers.arxiv_2311_18106.liftedExpect2`,
  `Papers.arxiv_2311_18106.liftedZDerivTerm`: nested Parisi cascades, multi-replica Gibbs
  expectation operators, and amplitude-derivative terms.
- `Papers.arxiv_2311_18106.liftedLogZ_add_const`,
  `Papers.arxiv_2311_18106.gamma0_add_const`,
  `Papers.arxiv_2311_18106.gamma0SameRow_add_const`,
  `Papers.arxiv_2311_18106.liftedCascade_add_const`,
  `Papers.arxiv_2311_18106.liftedZeta_add_const`,
  `Papers.arxiv_2311_18106.liftedExpect_add_const`: uniform constant-shift invariance and
  equivariance identities for scalar-channel decoupling.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`):
- Section 3, Theorem 1, Eqs.,,,,,.
- Section 3, Corollary 1, Eqs.,,.

## Formalization Notes

- In Eq., line 1663 writes $\gamma_{02}^{(r)} = \prod_{k=r}^1
  \Phi_{\mathcal{U}_k}(\gamma_0(i_1, i_2) \times \gamma_0(i_1, p_2))$. Differentiating
  $\gamma_0(i_1, i_2)$ with respect to $D_0^{(i_1, p_2)}$ produces the within-row conditional pair
  weight $\tilde{\gamma}_{02}(i_1, i_2, p_2) =
  \frac{(C^{(i_1)})^s}{Z} \frac{A^{(i_1, i_2)}}{C^{(i_1)}} \frac{A^{(i_1, p_2)}}{C^{(i_1)}}$
  (`gamma0SameRow`, `liftedExpectSameRow`), whereas the literal product (`gamma0PairPaper`,
  `liftedExpectSameRowPaper`) carries an extra factor $(C^{(i_1)})^s / Z$. Both operators are
  formalized here.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

section BaseTwoLevelGibbs

/-- Boltzmann factor $A^{(i_1, i_2)} = \exp(\beta D(i_1, i_2))$. -/
noncomputable def innerExp {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) : ℝ :=
  Real.exp (β * D (i₁, i₂))
lemma innerExp_def {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    innerExp β D i₁ i₂ = Real.exp (β * D (i₁, i₂)) := rfl
/-- Row partition sum $C^{(i_1)} = \sum_{i_2} \exp(\beta D(i_1, i_2))$. -/
noncomputable def rowPart {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (i₁ : Fin l) : ℝ :=
  ∑ i₂ : Fin l, innerExp β D i₁ i₂
lemma rowPart_def {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (i₁ : Fin l) :
    rowPart β D i₁ = ∑ i₂ : Fin l, innerExp β D i₁ i₂ := rfl
/-- Two-level lifted partition function $Z = \sum_{i_1} (C^{(i_1)})^s$. -/
noncomputable def liftedZ {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) : ℝ :=
  ∑ i₁ : Fin l, (rowPart β D i₁) ^ s
lemma liftedZ_def {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) :
    liftedZ β s D = ∑ i₁ : Fin l, (rowPart β D i₁) ^ s := rfl
/-- Logarithm $\log Z$ of the two-level lifted partition function. -/
noncomputable def liftedLogZ {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) : ℝ :=
  Real.log (liftedZ β s D)
lemma liftedLogZ_def {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) :
    liftedLogZ β s D = Real.log (liftedZ β s D) := rfl
/-- Base two-level Gibbs probability weight $\gamma_0(i_1, i_2)$. -/
noncomputable def gamma0 {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) : ℝ :=
  (rowPart β D i₁) ^ s / liftedZ β s D * (innerExp β D i₁ i₂ / rowPart β D i₁)
lemma gamma0_def {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    gamma0 β s D i₁ i₂ =
      (rowPart β D i₁) ^ s / liftedZ β s D * (innerExp β D i₁ i₂ / rowPart β D i₁) := rfl
/-- Within-row conditional pair Gibbs weight $\tilde{\gamma}_{02}(i_1, i_2, p_2)$. -/
noncomputable def gamma0SameRow {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ p₂ : Fin l) : ℝ :=
  (rowPart β D i₁) ^ s / liftedZ β s D *
    (innerExp β D i₁ i₂ / rowPart β D i₁) * (innerExp β D i₁ p₂ / rowPart β D i₁)
lemma gamma0SameRow_def {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ p₂ : Fin l) :
    gamma0SameRow β s D i₁ i₂ p₂ = (rowPart β D i₁) ^ s / liftedZ β s D *
      (innerExp β D i₁ i₂ / rowPart β D i₁) * (innerExp β D i₁ p₂ / rowPart β D i₁) := rfl
/-- Literal product weight $\gamma_0(i_1, i_2) \gamma_0(i_1, p_2)$ on same-row pairs. -/
noncomputable def gamma0PairPaper {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ)
    (i₁ i₂ p₂ : Fin l) : ℝ := gamma0 β s D i₁ i₂ * gamma0 β s D i₁ p₂
lemma gamma0PairPaper_def {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ p₂ : Fin l) :
    gamma0PairPaper β s D i₁ i₂ p₂ = gamma0 β s D i₁ i₂ * gamma0 β s D i₁ p₂ := rfl
lemma gamma0SameRow_eq_gamma0_mul {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ p₂ : Fin l) :
    gamma0SameRow β s D i₁ i₂ p₂ =
      gamma0 β s D i₁ i₂ * (innerExp β D i₁ p₂ / rowPart β D i₁) := rfl

lemma innerExp_pos {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    0 < innerExp β D i₁ i₂ := Real.exp_pos _
lemma rowPart_pos {l : ℕ} [NeZero l] (β : ℝ) (D : Fin l × Fin l → ℝ) (i₁ : Fin l) :
    0 < rowPart β D i₁ := Finset.sum_pos (fun i₂ _ ↦ innerExp_pos β D i₁ i₂) Finset.univ_nonempty
lemma liftedZ_pos {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) : 0 < liftedZ β s D :=
  Finset.sum_pos (fun i₁ _ ↦ Real.rpow_pos_of_pos (rowPart_pos β D i₁) s) Finset.univ_nonempty
lemma gamma0_pos {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    0 < gamma0 β s D i₁ i₂ :=
  mul_pos (div_pos (Real.rpow_pos_of_pos (rowPart_pos β D i₁) s) (liftedZ_pos β s D))
    (div_pos (innerExp_pos β D i₁ i₂) (rowPart_pos β D i₁))
lemma gamma0_nonneg {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    0 ≤ gamma0 β s D i₁ i₂ := (gamma0_pos β s D i₁ i₂).le
lemma gamma0SameRow_nonneg {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ)
    (i₁ i₂ p₂ : Fin l) : 0 ≤ gamma0SameRow β s D i₁ i₂ p₂ :=
  mul_nonneg (gamma0_nonneg β s D i₁ i₂)
    (div_nonneg (innerExp_pos β D i₁ p₂).le (rowPart_pos β D i₁).le)
lemma gamma0PairPaper_nonneg {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ)
    (i₁ i₂ p₂ : Fin l) : 0 ≤ gamma0PairPaper β s D i₁ i₂ p₂ :=
  mul_nonneg (gamma0_nonneg β s D i₁ i₂) (gamma0_nonneg β s D i₁ p₂)

lemma sum_gamma0_row {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ : Fin l) :
    ∑ i₂ : Fin l, gamma0 β s D i₁ i₂ = (rowPart β D i₁) ^ s / liftedZ β s D := by
  simp only [gamma0_def, ← Finset.mul_sum, ← Finset.sum_div]
  rw [← rowPart_def, div_self (rowPart_pos β D i₁).ne', mul_one]
lemma sum_gamma0_eq_one {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) :
    ∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_gamma0_row, ← Finset.sum_div, ← liftedZ_def]
  exact div_self (liftedZ_pos β s D).ne'
lemma sum_gamma0SameRow_p2 {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ = gamma0 β s D i₁ i₂ := by
  simp only [gamma0SameRow_eq_gamma0_mul, ← Finset.mul_sum, ← Finset.sum_div, ← rowPart_def]
  rw [div_self (rowPart_pos β D i₁).ne', mul_one]
lemma sum_gamma0SameRow_eq_one {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) :
    ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ = 1 := by
  simp_rw [sum_gamma0SameRow_p2]
  have h := sum_gamma0_eq_one β s D; rwa [Fintype.sum_prod_type] at h
lemma sum_gamma0PairPaper_le_one {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) :
    ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂ ≤ 1 := by
  have hrow (i₁ : Fin l) : (rowPart β D i₁) ^ s / liftedZ β s D ≤ 1 := by
    rw [div_le_one (liftedZ_pos β s D), liftedZ_def]
    exact Finset.single_le_sum (fun j _ ↦ (Real.rpow_pos_of_pos (rowPart_pos β D j) s).le)
      (Finset.mem_univ i₁)
  refine (Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
    Finset.sum_le_sum fun p₂ _ ↦ ?_).trans_eq (sum_gamma0SameRow_eq_one β s D)
  rw [gamma0PairPaper_def, gamma0SameRow_eq_gamma0_mul, gamma0_def β s D i₁ p₂, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (gamma0_nonneg β s D i₁ i₂) (hrow i₁))
    (div_nonneg (innerExp_pos β D i₁ p₂).le (rowPart_pos β D i₁).le)

lemma innerExp_add_const {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) (i₁ i₂ : Fin l) :
    innerExp β (fun p ↦ D p + c) i₁ i₂ = Real.exp (β * c) * innerExp β D i₁ i₂ := by
  simp only [innerExp_def, mul_add, Real.exp_add, mul_comm (Real.exp (β * D (i₁, i₂)))]
lemma rowPart_add_const {l : ℕ} (β : ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) (i₁ : Fin l) :
    rowPart β (fun p ↦ D p + c) i₁ = Real.exp (β * c) * rowPart β D i₁ := by
  simp only [rowPart_def, innerExp_add_const, ← Finset.mul_sum]
lemma liftedZ_add_const {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedZ β s (fun p ↦ D p + c) = Real.exp (s * β * c) * liftedZ β s D := by
  simp only [liftedZ_def, rowPart_add_const, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have hrow : 0 ≤ rowPart β D i₁ := Finset.sum_nonneg fun i₂ _ ↦ (innerExp_pos β D i₁ i₂).le
  rw [Real.mul_rpow (Real.exp_pos _).le hrow,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2; ring
/-- Adding a uniform constant `c` to the base energy table shifts `liftedLogZ` by `s * β * c`. -/
lemma liftedLogZ_add_const {l : ℕ} [NeZero l] (β s : ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedLogZ β s (fun p ↦ D p + c) = liftedLogZ β s D + s * β * c := by
  rw [liftedLogZ_def, liftedLogZ_def, liftedZ_add_const,
    Real.log_mul (Real.exp_ne_zero _) (liftedZ_pos β s D).ne', Real.log_exp, add_comm]
/-- Invariance of the base two-level Gibbs weight `gamma0` under uniform constant shifts. -/
lemma gamma0_add_const {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) (i₁ i₂ : Fin l) :
    gamma0 β s (fun p ↦ D p + c) i₁ i₂ = gamma0 β s D i₁ i₂ := by
  have hrow : 0 ≤ rowPart β D i₁ := Finset.sum_nonneg fun j _ ↦ (innerExp_pos β D i₁ j).le
  have hexp_s : (Real.exp (β * c)) ^ s = Real.exp (s * β * c) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  rw [gamma0_def, gamma0_def, rowPart_add_const, liftedZ_add_const, innerExp_add_const,
    Real.mul_rpow (Real.exp_pos _).le hrow, hexp_s,
    mul_div_mul_left _ _ (Real.exp_ne_zero _), mul_div_mul_left _ _ (Real.exp_ne_zero _)]
/-- Invariance of the within-row pair weight `gamma0SameRow` under uniform constant shifts. -/
lemma gamma0SameRow_add_const {l : ℕ} (β s : ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ)
    (i₁ i₂ p₂ : Fin l) :
    gamma0SameRow β s (fun p ↦ D p + c) i₁ i₂ p₂ = gamma0SameRow β s D i₁ i₂ p₂ := by
  rw [gamma0SameRow_eq_gamma0_mul, gamma0SameRow_eq_gamma0_mul, gamma0_add_const,
    innerExp_add_const, rowPart_add_const, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Global Lipschitz bound for `liftedLogZ` with respect to the sup norm on `Fin l × Fin l → ℝ`. -/
lemma abs_liftedLogZ_sub_le {l : ℕ} [NeZero l] (β s : ℝ) (D₁ D₂ : Fin l × Fin l → ℝ) :
    |liftedLogZ β s D₁ - liftedLogZ β s D₂| ≤ |s * β| * ‖D₁ - D₂‖ := by
  have hsub (A B : Fin l × Fin l → ℝ) :
      liftedLogZ β s A - liftedLogZ β s B ≤ |s * β| * ‖A - B‖ := by
    have hpt (i₁ i₂ : Fin l) : |β * A (i₁, i₂) - β * B (i₁, i₂)| ≤ |β| * ‖A - B‖ := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _) ▸ norm_le_pi_norm (A - B) (i₁, i₂)) (abs_nonneg β)
    have hrow_hi (i₁ : Fin l) : rowPart β A i₁ ≤ Real.exp (|β| * ‖A - B‖) * rowPart β B i₁ := by
      rw [rowPart_def, rowPart_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i₂ _ ↦ ?_
      rw [innerExp_def, innerExp_def, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(le_abs_self _).trans (hpt i₁ i₂)])
    have hrow_lo (i₁ : Fin l) : Real.exp (-(|β| * ‖A - B‖)) * rowPart β B i₁ ≤ rowPart β A i₁ := by
      rw [rowPart_def, rowPart_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i₂ _ ↦ ?_
      rw [innerExp_def, innerExp_def, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le (hpt i₁ i₂)])
    have hrpow (i₁ : Fin l) :
        (rowPart β A i₁) ^ s ≤ Real.exp (|s * β| * ‖A - B‖) * (rowPart β B i₁) ^ s := by
      rcases le_or_gt 0 s with hs | hs
      · refine (Real.rpow_le_rpow (rowPart_pos β A i₁).le (hrow_hi i₁) hs).trans_eq ?_
        rw [Real.mul_rpow (Real.exp_pos _).le (rowPart_pos β B i₁).le,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, abs_mul, abs_of_nonneg hs]; ring_nf
      · refine (Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) (rowPart_pos β B i₁))
          (hrow_lo i₁) hs.le).trans_eq ?_
        rw [Real.mul_rpow (Real.exp_pos _).le (rowPart_pos β B i₁).le,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, abs_mul, abs_of_neg hs]; ring_nf
    have hZ : liftedZ β s A ≤ Real.exp (|s * β| * ‖A - B‖) * liftedZ β s B := by
      rw [liftedZ_def, liftedZ_def, Finset.mul_sum]; exact Finset.sum_le_sum fun i₁ _ ↦ hrpow i₁
    have hlog := Real.log_le_log (liftedZ_pos β s A) hZ
    rw [Real.log_mul (Real.exp_ne_zero _) (liftedZ_pos β s B).ne', Real.log_exp] at hlog
    rw [liftedLogZ_def, liftedLogZ_def]; linarith
  exact abs_sub_le_iff.mpr ⟨hsub D₁ D₂, by simpa [norm_sub_rev] using hsub D₂ D₁⟩

@[fun_prop] lemma continuous_innerExp {l : ℕ} (β : ℝ) (i₁ i₂ : Fin l) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ innerExp β D i₁ i₂) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_apply (i₁, i₂)))
@[fun_prop] lemma continuous_rowPart {l : ℕ} (β : ℝ) (i₁ : Fin l) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ rowPart β D i₁) :=
  continuous_finsetSum _ fun i₂ _ ↦ continuous_innerExp β i₁ i₂
@[fun_prop] lemma continuous_liftedZ {l : ℕ} [NeZero l] (β s : ℝ) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ liftedZ β s D) :=
  continuous_finsetSum _ fun i₁ _ ↦
    (continuous_rowPart β i₁).rpow_const fun D ↦ Or.inl (rowPart_pos β D i₁).ne'
@[fun_prop] lemma continuous_liftedLogZ {l : ℕ} [NeZero l] (β s : ℝ) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ liftedLogZ β s D) :=
  (continuous_liftedZ β s).log fun D ↦ (liftedZ_pos β s D).ne'
@[fun_prop] lemma continuous_gamma0 {l : ℕ} [NeZero l] (β s : ℝ) (i₁ i₂ : Fin l) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ gamma0 β s D i₁ i₂) :=
  (Continuous.div ((continuous_rowPart β i₁).rpow_const fun D ↦ Or.inl (rowPart_pos β D i₁).ne')
    (continuous_liftedZ β s) fun D ↦ (liftedZ_pos β s D).ne').mul
    (Continuous.div (continuous_innerExp β i₁ i₂) (continuous_rowPart β i₁)
      fun D ↦ (rowPart_pos β D i₁).ne')
@[fun_prop] lemma continuous_gamma0SameRow {l : ℕ} [NeZero l] (β s : ℝ) (i₁ i₂ p₂ : Fin l) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ gamma0SameRow β s D i₁ i₂ p₂) :=
  (continuous_gamma0 β s i₁ i₂).mul
    (Continuous.div (continuous_innerExp β i₁ p₂) (continuous_rowPart β i₁)
      fun D ↦ (rowPart_pos β D i₁).ne')
@[fun_prop] lemma continuous_gamma0PairPaper {l : ℕ} [NeZero l] (β s : ℝ) (i₁ i₂ p₂ : Fin l) :
    Continuous (fun D : Fin l × Fin l → ℝ ↦ gamma0PairPaper β s D i₁ i₂ p₂) :=
  (continuous_gamma0 β s i₁ i₂).mul (continuous_gamma0 β s i₁ p₂)

private lemma hasDerivAt_innerExp_comp {l : ℕ} (β : ℝ) {D : ℝ → Fin l × Fin l → ℝ}
    {D' : Fin l × Fin l → ℝ} {t₀ : ℝ} (i₁ i₂ : Fin l)
    (hD : HasDerivAt (fun t ↦ D t (i₁, i₂)) (D' (i₁, i₂)) t₀) :
    HasDerivAt (fun t ↦ innerExp β (D t) i₁ i₂)
      (β * innerExp β (D t₀) i₁ i₂ * D' (i₁, i₂)) t₀ :=
  ((hD.const_mul β).exp).congr_deriv (by simp only [innerExp_def]; ring)
private lemma hasDerivAt_rowPart_comp {l : ℕ} (β : ℝ) {D : ℝ → Fin l × Fin l → ℝ}
    {D' : Fin l × Fin l → ℝ} {t₀ : ℝ} (i₁ : Fin l)
    (hD : ∀ i₂ : Fin l, HasDerivAt (fun t ↦ D t (i₁, i₂)) (D' (i₁, i₂)) t₀) :
    HasDerivAt (fun t ↦ rowPart β (D t) i₁)
      (β * ∑ i₂ : Fin l, innerExp β (D t₀) i₁ i₂ * D' (i₁, i₂)) t₀ := by
  simp only [rowPart_def]
  refine (HasDerivAt.fun_sum fun i₂ _ ↦ hasDerivAt_innerExp_comp β i₁ i₂ (hD i₂)).congr_deriv ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
private lemma hasDerivAt_rowPart_rpow_comp {l : ℕ} [NeZero l] (β s : ℝ)
    {D : ℝ → Fin l × Fin l → ℝ} {D' : Fin l × Fin l → ℝ} {t₀ : ℝ} (i₁ : Fin l)
    (hD : ∀ i₂ : Fin l, HasDerivAt (fun t ↦ D t (i₁, i₂)) (D' (i₁, i₂)) t₀) :
    HasDerivAt (fun t ↦ (rowPart β (D t) i₁) ^ s)
      (s * β * (rowPart β (D t₀) i₁) ^ s *
        ((∑ i₂ : Fin l, innerExp β (D t₀) i₁ i₂ * D' (i₁, i₂)) / rowPart β (D t₀) i₁)) t₀ := by
  have hpos := rowPart_pos β (D t₀) i₁
  refine ((hasDerivAt_rowPart_comp β i₁ hD).rpow_const (p := s) (Or.inl hpos.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hpos.ne' s]; ring
private lemma hasDerivAt_liftedZ_comp {l : ℕ} [NeZero l] (β s : ℝ)
    {D : ℝ → Fin l × Fin l → ℝ} {D' : Fin l × Fin l → ℝ} {t₀ : ℝ}
    (hD : ∀ p : Fin l × Fin l, HasDerivAt (fun t ↦ D t p) (D' p) t₀) :
    HasDerivAt (fun t ↦ liftedZ β s (D t))
      (s * β * liftedZ β s (D t₀) *
        ∑ p : Fin l × Fin l, gamma0 β s (D t₀) p.1 p.2 * D' p) t₀ := by
  simp only [liftedZ_def]
  refine (HasDerivAt.fun_sum fun i₁ _ ↦
    hasDerivAt_rowPart_rpow_comp β s i₁ fun i₂ ↦ hD (i₁, i₂)).congr_deriv ?_
  rw [← liftedZ_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  simp only [gamma0_def]; have hZ : liftedZ β s (D t₀) ≠ 0 := (liftedZ_pos β s (D t₀)).ne'
  field_simp [hZ]

/-- Chain rule for `liftedLogZ` along a differentiable curve `t ↦ D t`. -/
lemma hasDerivAt_liftedLogZ_comp {l : ℕ} [NeZero l] (β s : ℝ)
    {D : ℝ → Fin l × Fin l → ℝ} {D' : Fin l × Fin l → ℝ} {t₀ : ℝ}
    (hD : ∀ p : Fin l × Fin l, HasDerivAt (fun t ↦ D t p) (D' p) t₀) :
    HasDerivAt (fun t ↦ liftedLogZ β s (D t))
      (s * β * ∑ p : Fin l × Fin l, gamma0 β s (D t₀) p.1 p.2 * D' p) t₀ := by
  simp only [liftedLogZ_def]; have hZ_ne : liftedZ β s (D t₀) ≠ 0 := (liftedZ_pos β s (D t₀)).ne'
  exact ((hasDerivAt_liftedZ_comp β s hD).log hZ_ne).congr_deriv (by field_simp [hZ_ne])
/-- Directional derivative of `liftedLogZ` along `t ↦ D + t • Δ` at any `t₀ : ℝ`. -/
lemma hasDerivAt_liftedLogZ_add_smul_at {l : ℕ} [NeZero l] (β s : ℝ)
    (D Δ : Fin l × Fin l → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ liftedLogZ β s (fun p ↦ D p + t * Δ p))
      (s * β * ∑ p : Fin l × Fin l, gamma0 β s (fun p ↦ D p + t₀ * Δ p) p.1 p.2 * Δ p) t₀ :=
  hasDerivAt_liftedLogZ_comp β s fun p ↦
    (((hasDerivAt_id t₀).mul_const (Δ p)).const_add (D p)).congr_deriv (by simp)
/-- Directional derivative of `liftedLogZ` along `t ↦ D + t • Δ` at `t₀ = 0`. -/
lemma hasDerivAt_liftedLogZ_add_smul {l : ℕ} [NeZero l] (β s : ℝ) (D Δ : Fin l × Fin l → ℝ) :
    HasDerivAt (fun t ↦ liftedLogZ β s (fun p ↦ D p + t * Δ p))
      (s * β * ∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * Δ p) 0 := by
  simpa using hasDerivAt_liftedLogZ_add_smul_at β s D Δ 0

/-- Directional derivative of the base Gibbs weight `gamma0` along `t ↦ D + t • Δ` at `t₀`. -/
lemma hasDerivAt_gamma0_add_smul_at {l : ℕ} [NeZero l] (β s : ℝ)
    (D Δ : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ gamma0 β s (fun p ↦ D p + t * Δ p) i₁ i₂)
      (β * (gamma0 β s (fun p ↦ D p + t₀ * Δ p) i₁ i₂ * Δ (i₁, i₂) +
        (s - 1) * (∑ p₂ : Fin l,
          gamma0SameRow β s (fun p ↦ D p + t₀ * Δ p) i₁ i₂ p₂ * Δ (i₁, p₂)) -
        s * gamma0 β s (fun p ↦ D p + t₀ * Δ p) i₁ i₂ *
          ∑ p : Fin l × Fin l, gamma0 β s (fun p ↦ D p + t₀ * Δ p) p.1 p.2 * Δ p)) t₀ := by
  set Dt : ℝ → Fin l × Fin l → ℝ := fun t p ↦ D p + t * Δ p
  set D₀ : Fin l × Fin l → ℝ := Dt t₀
  have hD (p : Fin l × Fin l) : HasDerivAt (fun t ↦ Dt t p) (Δ p) t₀ :=
    (((hasDerivAt_id t₀).mul_const (Δ p)).const_add (D p)).congr_deriv (by simp)
  have hC_ne : rowPart β D₀ i₁ ≠ 0 := (rowPart_pos β D₀ i₁).ne'
  have hZ_ne : liftedZ β s D₀ ≠ 0 := (liftedZ_pos β s D₀).ne'
  set S_row : ℝ := (∑ p₂ : Fin l, innerExp β D₀ i₁ p₂ * Δ (i₁, p₂)) / rowPart β D₀ i₁
  set S_all : ℝ := ∑ p : Fin l × Fin l, gamma0 β s D₀ p.1 p.2 * Δ p
  have hg₁ : HasDerivAt (fun t ↦ (rowPart β (Dt t) i₁) ^ s / liftedZ β s (Dt t))
      (((rowPart β D₀ i₁) ^ s / liftedZ β s D₀) * (s * β * S_row - s * β * S_all)) t₀ :=
    ((hasDerivAt_rowPart_rpow_comp β s i₁ fun p₂ ↦ hD (i₁, p₂)).div
      (hasDerivAt_liftedZ_comp β s hD) hZ_ne).congr_deriv
      (by dsimp only [S_row, S_all, D₀] at *; field_simp [hZ_ne])
  have hg₂ : HasDerivAt (fun t ↦ innerExp β (Dt t) i₁ i₂ / rowPart β (Dt t) i₁)
      ((innerExp β D₀ i₁ i₂ / rowPart β D₀ i₁) * (β * Δ (i₁, i₂) - β * S_row)) t₀ :=
    ((hasDerivAt_innerExp_comp β i₁ i₂ (hD (i₁, i₂))).div
      (hasDerivAt_rowPart_comp β i₁ fun p₂ ↦ hD (i₁, p₂)) hC_ne).congr_deriv
      (by dsimp only [S_row, D₀] at *; field_simp [hC_ne])
  have h_same : gamma0 β s D₀ i₁ i₂ * S_row =
      ∑ p₂ : Fin l, gamma0SameRow β s D₀ i₁ i₂ p₂ * Δ (i₁, p₂) := by
    dsimp only [S_row]; rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ ↦ by rw [gamma0SameRow_eq_gamma0_mul]; ring
  have h_g0 : ((rowPart β D₀ i₁) ^ s / liftedZ β s D₀) *
      (innerExp β D₀ i₁ i₂ / rowPart β D₀ i₁) = gamma0 β s D₀ i₁ i₂ := rfl
  refine (hg₁.mul hg₂).congr_deriv ?_; rw [← h_same, ← h_g0]; ring
/-- Directional derivative of `gamma0` along `t ↦ D + t • Δ` at `t₀ = 0`. -/
lemma hasDerivAt_gamma0_add_smul {l : ℕ} [NeZero l] (β s : ℝ)
    (D Δ : Fin l × Fin l → ℝ) (i₁ i₂ : Fin l) :
    HasDerivAt (fun t ↦ gamma0 β s (fun p ↦ D p + t * Δ p) i₁ i₂)
      (β * (gamma0 β s D i₁ i₂ * Δ (i₁, i₂) +
        (s - 1) * (∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ * Δ (i₁, p₂)) -
        s * gamma0 β s D i₁ i₂ * ∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * Δ p)) 0 := by
  simpa using hasDerivAt_gamma0_add_smul_at β s D Δ i₁ i₂ 0

end BaseTwoLevelGibbs

section LiftedParisiCascade

/-- Standard i.i.d. Gaussian measure on `Fin N → ℝ` for a single hierarchy level. -/
noncomputable abbrev gaussVecCascade (N : ℕ) : Measure (Fin N → ℝ) := ProbabilityTheory.gaussVec N
lemma gaussVecCascade_def (N : ℕ) :
    gaussVecCascade N = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := rfl
/-- Linear Gaussian energy shift $\sum_{\alpha=1}^N a_\alpha V_\alpha(i_1, i_2) z_\alpha$. -/
noncomputable def cascadeShift {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (z : Fin N → ℝ) (p : Fin l × Fin l) : ℝ := ∑ α : Fin N, a α * V α p * z α
lemma cascadeShift_def {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (z : Fin N → ℝ) (p : Fin l × Fin l) :
    cascadeShift V a z p = ∑ α : Fin N, a α * V α p * z α := rfl

lemma abs_cascadeShift_le {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (z : Fin N → ℝ) (p : Fin l × Fin l) :
    |cascadeShift V a z p| ≤ ‖a‖ * ‖V‖ * vecAbsSum z := by
  rw [cascadeShift_def]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)).trans_eq
    (Finset.mul_sum Finset.univ (fun α : Fin N ↦ |z α|) (‖a‖ * ‖V‖)).symm
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((Real.norm_eq_abs _) ▸ norm_le_pi_norm a α)
      ((Real.norm_eq_abs _) ▸ (norm_le_pi_norm (V α) p).trans (norm_le_pi_norm V α))
      (abs_nonneg _) (norm_nonneg a)) (abs_nonneg (z α))
@[fun_prop] lemma continuous_cascadeShift {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (p : Fin l × Fin l) :
    Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ cascadeShift V q.1 q.2 p) :=
  continuous_finsetSum _ fun α _ ↦
    (((continuous_apply α).comp continuous_fst).mul continuous_const).mul
      ((continuous_apply α).comp continuous_snd)
lemma continuous_comp_shift {N l r : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    {G : (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) → ℝ}
    (hG : Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦ G p.1 p.2)) :
    Continuous (fun p : ((Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ)) × (Fin N → ℝ) ↦
      G (fun i ↦ p.1.1 i.succ) (fun q ↦ p.1.2 q + cascadeShift V (p.1.1 0) p.2 q)) :=
  hG.comp (Continuous.prodMk
    (continuous_pi fun i ↦ (continuous_apply i.succ).comp (continuous_fst.comp continuous_fst))
    (continuous_pi fun q ↦ ((continuous_apply q).comp (continuous_snd.comp continuous_fst)).add
      ((continuous_cascadeShift V q).comp
        (Continuous.prodMk ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))
          continuous_snd))))
lemma continuous_z_shift {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (D : Fin l × Fin l → ℝ) {G : (Fin l × Fin l → ℝ) → ℝ} (hG : Continuous G) :
    Continuous (fun z : Fin N → ℝ ↦ G (fun q ↦ D q + cascadeShift V a z q)) :=
  hG.comp (continuous_pi fun q ↦ continuous_const.add
    ((continuous_cascadeShift V q).comp (continuous_const.prodMk continuous_id)))

/-- `r`-level nested Parisi log-moment cascade on two-level energy tables `D`. -/
noncomputable def liftedCascade (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) → ℝ
  | 0, _, _, D => liftedLogZ β s D
  | r + 1, m, σ, D => (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
      Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
        (fun p ↦ D p + cascadeShift V (σ 0) z p)) ∂gaussVecCascade N)
/-- Power-ratio nested moment cascade $\zeta_r$. -/
noncomputable def liftedZeta (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) → ℝ
  | 0, _, _, D => liftedZ β s D
  | r + 1, m, σ, D => ∫ z : Fin N → ℝ,
      (liftedZeta N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
        (fun p ↦ D p + cascadeShift V (σ 0) z p)) ^
        (m 0 / mPad (fun i ↦ m i.succ) 0) ∂gaussVecCascade N
/-- Single-level Parisi Gibbs reweighting operator $\Phi_{\mathcal{U}_k}$ on functionals of `D`. -/
noncomputable def liftedReweight (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (r : ℕ) (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (G : (Fin l × Fin l → ℝ) → ℝ) : ℝ :=
  (∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun p ↦ D p + cascadeShift V (σ 0) z p)) *
    G (fun p ↦ D p + cascadeShift V (σ 0) z p) ∂gaussVecCascade N) /
  (∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun p ↦ D p + cascadeShift V (σ 0) z p)) ∂gaussVecCascade N)
/-- Iterated $r$-level Parisi Gibbs reweighting operator $\prod_{k=r}^1 \Phi_{\mathcal{U}_k}$. -/
noncomputable def liftedIterReweight (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) →
      ((Fin l × Fin l → ℝ) → ℝ) → ℝ
  | 0, _, _, D, G => G D
  | r + 1, m, σ, D, G => liftedReweight N l β s V r m σ D fun D' ↦
      liftedIterReweight N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' G
/-- `r`-level single-replica nested Gibbs expectation ($\gamma_{01}^{(r)}$). -/
noncomputable def liftedExpect (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) →
      (Fin l × Fin l → ℝ) → ℝ
  | 0, _, _, D, Φ => ∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * Φ p
  | r + 1, m, σ, D, Φ => liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpect N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ
/-- `r`-level within-row conditional pair Gibbs expectation ($\tilde{\gamma}_{02}^{(r)}$). -/
noncomputable def liftedExpectSameRow (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) →
      (Fin l → Fin l → Fin l → ℝ) → ℝ
  | 0, _, _, D, Φ =>
      ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂
  | r + 1, m, σ, D, Φ => liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpectSameRow N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ
/-- `r`-level literal product same-row pair expectation ($\gamma_{02}^{(r)}$). -/
noncomputable def liftedExpectSameRowPaper (N l : ℕ) (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) →
      (Fin l → Fin l → Fin l → ℝ) → ℝ
  | 0, _, _, D, Φ =>
      ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂
  | r + 1, m, σ, D, Φ => liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpectSameRowPaper N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ
/-- Two-replica independent-branch nested Gibbs expectation with energy tables `D₁` and `D₂`. -/
noncomputable def liftedExpectPair (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (r : ℕ) (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ) (D₁ D₂ : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) : ℝ :=
  liftedExpect N l β s V r m σ D₁ (fun q₁ ↦ liftedExpect N l β s V r m σ D₂ (fun q₂ ↦ Φ₂ q₁ q₂))
/-- Two-replica nested Gibbs expectation ($\gamma_{k_1}^{(r)}$ with $k_1 = r + 1 - c$). -/
noncomputable def liftedExpect2 (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → ℕ → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) →
      ((Fin l × Fin l) → (Fin l × Fin l) → ℝ) → ℝ
  | r, 0, m, σ, D, Φ₂ => liftedExpectPair N l β s V r m σ D D Φ₂
  | 0, _ + 1, _, _, D, Φ₂ => ∑ q : Fin l × Fin l, gamma0 β s D q.1 q.2 * Φ₂ q q
  | r + 1, c + 1, m, σ, D, Φ₂ => liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpect2 N l β s V r c (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ₂
/-- Partial derivative term of `liftedCascade N l β s V r m σ D` with respect to `σ p α`. -/
noncomputable def liftedZDerivTerm (N l : ℕ) (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Fin N → ℝ) → (Fin l × Fin l → ℝ) → Fin r → Fin N → ℝ
  | 0, _, _, _, p, _ => Fin.elim0 p
  | r + 1, m, σ, D, p, α => Fin.cases
      (s * β *
        (∫ z : Fin N → ℝ,
          Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q)) *
          (z α * liftedExpect N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q) (V α)) ∂gaussVecCascade N) /
        (∫ z : Fin N → ℝ,
          Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N))
      (fun q ↦ liftedReweight N l β s V r m σ D fun D' ↦
          liftedZDerivTerm N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' q α) p

@[simp] lemma liftedCascade_zero {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    liftedCascade N l β s V 0 m σ D = liftedLogZ β s D := rfl
lemma liftedCascade_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    liftedCascade N l β s V (r + 1) m σ D = (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
      Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
        (fun p ↦ D p + cascadeShift V (σ 0) z p)) ∂gaussVecCascade N) := rfl
@[simp] lemma liftedZeta_zero {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    liftedZeta N l β s V 0 m σ D = liftedZ β s D := rfl
lemma liftedZeta_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    liftedZeta N l β s V (r + 1) m σ D = ∫ z : Fin N → ℝ,
      (liftedZeta N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
        (fun p ↦ D p + cascadeShift V (σ 0) z p)) ^
        (m 0 / mPad (fun i ↦ m i.succ) 0) ∂gaussVecCascade N := rfl
lemma liftedReweight_def {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (G : (Fin l × Fin l → ℝ) → ℝ) :
    liftedReweight N l β s V r m σ D G =
      (∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
        (fun i ↦ σ i.succ) (fun p ↦ D p + cascadeShift V (σ 0) z p)) *
        G (fun p ↦ D p + cascadeShift V (σ 0) z p) ∂gaussVecCascade N) /
      (∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
        (fun i ↦ σ i.succ) (fun p ↦ D p + cascadeShift V (σ 0) z p)) ∂gaussVecCascade N) := rfl
@[simp] lemma liftedIterReweight_zero {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (G : (Fin l × Fin l → ℝ) → ℝ) :
    liftedIterReweight N l β s V 0 m σ D G = G D := rfl
lemma liftedIterReweight_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (G : (Fin l × Fin l → ℝ) → ℝ) :
    liftedIterReweight N l β s V (r + 1) m σ D G = liftedReweight N l β s V r m σ D fun D' ↦
      liftedIterReweight N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' G := rfl
@[simp] lemma liftedExpect_zero {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) :
    liftedExpect N l β s V 0 m σ D Φ = ∑ p : Fin l × Fin l, gamma0 β s D p.1 p.2 * Φ p := rfl
lemma liftedExpect_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) :
    liftedExpect N l β s V (r + 1) m σ D Φ = liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpect N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ := rfl
@[simp] lemma liftedExpectSameRow_zero {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) : liftedExpectSameRow N l β s V 0 m σ D Φ =
      ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0SameRow β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂ := rfl
lemma liftedExpectSameRow_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRow N l β s V (r + 1) m σ D Φ = liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpectSameRow N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ := rfl
@[simp] lemma liftedExpectSameRowPaper_zero {N l : ℕ} (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ)
    (D : Fin l × Fin l → ℝ) (Φ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRowPaper N l β s V 0 m σ D Φ =
      ∑ i₁ : Fin l, ∑ i₂ : Fin l, ∑ p₂ : Fin l, gamma0PairPaper β s D i₁ i₂ p₂ * Φ i₁ i₂ p₂ := rfl
lemma liftedExpectSameRowPaper_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) :
    liftedExpectSameRowPaper N l β s V (r + 1) m σ D Φ = liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpectSameRowPaper N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ := rfl
lemma liftedExpectPair_def {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ) (D₁ D₂ : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpectPair N l β s V r m σ D₁ D₂ Φ₂ = liftedExpect N l β s V r m σ D₁
      (fun q₁ ↦ liftedExpect N l β s V r m σ D₂ (fun q₂ ↦ Φ₂ q₁ q₂)) := rfl
@[simp] lemma liftedExpectPair_zero {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D₁ D₂ : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpectPair N l β s V 0 m σ D₁ D₂ Φ₂ = ∑ q₁ : Fin l × Fin l, ∑ q₂ : Fin l × Fin l,
      gamma0 β s D₁ q₁.1 q₁.2 * gamma0 β s D₂ q₂.1 q₂.2 * Φ₂ q₁ q₂ := by
  simp_rw [liftedExpectPair_def, liftedExpect_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring
@[simp] lemma liftedExpect2_zero {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin r → ℝ) (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V r 0 m σ D Φ₂ = liftedExpectPair N l β s V r m σ D D Φ₂ := by
  cases r <;> rfl
lemma liftedExpect2_zero_succ {N l c : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin 0 → ℝ) (σ : Fin 0 → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V 0 (c + 1) m σ D Φ₂ =
      ∑ q : Fin l × Fin l, gamma0 β s D q.1 q.2 * Φ₂ q q := rfl
lemma liftedExpect2_succ_succ {N l r c : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) :
    liftedExpect2 N l β s V (r + 1) (c + 1) m σ D Φ₂ = liftedReweight N l β s V r m σ D fun D' ↦
      liftedExpect2 N l β s V r c (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' Φ₂ := rfl
lemma liftedZDerivTerm_succ {N l r : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    (m : Fin (r + 1) → ℝ) (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (p : Fin (r + 1)) (α : Fin N) :
    liftedZDerivTerm N l β s V (r + 1) m σ D p α = Fin.cases
      (s * β *
        (∫ z : Fin N → ℝ,
          Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q)) *
          (z α * liftedExpect N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q) (V α)) ∂gaussVecCascade N) /
        (∫ z : Fin N → ℝ,
          Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N))
      (fun q ↦ liftedReweight N l β s V r m σ D fun D' ↦
          liftedZDerivTerm N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D' q α) p := rfl

private lemma prod_ball_norm_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {p p₀ : E₁ × E₂} (hp : p ∈ Metric.ball p₀ 1) :
    ‖p.1‖ ≤ ‖p₀.1‖ + 1 ∧ ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
  have hp1 : ‖p.1 - p₀.1‖ < 1 := hp.1; have hp2 : ‖p.2 - p₀.2‖ < 1 := hp.2
  exact ⟨(norm_le_norm_sub_add p.1 p₀.1).trans (by linarith),
    (norm_le_norm_sub_add p.2 p₀.2).trans (by linarith)⟩

lemma norm_cascadeShift_le {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (z : Fin N → ℝ) :
    ‖fun p ↦ cascadeShift V a z p‖ ≤ ‖a‖ * ‖V‖ * vecAbsSum z :=
  (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg V)) (vecAbsSum_nonneg z))).mpr fun p ↦ by
    rw [Real.norm_eq_abs]; exact abs_cascadeShift_le V a z p

lemma abs_shift_of_lip {N l : ℕ} (β s : ℝ) (V : Fin N → Fin l × Fin l → ℝ)
    {F : (Fin l × Fin l → ℝ) → ℝ} (hLip : ∀ D₁ D₂, |F D₁ - F D₂| ≤ |s * β| * ‖D₁ - D₂‖)
    {K M R : ℝ} (h0 : |F 0| ≤ K) {a : Fin N → ℝ} (ha : ‖a‖ ≤ M)
    {D : Fin l × Fin l → ℝ} (hD : ‖D‖ ≤ R) (z : Fin N → ℝ) :
    |F (fun q ↦ D q + cascadeShift V a z q)| ≤
      K + |s * β| * R + |s * β| * M * ‖V‖ * vecAbsSum z := by
  have h1 := hLip (fun q ↦ D q + cascadeShift V a z q) D
  have hsub : (fun q ↦ D q + cascadeShift V a z q) - D = fun q ↦ cascadeShift V a z q := by
    ext q; simp
  rw [hsub] at h1; have h2 := hLip D 0; rw [sub_zero] at h2
  have h3 : |s * β| * ‖fun q ↦ cascadeShift V a z q‖ ≤ |s * β| * M * ‖V‖ * vecAbsSum z := by
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_cascadeShift_le V a z).trans ?_) (abs_nonneg (s * β))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg V) (vecAbsSum_nonneg z))
  have h4 : |s * β| * ‖D‖ ≤ |s * β| * R := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (F (fun q ↦ D q + cascadeShift V a z q)) (F D),
    abs_sub_abs_le_abs_sub (F D) (F 0)]

private lemma liftedCascade_properties (N l r : ℕ) [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) :
    (∀ σ D₁ D₂,
      |liftedCascade N l β s V r m σ D₁ - liftedCascade N l β s V r m σ D₂| ≤
        |s * β| * ‖D₁ - D₂‖) ∧
    (∀ M ≥ 0, ∃ K ≥ 0, ∀ σ, ‖σ‖ ≤ M →
      |liftedCascade N l β s V r m σ (0 : Fin l × Fin l → ℝ)| ≤ K) ∧
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedCascade N l β s V r m p.1 p.2) := by
  induction r with
  | zero =>
    exact ⟨fun _ D₁ D₂ ↦ abs_liftedLogZ_sub_le β s D₁ D₂,
      fun _ _ ↦ ⟨|liftedLogZ β s 0|, abs_nonneg _, fun _ _ ↦ le_rfl⟩,
      (continuous_liftedLogZ β s).comp continuous_snd⟩
  | succ r ih =>
    rcases ih (fun i ↦ hm i.succ) with ⟨hLip, hRad0, hCont⟩
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm0 : 0 < m 0 := hm 0
    have hX_cont := continuous_comp_shift V hCont
    have hBound (M : ℝ) (hM : 0 ≤ M) :
        ∃ K ≥ 0, ∀ (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ), ‖σ‖ ≤ M →
          ∀ z : Fin N → ℝ,
            |liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
              (fun q ↦ D q + cascadeShift V (σ 0) z q)| ≤
              K + |s * β| * ‖D‖ + |s * β| * M * ‖V‖ * vecAbsSum z := by
      obtain ⟨K, hK, hK_spec⟩ := hRad0 M hM
      exact ⟨K, hK, fun σ D hσ z ↦ abs_shift_of_lip β s V (hLip (fun i ↦ σ i.succ))
        (hK_spec (fun i ↦ σ i.succ)
          ((pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (norm_le_pi_norm σ i.succ).trans hσ))
        ((norm_le_pi_norm σ 0).trans hσ) le_rfl z⟩
    have hExpInt (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
        Integrable (fun z ↦ Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q ↦ D q + cascadeShift V (σ 0) z q))) (gaussVecCascade N) := by
      obtain ⟨K, _, hK⟩ := hBound ‖σ‖ (norm_nonneg σ)
      refine ((integrable_prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖))).const_mul
        (Real.exp (m 0 * (K + |s * β| * ‖D‖)))).mono'
        (Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := (σ, D))).prodMk continuous_id)))
          ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [(le_abs_self _).trans (hK σ D le_rfl z), hm0])
    have hExpPos (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
        0 < ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
      obtain ⟨K, _, hK⟩ := hBound ‖σ‖ (norm_nonneg σ)
      have hlo : Real.exp (-(m 0 * (K + |s * β| * ‖D‖))) *
          ∫ z : Fin N → ℝ, prodExpAbs (-(m 0 * (|s * β| * ‖σ‖ * ‖V‖))) z ∂gaussVecCascade N ≤
          ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
            (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
        rw [← integral_const_mul]
        refine integral_mono ((integrable_prodExpAbs _).const_mul _) (hExpInt σ D) fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [neg_le_of_abs_le (hK σ D le_rfl z), hm0])
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)) hlo
    refine ⟨fun σ D₁ D₂ ↦ ?_, fun M hM ↦ ?_, ?_⟩
    · have hsub (A B) : liftedCascade N l β s V (r + 1) m σ A -
          liftedCascade N l β s V (r + 1) m σ B ≤ |s * β| * ‖A - B‖ := by
        simp only [liftedCascade]
        have hint_le : ∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
            (fun q ↦ A q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N ≤
            Real.exp (m 0 * (|s * β| * ‖A - B‖)) *
              ∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
                (fun q ↦ B q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
          rw [← integral_const_mul]
          refine integral_mono (hExpInt σ A) ((hExpInt σ B).const_mul _) fun z ↦ ?_
          rw [← Real.exp_add]
          have h1 := hLip (fun i ↦ σ i.succ) (fun q ↦ A q + cascadeShift V (σ 0) z q)
            (fun q ↦ B q + cascadeShift V (σ 0) z q)
          have heq : (fun q ↦ A q + cascadeShift V (σ 0) z q) -
              (fun q ↦ B q + cascadeShift V (σ 0) z q) = A - B := by ext q; simp
          rw [heq] at h1
          exact Real.exp_le_exp.mpr (by nlinarith [(le_abs_self _).trans h1, hm0])
        have hlog := Real.log_le_log (hExpPos σ A) hint_le
        rw [Real.log_mul (Real.exp_ne_zero _) (hExpPos σ B).ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm0.le)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul] at hmul; linarith
      exact abs_sub_le_iff.mpr ⟨hsub D₁ D₂, by simpa [norm_sub_rev] using hsub D₂ D₁⟩
    · obtain ⟨K, _, hKbnd⟩ := hBound M hM
      set cM := m 0 * (|s * β| * M * ‖V‖)
      set L_lo := Real.exp (-(m 0 * K)) * ∫ z : Fin N → ℝ, prodExpAbs (-cM) z ∂gaussVecCascade N
      set L_hi := Real.exp (m 0 * K) * ∫ z : Fin N → ℝ, prodExpAbs cM z ∂gaussVecCascade N
      have hL_lo_pos : 0 < L_lo := mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)
      refine ⟨(m 0)⁻¹ * max |Real.log L_lo| |Real.log L_hi|, by positivity, fun σ hσ ↦ ?_⟩
      have hlo : L_lo ≤ ∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q ↦ (0 : Fin l × Fin l → ℝ) q + cascadeShift V (σ 0) z q))
            ∂gaussVecCascade N := by
        dsimp only [L_lo]; rw [← integral_const_mul]
        refine integral_mono ((integrable_prodExpAbs _).const_mul _) (hExpInt σ 0) fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]; have h := neg_le_of_abs_le (hKbnd σ 0 hσ z)
        rw [norm_zero, mul_zero, add_zero] at h
        exact Real.exp_le_exp.mpr (by dsimp only [cM]; nlinarith [hm0])
      have hhi : ∫ z, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q ↦ (0 : Fin l × Fin l → ℝ) q + cascadeShift V (σ 0) z q))
            ∂gaussVecCascade N ≤ L_hi := by
        dsimp only [L_hi]; rw [← integral_const_mul]
        refine integral_mono (hExpInt σ 0) ((integrable_prodExpAbs _).const_mul _) fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]; have h := (le_abs_self _).trans (hKbnd σ 0 hσ z)
        rw [norm_zero, mul_zero, add_zero] at h
        exact Real.exp_le_exp.mpr (by dsimp only [cM]; nlinarith [hm0])
      rw [liftedCascade_succ, abs_mul, abs_of_pos (inv_pos.mpr hm0)]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (inv_nonneg.mpr hm0.le)
      · linarith [Real.log_le_log hL_lo_pos hlo, neg_abs_le (Real.log L_lo),
          le_max_left |Real.log L_lo| |Real.log L_hi|]
      · linarith [Real.log_le_log (hExpPos σ 0) hhi, le_abs_self (Real.log L_hi),
          le_max_right |Real.log L_lo| |Real.log L_hi|]
    · rw [continuous_iff_continuousAt]; intro p₀
      set M : ℝ := ‖p₀.1‖ + 1
      obtain ⟨K, _, hKbnd⟩ := hBound M (by positivity)
      set B : ℝ := K + |s * β| * (‖p₀.2‖ + 1); set cM : ℝ := m 0 * (|s * β| * M * ‖V‖)
      have hcont_int : ContinuousAt (fun p : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
          ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ p.1 i.succ)
            (fun q ↦ p.2 q + cascadeShift V (p.1 0) z q)) ∂gaussVecCascade N) p₀ := by
        refine continuousAt_of_dominated (bound := fun z ↦ Real.exp (m 0 * B) * prodExpAbs cM z)
          (Eventually.of_forall fun p ↦ (Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := p)).prodMk continuous_id)))
            ).aestronglyMeasurable)
          ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦
            (Real.continuous_exp.comp (continuous_const.mul
              (hX_cont.comp (continuous_id.prodMk continuous_const)))).continuousAt)
        filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
        obtain ⟨hσ, hD⟩ := prod_ball_norm_le hp; refine ae_of_all _ fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp, ← Real.exp_add]
        have hX1 := (le_abs_self _).trans (hKbnd p.1 p.2 hσ z)
        have hD1 : |s * β| * ‖p.2‖ ≤ |s * β| * (‖p₀.2‖ + 1) :=
          mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        exact Real.exp_le_exp.mpr (by dsimp only [B, cM]; nlinarith [hm0])
      exact ContinuousAt.mul continuousAt_const
        (ContinuousAt.log hcont_int (hExpPos p₀.1 p₀.2).ne')

/-- Global Lipschitz bound for `liftedCascade` with respect to the base energy table `D`. -/
lemma abs_liftedCascade_sub_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D₁ D₂ : Fin l × Fin l → ℝ) :
    |liftedCascade N l β s V r m σ D₁ - liftedCascade N l β s V r m σ D₂| ≤
      |s * β| * ‖D₁ - D₂‖ :=
  (liftedCascade_properties N l r β s V hm).1 σ D₁ D₂
/-- Uniform bound on `|liftedCascade|` at `D = 0` over bounded amplitude balls `‖σ‖ ≤ M`. -/
lemma exists_bound_liftedCascade_zero {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ K ≥ 0, ∀ (σ : Fin r → Fin N → ℝ), ‖σ‖ ≤ M →
      |liftedCascade N l β s V r m σ (0 : Fin l × Fin l → ℝ)| ≤ K :=
  (liftedCascade_properties N l r β s V hm).2.1 M hM
/-- Joint continuity of `liftedCascade` in `(σ, D)`. -/
@[fun_prop] lemma continuous_liftedCascade {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) :
    Continuous (fun p : (Fin r → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      liftedCascade N l β s V r m p.1 p.2) :=
  (liftedCascade_properties N l r β s V hm).2.2
lemma continuous_liftedCascade_shift {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i) :
    Continuous (fun p : ((Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ)) × (Fin N → ℝ) ↦
      liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ p.1.1 i.succ)
        (fun q ↦ p.1.2 q + cascadeShift V (p.1.1 0) p.2 q)) :=
  continuous_comp_shift V (continuous_liftedCascade β s V (fun i ↦ hm i.succ))

/-- Pointwise exponential growth bound for `exp (m 0 * liftedCascade ...)` under a shift. -/
lemma exp_liftedCascade_shift_le {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {M R K : ℝ} (hM : 0 ≤ M)
    (hK : ∀ (σ' : Fin r → Fin N → ℝ), ‖σ'‖ ≤ M →
      |liftedCascade N l β s V r (fun i ↦ m i.succ) σ' (0 : Fin l × Fin l → ℝ)| ≤ K)
    {σ : Fin (r + 1) → Fin N → ℝ} {D : Fin l × Fin l → ℝ} (hσ : ‖σ‖ ≤ M) (hD : ‖D‖ ≤ R)
    (z : Fin N → ℝ) :
    Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun q ↦ D q + cascadeShift V (σ 0) z q)) ≤
      Real.exp (m 0 * (K + |s * β| * R)) * prodExpAbs (m 0 * (|s * β| * M * ‖V‖)) z := by
  rw [prodExpAbs_eq_exp, ← Real.exp_add]
  have h := (le_abs_self _).trans (abs_shift_of_lip β s V
    (abs_liftedCascade_sub_le β s V (fun i : Fin r ↦ hm i.succ) (fun i ↦ σ i.succ))
    (hK (fun i ↦ σ i.succ)
      ((pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (norm_le_pi_norm σ i.succ).trans hσ))
    ((norm_le_pi_norm σ 0).trans hσ) hD z)
  exact Real.exp_le_exp.mpr (by nlinarith [hm 0])

/-- Integrability of `z ↦ exp (m 0 * liftedCascade ...)` against `gaussVecCascade N`. -/
lemma integrable_exp_liftedCascade {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * liftedCascade N l β s V r
      (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun q ↦ D q + cascadeShift V (σ 0) z q))) (gaussVecCascade N) := by
  obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V (fun i ↦ hm i.succ) (norm_nonneg σ)
  refine ((integrable_prodExpAbs (m 0 * (|s * β| * ‖σ‖ * ‖V‖))).const_mul
    (Real.exp (m 0 * (K + |s * β| * ‖D‖)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_liftedCascade_shift β s V hm).comp
        ((continuous_const (y := (σ, D))).prodMk continuous_id)))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_liftedCascade_shift_le β s V hm (norm_nonneg σ) hK le_rfl le_rfl z

/-- Positivity of the Gaussian integral `∫ z, exp (m 0 * liftedCascade ...)`. -/
lemma integral_exp_liftedCascade_pos {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    0 < ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r
      (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
  have hm' : ∀ i : Fin r, 0 < m i.succ := fun i ↦ hm i.succ
  set C := liftedCascade N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ) D
  have hlo : Real.exp (m 0 * C) *
      ∫ z : Fin N → ℝ, prodExpAbs (-(m 0 * (|s * β| * ‖σ 0‖ * ‖V‖))) z ∂gaussVecCascade N ≤
      ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
        (fun i ↦ σ i.succ) (fun q ↦ D q + cascadeShift V (σ 0) z q)) ∂gaussVecCascade N := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_prodExpAbs _).const_mul _)
      (integrable_exp_liftedCascade β s V hm σ D) fun z ↦ ?_
    rw [prodExpAbs_eq_exp, ← Real.exp_add]
    have h1 := abs_liftedCascade_sub_le β s V hm' (fun i ↦ σ i.succ)
      (fun q ↦ D q + cascadeShift V (σ 0) z q) D
    have hsub : (fun q ↦ D q + cascadeShift V (σ 0) z q) - D =
        fun q ↦ cascadeShift V (σ 0) z q := by ext q; simp
    rw [hsub] at h1
    have h2 := mul_le_mul_of_nonneg_left (norm_cascadeShift_le V (σ 0) z) (abs_nonneg (s * β))
    rw [← mul_assoc, ← mul_assoc] at h2
    exact Real.exp_le_exp.mpr (by nlinarith [neg_le_of_abs_le (h1.trans h2), hm 0])
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)) hlo

lemma mPad_pos {r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) (i : ℕ) : 0 < mPad m i := by
  by_cases hi : i < r
  · rw [mPad_lt _ hi]; exact hm _
  · rw [mPad_ge _ (not_lt.mp hi)]; exact zero_lt_one

/-- Exact equivalence between the power-ratio recurrence `liftedZeta` ($\zeta_r$) and the
log-moment cascade `liftedCascade`:
$\zeta_r = \exp(\mathbf{m}_r \cdot \mathrm{liftedCascade}_r)$. -/
theorem liftedZeta_eq_exp_mul_liftedCascade {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    liftedZeta N l β s V r m σ D = Real.exp (mPad m 0 * liftedCascade N l β s V r m σ D) := by
  induction r generalizing D with
  | zero =>
    simp only [liftedZeta_zero, liftedCascade_zero, mPad_ge m le_rfl, one_mul, liftedLogZ_def]
    exact (Real.exp_log (liftedZ_pos β s D)).symm
  | succ r ih =>
    rw [liftedZeta_succ, liftedCascade_succ, mPad_lt m (Nat.zero_lt_succ r),
      show (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = 0 from rfl]
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hm'0_ne : mPad m' 0 ≠ 0 := (mPad_pos hm' 0).ne'
    have hcongr : (∫ z : Fin N → ℝ, (liftedZeta N l β s V r m' (fun i ↦ σ i.succ)
          (fun p ↦ D p + cascadeShift V (σ 0) z p)) ^ (m 0 / mPad m' 0) ∂gaussVecCascade N) =
        ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun p ↦ D p + cascadeShift V (σ 0) z p)) ∂gaussVecCascade N :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [ih hm' (fun i ↦ σ i.succ) (fun p ↦ D p + cascadeShift V (σ 0) z p),
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hm'0_ne])
    rw [hcongr, ← mul_assoc, mul_inv_cancel₀ (hm 0).ne', one_mul,
      Real.exp_log (integral_exp_liftedCascade_pos β s V hm σ D)]
lemma liftedZeta_pos {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) : 0 < liftedZeta N l β s V r m σ D := by
  rw [liftedZeta_eq_exp_mul_liftedCascade β s V hm σ D]; exact Real.exp_pos _
/-- Recovering `liftedCascade` from `liftedZeta`. -/
theorem inv_mul_log_liftedZeta_eq_liftedCascade {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    (mPad m 0)⁻¹ * Real.log (liftedZeta N l β s V r m σ D) = liftedCascade N l β s V r m σ D := by
  rw [liftedZeta_eq_exp_mul_liftedCascade β s V hm σ D, Real.log_exp, ← mul_assoc,
    inv_mul_cancel₀ (mPad_pos hm 0).ne', one_mul]
/-- The recursive step of `liftedExpect` coincides with the power-ratio reweighting operator. -/
theorem liftedExpect_succ_eq_zeta_ratio {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) :
    liftedExpect N l β s V (r + 1) m σ D Φ =
      (∫ z : Fin N → ℝ,
        (liftedZeta N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
          (fun p ↦ D p + cascadeShift V (σ 0) z p)) ^ (m 0 / mPad (fun i ↦ m i.succ) 0) *
        liftedExpect N l β s V r (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
          (fun p ↦ D p + cascadeShift V (σ 0) z p) Φ ∂gaussVecCascade N) /
      liftedZeta N l β s V (r + 1) m σ D := by
  set m' : Fin r → ℝ := fun i ↦ m i.succ
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
  have hm'0_ne : mPad m' 0 ≠ 0 := (mPad_pos hm' 0).ne'
  have hpow (z : Fin N → ℝ) : (liftedZeta N l β s V r m' (fun i ↦ σ i.succ)
        (fun p ↦ D p + cascadeShift V (σ 0) z p)) ^ (m 0 / mPad m' 0) =
      Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun p ↦ D p + cascadeShift V (σ 0) z p)) := by
    rw [liftedZeta_eq_exp_mul_liftedCascade β s V hm',
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hm'0_ne]
  rw [liftedExpect_succ, liftedReweight_def, liftedZeta_succ]; congr 1
  · exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hpow z])
  · exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hpow z])

lemma continuous_integral_exp_liftedCascade {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i) :
    Continuous (fun p : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
        (fun i ↦ p.1 i.succ) (fun q ↦ p.2 q + cascadeShift V (p.1 0) z q))
        ∂gaussVecCascade N) := by
  have heq : (fun p : (Fin (r + 1) → Fin N → ℝ) × (Fin l × Fin l → ℝ) ↦
      ∫ z : Fin N → ℝ, Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
        (fun i ↦ p.1 i.succ) (fun q ↦ p.2 q + cascadeShift V (p.1 0) z q))
        ∂gaussVecCascade N) =
      fun p ↦ Real.exp (m 0 * liftedCascade N l β s V (r + 1) m p.1 p.2) := by
    ext p; rw [liftedCascade_succ, ← mul_assoc, mul_inv_cancel₀ (hm 0).ne', one_mul,
      Real.exp_log (integral_exp_liftedCascade_pos β s V hm p.1 p.2)]
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_liftedCascade β s V hm))

lemma integrable_exp_liftedCascade_mul_bdd {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * liftedCascade N l β s V r
      (fun i ↦ m i.succ) (fun i ↦ σ i.succ)
      (fun q ↦ D q + cascadeShift V (σ 0) z q)) * g z) (gaussVecCascade N) := by
  refine ((integrable_exp_liftedCascade β s V hm σ D).mul_const C).mono'
    ((Real.continuous_exp.comp (continuous_const.mul
      ((continuous_liftedCascade_shift β s V hm).comp
        ((continuous_const (y := (σ, D))).prodMk continuous_id)))).mul hg).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hC z) (Real.exp_pos _).le

/-- Adding a uniform constant `c` to the base energy table shifts `liftedCascade` by `s * β * c`. -/
lemma liftedCascade_add_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedCascade N l β s V r m σ (fun p ↦ D p + c) =
      liftedCascade N l β s V r m σ D + s * β * c := by
  induction r generalizing D with
  | zero => exact liftedLogZ_add_const β s D c
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hshift (z : Fin N → ℝ) :
        Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p)) =
        Real.exp (m 0 * (s * β * c)) * Real.exp (m 0 * liftedCascade N l β s V r m'
          (fun i ↦ σ i.succ) (fun p ↦ D p + cascadeShift V (σ 0) z p)) := by
      have harg : (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p) =
          fun p ↦ (D p + cascadeShift V (σ 0) z p) + c := by ext p; ring
      rw [harg, ih hm' (fun i ↦ σ i.succ), mul_add, Real.exp_add, mul_comm]
    rw [liftedCascade_succ, liftedCascade_succ, integral_congr_ae (ae_of_all _ hshift),
      integral_const_mul,
      Real.log_mul (Real.exp_ne_zero _) (integral_exp_liftedCascade_pos β s V hm σ D).ne',
      Real.log_exp, mul_add, ← mul_assoc, inv_mul_cancel₀ (hm 0).ne', one_mul, add_comm]

/-- Equivariance of the power-ratio moment cascade `liftedZeta` under uniform constant shifts of
the base energy table. -/
lemma liftedZeta_add_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedZeta N l β s V r m σ (fun p ↦ D p + c) =
      Real.exp (mPad m 0 * (s * β * c)) * liftedZeta N l β s V r m σ D := by
  rw [liftedZeta_eq_exp_mul_liftedCascade β s V hm, liftedZeta_eq_exp_mul_liftedCascade β s V hm,
    liftedCascade_add_const β s V hm, mul_add, Real.exp_add, mul_comm]

/-- Invariance of `liftedReweight` under uniform constant shifts of `D` for shift-invariant
functionals `G`. -/
lemma liftedReweight_add_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin (r + 1) → Fin N → ℝ) (D : Fin l × Fin l → ℝ) (c : ℝ)
    {G : (Fin l × Fin l → ℝ) → ℝ} (hG : ∀ D', G (fun p ↦ D' p + c) = G D') :
    liftedReweight N l β s V r m σ (fun p ↦ D p + c) G = liftedReweight N l β s V r m σ D G := by
  set m' : Fin r → ℝ := fun i ↦ m i.succ
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
  have hexp (z : Fin N → ℝ) :
      Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p)) =
      Real.exp (m 0 * (s * β * c)) * Real.exp (m 0 * liftedCascade N l β s V r m'
        (fun i ↦ σ i.succ) (fun p ↦ D p + cascadeShift V (σ 0) z p)) := by
    have harg : (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p) =
        fun p ↦ (D p + cascadeShift V (σ 0) z p) + c := by ext p; ring
    rw [harg, liftedCascade_add_const β s V hm', mul_add, Real.exp_add, mul_comm]
  have hnum (z : Fin N → ℝ) :
      Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
        (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p)) *
        G (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p) =
      Real.exp (m 0 * (s * β * c)) *
        (Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun p ↦ D p + cascadeShift V (σ 0) z p)) *
          G (fun p ↦ D p + cascadeShift V (σ 0) z p)) := by
    have harg : (fun p ↦ (D p + c) + cascadeShift V (σ 0) z p) =
        fun p ↦ (D p + cascadeShift V (σ 0) z p) + c := by ext p; ring
    rw [hexp z, harg, hG, mul_assoc]
  rw [liftedReweight_def, liftedReweight_def,
    integral_congr_ae (ae_of_all _ hnum), integral_congr_ae (ae_of_all _ hexp),
    integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Invariance of the single-replica nested Gibbs expectation `liftedExpect` under uniform
constant shifts of the base energy table. -/
lemma liftedExpect_add_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D Φ : Fin l × Fin l → ℝ) (c : ℝ) :
    liftedExpect N l β s V r m σ (fun p ↦ D p + c) Φ = liftedExpect N l β s V r m σ D Φ := by
  induction r generalizing D with
  | zero => simp_rw [liftedExpect_zero, gamma0_add_const]
  | succ r ih =>
    rw [liftedExpect_succ, liftedExpect_succ]
    exact liftedReweight_add_const β s V hm σ D c fun D' ↦
      ih (fun i ↦ hm i.succ) (fun i ↦ σ i.succ) D'

/-- Invariance of `liftedExpectSameRow` under uniform constant shifts of the base energy table. -/
lemma liftedExpectSameRow_add_const {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ : Fin l → Fin l → Fin l → ℝ) (c : ℝ) :
    liftedExpectSameRow N l β s V r m σ (fun p ↦ D p + c) Φ =
      liftedExpectSameRow N l β s V r m σ D Φ := by
  induction r generalizing D with
  | zero => simp_rw [liftedExpectSameRow_zero, gamma0SameRow_add_const]
  | succ r ih =>
    rw [liftedExpectSameRow_succ, liftedExpectSameRow_succ]
    exact liftedReweight_add_const β s V hm σ D c fun D' ↦
      ih (fun i ↦ hm i.succ) (fun i ↦ σ i.succ) D'

/-- Invariance of `liftedExpect2` under uniform constant shifts of the base energy table. -/
lemma liftedExpect2_add_const {N l r c₀ : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ)
    (Φ₂ : (Fin l × Fin l) → (Fin l × Fin l) → ℝ) (c : ℝ) :
    liftedExpect2 N l β s V r c₀ m σ (fun p ↦ D p + c) Φ₂ =
      liftedExpect2 N l β s V r c₀ m σ D Φ₂ := by
  induction r generalizing c₀ D with
  | zero =>
    cases c₀ with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add_const β s V hm]
    | succ c₀ => simp_rw [liftedExpect2_zero_succ, gamma0_add_const]
  | succ r ih =>
    cases c₀ with
    | zero => simp_rw [liftedExpect2_zero, liftedExpectPair_def, liftedExpect_add_const β s V hm]
    | succ c₀ =>
      rw [liftedExpect2_succ_succ, liftedExpect2_succ_succ]
      exact liftedReweight_add_const β s V hm σ D c fun D' ↦
        ih (fun i ↦ hm i.succ) (fun i ↦ σ i.succ) D'

end LiftedParisiCascade

end Papers.arxiv_2311_18106
