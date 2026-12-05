module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz
import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.GStability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# IMEX-BDF Coefficients, Truncation Defect Bounds, and Multiplier Identities

Formalizes the $(\alpha, \gamma, \beta)$ coefficients of $q$-th order $\mathrm{IMEX\text{-}BDF}$
schemes ($1 \le q \le 4$), Banach-space Taylor truncation defect bounds, scalar and $H$-weighted
vector multiplier identities, and spectral norm equivalences for multistep quadratic forms.

## Main declarations

* `Papers.arxiv_2310_05342.imexBdfAlpha`, `Papers.arxiv_2310_05342.imexBdfGamma`,
  `Papers.arxiv_2310_05342.imexBdfBeta`, `Papers.arxiv_2310_05342.imexBdfImplicitLM`.
* `Papers.arxiv_2310_05342.exists_imexBdf_implicit_defect_bound`,
  `Papers.arxiv_2310_05342.exists_imexBdf_explicit_defect_bound`.
* `Papers.arxiv_2310_05342.scalarQuadForm`, `Papers.arxiv_2310_05342.weightedQuadForm`,
  `Papers.arxiv_2310_05342.IsImexBdfMultiplier`,
  `Papers.arxiv_2310_05342.isImexBdfMultiplier_one`,
  `Papers.arxiv_2310_05342.isImexBdfMultiplier_two`,
  `Papers.arxiv_2310_05342.exists_imexBdf_scalar_multiplier`.
* `Papers.arxiv_2310_05342.imexBdf_vector_multiplier_identities`,
  `Papers.arxiv_2310_05342.exists_pos_bounds_weightedQuadForm`,
  `Papers.arxiv_2310_05342.weightedQuadForm_nonneg_and_le`.

## Source correspondence

* `arXiv:2310.05342v1`, `\label{subsec:IMEX-BDF}` (`main.tex` lines 228–358),
  `\label{stability-err}` (line 586),
  and proof of `\label{lemma-truncation}` (lines 838–854).

## Formalization Notes

None.
-/

public section
open Matrix Polynomial
namespace Papers.arxiv_2310_05342

section CoefficientsAndConsistency

/-- Normalized implicit step coefficients $(\alpha_0, \dots, \alpha_q)$ for $1 \le q \le 4$. -/
noncomputable def imexBdfAlpha : (q : ℕ) → Fin (q + 1) → ℝ
  | 1 => ![-1, 1] | 2 => ![1 / 3, -4 / 3, 1] | 3 => ![-2 / 11, 9 / 11, -18 / 11, 1]
  | 4 => ![3 / 25, -16 / 25, 36 / 25, -48 / 25, 1] | _ => 0

/-- Normalized explicit extrapolation coefficients $(\gamma_0, \dots, \gamma_{q-1})$. -/
noncomputable def imexBdfGamma : (q : ℕ) → Fin q → ℝ
  | 1 => ![1] | 2 => ![-2 / 3, 4 / 3] | 3 => ![6 / 11, -18 / 11, 18 / 11]
  | 4 => ![-12 / 25, 48 / 25, -72 / 25, 48 / 25] | _ => 0

/-- Normalized implicit stiff-source weight $\beta > 0$ for $q \in \{1, 2, 3, 4\}$. -/
noncomputable def imexBdfBeta : ℕ → ℝ
  | 1 => 1 | 2 => 2 / 3 | 3 => 6 / 11 | 4 => 12 / 25 | _ => 0

@[simp, grind =] theorem imexBdfAlpha_one : imexBdfAlpha 1 = ![-1, 1] := by rfl
@[simp, grind =] theorem imexBdfAlpha_two : imexBdfAlpha 2 = ![1 / 3, -4 / 3, 1] := by rfl
@[simp, grind =] theorem imexBdfAlpha_three :
    imexBdfAlpha 3 = ![-2 / 11, 9 / 11, -18 / 11, 1] := by rfl
@[simp, grind =] theorem imexBdfAlpha_four :
    imexBdfAlpha 4 = ![3 / 25, -16 / 25, 36 / 25, -48 / 25, 1] := by rfl
@[simp, grind =] theorem imexBdfGamma_one : imexBdfGamma 1 = ![1] := by rfl
@[simp, grind =] theorem imexBdfGamma_two : imexBdfGamma 2 = ![-2 / 3, 4 / 3] := by rfl
@[simp, grind =] theorem imexBdfGamma_three :
    imexBdfGamma 3 = ![6 / 11, -18 / 11, 18 / 11] := by rfl
@[simp, grind =] theorem imexBdfGamma_four :
    imexBdfGamma 4 = ![-12 / 25, 48 / 25, -72 / 25, 48 / 25] := by rfl
@[simp, grind =] theorem imexBdfBeta_one : imexBdfBeta 1 = 1 := by rfl
@[simp, grind =] theorem imexBdfBeta_two : imexBdfBeta 2 = 2 / 3 := by rfl
@[simp, grind =] theorem imexBdfBeta_three : imexBdfBeta 3 = 6 / 11 := by rfl
@[simp, grind =] theorem imexBdfBeta_four : imexBdfBeta 4 = 12 / 25 := by rfl

/-- The implicit stiff weight $\beta_q$ is strictly positive for $1 \le q \le 4$. -/
theorem imexBdfBeta_pos {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) : 0 < imexBdfBeta q := by
  interval_cases q <;> norm_num [imexBdfBeta]

/-- Every normalized $\mathrm{IMEX\text{-}BDF}$ stencil ($1 \le q \le 4$) has $\alpha_q = 1$. -/
theorem imexBdfAlpha_last {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    imexBdfAlpha q (Fin.last q) = 1 := by interval_cases q <;> rfl

/-- Zero-order consistency $\sum_{i=0}^q \alpha_i = 0$ for $1 \le q \le 4$. -/
theorem imexBdfAlpha_sum_eq_zero {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ∑ i : Fin (q + 1), imexBdfAlpha q i = 0 := by
  interval_cases q <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five] <;> norm_num

/-- Extrapolation consistency $\sum_{i=0}^{q-1} \gamma_i = \beta$ for $1 \le q \le 4$. -/
theorem imexBdfGamma_sum_eq_beta {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ∑ i : Fin q, imexBdfGamma q i = imexBdfBeta q := by
  interval_cases q <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num

/-- Underlying $q$-step implicit `LinearMultistep` method $(\alpha, (0, \dots, 0, \beta))$. -/
noncomputable def imexBdfImplicitLM (q : ℕ) : LinearMultistep q :=
  ⟨imexBdfAlpha q, Pi.single (Fin.last q) (imexBdfBeta q)⟩

theorem imexBdfImplicitLM_def (q : ℕ) :
    imexBdfImplicitLM q = ⟨imexBdfAlpha q, Pi.single (Fin.last q) (imexBdfBeta q)⟩ := by rfl
@[simp, grind =] theorem imexBdfImplicitLM_alpha (q : ℕ) :
    (imexBdfImplicitLM q).alpha = imexBdfAlpha q := by rfl
@[simp, grind =] theorem imexBdfImplicitLM_beta (q : ℕ) :
    (imexBdfImplicitLM q).beta = Pi.single (Fin.last q) (imexBdfBeta q) := by rfl

/-- For $q = 1$, `imexBdfImplicitLM 1` coincides with `LinearMultistep.bdf1`. -/
theorem imexBdfImplicitLM_one : imexBdfImplicitLM 1 = LinearMultistep.bdf1 := by
  ext i <;> fin_cases i <;> rfl

/-- For $q = 2$, `imexBdfImplicitLM 2` coincides with `LinearMultistep.bdf2`. -/
theorem imexBdfImplicitLM_two : imexBdfImplicitLM 2 = LinearMultistep.bdf2 := by
  ext i <;> fin_cases i <;> rfl

/-- For $q = 3$, `imexBdfImplicitLM 3` coincides with `LinearMultistep.bdf3`. -/
theorem imexBdfImplicitLM_three : imexBdfImplicitLM 3 = LinearMultistep.bdf3 := by
  ext i <;> fin_cases i <;> rfl

/-- For $1 \le q \le 4$, `imexBdfImplicitLM q` is normalized ($\alpha_q = 1$). -/
theorem isNormalized_imexBdfImplicitLM {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    (imexBdfImplicitLM q).IsNormalized := imexBdfAlpha_last hq1 hq4

/-- For $1 \le q \le 4$, `imexBdfImplicitLM q` is consistent of order $q$. -/
theorem isConsistentOfOrder_imexBdfImplicitLM {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    (imexBdfImplicitLM q).IsConsistentOfOrder q := by
  interval_cases q
  · exact imexBdfImplicitLM_one ▸ LinearMultistep.isConsistentOfOrder_bdf1
  · exact imexBdfImplicitLM_two ▸ LinearMultistep.isConsistentOfOrder_bdf2
  · exact imexBdfImplicitLM_three ▸ LinearMultistep.isConsistentOfOrder_bdf3
  · intro r hr; interval_cases r <;>
      (simp [imexBdfImplicitLM, Fin.sum_univ_five, Fin.last, Nat.factorial]; norm_num)

private noncomputable def multistepDefectConst {q : ℕ} (M_lm : LinearMultistep q) : ℝ :=
  (∑ j : Fin (q + 1), ((((j : ℕ) : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ)) * |M_lm.alpha j| +
    (((j : ℕ) : ℝ) ^ q / (q.factorial : ℝ)) * |M_lm.beta j|)) + 1

private lemma norm_defect_le_const {q : ℕ} (M_lm : LinearMultistep q) (hq1 : 1 ≤ q)
    (hcons : M_lm.IsConsistentOfOrder q) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {y : ℝ → E} {t₀ dt M : ℝ} (hy : ContDiff ℝ (q + 1 : ℕ) y) (hdt : 0 ≤ dt)
    (hM : ∀ τ ∈ Set.Icc t₀ (t₀ + (q : ℝ) * dt), ‖iteratedDeriv (q + 1) y τ‖ ≤ M) :
    ‖M_lm.multistepDefect y (deriv y) t₀ dt‖ ≤ multistepDefectConst M_lm * M * dt ^ (q + 1) := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans <|
    hM t₀ ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hdt)⟩
  refine (LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder M_lm hq1 hcons hy hdt
    hM).trans ?_
  dsimp [multistepDefectConst]; have := pow_nonneg hdt (q + 1); nlinarith

/-- Banach-space Taylor truncation bound for the implicit BDF part ($1 \le q \le 4$). -/
theorem exists_imexBdf_implicit_defect_bound {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (u : ℝ → E) (t₀ dt M : ℝ), ContDiff ℝ (q + 1 : ℕ) u → 0 ≤ dt →
      (∀ τ ∈ Set.Icc t₀ (t₀ + (q : ℝ) * dt), ‖iteratedDeriv (q + 1) u τ‖ ≤ M) →
      ‖(∑ i : Fin (q + 1), imexBdfAlpha q i • u (t₀ + (i : ℝ) * dt)) -
          (imexBdfBeta q * dt) • deriv u (t₀ + (q : ℝ) * dt)‖ ≤ C * M * dt ^ (q + 1) := by
  let M_lm := imexBdfImplicitLM q
  refine ⟨multistepDefectConst M_lm, by dsimp [multistepDefectConst]; positivity,
    fun {E} _ _ _ u t₀ dt M hu hdt hM ↦ ?_⟩
  have hdef_eq : M_lm.multistepDefect u (deriv u) t₀ dt =
      (∑ i : Fin (q + 1), imexBdfAlpha q i • u (t₀ + (i : ℝ) * dt)) -
        (imexBdfBeta q * dt) • deriv u (t₀ + (q : ℝ) * dt) := by
    rw [LinearMultistep.multistepDefect_apply, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single (Fin.last q)]
    · simp [M_lm, imexBdfImplicitLM, mul_comm dt]
    · intro j _ hj; simp [M_lm, imexBdfImplicitLM, Pi.single_eq_of_ne hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  exact hdef_eq ▸ norm_defect_le_const M_lm hq1 (isConsistentOfOrder_imexBdfImplicitLM hq1 hq4)
    hu hdt hM

private noncomputable def imexBdfExplicitAuxLM (q : ℕ) : LinearMultistep q :=
  ⟨0, Fin.snoc (-imexBdfGamma q) (imexBdfBeta q)⟩

private lemma isConsistentOfOrder_imexBdfExplicitAuxLM {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    (imexBdfExplicitAuxLM q).IsConsistentOfOrder q := by
  interval_cases q <;> intro r hr <;> interval_cases r <;>
    simp [imexBdfExplicitAuxLM, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four,
      Fin.sum_univ_five, Nat.factorial] <;> norm_num

/-- Banach-space Taylor truncation bound for the explicit extrapolation part ($1 \le q \le 4$). -/
theorem exists_imexBdf_explicit_defect_bound {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (v : ℝ → E) (t₀ dt M : ℝ), ContDiff ℝ (q : ℕ) v → 0 ≤ dt →
      (∀ τ ∈ Set.Icc t₀ (t₀ + (q : ℝ) * dt), ‖iteratedDeriv q v τ‖ ≤ M) →
      ‖dt • (∑ i : Fin q, imexBdfGamma q i • v (t₀ + (i : ℝ) * dt)) -
          (imexBdfBeta q * dt) • v (t₀ + (q : ℝ) * dt)‖ ≤ C * M * dt ^ (q + 1) := by
  let M_lm := imexBdfExplicitAuxLM q
  refine ⟨multistepDefectConst M_lm, by dsimp [multistepDefectConst]; positivity,
    fun {E} _ _ _ v t₀ dt M hv hdt hM ↦ ?_⟩
  let y : ℝ → E := fun t ↦ ∫ s in t₀..t, v s
  have hy_hd (t : ℝ) : HasDerivAt y (v t) t := intervalIntegral.integral_hasDerivAt_right
    (hv.continuous.intervalIntegrable t₀ t)
    (hv.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    hv.continuous.continuousAt
  have hy_deriv : deriv y = v := funext fun t ↦ (hy_hd t).deriv
  have hy_cd : ContDiff ℝ (q + 1 : ℕ) y := by
    rw [show ((q + 1 : ℕ) : WithTop ℕ∞) = (q : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hy_hd t).differentiableAt,
      fun h ↦ absurd h WithTop.coe_ne_top, hy_deriv.symm ▸ hv⟩
  have hdef_eq : M_lm.multistepDefect y (deriv y) t₀ dt =
      dt • (∑ i : Fin q, imexBdfGamma q i • v (t₀ + (i : ℝ) * dt)) -
        (imexBdfBeta q * dt) • v (t₀ + (q : ℝ) * dt) := by
    rw [LinearMultistep.multistepDefect_apply, hy_deriv, Fin.sum_univ_castSucc]
    simp only [M_lm, imexBdfExplicitAuxLM, Pi.zero_apply, zero_smul, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.neg_apply, Fin.val_castSucc, Fin.val_last, mul_neg, neg_smul,
      zero_sub, neg_neg, Finset.smul_sum, smul_smul]; rw [← sub_eq_add_neg, mul_comm dt]
  exact hdef_eq ▸ norm_defect_le_const M_lm hq1
    (isConsistentOfOrder_imexBdfExplicitAuxLM hq1 hq4) hy_cd hdt
    (fun τ hτ ↦ by rw [iteratedDeriv_succ', hy_deriv]; exact hM τ hτ)

end CoefficientsAndConsistency

section ScalarMultipliers

/-- Scalar quadratic form $G(u_1, \dots, u_m) = \sum_{i, j} G_{ij} u_i u_j$. -/
def scalarQuadForm {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, G i j * u i * u j
theorem scalarQuadForm_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    scalarQuadForm G u = ∑ i, ∑ j, G i j * u i * u j := by rfl
@[simp, grind =] theorem scalarQuadForm_apply {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) : scalarQuadForm G u = ∑ i, ∑ j, G i j * u i * u j := by rfl
theorem scalarQuadForm_zero_right {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    scalarQuadForm G 0 = 0 := by simp [scalarQuadForm]
theorem scalarQuadForm_zero_left {m : ℕ} (u : Fin m → ℝ) :
    scalarQuadForm (0 : Matrix (Fin m) (Fin m) ℝ) u = 0 := by simp [scalarQuadForm]

/-- Matrix-weighted multistep quadratic form $G_H(u) = \sum_{i, j} G_{ij} (u_i, u_j)_H$. -/
noncomputable def weightedQuadForm {m d : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j, G i j * Matrix.weightedInner H (u i) (u j)
theorem weightedQuadForm_def {m d : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedQuadForm G H u = ∑ i, ∑ j, G i j * Matrix.weightedInner H (u i) (u j) := by rfl
@[simp, grind =] theorem weightedQuadForm_apply {m d : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedQuadForm G H u = ∑ i, ∑ j, G i j * Matrix.weightedInner H (u i) (u j) := by rfl
theorem weightedQuadForm_zero_right {m d : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : weightedQuadForm G H 0 = 0 := by simp [weightedQuadForm]
theorem weightedQuadForm_zero_left {m d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedQuadForm (0 : Matrix (Fin m) (Fin m) ℝ) H u = 0 := by simp [weightedQuadForm]

/-- Scalar $\mathrm{IMEX\text{-}BDF}$ multiplier data $(G, A_{\mathrm{mat}}, \eta, c, d_1, d_2)$
of order $q$: $G \succ 0$, $A_{\mathrm{mat}} \succeq 0$, $d_1 > 0$, and both telescoping
multiplier identities hold for all $(u_0, \dots, u_q) \in \mathbb{R}^{q+1}$. -/
def IsImexBdfMultiplier (q : ℕ) (G : Matrix (Fin q) (Fin q) ℝ)
    (A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ) (η : Fin (q - 1) → ℝ) (c : Fin q → ℝ)
    (d₁ d₂ : ℝ) : Prop :=
  G.PosDef ∧ A_mat.PosSemidef ∧ 0 < d₁ ∧
    (∀ u : Fin (q + 1) → ℝ,
      (u (Fin.last q) - ∑ i : Fin (q - 1), η i * u ⟨i.1 + 1, by omega⟩) *
          (∑ i : Fin (q + 1), imexBdfAlpha q i * u i) =
        scalarQuadForm G (fun i : Fin q ↦ u i.succ) -
          scalarQuadForm G (fun i : Fin q ↦ u i.castSucc) +
          d₁ * (u (Fin.last q) - ∑ i : Fin (q - 1), η i * u ⟨i.1 + 1, by omega⟩ -
            d₂ * ∑ i : Fin q, imexBdfGamma q i * u i.castSucc) ^ 2) ∧
    (∀ u : Fin (q + 1) → ℝ,
      (u (Fin.last q) - ∑ i : Fin (q - 1), η i * u ⟨i.1 + 1, by omega⟩) * u (Fin.last q) =
        scalarQuadForm A_mat (fun i : Fin (q - 1) ↦ u ⟨i.1 + 2, by omega⟩) -
          scalarQuadForm A_mat (fun i : Fin (q - 1) ↦ u ⟨i.1 + 1, by omega⟩) +
          (∑ i : Fin q, c i * u i.succ) ^ 2)

@[simp, grind =] theorem isImexBdfMultiplier_iff {q : ℕ} {G : Matrix (Fin q) (Fin q) ℝ}
    {A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ} {η : Fin (q - 1) → ℝ} {c : Fin q → ℝ}
    {d₁ d₂ : ℝ} : IsImexBdfMultiplier q G A_mat η c d₁ d₂ ↔
      G.PosDef ∧ A_mat.PosSemidef ∧ 0 < d₁ ∧
        (∀ u : Fin (q + 1) → ℝ,
          (u (Fin.last q) - ∑ i : Fin (q - 1), η i * u ⟨i.1 + 1, by omega⟩) *
              (∑ i : Fin (q + 1), imexBdfAlpha q i * u i) =
            scalarQuadForm G (fun i : Fin q ↦ u i.succ) -
              scalarQuadForm G (fun i : Fin q ↦ u i.castSucc) +
              d₁ * (u (Fin.last q) - ∑ i : Fin (q - 1), η i * u ⟨i.1 + 1, by omega⟩ -
                d₂ * ∑ i : Fin q, imexBdfGamma q i * u i.castSucc) ^ 2) ∧
        (∀ u : Fin (q + 1) → ℝ,
          (u (Fin.last q) - ∑ i : Fin (q - 1), η i * u ⟨i.1 + 1, by omega⟩) * u (Fin.last q) =
            scalarQuadForm A_mat (fun i : Fin (q - 1) ↦ u ⟨i.1 + 2, by omega⟩) -
              scalarQuadForm A_mat (fun i : Fin (q - 1) ↦ u ⟨i.1 + 1, by omega⟩) +
              (∑ i : Fin q, c i * u i.succ) ^ 2) := by rfl

private lemma scalarQuadForm_eq_dotProduct {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : star x ⬝ᵥ (G *ᵥ x) = scalarQuadForm G x := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, scalarQuadForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma scalarQuadForm_smul {m : ℕ} (r : ℝ) (M_mat : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) : scalarQuadForm (r • M_mat) v = r * scalarQuadForm M_mat v := by
  simp only [scalarQuadForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma scalarQuadForm_fin1 (G : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 1 → ℝ) :
    scalarQuadForm G x = G 0 0 * x 0 ^ 2 := by simp only [scalarQuadForm, Fin.sum_univ_one]; ring
private lemma scalarQuadForm_fin2 (G : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    scalarQuadForm G x = G 0 0 * x 0 ^ 2 + (G 0 1 + G 1 0) * x 0 * x 1 + G 1 1 * x 1 ^ 2 := by
  simp only [scalarQuadForm, Fin.sum_univ_two]; ring
private lemma scalarQuadForm_fin3 (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    scalarQuadForm G x = G 0 0 * x 0 ^ 2 + G 1 1 * x 1 ^ 2 + G 2 2 * x 2 ^ 2 +
      (G 0 1 + G 1 0) * x 0 * x 1 + (G 0 2 + G 2 0) * x 0 * x 2 +
      (G 1 2 + G 2 1) * x 1 * x 2 := by simp only [scalarQuadForm, Fin.sum_univ_three]; ring
private lemma scalarQuadForm_fin4 (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    scalarQuadForm G x = G 0 0 * x 0 ^ 2 + G 1 1 * x 1 ^ 2 + G 2 2 * x 2 ^ 2 + G 3 3 * x 3 ^ 2 +
      (G 0 1 + G 1 0) * x 0 * x 1 + (G 0 2 + G 2 0) * x 0 * x 2 + (G 0 3 + G 3 0) * x 0 * x 3 +
      (G 1 2 + G 2 1) * x 1 * x 2 + (G 1 3 + G 3 1) * x 1 * x 3 +
      (G 2 3 + G 3 2) * x 2 * x 3 := by simp only [scalarQuadForm, Fin.sum_univ_four]; ring
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl
private lemma fin_idx_q1 : (Fin.last 1 : Fin 2) = 1 ∧ ((0 : Fin 1).succ : Fin 2) = 1 ∧
    ((0 : Fin 1).castSucc : Fin 2) = 0 := ⟨rfl, rfl, rfl⟩
private lemma fin_idx_q2 (h1 : (0 : Fin 1).1 + 1 < 3) :
    (Fin.last 2 : Fin 3) = 2 ∧ (⟨(0 : Fin 1).1 + 1, h1⟩ : Fin 3) = 1 ∧
      ((0 : Fin 2).succ : Fin 3) = 1 ∧ ((1 : Fin 2).succ : Fin 3) = 2 ∧
      ((0 : Fin 2).castSucc : Fin 3) = 0 ∧ ((1 : Fin 2).castSucc : Fin 3) = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma fin_idx_q3 (h01 : (0 : Fin 2).1 + 1 < 4) (h11 : (1 : Fin 2).1 + 1 < 4)
    (h02 : (0 : Fin 2).1 + 2 < 4) (h12 : (1 : Fin 2).1 + 2 < 4) :
    (Fin.last 3 : Fin 4) = 3 ∧ (⟨(0 : Fin 2).1 + 1, h01⟩ : Fin 4) = 1 ∧
      (⟨(1 : Fin 2).1 + 1, h11⟩ : Fin 4) = 2 ∧ (⟨(0 : Fin 2).1 + 2, h02⟩ : Fin 4) = 2 ∧
      (⟨(1 : Fin 2).1 + 2, h12⟩ : Fin 4) = 3 ∧ ((0 : Fin 3).succ : Fin 4) = 1 ∧
      ((1 : Fin 3).succ : Fin 4) = 2 ∧ ((2 : Fin 3).succ : Fin 4) = 3 ∧
      ((0 : Fin 3).castSucc : Fin 4) = 0 ∧ ((1 : Fin 3).castSucc : Fin 4) = 1 ∧
      ((2 : Fin 3).castSucc : Fin 4) = 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma fin_idx_q4 (h01 : (0 : Fin 3).1 + 1 < 5) (h11 : (1 : Fin 3).1 + 1 < 5)
    (h21 : (2 : Fin 3).1 + 1 < 5) :
    (Fin.last 4 : Fin 5) = 4 ∧ (⟨(0 : Fin 3).1 + 1, h01⟩ : Fin 5) = 1 ∧
      (⟨(1 : Fin 3).1 + 1, h11⟩ : Fin 5) = 2 ∧ (⟨(2 : Fin 3).1 + 1, h21⟩ : Fin 5) = 3 ∧
      ((0 : Fin 4).succ : Fin 5) = 1 ∧ ((1 : Fin 4).succ : Fin 5) = 2 ∧
      ((2 : Fin 4).succ : Fin 5) = 3 ∧ ((3 : Fin 4).succ : Fin 5) = 4 ∧
      ((0 : Fin 4).castSucc : Fin 5) = 0 ∧ ((1 : Fin 4).castSucc : Fin 5) = 1 ∧
      ((2 : Fin 4).castSucc : Fin 5) = 2 ∧ ((3 : Fin 4).castSucc : Fin 5) = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma sq_zero_of_pos_mul_nonpos {a y : ℝ} (ha : 0 < a) (h : a * y ^ 2 ≤ 0) : y = 0 :=
  sq_eq_zero_iff.mp <| le_antisymm (by by_contra! hy; linarith [mul_pos ha hy]) (sq_nonneg y)
private lemma eq_zero_of_four_sq_nonpos {a₀ a₁ a₂ a₃ y₀ y₁ y₂ y₃ : ℝ}
    (h₀ : 0 < a₀) (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃)
    (h : a₀ * y₀ ^ 2 + a₁ * y₁ ^ 2 + a₂ * y₂ ^ 2 + a₃ * y₃ ^ 2 ≤ 0) :
    y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 := by
  have t₀ := mul_nonneg h₀.le (sq_nonneg y₀); have t₁ := mul_nonneg h₁.le (sq_nonneg y₁)
  have t₂ := mul_nonneg h₂.le (sq_nonneg y₂); have t₃ := mul_nonneg h₃.le (sq_nonneg y₃)
  exact ⟨sq_zero_of_pos_mul_nonpos h₀ (by linarith), sq_zero_of_pos_mul_nonpos h₁ (by linarith),
    sq_zero_of_pos_mul_nonpos h₂ (by linarith), sq_zero_of_pos_mul_nonpos h₃ (by linarith)⟩
private lemma sqrt_lt_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hx : 0 ≤ x)
    (h1 : lo ^ 2 < x) (h2 : x < hi ^ 2) : lo < Real.sqrt x ∧ Real.sqrt x < hi :=
  ⟨Real.sqrt_sq hlo ▸ Real.sqrt_lt_sqrt (sq_nonneg lo) h1,
   Real.sqrt_sq hhi ▸ Real.sqrt_lt_sqrt hx h2⟩

/-- Explicit scalar $\mathrm{IMEX\text{-}BDF}$ multiplier for $q = 1$. -/
theorem isImexBdfMultiplier_one :
    IsImexBdfMultiplier 1 (Matrix.of ![![1 / 2]]) 0 ![] ![1] (1 / 2) 1 := by
  obtain ⟨fl, fs, fc⟩ := fin_idx_q1; dsimp only [IsImexBdfMultiplier, Nat.reduceAdd, Nat.reduceSub]
  refine ⟨?_, Matrix.PosSemidef.zero, by norm_num, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    rw [scalarQuadForm_eq_dotProduct, scalarQuadForm_fin1]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simp only [Matrix.of_apply, Matrix.cons_val_zero]; positivity
  · simp only [scalarQuadForm_fin1, imexBdfAlpha_one, imexBdfGamma_one, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, fl, fs, fc]; ring
  · simp only [scalarQuadForm_zero_left, Fin.sum_univ_one, Fin.sum_univ_zero,
      Matrix.cons_val_zero, fl, fs]; ring

/-- Explicit scalar $\mathrm{IMEX\text{-}BDF}$ multiplier for $q = 2$. -/
theorem isImexBdfMultiplier_two :
    IsImexBdfMultiplier 2 (Matrix.of ![![1 / 6, -1 / 3], ![-1 / 3, 5 / 6]]) 0 ![0] ![0, 1]
      (1 / 6) (3 / 2) := by
  obtain ⟨fl, fk1, fs0, fs1, fc0, fc1⟩ := fin_idx_q2 (by omega)
  dsimp only [IsImexBdfMultiplier, Nat.reduceAdd, Nat.reduceSub]
  refine ⟨?_, Matrix.PosSemidef.zero, by norm_num, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    rw [scalarQuadForm_eq_dotProduct, scalarQuadForm_fin2]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 6 : ℝ) * x 0 ^ 2 + (-1 / 3 + -1 / 3) * x 0 * x 1 + 5 / 6 * x 1 ^ 2 =
        1 / 6 * (x 0 - 2 * x 1) ^ 2 + 1 / 6 * x 1 ^ 2 + 1 * 0 ^ 2 + 1 * 0 ^ 2 by ring]
    by_contra! hle
    obtain ⟨hy0, hx1, _, _⟩ := eq_zero_of_four_sq_nonpos (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one hle
    have hx0 : x 0 = 0 := by linarith
    exact hx (by ext i; fin_cases i <;> assumption)
  · simp only [scalarQuadForm_fin2, imexBdfAlpha_two, imexBdfGamma_two, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec3_2, fl, fk1, fs0, fs1, fc0, fc1]; ring
  · simp only [scalarQuadForm_zero_left, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, fl, fk1, fs0, fs1]; ring

private lemma exists_q3_c_tuple {s : ℝ} (hs_lo : (207 / 1000 : ℝ) < s) (hs_hi : s < 208 / 1000) :
    ∃ c₀ c₁ c₂ : ℝ, 2 * c₀ * c₂ = s ∧ c₁ * (c₀ + c₂) = -s ∧ c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 = 1 := by
  let f : ℝ → ℝ := fun p ↦ p ^ 4 - (1 + s) * p ^ 2 + s ^ 2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨p, ⟨hp_lo, _⟩, hp⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hf_cont.continuousOn
    ⟨show f 1 ≤ 0 by dsimp [f]; nlinarith, show 0 ≤ f 2 by dsimp [f]; nlinarith⟩
  dsimp [f] at hp; have hp_ne : p ≠ 0 := by linarith
  obtain ⟨q, hq_def⟩ : ∃ x : ℝ, x = Real.sqrt (p ^ 2 - 2 * s) := ⟨_, rfl⟩
  have hq : q ^ 2 = p ^ 2 - 2 * s := hq_def ▸ Real.sq_sqrt (by nlinarith)
  refine ⟨(p - q) / 2, -s / p, (p + q) / 2, by linear_combination -1 / 2 * hq, ?_, ?_⟩
  · rw [show (p - q) / 2 + (p + q) / 2 = p by ring]; exact div_mul_cancel₀ (-s) hp_ne
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
    have hc1 : p ^ 2 * (-s / p) ^ 2 = s ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hp_ne)]; ring
    linear_combination p ^ 2 / 2 * hq + hc1 + hp

private lemma exists_imexBdf_scalar_multiplier_three :
    ∃ (G : Matrix (Fin 3) (Fin 3) ℝ) (A_mat : Matrix (Fin 2) (Fin 2) ℝ)
      (η : Fin 2 → ℝ) (c : Fin 3 → ℝ) (d₁ d₂ : ℝ), IsImexBdfMultiplier 3 G A_mat η c d₁ d₂ := by
  obtain ⟨s, hs_def⟩ : ∃ x : ℝ, x = (9 - Real.sqrt 30) / 17 := ⟨_, rfl⟩
  obtain ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_lt_bounds (x := 30) (lo := 5477 / 1000) (hi := 5478 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs_lo : (207 / 1000 : ℝ) < s := by rw [hs_def]; linarith
  have hs_hi : s < 208 / 1000 := by rw [hs_def]; linarith
  have hs_quad : 17 * s ^ 2 - 18 * s + 3 = 0 := by
    rw [hs_def]; linear_combination (1 / 17 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)
  obtain ⟨c₀, c₁, c₂, hc_prod, hc_mid, hc_norm⟩ := exists_q3_c_tuple hs_lo hs_hi
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![(2 - 2 * s) / 22, (-6 + 6 * s) / 22, (6 - 6 * s) / 22],
      ![(-6 + 6 * s) / 22, (17 - 11 * s) / 22, (-18 + 12 * s) / 22],
      ![(6 - 6 * s) / 22, (-18 + 12 * s) / 22, (23 - 17 * s) / 22]]
  let A_mat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![c₀ ^ 2, c₀ * c₁], ![c₀ * c₁, c₀ ^ 2 + c₁ ^ 2]]
  obtain ⟨fl, fk01, fk11, fk02, fk12, fs0, fs1, fs2, fc0, fc1, fc2⟩ :=
    fin_idx_q3 (by omega) (by omega) (by omega) (by omega)
  refine ⟨G, A_mat, ![-s, 2 * s], ![c₀, c₁, c₂], (17 * s - 1) / 22, 11 * (1 - s) / 6, ?_⟩
  dsimp only [IsImexBdfMultiplier, Nat.reduceAdd, Nat.reduceSub]
  refine ⟨?_, ?_, by linarith, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [G], fun x hx ↦ ?_⟩
    rw [scalarQuadForm_eq_dotProduct, scalarQuadForm_fin3]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2]
    have h7s : 0 < 7 * s - 1 := by linarith
    by_contra! hle; have hprod := mul_nonpos_of_nonneg_of_nonpos h7s.le hle
    have hdecomp : (7 * s - 1) * ((2 - 2 * s) / 22 * x 0 ^ 2 + (17 - 11 * s) / 22 * x 1 ^ 2 +
          (23 - 17 * s) / 22 * x 2 ^ 2 + ((-6 + 6 * s) / 22 + (-6 + 6 * s) / 22) * x 0 * x 1 +
          ((6 - 6 * s) / 22 + (6 - 6 * s) / 22) * x 0 * x 2 +
          ((-18 + 12 * s) / 22 + (-18 + 12 * s) / 22) * x 1 * x 2) =
        ((7 * s - 1) * (1 - s) / 11) * (x 0 - 3 * x 1 + 3 * x 2) ^ 2 +
          (1 / 22 : ℝ) * ((7 * s - 1) * x 1 - 6 * s * x 2) ^ 2 +
          ((56 * s + 2) / 374) * x 2 ^ 2 + 1 * 0 ^ 2 := by
      linear_combination (-29 / 374 * x 2 ^ 2) * hs_quad
    rw [hdecomp] at hprod
    obtain ⟨hy0, hy1, hx2, _⟩ := eq_zero_of_four_sq_nonpos
      (by nlinarith) (by norm_num) (by linarith) zero_lt_one hprod
    have hx1 : x 1 = 0 := by
      rw [hx2, mul_zero, sub_zero] at hy1; exact (mul_eq_zero.mp hy1).resolve_left h7s.ne'
    have hx0 : x 0 = 0 := by linarith
    exact hx (by ext i; fin_cases i <;> assumption)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A_mat], fun x ↦ ?_⟩
    rw [scalarQuadForm_eq_dotProduct, scalarQuadForm_fin2]
    simp only [A_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show c₀ ^ 2 * x 0 ^ 2 + (c₀ * c₁ + c₀ * c₁) * x 0 * x 1 + (c₀ ^ 2 + c₁ ^ 2) * x 1 ^ 2 =
        (c₀ * x 0 + c₁ * x 1) ^ 2 + (c₀ * x 1) ^ 2 by ring]; positivity
  · simp only [scalarQuadForm_fin3, imexBdfAlpha_three, imexBdfGamma_three, G, Fin.sum_univ_four,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec3_2, vec4_2, vec4_3, fl, fk01, fk11, fs0, fs1, fs2, fc0, fc1, fc2]
    linear_combination ((1 / 22 : ℝ) * (u 0 - 2 * u 1 + u 2) *
      ((1 - s) * u 0 + (2 * s - 4) * u 1 + (5 - s) * u 2 - 2 * u 3)) * hs_quad
  · simp only [scalarQuadForm_fin2, A_mat, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2,
      fl, fk01, fk11, fk02, fk12, fs0, fs1, fs2]
    linear_combination (-u 1 * u 3) * hc_prod + (-2 * u 2 * u 3) * hc_mid + (-u 3 ^ 2) * hc_norm

private noncomputable def q4BOf (a : ℝ) : ℝ :=
  (4 * a + 1 - Real.sqrt ((9 * a ^ 2 - 8 * a + 2) / 2)) / 2
private def q4Conic (a b : ℝ) : ℝ := 62 * a ^ 2 - 99 * a * b + 37 * b ^ 2 + 64 * a - 42 * b + 8
private lemma exists_q4_conic_root :
    ∃ a b : ℝ, (1856 / 10000 : ℝ) ≤ a ∧ a ≤ 1857 / 10000 ∧ (11 / 20 : ℝ) ≤ b ∧
      b ≤ 11007 / 20000 ∧ 8 * b ^ 2 - (32 * a + 8) * b + (23 * a ^ 2 + 24 * a) = 0 ∧
      q4Conic a b = 0 := by
  let a₀ : ℝ := 1856 / 10000; let a₁ : ℝ := 1857 / 10000; let f := fun a ↦ q4Conic a (q4BOf a)
  have hf_cont : Continuous f := by dsimp [f, q4Conic, q4BOf]; fun_prop
  have hb_at {a lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
      (h1 : lo ^ 2 < (9 * a ^ 2 - 8 * a + 2) / 2) (h2 : (9 * a ^ 2 - 8 * a + 2) / 2 < hi ^ 2) :
      (4 * a + 1 - hi) / 2 < q4BOf a ∧ q4BOf a < (4 * a + 1 - lo) / 2 := by
    obtain ⟨s_lo, s_hi⟩ := sqrt_lt_bounds hlo hhi ((sq_nonneg lo).trans h1.le) h1 h2
    exact ⟨by dsimp [q4BOf]; linarith, by dsimp [q4BOf]; linarith⟩
  have hf_a₀ : 0 ≤ f a₀ := by
    obtain ⟨hb_lo, hb_hi⟩ := hb_at (a := a₀) (lo := 642349 / 1000000) (hi := 12847 / 20000)
      (by norm_num) (by norm_num) (by dsimp [a₀]; norm_num) (by dsimp [a₀]; norm_num)
    dsimp [f, q4Conic, a₀] at hb_lo hb_hi ⊢; nlinarith
  have hf_a₁ : f a₁ ≤ 0 := by
    obtain ⟨hb_lo, hb_hi⟩ := hb_at (a := a₁) (lo := 80271 / 125000) (hi := 642169 / 1000000)
      (by norm_num) (by norm_num) (by dsimp [a₁]; norm_num) (by dsimp [a₁]; norm_num)
    dsimp [f, q4Conic, a₁] at hb_lo hb_hi ⊢; nlinarith
  obtain ⟨a, ⟨ha_lo, ha_hi⟩, hfa⟩ := intermediate_value_Icc' (by dsimp [a₀, a₁]; norm_num)
    hf_cont.continuousOn ⟨hf_a₁, hf_a₀⟩
  let b := q4BOf a; let rad := (9 * a ^ 2 - 8 * a + 2) / 2
  have hrad_pos : 0 ≤ rad := by
    dsimp [rad]; linarith [sq_nonneg (3 * a - 4 / 3),
      show 9 * a ^ 2 - 8 * a + 2 = (3 * a - 4 / 3) ^ 2 + 2 / 9 by ring]
  obtain ⟨hb_lo, hb_hi⟩ := hb_at (a := a) (lo := 6421 / 10000) (hi := 6424 / 10000) (by norm_num)
    (by norm_num) (by dsimp [a₀, a₁] at ha_lo ha_hi; nlinarith)
    (by dsimp [a₀, a₁] at ha_lo ha_hi; nlinarith)
  have hconic1 : 8 * b ^ 2 - (32 * a + 8) * b + (23 * a ^ 2 + 24 * a) = 0 := by
    have hsq : Real.sqrt rad ^ 2 = rad := Real.sq_sqrt hrad_pos
    dsimp [b, q4BOf, rad] at hsq ⊢; linear_combination 2 * hsq
  exact ⟨a, b, ha_lo, ha_hi, by dsimp [a₀] at ha_lo; dsimp [b]; linarith,
    by dsimp [a₁] at ha_hi; dsimp [b]; linarith, hconic1, hfa⟩

private lemma exists_q4_second_identity {a b : ℝ} (ha_lo : (1856 / 10000 : ℝ) ≤ a)
    (ha_hi : a ≤ 1857 / 10000) (hb_lo : (11 / 20 : ℝ) ≤ b) (hb_hi : b ≤ 11007 / 20000) :
    let η : Fin 3 → ℝ := ![b - 2 * a, 5 * a - 3 * b, 3 * b - 4 * a]
    ∃ (A_mat : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 4 → ℝ), A_mat.PosSemidef ∧ ∀ u : Fin 5 → ℝ,
      (u (Fin.last 4) - ∑ i : Fin 3, η i * u ⟨i.1 + 1, by omega⟩) * u (Fin.last 4) =
        scalarQuadForm A_mat (fun i : Fin 3 ↦ u ⟨i.1 + 2, by omega⟩) -
          scalarQuadForm A_mat (fun i : Fin 3 ↦ u ⟨i.1 + 1, by omega⟩) +
          (∑ i : Fin 4, c i * u i.succ) ^ 2 := by
  intro η
  obtain ⟨η₀, η₁, η₂, hη₀, hη₁, hη₂⟩ :
      ∃ x y z : ℝ, x = b - 2 * a ∧ y = 5 * a - 3 * b ∧ z = 3 * b - 4 * a :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hη₀_pos : 0 < η₀ := by rw [hη₀]; linarith
  let P : ℝ[X] := -C η₀ - C η₁ * X - C η₂ * X ^ 2 + X ^ 3; let Q : ℝ[X] := X ^ 3
  have hQ_deg : Q.natDegree = 3 := natDegree_X_pow 3
  have hP_deg : P.natDegree ≤ 3 := by dsimp [P]; compute_degree!
  have hcop : IsCoprime P Q := (show IsCoprime P X from
    ⟨-C η₀⁻¹, C η₀⁻¹ * (-C η₁ - C η₂ * X + X ^ 2), by
      rw [show (-C η₀⁻¹) * P + (C η₀⁻¹ * (-C η₁ - C η₂ * X + X ^ 2)) * X = C η₀⁻¹ * C η₀ by
        dsimp [P]; ring, ← map_mul, inv_mul_cancel₀ hη₀_pos.ne', map_one]⟩).pow_right
  have hcirc : ∀ θ : ℝ, 0 ≤
      (aeval (Complex.exp (θ * Complex.I)) P *
        star (aeval (Complex.exp (θ * Complex.I)) Q)).re := fun θ ↦ by
    let z : ℂ := Complex.exp (θ * Complex.I); let w : ℂ := star z
    have hzw : z * w = 1 := by
      change z * star z = 1; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    have hw_norm : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 : ‖w‖ = 1 := by simp [w, z, Complex.norm_exp_ofReal_mul_I]
      have h2 := Complex.normSq_eq_norm_sq w; rw [h1, one_pow, Complex.normSq_apply] at h2; linarith
    have hprod : aeval z P * star (aeval z Q) =
        1 - (η₂ : ℂ) * w - (η₁ : ℂ) * w ^ 2 - (η₀ : ℂ) * w ^ 3 := by
      simp only [P, Q, map_add, map_sub, map_neg, map_mul, map_pow, aeval_C, aeval_X,
        Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, star_pow]
      change (-↑η₀ - ↑η₁ * z - ↑η₂ * z ^ 2 + z ^ 3) * w ^ 3 = _
      linear_combination
        (z ^ 2 * w ^ 2 + z * w + 1 - (η₂ : ℂ) * w * (z * w + 1) - (η₁ : ℂ) * w ^ 2) * hzw
    have hre : (aeval z P * star (aeval z Q)).re =
        1 - η₂ * w.re - η₁ * (2 * w.re ^ 2 - 1) - η₀ * (4 * w.re ^ 3 - 3 * w.re) := by
      rw [hprod]; simp only [pow_succ, pow_zero, one_mul, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination (η₁ + 3 * η₀ * w.re) * hw_norm
    rw [show aeval (Complex.exp (θ * Complex.I)) P *
        star (aeval (Complex.exp (θ * Complex.I)) Q) = aeval z P * star (aeval z Q) from rfl, hre]
    let t := w.re; have ht_hi : t ≤ 1 := by dsimp [t]; nlinarith [sq_nonneg w.im]
    rw [show 1 - η₂ * t - η₁ * (2 * t ^ 2 - 1) - η₀ * (4 * t ^ 3 - 3 * t) =
        4 * (b - 2 * a) * (1 - t) * t ^ 2 + (t / 2 - 2 * a) ^ 2 +
          (2 * b - 2 * a - 1 / 4) * t ^ 2 + (1 + 5 * a - 3 * b - 4 * a ^ 2) by
      rw [hη₀, hη₁, hη₂]; ring]
    linarith [mul_nonneg (mul_nonneg (show 0 ≤ 4 * (b - 2 * a) by linarith)
      (show 0 ≤ 1 - t by linarith)) (sq_nonneg t), sq_nonneg (t / 2 - 2 * a),
      mul_nonneg (show 0 ≤ 2 * b - 2 * a - 1 / 4 by linarith) (sq_nonneg t),
      show 0 ≤ 1 + 5 * a - 3 * b - 4 * a ^ 2 by nlinarith]
  have hpos_ext : ∀ ζ : ℂ, 1 < ‖ζ‖ → 0 < (aeval ζ P / aeval ζ Q).re :=
    Polynomial.re_div_pos_of_unitCircle_nonneg (hQ_deg.symm ▸ hP_deg) (pow_ne_zero 3 X_ne_zero)
      (by rw [hQ_deg, leadingCoeff_X_pow, show P.coeff 3 = 1 by simp [P, coeff_X_pow]]; norm_num)
      (fun ζ hζ ↦ by
        dsimp [Q]; rw [map_pow, aeval_X]; exact pow_ne_zero 3 (norm_ne_zero_iff.mp (by linarith)))
      hcirc
  obtain ⟨A_mat, c, hA_pos, hid⟩ := LinearMultistep.dahlquist_g_stability hP_deg hQ_deg.le
    (Or.inr hQ_deg) hcop hpos_ext
  obtain ⟨fl, fk01, fk11, fk21, fs0, fs1, fs2, fs3, _, _, _, _⟩ :=
    fin_idx_q4 (by omega) (by omega) (by omega)
  have hPc : P.coeff 0 = -η₀ ∧ P.coeff 1 = -η₁ ∧ P.coeff 2 = -η₂ ∧ P.coeff 3 = 1 := by
    simp [P, coeff_X_pow]
  have hQc : Q.coeff 0 = 0 ∧ Q.coeff 1 = 0 ∧ Q.coeff 2 = 0 ∧ Q.coeff 3 = 1 := by
    simp [Q, coeff_X_pow]
  have hv : ((0 : Fin 4) : ℕ) = 0 ∧ ((1 : Fin 4) : ℕ) = 1 ∧
      ((2 : Fin 4) : ℕ) = 2 ∧ ((3 : Fin 4) : ℕ) = 3 := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨A_mat, c, hA_pos.posSemidef, fun u ↦ ?_⟩
  have hid_u := hid (H := ℝ) (fun i : Fin 4 ↦ u i.succ)
  have hP_sum : (∑ i : Fin 4, P.coeff i • u i.succ) =
      u (Fin.last 4) - ∑ i : Fin 3, η i * u ⟨i.1 + 1, by omega⟩ := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2,
      hPc.1, hPc.2.1, hPc.2.2.1, hPc.2.2.2, smul_eq_mul, η, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec3_2, fl, fk01, fk11, fk21, fs0, fs1, fs2, fs3, hη₀, hη₁, hη₂]; ring
  have hQ_sum : (∑ j : Fin 4, Q.coeff j • u j.succ) = u (Fin.last 4) := by
    simp only [Fin.sum_univ_four, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2,
      hQc.1, hQc.2.1, hQc.2.2.1, hQc.2.2.2, smul_eq_mul, fl, fs3]; ring
  rw [hP_sum, hQ_sum] at hid_u
  simp only [RCLike.inner_apply, conj_trivial, LinearMultistep.gNormSq_def, Real.norm_eq_abs,
    sq_abs, smul_eq_mul] at hid_u; rw [mul_comm (u (Fin.last 4))] at hid_u
  refine hid_u.trans ?_; congr 1; congr 1 <;> simp only [scalarQuadForm]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (i.succ.succ : Fin 5) = ⟨i.1 + 2, by omega⟩ by ext; simp,
      show (j.succ.succ : Fin 5) = ⟨j.1 + 2, by omega⟩ by ext; simp]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (i.castSucc.succ : Fin 5) = ⟨i.1 + 1, by omega⟩ from rfl,
      show (j.castSucc.succ : Fin 5) = ⟨j.1 + 1, by omega⟩ from rfl]; ring

private def q4G50 (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let g00 := 3 + 6 * a - 6 * b + 3 * a ^ 2 - 6 * a * b + 3 * b ^ 2
  let g01 := -12 - 24 * a + 24 * b - 12 * a ^ 2 + 24 * a * b - 12 * b ^ 2
  let g02 := 18 + 36 * a - 36 * b + 18 * a ^ 2 - 36 * a * b + 18 * b ^ 2
  let g11 := 51 + 118 * a - 110 * b + 79 * a ^ 2 - 138 * a * b + 62 * b ^ 2
  let g12 := -84 - 224 * a + 198 * b - 170 * a ^ 2 + 287 * a * b - 123 * b ^ 2
  let g13 := 66 + 220 * a - 180 * b + 178 * a ^ 2 - 298 * a * b + 123 * b ^ 2
  let g22 := 159 + 514 * a - 434 * b + 442 * a ^ 2 - 732 * a * b + 305 * b ^ 2
  let g23 := -156 - 620 * a + 504 * b - 554 * a ^ 2 + 926 * a * b - 384 * b ^ 2
  let g33 := 207 + 898 * a - 746 * b + 826 * a ^ 2 - 1404 * a * b + 596 * b ^ 2
  Matrix.of ![![g00, g01, g02, g01], ![g01, g11, g12, g13],
    ![g02, g12, g22, g23], ![g01, g13, g23, g33]]
private def q4H11 (a b : ℝ) : ℝ := 3 + 22 * a - 14 * b + 31 * a ^ 2 - 42 * a * b + 14 * b ^ 2
private noncomputable def q4H22 (a b : ℝ) : ℝ :=
  102 / 25 + 208 / 25 * a - 316 / 25 * b + 649 / 25 * a ^ 2 - 728 / 25 * a * b + 301 / 25 * b ^ 2
private noncomputable def q4H33 (a b : ℝ) : ℝ :=
  711 / 200 + 1368 / 25 * a - 2359 / 100 * b + 51489 / 400 * a ^ 2 - 3013 / 25 * a * b +
    11341 / 400 * b ^ 2
private noncomputable def q4H12 (a b : ℝ) : ℝ :=
  -9 / 5 - 26 / 5 * a + 32 / 5 * b + 37 / 5 * a ^ 2 + 1 / 5 * a * b - 17 / 5 * b ^ 2
private noncomputable def q4H13 (a b : ℝ) : ℝ :=
  21 / 20 + 297 / 10 * a - 62 / 5 * b + 1047 / 20 * a ^ 2 - 1169 / 20 * a * b + 293 / 20 * b ^ 2
private noncomputable def q4H23 (a b : ℝ) : ℝ :=
  -69 / 50 - 138 / 25 * a + 131 / 25 * b + 3219 / 100 * a ^ 2 - 367 / 25 * a * b - 29 / 100 * b ^ 2
private lemma q4_ab_bounds {a b : ℝ} (ha_lo : (1856 / 10000 : ℝ) ≤ a) (ha_hi : a ≤ 1857 / 10000)
    (hb_lo : (11 / 20 : ℝ) ≤ b) (hb_hi : b ≤ 11007 / 20000) :
    (3 / 10 : ℝ) ≤ q4H11 a b ∧ (1 / 5 : ℝ) ≤ q4H22 a b ∧ (1 : ℝ) ≤ q4H33 a b ∧
      |q4H12 a b| ≤ 1 / 20 ∧ |q4H13 a b| ≤ 1 / 20 ∧ |q4H23 a b| ≤ 1 / 20 := by
  obtain ⟨ha2_lo, ha2_hi⟩ : (1856 / 10000 : ℝ) ^ 2 ≤ a ^ 2 ∧ a ^ 2 ≤ (1857 / 10000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hb2_lo, hb2_hi⟩ : (11 / 20 : ℝ) ^ 2 ≤ b ^ 2 ∧ b ^ 2 ≤ (11007 / 20000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hab_lo, hab_hi⟩ :
      (1856 / 10000 : ℝ) * (11 / 20) ≤ a * b ∧ a * b ≤ (1857 / 10000 : ℝ) * (11007 / 20000) :=
    ⟨by nlinarith, by nlinarith⟩
  dsimp only [q4H11, q4H22, q4H33, q4H12, q4H13, q4H23]
  exact ⟨by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
private lemma abs_prod_bound {c u v : ℝ} (hc : |c| ≤ 1 / 20) :
    -(1 / 20 : ℝ) * (u ^ 2 + v ^ 2) ≤ 2 * c * u * v := by
  rw [abs_le] at hc; nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
private lemma q4_diag_dom_lower_bound {a b : ℝ} (ha_lo : (1856 / 10000 : ℝ) ≤ a)
    (ha_hi : a ≤ 1857 / 10000) (hb_lo : (11 / 20 : ℝ) ≤ b) (hb_hi : b ≤ 11007 / 20000)
    (x : Fin 4 → ℝ) :
    3 * (1 + a - b) ^ 2 * (x 0 - 4 * x 1 + 6 * x 2 - 4 * x 3) ^ 2 +
        (1 / 5 : ℝ) * (x 1 - 17 / 5 * x 2 + 17 / 5 * x 3) ^ 2 +
        (1 / 10 : ℝ) * (x 2 - 15 / 4 * x 3) ^ 2 + (9 / 10 : ℝ) * (x 3) ^ 2 ≤
      scalarQuadForm (q4G50 a b) x := by
  obtain ⟨hh11, hh22, hh33, hh12, hh13, hh23⟩ := q4_ab_bounds ha_lo ha_hi hb_lo hb_hi
  set y₀ := x 0 - 4 * x 1 + 6 * x 2 - 4 * x 3; set y₁ := x 1 - 17 / 5 * x 2 + 17 / 5 * x 3
  set y₂ := x 2 - 15 / 4 * x 3
  have h50 : 3 * (1 + a - b) ^ 2 * y₀ ^ 2 + q4H11 a b * y₁ ^ 2 + q4H22 a b * y₂ ^ 2 +
      q4H33 a b * (x 3) ^ 2 + 2 * q4H12 a b * y₁ * y₂ + 2 * q4H13 a b * y₁ * x 3 +
      2 * q4H23 a b * y₂ * x 3 = scalarQuadForm (q4G50 a b) x := by
    rw [scalarQuadForm_fin4]; simp only [q4G50, q4H11, q4H22, q4H33, q4H12, q4H13, q4H23,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_2, vec4_3]
    dsimp only [y₀, y₁, y₂]; ring
  rw [← h50]
  linarith [abs_prod_bound hh12 (u := y₁) (v := y₂), abs_prod_bound hh13 (u := y₁) (v := x 3),
    abs_prod_bound hh23 (u := y₂) (v := x 3), mul_le_mul_of_nonneg_right hh11 (sq_nonneg y₁),
    mul_le_mul_of_nonneg_right hh22 (sq_nonneg y₂),
    mul_le_mul_of_nonneg_right hh33 (sq_nonneg (x 3))]

private lemma exists_imexBdf_scalar_multiplier_four :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (A_mat : Matrix (Fin 3) (Fin 3) ℝ)
      (η : Fin 3 → ℝ) (c : Fin 4 → ℝ) (d₁ d₂ : ℝ), IsImexBdfMultiplier 4 G A_mat η c d₁ d₂ := by
  obtain ⟨a, b, ha_lo, ha_hi, hb_lo, hb_hi, hC₁, hC₂⟩ := exists_q4_conic_root
  have hS_pos : 0 < 1 + a - b := by linarith
  obtain ⟨S50, hS50⟩ : ∃ x : ℝ, x = 50 * (1 + a - b) := ⟨_, rfl⟩
  have hS50_pos : 0 < S50 := hS50 ▸ by positivity
  have hS50_ne : S50 ≠ 0 := hS50_pos.ne'
  let η : Fin 3 → ℝ := ![b - 2 * a, 5 * a - 3 * b, 3 * b - 4 * a]
  let G : Matrix (Fin 4) (Fin 4) ℝ := S50⁻¹ • q4G50 a b
  obtain ⟨A_mat, c, hA_psd, hid2⟩ := exists_q4_second_identity ha_lo ha_hi hb_lo hb_hi
  obtain ⟨fl, fk01, fk11, fk21, fs0, fs1, fs2, fs3, fc0, fc1, fc2, fc3⟩ :=
    fin_idx_q4 (by omega) (by omega) (by omega)
  refine ⟨G, A_mat, η, c, 3 / S50, 25 / 12 * (1 + a - b), ?_⟩
  dsimp only [IsImexBdfMultiplier, Nat.reduceAdd, Nat.reduceSub]
  refine ⟨?_, hA_psd, by positivity, fun u ↦ ?_, hid2⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [G, q4G50], fun x hx ↦ ?_⟩
    rw [scalarQuadForm_eq_dotProduct]; by_contra! hle
    have hprod := mul_nonpos_of_nonneg_of_nonpos hS50_pos.le hle
    dsimp [G] at hprod; rw [scalarQuadForm_smul, mul_inv_cancel_left₀ hS50_ne] at hprod
    obtain ⟨hy0, hy1, hy2, hx3⟩ := eq_zero_of_four_sq_nonpos (by positivity) (by norm_num)
      (by norm_num) (by norm_num) ((q4_diag_dom_lower_bound ha_lo ha_hi hb_lo hb_hi x).trans hprod)
    have hx2 : x 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    have hx0 : x 0 = 0 := by linarith
    exact hx (by ext i; fin_cases i <;> assumption)
  · apply mul_left_cancel₀ hS50_ne; dsimp only [G]
    have hmul3 (z : ℝ) : S50 * (3 / S50 * z) = 3 * z := by
      rw [← mul_assoc, mul_div_cancel₀ _ hS50_ne]
    rw [scalarQuadForm_smul, scalarQuadForm_smul, mul_add, mul_sub,
      mul_inv_cancel_left₀ hS50_ne, mul_inv_cancel_left₀ hS50_ne, hmul3, hS50]
    simp only [scalarQuadForm_fin4, imexBdfAlpha_four, imexBdfGamma_four, q4G50, η,
      Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, vec4_2, vec4_3, vec5_2, vec5_3, vec5_4,
      fl, fk01, fk11, fk21, fs0, fs1, fs2, fs3, fc0, fc1, fc2, fc3]; dsimp [q4Conic] at hC₂
    linear_combination u 4 * (-20 * u 4 + 30 * u 3 - 12 * u 2 + 2 * u 1) * hC₂ +
      u 4 * (18 * u 4 - 24 * u 3 + 6 * u 2) * hC₁

/-- Existence of a scalar $\mathrm{IMEX\text{-}BDF}$ multiplier tuple for $1 \le q \le 4$. -/
theorem exists_imexBdf_scalar_multiplier {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ∃ (G : Matrix (Fin q) (Fin q) ℝ) (A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ)
      (η : Fin (q - 1) → ℝ) (c : Fin q → ℝ) (d₁ d₂ : ℝ),
      IsImexBdfMultiplier q G A_mat η c d₁ d₂ := by
  interval_cases q
  · exact ⟨_, _, _, _, _, _, isImexBdfMultiplier_one⟩
  · exact ⟨_, _, _, _, _, _, isImexBdfMultiplier_two⟩
  · exact exists_imexBdf_scalar_multiplier_three
  · exact exists_imexBdf_scalar_multiplier_four

end ScalarMultipliers

section VectorMultipliers

private noncomputable def spdEigenBasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d))
private lemma repr_sub_apply {d : ℕ}
    (b : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) (k) : b.repr (x - y) k = b.repr x k - b.repr y k := by simp
private lemma repr_smul_apply {d : ℕ}
    (b : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k) : b.repr (r • x) k = r * b.repr x k := by simp
private lemma repr_sum_apply {m d : ℕ}
    (b : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)))
    (f : Fin m → EuclideanSpace ℝ (Fin d)) (k) : b.repr (∑ i, f i) k = ∑ i, b.repr (f i) k := by
  have h {s : Finset (Fin m)} : b.repr (∑ i ∈ s, f i) k = ∑ i ∈ s, b.repr (f i) k := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, map_add, PiLp.add_apply, ih]
  exact h
private lemma weightedInner_spectral_sum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix.weightedInner H u v =
      ∑ k : Fin (Fintype.card (Fin d)), Matrix.IsHermitian.eigenvalues₀ hH k *
        ((spdEigenBasis hH).repr u k * (spdEigenBasis hH).repr v k) := by
  let hSym : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d)
  rw [Matrix.weightedInner_def,
    ← (spdEigenBasis hH).repr.inner_map_map u (Matrix.toEuclideanLin H v),
    PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hspec := hSym.eigenvectorBasis_apply_self_apply hn v k
  have hev : hSym.eigenvalues hn k = Matrix.IsHermitian.eigenvalues₀ hH k := rfl
  change ((spdEigenBasis hH).repr (Matrix.toEuclideanLin H v) k) * ((spdEigenBasis hH).repr u k) =
    Matrix.IsHermitian.eigenvalues₀ hH k *
      ((spdEigenBasis hH).repr u k * (spdEigenBasis hH).repr v k)
  rw [show (spdEigenBasis hH).repr (Matrix.toEuclideanLin H v) k =
    hSym.eigenvalues hn k * (spdEigenBasis hH).repr v k from hspec, hev]; ring
private lemma weightedQuadForm_spectral_sum {m d : ℕ} (M_mat : Matrix (Fin m) (Fin m) ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedQuadForm M_mat H w = ∑ k : Fin (Fintype.card (Fin d)),
      Matrix.IsHermitian.eigenvalues₀ hH k *
        scalarQuadForm M_mat (fun i ↦ (spdEigenBasis hH).repr (w i) k) := by
  simp_rw [weightedQuadForm_apply, weightedInner_spectral_sum hH, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [scalarQuadForm_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Generalized $H$-weighted vector multiplier identities on `EuclideanSpace ℝ (Fin d)`. -/
theorem imexBdf_vector_multiplier_identities {q d : ℕ} {G : Matrix (Fin q) (Fin q) ℝ}
    {A_mat : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ} {η : Fin (q - 1) → ℝ} {c : Fin q → ℝ}
    {d₁ d₂ : ℝ} (hmul : IsImexBdfMultiplier q G A_mat η c d₁ d₂) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (u : Fin (q + 1) → EuclideanSpace ℝ (Fin d)) :
    (Matrix.weightedInner H (u (Fin.last q) - ∑ i : Fin (q - 1), η i • u ⟨i.1 + 1, by omega⟩)
        (∑ i : Fin (q + 1), imexBdfAlpha q i • u i) =
      weightedQuadForm G H (fun i : Fin q ↦ u i.succ) -
        weightedQuadForm G H (fun i : Fin q ↦ u i.castSucc) +
        d₁ * Matrix.weightedNorm H (u (Fin.last q) -
          ∑ i : Fin (q - 1), η i • u ⟨i.1 + 1, by omega⟩ -
          d₂ • ∑ i : Fin q, imexBdfGamma q i • u i.castSucc) ^ 2) ∧
    (Matrix.weightedInner H (u (Fin.last q) - ∑ i : Fin (q - 1), η i • u ⟨i.1 + 1, by omega⟩)
        (u (Fin.last q)) =
      weightedQuadForm A_mat H (fun i : Fin (q - 1) ↦ u ⟨i.1 + 2, by omega⟩) -
        weightedQuadForm A_mat H (fun i : Fin (q - 1) ↦ u ⟨i.1 + 1, by omega⟩) +
        Matrix.weightedNorm H (∑ i : Fin q, c i • u i.succ) ^ 2) := by
  have hnorm_sq (z : EuclideanSpace ℝ (Fin d)) : Matrix.weightedNorm H z ^ 2 =
      ∑ k : Fin (Fintype.card (Fin d)), Matrix.IsHermitian.eigenvalues₀ hH.isHermitian k *
        ((spdEigenBasis hH.isHermitian).repr z k) ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef, ← Matrix.weightedInner_def,
      weightedInner_spectral_sum hH.isHermitian z z]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [weightedInner_spectral_sum hH.isHermitian, weightedQuadForm_spectral_sum G hH.isHermitian,
      weightedQuadForm_spectral_sum G hH.isHermitian, hnorm_sq, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hid1 := hmul.2.2.2.1 (fun j ↦ (spdEigenBasis hH.isHermitian).repr (u j) k)
    simp only [repr_sub_apply, repr_sum_apply, repr_smul_apply]
    linear_combination Matrix.IsHermitian.eigenvalues₀ hH.isHermitian k * hid1
  · rw [weightedInner_spectral_sum hH.isHermitian,
      weightedQuadForm_spectral_sum A_mat hH.isHermitian,
      weightedQuadForm_spectral_sum A_mat hH.isHermitian, hnorm_sq,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hid2 := hmul.2.2.2.2 (fun j ↦ (spdEigenBasis hH.isHermitian).repr (u j) k)
    simp only [repr_sub_apply, repr_sum_apply, repr_smul_apply]
    linear_combination Matrix.IsHermitian.eigenvalues₀ hH.isHermitian k * hid2

private lemma sum_norm_sq_repr {m d : ℕ}
    (b : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℝ (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖u i‖ ^ 2 = ∑ k, ∑ i : Fin m, (b.repr (u i) k) ^ 2 := by
  have hu_i (i : Fin m) : ‖u i‖ ^ 2 = ∑ k, (b.repr (u i) k) ^ 2 := by
    rw [← b.repr.norm_map (u i), EuclideanSpace.real_norm_sq_eq]
  simp only [hu_i]; exact Finset.sum_comm

/-- Two-sided spectral norm equivalence for $G_H(u_1, \dots, u_m)$ when $G \succ 0$ and
$H \succ 0$. -/
theorem exists_pos_bounds_weightedQuadForm {m d : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (hH : H.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : Fin m → EuclideanSpace ℝ (Fin d),
      c₁ * (∑ i, ‖u i‖ ^ 2) ≤ weightedQuadForm G H u ∧
        weightedQuadForm G H u ≤ c₂ * (∑ i, ‖u i‖ ^ 2) := by
  by_cases hm : 0 < m
  · by_cases hd : 0 < d
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      have hGmin_pos : 0 < hG.isHermitian.minEigenvalue := hG.minEigenvalue_pos
      have hHmin_pos : 0 < hH.isHermitian.minEigenvalue := hH.minEigenvalue_pos
      have hGmax_pos : 0 < hG.isHermitian.maxEigenvalue :=
        hGmin_pos.trans_le hG.isHermitian.minEigenvalue_le_maxEigenvalue
      have hHmax_pos : 0 < hH.isHermitian.maxEigenvalue :=
        hHmin_pos.trans_le hH.isHermitian.minEigenvalue_le_maxEigenvalue
      refine ⟨hG.isHermitian.minEigenvalue * hH.isHermitian.minEigenvalue,
        mul_pos hGmin_pos hHmin_pos,
        hG.isHermitian.maxEigenvalue * hH.isHermitian.maxEigenvalue,
        mul_pos hGmax_pos hHmax_pos, fun u ↦ ?_⟩
      let b := spdEigenBasis hH.isHermitian
      rw [weightedQuadForm_spectral_sum G hH.isHermitian u, sum_norm_sq_repr b u,
        Finset.mul_sum, Finset.mul_sum]
      have hG_eq (x : Fin m → ℝ) :
          inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin G (WithLp.toLp 2 x)) =
            scalarQuadForm G x := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
          ← scalarQuadForm_eq_dotProduct]
        rfl
      refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
      · have hev_lo := hH.isHermitian.minEigenvalue_le_eigenvalues₀ k
        have hG_lo : hG.isHermitian.minEigenvalue * ‖WithLp.toLp 2 (fun i ↦ b.repr (u i) k)‖ ^ 2 ≤
            inner ℝ (WithLp.toLp 2 fun i ↦ b.repr (u i) k)
              (Matrix.toEuclideanLin G (WithLp.toLp 2 fun i ↦ b.repr (u i) k)) := by
          simpa only [RCLike.re_to_real] using
            hG.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner
              (WithLp.toLp 2 fun i ↦ b.repr (u i) k)
        rw [hG_eq, EuclideanSpace.real_norm_sq_eq] at hG_lo
        have hs_nn : 0 ≤ ∑ i, (b.repr (u i) k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hG_lo hHmin_pos.le
        have h2 := mul_le_mul_of_nonneg_right hev_lo ((mul_nonneg hGmin_pos.le hs_nn).trans hG_lo)
        linarith [show hG.isHermitian.minEigenvalue * hH.isHermitian.minEigenvalue *
            ∑ i, (b.repr (u i) k) ^ 2 =
          hH.isHermitian.minEigenvalue *
            (hG.isHermitian.minEigenvalue * ∑ i, (b.repr (u i) k) ^ 2) by ring]
      · have hev_hi := hH.isHermitian.eigenvalues₀_le_maxEigenvalue k
        have hG_hi : inner ℝ (WithLp.toLp 2 fun i ↦ b.repr (u i) k)
              (Matrix.toEuclideanLin G (WithLp.toLp 2 fun i ↦ b.repr (u i) k)) ≤
            hG.isHermitian.maxEigenvalue * ‖WithLp.toLp 2 (fun i ↦ b.repr (u i) k)‖ ^ 2 := by
          simpa only [RCLike.re_to_real] using
            hG.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq
              (WithLp.toLp 2 fun i ↦ b.repr (u i) k)
        rw [hG_eq, EuclideanSpace.real_norm_sq_eq] at hG_hi
        have hG_nn : 0 ≤ scalarQuadForm G (fun i ↦ b.repr (u i) k) := by
          rw [← scalarQuadForm_eq_dotProduct]; exact hG.posSemidef.dotProduct_mulVec_nonneg _
        have h1 := mul_le_mul_of_nonneg_right hev_hi hG_nn
        have h2 := mul_le_mul_of_nonneg_left hG_hi hHmax_pos.le
        linarith [show hG.isHermitian.maxEigenvalue * hH.isHermitian.maxEigenvalue *
            ∑ i, (b.repr (u i) k) ^ 2 =
          hH.isHermitian.maxEigenvalue *
            (hG.isHermitian.maxEigenvalue * ∑ i, (b.repr (u i) k) ^ 2) by ring]
    · have hd0 : d = 0 := by omega
      subst hd0
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun u ↦ ?_⟩
      have hu : u = 0 := funext fun i ↦ Subsingleton.elim (u i) 0
      subst hu; simp [weightedQuadForm]
  · have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun u ↦ ?_⟩
    simp [weightedQuadForm]

/-- Non-negativity and upper spectral bound for $A_H(w_1, \dots, w_m)$ when
$A_{\mathrm{mat}} \succeq 0$ and $H \succ 0$. -/
theorem weightedQuadForm_nonneg_and_le {m d : ℕ}
    {A_mat : Matrix (Fin m) (Fin m) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hA : A_mat.PosSemidef) (hH : H.PosDef) :
    ∃ C ≥ 0, ∀ w : Fin m → EuclideanSpace ℝ (Fin d),
      0 ≤ weightedQuadForm A_mat H w ∧ weightedQuadForm A_mat H w ≤ C * (∑ i, ‖w i‖ ^ 2) := by
  have hB : (A_mat + 1).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian.add Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by contrapose! hx; ext i; exact hx i
    have h1 : 0 < star x ⬝ᵥ x := by
      simp only [dotProduct, Pi.star_apply, star_trivial]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith [hA.dotProduct_mulVec_nonneg x]
  obtain ⟨_, _, C, hC_pos, hB_bd⟩ := exists_pos_bounds_weightedQuadForm hB hH
  refine ⟨C, hC_pos.le, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [weightedQuadForm_spectral_sum A_mat hH.isHermitian w]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hk : k.1 < d := k.2.trans_eq (Fintype.card_fin d)
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    refine mul_nonneg
      (hH.minEigenvalue_pos.le.trans (hH.isHermitian.minEigenvalue_le_eigenvalues₀ k)) ?_
    rw [← scalarQuadForm_eq_dotProduct]; exact hA.dotProduct_mulVec_nonneg _
  · have hwnn : ∀ i : Fin m, 0 ≤ Matrix.weightedInner H (w i) (w i) := fun i ↦ by
      rw [Matrix.weightedInner_def, ← Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef]
      exact sq_nonneg _
    refine (le_add_of_nonneg_right (b := ∑ i : Fin m, Matrix.weightedInner H (w i) (w i))
      (Finset.sum_nonneg fun i _ ↦ hwnn i)).trans ((le_of_eq ?_).trans (hB_bd w).2)
    simp only [weightedQuadForm_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end VectorMultipliers
end Papers.arxiv_2310_05342
