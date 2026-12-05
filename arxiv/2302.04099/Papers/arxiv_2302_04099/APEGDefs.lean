module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh,
   "Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
   Inclusions", arXiv:2302.04099 (v2), https://arxiv.org/abs/2302.04099v2. Original paper
   copyright (c) 2023 Quoc Tran-Dinh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

/-!
# Nesterov's Accelerated Past Forward-Backward-Forward Splitting (APEG): Definitions

Parameters, step-size selection bounds, sequence specifications, explicit single-valued-resolvent
iterator, and Lyapunov potential function for Section 4 of Quoc Tran-Dinh,
*"Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
Inclusions"* (`arXiv:2302.04099v2`).

## Main declarations

- **Parameters & step-size choice**: `Papers.arxiv_2302_04099.apegT`,
  `Papers.arxiv_2302_04099.apegT_def`, `Papers.arxiv_2302_04099.apegT_apply`,
  `Papers.arxiv_2302_04099.apegT_pos`, `Papers.arxiv_2302_04099.apegT_sub_one_pos`,
  `Papers.arxiv_2302_04099.apegEta`, `Papers.arxiv_2302_04099.apegEta_def`,
  `Papers.arxiv_2302_04099.apegEta_apply`, `Papers.arxiv_2302_04099.apegEta_pos`,
  `Papers.arxiv_2302_04099.apegEtaHat`, `Papers.arxiv_2302_04099.apegEtaHat_def`,
  `Papers.arxiv_2302_04099.apegEtaHat_apply`, `Papers.arxiv_2302_04099.apegEtaHat_eq`,
  `Papers.arxiv_2302_04099.apegEtaHat_zero`, `Papers.arxiv_2302_04099.apegEtaHat_ne_zero`,
  `Papers.arxiv_2302_04099.apegTheta`, `Papers.arxiv_2302_04099.apegTheta_def`,
  `Papers.arxiv_2302_04099.apegTheta_apply`, `Papers.arxiv_2302_04099.apegTheta_eq`,
  `Papers.arxiv_2302_04099.apegTheta_pos`, `Papers.arxiv_2302_04099.apegNu`,
  `Papers.arxiv_2302_04099.apegNu_def`, `Papers.arxiv_2302_04099.apegNu_apply`,
  `Papers.arxiv_2302_04099.apegNu_eq`, `Papers.arxiv_2302_04099.apegNu_pos`,
  `Papers.arxiv_2302_04099.apegGammaBar`, `Papers.arxiv_2302_04099.apegGammaBar_def`,
  `Papers.arxiv_2302_04099.apegGammaBar_apply`, `Papers.arxiv_2302_04099.apegGammaBar_pos`,
  `Papers.arxiv_2302_04099.apeg_param_cond_of_le_apegGammaBar`,
  `Papers.arxiv_2302_04099.exists_apeg_gamma`.
- **APEG iterate specification & generator**: `Papers.arxiv_2302_04099.apegPrev`,
  `Papers.arxiv_2302_04099.apegPrev_def`, `Papers.arxiv_2302_04099.apegPrev_zero`,
  `Papers.arxiv_2302_04099.apegPrev_succ`, `Papers.arxiv_2302_04099.apegW`,
  `Papers.arxiv_2302_04099.apegW_def`, `Papers.arxiv_2302_04099.apegW_apply`,
  `Papers.arxiv_2302_04099.apegWPrev`, `Papers.arxiv_2302_04099.apegWPrev_def`,
  `Papers.arxiv_2302_04099.apegWPrev_zero`, `Papers.arxiv_2302_04099.apegWPrev_succ`,
  `Papers.arxiv_2302_04099.IsAPEGSeq`, `Papers.arxiv_2302_04099.IsAPEGSeq.wHat_sub_mem`,
  `Papers.arxiv_2302_04099.IsAPEGSeq.w_mem`,
  `Papers.arxiv_2302_04099.IsAPEGSeq.wHat_zero_eq_w_zero`,
  `Papers.arxiv_2302_04099.IsAPEGSeq.y_succ_eliminated`,
  `Papers.arxiv_2302_04099.apegIter`, `Papers.arxiv_2302_04099.apegIter_def`,
  `Papers.arxiv_2302_04099.apegIter_zero`, `Papers.arxiv_2302_04099.apegIter_succ`,
  `Papers.arxiv_2302_04099.apegIter_zero_eq`,
  `Papers.arxiv_2302_04099.isAPEGSeq_apegIter`,
  `Papers.arxiv_2302_04099.isAPEGSeq_apegIter_of_hasSingleValuedResolvent`.
- **Potential function**: `Papers.arxiv_2302_04099.apegPotential`,
  `Papers.arxiv_2302_04099.apegPotential_def`,
  `Papers.arxiv_2302_04099.apegPotential_apply`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.04099v2`, Section 4.1):
- `\eqref{eq:AcPEG}` & `\eqref{eq:AcPEG_para_choice}`: `apegT`, `apegEta`, `apegEtaHat`,
  `apegTheta`, `apegNu`, `apegPrev`, `IsAPEGSeq`, `apegW`, `apegWPrev`, `IsAPEGSeq.w_mem`,
  `IsAPEGSeq.wHat_zero_eq_w_zero`, `apegIter`, `isAPEGSeq_apegIter`.
- `\eqref{eq:AcPEG_impl}`: `IsAPEGSeq.y_succ_eliminated`.
- `\label{re:choice_of_param1}`: `apegGammaBar`, `apegGammaBar_pos`,
  `apeg_param_cond_of_le_apegGammaBar`, `exists_apeg_gamma`.
- `\eqref{eq:AcPEG_potential_func}`: `apegPotential`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04099

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### APEG Parameters and Step-Size Selection -/

section Parameters

/-- Scaling sequence $t_k = k + 2$ for APEG. -/
noncomputable def apegT (k : ℕ) : ℝ := (k : ℝ) + 2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegT`. -/
theorem apegT_def (k : ℕ) : apegT k = (k : ℝ) + 2 := by rfl

/-- Evaluation formula for `Papers.arxiv_2302_04099.apegT`. -/
@[simp, grind =]
theorem apegT_apply (k : ℕ) : apegT k = (k : ℝ) + 2 := by rfl

/-- `apegT k` is strictly positive for all `k`. -/
theorem apegT_pos (k : ℕ) : 0 < apegT k := by rw [apegT_apply]; positivity

/-- `apegT k - 1` is strictly positive for all `k`. -/
theorem apegT_sub_one_pos (k : ℕ) : 0 < apegT k - 1 := by rw [apegT_apply]; linarith

/-- Resolvent step size $\eta = 2(3\gamma + 2\rho)$ for APEG. -/
noncomputable def apegEta (γ ρ : ℝ) : ℝ := 2 * (3 * γ + 2 * ρ)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegEta`. -/
theorem apegEta_def (γ ρ : ℝ) : apegEta γ ρ = 2 * (3 * γ + 2 * ρ) := by rfl

/-- Evaluation formula for `Papers.arxiv_2302_04099.apegEta`. -/
@[simp, grind =]
theorem apegEta_apply (γ ρ : ℝ) : apegEta γ ρ = 2 * (3 * γ + 2 * ρ) := by rfl

/-- `apegEta γ ρ` is strictly positive when `0 < γ` and `0 ≤ ρ`. -/
theorem apegEta_pos {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) : 0 < apegEta γ ρ := by
  rw [apegEta_apply]; linarith

/-- Past-residual correction coefficient $\hat{\eta}_k = \frac{t_k - 1}{t_k}\eta$ for APEG. -/
noncomputable def apegEtaHat (η : ℝ) (k : ℕ) : ℝ := (apegT k - 1) * η / apegT k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegEtaHat`. -/
theorem apegEtaHat_def (η : ℝ) (k : ℕ) :
    apegEtaHat η k = (apegT k - 1) * η / apegT k := by rfl

/-- Evaluation formula for `Papers.arxiv_2302_04099.apegEtaHat`. -/
@[simp, grind =]
theorem apegEtaHat_apply (η : ℝ) (k : ℕ) :
    apegEtaHat η k = (apegT k - 1) * η / apegT k := by rfl

/-- Simplified rational formula $\hat{\eta}_k = \frac{(k+1)\eta}{k+2}$ for APEG. -/
theorem apegEtaHat_eq (η : ℝ) (k : ℕ) :
    apegEtaHat η k = ((k : ℝ) + 1) * η / ((k : ℝ) + 2) := by
  rw [apegEtaHat_apply, apegT_apply]; ring

/-- At `k = 0`, `apegEtaHat η 0 = η / 2`. -/
theorem apegEtaHat_zero (η : ℝ) : apegEtaHat η 0 = η / 2 := by
  rw [apegEtaHat_eq]
  norm_num

/-- `apegEtaHat η k` is nonzero whenever `η ≠ 0`. -/
theorem apegEtaHat_ne_zero {η : ℝ} (hη : η ≠ 0) (k : ℕ) : apegEtaHat η k ≠ 0 := by
  rw [apegEtaHat_apply]
  exact div_ne_zero (mul_ne_zero (apegT_sub_one_pos k).ne' hη) (apegT_pos k).ne'

/-- Momentum coefficient $\theta_k = \frac{t_k - 1}{t_{k+1}}$ for APEG. -/
noncomputable def apegTheta (k : ℕ) : ℝ := (apegT k - 1) / apegT (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegTheta`. -/
theorem apegTheta_def (k : ℕ) : apegTheta k = (apegT k - 1) / apegT (k + 1) := by rfl

/-- Evaluation formula for `Papers.arxiv_2302_04099.apegTheta`. -/
@[simp, grind =]
theorem apegTheta_apply (k : ℕ) : apegTheta k = (apegT k - 1) / apegT (k + 1) := by rfl

/-- Simplified rational formula $\theta_k = \frac{k+1}{k+3}$ for APEG. -/
theorem apegTheta_eq (k : ℕ) : apegTheta k = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
  rw [apegTheta_apply, apegT_apply, apegT_apply]; push_cast; ring

/-- `apegTheta k` is strictly positive for all `k`. -/
theorem apegTheta_pos (k : ℕ) : 0 < apegTheta k :=
  div_pos (apegT_sub_one_pos k) (apegT_pos (k + 1))

/-- Blending coefficient $\nu_k = \frac{t_k}{t_{k+1}}$ for APEG. -/
noncomputable def apegNu (k : ℕ) : ℝ := apegT k / apegT (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegNu`. -/
theorem apegNu_def (k : ℕ) : apegNu k = apegT k / apegT (k + 1) := by rfl

/-- Evaluation formula for `Papers.arxiv_2302_04099.apegNu`. -/
@[simp, grind =]
theorem apegNu_apply (k : ℕ) : apegNu k = apegT k / apegT (k + 1) := by rfl

/-- Simplified rational formula $\nu_k = \frac{k+2}{k+3}$ for APEG. -/
theorem apegNu_eq (k : ℕ) : apegNu k = ((k : ℝ) + 2) / ((k : ℝ) + 3) := by
  rw [apegNu_apply, apegT_apply, apegT_apply]; push_cast; ring

/-- `apegNu k` is strictly positive for all `k`. -/
theorem apegNu_pos (k : ℕ) : 0 < apegNu k :=
  div_pos (apegT_pos k) (apegT_pos (k + 1))

/-- Upper step-size threshold
$\bar{\gamma} = \frac{\sqrt{29 - 92 L^2 \rho^2} - 74 L \rho}{116 L}$ for APEG. -/
noncomputable def apegGammaBar (L ρ : ℝ) : ℝ :=
  (Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) - 74 * L * ρ) / (116 * L)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegGammaBar`. -/
theorem apegGammaBar_def (L ρ : ℝ) :
    apegGammaBar L ρ =
      (Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) - 74 * L * ρ) / (116 * L) := by rfl

/-- Evaluation formula for `Papers.arxiv_2302_04099.apegGammaBar`. -/
@[simp, grind =]
theorem apegGammaBar_apply (L ρ : ℝ) :
    apegGammaBar L ρ =
      (Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) - 74 * L * ρ) / (116 * L) := by rfl

private lemma apegGammaBar_radicand_gt {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ)
    (hcond : 8 * Real.sqrt 3 * L * ρ < 1) :
    (74 * L * ρ) ^ 2 < 29 - 92 * L ^ 2 * ρ ^ 2 := by
  have hnonneg : 0 ≤ 8 * Real.sqrt 3 * L * ρ := by positivity
  have hsq : (8 * Real.sqrt 3 * L * ρ) ^ 2 < 1 := by
    nlinarith [sq_nonneg (8 * Real.sqrt 3 * L * ρ - 1)]
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h192 : 192 * (L ^ 2 * ρ ^ 2) < 1 := by
    have hpow : (8 * Real.sqrt 3 * L * ρ) ^ 2 = 64 * Real.sqrt 3 ^ 2 * (L ^ 2 * ρ ^ 2) := by ring
    rw [hpow, hsqrt3] at hsq
    linarith
  nlinarith

/-- Whenever $L > 0$, $\rho \ge 0$, and $8\sqrt{3}L\rho < 1$, the threshold
$\bar{\gamma}(L, \rho)$ is strictly positive. -/
theorem apegGammaBar_pos {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ)
    (hcond : 8 * Real.sqrt 3 * L * ρ < 1) : 0 < apegGammaBar L ρ := by
  have hgt := apegGammaBar_radicand_gt hL hρ hcond
  have hsqrt : 74 * L * ρ < Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 74 * L * ρ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  rw [apegGammaBar_apply]
  exact div_pos (sub_pos.mpr hsqrt) (by positivity)

/-- Any $\gamma \in (0, \bar{\gamma}(L, \rho)]$ satisfies the APEG step-size condition
$16 L^2 [3(3\gamma + 2\rho)^2 + \gamma(2\gamma + \rho)] \le 1$ when $L > 0$, $\rho \ge 0$, and
$8\sqrt{3}L\rho < 1$. -/
theorem apeg_param_cond_of_le_apegGammaBar {L ρ γ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ)
    (hcond : 8 * Real.sqrt 3 * L * ρ < 1) (hγ : 0 < γ) (hγ_le : γ ≤ apegGammaBar L ρ) :
    16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1 := by
  have hgt := apegGammaBar_radicand_gt hL hρ hcond
  have hrad_nonneg : 0 ≤ 29 - 92 * L ^ 2 * ρ ^ 2 := le_trans (sq_nonneg _) hgt.le
  rw [apegGammaBar_apply] at hγ_le
  have h116 : 116 * L * γ ≤ Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) - 74 * L * ρ := by
    have hmul := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 116 * L)
    have hcancel : 116 * L * ((Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) - 74 * L * ρ) / (116 * L)) =
        Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) - 74 * L * ρ := by
      field_simp [hL.ne']
    linarith
  have hlin : 116 * L * γ + 74 * L * ρ ≤ Real.sqrt (29 - 92 * L ^ 2 * ρ ^ 2) := by linarith
  have hsq : (116 * L * γ + 74 * L * ρ) ^ 2 ≤ 29 - 92 * L ^ 2 * ρ ^ 2 := by
    have hpow := (sq_le_sq₀ (by positivity : 0 ≤ 116 * L * γ + 74 * L * ρ)
      (Real.sqrt_nonneg _)).mpr hlin
    rwa [Real.sq_sqrt hrad_nonneg] at hpow
  have hid : 29 * (16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) - 1) =
      (116 * L * γ + 74 * L * ρ) ^ 2 - (29 - 92 * L ^ 2 * ρ ^ 2) := by ring
  linarith

/-- Whenever $L \ge 0$, $\rho \ge 0$, and $8\sqrt{3}L\rho < 1$, there exists $\gamma > 0$
satisfying the APEG step-size condition
$16 L^2 [3(3\gamma + 2\rho)^2 + \gamma(2\gamma + \rho)] \le 1$. -/
theorem exists_apeg_gamma {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hcond : 8 * Real.sqrt 3 * L * ρ < 1) :
    ∃ γ > 0, 16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1 := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨1, zero_lt_one, by norm_num⟩
  · exact ⟨apegGammaBar L ρ, apegGammaBar_pos hL_pos hρ hcond,
      apeg_param_cond_of_le_apegGammaBar hL_pos hρ hcond (apegGammaBar_pos hL_pos hρ hcond) le_rfl⟩

end Parameters

/-! ### APEG Sequence Specification, Eliminated Form, and Explicit Generator -/

section SequenceSpec

/-- Shifted sequence `(s⁻¹_0, s 0, s 1, ...)` used to index `k - 1` cleanly on `ℕ`. -/
def apegPrev {H : Type*} (s : ℕ → H) (sPrev0 : H) : ℕ → H
  | 0 => sPrev0
  | k + 1 => s k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegPrev`. -/
theorem apegPrev_def {H : Type*} (s : ℕ → H) (sPrev0 : H) :
    ∀ k : ℕ, apegPrev s sPrev0 k =
      match k with
      | 0 => sPrev0
      | m + 1 => s m
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Evaluation of `Papers.arxiv_2302_04099.apegPrev` at `0`. -/
@[simp, grind =]
theorem apegPrev_zero {H : Type*} (s : ℕ → H) (sPrev0 : H) :
    apegPrev s sPrev0 0 = sPrev0 := by rfl

/-- Evaluation of `Papers.arxiv_2302_04099.apegPrev` at `k + 1`. -/
@[simp, grind =]
theorem apegPrev_succ {H : Type*} (s : ℕ → H) (sPrev0 : H) (k : ℕ) :
    apegPrev s sPrev0 (k + 1) = s k := by rfl

section ResidualSeq

variable {H : Type*} [AddCommGroup H]

/-- Inclusion residual $w^k = \hat{w}^k + F(x^k) - F(y^k)$ associated with an APEG sequence. -/
def apegW (F : H → H) (x y wHat : ℕ → H) (k : ℕ) : H :=
  wHat k + F (x k) - F (y k)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegW`. -/
theorem apegW_def (F : H → H) (x y wHat : ℕ → H) :
    apegW F x y wHat = fun k ↦ wHat k + F (x k) - F (y k) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.apegW`. -/
@[simp, grind =]
theorem apegW_apply (F : H → H) (x y wHat : ℕ → H) (k : ℕ) :
    apegW F x y wHat k = wHat k + F (x k) - F (y k) := by rfl

/-- Shifted residual sequence `(wHatPrev0, w 0, w 1, ...)` for the APEG potential function. -/
def apegWPrev (F : H → H) (x y wHat : ℕ → H) (wHatPrev0 : H) : ℕ → H :=
  apegPrev (apegW F x y wHat) wHatPrev0

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegWPrev`. -/
theorem apegWPrev_def (F : H → H) (x y wHat : ℕ → H) (wHatPrev0 : H) :
    apegWPrev F x y wHat wHatPrev0 = apegPrev (apegW F x y wHat) wHatPrev0 := by rfl

/-- Evaluation of `Papers.arxiv_2302_04099.apegWPrev` at `0`. -/
@[simp, grind =]
theorem apegWPrev_zero (F : H → H) (x y wHat : ℕ → H) (wHatPrev0 : H) :
    apegWPrev F x y wHat wHatPrev0 0 = wHatPrev0 := by rfl

/-- Evaluation of `Papers.arxiv_2302_04099.apegWPrev` at `k + 1`. -/
@[simp, grind =]
theorem apegWPrev_succ (F : H → H) (x y wHat : ℕ → H) (wHatPrev0 : H) (k : ℕ) :
    apegWPrev F x y wHat wHatPrev0 (k + 1) = apegW F x y wHat k := by rfl

end ResidualSeq

section ModuleSeq

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Pure-`Prop` specification of the APEG iterate sequences `(x, y, z, wHat)` with initial
past residual `wHatPrev0`. -/
structure IsAPEGSeq (F : H → H) (T : H → Set H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x y z wHat : ℕ → H) (wHatPrev0 : H) : Prop where
  /-- Initial point equality $y^0 = x^0$. -/
  y_zero : y 0 = x 0
  /-- Initial point equality $z^0 = x^0$. -/
  z_zero : z 0 = x 0
  /-- Initial past residual $\hat{w}^{-1} = (\eta / \hat{\eta}_0)\hat{w}^0$. -/
  wHatPrev_zero : wHatPrev0 = (η / ηHat 0) • wHat 0
  /-- Resolvent inclusion step for $x^k$. -/
  x_mem_resolvent :
    ∀ k : ℕ, x k ∈ setResolvent T η (y k - η • F (y k) + ηHat k • apegPrev wHat wHatPrev0 k)
  /-- Residual definition $\hat{w}^k = \eta^{-1}(y^k - x^k + \hat{\eta}_k \hat{w}^{k-1})$. -/
  wHat_eq : ∀ k : ℕ, wHat k = η⁻¹ • (y k - x k + ηHat k • apegPrev wHat wHatPrev0 k)
  /-- Anchor update $z^{k+1} = x^k - \gamma \hat{w}^k$. -/
  z_succ : ∀ k : ℕ, z (k + 1) = x k - γ • wHat k
  /-- Momentum update for $y^{k+1}$. -/
  y_succ : ∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1))

/-- For $\eta \ne 0$, every APEG iterate satisfies $\hat{w}^k - F(y^k) \in T(x^k)$. -/
theorem IsAPEGSeq.wHat_sub_mem {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ η ηHat θ ν x y z wHat wHatPrev0) (hη : η ≠ 0) (k : ℕ) :
    wHat k - F (y k) ∈ T (x k) := by
  have hres := (mem_setResolvent_iff_mem hη).mp (h.x_mem_resolvent k)
  have hrew : η⁻¹ • ((y k - η • F (y k) + ηHat k • apegPrev wHat wHatPrev0 k) - x k) =
      wHat k - F (y k) := by
    rw [show (y k - η • F (y k) + ηHat k • apegPrev wHat wHatPrev0 k) - x k =
        (y k - x k + ηHat k • apegPrev wHat wHatPrev0 k) - η • F (y k) by abel,
      smul_sub, inv_smul_smul₀ hη, ← h.wHat_eq k]
  rwa [← hrew]

/-- For $\eta \ne 0$, the APEG residual satisfies $w^k \in (F + T)(x^k)$ for all $k \in \mathbb{N}$.
-/
theorem IsAPEGSeq.w_mem {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ η ηHat θ ν x y z wHat wHatPrev0) (hη : η ≠ 0) (k : ℕ) :
    apegW F x y wHat k ∈ opAdd (ofFun F) T (x k) := by
  rw [mem_opAdd_iff]
  exact ⟨F (x k), rfl, wHat k - F (y k), h.wHat_sub_mem hη k, by rw [apegW_apply]; abel⟩

/-- At $k = 0$, $y^0 = x^0$ gives $w^0 = \hat{w}^0$. -/
theorem IsAPEGSeq.wHat_zero_eq_w_zero {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ η ηHat θ ν x y z wHat wHatPrev0) :
    apegW F x y wHat 0 = wHat 0 := by
  rw [apegW_apply, h.y_zero, add_sub_cancel_right]

/-- Eliminated-$z$ representation of the APEG update for all $k \ge 1$ when $\eta \ne 0$. -/
theorem IsAPEGSeq.y_succ_eliminated {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ η ηHat θ ν x y z wHat wHatPrev0) (hη : η ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    y (k + 1) =
      x k + θ k • (x k - x (k - 1)) -
        (γ * (1 + θ k - ν k) - η * ν k) • wHat k +
        (γ * θ k - ηHat k * ν k) • wHat (k - 1) := by
  have hm : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨m, rfl⟩ := hm
  have hw := congrArg (η • ·) (h.wHat_eq (m + 1))
  rw [smul_inv_smul₀ hη, apegPrev_succ] at hw
  have hy : y (m + 1) = x (m + 1) + η • wHat (m + 1) - ηHat (m + 1) • wHat m := by
    rw [hw]; abel
  rw [h.y_succ (m + 1), h.z_succ (m + 1), h.z_succ m, hy, Nat.add_sub_cancel]
  module

/-- Explicit single-valued-resolvent generator producing the tuple `(x k, y k, z k, wHat k)` of
APEG iterates from `(x₀, ξ₀)`. -/
noncomputable def apegIter (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    ℕ → H × H × H × H
  | 0 =>
    let wPrev0 := (η / ηHat 0) • (F x₀ + ξ₀)
    let x0 := J (x₀ - η • F x₀ + ηHat 0 • wPrev0)
    let w0 := η⁻¹ • (x₀ - x0 + ηHat 0 • wPrev0)
    (x0, x₀, x₀, w0)
  | k + 1 =>
    let s := apegIter F J γ η ηHat θ ν x₀ ξ₀ k
    let zNext := s.1 - γ • s.2.2.2
    let yNext := zNext + θ k • (zNext - s.2.2.1) + ν k • (s.2.1 - zNext)
    let xNext := J (yNext - η • F yNext + ηHat (k + 1) • s.2.2.2)
    let wNext := η⁻¹ • (yNext - xNext + ηHat (k + 1) • s.2.2.2)
    (xNext, yNext, zNext, wNext)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegIter`. -/
theorem apegIter_def (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    ∀ k : ℕ, apegIter F J γ η ηHat θ ν x₀ ξ₀ k =
      match k with
      | 0 =>
        let wPrev0 := (η / ηHat 0) • (F x₀ + ξ₀)
        let x0 := J (x₀ - η • F x₀ + ηHat 0 • wPrev0)
        let w0 := η⁻¹ • (x₀ - x0 + ηHat 0 • wPrev0)
        (x0, x₀, x₀, w0)
      | m + 1 =>
        let s := apegIter F J γ η ηHat θ ν x₀ ξ₀ m
        let zNext := s.1 - γ • s.2.2.2
        let yNext := zNext + θ m • (zNext - s.2.2.1) + ν m • (s.2.1 - zNext)
        let xNext := J (yNext - η • F yNext + ηHat (m + 1) • s.2.2.2)
        let wNext := η⁻¹ • (yNext - xNext + ηHat (m + 1) • s.2.2.2)
        (xNext, yNext, zNext, wNext)
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial value of `Papers.arxiv_2302_04099.apegIter`. -/
@[simp, grind =]
theorem apegIter_zero (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    apegIter F J γ η ηHat θ ν x₀ ξ₀ 0 =
      (J (x₀ - η • F x₀ + ηHat 0 • ((η / ηHat 0) • (F x₀ + ξ₀))), x₀, x₀,
        η⁻¹ • (x₀ - J (x₀ - η • F x₀ + ηHat 0 • ((η / ηHat 0) • (F x₀ + ξ₀))) +
          ηHat 0 • ((η / ηHat 0) • (F x₀ + ξ₀)))) := by rfl

/-- Recurrence step of `Papers.arxiv_2302_04099.apegIter`. -/
@[simp, grind =]
theorem apegIter_succ (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) :
    apegIter F J γ η ηHat θ ν x₀ ξ₀ (k + 1) =
      let s := apegIter F J γ η ηHat θ ν x₀ ξ₀ k
      let zNext := s.1 - γ • s.2.2.2
      let yNext := zNext + θ k • (zNext - s.2.2.1) + ν k • (s.2.1 - zNext)
      let xNext := J (yNext - η • F yNext + ηHat (k + 1) • s.2.2.2)
      let wNext := η⁻¹ • (yNext - xNext + ηHat (k + 1) • s.2.2.2)
      (xNext, yNext, zNext, wNext) := by rfl

/-- When $\eta \ne 0$, $\hat{\eta}_0 \ne 0$, and $J(x_0 + \eta \xi_0) = x_0$, the initial tuple
generated by `apegIter` simplifies to `(x₀, x₀, x₀, F x₀ + ξ₀)`. -/
theorem apegIter_zero_eq {F J : H → H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ} {x₀ ξ₀ : H}
    (hη : η ≠ 0) (hηHat0 : ηHat 0 ≠ 0) (hJ0 : J (x₀ + η • ξ₀) = x₀) :
    apegIter F J γ η ηHat θ ν x₀ ξ₀ 0 = (x₀, x₀, x₀, F x₀ + ξ₀) := by
  have hsmul : ηHat 0 • ((η / ηHat 0) • (F x₀ + ξ₀)) = η • (F x₀ + ξ₀) := by
    rw [smul_smul, mul_div_cancel₀ _ hηHat0]
  have harg : x₀ - η • F x₀ + η • (F x₀ + ξ₀) = x₀ + η • ξ₀ := by
    rw [smul_add]; abel
  rw [apegIter_zero, hsmul, harg, hJ0, sub_self, zero_add, inv_smul_smul₀ hη]

/-- The explicit generator `apegIter` produces an `IsAPEGSeq` whenever `J` selects from
`setResolvent T η`, $\eta \ne 0$, $\hat{\eta}_0 \ne 0$, $\xi_0 \in T(x_0)$, and
$J(x_0 + \eta \xi_0) = x_0$. -/
theorem isAPEGSeq_apegIter {F J : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x₀ ξ₀ : H} (hJ : ∀ u : H, J u ∈ setResolvent T η u) (hη : η ≠ 0) (hηHat0 : ηHat 0 ≠ 0)
    (hξ₀ : ξ₀ ∈ T x₀) (hJ0 : J (x₀ + η • ξ₀) = x₀) :
    IsAPEGSeq F T γ η ηHat θ ν
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).1)
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).2.1)
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).2.2.1)
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).2.2.2)
      ((η / ηHat 0) • (F x₀ + ξ₀)) := by
  have h0 : apegIter F J γ η ηHat θ ν x₀ ξ₀ 0 = (x₀, x₀, x₀, F x₀ + ξ₀) :=
    apegIter_zero_eq hη hηHat0 hJ0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · intro k
    cases k with
    | zero =>
      simp only [h0, apegPrev_zero]
      have hsmul : ηHat 0 • ((η / ηHat 0) • (F x₀ + ξ₀)) = η • (F x₀ + ξ₀) := by
        rw [smul_smul, mul_div_cancel₀ _ hηHat0]
      rw [hsmul, show x₀ - η • F x₀ + η • (F x₀ + ξ₀) = x₀ + η • ξ₀ by rw [smul_add]; abel]
      exact mem_setResolvent_iff.mpr ⟨ξ₀, hξ₀, rfl⟩
    | succ m =>
      rw [apegPrev_succ, apegIter_succ]
      exact hJ _
  · intro k
    cases k with
    | zero =>
      simp only [h0, apegPrev_zero, sub_self, zero_add]
      rw [smul_smul, smul_smul,
        show η⁻¹ * ηHat 0 * (η / ηHat 0) = 1 by field_simp [hη, hηHat0], one_smul]
    | succ m =>
      rw [apegPrev_succ, apegIter_succ]
  · intro k
    simp [apegIter_succ]
  · intro k
    simp [apegIter_succ]

/-- Specialization of `isAPEGSeq_apegIter` when `HasSingleValuedResolvent T η J` holds. -/
theorem isAPEGSeq_apegIter_of_hasSingleValuedResolvent {F J : H → H} {T : H → Set H}
    {γ η : ℝ} {ηHat θ ν : ℕ → ℝ} {x₀ ξ₀ : H} (hJ : HasSingleValuedResolvent T η J)
    (hη : η ≠ 0) (hηHat0 : ηHat 0 ≠ 0) (hξ₀ : ξ₀ ∈ T x₀) :
    IsAPEGSeq F T γ η ηHat θ ν
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).1)
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).2.1)
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).2.2.1)
      (fun k ↦ (apegIter F J γ η ηHat θ ν x₀ ξ₀ k).2.2.2)
      ((η / ηHat 0) • (F x₀ + ξ₀)) :=
  isAPEGSeq_apegIter hJ.mem_setResolvent hη hηHat0 hξ₀ (hJ.eq_iff.mpr ⟨ξ₀, hξ₀, rfl⟩)

end ModuleSeq

end SequenceSpec

/-! ### Potential Function -/

section Potential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lyapunov potential function $\hat{\mathcal{P}}_k$ for APEG convergence analysis. -/
noncomputable def apegPotential (a b c t : ℕ → ℝ) (F : H → H) (x y z wHat : ℕ → H)
    (wHatPrev0 xStar : H) (k : ℕ) : ℝ :=
  a k * ‖apegWPrev F x y wHat wHatPrev0 k‖ ^ 2 +
    b k * ⟪apegWPrev F x y wHat wHatPrev0 k, z k - y k⟫_ℝ +
    ‖z k + t k • (y k - z k) - xStar‖ ^ 2 +
    c k * ‖apegWPrev F x y wHat wHatPrev0 k - apegPrev wHat wHatPrev0 k‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.apegPotential`. -/
theorem apegPotential_def (a b c t : ℕ → ℝ) (F : H → H) (x y z wHat : ℕ → H)
    (wHatPrev0 xStar : H) :
    apegPotential a b c t F x y z wHat wHatPrev0 xStar = fun k ↦
      a k * ‖apegWPrev F x y wHat wHatPrev0 k‖ ^ 2 +
        b k * ⟪apegWPrev F x y wHat wHatPrev0 k, z k - y k⟫_ℝ +
        ‖z k + t k • (y k - z k) - xStar‖ ^ 2 +
        c k * ‖apegWPrev F x y wHat wHatPrev0 k - apegPrev wHat wHatPrev0 k‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.apegPotential`. -/
@[simp, grind =]
theorem apegPotential_apply (a b c t : ℕ → ℝ) (F : H → H) (x y z wHat : ℕ → H)
    (wHatPrev0 xStar : H) (k : ℕ) :
    apegPotential a b c t F x y z wHat wHatPrev0 xStar k =
      a k * ‖apegWPrev F x y wHat wHatPrev0 k‖ ^ 2 +
        b k * ⟪apegWPrev F x y wHat wHatPrev0 k, z k - y k⟫_ℝ +
        ‖z k + t k • (y k - z k) - xStar‖ ^ 2 +
        c k * ‖apegWPrev F x y wHat wHatPrev0 k - apegPrev wHat wHatPrev0 k‖ ^ 2 := by rfl

end Potential

end Papers.arxiv_2302_04099
