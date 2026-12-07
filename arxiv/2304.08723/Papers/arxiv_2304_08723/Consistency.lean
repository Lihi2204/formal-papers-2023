module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v3), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.BoundaryConditions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Root-$T\overline{T}$ from Consistency Conditions (Section 3.1)

This module formalizes Section 3.1 of Ebert, Ferko, and Sun (`arXiv:2304.08723v3`), covering:
- Conformal-seed derivation of root-$T\overline{T}$ boundary conditions: tracelessness constraint
  (eq. (895)), group composition equivalence (eqs. (902)--(928)), functional/ODE uniqueness
  (eqs. (939)--(954)), and group laws for `rootTTDeformedMetric`, `rootTTDeformedTraceless`, and
  `rootTTDeformedStress` (eqs. (825)--(831)).
- Non-conformal ansatz, general commutativity of $T\overline{T}$ and root-$T\overline{T}$ on the
  physical branch $\det(I - \lambda \gamma^{-1}\widehat{T}) > 0$ (eq. (1048)), and uniqueness
  forcing $f_1 = f_2 = f_3 = f_4 = 1$ (eqs. (1054)--(1074)).

Section 3.2 (deformed cylinder energy levels and cylinder uniqueness PDE) is formalized in
`Papers.arxiv_2304_08723.CylinderUniqueness`.

## Main declarations
- `Papers.arxiv_2304_08723.conformalSeedMetric`,
  `Papers.arxiv_2304_08723.conformalSeedStress`,
  `Papers.arxiv_2304_08723.conformalSeed_traceless_iff`,
  `Papers.arxiv_2304_08723.conformalSeed_group_constraints_iff`,
  `Papers.arxiv_2304_08723.conformalSeed_f12_ode_unique`,
  `Papers.arxiv_2304_08723.conformalSeed_f12_functional_unique`,
  `Papers.arxiv_2304_08723.conformalSeed_f3_ode_unique`,
  `Papers.arxiv_2304_08723.conformalSeed_abc_eq`,
  `Papers.arxiv_2304_08723.conformalSeed_eq_rootTTDeformed`.
- `Papers.arxiv_2304_08723.nonConformalAnsatzMetric`,
  `Papers.arxiv_2304_08723.nonConformalAnsatzTraceless`,
  `Papers.arxiv_2304_08723.nonConformalAnsatzStress`,
  `Papers.arxiv_2304_08723.ttbar_rootTT_commute_metric`,
  `Papers.arxiv_2304_08723.ttbar_rootTT_commute_stress`,
  `Papers.arxiv_2304_08723.commutativity_forces_eq_one`.

## Source correspondence
- `arxiv_v3.tex`: lines 776--1083, equations (819)--(831),
  (882)--(972), and (1009)--(1080).

## Formalization Notes
- None in Section 3.1 (the missing $1/R$ factor in eq. (1131) of Section 3.2 is documented in
  `Papers.arxiv_2304_08723.CylinderUniqueness`).
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real
open scoped Topology

noncomputable section

/-! ### 1. Section 3.1 Conformal Seed Derivation (eqs. (882)--(972), (825)--(831)) -/

/-- General conformal-seed ansatz for the deformed metric (eq. (882)):
$\gamma^{(\mu)} = f_1(\mu)\gamma^{(0)} + \frac{f_2(\mu)}{\mathcal{R}^{(0)}} T^{(0)}$. -/
def conformalSeedMetric (f1 f2 : ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  f1 mu • γ + (f2 mu / rootTTOperator γ T) • T

@[simp]
theorem conformalSeedMetric_def (f1 f2 : ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    conformalSeedMetric f1 f2 γ T mu = f1 mu • γ + (f2 mu / rootTTOperator γ T) • T := by
  rfl

/-- General conformal-seed ansatz for the deformed stress tensor (eq. (883)):
$T^{(\mu)} = f_3(\mu) T^{(0)} + f_4(\mu)\mathcal{R}^{(0)}\gamma^{(0)}$. -/
def conformalSeedStress (f3 f4 : ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  f3 mu • T + (f4 mu * rootTTOperator γ T) • γ

@[simp]
theorem conformalSeedStress_def (f3 f4 : ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    conformalSeedStress f3 f4 γ T mu = f3 mu • T + (f4 mu * rootTTOperator γ T) • γ := by
  rfl

private theorem fin2_mix_mul {M : Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ}
    (hsq : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (a b c d : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M) *
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + d • M) =
      (a * c + b * d * R ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (a * d + b * c) • M := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hsq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private theorem fin2_mix_mul_comm_id_add (M : Matrix (Fin 2) (Fin 2) ℝ) (a1 b1 a2 b2 : ℝ) :
    (a1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b1 • M) *
        (a2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b2 • M) =
      (a2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b2 • M) *
        (a1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b1 • M) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, smul_eq_mul]
  ring

private theorem fin2_mix_trace {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace = 0) (a b : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M).trace = 2 * a := by
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, htr, smul_eq_mul, mul_zero, add_zero]
  ring

private theorem fin2_mix_det {M : Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ} (htr : M.trace = 0)
    (hsq : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (a b : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M).det = a ^ 2 - b ^ 2 * R ^ 2 := by
  have htrA := fin2_mix_trace htr a b
  have hmul := fin2_mix_mul hsq a b a b
  have hsq_tr : ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M) *
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M)).trace = 2 * a ^ 2 + 2 * b ^ 2 * R ^ 2 := by
    rw [hmul, fin2_mix_trace htr]
    ring
  have hs := fin2_trace_sq_sub_trace_sq (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M)
  rw [htrA, hsq_tr] at hs
  linarith

private theorem fin2_mix_inv_formula {M : Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ} (htr : M.trace = 0)
    (hsq : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (a b : ℝ)
    (hdet : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M).det ≠ 0) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M).det = a ^ 2 - b ^ 2 * R ^ 2 ∧
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • M)⁻¹ =
        (a ^ 2 - b ^ 2 * R ^ 2)⁻¹ •
          (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-b) • M) := by
  have hd_eq := fin2_mix_det htr hsq a b
  have hd0 : a ^ 2 - b ^ 2 * R ^ 2 ≠ 0 := by rw [← hd_eq]; exact hdet
  refine ⟨hd_eq, Matrix.inv_eq_right_inv ?_⟩
  rw [Matrix.mul_smul, fin2_mix_mul hsq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> field_simp [hd0] <;> ring

private theorem traceless_mixed_sq {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (htr : stressTrace γ T = 0) :
    (γ⁻¹ * T) * (γ⁻¹ * T) = rootTTOpSq γ T • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hTt : tracelessPart γ T = T := by
    rw [tracelessPart_def, htr, mul_zero, zero_smul, sub_zero]
  calc
    (γ⁻¹ * T) * (γ⁻¹ * T) = γ⁻¹ * (T * γ⁻¹ * T) := by simp only [Matrix.mul_assoc]
    _ = γ⁻¹ * (tracelessPart γ T * γ⁻¹ * tracelessPart γ T) := by rw [hTt]
    _ = γ⁻¹ * (rootTTOpSq γ T • γ) := by rw [traceless_sq_eq_rootTTOpSq_smul hγ]
    _ = rootTTOpSq γ T • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ]

private theorem fin2_lin_indep_of_traceless {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsUnit γ.det) (htr : stressTrace γ T = 0) (hR : 0 < rootTTOpSq γ T)
    {a b : ℝ} (h : a • γ + b • T = 0) : a = 0 ∧ b = 0 := by
  have hmul : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • (γ⁻¹ * T) = 0 := by
    have h0 := congrArg (γ⁻¹ * ·) h
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ,
      Matrix.mul_zero] at h0
    exact h0
  have ha : a = 0 := by
    have ht := congrArg Matrix.trace hmul
    rw [fin2_mix_trace (by rw [← stressTrace_def, htr]), Matrix.trace_zero] at ht
    linarith
  rw [ha, zero_smul, zero_add] at hmul
  have hb : b = 0 := by
    have h2 := congrArg (fun M ↦ (M * (γ⁻¹ * T)).trace) hmul
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← stressSqTrace_def, Matrix.zero_mul,
      Matrix.trace_zero] at h2
    have hsq : stressSqTrace γ T = 2 * rootTTOpSq γ T := by
      rw [rootTTOpSq_def, htr]; ring
    rw [hsq] at h2
    rcases mul_eq_zero.mp h2 with hb0 | hR0
    · exact hb0
    · linarith
  exact ⟨ha, hb⟩

private theorem fin2_comb_eq_iff {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (htr : stressTrace γ T = 0) (hR : 0 < rootTTOpSq γ T) {a1 b1 a2 b2 : ℝ} :
    a1 • γ + b1 • T = a2 • γ + b2 • T ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro h
    have hsub : (a1 - a2) • γ + (b1 - b2) • T = 0 := by
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linarith
    rcases fin2_lin_indep_of_traceless hγ htr hR hsub with ⟨ha, hb⟩
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Determinant of the conformal-seed deformed metric:
$\det\gamma^{(\mu)} = (f_1(\mu)^2 - f_2(\mu)^2)\det\gamma^{(0)}$. -/
theorem conformalSeedMetric_det (f1 f2 : ℝ → ℝ) {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsUnit γ.det) (htr : stressTrace γ T = 0) (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    (conformalSeedMetric f1 f2 γ T mu).det = (f1 mu ^ 2 - f2 mu ^ 2) * γ.det := by
  have hR_pos : 0 < rootTTOperator γ T := rootTTOperator_pos hR
  have hMtr : (γ⁻¹ * T).trace = 0 := by rw [← stressTrace_def, htr]
  have hM2 : (γ⁻¹ * T) * (γ⁻¹ * T) =
      (rootTTOperator γ T) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [rootTTOperator_sq hR] using traceless_mixed_sq hγ htr
  have hfac : conformalSeedMetric f1 f2 γ T mu =
      γ * (f1 mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (f2 mu / rootTTOperator γ T) • (γ⁻¹ * T)) := by
    rw [conformalSeedMetric_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, fin2_mix_det hMtr hM2]
  have hR0 : rootTTOperator γ T ≠ 0 := hR_pos.ne'
  field_simp [hR0]

private theorem conformalSeedMetric_inv (f1 f2 : ℝ → ℝ) {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsUnit γ.det) (htr : stressTrace γ T = 0) (hR : 0 < rootTTOpSq γ T) {mu : ℝ}
    (hdet : f1 mu ^ 2 - f2 mu ^ 2 ≠ 0) :
    (conformalSeedMetric f1 f2 γ T mu)⁻¹ =
      ((f1 mu ^ 2 - f2 mu ^ 2)⁻¹ •
        (f1 mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (-(f2 mu / rootTTOperator γ T)) • (γ⁻¹ * T))) * γ⁻¹ := by
  have hR0 : rootTTOperator γ T ≠ 0 := (rootTTOperator_pos hR).ne'
  have hM2 : (γ⁻¹ * T) * (γ⁻¹ * T) =
      (rootTTOperator γ T) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [rootTTOperator_sq hR] using traceless_mixed_sq hγ htr
  have hfac : conformalSeedMetric f1 f2 γ T mu =
      γ * (f1 mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (f2 mu / rootTTOperator γ T) • (γ⁻¹ * T)) := by
    rw [conformalSeedMetric_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
  apply Matrix.inv_eq_right_inv
  have hprod : (f1 mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (f2 mu / rootTTOperator γ T) • (γ⁻¹ * T)) *
      ((f1 mu ^ 2 - f2 mu ^ 2)⁻¹ • (f1 mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (-(f2 mu / rootTTOperator γ T)) • (γ⁻¹ * T))) = 1 := by
    rw [Matrix.mul_smul, fin2_mix_mul hM2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp [hdet, hR0] <;> ring
  rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ γ⁻¹, hprod, Matrix.one_mul,
    Matrix.mul_nonsing_inv γ hγ]

/-- Eq. (895): for a conformal seed ($T^\alpha{}_\alpha = 0$, $\mathcal{R}^{(0)} > 0$) and
non-degenerate deformed metric $\gamma^{(\mu)}$, the deformed stress tensor is traceless wrt
$\gamma^{(\mu)}$ iff $f_4(\mu) = f_2(\mu) f_3(\mu) / f_1(\mu)$. -/
theorem conformalSeed_traceless_iff (f1 f2 f3 f4 : ℝ → ℝ) {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsUnit γ.det) (htr : stressTrace γ T = 0) (hR : 0 < rootTTOpSq γ T) {mu : ℝ}
    (hf1 : f1 mu ≠ 0) (hmu : IsUnit (conformalSeedMetric f1 f2 γ T mu).det) :
    stressTrace (conformalSeedMetric f1 f2 γ T mu) (conformalSeedStress f3 f4 γ T mu) = 0 ↔
      f4 mu = f2 mu * f3 mu / f1 mu := by
  have hdet : f1 mu ^ 2 - f2 mu ^ 2 ≠ 0 := by
    intro h0
    have hd : (conformalSeedMetric f1 f2 γ T mu).det = 0 := by
      rw [conformalSeedMetric_det f1 f2 hγ htr hR mu, h0, zero_mul]
    exact not_isUnit_zero (hd ▸ hmu)
  have hR_pos : 0 < rootTTOperator γ T := rootTTOperator_pos hR
  have hMtr : (γ⁻¹ * T).trace = 0 := by rw [← stressTrace_def, htr]
  have hM2 : (γ⁻¹ * T) * (γ⁻¹ * T) =
      (rootTTOperator γ T) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [rootTTOperator_sq hR] using traceless_mixed_sq hγ htr
  have htr_val : stressTrace (conformalSeedMetric f1 f2 γ T mu)
      (conformalSeedStress f3 f4 γ T mu) =
      2 * rootTTOperator γ T * (f1 mu * f4 mu - f2 mu * f3 mu) /
        (f1 mu ^ 2 - f2 mu ^ 2) := by
    rw [stressTrace_def, conformalSeedMetric_inv f1 f2 hγ htr hR hdet, conformalSeedStress_def]
    have hmid : γ⁻¹ * (f3 mu • T + (f4 mu * rootTTOperator γ T) • γ) =
        (f4 mu * rootTTOperator γ T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          f3 mu • (γ⁻¹ * T) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ, add_comm]
    rw [Matrix.mul_assoc, hmid, Matrix.smul_mul, fin2_mix_mul hM2, Matrix.trace_smul,
      fin2_mix_trace hMtr, smul_eq_mul]
    field_simp [hdet, hR_pos.ne']
    ring
  rw [htr_val, div_eq_zero_iff]
  constructor
  · rintro (hmul | hd0)
    · have hdiff : f1 mu * f4 mu - f2 mu * f3 mu = 0 := by
        rcases mul_eq_zero.mp hmul with h2R | hd
        · exfalso; linarith
        · exact hd
      field_simp [hf1]; linarith
    · exact absurd hd0 hdet
  · intro hf4
    left
    rw [hf4]
    field_simp [hf1]
    ring

/-- Eqs. (902)--(928): assuming $f_1, f_3 > 0$, non-degenerate step-1 metric, and the
tracelessness constraint $f_4 = f_2 f_3 / f_1$, sequential deformations by $\mu_1$ and $\mu_2$
agree with a single deformation by $\mu_1 + \mu_2$ iff (925)--(927) hold. -/
theorem conformalSeed_group_constraints_iff (f1 f2 f3 : ℝ → ℝ)
    {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) (htr : stressTrace γ T = 0)
    (hR : 0 < rootTTOpSq γ T) {mu1 mu2 : ℝ} (hf1_1 : 0 < f1 mu1) (hf1_2 : 0 < f1 mu2)
    (hf1_12 : 0 < f1 (mu1 + mu2)) (hf3_1 : 0 < f3 mu1) (hf3_2 : 0 < f3 mu2)
    (hdet1 : IsUnit (conformalSeedMetric f1 f2 γ T mu1).det) :
    let f4 : ℝ → ℝ := fun m ↦ f2 m * f3 m / f1 m
    let γ1 := conformalSeedMetric f1 f2 γ T mu1
    let T1 := conformalSeedStress f3 f4 γ T mu1
    (conformalSeedMetric f1 f2 γ1 T1 mu2 = conformalSeedMetric f1 f2 γ T (mu1 + mu2) ∧
      conformalSeedStress f3 f4 γ1 T1 mu2 = conformalSeedStress f3 f4 γ T (mu1 + mu2)) ↔
      (f1 (mu1 + mu2) = f1 mu1 * f1 mu2 + f2 mu1 * f2 mu2 ∧
        f2 (mu1 + mu2) = f1 mu2 * f2 mu1 + f1 mu1 * f2 mu2 ∧
        f3 (mu1 + mu2) =
          f3 mu1 * f3 mu2 * (1 + f2 mu1 * f2 mu2 / (f1 mu1 * f1 mu2))) := by
  intro f4 γ1 T1
  have hR_pos : 0 < rootTTOperator γ T := rootTTOperator_pos hR
  have hR0 : rootTTOperator γ T ≠ 0 := hR_pos.ne'
  have hdet_ne : f1 mu1 ^ 2 - f2 mu1 ^ 2 ≠ 0 := by
    intro h0
    have hd : γ1.det = 0 := by
      dsimp [γ1]; rw [conformalSeedMetric_det f1 f2 hγ htr hR mu1, h0, zero_mul]
    exact not_isUnit_zero (hd ▸ hdet1)
  have hM2 : (γ⁻¹ * T) * (γ⁻¹ * T) =
      (rootTTOperator γ T) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [rootTTOperator_sq hR] using traceless_mixed_sq hγ htr
  have hinv_T1 : γ1⁻¹ * T1 = (f3 mu1 / f1 mu1) • (γ⁻¹ * T) := by
    dsimp [γ1, T1, f4]
    rw [conformalSeedMetric_inv f1 f2 hγ htr hR hdet_ne, conformalSeedStress_def]
    have hmid : γ⁻¹ * (f3 mu1 • T + (f2 mu1 * f3 mu1 / f1 mu1 * rootTTOperator γ T) • γ) =
        (f2 mu1 * f3 mu1 / f1 mu1 * rootTTOperator γ T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          f3 mu1 • (γ⁻¹ * T) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ, add_comm]
    rw [Matrix.mul_assoc, hmid, Matrix.smul_mul, fin2_mix_mul hM2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp [hdet_ne, hf1_1.ne', hR0] <;> ring
  have hR1 : rootTTOperator γ1 T1 = (f3 mu1 / f1 mu1) * rootTTOperator γ T := by
    rw [rootTTOperator_def, rootTTOpSq_def, stressTrace_def, stressSqTrace_def, hinv_T1,
      Matrix.trace_smul, ← stressTrace_def, htr, smul_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, ← stressSqTrace_def]
    have hsq_tr : stressSqTrace γ T = 2 * (rootTTOperator γ T) ^ 2 := by
      have hp := rootTTOpSq_def γ T
      rw [htr, ← rootTTOperator_sq hR] at hp
      linarith
    rw [hsq_tr, smul_eq_mul, smul_eq_mul]
    have hval : (1 / 2 : ℝ) * (f3 mu1 / f1 mu1 * (f3 mu1 / f1 mu1 *
        (2 * (rootTTOperator γ T) ^ 2))) - (1 / 4 : ℝ) * 0 ^ 2 =
        ((f3 mu1 / f1 mu1) * rootTTOperator γ T) ^ 2 := by ring
    rw [hval, Real.sqrt_sq (mul_nonneg (div_pos hf3_1 hf1_1).le hR_pos.le)]
  have hseq_m : conformalSeedMetric f1 f2 γ1 T1 mu2 =
      (f1 mu1 * f1 mu2 + f2 mu1 * f2 mu2) • γ +
        ((f1 mu2 * f2 mu1 + f1 mu1 * f2 mu2) / rootTTOperator γ T) • T := by
    rw [conformalSeedMetric_def, hR1]
    dsimp [γ1, T1, f4]
    rw [conformalSeedMetric_def, conformalSeedStress_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hf1_1.ne', hf3_1.ne', hR0]
    ring
  have hseq_s : conformalSeedStress f3 f4 γ1 T1 mu2 =
      (f3 mu1 * f3 mu2 * (f2 mu1 / f1 mu1 + f2 mu2 / f1 mu2) * rootTTOperator γ T) • γ +
        (f3 mu1 * f3 mu2 * (1 + f2 mu1 * f2 mu2 / (f1 mu1 * f1 mu2))) • T := by
    rw [conformalSeedStress_def, hR1]
    dsimp [γ1, T1, f4]
    rw [conformalSeedMetric_def, conformalSeedStress_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hf1_1.ne', hf1_2.ne', hR0]
    ring
  rw [hseq_m, hseq_s, conformalSeedMetric_def, conformalSeedStress_def,
    add_comm (f3 (mu1 + mu2) • T), fin2_comb_eq_iff hγ htr hR, fin2_comb_eq_iff hγ htr hR]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
    have h2' : f2 (mu1 + mu2) = f1 mu2 * f2 mu1 + f1 mu1 * f2 mu2 := by
      field_simp [hR0] at h2
      exact h2.symm
    exact ⟨h1.symm, h2', h3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1.symm, by rw [h2]⟩, ⟨?_, h3.symm⟩⟩
    dsimp [f4]
    have hf1_sum : f1 mu1 * f1 mu2 + f2 mu1 * f2 mu2 ≠ 0 := by linarith
    rw [h2, h3, h1]
    field_simp [hf1_1.ne', hf1_2.ne', hf1_sum]

private theorem const_on_univ {φ : ℝ → ℝ} (hφ : ∀ x : ℝ, HasDerivAt φ 0 x) (x : ℝ) :
    φ x = φ 0 :=
  is_const_of_deriv_eq_zero (fun y ↦ (hφ y).differentiableAt) (fun y ↦ (hφ y).deriv) x 0

/-- Eqs. (939)--(945): unique solution to $f_1' = a f_1 + b f_2$, $f_2' = b f_1 + a f_2$ with
$f_1(0) = 1$, $f_2(0) = 0$. -/
theorem conformalSeed_f12_ode_unique {f1 f2 : ℝ → ℝ} {a b : ℝ}
    (hf1 : ∀ x, HasDerivAt f1 (a * f1 x + b * f2 x) x)
    (hf2 : ∀ x, HasDerivAt f2 (b * f1 x + a * f2 x) x)
    (h01 : f1 0 = 1) (h02 : f2 0 = 0) :
    ∀ x, f1 x = Real.exp (a * x) * Real.cosh (b * x) ∧
      f2 x = Real.exp (a * x) * Real.sinh (b * x) := by
  let u : ℝ → ℝ := fun x ↦ Real.exp (-(a + b) * x) * (f1 x + f2 x)
  let v : ℝ → ℝ := fun x ↦ Real.exp (-(a - b) * x) * (f1 x - f2 x)
  have hu : ∀ x, HasDerivAt u 0 x := by
    intro x
    have hlin : HasDerivAt (fun s ↦ -(a + b) * s) (-(a + b)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(a + b))
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(a + b) * s))
        (-(a + b) * Real.exp (-(a + b) * x)) x := by
      simpa [mul_comm] using hlin.exp
    refine (hexp.mul ((hf1 x).add (hf2 x))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hv : ∀ x, HasDerivAt v 0 x := by
    intro x
    have hlin : HasDerivAt (fun s ↦ -(a - b) * s) (-(a - b)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(a - b))
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(a - b) * s))
        (-(a - b) * Real.exp (-(a - b) * x)) x := by
      simpa [mul_comm] using hlin.exp
    refine (hexp.mul ((hf1 x).sub (hf2 x))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  intro x
  have hux : Real.exp (-(a + b) * x) * (f1 x + f2 x) = 1 := by
    have h := const_on_univ hu x
    dsimp [u] at h
    rw [mul_zero, Real.exp_zero, h01, h02, add_zero, one_mul] at h
    exact h
  have hvx : Real.exp (-(a - b) * x) * (f1 x - f2 x) = 1 := by
    have h := const_on_univ hv x
    dsimp [v] at h
    rw [mul_zero, Real.exp_zero, h01, h02, sub_zero, one_mul] at h
    exact h
  have hplus : f1 x + f2 x = Real.exp (a * x) * Real.exp (b * x) := by
    calc
      f1 x + f2 x = Real.exp ((a + b) * x) * (Real.exp (-(a + b) * x) * (f1 x + f2 x)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : (a + b) * x + -(a + b) * x = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
      _ = Real.exp ((a + b) * x) := by rw [hux, mul_one]
      _ = Real.exp (a * x) * Real.exp (b * x) := by rw [← Real.exp_add]; congr 1; ring
  have hminus : f1 x - f2 x = Real.exp (a * x) * Real.exp (-(b * x)) := by
    calc
      f1 x - f2 x = Real.exp ((a - b) * x) * (Real.exp (-(a - b) * x) * (f1 x - f2 x)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : (a - b) * x + -(a - b) * x = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
      _ = Real.exp ((a - b) * x) := by rw [hvx, mul_one]
      _ = Real.exp (a * x) * Real.exp (-(b * x)) := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

/-- Eqs. (925)--(926) to (939)--(945): differentiating the group composition laws at $\mu_2 = 0$
derives the linear ODE system and uniquely determines $f_1, f_2$. -/
theorem conformalSeed_f12_functional_unique {f1 f2 : ℝ → ℝ} {a b : ℝ}
    (h1eq : ∀ mu1 mu2, f1 (mu1 + mu2) = f1 mu1 * f1 mu2 + f2 mu1 * f2 mu2)
    (h2eq : ∀ mu1 mu2, f2 (mu1 + mu2) = f1 mu2 * f2 mu1 + f1 mu1 * f2 mu2)
    (h01 : f1 0 = 1) (h02 : f2 0 = 0)
    (hd1 : HasDerivAt f1 a 0) (hd2 : HasDerivAt f2 b 0) :
    ∀ x, f1 x = Real.exp (a * x) * Real.cosh (b * x) ∧
      f2 x = Real.exp (a * x) * Real.sinh (b * x) := by
  have hf1 : ∀ x, HasDerivAt f1 (a * f1 x + b * f2 x) x := by
    intro x
    have hshift : HasDerivAt (fun t ↦ f1 (x + t)) (a * f1 x + b * f2 x) 0 := by
      have heq : (fun t ↦ f1 (x + t)) = (fun t ↦ f1 x * f1 t + f2 x * f2 t) := by
        ext t; exact h1eq x t
      rw [heq]
      refine ((hd1.const_mul (f1 x)).add (hd2.const_mul (f2 x))).congr_deriv ?_
      ring
    have hcomp := hshift.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
      |>.congr_deriv (by ring)
  have hf2 : ∀ x, HasDerivAt f2 (b * f1 x + a * f2 x) x := by
    intro x
    have hshift : HasDerivAt (fun t ↦ f2 (x + t)) (b * f1 x + a * f2 x) 0 := by
      have heq : (fun t ↦ f2 (x + t)) = (fun t ↦ f1 t * f2 x + f1 x * f2 t) := by
        ext t; exact h2eq x t
      rw [heq]
      refine ((hd1.mul_const (f2 x)).add (hd2.const_mul (f1 x))).congr_deriv ?_
      ring
    have hcomp := hshift.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
      |>.congr_deriv (by ring)
  exact conformalSeed_f12_ode_unique hf1 hf2 h01 h02

private theorem hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have htan : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := by
    ext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [htan]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hch
  refine hd.congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq x
  field_simp [hch]
  linarith

/-- Eqs. (951)--(954): if $f_3(\mu_1 + \mu_2) = f_3(\mu_1) f_3(\mu_2)(1 + \tanh(b\mu_1)
\tanh(b\mu_2))$, $f_3(0) = 1$, and $f_3'(0) = c$, then $f_3(x) = e^{cx}\cosh(bx)$. -/
theorem conformalSeed_f3_ode_unique {f3 : ℝ → ℝ} {b c : ℝ}
    (hfeq : ∀ mu1 mu2, f3 (mu1 + mu2) =
      f3 mu1 * f3 mu2 * (1 + Real.tanh (b * mu1) * Real.tanh (b * mu2)))
    (h0 : f3 0 = 1) (hd0 : HasDerivAt f3 c 0) :
    ∀ x, f3 x = Real.exp (c * x) * Real.cosh (b * x) := by
  have hderiv : ∀ x, HasDerivAt f3 ((c + b * Real.tanh (b * x)) * f3 x) x := by
    intro x
    have htan : HasDerivAt (fun t ↦ 1 + Real.tanh (b * x) * Real.tanh (b * t))
        (b * Real.tanh (b * x)) 0 := by
      have hb : HasDerivAt (fun t ↦ b * t) b 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul b).congr_deriv (mul_one b)
      have ht := (hasDerivAt_tanh_real (b * 0)).comp 0 hb
      have hconst := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        (ht.const_mul (Real.tanh (b * x)))
      refine hconst.congr_deriv ?_
      simp [Real.cosh_zero]
      ring
    have hprod := (hd0.const_mul (f3 x)).mul htan
    have hshift : HasDerivAt (fun t ↦ f3 (x + t)) ((c + b * Real.tanh (b * x)) * f3 x) 0 := by
      have heq : (fun t ↦ f3 (x + t)) =
          (fun t ↦ f3 x * f3 t * (1 + Real.tanh (b * x) * Real.tanh (b * t))) := by
        ext t; exact hfeq x t
      rw [heq]
      refine hprod.congr_deriv ?_
      rw [mul_zero, Real.tanh_zero, mul_zero, add_zero, h0, mul_one]
      ring
    have hcomp := hshift.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
      |>.congr_deriv (by ring)
  let ψ : ℝ → ℝ := fun x ↦ f3 x / (Real.exp (c * x) * Real.cosh (b * x))
  have hψ : ∀ x, HasDerivAt ψ 0 x := by
    intro x
    have hc : HasDerivAt (fun s ↦ c * s) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * x)) x := by
      simpa [mul_comm] using hc.exp
    have hch : HasDerivAt (fun s ↦ Real.cosh (b * s)) (b * Real.sinh (b * x)) x := by
      have hb : HasDerivAt (fun s ↦ b * s) b x :=
        ((hasDerivAt_id x).const_mul b).congr_deriv (mul_one b)
      exact ((Real.hasDerivAt_cosh (b * x)).comp x hb).congr_deriv (by ring)
    have hden_pos : 0 < Real.exp (c * x) * Real.cosh (b * x) :=
      mul_pos (Real.exp_pos _) (Real.cosh_pos _)
    refine ((hderiv x).div (hexp.mul hch) hden_pos.ne').congr_deriv ?_
    have hch_ne : Real.cosh (b * x) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Pi.mul_apply]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hden_pos.ne', hch_ne]
    ring
  intro x
  have hconst := const_on_univ hψ x
  dsimp [ψ] at hconst
  rw [mul_zero, mul_zero, Real.exp_zero, Real.cosh_zero, mul_one, h0, div_one] at hconst
  have hden_ne : Real.exp (c * x) * Real.cosh (b * x) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne'
  exact (div_eq_one_iff_eq hden_ne).mp hconst

/-- Eqs. (959)--(960): combining the tracelessness constraint (895) with the group functional
laws yields the general conformal-seed deformed boundary conditions parameterized by $a, b, c$. -/
theorem conformalSeed_abc_eq {f1 f2 f3 f4 : ℝ → ℝ} {a b c : ℝ}
    (h1eq : ∀ mu1 mu2, f1 (mu1 + mu2) = f1 mu1 * f1 mu2 + f2 mu1 * f2 mu2)
    (h2eq : ∀ mu1 mu2, f2 (mu1 + mu2) = f1 mu2 * f2 mu1 + f1 mu1 * f2 mu2)
    (h3eq : ∀ mu1 mu2, f3 (mu1 + mu2) =
      f3 mu1 * f3 mu2 * (1 + f2 mu1 * f2 mu2 / (f1 mu1 * f1 mu2)))
    (hf4 : ∀ x, f4 x = f2 x * f3 x / f1 x)
    (h01 : f1 0 = 1) (h02 : f2 0 = 0) (h03 : f3 0 = 1)
    (hd1 : HasDerivAt f1 a 0) (hd2 : HasDerivAt f2 b 0) (hd3 : HasDerivAt f3 c 0)
    (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    conformalSeedMetric f1 f2 γ T mu =
      Real.exp (a * mu) • (Real.cosh (b * mu) • γ +
        (Real.sinh (b * mu) / rootTTOperator γ T) • T) ∧
      conformalSeedStress f3 f4 γ T mu =
        Real.exp (c * mu) • (Real.cosh (b * mu) • T +
          (Real.sinh (b * mu) * rootTTOperator γ T) • γ) := by
  have h12 := conformalSeed_f12_functional_unique h1eq h2eq h01 h02 hd1 hd2
  have h3_eq : ∀ mu1 mu2, f3 (mu1 + mu2) =
      f3 mu1 * f3 mu2 * (1 + Real.tanh (b * mu1) * Real.tanh (b * mu2)) := by
    intro mu1 mu2
    rw [h3eq mu1 mu2, (h12 mu1).1, (h12 mu1).2, (h12 mu2).1, (h12 mu2).2,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have he1 : Real.exp (a * mu1) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp (a * mu2) ≠ 0 := (Real.exp_pos _).ne'
    have hc1 : Real.cosh (b * mu1) ≠ 0 := (Real.cosh_pos _).ne'
    have hc2 : Real.cosh (b * mu2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [he1, he2, hc1, hc2]
  have h3 := conformalSeed_f3_ode_unique h3_eq h03 hd3
  have hf4_mu : f4 mu = Real.exp (c * mu) * Real.sinh (b * mu) := by
    rw [hf4 mu, (h12 mu).1, (h12 mu).2, h3 mu]
    have he : Real.exp (a * mu) ≠ 0 := (Real.exp_pos _).ne'
    have hc : Real.cosh (b * mu) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [he, hc]
  constructor
  · rw [conformalSeedMetric_def, (h12 mu).1, (h12 mu).2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [conformalSeedStress_def, h3 mu, hf4_mu]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Eqs. (970)--(971): specializing $a = c = 0$, $b = 1$ in the conformal-seed ansatz recovers
`rootTTDeformedMetric` and `rootTTDeformedStress`. -/
theorem conformalSeed_eq_rootTTDeformed {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : stressTrace γ T = 0) (mu : ℝ) :
    conformalSeedMetric Real.cosh Real.sinh γ T mu = rootTTDeformedMetric γ T mu ∧
      conformalSeedStress Real.cosh Real.sinh γ T mu = rootTTDeformedStress γ T mu := by
  have hTt : tracelessPart γ T = T := by
    rw [tracelessPart_def, htr, mul_zero, zero_smul, sub_zero]
  constructor
  · rw [conformalSeedMetric_def, rootTTDeformedMetric_def, hTt]
  · rw [conformalSeedStress_def, rootTTDeformedStress_def, rootTTDeformedTraceless_def, hTt,
      htr, mul_zero, zero_smul, add_zero]

/-- Identity property at $\mu = 0$ (eq. (834)): `rootTTDeformedMetric`,
`rootTTDeformedTraceless`, and `rootTTDeformedStress` reduce to the undeformed data at $\mu = 0$.
-/
theorem rootTTDeformed_zero (γ T : Matrix (Fin 2) (Fin 2) ℝ) :
    rootTTDeformedMetric γ T 0 = γ ∧
      rootTTDeformedTraceless γ T 0 = tracelessPart γ T ∧
      rootTTDeformedStress γ T 0 = T := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rootTTDeformedMetric_def]
  · simp [rootTTDeformedTraceless_def]
  · rw [rootTTDeformedStress_def, rootTTDeformedTraceless_def, rootTTDeformedMetric_def]
    simp only [Real.cosh_zero, Real.sinh_zero, one_smul, zero_mul, zero_div, zero_smul, add_zero]
    exact (stress_eq_traceless_add_trace γ T).symm

/-- Group composition law (eqs. (825)--(831)) for `rootTTDeformedMetric`. -/
theorem rootTTDeformedMetric_add {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu1 mu2 : ℝ) :
    rootTTDeformedMetric (rootTTDeformedMetric γ T mu1) (rootTTDeformedStress γ T mu1) mu2 =
      rootTTDeformedMetric γ T (mu1 + mu2) := by
  rw [rootTTDeformedMetric_def, rootTTDeformed_rootTTOperator_eq hγ hR mu1,
    rootTTDeformedStress_tracelessPart hγ hR mu1, rootTTDeformedMetric_def,
    rootTTDeformedTraceless_def, rootTTDeformedMetric_def]
  have hR0 : rootTTOperator γ T ≠ 0 := (rootTTOperator_pos hR).ne'
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Real.cosh_add, Real.sinh_add]
  field_simp [hR0]
  ring

/-- Group composition law (eqs. (825)--(831)) for `rootTTDeformedTraceless`. -/
theorem rootTTDeformedTraceless_add {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu1 mu2 : ℝ) :
    rootTTDeformedTraceless (rootTTDeformedMetric γ T mu1) (rootTTDeformedStress γ T mu1) mu2 =
      rootTTDeformedTraceless γ T (mu1 + mu2) := by
  rw [rootTTDeformedTraceless_def, rootTTDeformed_rootTTOperator_eq hγ hR mu1,
    rootTTDeformedStress_tracelessPart hγ hR mu1, rootTTDeformedTraceless_def,
    rootTTDeformedMetric_def, rootTTDeformedTraceless_def]
  have hR0 : rootTTOperator γ T ≠ 0 := (rootTTOperator_pos hR).ne'
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Real.cosh_add, Real.sinh_add]
  field_simp [hR0]
  ring

/-- Group composition law (eqs. (825)--(831)) for `rootTTDeformedStress`. -/
theorem rootTTDeformedStress_add {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu1 mu2 : ℝ) :
    rootTTDeformedStress (rootTTDeformedMetric γ T mu1) (rootTTDeformedStress γ T mu1) mu2 =
      rootTTDeformedStress γ T (mu1 + mu2) := by
  rw [rootTTDeformedStress_def, rootTTDeformedStress_trace hγ hR mu1,
    rootTTDeformedTraceless_add hγ hR mu1 mu2, rootTTDeformedMetric_add hγ hR mu1 mu2,
    rootTTDeformedStress_def]

/-! ### 2. Section 3.1 Non-Conformal Seed & Commutativity (eqs. (1009)--(1080)) -/

/-- General non-conformal deformed metric ansatz (eq. (1009)) parameterized by
$y = x_1 / \mathcal{R}^{(0)}$. -/
def nonConformalAnsatzMetric (f1 f2 : ℝ → ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ)
    (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let y := stressTrace γ T / rootTTOperator γ T
  (f1 mu y * Real.cosh mu) • γ +
    (f2 mu y * Real.sinh mu / rootTTOperator γ T) • tracelessPart γ T

@[simp]
theorem nonConformalAnsatzMetric_def (f1 f2 : ℝ → ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ)
    (mu : ℝ) :
    nonConformalAnsatzMetric f1 f2 γ T mu =
      (f1 mu (stressTrace γ T / rootTTOperator γ T) * Real.cosh mu) • γ +
        (f2 mu (stressTrace γ T / rootTTOperator γ T) * Real.sinh mu / rootTTOperator γ T) •
          tracelessPart γ T := by
  rfl

/-- General non-conformal deformed traceless stress-tensor ansatz (eq. (1010)). -/
def nonConformalAnsatzTraceless (f3 f4 : ℝ → ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ)
    (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let y := stressTrace γ T / rootTTOperator γ T
  (f3 mu y * Real.cosh mu) • tracelessPart γ T +
    (f4 mu y * Real.sinh mu * rootTTOperator γ T) • γ

@[simp]
theorem nonConformalAnsatzTraceless_def (f3 f4 : ℝ → ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ)
    (mu : ℝ) :
    nonConformalAnsatzTraceless f3 f4 γ T mu =
      (f3 mu (stressTrace γ T / rootTTOperator γ T) * Real.cosh mu) • tracelessPart γ T +
        (f4 mu (stressTrace γ T / rootTTOperator γ T) * Real.sinh mu * rootTTOperator γ T) •
          γ := by
  rfl

/-- Full non-conformal deformed stress tensor reconstructed from `nonConformalAnsatzTraceless`
and `nonConformalAnsatzMetric` while preserving the scalar trace invariant $x_1$. -/
def nonConformalAnsatzStress (f1 f2 f3 f4 : ℝ → ℝ → ℝ) (γ T : Matrix (Fin 2) (Fin 2) ℝ)
    (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  nonConformalAnsatzTraceless f3 f4 γ T mu +
    ((1 / 2 : ℝ) * stressTrace γ T) • nonConformalAnsatzMetric f1 f2 γ T mu

@[simp]
theorem nonConformalAnsatzStress_def (f1 f2 f3 f4 : ℝ → ℝ → ℝ)
    (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    nonConformalAnsatzStress f1 f2 f3 f4 γ T mu =
      nonConformalAnsatzTraceless f3 f4 γ T mu +
        ((1 / 2 : ℝ) * stressTrace γ T) • nonConformalAnsatzMetric f1 f2 γ T mu := by
  rfl

private theorem ttbar_K_expr {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) :
    γ⁻¹ * traceReversed γ T =
      (-(1 / 2 : ℝ) * stressTrace γ T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : ℝ) • (γ⁻¹ * tracelessPart γ T) := by
  rw [traceReversed_def, tracelessPart_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.nonsing_inv_mul γ hγ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private theorem ttbar_A_conj {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) {lam : ℝ}
    (hA : IsUnit (1 - lam • (γ⁻¹ * traceReversed γ T)).det) :
    let K := γ⁻¹ * traceReversed γ T
    let A := 1 - lam • K
    K * A = A * K ∧ (A⁻¹ * A⁻¹ * γ⁻¹) * (γ * K * A) = A⁻¹ * K := by
  intro K A
  have hKA : K * A = A * K := by
    dsimp [A]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hKA, ?_⟩
  calc
    (A⁻¹ * A⁻¹ * γ⁻¹) * (γ * K * A)
        = A⁻¹ * A⁻¹ * (γ⁻¹ * γ) * K * A := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A⁻¹ * (K * A)) := by
          rw [Matrix.nonsing_inv_mul γ hγ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A⁻¹ * (A * K)) := by rw [hKA]
    _ = A⁻¹ * ((A⁻¹ * A) * K) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * K := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private theorem ttbar_deformed_in_algebra {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) {lam : ℝ}
    (hA : 0 < (1 - lam • (γ⁻¹ * traceReversed γ T)).det) :
    let R := rootTTOperator γ T
    let M := γ⁻¹ * tracelessPart γ T
    let K := γ⁻¹ * traceReversed γ T
    let A := 1 - lam • K
    let γL := ttDeformedMetric γ T lam
    let TL := ttDeformedStress γ T lam
    IsUnit γL.det ∧
      γL⁻¹ * tracelessPart γL TL = (A.det)⁻¹ • M ∧
      rootTTOperator γL TL = R / A.det ∧
      stressTrace γL TL = -(A⁻¹ * K).trace := by
  intro R M K A γL TL
  have hR_pos : 0 < R := rootTTOperator_pos hR
  have hMtr : M.trace = 0 := by dsimp [M]; rw [← stressTrace_def, tracelessPart_trace hγ]
  have hMsq : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rootTT_mixed_sq hγ hR
  have hK : K = (-(1 / 2 : ℝ) * stressTrace γ T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : ℝ) • M := ttbar_K_expr hγ
  have hA_expr : A = (1 + (1 / 2 : ℝ) * lam * stressTrace γ T) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-lam) • M := by
    dsimp [A]; rw [hK]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hA_unit : IsUnit A.det := hA.ne'.isUnit
  have hγL_eq : γL = γ * A * A := ttDeformedMetric_eq_mul_sq hγ lam
  have hγL_unit : IsUnit γL.det := by
    rw [hγL_eq, Matrix.det_mul, Matrix.det_mul]
    exact (hγ.mul hA_unit).mul hA_unit
  have hγL_inv : γL⁻¹ = A⁻¹ * A⁻¹ * γ⁻¹ := by
    rw [hγL_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hγK : γ * K = traceReversed γ T := by
    dsimp [K]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
  have hγL_ThatL : γL⁻¹ * traceReversed γL TL = A⁻¹ * K := by
    rw [ttDeformedStress_traceReversed hγL_unit, ttDeformedTraceRev_eq_mul, hγL_inv]
    conv_lhs => rhs; lhs; rw [← hγK]
    exact (ttbar_A_conj hγ hA_unit).2
  have htr_TL : stressTrace γL TL = -(A⁻¹ * K).trace := by
    have htr := traceReversed_trace (T := TL) hγL_unit
    rw [stressTrace_def, hγL_ThatL] at htr
    linarith
  have hA_det : A.det = (1 + (1 / 2 : ℝ) * lam * stressTrace γ T) ^ 2 - (-lam) ^ 2 * R ^ 2 := by
    rw [hA_expr, fin2_mix_det hMtr hMsq]
  have hA_inv : A⁻¹ = (A.det)⁻¹ • ((1 + (1 / 2 : ℝ) * lam * stressTrace γ T) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + lam • M) := by
    have hi := fin2_mix_inv_formula hMtr hMsq (1 + (1 / 2 : ℝ) * lam * stressTrace γ T) (-lam)
      (by rw [← hA_expr]; exact hA.ne')
    have hi2 := hi.2
    rw [← hA_expr, ← hA_det, neg_neg] at hi2
    exact hi2
  have hAinvK_M : A⁻¹ * K - ((1 / 2 : ℝ) * (A⁻¹ * K).trace) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = (A.det)⁻¹ • M := by
    have hprod : A⁻¹ * K = ((A.det)⁻¹ * (lam * R ^ 2 -
        (1 / 2 : ℝ) * stressTrace γ T * (1 + (1 / 2 : ℝ) * lam * stressTrace γ T))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) + (A.det)⁻¹ • M := by
      rw [hA_inv, hK, Matrix.smul_mul, fin2_mix_mul hMsq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have htr_AK : (A⁻¹ * K).trace = 2 * ((A.det)⁻¹ * (lam * R ^ 2 -
        (1 / 2 : ℝ) * stressTrace γ T * (1 + (1 / 2 : ℝ) * lam * stressTrace γ T))) := by
      rw [hprod, fin2_mix_trace hMtr]
    rw [htr_AK, hprod]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hγL_TL_tt : γL⁻¹ * tracelessPart γL TL = (A.det)⁻¹ • M := by
    rw [tracelessPart_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul γL hγL_unit]
    have hTL_tr : γL⁻¹ * TL = A⁻¹ * K - (A⁻¹ * K).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      nth_rw 1 [stress_eq_traceReversed_sub_trace (T := TL) hγL_unit]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul γL hγL_unit, hγL_ThatL,
        stressTrace_def, hγL_ThatL]
    rw [hTL_tr, htr_TL]
    have hsimp : A⁻¹ * K - (A⁻¹ * K).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((1 / 2 : ℝ) * -(A⁻¹ * K).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        A⁻¹ * K - ((1 / 2 : ℝ) * (A⁻¹ * K).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hsimp, hAinvK_M]
  have hRL : rootTTOperator γL TL = R / A.det := by
    rw [rootTTOperator_def, rootTTOpSq_eq_traceless hγL_unit, stressSqTrace_def, hγL_TL_tt,
      Matrix.smul_mul, Matrix.mul_smul, hMsq, smul_smul, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    have hsq : (1 / 2 : ℝ) * (A.det⁻¹ * A.det⁻¹ * R ^ 2 * 2) = (R / A.det) ^ 2 := by
      ring
    rw [hsq, Real.sqrt_sq (div_pos hR_pos hA).le]
  exact ⟨hγL_unit, hγL_TL_tt, hRL, htr_TL⟩

private theorem rootTT_K_invariance {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    (rootTTDeformedMetric γ T mu)⁻¹ *
        traceReversed (rootTTDeformedMetric γ T mu) (rootTTDeformedStress γ T mu) =
      γ⁻¹ * traceReversed γ T := by
  have hγmu : IsUnit (rootTTDeformedMetric γ T mu).det := by
    rw [rootTTDeformedMetric_det hγ hR mu]; exact hγ
  rw [traceReversed_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hγmu,
    rootTTDeformedStress_trace hγ hR mu, rootTTDeformedStress_def, Matrix.mul_add, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ hγmu, rootTT_A_mul_inv_traceless hγ hR mu, traceReversed_def,
    tracelessPart_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.nonsing_inv_mul γ hγ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private theorem ttbar_KB_comm {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (lam mu : ℝ) :
    let R := rootTTOperator γ T
    let M := γ⁻¹ * tracelessPart γ T
    let K := γ⁻¹ * traceReversed γ T
    let A := 1 - lam • K
    let B := Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh mu / R) • M
    K * B = B * K ∧ A * B = B * A := by
  intro R M K A B
  have hKB : K * B = B * K := by
    dsimp [K, M, B]; rw [ttbar_K_expr hγ]; exact fin2_mix_mul_comm_id_add M _ _ _ _
  have hAB : A * B = B * A := by
    dsimp [A]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hKB]
  exact ⟨hKB, hAB⟩

/-- Diagram L839--847 / eq. (1048) (metric): for any invertible $\gamma$ and $T$ with
$\mathcal{R}(\gamma, T)^2 > 0$ on the physical $T\overline{T}$ branch
$\det(I - \lambda \gamma^{-1}\widehat{T}) > 0$, $T\overline{T}$ and root-$T\overline{T}$
deformed metrics commute. -/
theorem ttbar_rootTT_commute_metric {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) {lam : ℝ}
    (hA : 0 < (1 - lam • (γ⁻¹ * traceReversed γ T)).det) (mu : ℝ) :
    ttDeformedMetric (rootTTDeformedMetric γ T mu) (rootTTDeformedStress γ T mu) lam =
      rootTTDeformedMetric (ttDeformedMetric γ T lam) (ttDeformedStress γ T lam) mu := by
  let R := rootTTOperator γ T
  let M := γ⁻¹ * tracelessPart γ T
  let K := γ⁻¹ * traceReversed γ T
  let A := 1 - lam • K
  let B := Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh mu / R) • M
  have hR_pos : 0 < R := rootTTOperator_pos hR
  have hγmu : IsUnit (rootTTDeformedMetric γ T mu).det := by
    rw [rootTTDeformedMetric_det hγ hR mu]; exact hγ
  have hγmu_fac : rootTTDeformedMetric γ T mu = γ * B := by
    have hγM : γ * M = tracelessPart γ T := by
      dsimp [M]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
    dsimp [B]
    rw [rootTTDeformedMetric_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      hγM]
  have hAB : B * A = A * B := (ttbar_KB_comm hγ lam mu).2.symm
  have hdata := ttbar_deformed_in_algebra hγ hR hA
  have hRHS : rootTTDeformedMetric (ttDeformedMetric γ T lam) (ttDeformedStress γ T lam) mu =
      ttDeformedMetric γ T lam * B := by
    have hγL_Tt : ttDeformedMetric γ T lam * ((A.det)⁻¹ • M) =
        tracelessPart (ttDeformedMetric γ T lam) (ttDeformedStress γ T lam) := by
      rw [← hdata.2.1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdata.1, Matrix.one_mul]
    have hmul : ttDeformedMetric γ T lam * B =
        Real.cosh mu • ttDeformedMetric γ T lam +
          (Real.sinh mu / R) • (ttDeformedMetric γ T lam * M) := by
      dsimp [B]; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    rw [rootTTDeformedMetric_def, hdata.2.2.1, ← hγL_Tt, hmul, Matrix.mul_smul, smul_smul]
    congr 2
    dsimp [R, A, K]
    field_simp [hR_pos.ne', hA.ne']
  rw [ttDeformedMetric_eq_mul_sq hγmu lam, rootTT_K_invariance hγ hR mu, hRHS, hγmu_fac,
    ttDeformedMetric_eq_mul_sq hγ lam]
  calc
    γ * B * A * A = γ * (B * A) * A := by simp only [Matrix.mul_assoc]
    _ = γ * (A * B) * A := by rw [hAB]
    _ = γ * A * (B * A) := by simp only [Matrix.mul_assoc]
    _ = γ * A * (A * B) := by rw [hAB]
    _ = γ * A * A * B := by simp only [Matrix.mul_assoc]

/-- Diagram L839--847 / eq. (1048) (stress tensor): under the hypotheses of
`ttbar_rootTT_commute_metric`, $T\overline{T}$ and root-$T\overline{T}$ deformed stress tensors
commute. -/
theorem ttbar_rootTT_commute_stress {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) {lam : ℝ}
    (hA : 0 < (1 - lam • (γ⁻¹ * traceReversed γ T)).det) (mu : ℝ) :
    ttDeformedStress (rootTTDeformedMetric γ T mu) (rootTTDeformedStress γ T mu) lam =
      rootTTDeformedStress (ttDeformedMetric γ T lam) (ttDeformedStress γ T lam) mu := by
  let R := rootTTOperator γ T
  let M := γ⁻¹ * tracelessPart γ T
  let K := γ⁻¹ * traceReversed γ T
  let A := 1 - lam • K
  let B := Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh mu / R) • M
  let γL := ttDeformedMetric γ T lam
  let TL := ttDeformedStress γ T lam
  let γmu := rootTTDeformedMetric γ T mu
  let Tmu := rootTTDeformedStress γ T mu
  have hR_pos : 0 < R := rootTTOperator_pos hR
  have hA_unit : IsUnit A.det := hA.ne'.isUnit
  have hγmu_unit : IsUnit γmu.det := by
    dsimp [γmu]; rw [rootTTDeformedMetric_det hγ hR mu]; exact hγ
  have hγmu_fac : γmu = γ * B := by
    have hγM : γ * M = tracelessPart γ T := by
      dsimp [M]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
    dsimp [γmu, B]
    rw [rootTTDeformedMetric_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      hγM]
  have hKmu : γmu⁻¹ * traceReversed γmu Tmu = K := rootTT_K_invariance hγ hR mu
  have hThat_mu : traceReversed γmu Tmu = γ * B * K := by
    nth_rw 1 [← Matrix.one_mul (traceReversed γmu Tmu), ← Matrix.mul_nonsing_inv γmu hγmu_unit,
      Matrix.mul_assoc, hKmu, hγmu_fac]
  have hKB : K * B = B * K := (ttbar_KB_comm hγ lam mu).1
  have hAB : A * B = B * A := (ttbar_KB_comm hγ lam mu).2
  have hdata := ttbar_deformed_in_algebra hγ hR hA
  have hγL_unit := hdata.1
  have hThatL_eq : ttDeformedTraceRev γ T lam = γ * K * A := by
    rw [ttDeformedTraceRev_eq_mul]
    have hγK : γ * K = traceReversed γ T := by
      dsimp [K]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
    rw [hγK]
  have hThat_mul_L : ttDeformedTraceRev γmu Tmu lam = ttDeformedTraceRev γ T lam * B := by
    rw [ttDeformedTraceRev_eq_mul, hKmu, hThat_mu, hThatL_eq]
    calc
      γ * B * K * A = γ * (B * K) * A := by simp only [Matrix.mul_assoc]
      _ = γ * (K * B) * A := by rw [hKB]
      _ = γ * K * (B * A) := by simp only [Matrix.mul_assoc]
      _ = γ * K * (A * B) := by rw [← hAB]
      _ = γ * K * A * B := by simp only [Matrix.mul_assoc]
  have hγL_eq : γL = γ * A * A := ttDeformedMetric_eq_mul_sq hγ lam
  have hγmuL_eq : ttDeformedMetric γmu Tmu lam = γL * B := by
    rw [ttDeformedMetric_eq_mul_sq hγmu_unit lam, hKmu, hγmu_fac, hγL_eq]
    calc
      γ * B * A * A = γ * (B * A) * A := by simp only [Matrix.mul_assoc]
      _ = γ * (A * B) * A := by rw [← hAB]
      _ = γ * A * (B * A) := by simp only [Matrix.mul_assoc]
      _ = γ * A * (A * B) := by rw [← hAB]
      _ = γ * A * A * B := by simp only [Matrix.mul_assoc]
  have hB_unit : IsUnit B.det := by
    have h1 : (γL * B).det = (ttDeformedMetric γmu Tmu lam).det := by rw [hγmuL_eq]
    have h2 : (ttDeformedMetric γmu Tmu lam).det = (γmu * A * A).det := by
      rw [ttDeformedMetric_eq_mul_sq hγmu_unit lam, hKmu]
    rw [Matrix.det_mul] at h1
    rw [Matrix.det_mul, Matrix.det_mul, rootTTDeformedMetric_det hγ hR mu] at h2
    have h4 : γL.det = γ.det * A.det * A.det := by
      rw [hγL_eq, Matrix.det_mul, Matrix.det_mul]
    have hd0 : γ.det * A.det * A.det ≠ 0 := by rw [← h4]; exact hγL_unit.ne_zero
    have h3 : γL.det * B.det = γ.det * A.det * A.det := h1.trans h2
    rw [h4] at h3
    have hB1 : B.det = 1 := mul_left_cancel₀ hd0 (by linarith [h3])
    rw [hB1]
    exact isUnit_one
  have hmid_AK : (A⁻¹ * A⁻¹ * γ⁻¹) * (γ * K * A) = A⁻¹ * K := (ttbar_A_conj hγ hA_unit).2
  have htr_muL : stressTrace (ttDeformedMetric γmu Tmu lam) (ttDeformedTraceRev γmu Tmu lam) =
      (A⁻¹ * K).trace := by
    rw [stressTrace_def, hγmuL_eq, hThat_mul_L, Matrix.mul_inv_rev, hThatL_eq, hγL_eq,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    have hAinv_B : A⁻¹ * B = B * A⁻¹ := by
      calc
        A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by
            rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
        _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (A * B) * A⁻¹ := by rw [hAB]
        _ = (A⁻¹ * A) * B * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mul]
    have hAinv_K_B : (A⁻¹ * K) * B = B * (A⁻¹ * K) := by
      calc
        (A⁻¹ * K) * B = A⁻¹ * (K * B) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (B * K) := by rw [hKB]
        _ = (A⁻¹ * B) * K := by simp only [Matrix.mul_assoc]
        _ = B * (A⁻¹ * K) := by rw [hAinv_B, Matrix.mul_assoc]
    have hconj : (B⁻¹ * (A⁻¹ * (A⁻¹ * γ⁻¹))) * (γ * K * A * B) = A⁻¹ * K := by
      calc
        (B⁻¹ * (A⁻¹ * (A⁻¹ * γ⁻¹))) * (γ * K * A * B)
            = B⁻¹ * ((A⁻¹ * A⁻¹ * γ⁻¹) * (γ * K * A) * B) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * (B * (A⁻¹ * K)) := by rw [hmid_AK, hAinv_K_B]
        _ = (B⁻¹ * B) * (A⁻¹ * K) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * K := by rw [Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mul]
    rw [hconj]
  have hLHS_eq : ttDeformedStress γmu Tmu lam = TL * B := by
    rw [ttDeformedStress_def, htr_muL, hThat_mul_L, hγmuL_eq, ← Matrix.smul_mul]
    dsimp [TL]
    rw [ttDeformedStress_def, sub_mul]
    have hγL_eq' : ttDeformedMetric γ T lam = γ * A * A := hγL_eq
    have htr_L : (A⁻¹ * K).trace =
        stressTrace (ttDeformedMetric γ T lam) (ttDeformedTraceRev γ T lam) := by
      rw [stressTrace_def, hγL_eq', hThatL_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      have hmid' : (A⁻¹ * (A⁻¹ * γ⁻¹)) * (γ * K * A) = A⁻¹ * K := by
        simpa only [Matrix.mul_assoc] using hmid_AK
      rw [hmid']
    rw [htr_L]
  have hRHS_eq : rootTTDeformedStress γL TL mu = TL * B := by
    have hTL_split : TL = tracelessPart γL TL + ((1 / 2 : ℝ) * stressTrace γL TL) • γL :=
      stress_eq_traceless_add_trace γL TL
    have hTtL : tracelessPart γL TL = γL * ((A.det)⁻¹ • M) := by
      rw [← hdata.2.1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hγL_unit, Matrix.one_mul]
    have hM2 : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rootTT_mixed_sq hγ hR
    have hTtL_B : tracelessPart γL TL * B = rootTTDeformedTraceless γL TL mu := by
      rw [rootTTDeformedTraceless_def, hdata.2.2.1, hTtL]
      dsimp [B]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
      have hmulM : ((A.det)⁻¹ • (γL * M)) * M = ((A.det)⁻¹ * R ^ 2) • γL := by
        rw [Matrix.smul_mul, Matrix.mul_assoc, hM2, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rw [hmulM, smul_smul]
      dsimp [R, A, K]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hR_pos.ne', hA.ne']
    rw [rootTTDeformedStress_def, ← ttbar_rootTT_commute_metric hγ hR hA mu, hγmuL_eq,
      ← hTtL_B, ← Matrix.smul_mul, ← add_mul, ← hTL_split]
  rw [hLHS_eq, hRHS_eq]

private def cftWitnessMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![ ![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0] ]

private def cftWitnessStress : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![ ![(1 / 2 : ℝ), 0], ![0, (1 / 2 : ℝ)] ]

private theorem cftWitness_props :
    IsLorentzianMatrix2 cftWitnessMetric ∧
      cftWitnessStress.IsSymm ∧
      stressTrace cftWitnessMetric cftWitnessStress = 0 ∧
      rootTTOpSq cftWitnessMetric cftWitnessStress = 1 ∧
      rootTTOperator cftWitnessMetric cftWitnessStress = 1 := by
  have h1 := erratum_rootTT_det_down_counterexample
  have hSymm : cftWitnessStress.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cftWitnessStress]
  have hR : rootTTOperator cftWitnessMetric cftWitnessStress = 1 := h1.2.2.1
  have hR2 : rootTTOpSq cftWitnessMetric cftWitnessStress = 1 := by
    have hp := rootTTOperator_def cftWitnessMetric cftWitnessStress
    rw [hR] at hp
    have hsq := congrArg (· ^ 2) hp
    norm_num at hsq
    have hnn : 0 ≤ rootTTOpSq cftWitnessMetric cftWitnessStress := by
      by_contra hlt
      push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hp
      norm_num at hp
    rw [Real.sq_sqrt hnn] at hsq
    exact hsq.symm
  exact ⟨h1.1, hSymm, h1.2.1, hR2, hR⟩

private theorem cftWitness_tt_eval (lam : ℝ) (hlam : lam ^ 2 < 1) :
    let γ0 := cftWitnessMetric
    let T0 := cftWitnessStress
    let γL := ttDeformedMetric γ0 T0 lam
    let TL := ttDeformedStress γ0 T0 lam
    0 < (1 - lam • (γ0⁻¹ * traceReversed γ0 T0)).det ∧
      γL = (1 + lam ^ 2) • γ0 - (2 * lam) • T0 ∧
      tracelessPart γL TL =
        ((1 + lam ^ 2) / (1 - lam ^ 2)) • T0 - (2 * lam / (1 - lam ^ 2)) • γ0 ∧
      rootTTOperator γL TL = 1 / (1 - lam ^ 2) ∧
      stressTrace γL TL = -(2 * lam) / (1 - lam ^ 2) ∧
      stressTrace γL TL / rootTTOperator γL TL = -2 * lam := by
  intro γ0 T0 γL TL
  have hp := cftWitness_props
  have hγ := hp.1.isUnit
  have htr := hp.2.2.1
  have hR2 := hp.2.2.2.1
  have hR := hp.2.2.2.2
  have hR_pos : 0 < rootTTOpSq γ0 T0 := by rw [hR2]; norm_num
  have hMtr : (γ0⁻¹ * T0).trace = 0 := by rw [← stressTrace_def, htr]
  have hMsq : (γ0⁻¹ * T0) * (γ0⁻¹ * T0) = (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [hR2] using traceless_mixed_sq hγ htr
  have hThat : traceReversed γ0 T0 = T0 := by
    rw [traceReversed_def, htr, zero_smul, sub_zero]
  have hA_expr : (1 - lam • (γ0⁻¹ * traceReversed γ0 T0)) =
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-lam) • (γ0⁻¹ * T0) := by
    rw [hThat]; ext i j; simp [smul_eq_mul]; ring
  have hA_det : (1 - lam • (γ0⁻¹ * traceReversed γ0 T0)).det = 1 - lam ^ 2 := by
    rw [hA_expr, fin2_mix_det hMtr hMsq]
    ring
  have hdet_pos : 0 < (1 - lam • (γ0⁻¹ * traceReversed γ0 T0)).det := by rw [hA_det]; linarith
  have hdata := ttbar_deformed_in_algebra hγ hR_pos hdet_pos
  have hTt0 : tracelessPart γ0 T0 = T0 := by
    rw [tracelessPart_def, htr, mul_zero, zero_smul, sub_zero]
  have hTM : T0 * (γ0⁻¹ * T0) = γ0 := by
    have hsq := traceless_sq_eq_rootTTOpSq_smul (T := T0) hγ
    rw [hTt0, hR2, one_smul] at hsq
    simpa [Matrix.mul_assoc] using hsq
  have hγL_eq : γL = (1 + lam ^ 2) • γ0 - (2 * lam) • T0 := by
    dsimp [γL]; rw [ttDeformedMetric_def, hThat]
    have hT2 : T0 * γ0⁻¹ * T0 = γ0 := by simpa [Matrix.mul_assoc] using hTM
    rw [hT2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hAinv_expr : (1 - lam • (γ0⁻¹ * traceReversed γ0 T0))⁻¹ =
      (1 - lam ^ 2)⁻¹ • ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + lam • (γ0⁻¹ * T0)) := by
    have hinv := fin2_mix_inv_formula hMtr hMsq (1 : ℝ) (-lam)
      (by rw [← hA_expr]; exact hdet_pos.ne')
    rw [← hA_expr] at hinv
    simpa [hA_det, neg_neg] using hinv.2
  have hTtL_eq : tracelessPart γL TL =
      ((1 + lam ^ 2) / (1 - lam ^ 2)) • T0 - (2 * lam / (1 - lam ^ 2)) • γ0 := by
    have hmul : tracelessPart γL TL =
        γL * ((1 - lam • (γ0⁻¹ * traceReversed γ0 T0)).det⁻¹ •
          (γ0⁻¹ * tracelessPart γ0 T0)) := by
      have h0 := congrArg (γL * ·) hdata.2.1
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdata.1, Matrix.one_mul] at h0
      exact h0
    rw [hmul, hA_det, hγL_eq, hTt0, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul]
    have hγM : γ0 * (γ0⁻¹ * T0) = T0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ0 hγ, Matrix.one_mul]
    rw [hγM, hTM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [(by linarith : 1 - lam ^ 2 ≠ 0)]
  have hRL_eq : rootTTOperator γL TL = 1 / (1 - lam ^ 2) := by
    rw [hdata.2.2.1, hR, hA_det]
  have htrL_eq : stressTrace γL TL = -(2 * lam) / (1 - lam ^ 2) := by
    rw [hdata.2.2.2, hAinv_expr, hThat, Matrix.smul_mul, add_mul, one_smul, one_mul,
      smul_mul_assoc, hMsq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hMtr, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hy_eq : stressTrace γL TL / rootTTOperator γL TL = -2 * lam := by
    rw [htrL_eq, hRL_eq]
    field_simp [(by linarith : 1 - lam ^ 2 ≠ 0)]
  exact ⟨hdet_pos, hγL_eq, hTtL_eq, hRL_eq, htrL_eq, hy_eq⟩

/-- Eqs. (1054)--(1074): demanding that `nonConformalAnsatz` (with $f_i(\mu, 0) = 1$) commutes
with $T\overline{T}$ on CFT seeds on the physical branch forces $f_1 = f_2 = f_3 = f_4 = 1$
and verifies the intermediate $(z, \bar{z})$ algebraic constraints (1054) and (1066) whenever
$\sinh\mu \neq 0$, $y \neq 0$, and $y^2 < 4$ ($\det(I - \lambda \gamma^{-1}\widehat{T}) > 0$). -/
theorem commutativity_forces_eq_one (f1 f2 f3 f4 : ℝ → ℝ → ℝ)
    (hcft1 : ∀ m, f1 m 0 = 1) (hcft2 : ∀ m, f2 m 0 = 1)
    (hcft3 : ∀ m, f3 m 0 = 1) (hcft4 : ∀ m, f4 m 0 = 1)
    {mu y : ℝ} (hmu : Real.sinh mu ≠ 0) (hy : y ≠ 0) (hy_lt : y ^ 2 < 4)
    (hcomm : ∀ γ T : Matrix (Fin 2) (Fin 2) ℝ, ∀ lam : ℝ,
      IsLorentzianMatrix2 γ → T.IsSymm → stressTrace γ T = 0 → 0 < rootTTOpSq γ T →
      0 < (1 - lam • (γ⁻¹ * traceReversed γ T)).det →
      ttDeformedMetric (nonConformalAnsatzMetric f1 f2 γ T mu)
          (nonConformalAnsatzStress f1 f2 f3 f4 γ T mu) lam =
        nonConformalAnsatzMetric f1 f2 (ttDeformedMetric γ T lam)
          (ttDeformedStress γ T lam) mu ∧
      ttDeformedStress (nonConformalAnsatzMetric f1 f2 γ T mu)
          (nonConformalAnsatzStress f1 f2 f3 f4 γ T mu) lam =
        nonConformalAnsatzStress f1 f2 f3 f4 (ttDeformedMetric γ T lam)
          (ttDeformedStress γ T lam) mu) :
    (f2 mu y =
        1 + (4 + y ^ 2) / (4 * y) * (Real.cosh mu / Real.sinh mu) * (1 - f1 mu y)) ∧
      f1 mu y = 1 ∧ f2 mu y = 1 ∧
      (f4 mu y =
        1 + (4 * y * (Real.cosh mu / Real.sinh mu)) / (4 + y ^ 2) * (1 - f3 mu y)) ∧
      f3 mu y = 1 ∧ f4 mu y = 1 := by
  let lam := -y / 2
  have hlam2 : lam ^ 2 < 1 := by dsimp [lam]; nlinarith
  have hp := cftWitness_props
  have hw := cftWitness_tt_eval lam hlam2
  have hγ0 : IsUnit cftWitnessMetric.det := hp.1.isUnit
  have htr0 : stressTrace cftWitnessMetric cftWitnessStress = 0 := hp.2.2.1
  have hR0 : 0 < rootTTOpSq cftWitnessMetric cftWitnessStress := by
    rw [hp.2.2.2.1]; norm_num
  have hAns_m : nonConformalAnsatzMetric f1 f2 cftWitnessMetric cftWitnessStress mu =
      rootTTDeformedMetric cftWitnessMetric cftWitnessStress mu := by
    rw [nonConformalAnsatzMetric_def, rootTTDeformedMetric_def, htr0, zero_div, hcft1, hcft2,
      one_mul, one_mul, tracelessPart_def, htr0, mul_zero, zero_smul, sub_zero]
  have hAns_s : nonConformalAnsatzStress f1 f2 f3 f4 cftWitnessMetric cftWitnessStress mu =
      rootTTDeformedStress cftWitnessMetric cftWitnessStress mu := by
    rw [nonConformalAnsatzStress_def, nonConformalAnsatzTraceless_def, hAns_m,
      rootTTDeformedStress_def, rootTTDeformedTraceless_def, htr0, zero_div, hcft3, hcft4,
      one_mul, one_mul, tracelessPart_def, htr0, mul_zero, zero_smul, sub_zero]
  have hc := hcomm cftWitnessMetric cftWitnessStress lam hp.1 hp.2.1 htr0 hR0 hw.1
  rw [hAns_m, hAns_s, ttbar_rootTT_commute_metric hγ0 hR0 hw.1 mu,
    ttbar_rootTT_commute_stress hγ0 hR0 hw.1 mu] at hc
  let γL := ttDeformedMetric cftWitnessMetric cftWitnessStress lam
  let TL := ttDeformedStress cftWitnessMetric cftWitnessStress lam
  have hyL : stressTrace γL TL / rootTTOperator γL TL = y := by
    have h := hw.2.2.2.2.2
    dsimp [lam] at h
    simpa [γL, TL] using h.trans (by ring)
  have hm_eq : rootTTDeformedMetric γL TL mu = nonConformalAnsatzMetric f1 f2 γL TL mu := hc.1
  have hs_eq : rootTTDeformedStress γL TL mu =
      nonConformalAnsatzStress f1 f2 f3 f4 γL TL mu := hc.2
  have hlam_ne : 1 - lam ^ 2 ≠ 0 := by linarith
  have h4y2_ne : (2 : ℝ) ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  have h4y2 : (4 : ℝ) - y ^ 2 ≠ 0 := by nlinarith
  have h4y2p : (4 : ℝ) + y ^ 2 ≠ 0 := by positivity
  have hγL_00 : γL 0 0 = -lam := by
    dsimp [γL]; rw [hw.2.1]; simp [cftWitnessMetric, cftWitnessStress]; ring
  have hγL_01 : γL 0 1 = (1 + lam ^ 2) / 2 := by
    dsimp [γL]; rw [hw.2.1]; simp [cftWitnessMetric, cftWitnessStress]; ring
  have hTtL_00 : tracelessPart γL TL 0 0 = (1 + lam ^ 2) / (2 * (1 - lam ^ 2)) := by
    dsimp [γL, TL]; rw [hw.2.2.1]; simp [cftWitnessMetric, cftWitnessStress]
    field_simp [hlam_ne]
  have hTtL_01 : tracelessPart γL TL 0 1 = -lam / (1 - lam ^ 2) := by
    dsimp [γL, TL]; rw [hw.2.2.1]; simp [cftWitnessMetric, cftWitnessStress]
    field_simp [hlam_ne]
  have hRL : rootTTOperator γL TL = 1 / (1 - lam ^ 2) := hw.2.2.2.1
  have hch_pos : 0 < Real.cosh mu := Real.cosh_pos mu
  have hm01 := congrFun (congrFun hm_eq 0) 1
  rw [rootTTDeformedMetric_def, nonConformalAnsatzMetric_def, hyL] at hm01
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hγL_01, hTtL_01, hRL] at hm01
  have heq1054 : f2 mu y =
      1 + (4 + y ^ 2) / (4 * y) * (Real.cosh mu / Real.sinh mu) * (1 - f1 mu y) := by
    dsimp [lam] at hm01
    field_simp [hlam_ne, h4y2_ne, hmu, hy] at hm01 ⊢
    linarith
  have hm00 := congrFun (congrFun hm_eq 0) 0
  rw [rootTTDeformedMetric_def, nonConformalAnsatzMetric_def, hyL] at hm00
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hγL_00, hTtL_00, hRL] at hm00
  have hf1_eq : f1 mu y = 1 := by
    dsimp [lam] at hm00
    rw [heq1054] at hm00
    field_simp [hlam_ne, h4y2_ne, hmu, hy, hch_pos.ne'] at hm00
    have hmul0 : Real.cosh mu * (y ^ 2 - 4) ^ 2 * (1 - f1 mu y) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hfac | h1f
    · rcases mul_eq_zero.mp hfac with hc0 | h40
      · exact absurd hc0 hch_pos.ne'
      · have h0 : y ^ 2 - 4 = 0 := mul_self_eq_zero.mp (by rw [← pow_two]; exact h40)
        exact absurd (by linarith : (4 : ℝ) - y ^ 2 = 0) h4y2
    · linarith
  have hf2_eq : f2 mu y = 1 := by
    rw [heq1054, hf1_eq, sub_self, mul_zero, add_zero]
  have htr_eq : rootTTDeformedTraceless γL TL mu =
      nonConformalAnsatzTraceless f3 f4 γL TL mu := by
    have h0 := hs_eq
    rw [rootTTDeformedStress_def, nonConformalAnsatzStress_def, ← hm_eq] at h0
    exact add_right_cancel h0
  have hs01 := congrFun (congrFun htr_eq 0) 1
  rw [rootTTDeformedTraceless_def, nonConformalAnsatzTraceless_def, hyL] at hs01
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hγL_01, hTtL_01, hRL] at hs01
  have heq1066 : f4 mu y =
      1 + (4 * y * (Real.cosh mu / Real.sinh mu)) / (4 + y ^ 2) * (1 - f3 mu y) := by
    dsimp [lam] at hs01
    field_simp [hlam_ne, h4y2_ne, hmu, h4y2p] at hs01 ⊢
    linarith
  have hs00 := congrFun (congrFun htr_eq 0) 0
  rw [rootTTDeformedTraceless_def, nonConformalAnsatzTraceless_def, hyL] at hs00
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hγL_00, hTtL_00, hRL] at hs00
  have hf3_eq : f3 mu y = 1 := by
    dsimp [lam] at hs00
    rw [heq1066] at hs00
    field_simp [hlam_ne, h4y2_ne, hmu, h4y2p, hch_pos.ne'] at hs00
    have hmul0 : Real.cosh mu * (y ^ 2 - 4) ^ 2 * (1 - f3 mu y) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hfac | h3f
    · rcases mul_eq_zero.mp hfac with hc0 | h40
      · exact absurd hc0 hch_pos.ne'
      · have h0 : y ^ 2 - 4 = 0 := mul_self_eq_zero.mp (by rw [← pow_two]; exact h40)
        exact absurd (by linarith : (4 : ℝ) - y ^ 2 = 0) h4y2
    · linarith
  have hf4_eq : f4 mu y = 1 := by
    rw [heq1066, hf3_eq, sub_self, mul_zero, add_zero]
  exact ⟨heq1054, hf1_eq, hf2_eq, heq1066, hf3_eq, hf4_eq⟩

end

end Papers.arxiv_2304_08723
