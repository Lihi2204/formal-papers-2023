module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BudanFourier
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import Papers.arxiv_2304_08251.Equilibria
public import Papers.arxiv_2304_08251.StabilityDFE

import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Asymptotic Stability of the Endemic Equilibrium $E_1$ When $R_0 > 1$

This module formalizes Section 5.2 (Lemma 1 `\label{theo 11}` and Theorem 5 `\label{theo 5}`),
the counterexample and quartic Routh–Hurwitz resolution documented in
`README.md#formalization-notes` §2, and the
Table 2 numerical stability verification of `arXiv:2304.08251v1` (*Stability analysis and optimal
control of an HIV/AIDS epidemic model* by Nouar Chorfi, Salem Abdelmalek, and Samir Bendoukha):

* Lemma 1 (`descartes_rule_of_signs`, `descartes_unique_pos_root_of_signVariations_eq_one`):
  Descartes' rule of signs over `ℝ[X]` and its unique-positive-root specialization when the
  coefficient sequence has exactly one sign variation.
* Instability of the disease-free equilibrium $E_0$ when $R_0 > 1$
  (`dfeCharCoeffA3_neg_of_R0_gt_one`, `exists_pos_eigenvalue_jacobianDFE_of_R0_gt_one`,
  `not_isHurwitzStable_reducedJacobianDFE_of_R0_gt_one`,
  `not_isHurwitzStable_jacobianDFE_of_R0_gt_one`).
* The $4 \times 4$ Jacobian matrix $J(E_1)$ at the endemic equilibrium $E_1 = (S^*, I_1^*, I_2^*,
  A^*)$, its Fréchet derivative realization `jacobianEndemicCLM` for `hivVectorField`, the quartic
  characteristic polynomial $\lambda^4 + p_1 \lambda^3 + p_2 \lambda^2 + p_3 \lambda + p_4$
  (equations (2.30)–(2.34)), the endemic equilibrium balance identity (equation (2.35)), and the
  coefficient positivity bounds (equations (2.36)–(2.38)).
* Explicit counterexample (`endemic_charpoly_not_four_real_roots_counterexample`) showing that for
  a valid positive parameter tuple with $0 < \beta_3 < \beta_2 < \beta_1$ and $R_0 = 3 > 1$, the
  characteristic polynomial of $J(E_1)$ has non-real complex conjugate roots and does not factor
  into four real linear factors.
* Complete proof of Theorem 5 via the quartic Routh–Hurwitz criterion
  (`endemic_routhHurwitz_of_R0_gt_one`, `isHurwitzStable_jacobianEndemic_of_R0_gt_one`,
  `endemic_exists_ball_localExpDecay_of_R0_gt_one`,
  `endemic_locallyAsymptoticallyStable_of_R0_gt_one`).
* Table 2 (`table2_endemic_locallyAsymptoticallyStable_u1_09`,
  `table2_endemic_locallyAsymptoticallyStable_u1_0`): analytical verification of $R_0 > 1$ and
  local asymptotic stability of $E_1$ for $u_1 = 0.9$ and $u_1 = 0$.
-/

public section

open Filter Matrix MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2304_08251

/-! ### 1. Lemma 1: Descartes' Rule of Signs -/

/-- **Lemma 1 (`\label{theo 11}`, Descartes' Rule of Signs)**: For any real polynomial
$p \in \mathbb{R}[X]$, the number of positive real roots of $p$ (counted with multiplicity) differs
from the number of coefficient sign variations `p.signVariations` by a nonnegative even integer
(`Corr_paper_ODE.tex:534-549`). -/
theorem descartes_rule_of_signs (p : ℝ[X]) :
    ∃ ν : ℕ, Even ν ∧ p.roots.countP (0 < ·) + ν = p.signVariations :=
  Polynomial.descartes_rule_of_signs_of_isRealClosed p

/-- Note in Lemma 1: if a real polynomial $p$ has exactly one coefficient sign
variation (`p.signVariations = 1`), then $p$ has a unique positive real root (counted with
multiplicity) (`Corr_paper_ODE.tex:547-548`). -/
theorem descartes_unique_pos_root_of_signVariations_eq_one {p : ℝ[X]}
    (hp : p.signVariations = 1) :
    p.roots.countP (0 < ·) = 1 ∧ ∃ r > (0 : ℝ), p.IsRoot r := by
  obtain ⟨ν, ⟨k, rfl⟩, hEq⟩ := descartes_rule_of_signs p
  rw [hp] at hEq
  have hcount : p.roots.countP (0 < ·) = 1 := by omega
  have hpos : 0 < p.roots.countP (0 < ·) := by omega
  obtain ⟨r, hr_mem, hr_pos⟩ := Multiset.countP_pos.mp hpos
  exact ⟨hcount, r, hr_pos, isRoot_of_mem_roots hr_mem⟩

/-! ### 2. Theorem 5 Part 1: Instability of $E_0$ When $R_0 > 1$ -/

/-- When $R_0 > 1$, the constant coefficient $a_3$ of the reduced DFE characteristic polynomial
(2.21) is strictly negative (`Corr_paper_ODE.tex:478-479, 561-562`). -/
theorem dfeCharCoeffA3_neg_of_R0_gt_one {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 0 := by
  rw [dfeCharCoeffA3_def]
  have hprod : 0 < (θ + δ + μ) * (δ + μ + π) * (α + μ) := by positivity
  have hsub : 1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 0 := by linarith
  exact mul_neg_of_pos_of_neg hprod hsub

/-- When $R_0 > 1$, the reduced $3 \times 3$ Jacobian $J_{\mathrm{red}}(E_0)$ at the disease-free
equilibrium has a strictly positive real eigenvalue (`Corr_paper_ODE.tex:561-562`). -/
theorem exists_pos_eigenvalue_reducedJacobianDFE_of_R0_gt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ∃ r > (0 : ℝ), (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly.eval r = 0 := by
  have hB : θ + δ + μ ≠ 0 := by positivity
  have hC : δ + μ + π ≠ 0 := by positivity
  have hE : α + μ ≠ 0 := by positivity
  let a₁ := dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁
  let a₂ := dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let a₃ := dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let P := (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly
  have hP : P = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ :=
    reducedJacobianDFE_charpoly_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hB hC hE
  have ha₃ : a₃ < 0 := dfeCharCoeffA3_neg_of_R0_gt_one hθ hπ hδ hα hμ hR₀
  have hP0 : P.eval 0 = a₃ := by simp [hP]
  set M : ℝ := 1 + |a₁| + |a₂| + |a₃|
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ |a₁| + |a₂| + |a₃| := by positivity
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hPM : 0 < P.eval M := by
    have heval : P.eval M = M ^ 3 + a₁ * M ^ 2 + a₂ * M + a₃ := by simp [hP]
    have h1 : -(|a₁| * M ^ 2) ≤ a₁ * M ^ 2 := by
      have := neg_abs_le a₁; nlinarith [sq_nonneg M]
    have h2 : -(|a₂| * M ^ 2) ≤ a₂ * M := by
      have hM2 : M ≤ M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hM2 (abs_nonneg a₂)
      have := neg_abs_le a₂
      nlinarith
    have h3 : -(|a₃| * M ^ 2) ≤ a₃ := by
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hM2 (abs_nonneg a₃)
      have := neg_abs_le a₃
      nlinarith
    rw [heval]
    have hsum : M ^ 3 - |a₁| * M ^ 2 - |a₂| * M ^ 2 - |a₃| * M ^ 2 = M ^ 2 := by
      dsimp [M]; ring
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Icc (P.eval 0) (P.eval M) := ⟨by linarith [hP0], hPM.le⟩
  obtain ⟨r, hrIcc, hr_root⟩ := intermediate_value_Icc hM_pos.le P.continuous.continuousOn h0_mem
  have hr_ne : r ≠ 0 := by
    intro hr0; dsimp only at hr_root; rw [hr0, hP0] at hr_root; linarith
  exact ⟨r, lt_of_le_of_ne hrIcc.1 hr_ne.symm, hr_root⟩

/-- When $R_0 > 1$, the full $4 \times 4$ Jacobian $J(E_0)$ at the disease-free equilibrium has a
strictly positive real eigenvalue (`Corr_paper_ODE.tex:555-562`). -/
theorem exists_pos_eigenvalue_jacobianDFE_of_R0_gt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ∃ r > (0 : ℝ), (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly.eval r = 0 := by
  obtain ⟨r, hr_pos, hr_eval⟩ :=
    exists_pos_eigenvalue_reducedJacobianDFE_of_R0_gt_one hθ hπ hδ hα hμ hR₀
  refine ⟨r, hr_pos, ?_⟩
  rw [jacobianDFE_charpoly_eq, eval_mul, hr_eval, mul_zero]

/-- **Theorem 5 Part 1 (reduced DFE Jacobian)**: When $R_0 > 1$, the reduced DFE Jacobian
$J_{\mathrm{red}}(E_0)$ is not Hurwitz stable (`Corr_paper_ODE.tex:555-562`). -/
theorem not_isHurwitzStable_reducedJacobianDFE_of_R0_gt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ¬ (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro hstab
  obtain ⟨r, hr_pos, hr_eval⟩ :=
    exists_pos_eigenvalue_reducedJacobianDFE_of_R0_gt_one hθ hπ hδ hα hμ hR₀
  have haeval :
      aeval (r : ℂ) (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly = 0 := by
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval, hr_eval, map_zero]
  have hre := hstab (r : ℂ) haeval
  simp only [Complex.ofReal_re] at hre
  linarith

/-- **Theorem 5 Part 1 (full DFE Jacobian)**: When $R_0 > 1$, the full DFE Jacobian $J(E_0)$ is
not Hurwitz stable (`Corr_paper_ODE.tex:555-562`). -/
theorem not_isHurwitzStable_jacobianDFE_of_R0_gt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ¬ (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro hstab
  obtain ⟨r, hr_pos, hr_eval⟩ :=
    exists_pos_eigenvalue_jacobianDFE_of_R0_gt_one hθ hπ hδ hα hμ hR₀
  have haeval :
      aeval (r : ℂ) (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly = 0 := by
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval, hr_eval, map_zero]
  have hre := hstab (r : ℂ) haeval
  simp only [Complex.ofReal_re] at hre
  linarith

/-! ### 3. Endemic Jacobian $J(E_1)$ and Characteristic Polynomial (Equations (2.30)–(2.38)) -/

/-- Endemic Jacobian entry $G = \beta_m^* (1 - 1 / R_0) = \beta_m^* (N^* - S^*) / N^*$
(`Corr_paper_ODE.tex:583`). -/
noncomputable def endemicJacG (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ *
    (1 - 1 / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)

theorem endemicJacG_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ *
        (1 - 1 / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

@[simp]
theorem endemicJacG_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ *
        (1 - 1 / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

/-- Endemic Jacobian entry $J_1 = \beta_m^* / R_0 = \beta_m^* S^* / N^*$
(`Corr_paper_ODE.tex:586-587`). -/
noncomputable def endemicJacJ1 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ /
    basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁

theorem endemicJacJ1_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ /
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

@[simp]
theorem endemicJacJ1_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ /
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- Endemic Jacobian entry $F_1 = (1 - u_1) \beta_1 c_1 / R_0 = (1 - u_1) \beta_1 c_1 S^* / N^*$
(`Corr_paper_ODE.tex:585`). -/
noncomputable def endemicJacF1 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₁ * c₁ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁

theorem endemicJacF1_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₁ * c₁ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

@[simp]
theorem endemicJacF1_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₁ * c₁ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- Endemic Jacobian entry $F_2 = (1 - u_1) \beta_2 c_2 / R_0 = (1 - u_1) \beta_2 c_2 S^* / N^*$
(`Corr_paper_ODE.tex:589`). -/
noncomputable def endemicJacF2 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₂ * c₂ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁

theorem endemicJacF2_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₂ * c₂ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

@[simp]
theorem endemicJacF2_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₂ * c₂ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- Endemic Jacobian entry $F_3 = (1 - u_1) \beta_3 c_3 / R_0 = (1 - u_1) \beta_3 c_3 S^* / N^*$
(`Corr_paper_ODE.tex:590`). -/
noncomputable def endemicJacF3 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (1 - u₁) * β₃ * c₃ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁

theorem endemicJacF3_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₃ * c₃ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

@[simp]
theorem endemicJacF3_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (1 - u₁) * β₃ * c₃ / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- At the endemic equilibrium $E_1 = (S^*, I_1^*, I_2^*, A^*)$, the total population satisfies
$N^* = R_0 S^*$. -/
theorem totalPop_endemicEq_eq_mul_basicReprodNumber
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    totalPop (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) =
      endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ 0 *
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  have hlin := endemicCoeffB1_mul_endemicBetaM_add_endemicCoeffB0
    (β₁ := β₁) (β₂ := β₂) (β₃ := β₃) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (u₁ := u₁)
    hθ hπ hδ hα hμ
  rw [endemicCoeffB0_def] at hlin
  have hβm_pos : 0 < endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  rw [endemicEq_def]
  set βm := endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have hB : θ + δ + μ ≠ 0 := by positivity
  have hC : δ + μ + π ≠ 0 := by positivity
  have hE : α + μ ≠ 0 := by positivity
  have hβμ : βm + μ ≠ 0 := by linarith
  have hB1_eq : endemicCoeffB1 θ π δ α μ * βm + (α + μ) * (π + δ + μ) * (δ + θ + μ) =
      (α + μ) * (π + δ + μ) * (δ + θ + μ) *
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by linarith
  have htot :
      totalPop (endemicStateOfBeta Q₀ θ π δ α μ βm) =
        Q₀ * (endemicCoeffB1 θ π δ α μ * βm + (α + μ) * (π + δ + μ) * (δ + θ + μ)) /
          ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by
    simp only [totalPop_apply, endemicStateOfBeta_apply_zero,
      endemicStateOfBeta_apply_one, endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three,
      endemicCoeffB1_def]
    field_simp [hB, hC, hE, hβμ]
    ring
  rw [htot, hB1_eq, endemicStateOfBeta_apply_zero]
  field_simp [hB, hC, hE, hβμ]
  ring

/-- At the endemic equilibrium $E_1$, the susceptible fraction $S^* / N^*$ equals $1 / R_0$, so
the definitions of $G, J_1, F_1, F_2, F_3$ coincide with the state-ratio formulas in
`Corr_paper_ODE.tex:581-593`. -/
theorem endemicJac_entries_eq_state_ratios
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    let E₁ := endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let N := totalPop E₁
    E₁ 0 / N = 1 / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ∧
      endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
        (N - E₁ 0) * ((1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ E₁) / N ^ 2 ∧
      endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
        ((1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ E₁) / N ^ 2 * E₁ 0 ∧
      endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ = (1 - u₁) * β₁ * c₁ / N * E₁ 0 ∧
      endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ = (1 - u₁) * β₂ * c₂ / N * E₁ 0 ∧
      endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ = (1 - u₁) * β₃ * c₃ / N * E₁ 0 := by
  intro E₁ N
  let βm := endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have hβm : 0 < βm := (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  have hS_pos : 0 < E₁ 0 := by
    simp only [E₁, endemicEq_def, endemicStateOfBeta_apply_zero]
    positivity
  have hR0_pos : 0 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by linarith
  have hN_eq : N = E₁ 0 * basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    totalPop_endemicEq_eq_mul_basicReprodNumber hθ hπ hδ hα hμ hR0
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have hratio : E₁ 0 / N = 1 / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
    rw [hN_eq]; field_simp [hS_pos.ne']
  have hforce : (1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ E₁ = βm * N := by
    have hinf := infectionForce_endemicEq hQ₀ hθ hπ hδ hα hμ hR0
    change infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ E₁ = βm at hinf
    rw [infectionForce_apply, ← weightedInfectious_apply, div_eq_iff hN_pos.ne'] at hinf
    exact hinf
  refine ⟨hratio, ?_, ?_, ?_, ?_, ?_⟩
  · rw [endemicJacG_def, hforce, ← hratio]
    field_simp [hN_pos.ne']
    ring
  · rw [endemicJacJ1_def, hforce, hN_eq]
    field_simp [hS_pos.ne', hR0_pos.ne']
    ring
  · rw [endemicJacF1_def, hN_eq]
    field_simp [hS_pos.ne', hR0_pos.ne']
  · rw [endemicJacF2_def, hN_eq]
    field_simp [hS_pos.ne', hR0_pos.ne']
  · rw [endemicJacF3_def, hN_eq]
    field_simp [hS_pos.ne', hR0_pos.ne']

/-- Full $4 \times 4$ Jacobian matrix $J(E_1)$ of the HIV/AIDS system (2.02) evaluated at the
endemic equilibrium $E_1$ (`Corr_paper_ODE.tex:565-578`). -/
noncomputable def jacobianEndemic (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let B := θ + δ + μ
  let C := δ + μ + π
  let D := δ + π
  let E := α + μ
  let G := endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let J₁ := endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  Matrix.of ![![-G - μ, -F₁ + J₁, -F₂ + J₁, -F₃ + J₁],
              ![G, F₁ - J₁ - B, F₂ - J₁, F₃ - J₁],
              ![0, θ, -C, 0],
              ![0, δ, D, -E]]

theorem jacobianEndemic_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      Matrix.of
        ![![-endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ - μ,
            -endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
              endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁,
            -endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
              endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁,
            -endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
              endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁],
          ![endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁,
            endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
              endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ - (θ + δ + μ),
            endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
              endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁,
            endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
              endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁],
          ![0, θ, -(δ + μ + π), 0],
          ![0, δ, δ + π, -(α + μ)]] := by rfl

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 4)` induced by `jacobianEndemic`. -/
noncomputable def jacobianEndemicCLM (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    ((LinearMap.toContinuousLinearMap
      (jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).mulVecLin).comp
        ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ)))

theorem jacobianEndemicCLM_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    jacobianEndemicCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        ((LinearMap.toContinuousLinearMap
          (jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).mulVecLin).comp
            ((EuclideanSpace.equiv (Fin 4) ℝ) :
              EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))) := by rfl

private noncomputable def coordCLM (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))

private lemma coordCLM_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordCLM i x = x i := rfl

private lemma hasFDerivAt_coord (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma hasFDerivAt_totalPop (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt totalPop (coordCLM 0 + coordCLM 1 + coordCLM 2 + coordCLM 3) x := by
  have h : totalPop = fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 + y 1 + y 2 + y 3 := by
    ext y; exact totalPop_def y
  rw [h]
  exact (((hasFDerivAt_coord 0 x).add (hasFDerivAt_coord 1 x)).add
    (hasFDerivAt_coord 2 x)).add (hasFDerivAt_coord 3 x)

private lemma hasFDerivAt_infectionForce_mul_endemicEq
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0)
      (endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ • coordCLM 0 +
        (endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) • coordCLM 1 +
        (endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) • coordCLM 2 +
        (endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) • coordCLM 3)
      (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
  let x₁ := endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let βm := endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let R₀ := basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have hβm : 0 < βm := (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  have hR0_pos : 0 < R₀ := by linarith
  have hS_pos : 0 < x₁ 0 := by
    simp only [x₁, endemicEq_def, endemicStateOfBeta_apply_zero]; positivity
  have hN_eq : totalPop x₁ = x₁ 0 * R₀ :=
    totalPop_endemicEq_eq_mul_basicReprodNumber hθ hπ hδ hα hμ hR0
  have hN₁ : totalPop x₁ ≠ 0 := by rw [hN_eq]; positivity
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    ((1 - u₁) * β₁ * c₁) • coordCLM 1 + ((1 - u₁) * β₂ * c₂) • coordCLM 2 +
      ((1 - u₁) * β₃ * c₃) • coordCLM 3
  have hL : HasFDerivAt L L x₁ := L.hasFDerivAt
  have hLx₁ : L x₁ = βm * totalPop x₁ := by
    have hinf := infectionForce_endemicEq hQ₀ hθ hπ hδ hα hμ hR0
    have hL_eq : L x₁ = (1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x₁ := by
      simp [L, coordCLM_apply]; ring
    rw [hL_eq]
    change infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x₁ = βm at hinf
    rw [infectionForce_apply, ← weightedInfectious_apply, div_eq_iff hN₁] at hinf
    exact hinf
  have hinv := (hasDerivAt_inv hN₁).comp_hasFDerivAt x₁ (hasFDerivAt_totalPop x₁)
  have hdiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 * (totalPop x)⁻¹)
      (x₁ 0 • (-(totalPop x₁ ^ 2)⁻¹ • (coordCLM 0 + coordCLM 1 + coordCLM 2 + coordCLM 3)) +
        (totalPop x₁)⁻¹ • coordCLM 0) x₁ :=
    (hasFDerivAt_coord 0 x₁).mul hinv
  have hmul := hL.mul hdiv
  have heq_fn :
      ((L : EuclideanSpace ℝ (Fin 4) → ℝ) * fun x ↦ x 0 * (totalPop x)⁻¹) =
        fun x : EuclideanSpace ℝ (Fin 4) ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 := by
    ext x
    simp [L, coordCLM_apply, div_eq_mul_inv]
    ring
  rw [heq_fn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, hLx₁, hN_eq, L, coordCLM_apply, smul_eq_mul,
    endemicJacG_def, endemicJacJ1_def, endemicJacF1_def, endemicJacF2_def, endemicJacF3_def]
  change (βm * (x₁ 0 * R₀)) *
      (x₁ 0 * (-((x₁ 0 * R₀) ^ 2)⁻¹ * (v 0 + v 1 + v 2 + v 3)) + (x₁ 0 * R₀)⁻¹ * v 0) +
    x₁ 0 * (x₁ 0 * R₀)⁻¹ *
      ((1 - u₁) * β₁ * c₁ * v 1 + (1 - u₁) * β₂ * c₂ * v 2 + (1 - u₁) * β₃ * c₃ * v 3) =
    βm * (1 - 1 / R₀) * v 0 + ((1 - u₁) * β₁ * c₁ / R₀ - βm / R₀) * v 1 +
      ((1 - u₁) * β₂ * c₂ / R₀ - βm / R₀) * v 2 +
      ((1 - u₁) * β₃ * c₃ / R₀ - βm / R₀) * v 3
  field_simp [hS_pos.ne', hR0_pos.ne']
  ring

private lemma hivState_decomp (S I₁ I₂ A : ℝ) :
    hivState S I₁ I₂ A =
      S • hivState 1 0 0 0 + I₁ • hivState 0 1 0 0 +
        I₂ • hivState 0 0 1 0 + A • hivState 0 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- The matrix `jacobianEndemic` (via `jacobianEndemicCLM`) is the exact Fréchet derivative of
`hivVectorField` at the endemic equilibrium $E_1$ (`Corr_paper_ODE.tex:563-593`). -/
theorem hasFDerivAt_hivVectorField_endemicEq
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    HasFDerivAt (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)
      (jacobianEndemicCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)
      (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
  let x₁ := endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let dI : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ • coordCLM 0 +
      (endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
        endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) • coordCLM 1 +
      (endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
        endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) • coordCLM 2 +
      (endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
        endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) • coordCLM 3
  have hinf : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0)
      dI x₁ :=
    hasFDerivAt_infectionForce_mul_endemicEq hQ₀ hθ hπ hδ hα hμ hR0
  have h0 := (((hasFDerivAt_const Q₀ x₁).sub hinf).sub
    ((hasFDerivAt_coord 0 x₁).const_mul μ)).smul_const (hivState 1 0 0 0)
  have h1 := (hinf.sub ((hasFDerivAt_coord 1 x₁).const_mul (θ + μ + δ))).smul_const
    (hivState 0 1 0 0)
  have h2 := (((hasFDerivAt_coord 1 x₁).const_mul θ).sub
    ((hasFDerivAt_coord 2 x₁).const_mul (δ + μ + π))).smul_const (hivState 0 0 1 0)
  have h3 := (((((hasFDerivAt_coord 1 x₁).const_mul δ).add
    ((hasFDerivAt_coord 2 x₁).const_mul δ)).add
    ((hasFDerivAt_coord 2 x₁).const_mul π)).sub
    ((hasFDerivAt_coord 3 x₁).const_mul (α + μ))).smul_const (hivState 0 0 0 1)
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - μ * y 0) • hivState 1 0 0 0 +
          (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - (θ + μ + δ) * y 1) • hivState 0 1 0 0 +
          (θ * y 1 - (δ + μ + π) * y 2) • hivState 0 0 1 0 +
          (δ * y 1 + δ * y 2 + π * y 2 - (α + μ) * y 3) • hivState 0 0 0 1)
      ((0 - dI - μ • coordCLM 0).smulRight (hivState 1 0 0 0) +
        (dI - (θ + μ + δ) • coordCLM 1).smulRight (hivState 0 1 0 0) +
        (θ • coordCLM 1 - (δ + μ + π) • coordCLM 2).smulRight (hivState 0 0 1 0) +
        (δ • coordCLM 1 + δ • coordCLM 2 + π • coordCLM 2 -
          (α + μ) • coordCLM 3).smulRight (hivState 0 0 0 1)) x₁ :=
    ((h0.add h1).add h2).add h3
  have hfn :
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - μ * y 0) • hivState 1 0 0 0 +
          (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - (θ + μ + δ) * y 1) • hivState 0 1 0 0 +
          (θ * y 1 - (δ + μ + π) * y 2) • hivState 0 0 1 0 +
          (δ * y 1 + δ * y 2 + π * y 2 - (α + μ) * y 3) • hivState 0 0 0 1) =
      hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    funext fun y ↦ (hivState_decomp _ _ _ _).symm.trans
      (hivVectorField_def Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ y).symm
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [dI, jacobianEndemicCLM_def, jacobianEndemic_def, dotProduct,
      Fin.sum_univ_four, coordCLM_apply] <;>
    ring

/-- Cubic coefficient $p_1 = B + C + G + \mu + E - F_1 + J_1$ of the endemic characteristic
polynomial (equation (2.31), `Corr_paper_ODE.tex:601-603`). -/
noncomputable def endemicCharCoeffP1 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  let B := θ + δ + μ
  let C := δ + μ + π
  let E := α + μ
  let G := endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let J₁ := endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  B + C + G + μ + E - F₁ + J₁

theorem endemicCharCoeffP1_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicCharCoeffP1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (θ + δ + μ) + (δ + μ + π) + endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ + μ + (α + μ) -
        endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
        endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- Quadratic coefficient $p_2$ of the endemic characteristic polynomial
(equation (2.32), `Corr_paper_ODE.tex:604-609`). -/
noncomputable def endemicCharCoeffP2 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  let B := θ + δ + μ
  let C := δ + μ + π
  let E := α + μ
  let G := endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let J₁ := endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  μ * (B - F₁) + C * μ + C * E + μ * E + (B * C - C * F₁ - θ * F₂) +
    (B * E - δ * F₃ - E * F₁) + (C + B + E) * (J₁ + G)

theorem endemicCharCoeffP2_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicCharCoeffP2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      μ * ((θ + δ + μ) - endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        (δ + μ + π) * μ + (δ + μ + π) * (α + μ) + μ * (α + μ) +
        ((θ + δ + μ) * (δ + μ + π) -
          (δ + μ + π) * endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          θ * endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        ((θ + δ + μ) * (α + μ) -
          δ * endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          (α + μ) * endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        ((δ + μ + π) + (θ + δ + μ) + (α + μ)) *
          (endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
            endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

/-- Linear coefficient $p_3$ of the endemic characteristic polynomial
(equation (2.33), `Corr_paper_ODE.tex:610-618`). -/
noncomputable def endemicCharCoeffP3 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  let B := θ + δ + μ
  let C := δ + μ + π
  let D := δ + π
  let E := α + μ
  let G := endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let J₁ := endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  μ * (B * C - C * F₁ - θ * F₂) + C * μ * E +
    (C * E + μ * (B + C + α) + C * δ + θ * D + θ * E) * J₁ +
    (B * C * E - C * E * F₁ - θ * D * F₃ - θ * E * F₂ - C * δ * F₃) +
    μ * (B * E - δ * F₃ - E * F₁) + (B * C + B * E + C * E) * G

theorem endemicCharCoeffP3_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicCharCoeffP3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      μ * ((θ + δ + μ) * (δ + μ + π) -
          (δ + μ + π) * endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          θ * endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        (δ + μ + π) * μ * (α + μ) +
        ((δ + μ + π) * (α + μ) + μ * ((θ + δ + μ) + (δ + μ + π) + α) +
          (δ + μ + π) * δ + θ * (δ + π) + θ * (α + μ)) *
          endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
        ((θ + δ + μ) * (δ + μ + π) * (α + μ) -
          (δ + μ + π) * (α + μ) * endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          θ * (δ + π) * endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          θ * (α + μ) * endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          (δ + μ + π) * δ * endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        μ * ((θ + δ + μ) * (α + μ) -
          δ * endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          (α + μ) * endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        ((θ + δ + μ) * (δ + μ + π) + (θ + δ + μ) * (α + μ) +
          (δ + μ + π) * (α + μ)) *
          endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- Constant coefficient $p_4$ of the endemic characteristic polynomial
(equation (2.34), `Corr_paper_ODE.tex:620-624`). -/
noncomputable def endemicCharCoeffP4 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  let B := θ + δ + μ
  let C := δ + μ + π
  let D := δ + π
  let E := α + μ
  let G := endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let J₁ := endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  B * C * G * E +
    (B * C * μ * E - C * μ * E * F₁ - θ * μ * D * F₃ - θ * μ * E * F₂ - C * μ * δ * F₃) +
    (C * μ * δ + C * μ * E + θ * μ * D + θ * μ * E) * J₁

theorem endemicCharCoeffP4_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    endemicCharCoeffP4 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (θ + δ + μ) * (δ + μ + π) *
          endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ * (α + μ) +
        ((θ + δ + μ) * (δ + μ + π) * μ * (α + μ) -
          (δ + μ + π) * μ * (α + μ) * endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          θ * μ * (δ + π) * endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          θ * μ * (α + μ) * endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
          (δ + μ + π) * μ * δ * endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) +
        ((δ + μ + π) * μ * δ + (δ + μ + π) * μ * (α + μ) +
          θ * μ * (δ + π) + θ * μ * (α + μ)) *
          endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by rfl

/-- Quartic characteristic polynomial of the endemic Jacobian $J(E_1)$
(equations (2.30)–(2.34), `Corr_paper_ODE.tex:594-624`). -/
theorem jacobianEndemic_charpoly_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    (jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly =
      X ^ 4 + C (endemicCharCoeffP1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) * X ^ 3 +
        C (endemicCharCoeffP2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) * X ^ 2 +
        C (endemicCharCoeffP3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) * X +
        C (endemicCharCoeffP4 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
  let M := jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have h1 : -M.trace = endemicCharCoeffP1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
    rw [Matrix.trace_fin_four]
    simp only [M, jacobianEndemic_def, endemicCharCoeffP1_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  have h2 : M.principalMinorSum 2 = endemicCharCoeffP2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
    rw [Matrix.principalMinorSum_two_fin_four]
    simp only [M, jacobianEndemic_def, endemicCharCoeffP2_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  have h3 : -M.principalMinorSum 3 = endemicCharCoeffP3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
    rw [Matrix.principalMinorSum_three_fin_four]
    simp only [M, jacobianEndemic_def, endemicCharCoeffP3_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  have h4 : M.det = endemicCharCoeffP4 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
    rw [Matrix.det_fin_four_quartic_routh_hurwitz]
    simp only [M, jacobianEndemic_def, endemicCharCoeffP4_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  rw [Matrix.charpoly_fin_four, ← h1, ← h2, ← h3, ← h4, map_neg, map_neg]
  ring

/-- Endemic equilibrium balance identity
$C E F_1 + E \theta F_2 + \delta C F_3 + \theta D F_3 = B C E$
(equation (2.35), `Corr_paper_ODE.tex:650-652`). -/
theorem endemic_balance_eq_BCE {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0)
    (hR0 : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ≠ 0) :
    let B := θ + δ + μ
    let C := δ + μ + π
    let D := δ + π
    let E := α + μ
    let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    C * E * F₁ + E * θ * F₂ + δ * C * F₃ + θ * D * F₃ = B * C * E := by
  intro B C D E F₁ F₂ F₃
  dsimp only [B, C, D, E, F₁, F₂, F₃]
  rw [endemicJacF1_def, endemicJacF2_def, endemicJacF3_def]
  have hR0_def := basicReprodNumber_def β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  rw [reprodZeta1_def, reprodZeta2_def, reprodZeta3_def, reprodZeta4_def] at hR0_def
  field_simp [hR0]
  rw [hR0_def]
  field_simp [hB, hC, hE]
  ring

/-- Strict inequality $F_1 < B$, $C F_1 + \theta F_2 < B C$, and $E F_1 + \delta F_3 < B E$
at the endemic equilibrium (equations (2.36)–(2.38), `Corr_paper_ODE.tex:653-663`). -/
theorem endemic_bounds_lt_of_pos {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hθ : 0 < θ) (hπ : 0 ≤ π) (hδ : 0 < δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ < 1)
    (hR0 : 0 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    let B := θ + δ + μ
    let C := δ + μ + π
    let E := α + μ
    let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    F₁ < B ∧ C * F₁ + θ * F₂ < B * C ∧ E * F₁ + δ * F₃ < B * E := by
  intro B C E F₁ F₂ F₃
  let D := δ + π
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have h1u : 0 < 1 - u₁ := sub_pos.mpr hu₁
  have hF2 : 0 < F₂ := by dsimp [F₂]; rw [endemicJacF2_def]; positivity
  have hF3 : 0 < F₃ := by dsimp [F₃]; rw [endemicJacF3_def]; positivity
  have hbal : C * E * F₁ + E * θ * F₂ + δ * C * F₃ + θ * D * F₃ = B * C * E :=
    endemic_balance_eq_BCE hB.ne' hC.ne' hE.ne' hR0.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h1 : C * E * F₁ < C * E * B := by
      have : 0 < E * θ * F₂ + δ * C * F₃ + θ * D * F₃ := by positivity
      linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity : 0 ≤ C * E)
  · have h2 : E * (C * F₁ + θ * F₂) < E * (B * C) := by
      have : 0 < δ * C * F₃ + θ * D * F₃ := by positivity
      linarith
    exact lt_of_mul_lt_mul_left h2 hE.le
  · have h3 : C * (E * F₁ + δ * F₃) < C * (B * E) := by
      have : 0 < E * θ * F₂ + θ * D * F₃ := by positivity
      linarith
    exact lt_of_mul_lt_mul_left h3 hC.le

/-! ### 4. Counterexample to Intermediate Four-Real-Roots Deduction (`README.md#formalization-notes`
§2) -/

/-- **Counterexample (`README.md#formalization-notes` §2, `Corr_paper_ODE.tex:679-684`)**: For the
valid positive
parameter tuple $\beta_1 = 3/4, \beta_2 = 3/5, \beta_3 = 3/10, c_1 = 16, c_2 = 15, c_3 = 10,
\theta = 3, \pi = 3, \delta = 1, \alpha = 4, \mu = 2, u_1 = 0$, the strict transmission ordering
$0 < \beta_3 < \beta_2 < \beta_1$ and endemic threshold $R_0 = 3 > 1$ hold, and the characteristic
polynomial of $J(E_1)$ is $X^4 + 22 X^3 + 186 X^2 + 740 X + 1152$, which satisfies
$3 p_1^2 - 8 p_2 = -36 < 0$ and therefore does not factor into four real linear factors
$(X - r_1)(X - r_2)(X - r_3)(X - r_4)$ over $\mathbb{R}[X]$. -/
theorem endemic_charpoly_not_four_real_roots_counterexample :
    ((0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 3 / 4) ∧
      basicReprodNumber (3 / 4) (3 / 5) (3 / 10) 16 15 10 3 3 1 4 2 0 = 3 ∧
      (jacobianEndemic (3 / 4) (3 / 5) (3 / 10) 16 15 10 3 3 1 4 2 0).charpoly =
        X ^ 4 + C 22 * X ^ 3 + C 186 * X ^ 2 + C 740 * X + C 1152 ∧
      ¬ ∃ r₁ r₂ r₃ r₄ : ℝ,
        (jacobianEndemic (3 / 4) (3 / 5) (3 / 10) 16 15 10 3 3 1 4 2 0).charpoly =
          (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by
  have hord : (0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 3 / 4 := by norm_num
  have hR0 : basicReprodNumber (3 / 4) (3 / 5) (3 / 10) 16 15 10 3 3 1 4 2 0 = 3 := by
    simp only [basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def, reprodZeta3_def,
      reprodZeta4_def]
    norm_num
  have hchar :
      (jacobianEndemic (3 / 4) (3 / 5) (3 / 10) 16 15 10 3 3 1 4 2 0).charpoly =
        X ^ 4 + C 22 * X ^ 3 + C 186 * X ^ 2 + C 740 * X + C 1152 := by
    rw [jacobianEndemic_charpoly_eq]
    simp only [endemicCharCoeffP1_def, endemicCharCoeffP2_def, endemicCharCoeffP3_def,
      endemicCharCoeffP4_def, endemicJacG_def, endemicJacJ1_def, endemicJacF1_def,
      endemicJacF2_def, endemicJacF3_def, endemicBetaM_def, endemicCoeffB0_def,
      endemicCoeffB1_def, hR0]
    norm_num
  refine ⟨hord, hR0, hchar, ?_⟩
  rintro ⟨r₁, r₂, r₃, r₄, hfac⟩
  rw [hchar] at hfac
  have hexp :
      (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
        X ^ 4 + C (-(r₁ + r₂ + r₃ + r₄)) * X ^ 3 +
          C (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * X ^ 2 +
          C (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)) * X +
          C (r₁ * r₂ * r₃ * r₄) := by
    simp only [C_add, C_neg, C_mul]
    ring
  rw [hexp] at hfac
  have hc3 : (22 : ℝ) = -(r₁ + r₂ + r₃ + r₄) := by
    have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 3) hfac
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc
    norm_num at hc
    linarith [hc]
  have hc2 : (186 : ℝ) = r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄ := by
    have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 2) hfac
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc
    norm_num at hc
    linarith [hc]
  have hsum_sq :
      (r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₁ - r₄) ^ 2 +
        (r₂ - r₃) ^ 2 + (r₂ - r₄) ^ 2 + (r₃ - r₄) ^ 2 = -36 := by
    calc (r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₁ - r₄) ^ 2 +
          (r₂ - r₃) ^ 2 + (r₂ - r₄) ^ 2 + (r₃ - r₄) ^ 2
      _ = 3 * (-(r₁ + r₂ + r₃ + r₄)) ^ 2 -
            8 * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) := by ring
      _ = 3 * (22 : ℝ) ^ 2 - 8 * 186 := by rw [← hc3, ← hc2]
      _ = -36 := by norm_num
  have hnonneg :
      0 ≤ (r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₁ - r₄) ^ 2 +
        (r₂ - r₃) ^ 2 + (r₂ - r₄) ^ 2 + (r₃ - r₄) ^ 2 := by positivity
  linarith

/-! ### 5. Quartic Routh–Hurwitz Proof of Theorem 5 Part 2 -/

private lemma endemic_quartic_H3_pos_core {U V2 P S Q K0 dK0 μ G J1 : ℝ}
    (hU : 0 ≤ U) (hV2 : 0 ≤ V2) (hP : 0 < P) (hS : 0 < S) (hQ : 0 ≤ Q)
    (hK0 : 0 ≤ K0) (hdK0 : 0 ≤ dK0) (hμ : 0 < μ) (hG : 0 ≤ G) (hJ1 : 0 ≤ J1)
    (hSQ : S ^ 2 = Q + 2 * P) :
    let Pp1 := U + P * (S + μ + G + J1)
    let SPp2 := S * μ * U + (P * U + V2) +
      P * (μ * S ^ 2 + P * S + (K0 + dK0 + μ * S + S ^ 2) * (J1 + G))
    let SPp3 := μ * (P * U + V2) +
      P * (μ * P * S + (P * S + K0 * S + μ * (K0 + dK0) + μ * S ^ 2) * J1 +
        (K0 + dK0 + μ * S + P) * S * G)
    let SPp4 := P * ((K0 + dK0 + μ * S) * P * G + μ * (P + K0) * S * J1)
    0 < Pp1 * SPp2 * SPp3 - P * SPp3 ^ 2 - Pp1 ^ 2 * S * SPp4 := by
  intro Pp1 SPp2 SPp3 SPp4
  let T0 : ℝ :=
    (P ^ 3 * S * (K0 ^ 2 + K0 * S ^ 2 + 2 * K0 * S * μ + 2 * K0 * dK0 + P * S ^ 2 +
      S ^ 3 * μ + S ^ 2 * dK0 + S ^ 2 * μ ^ 2 + 2 * S * dK0 * μ + dK0 ^ 2)) * G ^ 3
  let T1 : ℝ :=
    (P ^ 3 * (3 * K0 ^ 2 * S + K0 ^ 2 * μ + K0 * P * S + 3 * K0 * S ^ 3 +
      6 * K0 * S ^ 2 * μ + 5 * K0 * S * dK0 + K0 * S * μ ^ 2 + 2 * K0 * dK0 * μ +
      3 * P * S ^ 3 + P * S * dK0 + 3 * S ^ 4 * μ + 2 * S ^ 3 * dK0 + 3 * S ^ 3 * μ ^ 2 +
      6 * S ^ 2 * dK0 * μ + 2 * S * dK0 ^ 2 + S * dK0 * μ ^ 2 + dK0 ^ 2 * μ)) * (G ^ 2 * J1)
  let T2 : ℝ :=
    ((P ^ 2 * (K0 ^ 2 * S + K0 * P * μ + K0 * S ^ 3 + 3 * K0 * S ^ 2 * μ + 2 * K0 * S * dK0 +
      P ^ 2 * S + P * S ^ 3 + 2 * P * S ^ 2 * μ + P * S * μ ^ 2 + P * dK0 * μ + S ^ 4 * μ +
      S ^ 3 * dK0 + 2 * S ^ 3 * μ ^ 2 + 3 * S ^ 2 * dK0 * μ + S * dK0 ^ 2)) * U +
      (P ^ 2 * (K0 * S + K0 * μ + P * S + 2 * S ^ 2 * μ + S * dK0 + S * μ ^ 2 + dK0 * μ)) * V2 +
      (P ^ 3 * S * (K0 ^ 2 * μ + 2 * K0 * S ^ 2 * μ + 2 * K0 * S * μ ^ 2 + 2 * K0 * dK0 * μ +
      P * S ^ 3 + P * S ^ 2 * μ + S ^ 4 * μ + 2 * S ^ 3 * μ ^ 2 + 2 * S ^ 2 * dK0 * μ +
      S ^ 2 * μ ^ 3 + 2 * S * dK0 * μ ^ 2 + dK0 ^ 2 * μ))) * G ^ 2
  let T3 : ℝ :=
    (P ^ 3 * (3 * K0 ^ 2 * S + 2 * K0 ^ 2 * μ + 2 * K0 * P * S + 3 * K0 * S ^ 3 +
      6 * K0 * S ^ 2 * μ + 4 * K0 * S * dK0 + 2 * K0 * S * μ ^ 2 + 4 * K0 * dK0 * μ +
      3 * P * S ^ 3 + 2 * P * S * dK0 + 3 * S ^ 4 * μ + S ^ 3 * dK0 + 3 * S ^ 3 * μ ^ 2 +
      6 * S ^ 2 * dK0 * μ + S * dK0 ^ 2 + 2 * S * dK0 * μ ^ 2 +
      2 * dK0 ^ 2 * μ)) * (G * J1 ^ 2)
  let T4 : ℝ :=
    ((P ^ 2 * (2 * K0 ^ 2 * S + K0 ^ 2 * μ + 2 * K0 * P * S + 3 * K0 * P * μ +
      2 * K0 * S ^ 3 + 5 * K0 * S ^ 2 * μ + 3 * K0 * S * dK0 + 2 * K0 * S * μ ^ 2 +
      2 * K0 * dK0 * μ + 2 * P ^ 2 * S + 2 * P * S ^ 3 + 4 * P * S ^ 2 * μ + P * S * dK0 +
      2 * P * S * μ ^ 2 + 3 * P * dK0 * μ + 2 * S ^ 4 * μ + S ^ 3 * dK0 + 4 * S ^ 3 * μ ^ 2 +
      5 * S ^ 2 * dK0 * μ + S * dK0 ^ 2 + 2 * S * dK0 * μ ^ 2 + dK0 ^ 2 * μ)) * U +
      (P ^ 2 * (2 * K0 * S + 3 * K0 * μ + 2 * P * S + 4 * S ^ 2 * μ + S * dK0 + 2 * S * μ ^ 2 +
      3 * dK0 * μ)) * V2 + (P ^ 3 * (K0 ^ 2 * S * μ + K0 ^ 2 * μ ^ 2 + K0 * P * S * μ +
      K0 * S ^ 4 + 3 * K0 * S ^ 3 * μ + K0 * S ^ 2 * dK0 + 3 * K0 * S ^ 2 * μ ^ 2 +
      K0 * S * dK0 * μ + K0 * S * μ ^ 3 + 2 * K0 * dK0 * μ ^ 2 + 2 * P * S ^ 4 +
      2 * P * S ^ 3 * μ + P * S ^ 2 * dK0 + P * S * dK0 * μ + 2 * S ^ 5 * μ +
      4 * S ^ 4 * μ ^ 2 + 4 * S ^ 3 * dK0 * μ + 2 * S ^ 3 * μ ^ 3 + S ^ 2 * dK0 ^ 2 +
      4 * S ^ 2 * dK0 * μ ^ 2 + S * dK0 * μ ^ 3 + dK0 ^ 2 * μ ^ 2))) * (G * J1)
  let T5 : ℝ :=
    ((P * (K0 * P * μ + K0 * S ^ 2 * μ + P ^ 2 * S + P ^ 2 * μ + 2 * P * S ^ 2 * μ +
      2 * P * S * μ ^ 2 + P * dK0 * μ + S ^ 3 * μ ^ 2 + S ^ 2 * dK0 * μ)) * U ^ 2 +
      (P * (K0 * S + K0 * μ + P * S + 2 * P * μ + 2 * S ^ 2 * μ + S * dK0 + 2 * S * μ ^ 2 +
      dK0 * μ)) * U * V2 + (P ^ 2 * (K0 * P * S * μ + K0 * P * μ ^ 2 + K0 * S ^ 3 * μ +
      K0 * S ^ 2 * μ ^ 2 + 2 * P ^ 2 * S ^ 2 + P ^ 2 * S * μ + 4 * P * S ^ 3 * μ +
      3 * P * S ^ 2 * μ ^ 2 + P * S * dK0 * μ + P * S * μ ^ 3 + P * dK0 * μ ^ 2 +
      2 * S ^ 4 * μ ^ 2 + S ^ 3 * dK0 * μ + S ^ 3 * μ ^ 3 + S ^ 2 * dK0 * μ ^ 2)) * U +
      (P * μ) * V2 ^ 2 + (P ^ 2 * (K0 * S ^ 2 + K0 * μ ^ 2 + P * S ^ 2 + P * S * μ +
      2 * S ^ 3 * μ + S ^ 2 * dK0 + 2 * S ^ 2 * μ ^ 2 + S * μ ^ 3 + dK0 * μ ^ 2)) * V2 +
      (P ^ 3 * S ^ 3 * (K0 * μ ^ 2 + P ^ 2 + 2 * P * S * μ + P * μ ^ 2 + S ^ 2 * μ ^ 2 +
      S * μ ^ 3 + dK0 * μ ^ 2))) * G
  let T6 : ℝ :=
    (P ^ 3 * (K0 + S ^ 2 + dK0) * (K0 * S + K0 * μ + P * S + S ^ 2 * μ + S * μ ^ 2 +
      dK0 * μ)) * J1 ^ 3
  let T7 : ℝ :=
    ((P ^ 2 * (K0 ^ 2 * S + K0 ^ 2 * μ + 2 * K0 * P * S + 2 * K0 * P * μ + K0 * S ^ 3 +
      2 * K0 * S ^ 2 * μ + K0 * S * dK0 + 2 * K0 * S * μ ^ 2 + 2 * K0 * dK0 * μ + P ^ 2 * S +
      P * S ^ 3 + 2 * P * S ^ 2 * μ + P * S * dK0 + P * S * μ ^ 2 + 2 * P * dK0 * μ +
      S ^ 4 * μ + 2 * S ^ 3 * μ ^ 2 + 2 * S ^ 2 * dK0 * μ + 2 * S * dK0 * μ ^ 2 +
      dK0 ^ 2 * μ)) * U + (P ^ 2 * (K0 * S + 2 * K0 * μ + P * S + 2 * S ^ 2 * μ + S * μ ^ 2 +
      2 * dK0 * μ)) * V2 + (P ^ 3 * S * (K0 * P * μ + K0 * S ^ 3 + K0 * S ^ 2 * μ +
      K0 * S * dK0 + K0 * S * μ ^ 2 + K0 * dK0 * μ + K0 * μ ^ 3 + P * S ^ 3 + P * S ^ 2 * μ +
      P * S * dK0 + P * dK0 * μ + S ^ 4 * μ + 2 * S ^ 3 * μ ^ 2 + 2 * S ^ 2 * dK0 * μ +
      S ^ 2 * μ ^ 3 + 2 * S * dK0 * μ ^ 2 + dK0 ^ 2 * μ + dK0 * μ ^ 3))) * J1 ^ 2
  let T8 : ℝ :=
    ((P * (K0 * P * S + 2 * K0 * P * μ + K0 * S * μ ^ 2 + P ^ 2 * S + P ^ 2 * μ +
      2 * P * S ^ 2 * μ + 2 * P * S * μ ^ 2 + 2 * P * dK0 * μ + S ^ 3 * μ ^ 2 +
      S * dK0 * μ ^ 2)) * U ^ 2 + (P * (K0 * S + 2 * K0 * μ + P * S + 2 * P * μ +
      2 * S ^ 2 * μ + 2 * S * μ ^ 2 + 2 * dK0 * μ)) * U * V2 + (P ^ 2 * S * (2 * K0 * P * S +
      3 * K0 * P * μ + K0 * S * μ ^ 2 + K0 * μ ^ 3 + 2 * P ^ 2 * S + P ^ 2 * μ +
      4 * P * S ^ 2 * μ + 3 * P * S * μ ^ 2 + 4 * P * dK0 * μ + P * μ ^ 3 + 2 * S ^ 3 * μ ^ 2 +
      S ^ 2 * μ ^ 3 + 2 * S * dK0 * μ ^ 2 + dK0 * μ ^ 3)) * U + (P * μ) * V2 ^ 2 +
      (P ^ 2 * S * (K0 * S + K0 * μ + P * S + P * μ + 2 * S ^ 2 * μ + 2 * S * μ ^ 2 +
      2 * dK0 * μ + μ ^ 3)) * V2 + (P ^ 3 * S ^ 2 * (K0 * P * S + K0 * P * μ + P ^ 2 * S +
      2 * P * S ^ 2 * μ + P * S * μ ^ 2 + 2 * P * dK0 * μ + S ^ 3 * μ ^ 2 + S ^ 2 * μ ^ 3 +
      S * dK0 * μ ^ 2 + dK0 * μ ^ 3))) * J1
  let T9 : ℝ :=
    (P * μ * (P + S * μ)) * U ^ 3 + (μ * (2 * P + S * μ)) * U ^ 2 * V2 +
      (P ^ 2 * S * μ * (3 * P + 3 * S * μ + μ ^ 2)) * U ^ 2 + μ * U * V2 ^ 2 +
      (P * S * μ * (4 * P + 2 * S * μ + μ ^ 2)) * U * V2 + (P ^ 3 * S ^ 2 * μ * (3 * P +
      3 * S * μ + 2 * μ ^ 2)) * U + (P * S * μ) * V2 ^ 2 + (P ^ 2 * S ^ 2 * μ * (2 * P + S * μ +
      μ ^ 2)) * V2 + (P ^ 4 * S ^ 3 * μ * (P + S * μ + μ ^ 2))
  let TQ : ℝ := Q * G * P ^ 2 * S * (K0 + dK0) * (U * μ + P * S * (μ + G + J1))
  have hid :
      Pp1 * SPp2 * SPp3 - P * SPp3 ^ 2 - Pp1 ^ 2 * S * SPp4 =
        TQ + T0 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 + T9 := by
    have hQsub : Q = S ^ 2 - 2 * P := by linarith
    dsimp only [Pp1, SPp2, SPp3, SPp4, TQ, T0, T1, T2, T3, T4, T5, T6, T7, T8, T9]
    rw [hQsub]
    ring
  rw [hid]
  have hTQ : 0 ≤ TQ := by dsimp only [TQ]; positivity
  have hT0 : 0 ≤ T0 := by dsimp only [T0]; positivity
  have hT1 : 0 ≤ T1 := by dsimp only [T1]; positivity
  have hT2 : 0 ≤ T2 := by dsimp only [T2]; positivity
  have hT3 : 0 ≤ T3 := by dsimp only [T3]; positivity
  have hT4 : 0 ≤ T4 := by dsimp only [T4]; positivity
  have hT5 : 0 ≤ T5 := by dsimp only [T5]; positivity
  have hT6 : 0 ≤ T6 := by dsimp only [T6]; positivity
  have hT7 : 0 ≤ T7 := by dsimp only [T7]; positivity
  have hT8 : 0 ≤ T8 := by dsimp only [T8]; positivity
  have hT9 : 0 < T9 := by dsimp only [T9]; positivity
  linarith

/-- **Quartic Routh–Hurwitz inequalities for the endemic Jacobian $J(E_1)$
(`README.md#formalization-notes` §2)**:
whenever all model rates are non-negative with $\mu > 0$, $u_1 \le 1$, and $R_0 > 1$, the quartic
characteristic coefficients $p_1, p_2, p_3, p_4$ satisfy $p_1 > 0$, $p_2 > 0$, $p_3 > 0$, $p_4 > 0$,
$p_3 < p_1 p_2$, and $p_3 ^ 2 + p_1 ^ 2 p_4 < p_1 p_2 p_3$. -/
theorem endemic_routhHurwitz_of_R0_gt_one {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    let p₁ := endemicCharCoeffP1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let p₂ := endemicCharCoeffP2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let p₃ := endemicCharCoeffP3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    let p₄ := endemicCharCoeffP4 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ ∧ 0 < p₄ ∧ p₃ < p₁ * p₂ ∧
      p₃ ^ 2 + p₁ ^ 2 * p₄ < p₁ * p₂ * p₃ := by
  intro p₁ p₂ p₃ p₄
  let B := θ + δ + μ
  let C := δ + μ + π
  let D := δ + π
  let E := α + μ
  let P := C * E
  let S := C + E
  let Q := C ^ 2 + E ^ 2
  let G := endemicJacG β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let J1 := endemicJacJ1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₁ := endemicJacF1 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₂ := endemicJacF2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let F₃ := endemicJacF3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  let U := E * θ * F₂ + δ * C * F₃ + θ * D * F₃
  let V := E ^ 2 * θ * F₂ + C ^ 2 * δ * F₃ + (C + E) * θ * D * F₃
  let V2 := E ^ 3 * θ * F₂ + C ^ 3 * δ * F₃ + (C ^ 2 + C * E + E ^ 2) * θ * D * F₃
  let K0 := C * δ + θ * D + θ * E
  let dK0 := θ * μ + δ * E
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hR0_pos : 0 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by linarith
  have h1u : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁
  have hβm : 0 < endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  have hG_pos : 0 < G := by
    dsimp only [G]
    rw [endemicJacG_def]
    have hsub : 0 < 1 - 1 / basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
      rw [sub_pos, div_lt_one hR0_pos]; exact hR0
    positivity
  have hJ1_pos : 0 < J1 := by
    dsimp only [J1]; rw [endemicJacJ1_def]; positivity
  have hF2 : 0 ≤ F₂ := by dsimp only [F₂]; rw [endemicJacF2_def]; positivity
  have hF3 : 0 ≤ F₃ := by dsimp only [F₃]; rw [endemicJacF3_def]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV2 : 0 ≤ V2 := by dsimp only [V2]; positivity
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
  have hdK0 : 0 ≤ dK0 := by dsimp only [dK0]; positivity
  have hbal : C * E * F₁ + U = B * C * E := by
    have h := endemic_balance_eq_BCE (β₁ := β₁) (β₂ := β₂) (β₃ := β₃)
      (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (u₁ := u₁) hB.ne' hC.ne' hE.ne' hR0_pos.ne'
    dsimp only [B, C, D, E, F₁, F₂, F₃, U] at h ⊢
    linarith [h]
  have hSV : S * V = P * U + V2 := by dsimp only [S, V, P, U, V2]; ring
  have hSQ : S ^ 2 = Q + 2 * P := by dsimp only [S, Q, P]; ring
  have hBS : (θ + δ) * S = K0 + dK0 := by dsimp only [S, K0, dK0, C, D, E]; ring
  have hPp1 : P * p₁ = U + P * (S + μ + G + J1) := by
    dsimp only [P, p₁, S, U, C, E, G, J1]
    rw [endemicCharCoeffP1_def]
    change C * E * (B + C + G + μ + E - F₁ + J1) = U + C * E * (C + E + μ + G + J1)
    linear_combination -hbal
  have hSPp2 : S * (P * p₂) =
      S * μ * U + (P * U + V2) +
        P * (μ * S ^ 2 + P * S + (K0 + dK0 + μ * S + S ^ 2) * (J1 + G)) := by
    have hPp2 : P * p₂ = μ * U + V + P * (μ * S + P + (B + S) * (J1 + G)) := by
      dsimp only [P, p₂, U, V, S, B, C, E, G, J1]
      rw [endemicCharCoeffP2_def]
      change C * E * (μ * (B - F₁) + C * μ + C * E + μ * E + (B * C - C * F₁ - θ * F₂) +
          (B * E - δ * F₃ - E * F₁) + (C + B + E) * (J1 + G)) =
        μ * U + (E ^ 2 * θ * F₂ + C ^ 2 * δ * F₃ + (C + E) * θ * D * F₃) +
          C * E * (μ * (C + E) + C * E + (B + (C + E)) * (J1 + G))
      linear_combination -(μ + C + E) * hbal
    rw [hPp2]
    have hB_eq : B = (θ + δ) + μ := rfl
    calc S * (μ * U + V + P * (μ * S + P + (B + S) * (J1 + G)))
      _ = S * μ * U + S * V +
          P * (μ * S ^ 2 + P * S + ((θ + δ) * S + μ * S + S ^ 2) * (J1 + G)) := by
          rw [hB_eq]; ring
      _ = S * μ * U + (P * U + V2) +
          P * (μ * S ^ 2 + P * S + (K0 + dK0 + μ * S + S ^ 2) * (J1 + G)) := by
          rw [hSV, hBS]
  have hSPp3 : S * (P * p₃) =
      μ * (P * U + V2) +
        P * (μ * P * S + (P * S + K0 * S + μ * (K0 + dK0) + μ * S ^ 2) * J1 +
          (K0 + dK0 + μ * S + P) * S * G) := by
    have hPp3 : P * p₃ =
        μ * V + P * (μ * P + (P + K0 + μ * (B + S) - μ ^ 2) * J1 + (B * S + P) * G) := by
      dsimp only [P, p₃, V, K0, B, C, D, E, S, G, J1]
      rw [endemicCharCoeffP3_def]
      change C * E * (μ * (B * C - C * F₁ - θ * F₂) + C * μ * E +
          (C * E + μ * (B + C + α) + C * δ + θ * D + θ * E) * J1 +
          (B * C * E - C * E * F₁ - θ * D * F₃ - θ * E * F₂ - C * δ * F₃) +
          μ * (B * E - δ * F₃ - E * F₁) + (B * C + B * E + C * E) * G) =
        μ * (E ^ 2 * θ * F₂ + C ^ 2 * δ * F₃ + (C + E) * θ * D * F₃) +
          C * E * (μ * (C * E) + (C * E + (C * δ + θ * D + θ * E) +
            μ * (B + (C + E)) - μ ^ 2) * J1 + (B * (C + E) + C * E) * G)
      have hα_eq : α = E - μ := by dsimp only [E]; ring
      rw [hα_eq]
      linear_combination -(μ * (C + E) + C * E) * hbal
    rw [hPp3]
    have hB_eq : B = (θ + δ) + μ := rfl
    calc S * (μ * V + P * (μ * P + (P + K0 + μ * (B + S) - μ ^ 2) * J1 + (B * S + P) * G))
      _ = μ * (S * V) + P * (μ * P * S + (P * S + K0 * S + μ * ((θ + δ) * S) + μ * S ^ 2) * J1 +
          (((θ + δ) * S) + μ * S + P) * S * G) := by
          rw [hB_eq]; ring
      _ = μ * (P * U + V2) + P * (μ * P * S + (P * S + K0 * S + μ * (K0 + dK0) + μ * S ^ 2) * J1 +
          (K0 + dK0 + μ * S + P) * S * G) := by
          rw [hSV, hBS]
  have hSPp4 : S * (P * p₄) = P * ((K0 + dK0 + μ * S) * P * G + μ * (P + K0) * S * J1) := by
    have hPp4 : p₄ = B * P * G + μ * (P + K0) * J1 := by
      dsimp only [p₄, B, P, K0, C, D, E, G, J1]
      rw [endemicCharCoeffP4_def]
      change B * C * G * E +
          (B * C * μ * E - C * μ * E * F₁ - θ * μ * D * F₃ - θ * μ * E * F₂ - C * μ * δ * F₃) +
          (C * μ * δ + C * μ * E + θ * μ * D + θ * μ * E) * J1 =
        B * (C * E) * G + μ * (C * E + (C * δ + θ * D + θ * E)) * J1
      linear_combination -μ * hbal
    rw [hPp4]
    have hB_eq : B = (θ + δ) + μ := rfl
    calc S * (P * (B * P * G + μ * (P + K0) * J1))
      _ = P * ((((θ + δ) * S) + μ * S) * P * G + μ * (P + K0) * S * J1) := by
          rw [hB_eq]; ring
      _ = P * ((K0 + dK0 + μ * S) * P * G + μ * (P + K0) * S * J1) := by
          rw [hBS]
  have hp1 : 0 < p₁ := by
    have h : 0 < P * p₁ := by rw [hPp1]; positivity
    exact pos_of_mul_pos_right h hP.le
  have hp2 : 0 < p₂ := by
    have h : 0 < S * (P * p₂) := by rw [hSPp2]; positivity
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h hS.le) hP.le
  have hp3 : 0 < p₃ := by
    have h : 0 < S * (P * p₃) := by rw [hSPp3]; positivity
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h hS.le) hP.le
  have hp4 : 0 < p₄ := by
    have h : 0 < S * (P * p₄) := by rw [hSPp4]; positivity
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h hS.le) hP.le
  have hH3_core := endemic_quartic_H3_pos_core hU hV2 hP hS hQ hK0 hdK0 hμ hG_pos.le hJ1_pos.le hSQ
  have hH3_scaled :
      0 < (P * p₁) * (S * (P * p₂)) * (S * (P * p₃)) - P * (S * (P * p₃)) ^ 2 -
        (P * p₁) ^ 2 * S * (S * (P * p₄)) := by
    rw [hPp1, hSPp2, hSPp3, hSPp4]
    exact hH3_core
  have hH3 : p₃ ^ 2 + p₁ ^ 2 * p₄ < p₁ * p₂ * p₃ := by
    have hfac :
        (P * p₁) * (S * (P * p₂)) * (S * (P * p₃)) - P * (S * (P * p₃)) ^ 2 -
          (P * p₁) ^ 2 * S * (S * (P * p₄)) =
        P ^ 3 * S ^ 2 * (p₁ * p₂ * p₃ - p₃ ^ 2 - p₁ ^ 2 * p₄) := by ring
    rw [hfac] at hH3_scaled
    have hpos : 0 < p₁ * p₂ * p₃ - p₃ ^ 2 - p₁ ^ 2 * p₄ :=
      pos_of_mul_pos_right hH3_scaled (by positivity)
    linarith only [hpos]
  have hH2 : p₃ < p₁ * p₂ := by
    have hnn : 0 ≤ p₁ ^ 2 * p₄ := mul_nonneg (sq_nonneg p₁) hp4.le
    have h1 : p₃ ^ 2 < p₁ * p₂ * p₃ := by linarith only [hH3, hnn]
    nlinarith only [h1, hp3]
  exact ⟨hp1, hp2, hp3, hp4, hH2, hH3⟩

/-- The $4 \times 4$ endemic Jacobian matrix $J(E_1)$ is Hurwitz stable whenever $R_0 > 1$
(Theorem 5 Part 2, `Corr_paper_ODE.tex:555-685`). -/
theorem isHurwitzStable_jacobianEndemic_of_R0_gt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    (jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  obtain ⟨hp1, _, hp3, hp4, _, hH3⟩ :=
    endemic_routhHurwitz_of_R0_gt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR0
  exact Matrix.isHurwitzStable_fin_four_of_routhHurwitz
    (jacobianEndemic_charpoly_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) hp1 hp3 hp4 hH3

/-- The Fréchet derivative operator `jacobianEndemicCLM` on `EuclideanSpace ℝ (Fin 4)` is Hurwitz
stable whenever $R_0 > 1$. -/
theorem isHurwitzStable_jacobianEndemicCLM_of_R0_gt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    (jacobianEndemicCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  rw [jacobianEndemicCLM_def]
  exact (ContinuousLinearMap.isHurwitzStable_conj_iff (EuclideanSpace.equiv (Fin 4) ℝ).symm
    (LinearMap.toContinuousLinearMap
      (jacobianEndemic β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).mulVecLin)).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr
      (isHurwitzStable_jacobianEndemic_of_R0_gt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR0))

private lemma hivVectorField_endemicEq_eq_zero {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
      (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) = 0 := by
  set βm := endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have hβm : 0 < βm := (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  have hB : θ + δ + μ ≠ 0 := by positivity
  have hC : δ + μ + π ≠ 0 := by positivity
  have hE : α + μ ≠ 0 := by positivity
  have hbm : βm + μ ≠ 0 := by linarith
  have hforce : infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁
      (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) = βm :=
    infectionForce_endemicEq hQ₀ hθ hπ hδ hα hμ hR0
  dsimp only [βm] at hbm hforce
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.zero_apply, hivVectorField_apply_zero]
    rw [hforce, endemicEq_def, endemicStateOfBeta_apply_zero]
    field_simp [hbm]
    ring
  · simp only [Fin.mk_one, PiLp.zero_apply, hivVectorField_apply_one]
    rw [hforce, endemicEq_def, endemicStateOfBeta_apply_zero, endemicStateOfBeta_apply_one]
    field_simp [hB, hbm]
    ring
  · simp only [Fin.reduceFinMk, PiLp.zero_apply, hivVectorField_apply_two, endemicEq_def,
      endemicStateOfBeta_apply_one, endemicStateOfBeta_apply_two]
    field_simp [hB, hC, hbm]
    ring
  · simp only [Fin.reduceFinMk, PiLp.zero_apply, hivVectorField_apply_three, endemicEq_def,
      endemicStateOfBeta_apply_one, endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three]
    field_simp [hB, hC, hE, hbm]
    ring

/-- Local exponential stability of the endemic equilibrium $E_1$ when $R_0 > 1$: for every
prescribed radius $r > 0$, solutions starting sufficiently close to $E_1$ remain in the $r$-ball
around $E_1$ and decay exponentially to $E_1$ (Theorem 5 Part 2, `Corr_paper_ODE.tex:555-685`). -/
theorem endemic_exists_ball_localExpDecay_of_R0_gt_one
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ r : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) (hr : 0 < r) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x
            (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) (Ici 0) t) →
        ‖x 0 - endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), ‖x t - endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁‖ < r ∧
          ‖x t - endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁‖ ≤
            K * Real.exp (-γ * t) *
              ‖x 0 - endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (hivVectorField_endemicEq_eq_zero hQ₀ hθ hπ hδ hα hμ hR0)
    (hasFDerivAt_hivVectorField_endemicEq hQ₀ hθ hπ hδ hα hμ hR0)
    (isHurwitzStable_jacobianEndemicCLM_of_R0_gt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR0)

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, ?_⟩
  · let ρ : ℝ := min ε ρ₁
    have hρ : 0 < ρ := lt_min hε hρ₁
    let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
    have hBbar : 0 < Bbar := by positivity
    let δ : ℝ := Real.sqrt (Bbar / c₂)
    refine ⟨δ, Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ x hx hx0 t ht ↦ ?_⟩
    let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
    let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
    have hV_cont : ContinuousOn V (Icc 0 T) :=
      hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
    have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
      hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
    have hV0_lt : V 0 < Bbar := by
      have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
        have := sq_lt_sq' (by linarith [norm_nonneg (x 0 - x₀), Real.sqrt_nonneg (Bbar / c₂)]) hx0
        rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
      calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
        _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
        _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
    have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
    have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
      set u : H := x s - x₀
      have hu_lt : dist (x s) x₀ < ρ₁ := by
        rw [dist_eq_norm]
        exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
      have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
        simpa only [hf0, sub_zero, u] using hrem hu_lt
      set w : H := f (x s) - B u
      have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
        dsimp only [V']
        rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
          hB.two_mul_lyapunovBilinForm_apply]
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith [sq_nonneg ‖u‖]
    have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0_lt hV_dec t ht
    exact (hbelow_norm (x t - x₀) hVt.le).trans_lt ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))
  · obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
      ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hB
    refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

/-- **Theorem 5 Part 2**: For the HIV/AIDS system (2.02), whenever $R_0 > 1$
the unique positive endemic equilibrium $E_1$ is locally asymptotically stable
(`Corr_paper_ODE.tex:555-685`). -/
theorem endemic_locallyAsymptoticallyStable_of_R0_gt_one
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ODE.IsLocallyAsymptoticallyStable
      (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)
      (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    (hivVectorField_endemicEq_eq_zero hQ₀ hθ hπ hδ hα hμ hR0)
    (hasFDerivAt_hivVectorField_endemicEq hQ₀ hθ hπ hδ hα hμ hR0)
    (isHurwitzStable_jacobianEndemicCLM_of_R0_gt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR0)

/-! ### 6. Table 2 Numerical Parameter Verification -/

/-- Analytical verification of Table 2 (`Corr_paper_ODE.tex:920-968`) for $u_1 = 0.9$: with
$Q_0 = 2000, \beta_1 = 1.344, \beta_2 = 0.15, \beta_3 = 0.12, c_1 = 3, c_2 = 2, c_3 = 1,
\theta = 0.015, \pi = 0.6, \delta = 0.1, \alpha = 1, \mu = 0.02$, we have
$3 < R_0 < 3.002$ (reported as $3.0013$ in Figure 2), the endemic equilibrium $E_1$ is strictly
positive, and $E_1$ is locally asymptotically stable. -/
theorem table2_endemic_locallyAsymptoticallyStable_u1_09 :
    let R₀ := basicReprodNumber (168 / 125) (3 / 20) (3 / 25) 3 2 1
      (3 / 200) (3 / 5) (1 / 10) 1 (1 / 50) (9 / 10)
    (3 : ℝ) < R₀ ∧ R₀ < 3002 / 1000 ∧
      ODE.IsLocallyAsymptoticallyStable
        (hivVectorField 2000 (168 / 125) (3 / 20) (3 / 25) 3 2 1
          (3 / 200) (3 / 5) (1 / 10) 1 (1 / 50) (9 / 10))
        (endemicEq 2000 (168 / 125) (3 / 20) (3 / 25) 3 2 1
          (3 / 200) (3 / 5) (1 / 10) 1 (1 / 50) (9 / 10)) := by
  intro R₀
  have hR0_lo : (3 : ℝ) < R₀ := by
    simp only [R₀, basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def, reprodZeta3_def,
      reprodZeta4_def]
    norm_num
  have hR0_hi : R₀ < 3002 / 1000 := by
    simp only [R₀, basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def, reprodZeta3_def,
      reprodZeta4_def]
    norm_num
  exact ⟨hR0_lo, hR0_hi, endemic_locallyAsymptoticallyStable_of_R0_gt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)⟩

/-- Analytical verification of Table 2 (`Corr_paper_ODE.tex:920-977`) for $u_1 = 0$: with the
Table 2 parameters and no control $u_1 = 0$, we have $30 < R_0 < 30.02$ (reported as $30.0128$ in
Figure 3) and the endemic equilibrium $E_1$ is locally asymptotically stable. -/
theorem table2_endemic_locallyAsymptoticallyStable_u1_0 :
    let R₀ := basicReprodNumber (168 / 125) (3 / 20) (3 / 25) 3 2 1
      (3 / 200) (3 / 5) (1 / 10) 1 (1 / 50) 0
    (30 : ℝ) < R₀ ∧ R₀ < 3002 / 100 ∧
      ODE.IsLocallyAsymptoticallyStable
        (hivVectorField 2000 (168 / 125) (3 / 20) (3 / 25) 3 2 1
          (3 / 200) (3 / 5) (1 / 10) 1 (1 / 50) 0)
        (endemicEq 2000 (168 / 125) (3 / 20) (3 / 25) 3 2 1
          (3 / 200) (3 / 5) (1 / 10) 1 (1 / 50) 0) := by
  intro R₀
  have hR0_lo : (30 : ℝ) < R₀ := by
    simp only [R₀, basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def, reprodZeta3_def,
      reprodZeta4_def]
    norm_num
  have hR0_hi : R₀ < 3002 / 100 := by
    simp only [R₀, basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def, reprodZeta3_def,
      reprodZeta4_def]
    norm_num
  exact ⟨hR0_lo, hR0_hi, endemic_locallyAsymptoticallyStable_of_R0_gt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)⟩

end Papers.arxiv_2304_08251
