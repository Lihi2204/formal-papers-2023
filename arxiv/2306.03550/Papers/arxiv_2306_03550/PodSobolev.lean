module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco García-Archilla, Volker John, Julia
   Novo, "Second order error bounds for POD-ROM methods based on first order divided
   differences", arXiv:2306.03550, https://arxiv.org/abs/2306.03550v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Sobolev Inner Products, Norms, and Poincaré Inequality

Formalization of the $L^2(\Omega)$ and $H_0^1(\Omega)$ inner products and norms on
`TauCeti.W1p0 volume Omega 2` and the Poincaré inequality from
García-Archilla, John, and Novo (`arXiv:2306.03550`).

## Main declarations

- `Papers.arxiv_2306_03550.sobolevValueLM`, `Papers.arxiv_2306_03550.sobolevGradLM`:
  canonical $L^2(\Omega)$ value and gradient linear maps on `TauCeti.W1p0 volume Omega 2`.
- `Papers.arxiv_2306_03550.l2Inner`, `Papers.arxiv_2306_03550.l2Norm`,
  `Papers.arxiv_2306_03550.h10Inner`, `Papers.arxiv_2306_03550.gradNorm`:
  $L^2(\Omega)$ and $H_0^1(\Omega)$ inner products and norms induced by value and gradient maps.
- `Papers.arxiv_2306_03550.IsPoincareConst`,
  `Papers.arxiv_2306_03550.isPoincareConst_sobolev_of_subset_ball`:
  Poincaré inequality $\|v\|_0 \le C_p \|\nabla v\|_0$ on $H_0^1(\Omega)$ and its derivation on
  ball-contained domains.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 2: `IsPoincareConst`, `isPoincareConst_sobolev_of_subset_ball`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2306_03550

section SobolevEmbeddings

variable {n : ℕ}

/-- Canonical $L^2(\Omega)$ value linear map on $H_0^1(\Omega) = W^{1,2}_0(\Omega)$. -/
noncomputable def sobolevValueLM (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    TauCeti.W1p0 volume Omega 2 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap

/-- Evaluation of `sobolevValueLM` on $u \in W^{1,2}_0(\Omega)$. -/
lemma sobolevValueLM_apply (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (u : TauCeti.W1p0 volume Omega 2) :
    sobolevValueLM Omega u = TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) :=
  TauCeti.W1p0.valueL_apply u

/-- Injectivity of `sobolevValueLM`. -/
theorem sobolevValueLM_injective (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    Function.Injective (sobolevValueLM Omega) := by
  intro u v h
  rw [sobolevValueLM_apply, sobolevValueLM_apply] at h
  exact Subtype.ext (TauCeti.W1p.ext_value h)

/-- Canonical $L^2(\Omega, \mathbb{R}^{n+1})$ weak-gradient linear map on
$H_0^1(\Omega) = W^{1,2}_0(\Omega)$. -/
noncomputable def sobolevGradLM (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    TauCeti.W1p0 volume Omega 2 →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (TauCeti.W1p.gradientL.comp
    (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL).toLinearMap

/-- Evaluation of `sobolevGradLM` on $u \in W^{1,2}_0(\Omega)$. -/
lemma sobolevGradLM_apply (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (u : TauCeti.W1p0 volume Omega 2) :
    sobolevGradLM Omega u = TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) :=
  TauCeti.W1p.gradientL_apply _

end SobolevEmbeddings

section SobolevForms

variable {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- The $L^2(\Omega)$ inner product $(u, v)_0 = \langle \iota_0 u, \iota_0 v \rangle_{H_0}$. -/
@[expose] noncomputable def l2Inner (valMap : V →ₗ[ℝ] H₀) (u v : V) : ℝ :=
  ⟪valMap u, valMap v⟫_ℝ

/-- Definitional unfolding of `l2Inner`. -/
lemma l2Inner_def (valMap : V →ₗ[ℝ] H₀) (u v : V) :
    l2Inner valMap u v = ⟪valMap u, valMap v⟫_ℝ := rfl

/-- The $L^2(\Omega)$ norm $\|u\|_0 = \|\iota_0 u\|_{H_0}$. -/
@[expose] noncomputable def l2Norm (valMap : V →ₗ[ℝ] H₀) (u : V) : ℝ :=
  ‖valMap u‖

/-- Definitional unfolding of `l2Norm`. -/
lemma l2Norm_def (valMap : V →ₗ[ℝ] H₀) (u : V) :
    l2Norm valMap u = ‖valMap u‖ := rfl

/-- The $H_0^1(\Omega)$ gradient inner product $(\nabla u, \nabla v)_0 =
\langle \iota_1 u, \iota_1 v \rangle_{H_1}$. -/
@[expose] noncomputable def h10Inner (gradMap : V →ₗ[ℝ] H₁) (u v : V) : ℝ :=
  ⟪gradMap u, gradMap v⟫_ℝ

/-- Definitional unfolding of `h10Inner`. -/
lemma h10Inner_def (gradMap : V →ₗ[ℝ] H₁) (u v : V) :
    h10Inner gradMap u v = ⟪gradMap u, gradMap v⟫_ℝ := rfl

/-- The $H_0^1(\Omega)$ gradient norm $\|\nabla u\|_0 = \|\iota_1 u\|_{H_1}$. -/
@[expose] noncomputable def gradNorm (gradMap : V →ₗ[ℝ] H₁) (u : V) : ℝ :=
  ‖gradMap u‖

/-- Definitional unfolding of `gradNorm`. -/
lemma gradNorm_def (gradMap : V →ₗ[ℝ] H₁) (u : V) :
    gradNorm gradMap u = ‖gradMap u‖ := rfl

/-- Self inner product identity for `l2Inner`. -/
lemma l2Inner_self_eq_sq (valMap : V →ₗ[ℝ] H₀) (u : V) :
    l2Inner valMap u u = l2Norm valMap u ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- Symmetry of `l2Inner`. -/
lemma l2Inner_comm (valMap : V →ₗ[ℝ] H₀) (u v : V) :
    l2Inner valMap u v = l2Inner valMap v u :=
  real_inner_comm _ _

/-- Zero left argument for `l2Inner`. -/
@[simp] lemma l2Inner_zero_left (valMap : V →ₗ[ℝ] H₀) (v : V) :
    l2Inner valMap 0 v = 0 := by
  simp only [l2Inner_def, map_zero, inner_zero_left]

/-- Zero right argument for `l2Inner`. -/
@[simp] lemma l2Inner_zero_right (valMap : V →ₗ[ℝ] H₀) (u : V) :
    l2Inner valMap u 0 = 0 := by
  simp only [l2Inner_def, map_zero, inner_zero_right]

/-- Left additivity of `l2Inner`. -/
lemma l2Inner_add_left (valMap : V →ₗ[ℝ] H₀) (u v w : V) :
    l2Inner valMap (u + v) w = l2Inner valMap u w + l2Inner valMap v w := by
  simp only [l2Inner_def, map_add, inner_add_left]

/-- Right additivity of `l2Inner`. -/
lemma l2Inner_add_right (valMap : V →ₗ[ℝ] H₀) (u v w : V) :
    l2Inner valMap u (v + w) = l2Inner valMap u v + l2Inner valMap u w := by
  simp only [l2Inner_def, map_add, inner_add_right]

/-- Left subtraction of `l2Inner`. -/
lemma l2Inner_sub_left (valMap : V →ₗ[ℝ] H₀) (u v w : V) :
    l2Inner valMap (u - v) w = l2Inner valMap u w - l2Inner valMap v w := by
  simp only [l2Inner_def, map_sub, inner_sub_left]

/-- Right subtraction of `l2Inner`. -/
lemma l2Inner_sub_right (valMap : V →ₗ[ℝ] H₀) (u v w : V) :
    l2Inner valMap u (v - w) = l2Inner valMap u v - l2Inner valMap u w := by
  simp only [l2Inner_def, map_sub, inner_sub_right]

/-- Left scalar multiplication of `l2Inner`. -/
lemma l2Inner_smul_left (valMap : V →ₗ[ℝ] H₀) (c : ℝ) (u v : V) :
    l2Inner valMap (c • u) v = c * l2Inner valMap u v := by
  simp only [l2Inner_def, map_smul, real_inner_smul_left]

/-- Right scalar multiplication of `l2Inner`. -/
lemma l2Inner_smul_right (valMap : V →ₗ[ℝ] H₀) (c : ℝ) (u v : V) :
    l2Inner valMap u (c • v) = c * l2Inner valMap u v := by
  simp only [l2Inner_def, map_smul, real_inner_smul_right]

/-- Nonnegativity of `l2Norm`. -/
lemma l2Norm_nonneg (valMap : V →ₗ[ℝ] H₀) (u : V) : 0 ≤ l2Norm valMap u :=
  norm_nonneg _

/-- Zero value of `l2Norm`. -/
@[simp] lemma l2Norm_zero (valMap : V →ₗ[ℝ] H₀) : l2Norm valMap 0 = 0 := by
  simp only [l2Norm_def, map_zero, norm_zero]

/-- Homogeneity of `l2Norm`. -/
lemma l2Norm_smul (valMap : V →ₗ[ℝ] H₀) (c : ℝ) (u : V) :
    l2Norm valMap (c • u) = |c| * l2Norm valMap u := by
  simp only [l2Norm_def, map_smul, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `l2Norm`. -/
lemma l2Norm_add_le (valMap : V →ₗ[ℝ] H₀) (u v : V) :
    l2Norm valMap (u + v) ≤ l2Norm valMap u + l2Norm valMap v := by
  simpa only [l2Norm_def, map_add] using norm_add_le (valMap u) (valMap v)

/-- Cauchy–Schwarz inequality for `l2Inner`. -/
lemma abs_l2Inner_le (valMap : V →ₗ[ℝ] H₀) (u v : V) :
    |l2Inner valMap u v| ≤ l2Norm valMap u * l2Norm valMap v :=
  abs_real_inner_le_norm _ _

/-- Self inner product identity for `h10Inner`. -/
lemma h10Inner_self_eq_sq (gradMap : V →ₗ[ℝ] H₁) (u : V) :
    h10Inner gradMap u u = gradNorm gradMap u ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- Symmetry of `h10Inner`. -/
lemma h10Inner_comm (gradMap : V →ₗ[ℝ] H₁) (u v : V) :
    h10Inner gradMap u v = h10Inner gradMap v u :=
  real_inner_comm _ _

/-- Zero left argument for `h10Inner`. -/
@[simp] lemma h10Inner_zero_left (gradMap : V →ₗ[ℝ] H₁) (v : V) :
    h10Inner gradMap 0 v = 0 := by
  simp only [h10Inner_def, map_zero, inner_zero_left]

/-- Zero right argument for `h10Inner`. -/
@[simp] lemma h10Inner_zero_right (gradMap : V →ₗ[ℝ] H₁) (u : V) :
    h10Inner gradMap u 0 = 0 := by
  simp only [h10Inner_def, map_zero, inner_zero_right]

/-- Left additivity of `h10Inner`. -/
lemma h10Inner_add_left (gradMap : V →ₗ[ℝ] H₁) (u v w : V) :
    h10Inner gradMap (u + v) w = h10Inner gradMap u w + h10Inner gradMap v w := by
  simp only [h10Inner_def, map_add, inner_add_left]

/-- Right additivity of `h10Inner`. -/
lemma h10Inner_add_right (gradMap : V →ₗ[ℝ] H₁) (u v w : V) :
    h10Inner gradMap u (v + w) = h10Inner gradMap u v + h10Inner gradMap u w := by
  simp only [h10Inner_def, map_add, inner_add_right]

/-- Left subtraction of `h10Inner`. -/
lemma h10Inner_sub_left (gradMap : V →ₗ[ℝ] H₁) (u v w : V) :
    h10Inner gradMap (u - v) w = h10Inner gradMap u w - h10Inner gradMap v w := by
  simp only [h10Inner_def, map_sub, inner_sub_left]

/-- Right subtraction of `h10Inner`. -/
lemma h10Inner_sub_right (gradMap : V →ₗ[ℝ] H₁) (u v w : V) :
    h10Inner gradMap u (v - w) = h10Inner gradMap u v - h10Inner gradMap u w := by
  simp only [h10Inner_def, map_sub, inner_sub_right]

/-- Left scalar multiplication of `h10Inner`. -/
lemma h10Inner_smul_left (gradMap : V →ₗ[ℝ] H₁) (c : ℝ) (u v : V) :
    h10Inner gradMap (c • u) v = c * h10Inner gradMap u v := by
  simp only [h10Inner_def, map_smul, real_inner_smul_left]

/-- Right scalar multiplication of `h10Inner`. -/
lemma h10Inner_smul_right (gradMap : V →ₗ[ℝ] H₁) (c : ℝ) (u v : V) :
    h10Inner gradMap u (c • v) = c * h10Inner gradMap u v := by
  simp only [h10Inner_def, map_smul, real_inner_smul_right]

/-- Nonnegativity of `gradNorm`. -/
lemma gradNorm_nonneg (gradMap : V →ₗ[ℝ] H₁) (u : V) : 0 ≤ gradNorm gradMap u :=
  norm_nonneg _

/-- Zero value of `gradNorm`. -/
@[simp] lemma gradNorm_zero (gradMap : V →ₗ[ℝ] H₁) : gradNorm gradMap 0 = 0 := by
  simp only [gradNorm_def, map_zero, norm_zero]

/-- Homogeneity of `gradNorm`. -/
lemma gradNorm_smul (gradMap : V →ₗ[ℝ] H₁) (c : ℝ) (u : V) :
    gradNorm gradMap (c • u) = |c| * gradNorm gradMap u := by
  simp only [gradNorm_def, map_smul, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `gradNorm`. -/
lemma gradNorm_add_le (gradMap : V →ₗ[ℝ] H₁) (u v : V) :
    gradNorm gradMap (u + v) ≤ gradNorm gradMap u + gradNorm gradMap v := by
  simpa only [gradNorm_def, map_add] using norm_add_le (gradMap u) (gradMap v)

/-- Cauchy–Schwarz inequality for `h10Inner`. -/
lemma abs_h10Inner_le (gradMap : V →ₗ[ℝ] H₁) (u v : V) :
    |h10Inner gradMap u v| ≤ gradNorm gradMap u * gradNorm gradMap v :=
  abs_real_inner_le_norm _ _

/-- Predicate asserting that `C_p` is a valid Poincaré inequality constant:
$\|v\|_0 \le C_p \|\nabla v\|_0$ for all $v \in V$. -/
@[expose] def IsPoincareConst (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (C_p : ℝ) : Prop :=
  ∀ v : V, l2Norm valMap v ≤ C_p * gradNorm gradMap v

/-- Unfolding equivalence for `IsPoincareConst`. -/
@[simp] lemma isPoincareConst_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁) (C_p : ℝ) :
    IsPoincareConst valMap gradMap C_p ↔
      ∀ v : V, l2Norm valMap v ≤ C_p * gradNorm gradMap v := Iff.rfl

/-- Any open domain $\Omega \subseteq B(c, R) \subset \mathbb{R}^{n+1}$ satisfies the Poincaré
inequality on $W^{1,2}_0(\Omega)$ with constant $C_p = 2 R$. -/
theorem isPoincareConst_sobolev_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R) :
    IsPoincareConst (sobolevValueLM Omega) (sobolevGradLM Omega) (2 * R) := by
  intro v
  have h1 := sobolevValueLM_apply Omega v
  have h2 := sobolevGradLM_apply Omega v
  have h3 := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega v.2
  dsimp only [l2Norm, gradNorm]
  rw [h1, h2]
  exact h3

end SobolevForms

end Papers.arxiv_2306_03550
