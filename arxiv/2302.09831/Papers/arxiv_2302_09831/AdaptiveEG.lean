module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_09831.Defs

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Adaptive and Constant-Stepsize Extragradient+ Algorithms under Weak MVI

Formalization of Algorithm 1 (AdaptiveEG+), its hyperplane-projection and Fejér-descent analysis,
Theorem 3.1, constant-stepsize CEG+, Corollary 3.2, and the forward-backward-forward (FBF)
boundary remark from Pethick–Latafat–Patrinos–Fercoq–Cevher (`arXiv:2302.09831`).

## Main declarations

- Algorithm 1: `adaptiveEGStepSize`, `adaptiveEGStep`, `adaptiveEGSeq`, `adaptiveEGBarSeq`.
- Pointwise descent & hyperplane projection: `adaptiveEGHalfspace`, `adaptiveEGStep_half_mul_le`,
  `adaptiveEGStepSize_ge_of_ne`, `adaptiveEGStepSize_pos_of_ne`, `mem_zeroSet_of_idSubSmul_eq`,
  `adaptiveEGStep_eq_self_of_mem_adaptiveEGHalfspace`, `mem_adaptiveEGHalfspace_of_weakMVI`,
  `nearestPointProj_adaptiveEGHalfspace`, `adaptiveEGStep_eq_convexComb_proj`,
  `adaptiveEGStep_norm_sq_sub_le`, `adaptiveEGStep_fejer_sq`.
- Sequence convergence infrastructure: `fbOp_mapClusterPt_mem_zeroSet`,
  `tendsto_fbOp_sub_self_zero_of_limsup_lt`, `isBounded_fbOp_of_isFejerMonotone`,
  `exists_tendsto_of_isFejerMonotone_of_fbOp_sub`.
- Theorem 3.1 & `liminf` counterexample: `adaptiveEG_iInf_pos`, `isFejerMonotone_adaptiveEGSeq`,
  `adaptiveEG_min_residual_le_iInf`, `adaptiveEG_sublinear_rate_iInf`,
  `adaptiveEG_asymptotic_sublinear_liminf`, `summable_adaptiveEG_residual`,
  `tendsto_adaptiveEG_residual_zero`, `isBounded_adaptiveEGSeq`, `isBounded_adaptiveEGBarSeq`,
  `adaptiveEGBarSeq_mapClusterPt_mem_zeroSet`, `thm_main_struct_part1`,
  `tendsto_adaptiveEGBarSeq_sub_zero`, `thm_main_struct_part2`, `theorem3_1_liminf_counterexample`.
- CEG+, Corollary 3.2 & FBF boundary: `cegPlusStep`, `cegPlusSeq`, `cegPlusBarSeq`,
  `cegPlusStep_eq_adaptiveEGStep`, `cegPlusStep_ofFun_zero`, `cegPlusStep_singleton_zero`,
  `cegPlusStep_fbf`, `cegPlusStep_fejer_sq`, `one_add_two_mul_div_lt_two_mul_adaptiveEGStepSize`,
  `isFejerMonotone_cegPlusSeq`, `cor_constant_struct_rate`, `cor_constant_struct_part1`,
  `cor_constant_struct_part2`, `cor_constant_struct`, `cegPlus_fbf_boundary_rate`,
  `cegPlus_fbf_boundary_conv`.

## Source correspondence

- `TeX/Alg/WeakMintyStruct.tex`: `adaptiveEGStepSize`,
  `adaptiveEGStep`, `adaptiveEGSeq`, `adaptiveEGBarSeq`.
- `TeX/ICLRText/Supp/Proofs/StructProof.tex`: `adaptiveEGHalfspace`,
  `adaptiveEGStep_half_mul_le`, `adaptiveEGStep_eq_self_of_mem_adaptiveEGHalfspace`,
  `mem_adaptiveEGHalfspace_of_weakMVI`, `nearestPointProj_adaptiveEGHalfspace`,
  `adaptiveEGStep_eq_convexComb_proj`, `adaptiveEGStep_norm_sq_sub_le`, `adaptiveEGStep_fejer_sq`,
  `cegPlusStep_fejer_sq`.
- `TeX/ICLRText/Sections/Analysis.tex`:
  `adaptiveEG_min_residual_le_iInf`, `adaptiveEG_sublinear_rate_iInf`,
  `adaptiveEG_asymptotic_sublinear_liminf`, `thm_main_struct_part1`, `thm_main_struct_part2`,
  `theorem3_1_liminf_counterexample`.
- `TeX/Text/ConstStep.tex` (`\label{eq:iter:constant}`, FBF remark): `cegPlusStep`, `cegPlusSeq`,
  `cegPlusBarSeq`, `cegPlusStep_eq_adaptiveEGStep`, `cegPlusStep_ofFun_zero`, `cegPlusStep_fbf`,
  `cor_constant_struct_rate`, `cor_constant_struct_part1`, `cor_constant_struct_part2`,
  `cor_constant_struct`, `cegPlus_fbf_boundary_rate`, `cegPlus_fbf_boundary_conv`.

## Formalization Notes

In `TeX/ICLRText/Sections/Analysis.tex`, the
rate constant is stated as $\kappa = \liminf_{k\to\infty} \varepsilon_k$ for
$\varepsilon_k = \lambda_k(2-\lambda_k)(\delta_k + \gamma_k/2)^2$. Since $\liminf_{k\to\infty}$
ignores finitely many initial steps, the all-$m$ bound requires $\inf_{k \in \mathbb{N}}
\varepsilon_k > 0$ (`adaptiveEG_min_residual_le_iInf`), while $\liminf_{k\to\infty} \varepsilon_k$
governs the asymptotic rate (`adaptiveEG_asymptotic_sublinear_liminf`). A counterexample at $m = 0$
on $\mathbb{R}^2$ is verified in `theorem3_1_liminf_counterexample`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_09831

open MonotoneOperator

/-! ### Algorithm 1: AdaptiveEG+ -/

section AdaptiveEGDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adaptive stepsize $\alpha(z) = \delta/\gamma + \langle \bar z - z, H(\bar z) - H(z) \rangle /
\|H(\bar z) - H(z)\|^2$, with $\bar z = G_\gamma(z)$ and
$H = \mathrm{id} - \gamma F$. -/
noncomputable def adaptiveEGStepSize (A : H → Set H) (F : H → H) (γ δ : ℝ) (z : H) : ℝ :=
  let zBar := fbOp A F γ z
  let d := idSubSmul F γ zBar - idSubSmul F γ z
  δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2
theorem adaptiveEGStepSize_def (A : H → Set H) (F : H → H) (γ δ : ℝ) :
    adaptiveEGStepSize A F γ δ = fun z ↦
      let zBar := fbOp A F γ z; let d := idSubSmul F γ zBar - idSubSmul F γ z
      δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2 := rfl
@[simp, grind =] theorem adaptiveEGStepSize_apply (A : H → Set H) (F : H → H) (γ δ : ℝ)
    (z : H) : adaptiveEGStepSize A F γ δ z =
      let zBar := fbOp A F γ z; let d := idSubSmul F γ zBar - idSubSmul F γ z
      δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2 := rfl

/-- One iteration of Algorithm 1:
$z^+ = z + \lambda \alpha(z) (H(\bar z) - H(z))$. -/
noncomputable def adaptiveEGStep (A : H → Set H) (F : H → H) (lam γ δ : ℝ) (z : H) : H :=
  let zBar := fbOp A F γ z
  let d := idSubSmul F γ zBar - idSubSmul F γ z
  z + (lam * adaptiveEGStepSize A F γ δ z) • d
theorem adaptiveEGStep_def (A : H → Set H) (F : H → H) (lam γ δ : ℝ) :
    adaptiveEGStep A F lam γ δ = fun z ↦
      let zBar := fbOp A F γ z; let d := idSubSmul F γ zBar - idSubSmul F γ z
      z + (lam * adaptiveEGStepSize A F γ δ z) • d := rfl
@[simp, grind =] theorem adaptiveEGStep_apply (A : H → Set H) (F : H → H) (lam γ δ : ℝ)
    (z : H) : adaptiveEGStep A F lam γ δ z =
      let zBar := fbOp A F γ z; let d := idSubSmul F γ zBar - idSubSmul F γ z
      z + (lam * adaptiveEGStepSize A F γ δ z) • d := rfl

/-- Iterate sequence $(z^k)_{k \in \mathbb{N}}$ of Algorithm 1 starting at $z_0$ with parameter
sequences $\lambda, \gamma, \delta : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def adaptiveEGSeq (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ) (z₀ : H) :
    ℕ → H
  | 0 => z₀
  | k + 1 => adaptiveEGStep A F (lam k) (γ k) (δ k) (adaptiveEGSeq A F lam γ δ z₀ k)
theorem adaptiveEGSeq_def (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ) (z₀ : H) :
    ∀ k : ℕ, adaptiveEGSeq A F lam γ δ z₀ k = match k with
      | 0 => z₀
      | m + 1 => adaptiveEGStep A F (lam m) (γ m) (δ m) (adaptiveEGSeq A F lam γ δ z₀ m)
  | 0 => rfl
  | _ + 1 => rfl
@[simp, grind =] theorem adaptiveEGSeq_zero (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ)
    (z₀ : H) : adaptiveEGSeq A F lam γ δ z₀ 0 = z₀ := rfl
@[simp, grind =] theorem adaptiveEGSeq_succ (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ)
    (z₀ : H) (k : ℕ) : adaptiveEGSeq A F lam γ δ z₀ (k + 1) =
      adaptiveEGStep A F (lam k) (γ k) (δ k) (adaptiveEGSeq A F lam γ δ z₀ k) := rfl

/-- Forward-backward midpoint sequence $\bar z^k = G_{\gamma_k}(z^k)$ along `adaptiveEGSeq`. -/
noncomputable def adaptiveEGBarSeq (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ) (z₀ : H)
    (k : ℕ) : H := fbOp A F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)
theorem adaptiveEGBarSeq_def (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ) (z₀ : H) :
    adaptiveEGBarSeq A F lam γ δ z₀ = fun k ↦
      fbOp A F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k) := rfl
@[simp, grind =] theorem adaptiveEGBarSeq_apply (A : H → Set H) (F : H → H) (lam γ δ : ℕ → ℝ)
    (z₀ : H) (k : ℕ) :
    adaptiveEGBarSeq A F lam γ δ z₀ k = fbOp A F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k) := rfl

end AdaptiveEGDefs

/-! ### Pointwise Two-Point Descent and Hyperplane Projection (`StructProof.tex`) -/

section PointwiseDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Separating halfspace $D(z) = \{w \mid \langle H(z) - H(\bar z), \bar z - w \rangle \ge
(\delta / \gamma) \|H(z) - H(\bar z)\|^2\}$ from the hyperplane-projection proof of Algorithm 1. -/
noncomputable def adaptiveEGHalfspace (A : H → Set H) (F : H → H) (γ δ : ℝ) (z : H) : Set H :=
  let zBar := fbOp A F γ z
  {w : H | (δ / γ) * ‖idSubSmul F γ zBar - idSubSmul F γ z‖ ^ 2 ≤
    ⟪idSubSmul F γ z - idSubSmul F γ zBar, zBar - w⟫_ℝ}
theorem adaptiveEGHalfspace_def (A : H → Set H) (F : H → H) (γ δ : ℝ) (z : H) :
    adaptiveEGHalfspace A F γ δ z =
      let zBar := fbOp A F γ z
      {w : H | (δ / γ) * ‖idSubSmul F γ zBar - idSubSmul F γ z‖ ^ 2 ≤
        ⟪idSubSmul F γ z - idSubSmul F γ zBar, zBar - w⟫_ℝ} := rfl
@[simp, grind =]
theorem mem_adaptiveEGHalfspace_iff {A : H → Set H} {F : H → H} {γ δ : ℝ} {z w : H} :
    w ∈ adaptiveEGHalfspace A F γ δ z ↔
      (δ / γ) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 ≤
        ⟪idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z), fbOp A F γ z - w⟫_ℝ := Iff.rfl

private lemma adaptiveEG_inner_half_of_norm_sub_le {A : H → Set H} {F : H → H} {γ ν : ℝ}
    (hγ : 0 < γ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (z : H)
    (hlip : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ν * ‖fbOp A F γ z - z‖) :
    (1 / (1 + ν)) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 ≤
      ⟪fbOp A F γ z - z, idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z⟫_ℝ := by
  have hnorm : ‖γ • (F (fbOp A F γ z) - F z)‖ ≤ ν * ‖fbOp A F γ z - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le]; exact hlip
  simpa only [idSubSmul_apply, real_inner_comm] using
    inv_one_add_mul_norm_sub_sq_le_inner_of_norm_sub_le hν₀ hν₁ hnorm

/-- Lower bound on the stepsize numerator: under
$\gamma \|F(\bar z) - F(z)\| \le \|\bar z - z\|$,
$(1/2 + \delta / \gamma) \|d\|^2 \le \langle \bar z - z, d \rangle + (\delta / \gamma) \|d\|^2$. -/
theorem adaptiveEGStep_half_mul_le {A : H → Set H} {F : H → H} {γ : ℝ} (δ : ℝ) (z : H)
    (hγ : 0 < γ) (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖) :
    (1 / 2 + δ / γ) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 ≤
      ⟪fbOp A F γ z - z, idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z⟫_ℝ +
        (δ / γ) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 := by
  have hhalf := adaptiveEG_inner_half_of_norm_sub_le hγ zero_le_one le_rfl z
    (by simpa only [one_mul] using hlip_pt)
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at hhalf; linarith

/-- Lower bound $1/2 + \delta / \gamma \le \alpha(z)$ when $H(\bar z) - H(z) \ne 0$. -/
theorem adaptiveEGStepSize_ge_of_ne {A : H → Set H} {F : H → H} {γ : ℝ} (δ : ℝ) {z : H}
    (hγ : 0 < γ) (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖)
    (hd : idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z ≠ 0) :
    1 / 2 + δ / γ ≤ adaptiveEGStepSize A F γ δ z := by
  have hnum := adaptiveEGStep_half_mul_le δ z hγ hlip_pt
  have hdiv := (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hd))).mpr (by linarith :
    (1 / 2 : ℝ) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 ≤
      ⟪fbOp A F γ z - z, idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z⟫_ℝ)
  rw [adaptiveEGStepSize_apply]; dsimp only; linarith

/-- Strict positivity $0 < \alpha(z)$ when $H(\bar z) - H(z) \ne 0$ and $-\gamma / 2 < \delta$. -/
theorem adaptiveEGStepSize_pos_of_ne {A : H → Set H} {F : H → H} {γ : ℝ} (δ : ℝ) {z : H}
    (hγ : 0 < γ) (hδ_lo : -(γ / 2) < δ)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖)
    (hd : idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z ≠ 0) :
    0 < adaptiveEGStepSize A F γ δ z := by
  have hpos : 0 < 1 / 2 + δ / γ := by
    rw [show (1 / 2 : ℝ) + δ / γ = (γ / 2 + δ) / γ by field_simp [hγ.ne']]
    exact div_pos (by linarith) hγ
  exact hpos.trans_le (adaptiveEGStepSize_ge_of_ne δ hγ hlip_pt hd)

/-- Every halfspace `adaptiveEGHalfspace A F γ δ z` is nonempty. -/
theorem nonempty_adaptiveEGHalfspace (A : H → Set H) (F : H → H) (γ δ : ℝ) (z : H) :
    (adaptiveEGHalfspace A F γ δ z).Nonempty :=
  ⟨fbOp A F γ z + (δ / γ) • (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z), by
    rw [mem_adaptiveEGHalfspace_iff,
      show fbOp A F γ z - (fbOp A F γ z + (δ / γ) •
        (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z)) =
        -((δ / γ) • (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z)) by abel,
      show idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z) =
        -(idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z) by abel,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq]⟩

/-- Every halfspace `adaptiveEGHalfspace A F γ δ z` is closed. -/
theorem isClosed_adaptiveEGHalfspace (A : H → Set H) (F : H → H) (γ δ : ℝ) (z : H) :
    IsClosed (adaptiveEGHalfspace A F γ δ z) :=
  isClosed_le continuous_const (continuous_const.inner (continuous_const.sub continuous_id))

/-- Every halfspace `adaptiveEGHalfspace A F γ δ z` is convex. -/
theorem convex_adaptiveEGHalfspace (A : H → Set H) (F : H → H) (γ δ : ℝ) (z : H) :
    Convex ℝ (adaptiveEGHalfspace A F γ δ z) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_adaptiveEGHalfspace_iff] at hw₁ hw₂ ⊢
  set d0 := idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z); set zBar := fbOp A F γ z
  have hcomb : zBar - (a • w₁ + b • w₂) = a • (zBar - w₁) + b • (zBar - w₂) := by
    calc zBar - (a • w₁ + b • w₂) = (a + b) • zBar - (a • w₁ + b • w₂) := by rw [hab, one_smul]
      _ = a • (zBar - w₁) + b • (zBar - w₂) := by module
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hlin := add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
  rw [← add_mul, hab, one_mul] at hlin; exact hlin

private lemma mem_adaptiveEGHalfspace_iff_inner {A : H → Set H} {F : H → H} {γ δ : ℝ} {z w : H} :
    w ∈ adaptiveEGHalfspace A F γ δ z ↔
      (δ / γ) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 ≤
        ⟪idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z, w - fbOp A F γ z⟫_ℝ := by
  rw [mem_adaptiveEGHalfspace_iff,
    show idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z) =
      -(idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z) by abel,
    show fbOp A F γ z - w = -(w - fbOp A F γ z) by abel, inner_neg_left, inner_neg_right, neg_neg]

section HilbertPointwise

variable [CompleteSpace H]

/-- If $H(\bar z) - H(z) = 0$, then $\bar z \in \mathrm{zer}(A + F)$ and
`adaptiveEGStep A F lam γ δ z = z`. -/
theorem mem_zeroSet_of_idSubSmul_eq {A : H → Set H} (hA : IsMaximalMonotone A) (F : H → H)
    (lam : ℝ) {γ : ℝ} (δ : ℝ) {z : H} (hγ : 0 < γ)
    (hd : idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z = 0) :
    fbOp A F γ z ∈ zeroSet (structuredOp A F) ∧ adaptiveEGStep A F lam γ δ z = z := by
  have hmem := mem_structuredOp_fbOp hA F hγ z
  rw [show idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z) = 0 by rw [← neg_zero, ← hd]; abel,
    smul_zero] at hmem
  exact ⟨hmem, by simp only [adaptiveEGStep_apply, hd, smul_zero, add_zero]⟩

/-- If $z \in D(z)$ under $-\gamma / 2 < \delta$ and the two-point Lipschitz bound, then
$H(\bar z) - H(z) = 0$, $\bar z \in \mathrm{zer}(A + F)$, and `adaptiveEGStep A F lam γ δ z = z`.
-/
theorem adaptiveEGStep_eq_self_of_mem_adaptiveEGHalfspace {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {lam γ δ : ℝ} {z : H} (hγ : 0 < γ)
    (hδ_lo : -(γ / 2) < δ) (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖)
    (hz_mem : z ∈ adaptiveEGHalfspace A F γ δ z) :
    idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z = 0 ∧
      fbOp A F γ z ∈ zeroSet (structuredOp A F) ∧ adaptiveEGStep A F lam γ δ z = z := by
  rw [mem_adaptiveEGHalfspace_iff_inner] at hz_mem
  have hswap : ⟪idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z, z - fbOp A F γ z⟫_ℝ =
      -⟪fbOp A F γ z - z, idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z⟫_ℝ := by
    rw [show z - fbOp A F γ z = -(fbOp A F γ z - z) by abel, inner_neg_right, real_inner_comm]
  have hnum := adaptiveEGStep_half_mul_le δ z hγ hlip_pt
  have hcoef : 0 < 1 / 2 + δ / γ := by
    rw [show (1 / 2 : ℝ) + δ / γ = (γ / 2 + δ) / γ by field_simp [hγ.ne']]
    exact div_pos (by linarith) hγ
  have hnorm0 : ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hcoef
  have hd : idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
  exact ⟨hd, mem_zeroSet_of_idSubSmul_eq hA F lam δ hγ hd⟩

/-- Weak MVI containment: if `SatisfiesWeakMVIAt (structuredOp A F) ρ zStar`
and $\delta \le \rho$, then $z^\star \in D(z)$ (`adaptiveEGHalfspace A F γ δ z`). -/
theorem mem_adaptiveEGHalfspace_of_weakMVI {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {γ δ ρ : ℝ} (z : H) {zStar : H} (hγ : 0 < γ)
    (hmvi : SatisfiesWeakMVIAt (structuredOp A F) ρ zStar) (hδ_hi : δ ≤ ρ) :
    zStar ∈ adaptiveEGHalfspace A F γ δ z := by
  rw [mem_adaptiveEGHalfspace_iff]
  have hv := hmvi (mem_structuredOp_fbOp hA F hγ z)
  set d0 : H := idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), mul_pow, real_inner_smul_left] at hv
  have hmul := mul_le_mul_of_nonneg_left hv hγ.le
  rw [show γ * (ρ * ((γ⁻¹) ^ 2 * ‖d0‖ ^ 2)) = (ρ / γ) * ‖d0‖ ^ 2 by field_simp [hγ.ne'],
    show γ * (γ⁻¹ * ⟪d0, fbOp A F γ z - zStar⟫_ℝ) = ⟪d0, fbOp A F γ z - zStar⟫_ℝ by
      field_simp [hγ.ne'], norm_sub_rev] at hmul
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ_hi hγ.le)
    (sq_nonneg _)).trans hmul

/-- Nearest-point projection formula onto `adaptiveEGHalfspace`: under $-\gamma / 2 < \delta$ and
the two-point Lipschitz bound, `Metric.nearestPointProj D z = z + α(z) • (H(zBar) - H(z))`. -/
theorem nearestPointProj_adaptiveEGHalfspace (A : H → Set H) (F : H → H) {γ δ : ℝ} (z : H)
    (hγ : 0 < γ) (hδ_lo : -(γ / 2) < δ)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖) :
    Metric.nearestPointProj (adaptiveEGHalfspace A F γ δ z) z =
      z + adaptiveEGStepSize A F γ δ z • (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z) := by
  set D := adaptiveEGHalfspace A F γ δ z; set zBar := fbOp A F γ z
  set d := idSubSmul F γ zBar - idSubSmul F γ z; set α := adaptiveEGStepSize A F γ δ z
  set p := z + α • d
  rcases eq_or_ne d 0 with hd | hd
  · have hz_mem : z ∈ D := by
      rw [mem_adaptiveEGHalfspace_iff_inner, show idSubSmul F γ zBar - idSubSmul F γ z = d from rfl,
        hd, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left]
    simpa only [p, hd, smul_zero, add_zero] using Metric.nearestPointProj_of_mem hz_mem
  · have hα_pos : 0 < α := adaptiveEGStepSize_pos_of_ne δ hγ hδ_lo hlip_pt hd
    have hnorm_ne : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
    have hdp_eq : ⟪d, p - zBar⟫_ℝ = (δ / γ) * ‖d‖ ^ 2 := by
      have hα_eq : α = δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2 := rfl
      have hswap : ⟪d, zBar - z⟫_ℝ = ⟪zBar - z, d⟫_ℝ := real_inner_comm _ _
      rw [show p - zBar = -(zBar - z) + α • d by dsimp only [p]; abel, inner_add_right,
        inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hswap, hα_eq]
      field_simp [hnorm_ne]; ring
    have hp_mem : p ∈ D := mem_adaptiveEGHalfspace_iff_inner.mpr hdp_eq.ge
    have hcone : -(α • d) ∈ VariationalAnalysis.convexNormalCone D p := by
      refine ⟨hp_mem, fun w hw ↦ ?_⟩
      rw [mem_adaptiveEGHalfspace_iff_inner] at hw
      rw [inner_neg_left, real_inner_smul_left,
        show ⟪d, w - p⟫_ℝ = ⟪d, w - zBar⟫_ℝ - (δ / γ) * ‖d‖ ^ 2 by
          rw [show w - p = (w - zBar) - (p - zBar) by abel, inner_sub_right, hdp_eq], neg_nonpos]
      exact mul_nonneg hα_pos.le (sub_nonneg.mpr hw)
    have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      (nonempty_adaptiveEGHalfspace A F γ δ z) (isClosed_adaptiveEGHalfspace A F γ δ z)
      (convex_adaptiveEGHalfspace A F γ δ z) hp_mem).mp hcone
    rwa [show p + -(α • d) = z by dsimp only [p]; abel] at hproj

/-- Relaxation interpretation (`StructProof.tex`):
`adaptiveEGStep A F lam γ δ z = (1 - lam) • z + lam • Metric.nearestPointProj D z`. -/
theorem adaptiveEGStep_eq_convexComb_proj (A : H → Set H) (F : H → H) (lam : ℝ) {γ δ : ℝ}
    (z : H) (hγ : 0 < γ) (hδ_lo : -(γ / 2) < δ)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖) :
    adaptiveEGStep A F lam γ δ z =
      (1 - lam) • z + lam • Metric.nearestPointProj (adaptiveEGHalfspace A F γ δ z) z := by
  rw [nearestPointProj_adaptiveEGHalfspace A F z hγ hδ_lo hlip_pt, adaptiveEGStep_apply,
    smul_add, smul_smul, sub_smul, one_smul]
  abel_nf

private lemma weakMVI_inner_bar_le {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H}
    {γ δ ρ : ℝ} (z zStar : H) (hγ : 0 < γ)
    (hmvi : SatisfiesWeakMVIAt (structuredOp A F) ρ zStar) (hδ_hi : δ ≤ ρ) :
    ⟪fbOp A F γ z - zStar, idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z⟫_ℝ ≤
      -(δ / γ) * ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 := by
  have hzStar := mem_adaptiveEGHalfspace_iff_inner.mp
    (mem_adaptiveEGHalfspace_of_weakMVI hA z hγ hmvi hδ_hi)
  rw [show fbOp A F γ z - zStar = -(zStar - fbOp A F γ z) by abel, inner_neg_left,
    real_inner_comm]
  linarith

/-- Intermediate one-step descent (`\label{eq:Fejer}`, line 1):
$\|z^+ - z^\star\|^2 \le \|z - z^\star\|^2 - \lambda(2-\lambda)\alpha(z)^2 \|H(\bar z) - H(z)\|^2$.
-/
theorem adaptiveEGStep_norm_sq_sub_le {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H}
    {lam γ δ ρ : ℝ} {z zStar : H} (hγ : 0 < γ)
    (hmvi : SatisfiesWeakMVIAt (structuredOp A F) ρ zStar)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖)
    (hδ_hi : δ ≤ ρ) (hδ_lo : -(γ / 2) < δ) (hlam : lam ∈ Set.Ioo 0 2) :
    ‖adaptiveEGStep A F lam γ δ z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 -
        lam * (2 - lam) * adaptiveEGStepSize A F γ δ z ^ 2 *
          ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 := by
  set zBar := fbOp A F γ z; set d := idSubSmul F γ zBar - idSubSmul F γ z
  set α := adaptiveEGStepSize A F γ δ z
  rcases eq_or_ne d 0 with hd | hd
  · rw [adaptiveEGStep_apply]; dsimp only
    rw [show idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z = d from rfl, hd, smul_zero,
      add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  · have hα_pos : 0 < α := adaptiveEGStepSize_pos_of_ne δ hγ hδ_lo hlip_pt hd
    have hnorm_ne : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
    have hzBar_inner := weakMVI_inner_bar_le hA z zStar hγ hmvi hδ_hi
    have hz_zBar_inner : ⟪z - zBar, d⟫_ℝ = -(α - δ / γ) * ‖d‖ ^ 2 := by
      have hα_eq : α = δ / γ + ⟪zBar - z, d⟫_ℝ / ‖d‖ ^ 2 := rfl
      rw [show z - zBar = -(zBar - z) by abel, inner_neg_left]
      field_simp [hnorm_ne] at hα_eq ⊢; linarith
    have hinner : ⟪z - zStar, d⟫_ℝ ≤ -α * ‖d‖ ^ 2 := by
      rw [show ⟪z - zStar, d⟫_ℝ = ⟪z - zBar, d⟫_ℝ + ⟪zBar - zStar, d⟫_ℝ by
        rw [← inner_add_left, sub_add_sub_cancel]]; linarith
    have hstep_diff : adaptiveEGStep A F lam γ δ z - zStar = (z - zStar) + (lam * α) • d := by
      rw [adaptiveEGStep_apply]; change z + (lam * α) • d - zStar = (z - zStar) + (lam * α) • d
      abel
    rw [hstep_diff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_pos hlam.1 hα_pos).le,
      real_inner_smul_right]
    nlinarith [mul_pos hlam.1 hα_pos, hinner]

/-- **One-step Fejér descent lemma (`\label{eq:Fejer}`, line 2)**: using only the two-point
Lipschitz condition $\gamma \|F(\bar z) - F(z)\| \le \|\bar z - z\|$,
$\|z^+ - z^\star\|^2 \le \|z - z^\star\|^2 - \lambda(2-\lambda)
\frac{(\delta + \gamma / 2)^2}{\gamma^2} \|H(\bar z) - H(z)\|^2$. -/
theorem adaptiveEGStep_fejer_sq {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H}
    {lam γ δ ρ : ℝ} {z zStar : H} (hγ : 0 < γ)
    (hmvi : SatisfiesWeakMVIAt (structuredOp A F) ρ zStar)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖)
    (hδ_hi : δ ≤ ρ) (hδ_lo : -(γ / 2) < δ) (hlam : lam ∈ Set.Ioo 0 2) :
    ‖adaptiveEGStep A F lam γ δ z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 -
        lam * (2 - lam) * (δ + γ / 2) ^ 2 / γ ^ 2 *
          ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 := by
  have h1 := adaptiveEGStep_norm_sq_sub_le hA hγ hmvi hlip_pt hδ_hi hδ_lo hlam
  set d := idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z
  rcases eq_or_ne d 0 with hd | hd
  · simpa only [d, hd, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] using h1
  · have hge : (δ + γ / 2) / γ ≤ adaptiveEGStepSize A F γ δ z :=
      (show (1 / 2 : ℝ) + δ / γ = (δ + γ / 2) / γ by field_simp [hγ.ne']; ring) ▸
        adaptiveEGStepSize_ge_of_ne δ hγ hlip_pt hd
    have hlow_pos : 0 < (δ + γ / 2) / γ := div_pos (by linarith) hγ
    have hlam_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam.1.le (sub_nonneg.mpr hlam.2.le)
    have hsq_le : ((δ + γ / 2) / γ) ^ 2 ≤ adaptiveEGStepSize A F γ δ z ^ 2 := by nlinarith
    have hprod_le : lam * (2 - lam) * ((δ + γ / 2) / γ) ^ 2 * ‖d‖ ^ 2 ≤
        lam * (2 - lam) * adaptiveEGStepSize A F γ δ z ^ 2 * ‖d‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hlam_nn) (sq_nonneg _)
    rw [show lam * (2 - lam) * (δ + γ / 2) ^ 2 / γ ^ 2 =
      lam * (2 - lam) * ((δ + γ / 2) / γ) ^ 2 by ring]
    linarith

end HilbertPointwise

end PointwiseDescent

/-! ### Reusable Sequence Residual, Cluster-Point, and Strong-Convergence Infrastructure -/

section SequenceInfrastructure

private lemma lip_pt_of_lipschitzWith {H : Type*} [NormedAddCommGroup H] {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {γ ν : ℝ} (hγ : 0 ≤ γ) (hγL : γ * (L : ℝ) ≤ ν) (x y : H) :
    γ * ‖F x - F y‖ ≤ ν * ‖x - y‖ := by
  have hF_dist : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul x y
  calc γ * ‖F x - F y‖ ≤ γ * ((L : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hF_dist hγ
    _ = (γ * (L : ℝ)) * ‖x - y‖ := by ring
    _ ≤ ν * ‖x - y‖ := mul_le_mul_of_nonneg_right hγL (norm_nonneg _)

private lemma telescoping_min_sq_le (u r : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hu_nonneg : ∀ k, 0 ≤ u k) (hstep : ∀ k, κ * r k ≤ u k - u (k + 1)) (m : ℕ) :
    (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ r ≤
      (1 / (κ * ((m : ℝ) + 1))) * u 0 := by
  let rMin : ℝ := (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ r
  have hsum_step : ∑ k ∈ Finset.range (m + 1), κ * r k ≤ u 0 - u (m + 1) :=
    (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (Finset.sum_range_sub' u (m + 1))
  have hsum_min : κ * ((m : ℝ) + 1) * rMin ≤ ∑ k ∈ Finset.range (m + 1), κ * r k := by
    rw [show κ * ((m : ℝ) + 1) * rMin = ∑ _k ∈ Finset.range (m + 1), κ * rMin by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le r hk) hκ.le
  have hden : 0 < κ * ((m : ℝ) + 1) := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hden]; linarith [hu_nonneg (m + 1)]

private lemma fejer_of_sq_sub_le {H : Type*} [NormedAddCommGroup H]
    {SStar : Set H} {z : ℕ → H}
    (hstep : ∀ zStar ∈ SStar, ∀ k, ‖z (k + 1) - zStar‖ ^ 2 ≤ ‖z k - zStar‖ ^ 2) :
    Metric.IsFejerMonotone SStar z := Metric.isFejerMonotone_iff.mpr fun zStar hzStar k ↦ by
  rw [dist_eq_norm, dist_eq_norm]; have hsq := hstep zStar hzStar k
  nlinarith [norm_nonneg (z (k + 1) - zStar), norm_nonneg (z k - zStar)]

private lemma summable_and_tendsto_residual_of_fejer_sq (u r : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hu_nonneg : ∀ k, 0 ≤ u k) (hr_nonneg : ∀ k, 0 ≤ r k)
    (hstep : ∀ k, κ * r k ^ 2 ≤ u k - u (k + 1)) :
    Summable (fun k ↦ r k ^ 2) ∧ Tendsto r atTop (𝓝 0) := by
  obtain ⟨hsum_prod, -, -⟩ := quasi_fejer_additive (u := u) (b := fun k ↦ κ * r k ^ 2)
    (ε := fun _ ↦ 0) hu_nonneg (fun k ↦ mul_nonneg hκ.le (sq_nonneg _)) (fun _ ↦ le_rfl)
    (fun k ↦ by linarith [hstep k]) summable_zero
  have hsum : Summable (fun k ↦ r k ^ 2) := (hsum_prod.mul_left κ⁻¹).congr fun k ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact ⟨hsum, hsqrt.congr fun k ↦ Real.sqrt_sq (hr_nonneg k)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every strong cluster point `zBarLim` of $k \mapsto G_{\gamma_k}(z^k)$ belongs to
$\mathrm{zer}(A + F)$ when $A$ is maximally monotone, $F$ is Lipschitz, $\gamma_k > 0$, and
$\|H_k(G_{\gamma_k}(z^k)) - H_k(z^k)\| / \gamma_k \to 0$. -/
theorem fbOp_mapClusterPt_mem_zeroSet [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {γ : ℕ → ℝ} {z : ℕ → H} (hγ : ∀ k, 0 < γ k)
    (hres : Tendsto (fun k ↦
      ‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖ / γ k)
      atTop (𝓝 0))
    {zBarLim : H} (hcl : MapClusterPt zBarLim atTop (fun k ↦ fbOp A F (γ k) (z k))) :
    zBarLim ∈ zeroSet (structuredOp A F) := by
  obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
  let zBar : ℕ → H := fun k ↦ fbOp A F (γ k) (z k)
  let w : ℕ → H := fun k ↦ (γ k)⁻¹ • (idSubSmul F (γ k) (z k) - idSubSmul F (γ k) (zBar k))
  let u : ℕ → H := fun k ↦ w k - F (zBar k)
  have hu_mem : ∀ k, u k ∈ A (zBar k) := fun k ↦
    mem_structuredOp_iff_sub.mp (mem_structuredOp_fbOp hA F (hγ k) (z k))
  have hw_norm_lim : Tendsto (fun k ↦ ‖w (φ k)‖) atTop (𝓝 0) :=
    (hres.comp hφ.tendsto_atTop).congr fun k ↦ by
      dsimp only [w, Function.comp_def]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ (φ k)).le),
        norm_sub_rev (idSubSmul F (γ (φ k)) (z (φ k))) _, inv_mul_eq_div]
  have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 (-F zBarLim)) := by
    dsimp only [u]
    simpa only [zero_sub, Function.comp_def] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr hw_norm_lim).sub
        ((hF.continuous.tendsto zBarLim).comp hlim)
  rw [mem_zeroSet_structuredOp_iff]
  refine hA.mem_of_monotone fun y v hv ↦ ge_of_tendsto
    ((hlim.sub tendsto_const_nhds).inner (hu_lim.sub tendsto_const_nhds))
    (Eventually.of_forall fun k ↦ hA.isSetMonotone (hu_mem (φ k)) hv)

/-- Under $\limsup_{k\to\infty} \gamma_k < 1 / L$ and vanishing residual
$\|H_k(G_{\gamma_k}(z^k)) - H_k(z^k)\| / \gamma_k \to 0$, $\|G_{\gamma_k}(z^k) - z^k\| \to 0$. -/
theorem tendsto_fbOp_sub_self_zero_of_limsup_lt {A : H → Set H} {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hL : 0 < (L : ℝ)) {γ : ℕ → ℝ} {z : ℕ → H}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ 1 / (L : ℝ))
    (hγ_limsup : Filter.limsup γ atTop < 1 / (L : ℝ))
    (hres : Tendsto (fun k ↦
      ‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖ / γ k)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖fbOp A F (γ k) (z k) - z k‖) atTop (𝓝 0) := by
  let M : ℝ := (Filter.limsup γ atTop + 1 / (L : ℝ)) / 2
  have hev_lt : ∀ᶠ k in atTop, γ k < M :=
    eventually_lt_of_limsup_lt (by dsimp [M]; linarith) (isBoundedUnder_of ⟨1 / (L : ℝ), hγ_le⟩)
  have h1mML_pos : 0 < 1 - M * (L : ℝ) := by
    have hML : M * (L : ℝ) < 1 := (lt_div_iff₀ hL).mp
      (by simpa only [one_div] using (show M < 1 / (L : ℝ) by dsimp [M]; linarith))
    linarith
  have hd_zero : Tendsto (fun k ↦
      ‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_mul] using hres.mul_const (1 / (L : ℝ)))
    calc ‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖
        = (‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) -
            idSubSmul F (γ k) (z k)‖ / γ k) * γ k := by field_simp [(hγ_pos k).ne']
      _ ≤ (‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖ / γ k) *
            (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (hγ_le k) (div_nonneg (norm_nonneg _) (hγ_pos k).le)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hd_zero.const_mul (1 / (1 - M * (L : ℝ))))
  filter_upwards [hev_lt] with k hk
  have hlow := one_sub_mul_norm_sub_le_of_norm_sub_le (hγ_pos k).le
    (lip_pt_of_lipschitzWith hF (hγ_pos k).le le_rfl (fbOp A F (γ k) (z k)) (z k))
  simp only [← idSubSmul_apply] at hlow
  have hlow' : (1 - M * (L : ℝ)) * ‖fbOp A F (γ k) (z k) - z k‖ ≤
      ‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖ :=
    (mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (norm_nonneg _)).trans hlow
  rwa [one_div, inv_mul_eq_div, le_div_iff₀' h1mML_pos]

/-- Boundedness of $k \mapsto G_{\gamma_k}(z^k)$ whenever $(z^k)$ is Fejér monotone relative
to a nonempty $S^\star \subseteq \mathrm{zer}(A + F)$ and $(\gamma_k)$ is bounded above. -/
theorem isBounded_fbOp_of_isFejerMonotone [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {SStar : Set H} (hSStar_ne : SStar.Nonempty)
    (hSStar_sub : SStar ⊆ zeroSet (structuredOp A F)) {γ : ℕ → ℝ} {z : ℕ → H}
    (hfejer : Metric.IsFejerMonotone SStar z) (hγ_pos : ∀ k, 0 < γ k)
    (hγ_bdd : BddAbove (Set.range γ)) :
    Bornology.IsBounded (Set.range (fun k ↦ fbOp A F (γ k) (z k))) := by
  obtain ⟨zStar, hzStar⟩ := hSStar_ne; obtain ⟨M, hM⟩ := hγ_bdd
  refine (Metric.isBounded_closedBall (x := zStar)
    (r := (1 + max 0 M * (L : ℝ)) * ‖z 0 - zStar‖)).subset ?_
  rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]
  have hfb := norm_fbOp_sub_le hA hF (hγ_pos k) (hSStar_sub hzStar) (z := z k)
  have hfejer_k : ‖z k - zStar‖ ≤ ‖z 0 - zStar‖ := by
    simpa only [dist_eq_norm] using hfejer.dist_le_of_le hzStar (Nat.zero_le k)
  have hγM := (hM (Set.mem_range_self k)).trans (le_max_right 0 M)
  have h1M_nn : 0 ≤ 1 + max 0 M * (L : ℝ) := by positivity
  exact hfb.trans ((mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg])
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hfejer_k h1M_nn))

/-- Strong convergence criterion in finite-dimensional Hilbert spaces: if $(z^k)$ is Fejér
monotone relative to $S^\star = \mathrm{zer}(A + F) \ne \varnothing$, $(\gamma_k)$ is positive and
bounded above, $\|H_k(\bar z^k) - H_k(z^k)\| / \gamma_k \to 0$, and $\|\bar z^k - z^k\| \to 0$,
then $(z^k)$ and $(\bar z^k)$ converge strongly to a common $z^\star \in \mathrm{zer}(A + F)$. -/
theorem exists_tendsto_of_isFejerMonotone_of_fbOp_sub [FiniteDimensional ℝ H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {SStar : Set H} (hSStar : SStar = zeroSet (structuredOp A F)) (hSStar_ne : SStar.Nonempty)
    {γ : ℕ → ℝ} {z : ℕ → H} (hfejer : Metric.IsFejerMonotone SStar z)
    (hγ_pos : ∀ k, 0 < γ k) (hγ_bdd : BddAbove (Set.range γ))
    (hres : Tendsto (fun k ↦
      ‖idSubSmul F (γ k) (fbOp A F (γ k) (z k)) - idSubSmul F (γ k) (z k)‖ / γ k)
      atTop (𝓝 0))
    (hdiff : Tendsto (fun k ↦ ‖fbOp A F (γ k) (z k) - z k‖) atTop (𝓝 0)) :
    ∃ zStar ∈ zeroSet (structuredOp A F),
      Tendsto z atTop (𝓝 zStar) ∧ Tendsto (fun k ↦ fbOp A F (γ k) (z k)) atTop (𝓝 zStar) := by
  let zBar : ℕ → H := fun k ↦ fbOp A F (γ k) (z k)
  obtain ⟨zStar, -, φ, hφ, hbar_lim⟩ := tendsto_subseq_of_bounded
    (isBounded_fbOp_of_isFejerMonotone hA hF hSStar_ne hSStar.subset hfejer hγ_pos hγ_bdd)
    fun k ↦ Set.mem_range_self k
  have hzStar_zero : zStar ∈ zeroSet (structuredOp A F) :=
    fbOp_mapClusterPt_mem_zeroSet hA hF hγ_pos hres (hbar_lim.mapClusterPt.of_comp hφ.tendsto_atTop)
  have hdiff_vec : Tendsto (fun k ↦ zBar k - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  have hz_sub_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 zStar) := by
    have hlim' := hbar_lim.sub (hdiff_vec.comp hφ.tendsto_atTop); dsimp only [zBar] at hlim'
    simpa only [sub_zero, Function.comp_def, sub_sub_cancel] using hlim'
  obtain ⟨l, -, hl⟩ := hfejer.exists_tendsto_dist (hSStar ▸ hzStar_zero)
  have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop)
    (by simpa only [dist_self, Function.comp_def] using tendsto_iff_dist_tendsto_zero.mp hz_sub_lim)
  have hz_lim : Tendsto z atTop (𝓝 zStar) := tendsto_iff_dist_tendsto_zero.mpr (hl0 ▸ hl)
  exact ⟨zStar, hzStar_zero, hz_lim,
    by simpa only [add_zero, add_sub_cancel] using hz_lim.add hdiff_vec⟩

end SequenceInfrastructure

/-! ### Theorem 3.1 and `liminf` Discrepancy Counterexample -/

section Theorem31

private lemma adaptiveEG_eps_bounds {L ρ : ℝ} {lam γ δ : ℕ → ℝ} (hL : 0 < L)
    (hρ : -(1 / (2 * L)) < ρ) (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
    (hγ : ∀ k, γ k ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / L))
    (hδ : ∀ k, δ k ∈ Set.Ioc (-(γ k / 2)) ρ) :
    (∀ k, 0 < lam k * (2 - lam k) ∧ lam k * (2 - lam k) ≤ 1) ∧
    (∀ k, 0 < δ k + γ k / 2 ∧ δ k + γ k / 2 ≤ ρ + 1 / (2 * L)) ∧
    (∀ k, 0 < lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 ∧
      lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 ≤ (ρ + 1 / (2 * L)) ^ 2) := by
  have hinv_pos : 0 < 1 / (2 * L) := div_pos zero_lt_one (mul_pos zero_lt_two hL)
  have hb_pos : 0 < ρ + 1 / (2 * L) := by linarith
  have hlam_bd : ∀ k, 0 < lam k * (2 - lam k) ∧ lam k * (2 - lam k) ≤ 1 := fun k ↦
    ⟨mul_pos (hlam k).1 (sub_pos.mpr (hlam k).2), by nlinarith [sq_nonneg (lam k - 1)]⟩
  have hδγ_bd : ∀ k, 0 < δ k + γ k / 2 ∧ δ k + γ k / 2 ≤ ρ + 1 / (2 * L) := fun k ↦ by
    have hle := (hγ k).2; have heq : (1 / L) / 2 = 1 / (2 * L) := by ring
    exact ⟨by linarith [(hδ k).1], by linarith [(hδ k).2]⟩
  refine ⟨hlam_bd, hδγ_bd, fun k ↦ ⟨mul_pos (hlam_bd k).1 (sq_pos_of_pos (hδγ_bd k).1), ?_⟩⟩
  exact (mul_le_mul (hlam_bd k).2 (by nlinarith [(hδγ_bd k).1, (hδγ_bd k).2, hb_pos])
    (sq_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Positivity of $\inf_{k \in \mathbb{N}} \varepsilon_k$ and $\liminf_{k \to \infty} \varepsilon_k$
for $\varepsilon_k = \lambda_k(2-\lambda_k)(\delta_k + \gamma_k/2)^2$ under Theorem 3.1. -/
theorem adaptiveEG_iInf_pos {L : ℝ≥0} {ρ : ℝ} {lam γ δ : ℕ → ℝ} (hL : 0 < (L : ℝ))
    (hρ : -(1 / (2 * (L : ℝ))) < ρ) (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
    (hγ : ∀ k, γ k ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ)))
    (hδ : ∀ k, δ k ∈ Set.Ioc (-(γ k / 2)) ρ)
    (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop)
    (hδγ_liminf : 0 < Filter.liminf (fun k ↦ δ k + γ k / 2) atTop) :
    0 < ⨅ k : ℕ, lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 ∧
      0 < Filter.liminf (fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2) atTop := by
  let ε : ℕ → ℝ := fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2
  obtain ⟨hlam_bd, hδγ_bd, hε_bd⟩ := adaptiveEG_eps_bounds hL hρ hlam hγ hδ
  let c₁ : ℝ := Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop / 2
  let c₂ : ℝ := Filter.liminf (fun k ↦ δ k + γ k / 2) atTop / 2
  have hev_eps : ∀ᶠ k in atTop, c₁ * c₂ ^ 2 ≤ ε k := by
    filter_upwards [eventually_lt_of_lt_liminf (half_lt_self hlam_liminf)
      (isBoundedUnder_of ⟨0, fun k ↦ (hlam_bd k).1.le⟩),
      eventually_lt_of_lt_liminf (half_lt_self hδγ_liminf)
        (isBoundedUnder_of ⟨0, fun k ↦ (hδγ_bd k).1.le⟩)] with k hk₁ hk₂
    have hc₂ : 0 ≤ c₂ := (half_pos hδγ_liminf).le; have hk₂' : c₂ ≤ δ k + γ k / 2 := hk₂.le
    exact mul_le_mul hk₁.le (by nlinarith : c₂ ^ 2 ≤ (δ k + γ k / 2) ^ 2)
      (sq_nonneg _) (hlam_bd k).1.le
  have hc_pos : 0 < c₁ * c₂ ^ 2 :=
    mul_pos (half_pos hlam_liminf) (sq_pos_of_pos (half_pos hδγ_liminf))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_eps
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨(lt_min ((Finset.lt_inf'_iff hne).mpr fun k _ ↦ (hε_bd k).1) hc_pos).trans_le
    (le_ciInf fun k ↦ ?_), hc_pos.trans_le
      (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun k ↦ (hε_bd k).2) hev_eps)⟩
  by_cases hk : k ≤ N
  · exact (min_le_left _ _).trans (Finset.inf'_le ε (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · exact (min_le_right _ _).trans (hN k (Nat.le_of_not_ge hk))

section AdaptiveEGGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
  (hL : 0 < (L : ℝ)) {SStar : Set H} {ρ : ℝ} (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
  {lam γ δ : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
  (hγ : ∀ k, γ k ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ)))
  (hδ : ∀ k, δ k ∈ Set.Ioc (-(γ k / 2)) ρ)

include hA hF hL hmvi hlam hγ hδ

private lemma adaptiveEGSeq_step_fejer_sq (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar) (k : ℕ) :
    ‖adaptiveEGSeq A F lam γ δ z₀ (k + 1) - zStar‖ ^ 2 ≤
      ‖adaptiveEGSeq A F lam γ δ z₀ k - zStar‖ ^ 2 -
        lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 / (γ k) ^ 2 *
          ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
            idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 := by
  have hγ_pos : 0 < γ k := (le_max_left 0 (-2 * ρ)).trans_lt (hγ k).1
  have hγL : γ k * (L : ℝ) ≤ 1 := (le_div_iff₀ hL).mp (by simpa only [one_div] using (hγ k).2)
  have hlip_pt := lip_pt_of_lipschitzWith hF hγ_pos.le hγL
    (fbOp A F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)) (adaptiveEGSeq A F lam γ δ z₀ k)
  rw [one_mul] at hlip_pt; rw [adaptiveEGSeq_succ, adaptiveEGBarSeq_apply]
  exact adaptiveEGStep_fejer_sq hA hγ_pos (hmvi.at hzStar) hlip_pt (hδ k).2 (hδ k).1 (hlam k)

/-- Fejér monotonicity of `adaptiveEGSeq` relative to `SStar` in any real Hilbert space. -/
theorem isFejerMonotone_adaptiveEGSeq (z₀ : H) :
    Metric.IsFejerMonotone SStar (adaptiveEGSeq A F lam γ δ z₀) := by
  refine fejer_of_sq_sub_le fun zStar hzStar k ↦ ?_
  have hstep := adaptiveEGSeq_step_fejer_sq hA hF hL hmvi hlam hγ hδ z₀ hzStar k
  have hlam_nn : 0 ≤ lam k * (2 - lam k) := mul_nonneg (hlam k).1.le (sub_nonneg.mpr (hlam k).2.le)
  have hdrop : 0 ≤ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 / (γ k) ^ 2 *
      ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 := by positivity
  linarith

/-- Boundedness of the iterate sequence `adaptiveEGSeq` in any real Hilbert space. -/
theorem isBounded_adaptiveEGSeq (z₀ : H) :
    Bornology.IsBounded (Set.range (adaptiveEGSeq A F lam γ δ z₀)) :=
  (isFejerMonotone_adaptiveEGSeq hA hF hL hmvi hlam hγ hδ z₀).isBounded_range hmvi.nonempty

/-- Boundedness of the forward-backward sequence `adaptiveEGBarSeq` in any real Hilbert space. -/
theorem isBounded_adaptiveEGBarSeq (z₀ : H) :
    Bornology.IsBounded (Set.range (adaptiveEGBarSeq A F lam γ δ z₀)) := by
  simpa only [adaptiveEGBarSeq_def] using isBounded_fbOp_of_isFejerMonotone hA hF hmvi.nonempty
    hmvi.subset_zeroSet (isFejerMonotone_adaptiveEGSeq hA hF hL hmvi hlam hγ hδ z₀)
    (fun k ↦ (le_max_left 0 (-2 * ρ)).trans_lt (hγ k).1)
    ⟨1 / (L : ℝ), by rintro _ ⟨k, rfl⟩; exact (hγ k).2⟩

private lemma adaptiveEGSeq_step_iInf_fejer (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar) (k : ℕ) :
    (⨅ j : ℕ, lam j * (2 - lam j) * (δ j + γ j / 2) ^ 2) * ((1 / (γ k) ^ 2) *
        ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
          idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2) ≤
      ‖adaptiveEGSeq A F lam γ δ z₀ k - zStar‖ ^ 2 -
        ‖adaptiveEGSeq A F lam γ δ z₀ (k + 1) - zStar‖ ^ 2 := by
  let ε : ℕ → ℝ := fun j ↦ lam j * (2 - lam j) * (δ j + γ j / 2) ^ 2
  have hbdd : BddBelow (Set.range ε) := ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ mul_nonneg
    (mul_nonneg (hlam j).1.le (sub_nonneg.mpr (hlam j).2.le)) (sq_nonneg _)⟩
  have hstep := adaptiveEGSeq_step_fejer_sq hA hF hL hmvi hlam hγ hδ z₀ hzStar k
  have hmul := mul_le_mul_of_nonneg_right (ciInf_le hbdd k) (show 0 ≤ (1 / (γ k) ^ 2) *
    ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
      idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 by positivity)
  have heq : ε k * ((1 / (γ k) ^ 2) * ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
      idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2) =
    lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 / (γ k) ^ 2 *
      ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 := by dsimp only [ε]; ring
  linarith

section AdaptiveEGConvergence

variable (hρ : -(1 / (2 * (L : ℝ))) < ρ)
  (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop)
  (hδγ_liminf : 0 < Filter.liminf (fun k ↦ δ k + γ k / 2) atTop)

include hρ hlam_liminf hδγ_liminf

/-- Repaired finite-horizon sublinear rate for Algorithm 1, using
$\kappa = \inf_{j \in \mathbb{N}} \lambda_j(2-\lambda_j)(\delta_j + \gamma_j/2)^2 > 0$. -/
theorem adaptiveEG_min_residual_le_iInf (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar) (m : ℕ) :
    (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun k ↦
      (1 / (γ k) ^ 2) *
        ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
          idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2) ≤
      (1 / ((⨅ j : ℕ, lam j * (2 - lam j) * (δ j + γ j / 2) ^ 2) * ((m : ℝ) + 1))) *
        ‖z₀ - zStar‖ ^ 2 :=
  telescoping_min_sq_le (fun k ↦ ‖adaptiveEGSeq A F lam γ δ z₀ k - zStar‖ ^ 2) _
    (adaptiveEG_iInf_pos hL hρ hlam hγ hδ hlam_liminf hδγ_liminf).1 (fun _ ↦ sq_nonneg _)
    (adaptiveEGSeq_step_iInf_fejer hA hF hL hmvi hlam hγ hδ z₀ hzStar) m

/-- Existential form of the repaired sublinear rate `adaptiveEG_min_residual_le_iInf`. -/
theorem adaptiveEG_sublinear_rate_iInf (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar) (m : ℕ) :
    ∃ k ≤ m, (1 / (γ k) ^ 2) *
      ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 ≤
      (1 / ((⨅ j : ℕ, lam j * (2 - lam j) * (δ j + γ j / 2) ^ 2) * ((m : ℝ) + 1))) *
        ‖z₀ - zStar‖ ^ 2 := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf'
    (⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ : (Finset.range (m + 1)).Nonempty)
    (fun k ↦ (1 / (γ k) ^ 2) * ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
      idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hkeq ▸
    adaptiveEG_min_residual_le_iInf hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf z₀ hzStar m⟩

/-- Asymptotic sublinear rate with `liminf`: for every $\kappa' \in (0, \liminf \varepsilon_k)$,
eventually in $m$ the minimum squared residual over $k \le m$ is at most
$\|z_0 - z^\star\|^2 / (\kappa' (m + 1))$. -/
theorem adaptiveEG_asymptotic_sublinear_liminf (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar)
    {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo 0
      (Filter.liminf (fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2) atTop)) :
    ∀ᶠ m in atTop,
      (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun k ↦
        (1 / (γ k) ^ 2) *
          ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
            idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2) ≤
        (1 / (κ' * ((m : ℝ) + 1))) * ‖z₀ - zStar‖ ^ 2 := by
  let ε : ℕ → ℝ := fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2
  have hε_pos : ∀ k, 0 < ε k := fun k ↦
    mul_pos (mul_pos (hlam k).1 (sub_pos.mpr (hlam k).2)) (sq_pos_of_pos (by linarith [(hδ k).1]))
  have hlim_pos := (adaptiveEG_iInf_pos hL hρ hlam hγ hδ hlam_liminf hδγ_liminf).2
  let κ'' : ℝ := (κ' + Filter.liminf ε atTop) / 2
  have hκ''_pos : 0 < κ'' := by dsimp [κ'']; linarith [hκ'.1, hlim_pos]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf
    (show κ'' < Filter.liminf ε atTop by dsimp [κ'']; linarith [hκ'.2])
    (isBoundedUnder_of ⟨0, fun k ↦ (hε_pos k).le⟩))
  obtain ⟨M, hM⟩ := exists_nat_gt (κ'' * (N : ℝ) / (κ'' - κ'))
  rw [eventually_atTop]; refine ⟨max N M, fun m hm ↦ ?_⟩
  have hNm : N ≤ m := (le_max_left N M).trans hm
  have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right N M).trans hm
  let r : ℕ → ℝ := fun k ↦ (1 / (γ k) ^ 2) *
    ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
      idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2
  let rMin : ℝ := (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ r
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by positivity
  have hrMin_nn : 0 ≤ rMin := Finset.le_inf' _ _ fun k _ ↦ hr_nn k
  have htel : ∑ k ∈ Finset.Ico N (m + 1), κ'' * r k ≤ ‖z₀ - zStar‖ ^ 2 := by
    calc ∑ k ∈ Finset.Ico N (m + 1), κ'' * r k
        ≤ ∑ k ∈ Finset.Ico N (m + 1), ε k * r k := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (hN k (Finset.mem_Ico.mp hk).1).le (hr_nn k)
      _ ≤ ∑ k ∈ Finset.range (m + 1), ε k * r k := Finset.sum_le_sum_of_subset_of_nonneg
          (by rw [← Nat.Ico_zero_eq_range]; exact Finset.Ico_subset_Ico_left (Nat.zero_le N))
          (fun k _ _ ↦ mul_nonneg (hε_pos k).le (hr_nn k))
      _ ≤ ∑ k ∈ Finset.range (m + 1), (‖adaptiveEGSeq A F lam γ δ z₀ k - zStar‖ ^ 2 -
            ‖adaptiveEGSeq A F lam γ δ z₀ (k + 1) - zStar‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ by
          have hst := adaptiveEGSeq_step_fejer_sq hA hF hL hmvi hlam hγ hδ z₀ hzStar k
          have heq : ε k * r k = lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2 / (γ k) ^ 2 *
              ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
                idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 := by
            dsimp only [ε, r]; ring
          linarith
      _ ≤ ‖z₀ - zStar‖ ^ 2 := by
          rw [Finset.sum_range_sub' (fun k ↦ ‖adaptiveEGSeq A F lam γ δ z₀ k - zStar‖ ^ 2)
            (m + 1), adaptiveEGSeq_zero]
          linarith [sq_nonneg ‖adaptiveEGSeq A F lam γ δ z₀ (m + 1) - zStar‖]
  have hsum_low : ((m + 1 - N : ℕ) : ℝ) * (κ'' * rMin) ≤
      ∑ k ∈ Finset.Ico N (m + 1), κ'' * r k := by
    rw [← nsmul_eq_mul, ← Nat.card_Ico N (m + 1), ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le r (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)) hκ''_pos.le
  have hcast_eq : ((m + 1 - N : ℕ) : ℝ) = (m : ℝ) + 1 - (N : ℝ) := by
    rw [Nat.cast_sub (hNm.trans (Nat.le_succ m)), Nat.cast_succ]
  have hdiff : 0 < κ'' - κ' := by dsimp [κ'']; linarith [hκ'.2]
  have hmul := (div_lt_iff₀ hdiff).mp (hM.trans_le hMm)
  have hcoef_cmp : κ' * ((m : ℝ) + 1) ≤ κ'' * ((m : ℝ) + 1 - (N : ℝ)) := by
    have hrew : κ'' * ((m : ℝ) + 1 - (N : ℝ)) - κ' * ((m : ℝ) + 1) =
        (m : ℝ) * (κ'' - κ') - κ'' * (N : ℝ) + (κ'' - κ') := by ring
    linarith
  have hκ'_den : 0 < κ' * ((m : ℝ) + 1) := mul_pos hκ'.1 (by positivity)
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hκ'_den]
  exact (mul_le_mul_of_nonneg_right hcoef_cmp hrMin_nn).trans
    ((show κ'' * ((m : ℝ) + 1 - (N : ℝ)) * rMin = ((m + 1 - N : ℕ) : ℝ) * (κ'' * rMin) by
      rw [hcast_eq]; ring).le.trans (hsum_low.trans htel))

private lemma adaptiveEG_residual_sum_and_zero (z₀ : H) :
    Summable (fun k ↦ (‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
      idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ / γ k) ^ 2) ∧
      Tendsto (fun k ↦ ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ / γ k) atTop (𝓝 0) := by
  obtain ⟨zStar, hzStar⟩ := hmvi.nonempty
  let r : ℕ → ℝ := fun k ↦ ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
    idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ / γ k
  exact summable_and_tendsto_residual_of_fejer_sq
    (fun k ↦ ‖adaptiveEGSeq A F lam γ δ z₀ k - zStar‖ ^ 2) r
    (adaptiveEG_iInf_pos hL hρ hlam hγ hδ hlam_liminf hδγ_liminf).1 (fun _ ↦ sq_nonneg _)
    (fun k ↦ div_nonneg (norm_nonneg _) ((le_max_left 0 (-2 * ρ)).trans_lt (hγ k).1).le)
    fun k ↦ by
      have hs := adaptiveEGSeq_step_iInf_fejer hA hF hL hmvi hlam hγ hδ z₀ hzStar k
      rwa [show 1 / (γ k) ^ 2 * ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 = r k ^ 2 by
        dsimp only [r]; ring] at hs

/-- Summability of squared scaled residuals for `adaptiveEGSeq` in any real Hilbert space. -/
theorem summable_adaptiveEG_residual (z₀ : H) :
    Summable (fun k ↦
      ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2 / (γ k) ^ 2) :=
  (adaptiveEG_residual_sum_and_zero hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf z₀).1.congr
    fun k ↦ by rw [div_pow]

/-- Vanishing of the scaled residual
$\|H_k(\bar z^k) - H_k(z^k)\| / \gamma_k \to 0$ for `adaptiveEGSeq` in any real Hilbert space. -/
theorem tendsto_adaptiveEG_residual_zero (z₀ : H) :
    Tendsto (fun k ↦
      ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ / γ k) atTop (𝓝 0) :=
  (adaptiveEG_residual_sum_and_zero hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf z₀).2

/-- **Theorem 3.1, Part 1 (general Hilbert space)**: every strong cluster point of
`adaptiveEGBarSeq` belongs to $\mathrm{zer}(A + F)$. -/
theorem adaptiveEGBarSeq_mapClusterPt_mem_zeroSet (z₀ : H) {zBarLim : H}
    (hcl : MapClusterPt zBarLim atTop (adaptiveEGBarSeq A F lam γ δ z₀)) :
    zBarLim ∈ zeroSet (structuredOp A F) :=
  fbOp_mapClusterPt_mem_zeroSet hA hF (fun k ↦ (le_max_left 0 (-2 * ρ)).trans_lt (hγ k).1)
    (tendsto_adaptiveEG_residual_zero hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf z₀)
    (by simpa only [adaptiveEGBarSeq_def] using hcl)

/-- Asymptotic vanishing $\|\bar z^k - z^k\| \to 0$ when $\limsup_{k\to\infty} \gamma_k < 1 / L$
in any real Hilbert space. -/
theorem tendsto_adaptiveEGBarSeq_sub_zero (hγ_limsup : Filter.limsup γ atTop < 1 / (L : ℝ))
    (z₀ : H) :
    Tendsto (fun k ↦
      ‖adaptiveEGBarSeq A F lam γ δ z₀ k - adaptiveEGSeq A F lam γ δ z₀ k‖) atTop (𝓝 0) :=
  tendsto_fbOp_sub_self_zero_of_limsup_lt hF hL
    (fun k ↦ (le_max_left 0 (-2 * ρ)).trans_lt (hγ k).1) (fun k ↦ (hγ k).2) hγ_limsup
    (tendsto_adaptiveEG_residual_zero hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf z₀)

end AdaptiveEGConvergence

end AdaptiveEGGeneral

section AdaptiveEGFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
  (hL : 0 < (L : ℝ)) {SStar : Set H} {ρ : ℝ} (hρ : -(1 / (2 * (L : ℝ))) < ρ)
  (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ) {lam γ δ : ℕ → ℝ}
  (hlam : ∀ k, lam k ∈ Set.Ioo 0 2)
  (hγ : ∀ k, γ k ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ)))
  (hδ : ∀ k, δ k ∈ Set.Ioc (-(γ k / 2)) ρ)
  (hlam_liminf : 0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop)
  (hδγ_liminf : 0 < Filter.liminf (fun k ↦ δ k + γ k / 2) atTop)

include hA hF hL hρ hmvi hlam hγ hδ hlam_liminf hδγ_liminf

/-- **Theorem 3.1, Part 1**: in a finite-dimensional real
inner product space, `adaptiveEGBarSeq` is bounded, has at least one cluster point, and every
cluster point belongs to $\mathrm{zer}(A + F)$. -/
theorem thm_main_struct_part1 (z₀ : H) :
    Bornology.IsBounded (Set.range (adaptiveEGBarSeq A F lam γ δ z₀)) ∧
      {zBarLim | MapClusterPt zBarLim atTop (adaptiveEGBarSeq A F lam γ δ z₀)}.Nonempty ∧
      ∀ zBarLim, MapClusterPt zBarLim atTop (adaptiveEGBarSeq A F lam γ δ z₀) →
        zBarLim ∈ zeroSet (structuredOp A F) := by
  have hbdd := isBounded_adaptiveEGBarSeq hA hF hL hmvi hlam hγ hδ z₀
  obtain ⟨zBarLim, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  exact ⟨hbdd, ⟨zBarLim, hlim.mapClusterPt.of_comp hφ.tendsto_atTop⟩, fun _ hcl ↦
    adaptiveEGBarSeq_mapClusterPt_mem_zeroSet hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf
      z₀ hcl⟩

/-- **Theorem 3.1, Part 2**: in a finite-dimensional real inner
product space, if $\limsup_{k\to\infty} \gamma_k < 1 / L$ and $\mathcal{S}^\star =
\mathrm{zer}(A + F)$, then both `adaptiveEGSeq` and `adaptiveEGBarSeq` converge to a common
$z^\star \in \mathrm{zer}(A + F)$. -/
theorem thm_main_struct_part2 (hγ_limsup : Filter.limsup γ atTop < 1 / (L : ℝ))
    (hSStar : SStar = zeroSet (structuredOp A F)) (z₀ : H) :
    ∃ zStar ∈ zeroSet (structuredOp A F),
      Tendsto (adaptiveEGSeq A F lam γ δ z₀) atTop (𝓝 zStar) ∧
      Tendsto (adaptiveEGBarSeq A F lam γ δ z₀) atTop (𝓝 zStar) := by
  simpa only [adaptiveEGBarSeq_def] using exists_tendsto_of_isFejerMonotone_of_fbOp_sub hA hF
    hSStar hmvi.nonempty (isFejerMonotone_adaptiveEGSeq hA hF hL hmvi hlam hγ hδ z₀)
    (fun k ↦ (le_max_left 0 (-2 * ρ)).trans_lt (hγ k).1)
    ⟨1 / (L : ℝ), by rintro _ ⟨k, rfl⟩; exact (hγ k).2⟩
    (tendsto_adaptiveEG_residual_zero hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf z₀)
    (tendsto_adaptiveEGBarSeq_sub_zero hA hF hL hmvi hlam hγ hδ hρ hlam_liminf hδγ_liminf
      hγ_limsup z₀)

end AdaptiveEGFiniteDim

/-- Counterexample showing that replacing $\inf_{j \in \mathbb{N}} \varepsilon_j$ by
$\kappa_{\mathrm{lim}} = \liminf_{k\to\infty} \varepsilon_k$ in the finite-horizon sublinear rate
of Theorem 3.1 fails at $m = 0$ on $\mathbb{R}^2$. -/
theorem theorem3_1_liminf_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ≥0) (ρ : ℝ)
      (SStar : Set (EuclideanSpace ℝ (Fin 2))) (lam γ δ : ℕ → ℝ)
      (z₀ zStar : EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ LipschitzWith L F ∧ 0 < (L : ℝ) ∧ -(1 / (2 * (L : ℝ))) < ρ ∧
      SatisfiesWeakMVI (structuredOp A F) SStar ρ ∧
      (∀ k, lam k ∈ Set.Ioo 0 2) ∧
      (∀ k, γ k ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ))) ∧
      (∀ k, δ k ∈ Set.Ioc (-(γ k / 2)) ρ) ∧
      0 < Filter.liminf (fun k ↦ lam k * (2 - lam k)) atTop ∧
      0 < Filter.liminf (fun k ↦ δ k + γ k / 2) atTop ∧
      zStar ∈ SStar ∧
      let κLim := Filter.liminf (fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2) atTop
      ¬ ((Finset.range 1).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos 0)⟩ (fun k ↦
          (1 / (γ k) ^ 2) *
            ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
              idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2) ≤
        (1 / (κLim * ((0 : ℕ) + 1))) * ‖z₀ - zStar‖ ^ 2) := by
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let L : ℝ≥0 := 1; let ρ : ℝ := 1; let SStar : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  let lam : ℕ → ℝ := fun _ ↦ 1; let γ : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 10 else 1
  let δ : ℕ → ℝ := fun _ ↦ 1; let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ := by
    refine ⟨⟨0, Set.mem_singleton 0⟩, fun z hz ↦ ?_, fun _ hz z v hv ↦ ?_⟩
    · subst hz; rw [mem_zeroSet_structuredOp_iff, mem_ofFun_iff]
      simp only [F, Pi.zero_apply, id_eq, neg_zero]
    · subst hz; rw [mem_structuredOp_iff] at hv; obtain ⟨u, hu, rfl⟩ := hv
      rw [mem_ofFun_iff] at hu; subst hu
      simp only [Pi.zero_apply, zero_add, sub_zero, ρ, F, id_eq, real_inner_self_eq_norm_sq,
        one_mul, le_refl]
  have hγ_mem : ∀ k, γ k ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ)) := fun k ↦ by
    rw [show max 0 (-2 * ρ) = 0 by norm_num [ρ], show 1 / (L : ℝ) = 1 by norm_num [L]]
    by_cases hk : k = 0 <;> simp only [γ, hk, ↓reduceIte, Set.mem_Ioc] <;> constructor <;> norm_num
  have hδ_mem : ∀ k, δ k ∈ Set.Ioc (-(γ k / 2)) ρ := fun k ↦ by
    by_cases hk : k = 0 <;> simp only [γ, δ, hk, ↓reduceIte, ρ, Set.mem_Ioc] <;>
      constructor <;> norm_num
  have hδγ_lim : Filter.liminf (fun k ↦ δ k + γ k / 2) atTop = 3 / 2 := by
    rw [Filter.liminf_congr (show (fun k ↦ δ k + γ k / 2) =ᶠ[atTop] fun _ ↦ (3 / 2 : ℝ) from
      eventually_atTop.mpr ⟨1, fun k hk ↦ by
        simp only [δ, γ, Nat.one_le_iff_ne_zero.mp hk, ↓reduceIte]; norm_num⟩),
      Filter.liminf_const]
  have hκ_lim : Filter.liminf (fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2) atTop =
      9 / 4 := by
    rw [Filter.liminf_congr (show (fun k ↦ lam k * (2 - lam k) * (δ k + γ k / 2) ^ 2) =ᶠ[atTop]
      fun _ ↦ (9 / 4 : ℝ) from eventually_atTop.mpr ⟨1, fun k hk ↦ by
        simp only [lam, δ, γ, Nat.one_le_iff_ne_zero.mp hk, ↓reduceIte]; norm_num⟩),
      Filter.liminf_const]
  refine ⟨A, F, L, ρ, SStar, lam, γ, δ, z₀, 0, isMaximalMonotone_zero, LipschitzWith.id,
    by norm_num [L], by norm_num [L, ρ], hmvi, fun _ ↦ ⟨by norm_num, by norm_num⟩, hγ_mem,
    hδ_mem, by simp [lam], by rw [hδγ_lim]; norm_num, Set.mem_singleton 0, ?_⟩
  dsimp only; rw [hκ_lim]
  have hz₀_sq : ‖z₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [z₀]
  have hbar0 : adaptiveEGBarSeq A F lam γ δ z₀ 0 = (9 / 10 : ℝ) • z₀ := by
    rw [adaptiveEGBarSeq_apply, adaptiveEGSeq_zero]; dsimp only [A, F, γ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, fbOp_zero id (by norm_num : (0 : ℝ) < 1 / 10) z₀,
      id_eq, show (9 / 10 : ℝ) = 1 - 1 / 10 by norm_num, sub_smul, one_smul]
  have hres0 : (1 / (γ 0) ^ 2) *
      ‖idSubSmul F (γ 0) (adaptiveEGBarSeq A F lam γ δ z₀ 0) -
        idSubSmul F (γ 0) (adaptiveEGSeq A F lam γ δ z₀ 0)‖ ^ 2 = 81 / 100 := by
    rw [adaptiveEGSeq_zero, hbar0]; simp only [γ, ↓reduceIte, idSubSmul_apply, F, id_eq]
    have hrew : ((9 / 10 : ℝ) • z₀ - (1 / 10 : ℝ) • (9 / 10 : ℝ) • z₀) -
        (z₀ - (1 / 10 : ℝ) • z₀) = (-9 / 100 : ℝ) • z₀ := by
      have hc : (9 / 10 : ℝ) - 1 / 10 * (9 / 10) - (1 - 1 / 10) = -9 / 100 := by norm_num
      rw [← hc]; module
    rw [hrew, norm_smul, Real.norm_of_nonpos (by norm_num), mul_pow, hz₀_sq]; norm_num
  have hinf0 : (Finset.range 1).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos 0)⟩ (fun k ↦
      (1 / (γ k) ^ 2) * ‖idSubSmul F (γ k) (adaptiveEGBarSeq A F lam γ δ z₀ k) -
        idSubSmul F (γ k) (adaptiveEGSeq A F lam γ δ z₀ k)‖ ^ 2) = 81 / 100 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_range.mpr zero_lt_one)).trans_eq hres0)
      (Finset.le_inf' _ _ fun k hk ↦ (Nat.lt_one_iff.mp (Finset.mem_range.mp hk) ▸ hres0).ge)
  rw [hinf0, sub_zero, hz₀_sq]; norm_num

end Theorem31

/-! ### Constant-Stepsize Variant CEG+ (`\label{eq:iter:constant}`, `ConstStep.tex`) -/

section ConstantStepDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- One step of CEG+:
$z^+ = z + \bar\alpha (H(\bar z) - H(z))$ where $\bar z = G_\gamma(z)$ and
$H = \mathrm{id} - \gamma F$. -/
noncomputable def cegPlusStep (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z : H) : H :=
  z + αBar • (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z)
theorem cegPlusStep_def (A : H → Set H) (F : H → H) (γ αBar : ℝ) :
    cegPlusStep A F γ αBar = fun z ↦
      z + αBar • (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z) := rfl
@[simp, grind =] theorem cegPlusStep_apply (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z : H) :
    cegPlusStep A F γ αBar z = z + αBar • (idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z) := rfl

/-- Iterate sequence $(z^k)_{k \in \mathbb{N}}$ of CEG+ starting at
$z_0$ with constant stepsizes $\gamma$ and $\bar\alpha$. -/
noncomputable def cegPlusSeq (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => cegPlusStep A F γ αBar (cegPlusSeq A F γ αBar z₀ k)
theorem cegPlusSeq_def (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H) :
    ∀ k : ℕ, cegPlusSeq A F γ αBar z₀ k = match k with
      | 0 => z₀
      | m + 1 => cegPlusStep A F γ αBar (cegPlusSeq A F γ αBar z₀ m)
  | 0 => rfl
  | _ + 1 => rfl
@[simp, grind =] theorem cegPlusSeq_zero (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H) :
    cegPlusSeq A F γ αBar z₀ 0 = z₀ := rfl
@[simp, grind =] theorem cegPlusSeq_succ (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H)
    (k : ℕ) : cegPlusSeq A F γ αBar z₀ (k + 1) =
      cegPlusStep A F γ αBar (cegPlusSeq A F γ αBar z₀ k) := rfl

/-- Forward-backward midpoint sequence $\bar z^k = G_\gamma(z^k)$ along `cegPlusSeq`. -/
noncomputable def cegPlusBarSeq (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H)
    (k : ℕ) : H := fbOp A F γ (cegPlusSeq A F γ αBar z₀ k)
theorem cegPlusBarSeq_def (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H) :
    cegPlusBarSeq A F γ αBar z₀ = fun k ↦ fbOp A F γ (cegPlusSeq A F γ αBar z₀ k) := rfl
@[simp, grind =] theorem cegPlusBarSeq_apply (A : H → Set H) (F : H → H) (γ αBar : ℝ) (z₀ : H)
    (k : ℕ) : cegPlusBarSeq A F γ αBar z₀ k = fbOp A F γ (cegPlusSeq A F γ αBar z₀ k) := rfl

/-- Algebraic reduction to Tseng's forward-backward-forward (FBF) update at $\bar\alpha = 1$:
`cegPlusStep A F γ 1 z = fbOp A F γ z + γ • F z - γ • F (fbOp A F γ z)`. -/
theorem cegPlusStep_fbf (A : H → Set H) (F : H → H) (γ : ℝ) (z : H) :
    cegPlusStep A F γ 1 z = fbOp A F γ z + γ • F z - γ • F (fbOp A F γ z) := by
  rw [cegPlusStep_apply, one_smul, idSubSmul_apply, idSubSmul_apply]; abel

end ConstantStepDefs

section ConstantStepLinks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence with Algorithm 1 (`ConstStep.tex`): for $\bar\alpha \in (0, 1 + 2\delta/\gamma)$
and $\gamma \|F(\bar z) - F(z)\| \le \|\bar z - z\|$, `cegPlusStep A F γ αBar z` equals
`adaptiveEGStep A F lam γ δ z` for some $\lambda \in (0, 2)$. -/
theorem cegPlusStep_eq_adaptiveEGStep {A : H → Set H} {F : H → H} {γ δ αBar : ℝ} (z : H)
    (hγ : 0 < γ) (hδ_lo : -(γ / 2) < δ)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ‖fbOp A F γ z - z‖)
    (hα : αBar ∈ Set.Ioo 0 (1 + 2 * δ / γ)) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 2,
      cegPlusStep A F γ αBar z = adaptiveEGStep A F lam γ δ z := by
  classical
  set d := idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z
  set α := adaptiveEGStepSize A F γ δ z
  by_cases hd : d = 0
  · refine ⟨1, ⟨zero_lt_one, one_lt_two⟩, ?_⟩
    simp only [cegPlusStep_apply, adaptiveEGStep_apply, d, hd, smul_zero, add_zero]
  · have hα_pos : 0 < α := adaptiveEGStepSize_pos_of_ne δ hγ hδ_lo hlip_pt hd
    have hge : 1 / 2 + δ / γ ≤ α := adaptiveEGStepSize_ge_of_ne δ hγ hlip_pt hd
    have h2α : 1 + 2 * δ / γ ≤ 2 * α := by
      linarith [show (2 : ℝ) * δ / γ = 2 * (δ / γ) by ring]
    refine ⟨αBar / α, ⟨div_pos hα.1 hα_pos, (div_lt_iff₀ hα_pos).mpr (hα.2.trans_le h2α)⟩, ?_⟩
    rw [cegPlusStep_apply, adaptiveEGStep_apply,
      show idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z = d from rfl,
      show adaptiveEGStepSize A F γ δ z = α from rfl]
    dsimp only; rw [div_mul_cancel₀ αBar hα_pos.ne']

/-- Unconstrained specialization ($A = \mathrm{ofFun}\ 0$): CEG+ reduces to
`\eqref{eq:eg+}` (`z ↦ z - (αBar * γ) • F (z - γ • F z)`). -/
theorem cegPlusStep_ofFun_zero [CompleteSpace H] (F : H → H) {γ : ℝ} (hγ : 0 < γ)
    (αBar : ℝ) (z : H) :
    cegPlusStep (ofFun (0 : H → H)) F γ αBar z = z - (αBar * γ) • F (z - γ • F z) := by
  rw [cegPlusStep_apply, fbOp_zero F hγ z, idSubSmul_apply, idSubSmul_apply,
    show ((z - γ • F z) - γ • F (z - γ • F z)) - (z - γ • F z) =
      -(γ • F (z - γ • F z)) by abel, smul_neg, smul_smul, ← sub_eq_add_neg]

/-- Unconstrained specialization ($A = \text{fun } \_ \mapsto \{0\}$): CEG+ reduces to
`\eqref{eq:eg+}`. -/
theorem cegPlusStep_singleton_zero [CompleteSpace H] (F : H → H) {γ : ℝ} (hγ : 0 < γ)
    (αBar : ℝ) (z : H) :
    cegPlusStep (fun _ : H ↦ {(0 : H)}) F γ αBar z = z - (αBar * γ) • F (z - γ • F z) := by
  rw [show (fun _ : H ↦ {(0 : H)}) = ofFun (0 : H → H) from
    funext fun x ↦ (ofFun_def (0 : H → H) x).symm]
  exact cegPlusStep_ofFun_zero F hγ αBar z

/-- Strict inequality $1 + 2\delta/\gamma < 2 \alpha(z)$ from the FBF remark (`ConstStep.tex`)
when $\gamma < 1 / L$ and $H(\bar z) - H(z) \ne 0$. -/
theorem one_add_two_mul_div_lt_two_mul_adaptiveEGStepSize {A : H → Set H} {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hL : 0 < (L : ℝ)) {γ δ : ℝ} (z : H) (hγ_pos : 0 < γ)
    (hγ_lt : γ < 1 / (L : ℝ)) (hd : idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z ≠ 0) :
    1 + 2 * δ / γ < 2 * adaptiveEGStepSize A F γ δ z := by
  have hγL_lt : γ * (L : ℝ) < 1 := (lt_div_iff₀ hL).mp (by simpa only [one_div] using hγ_lt)
  have hcoc := adaptiveEG_inner_half_of_norm_sub_le hγ_pos (mul_nonneg hγ_pos.le L.coe_nonneg)
    hγL_lt.le z (lip_pt_of_lipschitzWith hF hγ_pos.le le_rfl (fbOp A F γ z) z)
  have hhalf_lt : (1 / 2 : ℝ) < 1 / (1 + γ * (L : ℝ)) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
  have hsq_pos : 0 < ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hdiv_lt : 1 / 2 < ⟪fbOp A F γ z - z, idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z⟫_ℝ /
      ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 :=
    (lt_div_iff₀ hsq_pos).mpr ((mul_lt_mul_of_pos_right hhalf_lt hsq_pos).trans_le hcoc)
  rw [adaptiveEGStepSize_apply]; dsimp only
  linarith [show (2 : ℝ) * δ / γ = 2 * (δ / γ) by ring]

/-- Unified one-step Fejér descent for `cegPlusStep`: under
$\gamma \|F(\bar z) - F(z)\| \le \nu \|\bar z - z\|$ with $\nu \in [0, 1]$, $\delta \le \rho$, and
$0 \le \bar\alpha$, $\|z^+ - z^\star\|^2 \le \|z - z^\star\|^2 -
\bar\alpha \bigl(\frac{2}{1 + \nu} + \frac{2\delta}{\gamma} - \bar\alpha\bigr)
\|H(\bar z) - H(z)\|^2$. -/
theorem cegPlusStep_fejer_sq [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {γ δ ρ αBar ν : ℝ} {z zStar : H} (hγ : 0 < γ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hmvi : SatisfiesWeakMVIAt (structuredOp A F) ρ zStar)
    (hlip_pt : γ * ‖F (fbOp A F γ z) - F z‖ ≤ ν * ‖fbOp A F γ z - z‖)
    (hδ_hi : δ ≤ ρ) (hα₀ : 0 ≤ αBar) :
    ‖cegPlusStep A F γ αBar z - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 -
        αBar * (2 / (1 + ν) + 2 * δ / γ - αBar) *
          ‖idSubSmul F γ (fbOp A F γ z) - idSubSmul F γ z‖ ^ 2 := by
  set zBar := fbOp A F γ z; set d := idSubSmul F γ zBar - idSubSmul F γ z
  have hcoc := adaptiveEG_inner_half_of_norm_sub_le hγ hν₀ hν₁ z hlip_pt
  have hzBar_inner := weakMVI_inner_bar_le hA z zStar hγ hmvi hδ_hi
  have hz_zBar_inner : ⟪z - zBar, d⟫_ℝ ≤ -(1 / (1 + ν)) * ‖d‖ ^ 2 := by
    rw [show z - zBar = -(zBar - z) by abel, inner_neg_left]; linarith
  have hinner : ⟪z - zStar, d⟫_ℝ ≤ -(1 / (1 + ν) + δ / γ) * ‖d‖ ^ 2 := by
    rw [show ⟪z - zStar, d⟫_ℝ = ⟪z - zBar, d⟫_ℝ + ⟪zBar - zStar, d⟫_ℝ by
      rw [← inner_add_left, sub_add_sub_cancel]]; linarith
  have hstep_diff : cegPlusStep A F γ αBar z - zStar = (z - zStar) + αBar • d := by
    rw [cegPlusStep_apply]; abel
  rw [hstep_diff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα₀, real_inner_smul_right,
    show (2 : ℝ) / (1 + ν) + 2 * δ / γ = 2 * (1 / (1 + ν) + δ / γ) by ring]
  nlinarith [hα₀, hinner]

end ConstantStepLinks

/-! ### Corollary 3.2 and FBF Boundary Case -/

section Corollary32

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma cegPlusSeq_step_fejer_sq_of_le [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {SStar : Set H} {ρ γ δ αBar ν : ℝ} (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    (hγ_pos : 0 < γ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hγL_le : γ * (L : ℝ) ≤ ν)
    (hδ_hi : δ ≤ ρ) (hα₀ : 0 ≤ αBar) (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar) (k : ℕ) :
    αBar * (2 / (1 + ν) + 2 * δ / γ - αBar) *
        ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
          idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ ^ 2 ≤
      ‖cegPlusSeq A F γ αBar z₀ k - zStar‖ ^ 2 -
        ‖cegPlusSeq A F γ αBar z₀ (k + 1) - zStar‖ ^ 2 := by
  have hlip_pt := lip_pt_of_lipschitzWith hF hγ_pos.le hγL_le
    (fbOp A F γ (cegPlusSeq A F γ αBar z₀ k)) (cegPlusSeq A F γ αBar z₀ k)
  have hfejer := cegPlusStep_fejer_sq hA hγ_pos hν₀ hν₁ (hmvi.at hzStar) hlip_pt hδ_hi hα₀
  rw [← cegPlusSeq_succ, ← cegPlusBarSeq_apply] at hfejer
  linarith

private lemma cegPlus_summable_and_res_zero_of_kappa [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F)
    {SStar : Set H} {ρ γ δ αBar ν : ℝ} (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    (hγ_pos : 0 < γ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hγL_le : γ * (L : ℝ) ≤ ν)
    (hδ_hi : δ ≤ ρ) (hα₀ : 0 ≤ αBar) (hκ : 0 < αBar * (2 / (1 + ν) + 2 * δ / γ - αBar))
    (z₀ : H) :
    Metric.IsFejerMonotone SStar (cegPlusSeq A F γ αBar z₀) ∧
      Tendsto (fun k ↦ ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
        idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ / γ) atTop (𝓝 0) := by
  have hfejer : Metric.IsFejerMonotone SStar (cegPlusSeq A F γ αBar z₀) :=
    fejer_of_sq_sub_le fun zStar hzStar k ↦ by
      have hstep := cegPlusSeq_step_fejer_sq_of_le hA hF hmvi hγ_pos hν₀ hν₁ hγL_le hδ_hi hα₀
        z₀ hzStar k
      linarith [mul_nonneg hκ.le (sq_nonneg ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
        idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖)]
  obtain ⟨zStar, hzStar⟩ := hmvi.nonempty
  obtain ⟨-, hnorm_lim⟩ := summable_and_tendsto_residual_of_fejer_sq
    (fun k ↦ ‖cegPlusSeq A F γ αBar z₀ k - zStar‖ ^ 2)
    (fun k ↦ ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
      idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖)
    hκ (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun k ↦ cegPlusSeq_step_fejer_sq_of_le hA hF hmvi hγ_pos hν₀ hν₁ hγL_le hδ_hi hα₀
      z₀ hzStar k)
  exact ⟨hfejer, by simpa only [zero_div] using hnorm_lim.div_const γ⟩

private lemma cegPlus_conv_of_res [FiniteDimensional ℝ H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : 0 < (L : ℝ))
    {SStar : Set H} (hSStar : SStar = zeroSet (structuredOp A F)) (hSStar_ne : SStar.Nonempty)
    {γ αBar : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / (L : ℝ)) (z₀ : H)
    (hfejer : Metric.IsFejerMonotone SStar (cegPlusSeq A F γ αBar z₀))
    (hdiv_lim : Tendsto (fun k ↦ ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
      idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ / γ) atTop (𝓝 0)) :
    ∃ zStar ∈ zeroSet (structuredOp A F),
      Tendsto (cegPlusSeq A F γ αBar z₀) atTop (𝓝 zStar) ∧
      Tendsto (cegPlusBarSeq A F γ αBar z₀) atTop (𝓝 zStar) := by
  have hres' : Tendsto (fun k ↦ ‖idSubSmul F γ (fbOp A F γ (cegPlusSeq A F γ αBar z₀ k)) -
      idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ / γ) atTop (𝓝 0) := by
    simpa only [cegPlusBarSeq_def] using hdiv_lim
  have hdiff := tendsto_fbOp_sub_self_zero_of_limsup_lt hF hL (fun _ ↦ hγ_pos)
    (fun _ ↦ hγ_lt.le) (by simpa only [Filter.limsup_const] using hγ_lt) hres'
  simpa only [cegPlusBarSeq_def] using exists_tendsto_of_isFejerMonotone_of_fbOp_sub hA hF
    hSStar hSStar_ne hfejer (fun _ ↦ hγ_pos) ⟨γ, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hres' hdiff

private lemma cegPlus_Ioc_fejer_and_res [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : 0 < (L : ℝ))
    {SStar : Set H} {ρ : ℝ} (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ) {γ δ αBar : ℝ}
    (hγ : γ ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ)))
    (hδ : δ ∈ Set.Ioc (-(γ / 2)) ρ) (hα : αBar ∈ Set.Ioo 0 (1 + 2 * δ / γ)) (z₀ : H) :
    Metric.IsFejerMonotone SStar (cegPlusSeq A F γ αBar z₀) ∧
      Tendsto (fun k ↦ ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
        idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ / γ) atTop (𝓝 0) := by
  have hγ_pos : 0 < γ := (le_max_left 0 (-2 * ρ)).trans_lt hγ.1
  have hγL : γ * (L : ℝ) ≤ 1 := (le_div_iff₀ hL).mp (by simpa only [one_div] using hγ.2)
  have hκ_pos : 0 < αBar * (2 / (1 + 1) + 2 * δ / γ - αBar) := by
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num]; exact mul_pos hα.1 (sub_pos.mpr hα.2)
  exact cegPlus_summable_and_res_zero_of_kappa hA hF hmvi hγ_pos zero_le_one le_rfl hγL
    hδ.2 hα.1.le hκ_pos z₀

section Corollary32Ioc

variable {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
  (hF : LipschitzWith L F) (hL : 0 < (L : ℝ)) {SStar : Set H} {ρ : ℝ}
  (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ) {γ δ αBar : ℝ}
  (hγ : γ ∈ Set.Ioc (max 0 (-2 * ρ)) (1 / (L : ℝ)))
  (hδ : δ ∈ Set.Ioc (-(γ / 2)) ρ) (hα : αBar ∈ Set.Ioo 0 (1 + 2 * δ / γ))

include hA hF hL hmvi hγ hδ hα

/-- Fejér monotonicity of `cegPlusSeq` relative to `SStar` in any real Hilbert space. -/
theorem isFejerMonotone_cegPlusSeq [CompleteSpace H] (z₀ : H) :
    Metric.IsFejerMonotone SStar (cegPlusSeq A F γ αBar z₀) :=
  (cegPlus_Ioc_fejer_and_res hA hF hL hmvi hγ hδ hα z₀).1

/-- **Corollary 3.2, sublinear rate**:
$\min_{k=0,\ldots,m} \|H(\bar z^k) - H(z^k)\|^2 \le \|z_0 - z^\star\|^2 / (\kappa (m + 1))$
with $\kappa = \bar\alpha (1 + 2\delta/\gamma - \bar\alpha) > 0$. -/
theorem cor_constant_struct_rate [CompleteSpace H] (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar)
    (m : ℕ) :
    (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun k ↦
      ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
        idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ ^ 2) ≤
      (1 / (αBar * (1 + 2 * δ / γ - αBar) * ((m : ℝ) + 1))) * ‖z₀ - zStar‖ ^ 2 := by
  have hγ_pos : 0 < γ := (le_max_left 0 (-2 * ρ)).trans_lt hγ.1
  have hγL : γ * (L : ℝ) ≤ 1 := (le_div_iff₀ hL).mp (by simpa only [one_div] using hγ.2)
  refine telescoping_min_sq_le (fun k ↦ ‖cegPlusSeq A F γ αBar z₀ k - zStar‖ ^ 2) _
    (mul_pos hα.1 (sub_pos.mpr hα.2)) (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) m
  have hstep := cegPlusSeq_step_fejer_sq_of_le hA hF hmvi hγ_pos zero_le_one le_rfl hγL hδ.2
    hα.1.le z₀ hzStar k
  rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num] at hstep; exact hstep

/-- **Corollary 3.2, Part 1**: in any finite-dimensional real inner product space, `cegPlusBarSeq`
is bounded, has at least one cluster point, and every cluster point belongs to
$\mathrm{zer}(A + F)$. -/
theorem cor_constant_struct_part1 [FiniteDimensional ℝ H] (z₀ : H) :
    Bornology.IsBounded (Set.range (cegPlusBarSeq A F γ αBar z₀)) ∧
      {zBarLim | MapClusterPt zBarLim atTop (cegPlusBarSeq A F γ αBar z₀)}.Nonempty ∧
      ∀ zBarLim, MapClusterPt zBarLim atTop (cegPlusBarSeq A F γ αBar z₀) →
        zBarLim ∈ zeroSet (structuredOp A F) := by
  have hγ_pos : 0 < γ := (le_max_left 0 (-2 * ρ)).trans_lt hγ.1
  obtain ⟨hfejer, hdiv_lim⟩ := cegPlus_Ioc_fejer_and_res hA hF hL hmvi hγ hδ hα z₀
  have hbdd : Bornology.IsBounded (Set.range (cegPlusBarSeq A F γ αBar z₀)) := by
    simpa only [cegPlusBarSeq_def] using isBounded_fbOp_of_isFejerMonotone hA hF hmvi.nonempty
      hmvi.subset_zeroSet hfejer (fun _ ↦ hγ_pos) ⟨γ, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  obtain ⟨zBarLim, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hbdd fun k ↦ Set.mem_range_self k
  exact ⟨hbdd, ⟨zBarLim, hlim.mapClusterPt.of_comp hφ.tendsto_atTop⟩, fun _ hcl ↦
    fbOp_mapClusterPt_mem_zeroSet hA hF (fun _ ↦ hγ_pos)
      (by simpa only [cegPlusBarSeq_def] using hdiv_lim)
      (by simpa only [cegPlusBarSeq_def] using hcl)⟩

/-- **Corollary 3.2, Part 2**: in a finite-dimensional real inner product space, if
$\gamma < 1 / L$ and $\mathcal{S}^\star = \mathrm{zer}(A + F)$, then both `cegPlusSeq` and
`cegPlusBarSeq` converge to a common $z^\star \in \mathrm{zer}(A + F)$. -/
theorem cor_constant_struct_part2 [FiniteDimensional ℝ H] (hγ_lt : γ < 1 / (L : ℝ))
    (hSStar : SStar = zeroSet (structuredOp A F)) (z₀ : H) :
    ∃ zStar ∈ zeroSet (structuredOp A F),
      Tendsto (cegPlusSeq A F γ αBar z₀) atTop (𝓝 zStar) ∧
      Tendsto (cegPlusBarSeq A F γ αBar z₀) atTop (𝓝 zStar) :=
  let h := cegPlus_Ioc_fejer_and_res hA hF hL hmvi hγ hδ hα z₀
  cegPlus_conv_of_res hA hF hL hSStar hmvi.nonempty
    ((le_max_left 0 (-2 * ρ)).trans_lt hγ.1) hγ_lt z₀ h.1 h.2

/-- **Corollary 3.2**: full statement combining the sublinear
residual rate, Part 1 (boundedness and zero-set containment of cluster
points of `cegPlusBarSeq`), and Part 2 (strong convergence when $\gamma < 1 / L$ and
$\mathcal{S}^\star = \mathrm{zer}(A + F)$). -/
theorem cor_constant_struct [FiniteDimensional ℝ H] (z₀ : H) :
    (∀ zStar ∈ SStar, ∀ m : ℕ,
      (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun k ↦
        ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
          idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ ^ 2) ≤
        (1 / (αBar * (1 + 2 * δ / γ - αBar) * ((m : ℝ) + 1))) * ‖z₀ - zStar‖ ^ 2) ∧
      Bornology.IsBounded (Set.range (cegPlusBarSeq A F γ αBar z₀)) ∧
      {zBarLim | MapClusterPt zBarLim atTop (cegPlusBarSeq A F γ αBar z₀)}.Nonempty ∧
      (∀ zBarLim, MapClusterPt zBarLim atTop (cegPlusBarSeq A F γ αBar z₀) →
        zBarLim ∈ zeroSet (structuredOp A F)) ∧
      (γ < 1 / (L : ℝ) → SStar = zeroSet (structuredOp A F) →
        ∃ zStar ∈ zeroSet (structuredOp A F),
          Tendsto (cegPlusSeq A F γ αBar z₀) atTop (𝓝 zStar) ∧
          Tendsto (cegPlusBarSeq A F γ αBar z₀) atTop (𝓝 zStar)) := by
  obtain ⟨hbdd, hne, hcl⟩ := cor_constant_struct_part1 hA hF hL hmvi hγ hδ hα z₀
  refine ⟨fun zStar hzStar m ↦ cor_constant_struct_rate hA hF hL hmvi hγ hδ hα z₀ hzStar m,
    hbdd, hne, hcl, fun hγ_lt hSStar ↦
      cor_constant_struct_part2 hA hF hL hmvi hγ hδ hα hγ_lt hSStar z₀⟩

end Corollary32Ioc

private lemma cegPlus_fbf_params {L ρ γ δ αBar : ℝ} (hL : 0 < L)
    (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (1 / L)) (hα : αBar ∈ Set.Ioc 0 (1 + 2 * δ / γ)) :
    0 < γ ∧ γ * L < 1 ∧ 0 ≤ γ * L ∧ 0 < αBar * (2 / (1 + γ * L) + 2 * δ / γ - αBar) := by
  have hγ_pos : 0 < γ := (le_max_left 0 (-2 * ρ)).trans_lt hγ.1
  have hγL_lt : γ * L < 1 := (lt_div_iff₀ hL).mp (by simpa only [one_div] using hγ.2)
  exact ⟨hγ_pos, hγL_lt, mul_nonneg hγ_pos.le hL.le, mul_pos hα.1 (by
    have h2 : 1 < 2 / (1 + γ * L) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [hα.2])⟩

/-- **Remark (FBF boundary case, sublinear rate)**: when $\gamma \in (\lfloor -2\rho \rfloor_+,
1 / L)$ and $\bar\alpha \in (0, 1 + 2\delta/\gamma]$, the sublinear rate holds with
$\kappa' = \bar\alpha (2 / (1 + \gamma L) + 2\delta/\gamma - \bar\alpha) > 0$. -/
theorem cegPlus_fbf_boundary_rate [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : 0 < (L : ℝ)) {SStar : Set H} {ρ : ℝ}
    (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ) {γ δ αBar : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (1 / (L : ℝ)))
    (hδ : δ ∈ Set.Ioc (-(γ / 2)) ρ) (hα : αBar ∈ Set.Ioc 0 (1 + 2 * δ / γ))
    (z₀ : H) {zStar : H} (hzStar : zStar ∈ SStar) (m : ℕ) :
    0 < αBar * (2 / (1 + γ * (L : ℝ)) + 2 * δ / γ - αBar) ∧
      (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (fun k ↦
        ‖idSubSmul F γ (cegPlusBarSeq A F γ αBar z₀ k) -
          idSubSmul F γ (cegPlusSeq A F γ αBar z₀ k)‖ ^ 2) ≤
        (1 / (αBar * (2 / (1 + γ * (L : ℝ)) + 2 * δ / γ - αBar) * ((m : ℝ) + 1))) *
          ‖z₀ - zStar‖ ^ 2 := by
  obtain ⟨hγ_pos, hγL_lt, hγL_nn, hκ_pos⟩ := cegPlus_fbf_params hL hγ hα
  exact ⟨hκ_pos, telescoping_min_sq_le (fun k ↦ ‖cegPlusSeq A F γ αBar z₀ k - zStar‖ ^ 2) _
    hκ_pos (fun _ ↦ sq_nonneg _)
    (fun k ↦ cegPlusSeq_step_fejer_sq_of_le hA hF hmvi hγ_pos hγL_nn hγL_lt.le le_rfl hδ.2
      hα.1.le z₀ hzStar k) m⟩

/-- **Remark (FBF boundary case, convergence)**: when $\gamma \in (\lfloor -2\rho \rfloor_+,
1 / L)$, $\bar\alpha \in (0, 1 + 2\delta/\gamma]$, and $\mathcal{S}^\star = \mathrm{zer}(A+F)$
in finite dimensions, `cegPlusSeq` and `cegPlusBarSeq` converge to $z^\star \in \mathrm{zer}(A+F)$.
-/
theorem cegPlus_fbf_boundary_conv [FiniteDimensional ℝ H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0} (hF : LipschitzWith L F) (hL : 0 < (L : ℝ))
    {SStar : Set H} {ρ : ℝ} (hmvi : SatisfiesWeakMVI (structuredOp A F) SStar ρ)
    {γ δ αBar : ℝ} (hγ : γ ∈ Set.Ioo (max 0 (-2 * ρ)) (1 / (L : ℝ)))
    (hδ : δ ∈ Set.Ioc (-(γ / 2)) ρ) (hα : αBar ∈ Set.Ioc 0 (1 + 2 * δ / γ))
    (hSStar : SStar = zeroSet (structuredOp A F)) (z₀ : H) :
    ∃ zStar ∈ zeroSet (structuredOp A F),
      Tendsto (cegPlusSeq A F γ αBar z₀) atTop (𝓝 zStar) ∧
      Tendsto (cegPlusBarSeq A F γ αBar z₀) atTop (𝓝 zStar) := by
  obtain ⟨hγ_pos, hγL_lt, hγL_nn, hκ_pos⟩ := cegPlus_fbf_params hL hγ hα
  let h := cegPlus_summable_and_res_zero_of_kappa hA hF hmvi hγ_pos hγL_nn hγL_lt.le le_rfl
    hδ.2 hα.1.le hκ_pos z₀
  exact cegPlus_conv_of_res hA hF hL hSStar hmvi.nonempty hγ_pos hγ.2 z₀ h.1 h.2

end Corollary32

end Papers.arxiv_2302_09831

end
