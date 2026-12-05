module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Pellhammer, "Oscillating Shock
   Profiles in Relativistic Fluid Dynamics", arXiv:2301.11743, https://arxiv.org/abs/2301.11743v1,
   DOI: https://doi.org/10.1007/978-3-031-55260-1_26. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.CubicRoots.Basic
public import Papers.arxiv_2301_11743.RelativisticModel

import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Discriminant Polynomial and Root Location Analysis (Section 3, Lemma 3)

This module formalizes the linearization characteristic discriminant analysis in Section 3 of
Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic Fluid Dynamics*
(`arXiv:2301.11743v1`, `OscillatingShocks.tex`, lines 283–385):

1. **Discriminant factorization (`\eqref{linearization}`, lines 304–335)**:
   Identifies the characteristic discriminant $D(\psi, \varepsilon)$ of
   $B^\#(\psi, \varepsilon)^{-1} A(\psi)$ (and of the unscaled Jacobian
   $B^\#(\psi, \varepsilon)^{-1} (\frac{4}{3} \theta(\psi)^5 A(\psi))$) up to strictly positive
   factors with the cubic polynomial
   $P(z, \varepsilon) = a_3(\varepsilon) z^3 + a_2(\varepsilon) z^2 + a_1(\varepsilon) z +
   a_0(\varepsilon)$ evaluated at $z = v(\psi)^2$.
2. **Cubic discriminant positivity and ordered Vieta roots (lines 346–367)**:
   Proves $\mathrm{disc}_z(P(\cdot, \varepsilon)) = 1296 \varepsilon^5 (4 - \varepsilon)^3
   (-4\varepsilon^5 + 179\varepsilon^4 - 844\varepsilon^3 + 880\varepsilon^2 - 32\varepsilon + 64)
   > 0$ for all $\varepsilon \in (0, 1]$ via the substitution $\zeta = 1/\varepsilon = 1 + x$,
   establishing three ordered real roots $w_1(\varepsilon) < w_2(\varepsilon) \le w_3(\varepsilon)$
   (strictly separated for $\varepsilon \in (0, 1]$, coalescing at $w_2(0) = w_3(0) = 1/2$ when
   $\varepsilon = 0$) that depend continuously on $\varepsilon \in [0, 1]$.
3. **Root interval localization and critical viscosity $\hat{\varepsilon}$ (Lemma 3 /
   )**:
   Establishes $w_1(\varepsilon) < 0$ for $\varepsilon \in (0, 1]$ with $w_1(0) = 0$,
   $w_3(\varepsilon) \in (1/3, 1/2)$ for $\varepsilon \in (0, 1)$ with $w_3(0) = 1/2$ and
   $w_3(1) = 1/3$, and the crossing of $w_2(\varepsilon)$ across $1/8$ at
   $\hat{\varepsilon} = \frac{2}{3}(3\sqrt{6} - 2\sqrt{16 - 6\sqrt{6}} - 4) \in (0, 1)$.

## Main declarations

* `linDiscriminant`, `linDiscriminantNum`, `linDiscriminant_eq`.
* `discCoeff3`, `discCoeff2`, `discCoeff1`, `discCoeff0`, `discPoly`, `eval_discPoly`.
* `linDiscriminantNum_eq_discPoly`, `linDiscriminant_lt_zero_iff`,
  `unscaled_linDiscriminant_lt_zero_iff`, `unscaled_linDiscriminant_gt_zero_iff`.
* `discrFactor`, `discPoly_discr`, `discrFactor_pos`, `discPoly_discr_pos`,
  `discPoly_discr_nonneg`, `deltaZero_discPoly_pos`.
* `rootW1`, `rootW2`, `rootW3`, `eval_discPoly_rootW1`, `eval_discPoly_rootW2`,
  `eval_discPoly_rootW3`, `eval_discPoly_eq_zero_iff`, `continuousOn_rootW1`,
  `continuousOn_rootW2`, `continuousOn_rootW3`.
* `rootW1_neg`, `rootW3_lt_half`, `one_third_lt_rootW3`, `rootW3_mem_Ioo`,
  `epsHat`, `epsHat_pos`, `epsHat_lt_one`, `epsHat_approx`, `rootW2_epsHat`,
  `rootW2_mem_Ioo_left`, `rootW2_mem_Ioo_right`, `discPoly_root_locations`.

## Source correspondence

* `OscillatingShocks.tex`:
  - Section 3 (lines 302–335): `linDiscriminant`, `linDiscriminantNum`, `discPoly`,
    `linDiscriminantNum_eq_discPoly`, `unscaled_linDiscriminant_lt_zero_iff`.
  - Lemma 3 (, lines 336–385): `discPoly_discr`, `discrFactor_pos`,
    `rootW1`, `rootW2`, `rootW3`, `epsHat`, `discPoly_root_locations`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped Polynomial

namespace Papers.arxiv_2301_11743

/-! ### 1. Linearization Characteristic Discriminant and Cubic Reduction -/

section DiscriminantPolynomial

/-- Characteristic polynomial discriminant $D(\psi, \varepsilon) =
\mathrm{tr}(B^\#(\psi, \varepsilon)^{-1} A(\psi))^2 - 4\det(B^\#(\psi, \varepsilon)^{-1} A(\psi))$
of the scaled linearization (`\eqref{linearization}`, line 304). -/
def linDiscriminant (ψ : Fin 2 → ℝ) (ε : ℝ) : ℝ :=
  ((bSharpMat ψ ε)⁻¹ * linMatA ψ).trace ^ 2 - 4 * ((bSharpMat ψ ε)⁻¹ * linMatA ψ).det

/-- Definitional unfolding of `linDiscriminant`. -/
theorem linDiscriminant_def (ψ : Fin 2 → ℝ) (ε : ℝ) :
    linDiscriminant ψ ε =
      ((bSharpMat ψ ε)⁻¹ * linMatA ψ).trace ^ 2 - 4 * ((bSharpMat ψ ε)⁻¹ * linMatA ψ).det := rfl

/-- Adjugate discriminant numerator $\tilde{P}(\psi, \varepsilon) =
\mathrm{tr}(\mathrm{adj}(B^\#(\psi, \varepsilon)) A(\psi))^2 -
4\det(B^\#(\psi, \varepsilon))\det(A(\psi))$ (line 309). -/
def linDiscriminantNum (ψ : Fin 2 → ℝ) (ε : ℝ) : ℝ :=
  ((bSharpMat ψ ε).adjugate * linMatA ψ).trace ^ 2 - 4 * (bSharpMat ψ ε).det * (linMatA ψ).det

/-- Definitional unfolding of `linDiscriminantNum`. -/
theorem linDiscriminantNum_def (ψ : Fin 2 → ℝ) (ε : ℝ) :
    linDiscriminantNum ψ ε =
      ((bSharpMat ψ ε).adjugate * linMatA ψ).trace ^ 2 -
        4 * (bSharpMat ψ ε).det * (linMatA ψ).det := rfl

/-- Factorization $D(\psi, \varepsilon) = \tilde{P}(\psi, \varepsilon) /
\det(B^\#(\psi, \varepsilon))^2$ whenever $\det B^\#(\psi, \varepsilon) \neq 0$ (line 305). -/
theorem linDiscriminant_eq {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) (hdet : (bSharpMat ψ ε).det ≠ 0) :
    linDiscriminant ψ ε = linDiscriminantNum ψ ε / (bSharpMat ψ ε).det ^ 2 := by
  rw [linDiscriminant_def, linDiscriminantNum_def,
    trace_bSharpMat_inv_mul_linMatA hψ hε hdet,
    det_bSharpMat_inv_mul_linMatA hψ ε,
    trace_adjugate_bSharpMat_mul_linMatA hψ hε,
    det_linMatA hψ]
  have h4sub : 4 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  field_simp [h4sub, hsub4, hdet]
  ring

/-- Leading cubic coefficient $a_3(\varepsilon) = \varepsilon^4 + 16\varepsilon^2 + 64$ of
$P(z, \varepsilon)$ (line 331). -/
def discCoeff3 (ε : ℝ) : ℝ :=
  ε ^ 4 + 16 * ε ^ 2 + 64

/-- Quadratic coefficient $a_2(\varepsilon) = 2\varepsilon^4 - 20\varepsilon^3 - 24\varepsilon^2 +
160\varepsilon - 64$ of $P(z, \varepsilon)$ (line 331). -/
def discCoeff2 (ε : ℝ) : ℝ :=
  2 * ε ^ 4 - 20 * ε ^ 3 - 24 * ε ^ 2 + 160 * ε - 64

/-- Linear coefficient $a_1(\varepsilon) = \varepsilon^4 - 16\varepsilon^3 + 84\varepsilon^2 -
112\varepsilon + 16$ of $P(z, \varepsilon)$ (line 330). -/
def discCoeff1 (ε : ℝ) : ℝ :=
  ε ^ 4 - 16 * ε ^ 3 + 84 * ε ^ 2 - 112 * ε + 16

/-- Constant coefficient $a_0(\varepsilon) = \varepsilon(4\varepsilon^2 - 20\varepsilon + 16)$ of
$P(z, \varepsilon)$ (line 330). -/
def discCoeff0 (ε : ℝ) : ℝ :=
  ε * (4 * ε ^ 2 - 20 * ε + 16)

/-- Definitional unfolding of `discCoeff3`. -/
theorem discCoeff3_def (ε : ℝ) : discCoeff3 ε = ε ^ 4 + 16 * ε ^ 2 + 64 := rfl

/-- Definitional unfolding of `discCoeff2`. -/
theorem discCoeff2_def (ε : ℝ) :
    discCoeff2 ε = 2 * ε ^ 4 - 20 * ε ^ 3 - 24 * ε ^ 2 + 160 * ε - 64 := rfl

/-- Definitional unfolding of `discCoeff1`. -/
theorem discCoeff1_def (ε : ℝ) :
    discCoeff1 ε = ε ^ 4 - 16 * ε ^ 3 + 84 * ε ^ 2 - 112 * ε + 16 := rfl

/-- Definitional unfolding of `discCoeff0`. -/
theorem discCoeff0_def (ε : ℝ) : discCoeff0 ε = ε * (4 * ε ^ 2 - 20 * ε + 16) := rfl

/-- The parameter-dependent characteristic discriminant cubic polynomial
$P(z, \varepsilon) = a_3(\varepsilon) z^3 + a_2(\varepsilon) z^2 + a_1(\varepsilon) z +
a_0(\varepsilon)$ (`Cubic ℝ`, line 326). -/
def discPoly (ε : ℝ) : Cubic ℝ :=
  ⟨discCoeff3 ε, discCoeff2 ε, discCoeff1 ε, discCoeff0 ε⟩

/-- Definitional unfolding of `discPoly`. -/
theorem discPoly_def (ε : ℝ) :
    discPoly ε = ⟨discCoeff3 ε, discCoeff2 ε, discCoeff1 ε, discCoeff0 ε⟩ := rfl

@[simp, grind =]
theorem discPoly_a (ε : ℝ) : (discPoly ε).a = discCoeff3 ε := rfl

@[simp, grind =]
theorem discPoly_b (ε : ℝ) : (discPoly ε).b = discCoeff2 ε := rfl

@[simp, grind =]
theorem discPoly_c (ε : ℝ) : (discPoly ε).c = discCoeff1 ε := rfl

@[simp, grind =]
theorem discPoly_d (ε : ℝ) : (discPoly ε).d = discCoeff0 ε := rfl

/-- Polynomial evaluation formula for `discPoly ε`. -/
theorem eval_discPoly (ε z : ℝ) :
    (discPoly ε).toPoly.eval z =
      discCoeff3 ε * z ^ 3 + discCoeff2 ε * z ^ 2 + discCoeff1 ε * z + discCoeff0 ε := by
  simp [discPoly_def]

/-- Strict positivity of the leading coefficient $a_3(\varepsilon) = (\varepsilon^2 + 8)^2 > 0$
for every $\varepsilon \in \mathbb{R}$. -/
theorem discCoeff3_pos (ε : ℝ) : 0 < discCoeff3 ε := by
  rw [discCoeff3_def]
  have hsq : ε ^ 4 + 16 * ε ^ 2 + 64 = (ε ^ 2 + 8) ^ 2 := by ring
  rw [hsq]
  positivity

/-- Strict positivity of $a_0(\varepsilon) = 4\varepsilon(1 - \varepsilon)(4 - \varepsilon) > 0$
for all $\varepsilon \in (0, 1)$. -/
theorem discCoeff0_pos {ε : ℝ} (hε : ε ∈ Ioo 0 1) : 0 < discCoeff0 ε := by
  rcases hε with ⟨hε_pos, hε_lt⟩
  rw [discCoeff0_def]
  have hfac : ε * (4 * ε ^ 2 - 20 * ε + 16) = 4 * ε * (1 - ε) * (4 - ε) := by ring
  rw [hfac]
  have h1 : 0 < 1 - ε := by linarith
  have h4 : 0 < 4 - ε := by linarith
  positivity

/-- Vanishing of $a_0(1) = 0$. -/
@[simp, grind =]
theorem discCoeff0_one : discCoeff0 1 = 0 := by
  norm_num [discCoeff0_def]

/-- Exact algebraic reduction $\tilde{P}(\psi, \varepsilon) = \frac{9}{(\varepsilon - 4)^2}
P(v(\psi)^2, \varepsilon)$ on $\Psi$ for $\varepsilon \neq 4$ (line 322). -/
theorem linDiscriminantNum_eq_discPoly {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) :
    linDiscriminantNum ψ ε = (9 / (ε - 4) ^ 2) * (discPoly ε).toPoly.eval (velV2 ψ ^ 2) := by
  rw [linDiscriminantNum_def, trace_adjugate_bSharpMat_mul_linMatA hψ hε,
    det_bSharpMat hψ hε, det_linMatA hψ, eval_discPoly,
    discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  field_simp [hsub4]
  ring

/-- Sign equivalence for the scaled linearization discriminant: $D(\psi, \varepsilon) < 0$ if and
only if $P(v(\psi)^2, \varepsilon) < 0$ (line 333). -/
theorem linDiscriminant_lt_zero_iff {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) (hdet : (bSharpMat ψ ε).det ≠ 0) :
    linDiscriminant ψ ε < 0 ↔ (discPoly ε).toPoly.eval (velV2 ψ ^ 2) < 0 := by
  rw [linDiscriminant_eq hψ hε hdet, linDiscriminantNum_eq_discPoly hψ hε]
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  have hc_pos : 0 < (9 / (ε - 4) ^ 2) / (bSharpMat ψ ε).det ^ 2 := by positivity
  have hrew : (9 / (ε - 4) ^ 2) * (discPoly ε).toPoly.eval (velV2 ψ ^ 2) /
      (bSharpMat ψ ε).det ^ 2 =
      ((9 / (ε - 4) ^ 2) / (bSharpMat ψ ε).det ^ 2) *
        (discPoly ε).toPoly.eval (velV2 ψ ^ 2) := by ring
  rw [hrew]
  exact ⟨fun h ↦ (mul_neg_iff.mp h).elim (fun h1 ↦ h1.2)
      (fun h1 ↦ absurd h1.1 (not_lt.mpr hc_pos.le)),
    fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩

/-- Focus discriminant equivalence for the unscaled linearization matrix
$M(\psi, \varepsilon) = B^\#(\psi, \varepsilon)^{-1}(\frac{4}{3}\theta(\psi)^5 A(\psi))$:
$\mathrm{tr}(M)^2 < 4\det(M) \iff P(v(\psi)^2, \varepsilon) < 0$. -/
theorem unscaled_linDiscriminant_lt_zero_iff {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) (hdet : (bSharpMat ψ ε).det ≠ 0) :
    let M := (bSharpMat ψ ε)⁻¹ * (((4 / 3 : ℝ) * temp2 ψ ^ 5) • linMatA ψ)
    M.trace ^ 2 < 4 * M.det ↔ (discPoly ε).toPoly.eval (velV2 ψ ^ 2) < 0 := by
  intro M
  have hθ_pos : 0 < temp2 ψ := temp2_pos hψ
  have hc_pos : 0 < (4 / 3 : ℝ) * temp2 ψ ^ 5 := by positivity
  have hc2_pos : 0 < ((4 / 3 : ℝ) * temp2 ψ ^ 5) ^ 2 := pow_pos hc_pos 2
  have hM_eq : M = ((4 / 3 : ℝ) * temp2 ψ ^ 5) • ((bSharpMat ψ ε)⁻¹ * linMatA ψ) := by
    simp [M]
  have htr : M.trace = ((4 / 3 : ℝ) * temp2 ψ ^ 5) * ((bSharpMat ψ ε)⁻¹ * linMatA ψ).trace := by
    rw [hM_eq, Matrix.trace_smul, smul_eq_mul]
  have hdt : M.det = ((4 / 3 : ℝ) * temp2 ψ ^ 5) ^ 2 * ((bSharpMat ψ ε)⁻¹ * linMatA ψ).det := by
    rw [hM_eq, Matrix.det_smul, Fintype.card_fin]
  have hdiff : M.trace ^ 2 - 4 * M.det =
      ((4 / 3 : ℝ) * temp2 ψ ^ 5) ^ 2 * linDiscriminant ψ ε := by
    rw [htr, hdt, linDiscriminant_def]
    ring
  rw [← sub_lt_zero, hdiff]
  refine ⟨fun h ↦ (linDiscriminant_lt_zero_iff hψ hε hdet).mp
      ((mul_neg_iff.mp h).elim (fun h1 ↦ h1.2) (fun h1 ↦ absurd h1.1 (not_lt.mpr hc2_pos.le))),
    fun h ↦ mul_neg_of_pos_of_neg hc2_pos ((linDiscriminant_lt_zero_iff hψ hε hdet).mpr h)⟩

/-- Node discriminant equivalence for the unscaled linearization matrix
$M(\psi, \varepsilon) = B^\#(\psi, \varepsilon)^{-1}(\frac{4}{3}\theta(\psi)^5 A(\psi))$:
$4\det(M) < \mathrm{tr}(M)^2 \iff 0 < P(v(\psi)^2, \varepsilon)$. -/
theorem unscaled_linDiscriminant_gt_zero_iff {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) (hdet : (bSharpMat ψ ε).det ≠ 0) :
    let M := (bSharpMat ψ ε)⁻¹ * (((4 / 3 : ℝ) * temp2 ψ ^ 5) • linMatA ψ)
    4 * M.det < M.trace ^ 2 ↔ 0 < (discPoly ε).toPoly.eval (velV2 ψ ^ 2) := by
  intro M
  have hθ_pos : 0 < temp2 ψ := temp2_pos hψ
  have hc_pos : 0 < (4 / 3 : ℝ) * temp2 ψ ^ 5 := by positivity
  have hM_eq : M = ((4 / 3 : ℝ) * temp2 ψ ^ 5) • ((bSharpMat ψ ε)⁻¹ * linMatA ψ) := by
    simp [M]
  have htr : M.trace = ((4 / 3 : ℝ) * temp2 ψ ^ 5) * ((bSharpMat ψ ε)⁻¹ * linMatA ψ).trace := by
    rw [hM_eq, Matrix.trace_smul, smul_eq_mul]
  have hdt : M.det = ((4 / 3 : ℝ) * temp2 ψ ^ 5) ^ 2 * ((bSharpMat ψ ε)⁻¹ * linMatA ψ).det := by
    rw [hM_eq, Matrix.det_smul, Fintype.card_fin]
  have hdiff : M.trace ^ 2 - 4 * M.det =
      ((4 / 3 : ℝ) * temp2 ψ ^ 5) ^ 2 * linDiscriminant ψ ε := by
    rw [htr, hdt, linDiscriminant_def]
    ring
  rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left (pow_pos hc_pos 2),
    linDiscriminant_eq hψ hε hdet, linDiscriminantNum_eq_discPoly hψ hε]
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  have hc2_pos : 0 < (9 / (ε - 4) ^ 2) / (bSharpMat ψ ε).det ^ 2 := by positivity
  have hrew : (9 / (ε - 4) ^ 2) * (discPoly ε).toPoly.eval (velV2 ψ ^ 2) /
      (bSharpMat ψ ε).det ^ 2 =
      ((9 / (ε - 4) ^ 2) / (bSharpMat ψ ε).det ^ 2) *
        (discPoly ε).toPoly.eval (velV2 ψ ^ 2) := by ring
  rw [hrew]
  exact mul_pos_iff_of_pos_left hc2_pos

end DiscriminantPolynomial

/-! ### 2. Cubic Discriminant Positivity and Ordered Real Roots -/

section OrderedRoots

/-- Quintic discriminant factor $\tilde{D}(\varepsilon) = -4\varepsilon^5 + 179\varepsilon^4 -
844\varepsilon^3 + 880\varepsilon^2 - 32\varepsilon + 64$ (line 349). -/
def discrFactor (ε : ℝ) : ℝ :=
  -4 * ε ^ 5 + 179 * ε ^ 4 - 844 * ε ^ 3 + 880 * ε ^ 2 - 32 * ε + 64

/-- Definitional unfolding of `discrFactor`. -/
theorem discrFactor_def (ε : ℝ) :
    discrFactor ε = -4 * ε ^ 5 + 179 * ε ^ 4 - 844 * ε ^ 3 + 880 * ε ^ 2 - 32 * ε + 64 := rfl

/-- Exact discriminant formula $D(\varepsilon) = \mathrm{disc}_z(P(\cdot, \varepsilon)) =
1296 \varepsilon^5 (4 - \varepsilon)^3 \tilde{D}(\varepsilon)$ (line 346). -/
theorem discPoly_discr (ε : ℝ) :
    (discPoly ε).discr = 1296 * ε ^ 5 * (4 - ε) ^ 3 * discrFactor ε := by
  simp only [discPoly_def, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def,
    discrFactor_def, Cubic.discr_mk]
  ring

/-- Strict positivity $\tilde{D}(\varepsilon) > 0$ for all $\varepsilon \in (0, 1]$ via
$\zeta = 1/\varepsilon = 1 + x$ with $x \ge 0$ (lines 351–359). -/
theorem discrFactor_pos {ε : ℝ} (hε : ε ∈ Ioc 0 1) : 0 < discrFactor ε := by
  rcases hε with ⟨hε_pos, hε_le⟩
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  set x : ℝ := ε⁻¹ - 1
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    have h1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le
    linarith
  have hid : discrFactor ε / ε ^ 5 =
      64 * x ^ 5 + 288 * x ^ 4 + 1392 * x ^ 3 + 2244 * x ^ 2 + 1323 * x + 243 := by
    dsimp [x, discrFactor]
    field_simp [hε_ne]
    ring
  have hpos_rhs :
      0 < 64 * x ^ 5 + 288 * x ^ 4 + 1392 * x ^ 3 + 2244 * x ^ 2 + 1323 * x + 243 := by
    positivity
  have hdiv_pos : 0 < discrFactor ε / ε ^ 5 := hid ▸ hpos_rhs
  exact (div_pos_iff_of_pos_right (pow_pos hε_pos 5)).mp hdiv_pos

/-- Strict positivity of the cubic discriminant $\mathrm{disc}_z(P(\cdot, \varepsilon)) > 0$
for all $\varepsilon \in (0, 1]$ (line 359). -/
theorem discPoly_discr_pos {ε : ℝ} (hε : ε ∈ Ioc 0 1) : 0 < (discPoly ε).discr := by
  rw [discPoly_discr]
  rcases hε with ⟨hε_pos, hε_le⟩
  have h4 : 0 < 4 - ε := by linarith
  have hfac := discrFactor_pos ⟨hε_pos, hε_le⟩
  positivity

/-- Nonnegativity of the cubic discriminant $\mathrm{disc}_z(P(\cdot, \varepsilon)) \ge 0$
for all $\varepsilon \in [0, 1]$ (with equality at $\varepsilon = 0$). -/
theorem discPoly_discr_nonneg {ε : ℝ} (hε : ε ∈ Icc 0 1) : 0 ≤ (discPoly ε).discr := by
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · norm_num [discPoly_discr, discrFactor_def]
  · exact (discPoly_discr_pos ⟨hε_pos, hε.2⟩).le

/-- Strict positivity of the depressed covariant $\Delta_0(P(\cdot, \varepsilon)) > 0$ for all
$\varepsilon \in [0, 1]$. -/
theorem deltaZero_discPoly_pos {ε : ℝ} (hε : ε ∈ Icc 0 1) : 0 < (discPoly ε).deltaZero := by
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · norm_num [discPoly_def, discCoeff3_def, discCoeff2_def, discCoeff1_def, Cubic.deltaZero_mk]
  · exact Cubic.deltaZero_pos_of_discr_pos (discCoeff3_pos ε).ne'
      (discPoly_discr_pos ⟨hε_pos, hε.2⟩)

/-- Smallest real root $w_1(\varepsilon)$ of $P(\cdot, \varepsilon)$ (`Cubic.realRoot1`). -/
def rootW1 (ε : ℝ) : ℝ :=
  (discPoly ε).realRoot1

/-- Middle real root $w_2(\varepsilon)$ of $P(\cdot, \varepsilon)$ (`Cubic.realRoot2`). -/
def rootW2 (ε : ℝ) : ℝ :=
  (discPoly ε).realRoot2

/-- Largest real root $w_3(\varepsilon)$ of $P(\cdot, \varepsilon)$ (`Cubic.realRoot3`). -/
def rootW3 (ε : ℝ) : ℝ :=
  (discPoly ε).realRoot3

/-- Definitional unfolding of `rootW1`. -/
theorem rootW1_def (ε : ℝ) : rootW1 ε = (discPoly ε).realRoot1 := rfl

/-- Definitional unfolding of `rootW2`. -/
theorem rootW2_def (ε : ℝ) : rootW2 ε = (discPoly ε).realRoot2 := rfl

/-- Definitional unfolding of `rootW3`. -/
theorem rootW3_def (ε : ℝ) : rootW3 ε = (discPoly ε).realRoot3 := rfl

/-- Root evaluation $P(w_1(\varepsilon), \varepsilon) = 0$ for all $\varepsilon \in [0, 1]$. -/
theorem eval_discPoly_rootW1 {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    (discPoly ε).toPoly.eval (rootW1 ε) = 0 :=
  Cubic.eval_toPoly_realRoot1 (discCoeff3_pos ε) (discPoly_discr_nonneg hε)
    (deltaZero_discPoly_pos hε)

/-- Root evaluation $P(w_2(\varepsilon), \varepsilon) = 0$ for all $\varepsilon \in [0, 1]$. -/
theorem eval_discPoly_rootW2 {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    (discPoly ε).toPoly.eval (rootW2 ε) = 0 :=
  Cubic.eval_toPoly_realRoot2 (discCoeff3_pos ε) (discPoly_discr_nonneg hε)
    (deltaZero_discPoly_pos hε)

/-- Root evaluation $P(w_3(\varepsilon), \varepsilon) = 0$ for all $\varepsilon \in [0, 1]$. -/
theorem eval_discPoly_rootW3 {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    (discPoly ε).toPoly.eval (rootW3 ε) = 0 :=
  Cubic.eval_toPoly_realRoot3 (discCoeff3_pos ε) (discPoly_discr_nonneg hε)
    (deltaZero_discPoly_pos hε)

/-- Exhaustive real root characterization of $P(\cdot, \varepsilon)$ for $\varepsilon \in [0, 1]$:
$P(z, \varepsilon) = 0$ if and only if $z \in \{w_1(\varepsilon), w_2(\varepsilon),
w_3(\varepsilon)\}$. -/
theorem eval_discPoly_eq_zero_iff {ε : ℝ} (hε : ε ∈ Icc 0 1) {z : ℝ} :
    (discPoly ε).toPoly.eval z = 0 ↔ z = rootW1 ε ∨ z = rootW2 ε ∨ z = rootW3 ε :=
  Cubic.eval_toPoly_eq_zero_iff (discCoeff3_pos ε) (discPoly_discr_nonneg hε)
    (deltaZero_discPoly_pos hε)

/-- Evaluation at $\varepsilon = 0$: $P(z, 0) = 16 z (2z - 1)^2$ has roots $w_1(0) = 0$,
$w_2(0) = 1/2$, and $w_3(0) = 1/2$ (lines 340–342). -/
theorem rootW1_zero : rootW1 0 = 0 := by
  have h0 : discPoly 0 = ⟨64, -64, 16, 0⟩ := by
    ext <;> norm_num [discPoly_def, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  rw [rootW1_def, h0]
  exact Cubic.boundaryDoubleRootWitness_spec.2.2.2.1

/-- Evaluation of $w_2(0) = 1/2$ (line 341). -/
theorem rootW2_zero : rootW2 0 = 1 / 2 := by
  have h0 : discPoly 0 = ⟨64, -64, 16, 0⟩ := by
    ext <;> norm_num [discPoly_def, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  rw [rootW2_def, h0]
  exact Cubic.boundaryDoubleRootWitness_spec.2.2.2.2.1

/-- Evaluation of $w_3(0) = 1/2$ (line 342). -/
theorem rootW3_zero : rootW3 0 = 1 / 2 := by
  have h0 : discPoly 0 = ⟨64, -64, 16, 0⟩ := by
    ext <;> norm_num [discPoly_def, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  rw [rootW3_def, h0]
  exact Cubic.boundaryDoubleRootWitness_spec.2.2.2.2.2

/-- Exact factorization at $\varepsilon = 1$: $P(z, 1) = 27 z (3z^2 + 2z - 1) =
81 (z + 1) z (z - 1/3)$, giving $w_1(1) = -1$, $w_2(1) = 0$, and $w_3(1) = 1/3$ (line 366). -/
theorem rootW_one_eq : rootW1 1 = -1 ∧ rootW2 1 = 0 ∧ rootW3 1 = 1 / 3 := by
  have hroots : (-1 : ℝ) = (discPoly 1).realRoot1 ∧ (0 : ℝ) = (discPoly 1).realRoot2 ∧
      (1 / 3 : ℝ) = (discPoly 1).realRoot3 := by
    refine Cubic.eq_realRoots_of_toPoly_eq (P := discPoly 1) (discCoeff3_pos 1)
      (by norm_num) (by norm_num) ?_
    ext n
    simp only [Cubic.toPoly, discPoly_a, discPoly_b, discPoly_c, discPoly_d,
      discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
    rcases n with _ | _ | _ | _ | n <;>
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_C,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, sub_mul, mul_sub, add_mul, mul_add] <;>
      norm_num
  exact ⟨hroots.1.symm, hroots.2.1.symm, hroots.2.2.symm⟩

/-- Evaluation of $w_1(1) = -1$ (line 366). -/
theorem rootW1_one : rootW1 1 = -1 := rootW_one_eq.1

/-- Evaluation of $w_2(1) = 0$ (line 366). -/
theorem rootW2_one : rootW2 1 = 0 := rootW_one_eq.2.1

/-- Evaluation of $w_3(1) = 1/3$ (line 366). -/
theorem rootW3_one : rootW3 1 = 1 / 3 := rootW_one_eq.2.2

/-- Strict inequality $w_1(\varepsilon) < w_2(\varepsilon)$ for all $\varepsilon \in [0, 1]$
(line 338). -/
theorem rootW1_lt_rootW2 {ε : ℝ} (hε : ε ∈ Icc 0 1) : rootW1 ε < rootW2 ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · rw [rootW1_zero, rootW2_zero]; norm_num
  · exact Cubic.realRoot1_lt_realRoot2_of_discr_pos (discCoeff3_pos ε)
      (discPoly_discr_pos ⟨hε_pos, hε.2⟩)

/-- Strict inequality $w_2(\varepsilon) < w_3(\varepsilon)$ for all $\varepsilon \in (0, 1]$
(line 338). -/
theorem rootW2_lt_rootW3 {ε : ℝ} (hε : ε ∈ Ioc 0 1) : rootW2 ε < rootW3 ε :=
  Cubic.realRoot2_lt_realRoot3_of_discr_pos (discCoeff3_pos ε) (discPoly_discr_pos hε)

/-- Non-strict inequality $w_2(\varepsilon) \le w_3(\varepsilon)$ for all $\varepsilon \in [0, 1]$
(line 338). -/
theorem rootW2_le_rootW3 {ε : ℝ} (hε : ε ∈ Icc 0 1) : rootW2 ε ≤ rootW3 ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · rw [rootW2_zero, rootW3_zero]
  · exact (rootW2_lt_rootW3 ⟨hε_pos, hε.2⟩).le

/-- Double-root coalescence criterion: for $\varepsilon \in [0, 1]$, $w_2(\varepsilon) =
w_3(\varepsilon)$ if and only if $\varepsilon = 0$ (line 338). -/
theorem rootW2_eq_rootW3_iff {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    rootW2 ε = rootW3 ε ↔ ε = 0 := by
  constructor
  · intro heq
    by_contra hne
    have hpos : 0 < ε := lt_of_le_of_ne hε.1 (Ne.symm hne)
    exact (rootW2_lt_rootW3 ⟨hpos, hε.2⟩).ne heq
  · rintro rfl
    rw [rootW2_zero, rootW3_zero]

private lemma continuousOn_discPoly_coeffs :
    ContinuousOn (fun ε ↦ (discPoly ε).a) (Icc 0 1) ∧
    ContinuousOn (fun ε ↦ (discPoly ε).b) (Icc 0 1) ∧
    ContinuousOn (fun ε ↦ (discPoly ε).c) (Icc 0 1) ∧
    ContinuousOn (fun ε ↦ (discPoly ε).d) (Icc 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [discPoly_a, discCoeff3_def] using
      (by fun_prop : Continuous fun ε : ℝ ↦ ε ^ 4 + 16 * ε ^ 2 + 64).continuousOn
  · simpa [discPoly_b, discCoeff2_def] using
      (by fun_prop :
        Continuous fun ε : ℝ ↦ 2 * ε ^ 4 - 20 * ε ^ 3 - 24 * ε ^ 2 + 160 * ε - 64).continuousOn
  · simpa [discPoly_c, discCoeff1_def] using
      (by fun_prop :
        Continuous fun ε : ℝ ↦ ε ^ 4 - 16 * ε ^ 3 + 84 * ε ^ 2 - 112 * ε + 16).continuousOn
  · simpa [discPoly_d, discCoeff0_def] using
      (by fun_prop : Continuous fun ε : ℝ ↦ ε * (4 * ε ^ 2 - 20 * ε + 16)).continuousOn

/-- Continuity of $w_1$ on $[0, 1]$ (line 360). -/
theorem continuousOn_rootW1 : ContinuousOn rootW1 (Icc 0 1) :=
  have hc := continuousOn_discPoly_coeffs
  Cubic.continuousOn_realRoot1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 fun ε hε ↦
    ⟨discCoeff3_pos ε, deltaZero_discPoly_pos hε⟩

/-- Continuity of $w_2$ on $[0, 1]$ (line 360). -/
theorem continuousOn_rootW2 : ContinuousOn rootW2 (Icc 0 1) :=
  have hc := continuousOn_discPoly_coeffs
  Cubic.continuousOn_realRoot2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 fun ε hε ↦
    ⟨discCoeff3_pos ε, deltaZero_discPoly_pos hε⟩

/-- Continuity of $w_3$ on $[0, 1]$ (line 360). -/
theorem continuousOn_rootW3 : ContinuousOn rootW3 (Icc 0 1) :=
  have hc := continuousOn_discPoly_coeffs
  Cubic.continuousOn_realRoot3 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 fun ε hε ↦
    ⟨discCoeff3_pos ε, deltaZero_discPoly_pos hε⟩

private lemma eval_discPoly_eq_mul_roots {ε : ℝ} (hε : ε ∈ Ioc 0 1) (z : ℝ) :
    (discPoly ε).toPoly.eval z =
      discCoeff3 ε * (z - rootW1 ε) * (z - rootW2 ε) * (z - rootW3 ε) :=
  Cubic.eval_toPoly_eq_mul_realRoots (discCoeff3_pos ε) (discPoly_discr_pos hε).le
    (deltaZero_discPoly_pos ⟨hε.1.le, hε.2⟩) z

end OrderedRoots

/-! ### 3. Root Interval Localization and Critical Viscosity $\hat{\varepsilon}$ (Lemma 3) -/

section RootLocalization

/-- **Lemma 3(i)**: $w_1(\varepsilon) < 0$ for all $\varepsilon \in (0, 1]$. -/
theorem rootW1_neg {ε : ℝ} (hε : ε ∈ Ioc 0 1) : rootW1 ε < 0 := by
  rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
  · rw [rootW1_one]; norm_num
  · by_contra hle
    push Not at hle
    have hw12 : rootW1 ε < rootW2 ε := rootW1_lt_rootW2 ⟨hε.1.le, hε_lt.le⟩
    have hw23 : rootW2 ε < rootW3 ε := rootW2_lt_rootW3 hε
    have hev0 : (discPoly ε).toPoly.eval 0 = discCoeff0 ε := by simp
    have hfac := eval_discPoly_eq_mul_roots hε 0
    rw [hev0] at hfac
    have ha3 : 0 < discCoeff3 ε := discCoeff3_pos ε
    have hf1 : 0 - rootW1 ε ≤ 0 := by linarith
    have hf2 : 0 - rootW2 ε < 0 := by linarith
    have hf3 : 0 - rootW3 ε < 0 := by linarith
    have hprod_nonpos :
        discCoeff3 ε * (0 - rootW1 ε) * (0 - rootW2 ε) * (0 - rootW3 ε) ≤ 0 := by
      have h12 : discCoeff3 ε * (0 - rootW1 ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha3.le hf1
      have h123 : 0 ≤ discCoeff3 ε * (0 - rootW1 ε) * (0 - rootW2 ε) :=
        mul_nonneg_of_nonpos_of_nonpos h12 hf2.le
      exact mul_nonpos_of_nonneg_of_nonpos h123 hf3.le
    linarith [discCoeff0_pos ⟨hε.1, hε_lt⟩]

/-- Polynomial identity $P(1/2, \varepsilon) = \frac{9}{8}\varepsilon^2(\varepsilon - 4)^2$
(line 372). -/
theorem eval_discPoly_half (ε : ℝ) :
    (discPoly ε).toPoly.eval (1 / 2) = (9 / 8) * ε ^ 2 * (ε - 4) ^ 2 := by
  rw [eval_discPoly, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  ring

/-- Upper bound $w_3(\varepsilon) < 1/2$ for all $\varepsilon \in (0, 1]$ (line 372). -/
theorem rootW3_lt_half {ε : ℝ} (hε : ε ∈ Ioc 0 1) : rootW3 ε < 1 / 2 := by
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn rootW3 (Icc ε 1) :=
    continuousOn_rootW3.mono (Icc_subset_Icc hε.1.le le_rfl)
  have hmem : (1 / 2 : ℝ) ∈ Icc (rootW3 1) (rootW3 ε) := ⟨by rw [rootW3_one]; norm_num, hge⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hε.2 hcont hmem
  have hc_pos : 0 < c := lt_of_lt_of_le hε.1 hc_mem.1
  have hc_ne4 : c ≠ 4 := by linarith [hc_mem.2]
  have hev_root : (discPoly c).toPoly.eval (1 / 2) = 0 := by
    rw [eval_discPoly_eq_mul_roots ⟨hc_pos, hc_mem.2⟩ (1 / 2), hc_eq]
    ring
  rw [eval_discPoly_half] at hev_root
  have hpos : 0 < (9 / 8) * c ^ 2 * (c - 4) ^ 2 := by
    have : c - 4 ≠ 0 := sub_ne_zero.mpr hc_ne4
    positivity
  linarith

/-- Polynomial identity $P(1/3, \varepsilon) = \frac{16}{27}(\varepsilon - 1)^2
(\varepsilon^2 - 4\varepsilon + 1)$ (line 374). -/
theorem eval_discPoly_one_third (ε : ℝ) :
    (discPoly ε).toPoly.eval (1 / 3) = (16 / 27) * (ε - 1) ^ 2 * (ε ^ 2 - 4 * ε + 1) := by
  rw [eval_discPoly, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  ring

private lemma sqrt_three_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma eval_discPoly_one_third_eq_zero_iff {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    (discPoly ε).toPoly.eval (1 / 3) = 0 ↔ ε = 2 - Real.sqrt 3 := by
  rw [eval_discPoly_one_third]
  have h1 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε.2.ne
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : ε ^ 2 - 4 * ε + 1 = (ε - (2 - Real.sqrt 3)) * (ε - (2 + Real.sqrt 3)) := by
    nlinarith [hs3]
  have h2 : ε - (2 + Real.sqrt 3) ≠ 0 := by linarith [hε.2, sqrt_three_bounds.1]
  rw [hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hleft | hright
    · rcases mul_eq_zero.mp hleft with h0 | hsq
      · norm_num at h0
      · exact absurd (sq_eq_zero_iff.mp hsq) h1
    · rcases mul_eq_zero.mp hright with ha | hb
      · exact sub_eq_zero.mp ha
      · exact absurd hb h2
  · rintro rfl
    ring

private lemma one_third_lt_rootW3_special : 1 / 3 < rootW3 (2 - Real.sqrt 3) := by
  set ε₀ : ℝ := 2 - Real.sqrt 3
  have hε₀_pos : 0 < ε₀ := by linarith [sqrt_three_bounds.2]
  have hε₀_lt : ε₀ < 1 := by linarith [sqrt_three_bounds.1]
  have hε₀_mem : ε₀ ∈ Ioc 0 1 := ⟨hε₀_pos, hε₀_lt.le⟩
  have hev0 : (discPoly ε₀).toPoly.eval (1 / 3) = 0 :=
    (eval_discPoly_one_third_eq_zero_iff ⟨hε₀_pos, hε₀_lt⟩).mpr rfl
  have hfac := eval_discPoly_eq_mul_roots hε₀_mem (1 / 3)
  rw [hev0] at hfac
  have ha3 : 0 < discCoeff3 ε₀ := discCoeff3_pos ε₀
  have hw1_neg : rootW1 ε₀ < 0 := rootW1_neg hε₀_mem
  have hw23 : rootW2 ε₀ < rootW3 ε₀ := rootW2_lt_rootW3 hε₀_mem
  have hroot_cases : 1 / 3 = rootW2 ε₀ ∨ 1 / 3 = rootW3 ε₀ := by
    have hfac' : discCoeff3 ε₀ * ((1 / 3 - rootW1 ε₀) * (1 / 3 - rootW2 ε₀) *
        (1 / 3 - rootW3 ε₀)) = 0 := by linarith [hfac]
    have hprod0 : (1 / 3 - rootW1 ε₀) * (1 / 3 - rootW2 ε₀) * (1 / 3 - rootW3 ε₀) = 0 :=
      (mul_eq_zero.mp hfac').resolve_left ha3.ne'
    rcases mul_eq_zero.mp hprod0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exfalso; linarith [sub_eq_zero.mp h1]
      · exact Or.inl (sub_eq_zero.mp h2)
    · exact Or.inr (sub_eq_zero.mp h3)
  rcases hroot_cases with hw2_eq | hw3_eq
  · linarith [hw2_eq, hw23]
  · exfalso
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hquad : ε₀ ^ 2 = 4 * ε₀ - 1 := by dsimp [ε₀]; nlinarith [hs3]
    have hcube : ε₀ ^ 3 = 15 * ε₀ - 4 := by
      calc ε₀ ^ 3 = ε₀ * ε₀ ^ 2 := by ring
        _ = ε₀ * (4 * ε₀ - 1) := by rw [hquad]
        _ = 4 * ε₀ ^ 2 - ε₀ := by ring
        _ = 4 * (4 * ε₀ - 1) - ε₀ := by rw [hquad]
        _ = 15 * ε₀ - 4 := by ring
    have hquart : ε₀ ^ 4 = 56 * ε₀ - 15 := by
      calc ε₀ ^ 4 = ε₀ * ε₀ ^ 3 := by ring
        _ = ε₀ * (15 * ε₀ - 4) := by rw [hcube]
        _ = 15 * ε₀ ^ 2 - 4 * ε₀ := by ring
        _ = 15 * (4 * ε₀ - 1) - 4 * ε₀ := by rw [hquad]
        _ = 56 * ε₀ - 15 := by ring
    have hderiv_val :
        3 * discCoeff3 ε₀ * (1 / 3) ^ 2 + 2 * discCoeff2 ε₀ * (1 / 3) + discCoeff1 ε₀ =
          (-8 * ε₀ - 4) / 3 := by
      rw [discCoeff3_def, discCoeff2_def, discCoeff1_def, hquart, hcube, hquad]
      ring
    have hderiv_neg :
        3 * discCoeff3 ε₀ * (1 / 3) ^ 2 + 2 * discCoeff2 ε₀ * (1 / 3) + discCoeff1 ε₀ < 0 := by
      rw [hderiv_val]
      linarith
    have hderiv_pos :
        0 < 3 * discCoeff3 ε₀ * (1 / 3) ^ 2 + 2 * discCoeff2 ε₀ * (1 / 3) + discCoeff1 ε₀ := by
      have hid : 3 * discCoeff3 ε₀ * (1 / 3) ^ 2 + 2 * discCoeff2 ε₀ * (1 / 3) + discCoeff1 ε₀ =
          discCoeff3 ε₀ * (1 / 3 - rootW1 ε₀) * (1 / 3 - rootW2 ε₀) := by
        have hp1 := eval_discPoly_eq_mul_roots hε₀_mem (1 / 3 + 1)
        have hm1 := eval_discPoly_eq_mul_roots hε₀_mem (1 / 3 - 1)
        rw [eval_discPoly] at hp1 hm1
        have hdiff : 2 * (3 * discCoeff3 ε₀ * (1 / 3) ^ 2 + 2 * discCoeff2 ε₀ * (1 / 3) +
            discCoeff1 ε₀) =
            2 * discCoeff3 ε₀ * ((1 / 3 - rootW2 ε₀) * (1 / 3 - rootW3 ε₀) +
              (1 / 3 - rootW1 ε₀) * (1 / 3 - rootW3 ε₀) +
              (1 / 3 - rootW1 ε₀) * (1 / 3 - rootW2 ε₀)) := by
          linear_combination hp1 - hm1
        rw [← hw3_eq] at hdiff
        linarith
      rw [hid]
      have hf1 : 0 < 1 / 3 - rootW1 ε₀ := by linarith
      have hf2 : 0 < 1 / 3 - rootW2 ε₀ := by linarith [hw3_eq, hw23]
      positivity
    linarith

/-- Lower bound $1/3 < w_3(\varepsilon)$ for all $\varepsilon \in (0, 1)$ (line 376). -/
theorem one_third_lt_rootW3 {ε : ℝ} (hε : ε ∈ Ioo 0 1) : 1 / 3 < rootW3 ε := by
  by_contra hle
  push Not at hle
  set ε₀ : ℝ := 2 - Real.sqrt 3
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith [sqrt_three_bounds.2]
  have hε₀_lt : ε₀ < 1 := by dsimp [ε₀]; linarith [sqrt_three_bounds.1]
  have hgt := one_third_lt_rootW3_special
  change 1 / 3 < rootW3 ε₀ at hgt
  obtain ⟨c, hc_mem, hc_eq⟩ : ∃ c ∈ Ioo 0 1, rootW3 c = 1 / 3 := by
    rcases le_total ε ε₀ with hle' | hge'
    · have hcont : ContinuousOn rootW3 (Icc ε ε₀) :=
        continuousOn_rootW3.mono (Icc_subset_Icc hε.1.le hε₀_lt.le)
      obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc hle' hcont ⟨hle, hgt.le⟩
      exact ⟨c, ⟨lt_of_lt_of_le hε.1 hc.1, lt_of_le_of_lt hc.2 hε₀_lt⟩, hceq⟩
    · have hcont : ContinuousOn rootW3 (Icc ε₀ ε) :=
        continuousOn_rootW3.mono (Icc_subset_Icc hε₀_pos.le hε.2.le)
      obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc' hge' hcont ⟨hle, hgt.le⟩
      exact ⟨c, ⟨lt_of_lt_of_le hε₀_pos hc.1, lt_of_le_of_lt hc.2 hε.2⟩, hceq⟩
  have hev_root : (discPoly c).toPoly.eval (1 / 3) = 0 := by
    rw [eval_discPoly_eq_mul_roots ⟨hc_mem.1, hc_mem.2.le⟩ (1 / 3), hc_eq]
    ring
  have hc_eq_ε₀ : c = ε₀ := (eval_discPoly_one_third_eq_zero_iff hc_mem).mp hev_root
  rw [hc_eq_ε₀] at hc_eq
  linarith

/-- **Lemma 3(iii)**: $w_3(\varepsilon) \in (1/3, 1/2)$ for all
$\varepsilon \in (0, 1)$, with $w_3(0) = 1/2$ and $w_3(1) = 1/3$ (line 342). -/
theorem rootW3_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo 0 1) : rootW3 ε ∈ Ioo (1 / 3) (1 / 2) :=
  ⟨one_third_lt_rootW3 hε, rootW3_lt_half ⟨hε.1, hε.2.le⟩⟩

/-- Critical viscosity parameter $\hat{\varepsilon} := \frac{2}{3}
(3\sqrt{6} - 2\sqrt{16 - 6\sqrt{6}} - 4) \approx 0.7103$ (, line 341). -/
def epsHat : ℝ :=
  (2 / 3) * (3 * Real.sqrt 6 - 2 * Real.sqrt (16 - 6 * Real.sqrt 6) - 4)

/-- Definitional unfolding of `epsHat`. -/
theorem epsHat_def :
    epsHat = (2 / 3) * (3 * Real.sqrt 6 - 2 * Real.sqrt (16 - 6 * Real.sqrt 6) - 4) := rfl

private lemma inner_epsHat_pos : 0 < 16 - 6 * Real.sqrt 6 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlt : 6 * Real.sqrt 6 < 16 := by
    nlinarith [Real.sqrt_nonneg 6, hs6]
  linarith

/-- Strict positivity $\hat{\varepsilon} > 0$. -/
theorem epsHat_pos : 0 < epsHat := by
  rw [epsHat_def]
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hinner : Real.sqrt (16 - 6 * Real.sqrt 6) ^ 2 = 16 - 6 * Real.sqrt 6 :=
    Real.sq_sqrt inner_epsHat_pos.le
  have h1 : 4 < 3 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, hs6]
  have h2 : 2 * Real.sqrt (16 - 6 * Real.sqrt 6) < 3 * Real.sqrt 6 - 4 := by
    nlinarith [Real.sqrt_nonneg (16 - 6 * Real.sqrt 6), hs6, hinner]
  linarith

/-- Upper bound $\hat{\varepsilon} < 1$. -/
theorem epsHat_lt_one : epsHat < 1 := by
  rw [epsHat_def]
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hinner : Real.sqrt (16 - 6 * Real.sqrt 6) ^ 2 = 16 - 6 * Real.sqrt 6 :=
    Real.sq_sqrt inner_epsHat_pos.le
  have h1 : 11 / 2 < 3 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, hs6]
  have h2 : 3 * Real.sqrt 6 - 11 / 2 < 2 * Real.sqrt (16 - 6 * Real.sqrt 6) := by
    nlinarith [Real.sqrt_nonneg (16 - 6 * Real.sqrt 6), hs6, hinner]
  linarith

/-- Membership $\hat{\varepsilon} \in (0, 1)$. -/
theorem epsHat_mem_Ioo : epsHat ∈ Ioo 0 1 :=
  ⟨epsHat_pos, epsHat_lt_one⟩

/-- Numerical bracket $0.7102 < \hat{\varepsilon} < 0.7104$ confirming $\hat{\varepsilon}
\approx 0.7103$ (, line 341). -/
theorem epsHat_approx : (7102 / 10000 : ℝ) < epsHat ∧ epsHat < (7104 / 10000 : ℝ) := by
  rw [epsHat_def]
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hinner : Real.sqrt (16 - 6 * Real.sqrt 6) ^ 2 = 16 - 6 * Real.sqrt 6 :=
    Real.sq_sqrt inner_epsHat_pos.le
  have hs6_lo : (244948 / 100000 : ℝ) < Real.sqrt 6 := by
    nlinarith [Real.sqrt_nonneg 6, hs6]
  have hs6_hi : Real.sqrt 6 < (244949 / 100000 : ℝ) := by
    nlinarith [Real.sqrt_nonneg 6, hs6]
  have hin_lo : (114151 / 100000 : ℝ) < Real.sqrt (16 - 6 * Real.sqrt 6) := by
    nlinarith [Real.sqrt_nonneg (16 - 6 * Real.sqrt 6), hinner]
  have hin_hi : Real.sqrt (16 - 6 * Real.sqrt 6) < (114155 / 100000 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (16 - 6 * Real.sqrt 6), hinner]
  constructor <;> linarith

/-- Symmetric Laurent-square factorization of $P(1/8, \varepsilon)$ for $\varepsilon \neq 0$
(lines 379–382). -/
theorem eval_discPoly_one_eighth {ε : ℝ} (hε : ε ≠ 0) :
    (discPoly ε).toPoly.eval (1 / 8) =
      (9 * ε ^ 2 / 512) * (9 * (ε + 8 / (3 * ε)) ^ 2 + 96 * (ε + 8 / (3 * ε)) - 608) := by
  rw [eval_discPoly, discCoeff3_def, discCoeff2_def, discCoeff1_def, discCoeff0_def]
  field_simp [hε]
  ring

/-- Unique zero of $P(1/8, \varepsilon)$ on $(0, 1]$ at $\varepsilon = \hat{\varepsilon}$
(line 383). -/
theorem eval_discPoly_one_eighth_eq_zero_iff {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    (discPoly ε).toPoly.eval (1 / 8) = 0 ↔ ε = epsHat := by
  rcases hε with ⟨hε_pos, hε_le⟩
  rw [eval_discPoly_one_eighth hε_pos.ne']
  have hpref : 9 * ε ^ 2 / 512 ≠ 0 := by positivity
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hinner : Real.sqrt (16 - 6 * Real.sqrt 6) ^ 2 = 16 - 6 * Real.sqrt 6 :=
    Real.sq_sqrt inner_epsHat_pos.le
  set y : ℝ := ε + 8 / (3 * ε)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hquad_y : 9 * y ^ 2 + 96 * y - 608 = (3 * y + 16 - 12 * Real.sqrt 6) *
      (3 * y + 16 + 12 * Real.sqrt 6) := by
    nlinarith [hs6]
  have hy_plus_ne : 3 * y + 16 + 12 * Real.sqrt 6 ≠ 0 := by
    have := Real.sqrt_nonneg 6
    linarith
  have hsolve_y : 9 * y ^ 2 + 96 * y - 608 = 0 ↔ y = 4 * Real.sqrt 6 - 16 / 3 := by
    rw [hquad_y, mul_eq_zero]
    constructor
    · rintro (h1 | h2)
      · linarith
      · exact absurd h2 hy_plus_ne
    · intro hy_eq
      left
      linarith
  set rPlus : ℝ := (2 / 3) * (3 * Real.sqrt 6 + 2 * Real.sqrt (16 - 6 * Real.sqrt 6) - 4)
  have hrPlus_gt_one : 1 < rPlus := by
    dsimp [rPlus]
    have h1 : 7 < 3 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, hs6]
    have h2 : 0 ≤ Real.sqrt (16 - 6 * Real.sqrt 6) := Real.sqrt_nonneg _
    linarith
  have hsolve_ε : y = 4 * Real.sqrt 6 - 16 / 3 ↔ ε = epsHat := by
    dsimp [y]
    have hclear : ε + 8 / (3 * ε) = 4 * Real.sqrt 6 - 16 / 3 ↔
        3 * (ε - epsHat) * (ε - rPlus) = 0 := by
      have hpoly : 3 * ε ^ 2 - (12 * Real.sqrt 6 - 16) * ε + 8 =
          3 * (ε - epsHat) * (ε - rPlus) := by
        dsimp [epsHat, rPlus]
        nlinarith [hs6, hinner]
      constructor
      · intro h
        have h1 : 3 * ε ^ 2 + 8 = (12 * Real.sqrt 6 - 16) * ε := by
          have hmul := congr_arg (fun t ↦ 3 * ε * t) h
          field_simp [hε_pos.ne'] at hmul
          linarith
        linarith [hpoly]
      · intro h
        have h1 : 3 * ε ^ 2 - (12 * Real.sqrt 6 - 16) * ε + 8 = 0 := by linarith [hpoly]
        field_simp [hε_pos.ne']
        linarith
    rw [hclear]
    constructor
    · intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | hsub
        · norm_num at h3
        · exact sub_eq_zero.mp hsub
      · exfalso; linarith [sub_eq_zero.mp h2]
    · rintro rfl
      ring
  rw [mul_eq_zero, or_iff_right hpref, hsolve_y, hsolve_ε]

/-- Exact root value $w_2(\hat{\varepsilon}) = 1/8$ (line 341). -/
theorem rootW2_epsHat : rootW2 epsHat = 1 / 8 := by
  have hev0 : (discPoly epsHat).toPoly.eval (1 / 8) = 0 :=
    (eval_discPoly_one_eighth_eq_zero_iff ⟨epsHat_pos, epsHat_lt_one.le⟩).mpr rfl
  have hfac := eval_discPoly_eq_mul_roots ⟨epsHat_pos, epsHat_lt_one.le⟩ (1 / 8)
  rw [hev0] at hfac
  have ha3 : 0 < discCoeff3 epsHat := discCoeff3_pos epsHat
  have hw1 : rootW1 epsHat < 0 := rootW1_neg ⟨epsHat_pos, epsHat_lt_one.le⟩
  have hw3 : 1 / 3 < rootW3 epsHat := one_third_lt_rootW3 epsHat_mem_Ioo
  have hfac' : discCoeff3 epsHat * ((1 / 8 - rootW1 epsHat) * (1 / 8 - rootW2 epsHat) *
      (1 / 8 - rootW3 epsHat)) = 0 := by linarith [hfac]
  have hprod0 : (1 / 8 - rootW1 epsHat) * (1 / 8 - rootW2 epsHat) *
      (1 / 8 - rootW3 epsHat) = 0 :=
    (mul_eq_zero.mp hfac').resolve_left ha3.ne'
  rcases mul_eq_zero.mp hprod0 with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exfalso; linarith [sub_eq_zero.mp h1]
    · exact (sub_eq_zero.mp h2).symm
  · exfalso; linarith [sub_eq_zero.mp h3]

/-- Strict positivity $0 < w_2(\varepsilon)$ for all $\varepsilon \in (0, 1)$. -/
theorem rootW2_pos {ε : ℝ} (hε : ε ∈ Ioo 0 1) : 0 < rootW2 ε := by
  have hev0 : (discPoly ε).toPoly.eval 0 = discCoeff0 ε := by simp
  have hfac := eval_discPoly_eq_mul_roots ⟨hε.1, hε.2.le⟩ 0
  rw [hev0] at hfac
  have ha3 : 0 < discCoeff3 ε := discCoeff3_pos ε
  have hw1 : rootW1 ε < 0 := rootW1_neg ⟨hε.1, hε.2.le⟩
  have hw3 : 1 / 3 < rootW3 ε := one_third_lt_rootW3 hε
  have ha0 : 0 < discCoeff0 ε := discCoeff0_pos hε
  by_contra hle
  push Not at hle
  have hf1 : 0 < 0 - rootW1 ε := by linarith
  have hf2 : 0 ≤ 0 - rootW2 ε := by linarith
  have hf3 : 0 - rootW3 ε < 0 := by linarith
  have hprod_nonpos :
      discCoeff3 ε * (0 - rootW1 ε) * (0 - rootW2 ε) * (0 - rootW3 ε) ≤ 0 := by
    have h12 : 0 ≤ discCoeff3 ε * (0 - rootW1 ε) * (0 - rootW2 ε) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos h12 hf3.le
  linarith

/-- **Lemma 3(ii), left subinterval**: $w_2(\varepsilon) \in (1/8, 1/2)$ for all
$\varepsilon \in (0, \hat{\varepsilon})$ (line 341). -/
theorem rootW2_mem_Ioo_left {ε : ℝ} (hε : ε ∈ Ioo 0 epsHat) :
    rootW2 ε ∈ Ioo (1 / 8) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hcont : ContinuousOn rootW2 (Icc 0 ε) :=
      continuousOn_rootW2.mono (Icc_subset_Icc le_rfl (hε.2.trans epsHat_lt_one).le)
    have hmem : (1 / 8 : ℝ) ∈ Icc (rootW2 ε) (rootW2 0) :=
      ⟨hle, by rw [rootW2_zero]; norm_num⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hε.1.le hcont hmem
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc_mem.1 with rfl | hc_pos
      · rw [rootW2_zero] at hc_eq; norm_num at hc_eq
      · exact hc_pos
    have hc_le1 : c ≤ 1 := (hc_mem.2.trans hε.2.le).trans epsHat_lt_one.le
    have hev_root : (discPoly c).toPoly.eval (1 / 8) = 0 := by
      rw [eval_discPoly_eq_mul_roots ⟨hc_pos, hc_le1⟩ (1 / 8), hc_eq]
      ring
    have hc_eq_hat : c = epsHat :=
      (eval_discPoly_one_eighth_eq_zero_iff ⟨hc_pos, hc_le1⟩).mp hev_root
    linarith [hc_mem.2, hε.2]
  · exact (rootW2_lt_rootW3 ⟨hε.1, (hε.2.trans epsHat_lt_one).le⟩).trans
      (rootW3_lt_half ⟨hε.1, (hε.2.trans epsHat_lt_one).le⟩)

/-- **Lemma 3(ii), right subinterval**: $w_2(\varepsilon) \in (0, 1/8)$ for all
$\varepsilon \in (\hat{\varepsilon}, 1)$ (line 341). -/
theorem rootW2_mem_Ioo_right {ε : ℝ} (hε : ε ∈ Ioo epsHat 1) :
    rootW2 ε ∈ Ioo 0 (1 / 8) := by
  refine ⟨rootW2_pos ⟨epsHat_pos.trans hε.1, hε.2⟩, ?_⟩
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn rootW2 (Icc ε 1) :=
    continuousOn_rootW2.mono (Icc_subset_Icc (epsHat_pos.trans hε.1).le le_rfl)
  have hmem : (1 / 8 : ℝ) ∈ Icc (rootW2 1) (rootW2 ε) :=
    ⟨by rw [rootW2_one]; norm_num, hge⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hε.2.le hcont hmem
  have hc_pos : 0 < c := (epsHat_pos.trans hε.1).trans_le hc_mem.1
  have hev_root : (discPoly c).toPoly.eval (1 / 8) = 0 := by
    rw [eval_discPoly_eq_mul_roots ⟨hc_pos, hc_mem.2⟩ (1 / 8), hc_eq]
    ring
  have hc_eq_hat : c = epsHat :=
    (eval_discPoly_one_eighth_eq_zero_iff ⟨hc_pos, hc_mem.2⟩).mp hev_root
  linarith [hc_mem.1, hε.1]

/-- **Lemma 3**: Complete root exhaustiveness, ordering, continuity,
endpoint values, and interval localization of the three real zeros
$w_1(\varepsilon) < w_2(\varepsilon) \le w_3(\varepsilon)$ of $P(\cdot, \varepsilon)$ for
$\varepsilon \in [0, 1]$ (lines 336–344). -/
theorem discPoly_root_locations :
    (∀ ε ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
      (discPoly ε).toPoly.eval z = 0 ↔ z = rootW1 ε ∨ z = rootW2 ε ∨ z = rootW3 ε) ∧
    (ContinuousOn rootW1 (Icc 0 1) ∧ ContinuousOn rootW2 (Icc 0 1) ∧
      ContinuousOn rootW3 (Icc 0 1)) ∧
    (∀ ε ∈ Icc (0 : ℝ) 1, rootW1 ε < rootW2 ε ∧ rootW2 ε ≤ rootW3 ε ∧
      (rootW2 ε = rootW3 ε ↔ ε = 0)) ∧
    ((∀ ε ∈ Ioc (0 : ℝ) 1, rootW1 ε < 0) ∧ rootW1 0 = 0) ∧
    (epsHat ∈ Ioo (0 : ℝ) 1 ∧
      ((7102 / 10000 : ℝ) < epsHat ∧ epsHat < (7104 / 10000 : ℝ)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) epsHat, rootW2 ε ∈ Ioo (1 / 8) (1 / 2)) ∧
      (∀ ε ∈ Ioo epsHat 1, rootW2 ε ∈ Ioo 0 (1 / 8)) ∧
      rootW2 0 = 1 / 2 ∧ rootW2 epsHat = 1 / 8 ∧ rootW2 1 = 0) ∧
    ((∀ ε ∈ Ioo (0 : ℝ) 1, rootW3 ε ∈ Ioo (1 / 3) (1 / 2)) ∧
      rootW3 0 = 1 / 2 ∧ rootW3 1 = 1 / 3) :=
  ⟨fun _ hε _ ↦ eval_discPoly_eq_zero_iff hε,
    ⟨continuousOn_rootW1, continuousOn_rootW2, continuousOn_rootW3⟩,
    fun _ hε ↦ ⟨rootW1_lt_rootW2 hε, rootW2_le_rootW3 hε, rootW2_eq_rootW3_iff hε⟩,
    ⟨fun _ hε ↦ rootW1_neg hε, rootW1_zero⟩,
    ⟨epsHat_mem_Ioo, epsHat_approx, fun _ hε ↦ rootW2_mem_Ioo_left hε,
      fun _ hε ↦ rootW2_mem_Ioo_right hε, rootW2_zero, rootW2_epsHat, rootW2_one⟩,
    ⟨fun _ hε ↦ rootW3_mem_Ioo hε, rootW3_zero, rootW3_one⟩⟩

/-- Sign characterization of $P(z, \varepsilon)$ for $\varepsilon \in (0, \hat{\varepsilon})$ and
$z \in (1/8, 1/2)$: $P(z, \varepsilon) < 0$ if and only if $z \in (w_2(\varepsilon),
w_3(\varepsilon))$ (line 415). -/
theorem eval_discPoly_neg_iff_of_Ioc {ε z : ℝ} (hε : ε ∈ Ioc 0 1) (hz : z ∈ Ioo (1 / 8) (1 / 2)) :
    (discPoly ε).toPoly.eval z < 0 ↔ z ∈ Ioo (rootW2 ε) (rootW3 ε) := by
  have hw1 : rootW1 ε < z := (rootW1_neg hε).trans (by linarith [hz.1])
  have hw23 : rootW2 ε < rootW3 ε := rootW2_lt_rootW3 hε
  rw [eval_discPoly_eq_mul_roots hε]
  have ha3 : 0 < discCoeff3 ε := discCoeff3_pos ε
  have hf1 : 0 < z - rootW1 ε := by linarith
  constructor
  · intro hneg
    have hprod_neg : (z - rootW2 ε) * (z - rootW3 ε) < 0 := by
      have h12 : 0 < discCoeff3 ε * (z - rootW1 ε) := mul_pos ha3 hf1
      nlinarith [mul_assoc (discCoeff3 ε * (z - rootW1 ε)) (z - rootW2 ε) (z - rootW3 ε)]
    rcases mul_neg_iff.mp hprod_neg with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨h2, h3⟩
    have hf2 : 0 < z - rootW2 ε := by linarith
    have hf3 : z - rootW3 ε < 0 := by linarith
    have hpos : 0 < discCoeff3 ε * (z - rootW1 ε) * (z - rootW2 ε) := by positivity
    exact mul_neg_of_pos_of_neg hpos hf3

/-- Positive sign characterization of $P(z, \varepsilon)$ for $\varepsilon \in (0, 1]$ and
$z \in (1/8, 1/2)$: $0 < P(z, \varepsilon)$ if and only if $z < w_2(\varepsilon)$ or
$w_3(\varepsilon) < z$ (line 418). -/
theorem eval_discPoly_pos_iff_of_Ioc {ε z : ℝ} (hε : ε ∈ Ioc 0 1) (hz : z ∈ Ioo (1 / 8) (1 / 2)) :
    0 < (discPoly ε).toPoly.eval z ↔ z < rootW2 ε ∨ rootW3 ε < z := by
  have hw1 : rootW1 ε < z := (rootW1_neg hε).trans (by linarith [hz.1])
  have hw23 : rootW2 ε < rootW3 ε := rootW2_lt_rootW3 hε
  rw [eval_discPoly_eq_mul_roots hε]
  have ha3 : 0 < discCoeff3 ε := discCoeff3_pos ε
  have hf1 : 0 < z - rootW1 ε := by linarith
  constructor
  · intro hpos
    have hprod_pos : 0 < (z - rootW2 ε) * (z - rootW3 ε) := by
      have h12 : 0 < discCoeff3 ε * (z - rootW1 ε) := mul_pos ha3 hf1
      nlinarith [mul_assoc (discCoeff3 ε * (z - rootW1 ε)) (z - rootW2 ε) (z - rootW3 ε)]
    rcases mul_pos_iff.mp hprod_pos with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (hlt | hgt)
    · have hf2 : z - rootW2 ε < 0 := by linarith
      have hf3 : z - rootW3 ε < 0 := by linarith
      have h12 : discCoeff3 ε * (z - rootW1 ε) * (z - rootW2 ε) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos ha3 hf1) hf2
      exact mul_pos_of_neg_of_neg h12 hf3
    · have hf2 : 0 < z - rootW2 ε := by linarith
      have hf3 : 0 < z - rootW3 ε := by linarith
      positivity

/-- Simplified sign characterization for $\varepsilon \in [\hat{\varepsilon}, 1]$ and
$z \in (1/8, 1/2)$: since $w_2(\varepsilon) \le 1/8 < z$, $P(z, \varepsilon) < 0$ if and only
if $z < w_3(\varepsilon)$, and $0 < P(z, \varepsilon)$ if and only if $w_3(\varepsilon) < z$. -/
theorem eval_discPoly_sign_of_Icc_epsHat {ε z : ℝ} (hε : ε ∈ Icc epsHat 1)
    (hz : z ∈ Ioo (1 / 8) (1 / 2)) :
    ((discPoly ε).toPoly.eval z < 0 ↔ z < rootW3 ε) ∧
      (0 < (discPoly ε).toPoly.eval z ↔ rootW3 ε < z) := by
  have hε_ioc : ε ∈ Ioc 0 1 := ⟨epsHat_pos.trans_le hε.1, hε.2⟩
  have hw2_le : rootW2 ε ≤ 1 / 8 := by
    rcases eq_or_lt_of_le hε.1 with rfl | hgt
    · rw [rootW2_epsHat]
    · rcases eq_or_lt_of_le hε.2 with rfl | hlt1
      · rw [rootW2_one]; norm_num
      · exact (rootW2_mem_Ioo_right ⟨hgt, hlt1⟩).2.le
  have hw2_lt_z : rootW2 ε < z := hw2_le.trans_lt hz.1
  refine ⟨?_, ?_⟩
  · rw [eval_discPoly_neg_iff_of_Ioc hε_ioc hz]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw2_lt_z, h⟩⟩
  · rw [eval_discPoly_pos_iff_of_Ioc hε_ioc hz]
    exact ⟨fun h ↦ h.resolve_left (not_lt.mpr hw2_lt_z.le), Or.inr⟩

end RootLocalization

end Papers.arxiv_2301_11743

end
