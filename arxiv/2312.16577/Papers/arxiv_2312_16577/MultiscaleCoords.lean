module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2312_16577.Model1DRiemann

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Multiscale Slow Coordinates, Curvature Scaling, and Perturbation Hierarchy

Formalization of the slow multiscale variables, chain rules, spherical curvature scaling, and
order-by-order perturbation hierarchy (`var`, `7a`–`7c`, `eqrho`) from Section 3 of
G. N. Koutsokostas, S. Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis,
*Nonlinear instability and solitons in a self-gravitating fluid*, `arXiv:2312.16577v1`
(compiled source `fluid14.tex`, Section 3, lines 576–651), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.slowR1`, `Papers.arxiv_2312_16577.slowT1`,
  `Papers.arxiv_2312_16577.slowT2`, `Papers.arxiv_2312_16577.slowR`,
  `Papers.arxiv_2312_16577.slowR_eq`, `Papers.arxiv_2312_16577.slowR_domain_iff`:
  multiscale slow coordinates (`var`) and radial domain equivalence.
- `Papers.arxiv_2312_16577.multiscale_hasDerivAt_r`,
  `Papers.arxiv_2312_16577.multiscale_hasDerivAt_t`,
  `Papers.arxiv_2312_16577.envelope_hasDerivAt_r`,
  `Papers.arxiv_2312_16577.envelope_hasDerivAt_t`,
  `Papers.arxiv_2312_16577.envelope_hasDerivAt_R1_T1`: fast/slow derivative chain rules and
  traveling-envelope derivatives.
- `Papers.arxiv_2312_16577.radial_curvature_expansion`,
  `Papers.arxiv_2312_16577.radial_curvature_expansion_scaled`: spherical curvature expansion
  $1/r - \epsilon^2/(V T_2) = O(\epsilon^3)$.
- `Papers.arxiv_2312_16577.partialR`, `Papers.arxiv_2312_16577.PerturbationOrderEqs`,
  `Papers.arxiv_2312_16577.perturbationOrderEqs_wave_eq`: order-by-order perturbation system
  (`7a`–`7c`) and reduction to the forced Klein–Gordon/Jeans wave equation (`eqrho`).

## Source correspondence

Formalizes `fluid14.tex` (Section 3, lines 576–651):
equations `\label{6}`, domain characterization (line 605), curvature scaling
(line 617), `\label{7a}`–`\label{7c}`, and `\label{eqrho}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16577

/-! ### Multiscale slow coordinates, chain rules, and curvature scaling -/

/-- First slow spatial coordinate $R_1 = \epsilon (r - r_0)$ (`var`). -/
@[expose]
def slowR1 (ε r0 r : ℝ) : ℝ := ε * (r - r0)

theorem slowR1_def : slowR1 = fun (ε r0 r : ℝ) ↦ ε * (r - r0) := rfl

@[simp]
theorem slowR1_apply (ε r0 r : ℝ) : slowR1 ε r0 r = ε * (r - r0) := rfl

/-- First slow temporal coordinate $T_1 = \epsilon t$ (`var`). -/
@[expose]
def slowT1 (ε t : ℝ) : ℝ := ε * t

theorem slowT1_def : slowT1 = fun (ε t : ℝ) ↦ ε * t := rfl

@[simp]
theorem slowT1_apply (ε t : ℝ) : slowT1 ε t = ε * t := rfl

/-- Second slow temporal coordinate $T_2 = \epsilon^2 t$ (`var`). -/
@[expose]
def slowT2 (ε t : ℝ) : ℝ := ε ^ 2 * t

theorem slowT2_def : slowT2 = fun (ε t : ℝ) ↦ ε ^ 2 * t := rfl

@[simp]
theorem slowT2_apply (ε t : ℝ) : slowT2 ε t = ε ^ 2 * t := rfl

/-- Slow traveling-wave coordinate $R = R_1 - V T_1$ (`var`). -/
@[expose]
def slowR (ε V r0 r t : ℝ) : ℝ := slowR1 ε r0 r - V * slowT1 ε t

theorem slowR_def : slowR = fun (ε V r0 r t : ℝ) ↦ slowR1 ε r0 r - V * slowT1 ε t := rfl

@[simp]
theorem slowR_apply (ε V r0 r t : ℝ) : slowR ε V r0 r t = ε * (r - r0) - V * (ε * t) := rfl

/-- Expanded form $R = \epsilon(r - V t - r_0)$ (line 601). -/
theorem slowR_eq (ε V r0 r t : ℝ) : slowR ε V r0 r t = ε * (r - V * t - r0) := by
  simp only [slowR_apply]
  ring

/-- For $\epsilon > 0$, positivity of the radial coordinate $r > 0$ is equivalent to
$-\epsilon(r_0 + V t) < R$ (line 605). -/
theorem slowR_domain_iff {ε : ℝ} (hε : 0 < ε) (V r0 r t : ℝ) :
    0 < r ↔ -ε * (r0 + V * t) < slowR ε V r0 r t := by
  rw [slowR_eq]
  constructor
  · intro hr
    have hmul : 0 < ε * r := mul_pos hε hr
    linarith [show ε * (r - V * t - r0) = ε * r - ε * (r0 + V * t) by ring]
  · intro hR
    have hmul : 0 < ε * r := by
      linarith [show ε * (r - V * t - r0) = ε * r - ε * (r0 + V * t) by ring]
    exact pos_of_mul_pos_right hmul hε.le

private lemma hasDerivAt_slowPath_r (ε r0 r t : ℝ) :
    HasDerivAt (fun s ↦ (s, t, slowR1 ε r0 s, slowT1 ε t, slowT2 ε t))
      ((1 : ℝ), (0 : ℝ), ε, (0 : ℝ), (0 : ℝ)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 r := hasDerivAt_id r
  have h2 : HasDerivAt (fun _ : ℝ ↦ t) 0 r := hasDerivAt_const r t
  have h3 : HasDerivAt (fun s ↦ slowR1 ε r0 s) ε r := by
    simpa [slowR1_apply] using ((hasDerivAt_id r).sub_const r0).const_mul ε
  have h4 : HasDerivAt (fun _ : ℝ ↦ slowT1 ε t) 0 r := hasDerivAt_const r _
  have h5 : HasDerivAt (fun _ : ℝ ↦ slowT2 ε t) 0 r := hasDerivAt_const r _
  exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))

private lemma hasDerivAt_slowPath_t (ε r0 r t : ℝ) :
    HasDerivAt (fun s ↦ (r, s, slowR1 ε r0 r, slowT1 ε s, slowT2 ε s))
      ((0 : ℝ), (1 : ℝ), (0 : ℝ), ε, ε ^ 2) t := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ r) 0 t := hasDerivAt_const t r
  have h2 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have h3 : HasDerivAt (fun _ : ℝ ↦ slowR1 ε r0 r) 0 t := hasDerivAt_const t _
  have h4 : HasDerivAt (fun s ↦ slowT1 ε s) ε t := by
    simpa [slowT1_apply] using (hasDerivAt_id t).const_mul ε
  have h5 : HasDerivAt (fun s ↦ slowT2 ε s) (ε ^ 2) t := by
    simpa [slowT2_apply] using (hasDerivAt_id t).const_mul (ε ^ 2)
  exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))

/-- Multiscale radial derivative rule
$\frac{d}{dr} F(r, t, R_1, T_1, T_2) = \partial_r F + \epsilon \partial_{R_1} F$. -/
theorem multiscale_hasDerivAt_r {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ × ℝ × ℝ × ℝ → E}
    {dF : (ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] E} {ε r0 r t : ℝ}
    (hF : HasFDerivAt F dF (r, t, slowR1 ε r0 r, slowT1 ε t, slowT2 ε t)) :
    HasDerivAt (fun s ↦ F (s, t, slowR1 ε r0 s, slowT1 ε t, slowT2 ε t))
      (dF (1, 0, 0, 0, 0) + ε • dF (0, 0, 1, 0, 0)) r := by
  have hc := hF.comp_hasDerivAt r (hasDerivAt_slowPath_r ε r0 r t)
  have hlin : dF (1, 0, ε, 0, 0) = dF (1, 0, 0, 0, 0) + ε • dF (0, 0, 1, 0, 0) := by
    have hv : ((1 : ℝ), (0 : ℝ), ε, (0 : ℝ), (0 : ℝ)) =
        (1, 0, 0, 0, 0) + ε • (0, 0, 1, 0, 0) := by
      ext <;> simp
    rw [hv, map_add, map_smul]
  rwa [hlin] at hc

/-- Multiscale temporal derivative rule
$\frac{d}{dt} F(r, t, R_1, T_1, T_2) =
\partial_t F + \epsilon \partial_{T_1} F + \epsilon^2 \partial_{T_2} F$. -/
theorem multiscale_hasDerivAt_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ × ℝ × ℝ × ℝ → E}
    {dF : (ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] E} {ε r0 r t : ℝ}
    (hF : HasFDerivAt F dF (r, t, slowR1 ε r0 r, slowT1 ε t, slowT2 ε t)) :
    HasDerivAt (fun s ↦ F (r, s, slowR1 ε r0 r, slowT1 ε s, slowT2 ε s))
      (dF (0, 1, 0, 0, 0) + ε • dF (0, 0, 0, 1, 0) + (ε ^ 2) • dF (0, 0, 0, 0, 1)) t := by
  have hc := hF.comp_hasDerivAt t (hasDerivAt_slowPath_t ε r0 r t)
  have hlin :
      dF (0, 1, 0, ε, ε ^ 2) =
        dF (0, 1, 0, 0, 0) + ε • dF (0, 0, 0, 1, 0) + (ε ^ 2) • dF (0, 0, 0, 0, 1) := by
    have hv : ((0 : ℝ), (1 : ℝ), (0 : ℝ), ε, ε ^ 2) =
        (0, 1, 0, 0, 0) + ε • (0, 0, 0, 1, 0) + (ε ^ 2) • (0, 0, 0, 0, 1) := by
      ext <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul]
  rwa [hlin] at hc

/-- Radial derivative of an envelope $A(R, T_2)$: $\partial_r A = \epsilon \partial_R A$. -/
theorem envelope_hasDerivAt_r {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ × ℝ → E} {dA : (ℝ × ℝ) →L[ℝ] E} {ε V r0 r t : ℝ}
    (hA : HasFDerivAt A dA (slowR ε V r0 r t, slowT2 ε t)) :
    HasDerivAt (fun s ↦ A (slowR ε V r0 s t, slowT2 ε t)) (ε • dA (1, 0)) r := by
  have hp : HasDerivAt (fun s ↦ (slowR ε V r0 s t, slowT2 ε t)) (ε, (0 : ℝ)) r := by
    have hR : HasDerivAt (fun s ↦ slowR ε V r0 s t) ε r := by
      have h1 : HasDerivAt (fun s ↦ slowR1 ε r0 s) ε r := by
        simpa [slowR1_apply] using ((hasDerivAt_id r).sub_const r0).const_mul ε
      simpa [slowR_def] using h1.sub_const (V * slowT1 ε t)
    exact hR.prodMk (hasDerivAt_const r _)
  have hc := hA.comp_hasDerivAt r hp
  have hlin : dA (ε, 0) = ε • dA (1, 0) := by
    have hv : (ε, (0 : ℝ)) = ε • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hv, map_smul]
  rwa [hlin] at hc

/-- Temporal derivative of an envelope $A(R, T_2)$:
$\partial_t A = -\epsilon V \partial_R A + \epsilon^2 \partial_{T_2} A$. -/
theorem envelope_hasDerivAt_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ × ℝ → E} {dA : (ℝ × ℝ) →L[ℝ] E} {ε V r0 r t : ℝ}
    (hA : HasFDerivAt A dA (slowR ε V r0 r t, slowT2 ε t)) :
    HasDerivAt (fun s ↦ A (slowR ε V r0 r s, slowT2 ε s))
      ((-ε * V) • dA (1, 0) + (ε ^ 2) • dA (0, 1)) t := by
  have hp : HasDerivAt (fun s ↦ (slowR ε V r0 r s, slowT2 ε s)) (-ε * V, ε ^ 2) t := by
    have hR : HasDerivAt (fun s ↦ slowR ε V r0 r s) (-ε * V) t := by
      have hT : HasDerivAt (fun s ↦ V * slowT1 ε s) (V * ε) t := by
        simpa [slowT1_apply] using ((hasDerivAt_id t).const_mul ε).const_mul V
      simp only [slowR_def]
      exact ((hasDerivAt_const t (slowR1 ε r0 r)).sub hT).congr_deriv (by ring)
    have hT2 : HasDerivAt (fun s ↦ slowT2 ε s) (ε ^ 2) t := by
      simpa [slowT2_apply] using (hasDerivAt_id t).const_mul (ε ^ 2)
    exact hR.prodMk hT2
  have hc := hA.comp_hasDerivAt t hp
  have hlin : dA (-ε * V, ε ^ 2) = (-ε * V) • dA (1, 0) + (ε ^ 2) • dA (0, 1) := by
    have hv : (-ε * V, ε ^ 2) =
        (-ε * V) • ((1 : ℝ), (0 : ℝ)) + (ε ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
  rwa [hlin] at hc

/-- Slow-variable derivatives of $A(R_1 - V T_1, T_2)$: $\partial_{R_1} A = \partial_R A$ and
$\partial_{T_1} A = -V \partial_R A$. -/
theorem envelope_hasDerivAt_R1_T1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ × ℝ → E} {dA : (ℝ × ℝ) →L[ℝ] E} {V R1 T1 T2 : ℝ}
    (hA : HasFDerivAt A dA (R1 - V * T1, T2)) :
    HasDerivAt (fun s ↦ A (s - V * T1, T2)) (dA (1, 0)) R1 ∧
      HasDerivAt (fun s ↦ A (R1 - V * s, T2)) ((-V) • dA (1, 0)) T1 := by
  refine ⟨?_, ?_⟩
  · have hp : HasDerivAt (fun s ↦ (s - V * T1, T2)) ((1 : ℝ), (0 : ℝ)) R1 :=
      ((hasDerivAt_id R1).sub_const (V * T1)).prodMk (hasDerivAt_const R1 T2)
    exact hA.comp_hasDerivAt R1 hp
  · have hp : HasDerivAt (fun s ↦ (R1 - V * s, T2)) (-V, (0 : ℝ)) T1 := by
      have h1 : HasDerivAt (fun s ↦ R1 - V * s) (-V) T1 :=
        ((hasDerivAt_const T1 R1).sub ((hasDerivAt_id T1).const_mul V)).congr_deriv (by ring)
      exact h1.prodMk (hasDerivAt_const T1 T2)
    have hc := hA.comp_hasDerivAt T1 hp
    have hlin : dA (-V, 0) = (-V) • dA (1, 0) := by
      have hv : (-V, (0 : ℝ)) = (-V) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hv, map_smul]
    rwa [hlin] at hc

/-- Spherical curvature scaling identity (line 617): for
$r = r_0 + (R + V (T_2 / \epsilon)) / \epsilon$,
$1/r - \epsilon^2/(V T_2) = -\epsilon(R + \epsilon r_0)/(V T_2 r)$. -/
theorem radial_curvature_expansion {ε V T2 R r0 r : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (hT2 : T2 ≠ 0) (hr : r ≠ 0)
    (hrel : r = r0 + (R + V * (T2 / ε)) / ε) :
    1 / r - ε ^ 2 / (V * T2) = -(ε * (R + ε * r0)) / (V * T2 * r) := by
  have hVT2 : V * T2 ≠ 0 := mul_ne_zero hV hT2
  have hVT2r : V * T2 * r ≠ 0 := mul_ne_zero hVT2 hr
  have heps_r : ε ^ 2 * r = V * T2 + ε * (R + ε * r0) := by
    rw [hrel]
    field_simp
    ring
  rw [div_sub_div _ _ hr hVT2, div_eq_div_iff (mul_ne_zero hr hVT2) hVT2r]
  linear_combination -(V * T2 * r) * heps_r

/-- Scaled curvature remainder with $\epsilon^3$ in the numerator when expressed in slow
variables. -/
theorem radial_curvature_expansion_scaled {ε V T2 R r0 r : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (hT2 : T2 ≠ 0) (hr : r ≠ 0)
    (hdenom : V * T2 + ε * (R + ε * r0) ≠ 0)
    (hrel : r = r0 + (R + V * (T2 / ε)) / ε) :
    1 / r - ε ^ 2 / (V * T2) =
      -(ε ^ 3 * (R + ε * r0)) / (V * T2 * (V * T2 + ε * (R + ε * r0))) := by
  rw [radial_curvature_expansion hε hV hT2 hr hrel]
  have hVT2 : V * T2 ≠ 0 := mul_ne_zero hV hT2
  have heps_r : ε ^ 2 * r = V * T2 + ε * (R + ε * r0) := by
    rw [hrel]
    field_simp
    ring
  rw [div_eq_div_iff (mul_ne_zero hVT2 hr) (mul_ne_zero hVT2 hdenom)]
  linear_combination (ε * (R + ε * r0) * (V * T2)) * heps_r

/-! ### Perturbation hierarchy (`7a`–`7c`) and forced wave equation (`eqrho`) -/

/-- Partial derivative with respect to the radial coordinate $r$. -/
@[expose]
noncomputable def partialR (f : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun r' ↦ f r' t) r

theorem partialR_def :
    partialR = fun (f : ℝ → ℝ → ℝ) (r t : ℝ) ↦ deriv (fun r' ↦ f r' t) r :=
  rfl

@[simp]
theorem partialR_apply (f : ℝ → ℝ → ℝ) (r t : ℝ) :
    partialR f r t = deriv (fun r' ↦ f r' t) r :=
  rfl

/-- Order-by-order perturbation system (`7a`–`7c`, lines 630–636):
$\partial_t \rho_j + \partial_r u_j = f_j$,
$\partial_t u_j + \partial_r \rho_j + \partial_r \Phi_j = g_j$,
$\partial_r^2 \Phi_j - \rho_j = h_j$. -/
@[expose]
def PerturbationOrderEqs (f g h ρ u Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ r t, partialT ρ r t + partialR u r t = f r t) ∧
    (∀ r t, partialT u r t + partialR ρ r t + partialR Φ r t = g r t) ∧
    (∀ r t, partialR (partialR Φ) r t - ρ r t = h r t)

theorem perturbationOrderEqs_iff (f g h ρ u Φ : ℝ → ℝ → ℝ) :
    PerturbationOrderEqs f g h ρ u Φ ↔
      (∀ r t, partialT ρ r t + partialR u r t = f r t) ∧
        (∀ r t, partialT u r t + partialR ρ r t + partialR Φ r t = g r t) ∧
        (∀ r t, partialR (partialR Φ) r t - ρ r t = h r t) :=
  Iff.rfl

private lemma partialR_eq_fderiv {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (r t : ℝ) :
    partialR u r t = fderiv ℝ (Function.uncurry u) (r, t) (1, 0) := by
  have hp : HasDerivAt (fun r' : ℝ ↦ (r', t)) ((1 : ℝ), (0 : ℝ)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
  have hd : HasDerivAt (fun r' ↦ Function.uncurry u (r', t))
      (fderiv ℝ (Function.uncurry u) (r, t) (1, 0)) r :=
    (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt r hp
  simpa [partialR_apply, Function.uncurry] using hd.deriv

private lemma partialT_eq_fderiv {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (r t : ℝ) :
    partialT u r t = fderiv ℝ (Function.uncurry u) (r, t) (0, 1) := by
  have hp : HasDerivAt (fun t' : ℝ ↦ (r, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  have hd : HasDerivAt (fun t' ↦ Function.uncurry u (r, t'))
      (fderiv ℝ (Function.uncurry u) (r, t) (0, 1)) t :=
    (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t hp
  simpa [partialT_apply, Function.uncurry] using hd.deriv

private lemma contDiff2_partial_comm {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (r t : ℝ) :
    partialT (partialR u) r t = partialR (partialT u) r t := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ (Function.uncurry u)) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h1 : partialR u = fun r' t' ↦ fderiv ℝ (Function.uncurry u) (r', t') (1, 0) := by
    ext r' t'; exact partialR_eq_fderiv hu1 r' t'
  have h2 : partialT u = fun r' t' ↦ fderiv ℝ (Function.uncurry u) (r', t') (0, 1) := by
    ext r' t'; exact partialT_eq_fderiv hu1 r' t'
  have hpT : HasDerivAt (fun t' : ℝ ↦ (r, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  have hdT :
      HasDerivAt (fun t' ↦ fderiv ℝ (Function.uncurry u) (r, t') (1, 0))
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, t) (0, 1) (1, 0)) t := by
    have hc := (hdf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hpT)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hc
  have hpR : HasDerivAt (fun r' : ℝ ↦ (r', t)) ((1 : ℝ), (0 : ℝ)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
  have hdR :
      HasDerivAt (fun r' ↦ fderiv ℝ (Function.uncurry u) (r', t) (0, 1))
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (r, t) (1, 0) (0, 1)) r := by
    have hc := (hdf.differentiableAt.hasFDerivAt.comp_hasDerivAt r hpR)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt r hc
  have hsymm := (hu.contDiffAt (x := (r, t))).isSymmSndFDerivAt (by norm_num)
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  rw [partialT_apply, h1, hdT.deriv, partialR_apply, h2, hdR.deriv, hsymm]

private lemma contDiff2_differentiableAt_partialR_r {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (r t : ℝ) :
    DifferentiableAt ℝ (fun r' ↦ partialR u r' t) r := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ (Function.uncurry u)) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h1 : (fun r' ↦ partialR u r' t) =
      fun r' ↦ fderiv ℝ (Function.uncurry u) (r', t) (1, 0) := by
    ext r'; exact partialR_eq_fderiv hu1 r' t
  rw [h1]
  have hpR : HasDerivAt (fun r' : ℝ ↦ (r', t)) ((1 : ℝ), (0 : ℝ)) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
  have hc := hdf.differentiableAt.hasFDerivAt.comp_hasDerivAt r hpR
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt r
    hc).differentiableAt

/-- Derivation of the forced Klein–Gordon/Jeans wave equation (`eqrho`, line 645) from the
order-by-order perturbation system (`7a`–`7c`):
$\partial_t^2 \rho_j - \partial_r^2 \rho_j - \rho_j = \partial_t f_j - \partial_r g_j + h_j$. -/
theorem perturbationOrderEqs_wave_eq {f g h ρ u Φ : ℝ → ℝ → ℝ}
    (heq : PerturbationOrderEqs f g h ρ u Φ)
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hf : ∀ r t, DifferentiableAt ℝ (f r) t)
    (hg : ∀ r t, DifferentiableAt ℝ (fun r' ↦ g r' t) r) :
    ∀ r t,
      partialT (partialT ρ) r t - partialR (partialR ρ) r t - ρ r t =
        partialT f r t - partialR g r t + h r t := by
  obtain ⟨hcont, heul, hpois⟩ := heq
  intro r t
  have h1 : partialT ρ r = fun t' ↦ f r t' - partialR u r t' := by
    ext t'
    linarith [hcont r t']
  have hdiff_ut : DifferentiableAt ℝ (partialR u r) t := by
    have hsub : (fun t' ↦ f r t' - partialT ρ r t') = partialR u r := by
      ext t'; linarith [hcont r t']
    rw [← hsub]
    have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by norm_num)
    have hρt : DifferentiableAt ℝ (partialT ρ r) t := by
      have hrt : partialT ρ r = fun t' ↦ fderiv ℝ (Function.uncurry ρ) (r, t') (0, 1) := by
        ext t'; exact partialT_eq_fderiv hρ1 r t'
      rw [hrt]
      have hdf : Differentiable ℝ (fderiv ℝ (Function.uncurry ρ)) :=
        (hρ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      have hpT : HasDerivAt (fun t' : ℝ ↦ (r, t')) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
        (hdf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hpT)).differentiableAt
    exact (hf r t).sub hρt
  have h2 : partialT (partialT ρ) r t = partialT f r t - partialT (partialR u) r t := by
    simp only [partialT_apply, h1]
    exact deriv_fun_sub (hf r t) hdiff_ut
  have h3 : (fun r' ↦ partialT u r' t) =
      fun r' ↦ g r' t - partialR ρ r' t - partialR Φ r' t := by
    ext r'
    linarith [heul r' t]
  have hdiff_ρr := contDiff2_differentiableAt_partialR_r hρ r t
  have hdiff_Φr := contDiff2_differentiableAt_partialR_r hΦ r t
  have h4 :
      partialR (partialT u) r t =
        partialR g r t - partialR (partialR ρ) r t - partialR (partialR Φ) r t := by
    have hd1 :
        deriv (fun r' ↦ g r' t - partialR ρ r' t - partialR Φ r' t) r =
          deriv (fun r' ↦ g r' t - partialR ρ r' t) r - deriv (fun r' ↦ partialR Φ r' t) r :=
      deriv_fun_sub ((hg r t).sub hdiff_ρr) hdiff_Φr
    have hd2 :
        deriv (fun r' ↦ g r' t - partialR ρ r' t) r =
          deriv (fun r' ↦ g r' t) r - deriv (fun r' ↦ partialR ρ r' t) r :=
      deriv_fun_sub (hg r t) hdiff_ρr
    rw [partialR_apply, h3, hd1, hd2]
    rfl
  rw [h2, contDiff2_partial_comm hu r t, h4, ← hpois r t]
  ring

end Papers.arxiv_2312_16577
