module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.ContinuousSymmetricCriticality
public import Papers.arxiv_2308_05082.DiscreteSchrodingerWaves
public import Papers.arxiv_2308_05082.DiscreteStencils
public import Papers.arxiv_2308_05082.DiscreteSymmetricCriticality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete Wave and Discrete Schrödinger DEL Stencil Derivations

This module derives the explicit 5-point discrete wave Euler--Lagrange equation and 9-point
discrete Schrödinger Euler--Lagrange equation from `del3ptStencil` and `del4ptStencil`
(`VariationalPrinciples.tex` `ex:DiscreteWave`, `ex:DiscreteSE`, `eq:LdWave2d`, `eq:DELWave2d`,
`eq:SELd`, `eq:SEDEL`), bridges the linear Schrödinger stencil to `discreteSETimeDeriv`,
`discreteSESpaceLaplacian`, and `discreteSEMidpointAvg`, and proves counterexamples to three
printed-formula discrepancies in `ex:DiscreteSE`.

## Main declarations

* `Papers.arxiv_2308_05082.del3ptStencil_discreteWave`: reduction of the 7-point DEL stencil
  of `discreteWaveLd` to the 5-point discrete wave equation (`eq:DELWave2d`).
* `Papers.arxiv_2308_05082.discreteSELd`,
  `Papers.arxiv_2308_05082.del4ptStencil_discreteSE_apply`,
  `Papers.arxiv_2308_05082.del4ptStencil_discreteSE_iff`,
  `Papers.arxiv_2308_05082.del4ptStencil_discreteSE_linear_sampled`: 4-point discrete
  Schrödinger Lagrangian (`eq:SELd`), exact 9-point DEL equivalence (`eq:SEDEL`), and bridge to
  the linear Schrödinger stencil operators.
* `Papers.arxiv_2308_05082.discreteSE_potential_printed_ne_true`,
  `Papers.arxiv_2308_05082.discreteSE_cellIndex_mismatch`,
  `Papers.arxiv_2308_05082.discreteSE_Dx2_printed_ne_true`: compiling counterexamples to the
  missing modulus-squared, backward cell indexing, and omitted middle-row weight `2` in `D_x^2`
  in `ex:DiscreteSE`.

## Source correspondence

* `VariationalPrinciples.tex`: `ex:DiscreteWave` (`eq:LdWave2d`, `eq:DELWave2d`, lines 259–278)
  and `ex:DiscreteSE` (`eq:SELd`, `eq:SEDEL`, lines 291–324).

## Formalization Notes

1. `VariationalPrinciples.tex` `ex:DiscreteSE` writes `V'(m Ψ) m Ψ` instead of `V'(|m Ψ|^2) m Ψ`;
   see `discreteSE_potential_printed_ne_true`.
2. `VariationalPrinciples.tex` `ex:DiscreteSE` indexes `m^{i,j}` over backward cells instead of
   forward cells `{i, i + 1} × {j, j + 1}`; see `discreteSE_cellIndex_mismatch`.
3. `VariationalPrinciples.tex` line 308 omits the middle-row weight `2` in `{\D_x^2}^i_j Ψ`; see
   `discreteSE_Dx2_printed_ne_true`.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

namespace Papers.arxiv_2308_05082

/-! ### Discrete Wave and Discrete Schrödinger Stencil Reductions -/

section WaveAndSEStencils

/-- **5-point discrete wave Euler--Lagrange reduction:**
For differentiable potential `V : ℝ → ℝ`, the 7-point DEL stencil `del3ptStencil` of
`discreteWaveLd Δt Δx V` reduces to the 5-point finite-difference wave equation:
`del3ptStencil (discreteWaveLd Δt Δx V) U i j 1 = -((U (i - 1) j - 2 * U i j + U (i + 1) j) / Δt^2`
`- (U i (j - 1) - 2 * U i j + U i (j + 1)) / Δx^2 + V'(U i j))`. -/
theorem del3ptStencil_discreteWave (Δt Δx : ℝ) {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (U : ℤ → ℤ → ℝ) (i j : ℤ) :
    del3ptStencil (discreteWaveLd Δt Δx V) U i j 1 =
      -((U (i - 1) j - 2 * U i j + U (i + 1) j) / Δt ^ 2 -
        (U i (j - 1) - 2 * U i j + U i (j + 1)) / Δx ^ 2 + deriv V (U i j)) := by
  rw [del3ptStencil_def]
  have hd1 : HasDerivAt (fun y : ℝ ↦ discreteWaveLd Δt Δx V (y, U (i + 1) j, U i (j + 1)))
      (-((U (i + 1) j - U i j) / Δt ^ 2) + ((U i (j + 1) - U i j) / Δx ^ 2) - deriv V (U i j))
      (U i j) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * ((U (i + 1) j - y) / Δt) ^ 2)
        (-((U (i + 1) j - U i j) / Δt ^ 2)) (U i j) := by
      have hi : HasDerivAt (fun y : ℝ ↦ (U (i + 1) j - y) / Δt) (-1 / Δt) (U i j) :=
        (((hasDerivAt_const (U i j) (U (i + 1) j)).fun_sub
          (hasDerivAt_id (U i j))).div_const Δt).congr_deriv (by ring)
      exact ((hi.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * ((U i (j + 1) - y) / Δx) ^ 2)
        (-((U i (j + 1) - U i j) / Δx ^ 2)) (U i j) := by
      have hi : HasDerivAt (fun y : ℝ ↦ (U i (j + 1) - y) / Δx) (-1 / Δx) (U i j) :=
        (((hasDerivAt_const (U i j) (U i (j + 1))).fun_sub
          (hasDerivAt_id (U i j))).div_const Δx).congr_deriv (by ring)
      exact ((hi.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have h3 : HasDerivAt V (deriv V (U i j)) (U i j) := (hV (U i j)).hasDerivAt
    simpa [discreteWaveLd_def, sub_eq_add_neg] using ((h1.fun_sub h2).fun_sub h3).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ discreteWaveLd Δt Δx V (U (i - 1) j, y, U (i - 1) (j + 1)))
      ((U i j - U (i - 1) j) / Δt ^ 2) (U i j) := by
    have hi : HasDerivAt (fun y : ℝ ↦ (y - U (i - 1) j) / Δt) (1 / Δt) (U i j) :=
      (((hasDerivAt_id (U i j)).sub_const (U (i - 1) j)).div_const Δt).congr_deriv (by ring)
    have hp := (hi.pow 2).const_mul (1 / 2 : ℝ)
    have hconst := hasDerivAt_const (U i j)
      ((1 / 2 : ℝ) * ((U (i - 1) (j + 1) - U (i - 1) j) / Δx) ^ 2 + V (U (i - 1) j))
    simpa [discreteWaveLd_def, sub_add_eq_sub_sub] using (hp.fun_sub hconst).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun y : ℝ ↦ discreteWaveLd Δt Δx V (U i (j - 1), U (i + 1) (j - 1), y))
      (-((U i j - U i (j - 1)) / Δx ^ 2)) (U i j) := by
    have hi : HasDerivAt (fun y : ℝ ↦ (y - U i (j - 1)) / Δx) (1 / Δx) (U i j) :=
      (((hasDerivAt_id (U i j)).sub_const (U i (j - 1))).div_const Δx).congr_deriv (by ring)
    have hp := (hi.pow 2).const_mul (1 / 2 : ℝ)
    have hc1 := hasDerivAt_const (U i j)
      ((1 / 2 : ℝ) * ((U (i + 1) (j - 1) - U i (j - 1)) / Δt) ^ 2)
    have hc2 := hasDerivAt_const (U i j) (V (U i (j - 1)))
    simpa [discreteWaveLd_def] using ((hc1.fun_sub hp).fun_sub hc2).congr_deriv (by ring)
  have hsum := ((hd1.fun_add hd2).fun_add hd3)
  change deriv (fun y : ℝ ↦
      discreteWaveLd Δt Δx V (y, U (i + 1) j, U i (j + 1)) +
      discreteWaveLd Δt Δx V (U (i - 1) j, y, U (i - 1) (j + 1)) +
      discreteWaveLd Δt Δx V (U i (j - 1), U (i + 1) (j - 1), y)) (U i j) = _
  rw [hsum.deriv]
  ring

/-- Real-valued 4-point discrete Schrödinger cell Lagrangian on a forward cell
`(z₁, z₂, z₃, z₄) = (Ψ^i_j, Ψ^{i+1}_j, Ψ^i_{j+1}, Ψ^{i+1}_{j+1})`. -/
noncomputable def discreteSELd (hbar Δt Δx : ℝ) (V : ℝ → ℝ) (z : ℂ × ℂ × ℂ × ℂ) : ℝ :=
  let mΨ : ℂ := (z.1 + z.2.1 + z.2.2.1 + z.2.2.2) / 4
  let dtΨ : ℂ := ((z.2.1 - z.1) + (z.2.2.2 - z.2.2.1)) / (2 * (Δt : ℂ))
  let dxΨ : ℂ := ((z.2.2.1 - z.1) + (z.2.2.2 - z.2.1)) / (2 * (Δx : ℂ))
  schrodingerContLagrangian hbar V mΨ dtΨ dxΨ

theorem discreteSELd_def (hbar Δt Δx : ℝ) (V : ℝ → ℝ) (z : ℂ × ℂ × ℂ × ℂ) :
    discreteSELd hbar Δt Δx V z =
      schrodingerContLagrangian hbar V
        ((z.1 + z.2.1 + z.2.2.1 + z.2.2.2) / 4)
        (((z.2.1 - z.1) + (z.2.2.2 - z.2.2.1)) / (2 * (Δt : ℂ)))
        (((z.2.2.1 - z.1) + (z.2.2.2 - z.2.1)) / (2 * (Δx : ℂ))) := rfl

private lemma schrodingerContLagrangian_eq_re_im (hbar : ℝ) (V : ℝ → ℝ) (m dt dx : ℂ) :
    schrodingerContLagrangian hbar V m dt dx =
      hbar * (m.im * dt.re - m.re * dt.im) - (dx.re ^ 2 + dx.im ^ 2) -
        V (m.re ^ 2 + m.im ^ 2) := by
  rw [schrodingerContLagrangian_def]
  have h1 : ((Complex.I * (hbar : ℂ) / 2) *
      (starRingEnd ℂ m * dt - m * starRingEnd ℂ dt)).re =
      hbar * (m.im * dt.re - m.re * dt.im) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ‖dx‖ ^ 2 = dx.re ^ 2 + dx.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : ‖m‖ ^ 2 = m.re ^ 2 + m.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2, h3]

private lemma hasFDerivAt_re_affine (c₀ : ℂ) (α : ℝ) (y : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ (c₀ + (α : ℂ) * z).re) (α • Complex.reCLM) y := by
  have hfn : (fun z : ℂ ↦ (c₀ + (α : ℂ) * z).re) = fun z ↦ c₀.re + α * z.re := by
    ext z; simp
  rw [hfn]
  have h := (hasFDerivAt_const c₀.re y).fun_add
    ((Complex.reCLM.hasFDerivAt (x := y)).const_mul α)
  rw [zero_add] at h
  exact h

private lemma hasFDerivAt_im_affine (c₀ : ℂ) (α : ℝ) (y : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ (c₀ + (α : ℂ) * z).im) (α • Complex.imCLM) y := by
  have hfn : (fun z : ℂ ↦ (c₀ + (α : ℂ) * z).im) = fun z ↦ c₀.im + α * z.im := by
    ext z; simp
  rw [hfn]
  have h := (hasFDerivAt_const c₀.im y).fun_add
    ((Complex.imCLM.hasFDerivAt (x := y)).const_mul α)
  rw [zero_add] at h
  exact h

private lemma hasFDerivAt_schrodingerAffine (hbar : ℝ) {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (m₀ dt₀ dx₀ : ℂ) (α β γ : ℝ) (y : ℂ) :
    let m : ℂ := m₀ + (α : ℂ) * y
    let dt : ℂ := dt₀ + (β : ℂ) * y
    let dx : ℂ := dx₀ + (γ : ℂ) * y
    let w : ℂ :=
      ((hbar * α : ℝ) : ℂ) * (Complex.I * dt) - ((hbar * β : ℝ) : ℂ) * (Complex.I * m) -
        ((2 * γ : ℝ) : ℂ) * dx - ((2 * α * deriv V (‖m‖ ^ 2) : ℝ) : ℂ) * m
    HasFDerivAt
      (fun z : ℂ ↦ schrodingerContLagrangian hbar V
        (m₀ + (α : ℂ) * z) (dt₀ + (β : ℂ) * z) (dx₀ + (γ : ℂ) * z))
      (w.re • Complex.reCLM + w.im • Complex.imCLM) y := by
  intro m dt dx w
  have hm_re := hasFDerivAt_re_affine m₀ α y
  have hm_im := hasFDerivAt_im_affine m₀ α y
  have hdt_re := hasFDerivAt_re_affine dt₀ β y
  have hdt_im := hasFDerivAt_im_affine dt₀ β y
  have hdx_re := hasFDerivAt_re_affine dx₀ γ y
  have hdx_im := hasFDerivAt_im_affine dx₀ γ y
  have ht1 := ((hm_im.mul hdt_re).fun_sub (hm_re.mul hdt_im)).const_mul hbar
  have ht2 := ((hasDerivAt_pow 2 dx.re).comp_hasFDerivAt y hdx_re).fun_add
    ((hasDerivAt_pow 2 dx.im).comp_hasFDerivAt y hdx_im)
  have hnorm_m : ‖m‖ ^ 2 = m.re ^ 2 + m.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hm_sq : HasFDerivAt (fun z : ℂ ↦ (m₀ + (α : ℂ) * z).re ^ 2 + (m₀ + (α : ℂ) * z).im ^ 2)
      (m.re • (2 • (α • Complex.reCLM)) + m.im • (2 • (α • Complex.imCLM))) y := by
    have d1 := (hasDerivAt_pow 2 m.re).comp_hasFDerivAt y hm_re
    have d2 := (hasDerivAt_pow 2 m.im).comp_hasFDerivAt y hm_im
    refine (d1.fun_add d2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [m]; ring
  have hVd : HasDerivAt V (deriv V (m.re ^ 2 + m.im ^ 2)) (m.re ^ 2 + m.im ^ 2) :=
    (hV _).hasDerivAt
  have ht3_base := hVd.comp_hasFDerivAt y hm_sq
  have ht3 : HasFDerivAt
      (fun z : ℂ ↦ V ((m₀ + (α : ℂ) * z).re ^ 2 + (m₀ + (α : ℂ) * z).im ^ 2))
      (deriv V (‖m‖ ^ 2) •
        (m.re • (2 • (α • Complex.reCLM)) + m.im • (2 • (α • Complex.imCLM)))) y := by
    rw [hnorm_m]; exact ht3_base
  have hfn : (fun z : ℂ ↦ schrodingerContLagrangian hbar V
        (m₀ + (α : ℂ) * z) (dt₀ + (β : ℂ) * z) (dx₀ + (γ : ℂ) * z)) =
      fun z ↦ hbar * ((m₀ + (α : ℂ) * z).im * (dt₀ + (β : ℂ) * z).re -
          (m₀ + (α : ℂ) * z).re * (dt₀ + (β : ℂ) * z).im) -
        ((dx₀ + (γ : ℂ) * z).re ^ 2 + (dx₀ + (γ : ℂ) * z).im ^ 2) -
        V ((m₀ + (α : ℂ) * z).re ^ 2 + (m₀ + (α : ℂ) * z).im ^ 2) := by
    ext z; exact schrodingerContLagrangian_eq_re_im hbar V _ _ _
  rw [hfn]
  refine ((ht1.fun_sub ht2).fun_sub ht3).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [w, m, dt, dx, sub_apply, add_apply, smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **9-point discrete Schrödinger Euler--Lagrange pairing identity:**
Evaluating `del4ptStencil (discreteSELd hbar Δt Δx V) Ψ i j` on any direction `v : ℂ` gives the
real pairing with `2 * (i ħ D_t Ψ + D_x^2 Ψ - (1/4) ∑_{□} V'(|m_□ Ψ|^2) m_□ Ψ)`. -/
theorem del4ptStencil_discreteSE_apply (hbar Δt Δx : ℝ) (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0)
    {V : ℝ → ℝ} (hV : Differentiable ℝ V) (Ψ : ℤ → ℤ → ℂ) (i j : ℤ) (v : ℂ) :
    let cellMid (i' j' : ℤ) : ℂ :=
      (Ψ i' j' + Ψ (i' + 1) j' + Ψ i' (j' + 1) + Ψ (i' + 1) (j' + 1)) / 4
    let Dt : ℂ :=
      ((Ψ (i + 1) (j - 1) - Ψ (i - 1) (j - 1)) + 2 * (Ψ (i + 1) j - Ψ (i - 1) j) +
        (Ψ (i + 1) (j + 1) - Ψ (i - 1) (j + 1))) / (8 * (Δt : ℂ))
    let Dx2 : ℂ :=
      ((Ψ (i - 1) (j - 1) - 2 * Ψ (i - 1) j + Ψ (i - 1) (j + 1)) +
        2 * (Ψ i (j - 1) - 2 * Ψ i j + Ψ i (j + 1)) +
        (Ψ (i + 1) (j - 1) - 2 * Ψ (i + 1) j + Ψ (i + 1) (j + 1))) / (4 * (Δx : ℂ) ^ 2)
    let potSum : ℂ :=
      ((deriv V (‖cellMid (i - 1) (j - 1)‖ ^ 2) : ℝ) : ℂ) * cellMid (i - 1) (j - 1) +
      ((deriv V (‖cellMid i (j - 1)‖ ^ 2) : ℝ) : ℂ) * cellMid i (j - 1) +
      ((deriv V (‖cellMid (i - 1) j‖ ^ 2) : ℝ) : ℂ) * cellMid (i - 1) j +
      ((deriv V (‖cellMid i j‖ ^ 2) : ℝ) : ℂ) * cellMid i j
    let res : ℂ := 2 * (Complex.I * (hbar : ℂ) * Dt + Dx2 - (1 / 4 : ℂ) * potSum)
    del4ptStencil (discreteSELd hbar Δt Δx V) Ψ i j v = (starRingEnd ℂ res * v).re := by
  intro cellMid Dt Dx2 potSum res
  have hΔtC : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt
  have hΔxC : (Δx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔx
  let m₀₀ := (Ψ (i + 1) j + Ψ i (j + 1) + Ψ (i + 1) (j + 1)) / 4
  let dt₀₀ := (Ψ (i + 1) j + Ψ (i + 1) (j + 1) - Ψ i (j + 1)) / (2 * (Δt : ℂ))
  let dx₀₀ := (Ψ i (j + 1) + Ψ (i + 1) (j + 1) - Ψ (i + 1) j) / (2 * (Δx : ℂ))
  let m₁₀ := (Ψ (i - 1) j + Ψ (i - 1) (j + 1) + Ψ i (j + 1)) / 4
  let dt₁₀ := (Ψ i (j + 1) - Ψ (i - 1) j - Ψ (i - 1) (j + 1)) / (2 * (Δt : ℂ))
  let dx₁₀ := (Ψ (i - 1) (j + 1) - Ψ (i - 1) j + Ψ i (j + 1)) / (2 * (Δx : ℂ))
  let m₀₁ := (Ψ i (j - 1) + Ψ (i + 1) (j - 1) + Ψ (i + 1) j) / 4
  let dt₀₁ := (Ψ (i + 1) (j - 1) - Ψ i (j - 1) + Ψ (i + 1) j) / (2 * (Δt : ℂ))
  let dx₀₁ := (Ψ (i + 1) j - Ψ i (j - 1) - Ψ (i + 1) (j - 1)) / (2 * (Δx : ℂ))
  let m₁₁ := (Ψ (i - 1) (j - 1) + Ψ i (j - 1) + Ψ (i - 1) j) / 4
  let dt₁₁ := (Ψ i (j - 1) - Ψ (i - 1) (j - 1) - Ψ (i - 1) j) / (2 * (Δt : ℂ))
  let dx₁₁ := (Ψ (i - 1) j - Ψ (i - 1) (j - 1) - Ψ i (j - 1)) / (2 * (Δx : ℂ))
  have hc00 : (fun y : ℂ ↦ discreteSELd hbar Δt Δx V (y, Ψ (i + 1) j, Ψ i (j + 1),
        Ψ (i + 1) (j + 1))) = fun y ↦ schrodingerContLagrangian hbar V
        (m₀₀ + ((1 / 4 : ℝ) : ℂ) * y) (dt₀₀ + ((-1 / (2 * Δt) : ℝ) : ℂ) * y)
        (dx₀₀ + ((-1 / (2 * Δx) : ℝ) : ℂ) * y) := by
    ext y; rw [discreteSELd_def]; dsimp only [m₀₀, dt₀₀, dx₀₀]; congr 1 <;>
      [push_cast; (push_cast; field_simp [hΔtC]); (push_cast; field_simp [hΔxC])] <;> ring
  have hc10 : (fun y : ℂ ↦ discreteSELd hbar Δt Δx V (Ψ (i - 1) j, y, Ψ (i - 1) (j + 1),
        Ψ i (j + 1))) = fun y ↦ schrodingerContLagrangian hbar V
        (m₁₀ + ((1 / 4 : ℝ) : ℂ) * y) (dt₁₀ + ((1 / (2 * Δt) : ℝ) : ℂ) * y)
        (dx₁₀ + ((-1 / (2 * Δx) : ℝ) : ℂ) * y) := by
    ext y; rw [discreteSELd_def]; dsimp only [m₁₀, dt₁₀, dx₁₀]; congr 1 <;>
      [push_cast; (push_cast; field_simp [hΔtC]); (push_cast; field_simp [hΔxC])] <;> ring
  have hc01 : (fun y : ℂ ↦ discreteSELd hbar Δt Δx V (Ψ i (j - 1), Ψ (i + 1) (j - 1), y,
        Ψ (i + 1) j)) = fun y ↦ schrodingerContLagrangian hbar V
        (m₀₁ + ((1 / 4 : ℝ) : ℂ) * y) (dt₀₁ + ((-1 / (2 * Δt) : ℝ) : ℂ) * y)
        (dx₀₁ + ((1 / (2 * Δx) : ℝ) : ℂ) * y) := by
    ext y; rw [discreteSELd_def]; dsimp only [m₀₁, dt₀₁, dx₀₁]; congr 1 <;>
      [push_cast; (push_cast; field_simp [hΔtC]); (push_cast; field_simp [hΔxC])] <;> ring
  have hc11 : (fun y : ℂ ↦ discreteSELd hbar Δt Δx V (Ψ (i - 1) (j - 1), Ψ i (j - 1),
        Ψ (i - 1) j, y)) = fun y ↦ schrodingerContLagrangian hbar V
        (m₁₁ + ((1 / 4 : ℝ) : ℂ) * y) (dt₁₁ + ((1 / (2 * Δt) : ℝ) : ℂ) * y)
        (dx₁₁ + ((1 / (2 * Δx) : ℝ) : ℂ) * y) := by
    ext y; rw [discreteSELd_def]; dsimp only [m₁₁, dt₁₁, dx₁₁]; congr 1 <;>
      [push_cast; (push_cast; field_simp [hΔtC]); (push_cast; field_simp [hΔxC])] <;> ring
  have hd00 := hasFDerivAt_schrodingerAffine hbar hV m₀₀ dt₀₀ dx₀₀
    (1 / 4) (-1 / (2 * Δt)) (-1 / (2 * Δx)) (Ψ i j)
  have hd10 := hasFDerivAt_schrodingerAffine hbar hV m₁₀ dt₁₀ dx₁₀
    (1 / 4) (1 / (2 * Δt)) (-1 / (2 * Δx)) (Ψ i j)
  have hd01 := hasFDerivAt_schrodingerAffine hbar hV m₀₁ dt₀₁ dx₀₁
    (1 / 4) (-1 / (2 * Δt)) (1 / (2 * Δx)) (Ψ i j)
  have hd11 := hasFDerivAt_schrodingerAffine hbar hV m₁₁ dt₁₁ dx₁₁
    (1 / 4) (1 / (2 * Δt)) (1 / (2 * Δx)) (Ψ i j)
  have hsum := ((hd00.fun_add hd10).fun_add hd01).fun_add hd11
  have hfn_sum : (fun y : ℂ ↦
      discreteSELd hbar Δt Δx V (y, Ψ (i + 1) j, Ψ i (j + 1), Ψ (i + 1) (j + 1)) +
      discreteSELd hbar Δt Δx V (Ψ (i - 1) j, y, Ψ (i - 1) (j + 1), Ψ i (j + 1)) +
      discreteSELd hbar Δt Δx V (Ψ i (j - 1), Ψ (i + 1) (j - 1), y, Ψ (i + 1) j) +
      discreteSELd hbar Δt Δx V (Ψ (i - 1) (j - 1), Ψ i (j - 1), Ψ (i - 1) j, y)) =
      fun y ↦
        schrodingerContLagrangian hbar V (m₀₀ + ((1 / 4 : ℝ) : ℂ) * y)
          (dt₀₀ + ((-1 / (2 * Δt) : ℝ) : ℂ) * y) (dx₀₀ + ((-1 / (2 * Δx) : ℝ) : ℂ) * y) +
        schrodingerContLagrangian hbar V (m₁₀ + ((1 / 4 : ℝ) : ℂ) * y)
          (dt₁₀ + ((1 / (2 * Δt) : ℝ) : ℂ) * y) (dx₁₀ + ((-1 / (2 * Δx) : ℝ) : ℂ) * y) +
        schrodingerContLagrangian hbar V (m₀₁ + ((1 / 4 : ℝ) : ℂ) * y)
          (dt₀₁ + ((-1 / (2 * Δt) : ℝ) : ℂ) * y) (dx₀₁ + ((1 / (2 * Δx) : ℝ) : ℂ) * y) +
        schrodingerContLagrangian hbar V (m₁₁ + ((1 / 4 : ℝ) : ℂ) * y)
          (dt₁₁ + ((1 / (2 * Δt) : ℝ) : ℂ) * y) (dx₁₁ + ((1 / (2 * Δx) : ℝ) : ℂ) * y) := by
    ext y; rw [congrFun hc00 y, congrFun hc10 y, congrFun hc01 y, congrFun hc11 y]
  rw [del4ptStencil_def, hfn_sum, hsum.fderiv]
  have hi1 : i - 1 + 1 = i := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hm00 : m₀₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j = cellMid i j := by
    dsimp [m₀₀, cellMid]; push_cast; ring
  have hm10 : m₁₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j = cellMid (i - 1) j := by
    dsimp [m₁₀, cellMid]; rw [hi1]; push_cast; ring
  have hm01 : m₀₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j = cellMid i (j - 1) := by
    dsimp [m₀₁, cellMid]; rw [hj1]; push_cast; ring
  have hm11 : m₁₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j = cellMid (i - 1) (j - 1) := by
    dsimp [m₁₁, cellMid]; rw [hi1, hj1]; push_cast; ring
  have hw_eq :
      (((hbar * (1 / 4) : ℝ) : ℂ) * (Complex.I * (dt₀₀ + ((-1 / (2 * Δt) : ℝ) : ℂ) * Ψ i j)) -
          ((hbar * (-1 / (2 * Δt)) : ℝ) : ℂ) * (Complex.I * (m₀₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) -
          ((2 * (-1 / (2 * Δx)) : ℝ) : ℂ) * (dx₀₀ + ((-1 / (2 * Δx) : ℝ) : ℂ) * Ψ i j) -
          ((2 * (1 / 4) * deriv V (‖m₀₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j‖ ^ 2) : ℝ) : ℂ) *
            (m₀₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) +
        (((hbar * (1 / 4) : ℝ) : ℂ) * (Complex.I * (dt₁₀ + ((1 / (2 * Δt) : ℝ) : ℂ) * Ψ i j)) -
          ((hbar * (1 / (2 * Δt)) : ℝ) : ℂ) * (Complex.I * (m₁₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) -
          ((2 * (-1 / (2 * Δx)) : ℝ) : ℂ) * (dx₁₀ + ((-1 / (2 * Δx) : ℝ) : ℂ) * Ψ i j) -
          ((2 * (1 / 4) * deriv V (‖m₁₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j‖ ^ 2) : ℝ) : ℂ) *
            (m₁₀ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) +
        (((hbar * (1 / 4) : ℝ) : ℂ) * (Complex.I * (dt₀₁ + ((-1 / (2 * Δt) : ℝ) : ℂ) * Ψ i j)) -
          ((hbar * (-1 / (2 * Δt)) : ℝ) : ℂ) * (Complex.I * (m₀₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) -
          ((2 * (1 / (2 * Δx)) : ℝ) : ℂ) * (dx₀₁ + ((1 / (2 * Δx) : ℝ) : ℂ) * Ψ i j) -
          ((2 * (1 / 4) * deriv V (‖m₀₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j‖ ^ 2) : ℝ) : ℂ) *
            (m₀₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) +
        (((hbar * (1 / 4) : ℝ) : ℂ) * (Complex.I * (dt₁₁ + ((1 / (2 * Δt) : ℝ) : ℂ) * Ψ i j)) -
          ((hbar * (1 / (2 * Δt)) : ℝ) : ℂ) * (Complex.I * (m₁₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) -
          ((2 * (1 / (2 * Δx)) : ℝ) : ℂ) * (dx₁₁ + ((1 / (2 * Δx) : ℝ) : ℂ) * Ψ i j) -
          ((2 * (1 / 4) * deriv V (‖m₁₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j‖ ^ 2) : ℝ) : ℂ) *
            (m₁₁ + ((1 / 4 : ℝ) : ℂ) * Ψ i j)) = res := by
    rw [hm00, hm10, hm01, hm11]
    dsimp only [res, Dt, Dx2, potSum, dt₀₀, dt₁₀, dt₀₁, dt₁₁, dx₀₀, dx₁₀, dx₀₁, dx₁₁]
    set dv00 : ℝ := deriv V (‖cellMid i j‖ ^ 2)
    set dv10 : ℝ := deriv V (‖cellMid (i - 1) j‖ ^ 2)
    set dv01 : ℝ := deriv V (‖cellMid i (j - 1)‖ ^ 2)
    set dv11 : ℝ := deriv V (‖cellMid (i - 1) (j - 1)‖ ^ 2)
    dsimp only [cellMid]
    simp only [hi1, hj1]
    push_cast; field_simp [hΔtC, hΔxC]; ring
  have hsplit : ∀ w00 w10 w01 w11 : ℂ,
      ((w00.re • Complex.reCLM + w00.im • Complex.imCLM) +
        (w10.re • Complex.reCLM + w10.im • Complex.imCLM) +
        (w01.re • Complex.reCLM + w01.im • Complex.imCLM) +
        (w11.re • Complex.reCLM + w11.im • Complex.imCLM)) v =
      (starRingEnd ℂ (w00 + w10 + w01 + w11) * v).re := by
    intro w00 w10 w01 w11
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsplit]
  exact congrArg (fun z : ℂ ↦ (starRingEnd ℂ z * v).re) hw_eq

/-- **9-point discrete Schrödinger Euler--Lagrange equivalence:**
For `Δt ≠ 0`, `Δx ≠ 0`, and differentiable `V : ℝ → ℝ`, the 9-point DEL equation
`del4ptStencil (discreteSELd hbar Δt Δx V) Ψ i j = 0` holds if and only if the discrete
Schrödinger equation `i ħ D_t Ψ = -D_x^2 Ψ + (1/4) ∑_{□} V'(|m_□ Ψ|^2) m_□ Ψ` holds. -/
theorem del4ptStencil_discreteSE_iff (hbar Δt Δx : ℝ) (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0)
    {V : ℝ → ℝ} (hV : Differentiable ℝ V) (Ψ : ℤ → ℤ → ℂ) (i j : ℤ) :
    let cellMid (i' j' : ℤ) : ℂ :=
      (Ψ i' j' + Ψ (i' + 1) j' + Ψ i' (j' + 1) + Ψ (i' + 1) (j' + 1)) / 4
    let Dt : ℂ :=
      ((Ψ (i + 1) (j - 1) - Ψ (i - 1) (j - 1)) + 2 * (Ψ (i + 1) j - Ψ (i - 1) j) +
        (Ψ (i + 1) (j + 1) - Ψ (i - 1) (j + 1))) / (8 * (Δt : ℂ))
    let Dx2 : ℂ :=
      ((Ψ (i - 1) (j - 1) - 2 * Ψ (i - 1) j + Ψ (i - 1) (j + 1)) +
        2 * (Ψ i (j - 1) - 2 * Ψ i j + Ψ i (j + 1)) +
        (Ψ (i + 1) (j - 1) - 2 * Ψ (i + 1) j + Ψ (i + 1) (j + 1))) / (4 * (Δx : ℂ) ^ 2)
    let potSum : ℂ :=
      ((deriv V (‖cellMid (i - 1) (j - 1)‖ ^ 2) : ℝ) : ℂ) * cellMid (i - 1) (j - 1) +
      ((deriv V (‖cellMid i (j - 1)‖ ^ 2) : ℝ) : ℂ) * cellMid i (j - 1) +
      ((deriv V (‖cellMid (i - 1) j‖ ^ 2) : ℝ) : ℂ) * cellMid (i - 1) j +
      ((deriv V (‖cellMid i j‖ ^ 2) : ℝ) : ℂ) * cellMid i j
    del4ptStencil (discreteSELd hbar Δt Δx V) Ψ i j = 0 ↔
      Complex.I * (hbar : ℂ) * Dt = -Dx2 + (1 / 4 : ℂ) * potSum := by
  intro cellMid Dt Dx2 potSum
  set res : ℂ := 2 * (Complex.I * (hbar : ℂ) * Dt + Dx2 - (1 / 4 : ℂ) * potSum)
  have happly : ∀ v : ℂ, del4ptStencil (discreteSELd hbar Δt Δx V) Ψ i j v =
      (starRingEnd ℂ res * v).re := fun v ↦
    del4ptStencil_discreteSE_apply hbar Δt Δx hΔt hΔx hV Ψ i j v
  constructor
  · intro h0
    have hre := happly 1
    have him := happly Complex.I
    rw [h0, zero_apply] at hre him
    have hres_re : res.re = 0 := by simpa [Complex.mul_re, Complex.conj_re] using hre.symm
    have hres_im : res.im = 0 := by simpa [Complex.mul_re, Complex.conj_im] using him.symm
    have hres0 : res = 0 := Complex.ext hres_re hres_im
    have hsub0 := (mul_eq_zero.mp hres0).resolve_left (by norm_num)
    exact eq_of_sub_eq_zero (by linear_combination hsub0)
  · intro hpde
    have hres0 : res = 0 := by dsimp only [res]; rw [hpde]; ring
    apply ContinuousLinearMap.ext; intro v
    rw [happly v, hres0, map_zero, zero_mul, Complex.zero_re, zero_apply]

/-- Bridge connecting `del4ptStencil (discreteSELd hbar Δt Δx (fun r ↦ β * r))` on a sampled
function `Ψ(t, x)` directly to `discreteSETimeDeriv`, `discreteSESpaceLaplacian`, and
`discreteSEMidpointAvg`. -/
theorem del4ptStencil_discreteSE_linear_sampled (hbar β Δt Δx : ℝ)
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (Ψ : ℝ → ℝ → ℂ) (i j : ℤ) :
    let Ψlat : ℤ → ℤ → ℂ := fun i' j' ↦ Ψ ((i' : ℝ) * Δt) ((j' : ℝ) * Δx)
    del4ptStencil (discreteSELd hbar Δt Δx (fun r ↦ β * r)) Ψlat i j = 0 ↔
      Complex.I * (hbar : ℂ) * discreteSETimeDeriv Δt Δx Ψ ((i : ℝ) * Δt) ((j : ℝ) * Δx) =
        -discreteSESpaceLaplacian Δt Δx Ψ ((i : ℝ) * Δt) ((j : ℝ) * Δx) +
          (β : ℂ) * discreteSEMidpointAvg Δt Δx Ψ ((i : ℝ) * Δt) ((j : ℝ) * Δx) := by
  intro Ψlat
  have hV : Differentiable ℝ (fun r : ℝ ↦ β * r) := differentiable_id.const_mul β
  have hdv : ∀ r : ℝ, deriv (fun s : ℝ ↦ β * s) r = β := fun r ↦ by
    simp
  have hiff := del4ptStencil_discreteSE_iff hbar Δt Δx hΔt hΔx hV Ψlat i j
  have htp : ((i + 1 : ℤ) : ℝ) * Δt = (i : ℝ) * Δt + Δt := by push_cast; ring
  have htm : ((i - 1 : ℤ) : ℝ) * Δt = (i : ℝ) * Δt - Δt := by push_cast; ring
  have hxp : ((j + 1 : ℤ) : ℝ) * Δx = (j : ℝ) * Δx + Δx := by push_cast; ring
  have hxm : ((j - 1 : ℤ) : ℝ) * Δx = (j : ℝ) * Δx - Δx := by push_cast; ring
  dsimp only at hiff
  rw [hiff]
  simp_rw [hdv, sub_add_cancel]
  have hDt : ((Ψlat (i + 1) (j - 1) - Ψlat (i - 1) (j - 1)) +
        2 * (Ψlat (i + 1) j - Ψlat (i - 1) j) +
        (Ψlat (i + 1) (j + 1) - Ψlat (i - 1) (j + 1))) / (8 * (Δt : ℂ)) =
      discreteSETimeDeriv Δt Δx Ψ ((i : ℝ) * Δt) ((j : ℝ) * Δx) := by
    rw [discreteSETimeDeriv_def]; simp only [Ψlat, htp, htm, hxp, hxm]
  have hDx2 : ((Ψlat (i - 1) (j - 1) - 2 * Ψlat (i - 1) j + Ψlat (i - 1) (j + 1)) +
        2 * (Ψlat i (j - 1) - 2 * Ψlat i j + Ψlat i (j + 1)) +
        (Ψlat (i + 1) (j - 1) - 2 * Ψlat (i + 1) j + Ψlat (i + 1) (j + 1))) /
        (4 * (Δx : ℂ) ^ 2) =
      discreteSESpaceLaplacian Δt Δx Ψ ((i : ℝ) * Δt) ((j : ℝ) * Δx) := by
    rw [discreteSESpaceLaplacian_def]; simp only [Ψlat, htp, htm, hxp, hxm]
  have hM : (1 / 4 : ℂ) *
      (((β : ℂ) * ((Ψlat (i - 1) (j - 1) + Ψlat i (j - 1) + Ψlat (i - 1) j + Ψlat i j) / 4) +
        (β : ℂ) * ((Ψlat i (j - 1) + Ψlat (i + 1) (j - 1) + Ψlat i j + Ψlat (i + 1) j) / 4)) +
        (β : ℂ) * ((Ψlat (i - 1) j + Ψlat i j + Ψlat (i - 1) (j + 1) + Ψlat i (j + 1)) / 4) +
        (β : ℂ) * ((Ψlat i j + Ψlat (i + 1) j + Ψlat i (j + 1) + Ψlat (i + 1) (j + 1)) / 4)) =
      (β : ℂ) * discreteSEMidpointAvg Δt Δx Ψ ((i : ℝ) * Δt) ((j : ℝ) * Δx) := by
    rw [discreteSEMidpointAvg_def]; simp only [Ψlat, htp, htm, hxp, hxm]; ring
  rw [hDt, hDx2, hM]

/-- Evaluating `V'(m Ψ) m Ψ` instead of `V'(|m Ψ|^2) m Ψ` yields distinct values for nonlinear
potentials such as `V(r) = r^2` at non-real `m Ψ = i`. -/
theorem discreteSE_potential_printed_ne_true :
    let V : ℝ → ℝ := fun r ↦ r ^ 2
    let mΨ : ℂ := Complex.I
    ((deriv V mΨ.re : ℝ) : ℂ) * mΨ ≠ ((deriv V (‖mΨ‖ ^ 2) : ℝ) : ℂ) * mΨ ∧
      (2 : ℂ) * mΨ * mΨ ≠ (2 * ((‖mΨ‖ ^ 2 : ℝ) : ℂ)) * mΨ := by
  intro V mΨ
  have hdv : ∀ r : ℝ, deriv V r = 2 * r := fun r ↦ by
    have h := (hasDerivAt_pow 2 r).deriv
    simp [V, h]
  have h1 : ((deriv V mΨ.re : ℝ) : ℂ) * mΨ = 0 := by simp [hdv, mΨ]
  have h2 : ((deriv V (‖mΨ‖ ^ 2) : ℝ) : ℂ) * mΨ = 2 * Complex.I := by simp [hdv, mΨ]
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; exact (mul_ne_zero (by norm_num) Complex.I_ne_zero).symm
  · have ha : (2 : ℂ) * mΨ * mΨ = -2 := by simp [mΨ, mul_assoc]
    have hb : (2 * ((‖mΨ‖ ^ 2 : ℝ) : ℂ)) * mΨ = 2 * Complex.I := by simp [mΨ]
    rw [ha, hb]
    intro h
    have him := congrArg Complex.im h
    simp at him

/-- Backward cell midpoint averaging over `{i - 1, i} × {j - 1, j}` differs from forward cell
midpoint averaging over `{i, i + 1} × {j, j + 1}` on affine lattice profiles `Ψ(i, j) = i`. -/
theorem discreteSE_cellIndex_mismatch :
    let Ψ : ℤ → ℤ → ℂ := fun i _ ↦ (i : ℂ)
    let backwardMid (i j : ℤ) : ℂ := (Ψ (i - 1) (j - 1) + Ψ (i - 1) j + Ψ i j + Ψ i (j - 1)) / 4
    let forwardMid (i j : ℤ) : ℂ := (Ψ i j + Ψ i (j + 1) + Ψ (i + 1) (j + 1) + Ψ (i + 1) j) / 4
    backwardMid 0 0 ≠ forwardMid 0 0 := by
  intro Ψ backwardMid forwardMid
  norm_num [backwardMid, forwardMid, Ψ]

/-- Counterexample (`VariationalPrinciples.tex` `ex:DiscreteSE` line 308): omitting the middle-row
factor `2` in `{\D_x^2}^i_j Ψ` gives `(1, 1, 1) / (4 Δx^2)` instead of `(1, 2, 1) / (4 Δx^2)`. On
the exact free Schrödinger solution `Ψ(i, j) = j^2 + 2 i · i` (`ħ = 1`, `Δt = 1`, `Δx = 1`,
`V = 0`), the true 9-point DEL equation `del4ptStencil (discreteSELd 1 1 1 0) Ψ 0 0 = 0` holds
(`i ħ D_t Ψ = -2 = -D_x^2 Ψ`), whereas the printed `D_x^2` operator evaluates to `3 / 2 ≠ 2`. -/
theorem discreteSE_Dx2_printed_ne_true :
    let Ψ : ℤ → ℤ → ℂ := fun i j ↦ (j : ℂ) ^ 2 + 2 * Complex.I * (i : ℂ)
    let Dt : ℂ :=
      ((Ψ 1 (-1) - Ψ (-1) (-1)) + 2 * (Ψ 1 0 - Ψ (-1) 0) + (Ψ 1 1 - Ψ (-1) 1)) / 8
    let Dx2_printed : ℂ :=
      ((Ψ (-1) (-1) - 2 * Ψ (-1) 0 + Ψ (-1) 1) +
        (Ψ 0 (-1) - 2 * Ψ 0 0 + Ψ 0 1) +
        (Ψ 1 (-1) - 2 * Ψ 1 0 + Ψ 1 1)) / 4
    del4ptStencil (discreteSELd 1 1 1 (fun _ ↦ 0)) Ψ 0 0 = 0 ∧
      Dx2_printed = 3 / 2 ∧
      Complex.I * (1 : ℂ) * Dt ≠ -Dx2_printed := by
  intro Ψ Dt Dx2_printed
  have hdel : del4ptStencil (discreteSELd 1 1 1 (fun _ ↦ 0)) Ψ 0 0 = 0 := by
    have hiff :=
      del4ptStencil_discreteSE_iff 1 1 1 one_ne_zero one_ne_zero (differentiable_const 0) Ψ 0 0
    dsimp only at hiff
    rw [hiff]
    simp only [Ψ, deriv_const, Complex.ofReal_zero, zero_mul, add_zero, mul_zero]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpr : Dx2_printed = 3 / 2 := by
    dsimp only [Dx2_printed, Ψ]
    push_cast
    ring
  refine ⟨hdel, hpr, ?_⟩
  have hdt : Complex.I * (1 : ℂ) * Dt = -2 := by
    dsimp only [Dt, Ψ]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hdt, hpr]
  norm_num

end WaveAndSEStencils

end Papers.arxiv_2308_05082
