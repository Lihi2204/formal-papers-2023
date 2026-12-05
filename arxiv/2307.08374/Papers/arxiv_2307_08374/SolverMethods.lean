module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Wong, Terry A. Loring, Alexander
   Cerjan, "Probing topology in nonlinear topological materials using numerical $K$-theory",
   arXiv:2307.08374 (v1), https://arxiv.org/abs/2307.08374v1, DOI:
   https://doi.org/10.1103/PhysRevB.108.195142. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2307_08374.LatticeModels
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Solver Formulations: Kerr Jacobians, $U(1)$ Gauge Fixing, and Petviashvili Iteration

This module formalizes the nonlinear solver identities from the Methods section of the paper:
real-imaginary residual decomposition, exact partial derivatives of the on-site Kerr residual
(together with the real-imaginary Jacobian relation and a concrete counterexample to the literal
$i [H_{\mathrm{NL}}]_{nl}$ notation in `eq:jacobian_F_beta`), $U(1)$ gauge fixing at a site of
maximum real-part magnitude (`argmaxRealPartSite`), Jacobian rescaling identities for the gauged
residual, the power-constrained formulation, and the discrete Petviashvili fixed-point iteration
with its radial homogeneity exponent $\gamma = p / (p - 1)$.

## Main declarations

* `Papers.arxiv_2307_08374.nonlinearResidual`,
  `Papers.arxiv_2307_08374.complexVecOfRealImag`,
  `Papers.arxiv_2307_08374.realImagResidual`,
  `Papers.arxiv_2307_08374.nonlinearResidual_eq_zero_iff_realImagResidual_eq_zero`: complex and
  real-imaginary nonlinear eigenvalue residuals and their equivalence.
* `Papers.arxiv_2307_08374.hasDerivAt_re_im_of_hasDerivAt`: decomposition of the real and
  imaginary parts of a real-variable derivative $\partial G / \partial u_l =
  (\mathrm{Re}\,\partial F / \partial u_l, \mathrm{Im}\,\partial F / \partial u_l)$.
* `Papers.arxiv_2307_08374.kerrResidualCoord`,
  `Papers.arxiv_2307_08374.hasDerivAt_kerrResidualCoord_alpha`,
  `Papers.arxiv_2307_08374.hasDerivAt_kerrResidualCoord_beta`,
  `Papers.arxiv_2307_08374.hasDerivAt_nonlinearResidual_energy`: exact partial derivatives of
  the Kerr residual $F_n(\boldsymbol{\alpha}, \boldsymbol{\beta}, E)$.
* `Papers.arxiv_2307_08374.eq_jacobian_F_beta_literal_HNL_counterexample`: concrete witness
  showing that interpreting $H_{nl}$ in `eq:jacobian_F_beta` as $[H_{\mathrm{NL}}]_{nl}$ double
  counts $i g (\alpha_n^2 + \beta_n^2) \delta_{nl}$.
* `Papers.arxiv_2307_08374.isNonlinearEigenpair_smul_iff`,
  `Papers.arxiv_2307_08374.argmaxRealPartSite`,
  `Papers.arxiv_2307_08374.abs_le_abs_argmaxRealPartSite`,
  `Papers.arxiv_2307_08374.exists_phase_realPart_nonzero`,
  `Papers.arxiv_2307_08374.gaugeFixedAlpha_at_ref`,
  `Papers.arxiv_2307_08374.nonlinearResidual_real_smul`: $U(1)$ gauge invariance, maximum
  real-part reference site $\nu = \arg\max_j |\alpha_j|$, normalization $\tilde{\alpha}_\nu = 1$,
  and gauged residual equivalence.
* `Papers.arxiv_2307_08374.hasDerivAt_gaugedResidual_alpha`,
  `Papers.arxiv_2307_08374.hasDerivAt_gaugedResidual_beta`,
  `Papers.arxiv_2307_08374.hasDerivAt_gaugedResidual_energy`: Jacobian transformation laws under
  gauge rescaling $\tilde{\boldsymbol{F}}(\tilde{\boldsymbol{u}}) =
  Z^{-1} \boldsymbol{F}(Z\tilde{\boldsymbol{u}})$.
* `Papers.arxiv_2307_08374.powerConstrained_eq_nonlinearResidual`,
  `Papers.arxiv_2307_08374.powerConstrainedGaugedResidual_eq_zero_iff`: power-constrained
  gauged residual consistency.
* `Papers.arxiv_2307_08374.petviashviliLinearOp`,
  `Papers.arxiv_2307_08374.petviashviliLinearOp_mulVec_eq_iff`,
  `Papers.arxiv_2307_08374.petviashviliFactor`, `Papers.arxiv_2307_08374.petviashviliStep`,
  `Papers.arxiv_2307_08374.petviashviliResidualL1`,
  `Papers.arxiv_2307_08374.petviashviliHeuristicExponent`,
  `Papers.arxiv_2307_08374.petviashviliFactor_smul_pos`,
  `Papers.arxiv_2307_08374.rpow_petviashviliHeuristicExponent_cancel`,
  `Papers.arxiv_2307_08374.petviashviliStep_fixedPoint`: Petviashvili reformulation,
  stabilizing factor, radial scale invariance at $\gamma = p / (p - 1)$, and fixed-point theorem.

## Source correspondence

* `manuscript_v0.tex`, `eq:nl_eq_bis`–`eq:jacobian_F_E`
  (lines 876–951), `sect:fsolve_gauge` and `eq:fsolve_nl_eq_gauge`–`eq:jacobian_F_E_gauge`
  (lines 959–1039), `sect:fsolve_gauge_P` and `eq:fsolve_nl_eq_gauge_constraint` (lines 1046–1071),
  `eq:petviashvili`–Eq. (43) (lines 1087–1146), `arXiv:2307.08374v1`.

## Formalization Notes

* Uses the linear Hamiltonian entry $[H_0]_{nl}$ in `hasDerivAt_kerrResidualCoord_beta`
  (`eq:jacobian_F_beta`, line 943), paired with
  `eq_jacobian_F_beta_literal_HNL_counterexample`; see `README.md#formalization-notes`.
-/

public section

open Matrix Complex

namespace Papers.arxiv_2307_08374

/-- The nonlinear eigenvalue residual `F(ψ, E) = H_NL(ψ) *ᵥ ψ - E • ψ` (`eq:nl_eq_bis`). -/
def nonlinearResidual {ι : Type*} [Fintype ι] (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ι → ℂ) (E : ℂ) : ι → ℂ :=
  H_NL ψ *ᵥ ψ - E • ψ

/-- Unfolding lemma for `nonlinearResidual`. -/
@[simp]
theorem nonlinearResidual_apply {ι : Type*} [Fintype ι] (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ι → ℂ) (E : ℂ) (n : ι) :
    nonlinearResidual H_NL ψ E n = (H_NL ψ *ᵥ ψ) n - E * ψ n := by
  rfl

/-- A nonzero state `ψ` is a nonlinear eigenmode with eigenvalue `E` if and only if
`nonlinearResidual H_NL ψ E = 0`. -/
theorem isNonlinearEigenpair_iff_nonlinearResidual_eq_zero {ι : Type*} [Fintype ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (ψ : ι → ℂ) (E : ℂ) :
    IsNonlinearEigenpair H_NL ψ E ↔ ψ ≠ 0 ∧ nonlinearResidual H_NL ψ E = 0 := by
  rw [isNonlinearEigenpair_iff, nonlinearResidual, sub_eq_zero]

/-- Reconstruct a complex state vector `ψ n = α n + i * β n` from real and imaginary parts
`α, β : ι → ℝ`. -/
def complexVecOfRealImag {ι : Type*} (α β : ι → ℝ) : ι → ℂ :=
  fun n ↦ (α n : ℂ) + (β n : ℂ) * Complex.I

/-- Entry evaluation lemma for `complexVecOfRealImag`. -/
@[simp]
theorem complexVecOfRealImag_apply {ι : Type*} (α β : ι → ℝ) (n : ι) :
    complexVecOfRealImag α β n = (α n : ℂ) + (β n : ℂ) * Complex.I := by
  rfl

/-- Real and imaginary decomposition `G(α, β, E) = (Re F, Im F)` of `nonlinearResidual`. -/
def realImagResidual {ι : Type*} [Fintype ι] (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (α β : ι → ℝ) (E : ℂ) : (ι → ℝ) × (ι → ℝ) :=
  (fun n ↦ (nonlinearResidual H_NL (complexVecOfRealImag α β) E n).re,
   fun n ↦ (nonlinearResidual H_NL (complexVecOfRealImag α β) E n).im)

/-- Vanishing of the complex residual `F(α + iβ, E) = 0` is equivalent to vanishing of its real
and imaginary parts `G(α, β, E) = (0, 0)` (`eq:fsolve_nl_eq`). -/
theorem nonlinearResidual_eq_zero_iff_realImagResidual_eq_zero {ι : Type*} [Fintype ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (α β : ι → ℝ) (E : ℂ) :
    nonlinearResidual H_NL (complexVecOfRealImag α β) E = 0 ↔
      realImagResidual H_NL α β E = (0, 0) := by
  simp only [realImagResidual, Prod.mk.injEq, funext_iff, Pi.zero_apply, Complex.ext_iff]
  constructor
  · intro h
    exact ⟨fun n ↦ (h n).1, fun n ↦ (h n).2⟩
  · rintro ⟨hre, him⟩ n
    exact ⟨hre n, him n⟩

/-- Real and imaginary decomposition of the partial derivative of a complex-valued function of a
real variable: if `f : ℝ → ℂ` has derivative `d` at `u`, then `Re f` and `Im f` have derivatives
`d.re` and `d.im` at `u` (Eqs. 22–23). -/
theorem hasDerivAt_re_im_of_hasDerivAt {f : ℝ → ℂ} {d : ℂ} {u : ℝ} (hf : HasDerivAt f d u) :
    HasDerivAt (fun t ↦ (f t).re) d.re u ∧ HasDerivAt (fun t ↦ (f t).im) d.im u :=
  ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf,
   Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf⟩

/-- The `n`-th coordinate of the on-site Kerr residual
`F_n(α, β, E) = (kerrHamiltonian H₀ g (α + iβ) *ᵥ (α + iβ) - E • (α + iβ)) n`. -/
noncomputable def kerrResidualCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (H₀ : Matrix ι ι ℂ)
    (g : ℝ) (α β : ι → ℝ) (E : ℂ) (n : ι) : ℂ :=
  nonlinearResidual (kerrHamiltonian H₀ g) (complexVecOfRealImag α β) E n

private lemma norm_sq_ofReal_add_ofReal_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma kerrResidualCoord_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : Matrix ι ι ℂ) (g : ℝ) (α β : ι → ℝ) (E : ℂ) (n : ι) :
    kerrResidualCoord H₀ g α β E n =
      (∑ k : ι, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I)) +
        (g : ℂ) * (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ)) * ((α n : ℂ) + (β n : ℂ) * Complex.I) -
        E * ((α n : ℂ) + (β n : ℂ) * Complex.I) := by
  simp [kerrResidualCoord, mulVec, dotProduct, add_mul, ite_mul, Finset.sum_add_distrib,
    norm_sq_ofReal_add_ofReal_mul_I]

private lemma hasDerivAt_ofReal_complex (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

/-- Exact partial derivative `∂F_n / ∂α_l` of the on-site Kerr residual (`eq:jacobian_F_alpha`):
`[H₀]_{nl} + g * (2 * α_n * (α_n + i β_n) + (α_n^2 + β_n^2)) * δ_{nl} - E * δ_{nl}`. -/
theorem hasDerivAt_kerrResidualCoord_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : Matrix ι ι ℂ) (g : ℝ) (α β : ι → ℝ) (E : ℂ) (n l : ι) :
    HasDerivAt (fun t : ℝ ↦ kerrResidualCoord H₀ g (Function.update α l t) β E n)
      (H₀ n l +
        (if n = l then
          (g : ℂ) * (2 * (α n : ℂ) * ((α n : ℂ) + (β n : ℂ) * Complex.I) +
            (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ))) - E
        else 0))
      (α l) := by
  have hfun : (fun t : ℝ ↦ kerrResidualCoord H₀ g (Function.update α l t) β E n) =
      fun t : ℝ ↦
        (∑ k ∈ Finset.univ.erase l, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I)) +
          H₀ n l * ((t : ℂ) + (β l : ℂ) * Complex.I) +
          if hnl : n = l then
            (g : ℂ) * ((t : ℂ) ^ 2 + ((β n ^ 2 : ℝ) : ℂ)) * ((t : ℂ) + (β n : ℂ) * Complex.I) -
              E * ((t : ℂ) + (β n : ℂ) * Complex.I)
          else
            (g : ℂ) * (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ)) * ((α n : ℂ) + (β n : ℂ) * Complex.I) -
              E * ((α n : ℂ) + (β n : ℂ) * Complex.I) := by
    ext t
    rw [kerrResidualCoord_expand, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
    have herase :
        (∑ k ∈ Finset.univ.erase l,
            H₀ n k * ((Function.update α l t k : ℂ) + (β k : ℂ) * Complex.I)) =
          ∑ k ∈ Finset.univ.erase l, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase, Function.update_self]
    by_cases hnl : n = l
    · subst hnl
      simp only [Function.update_self, ↓reduceDIte, Complex.ofReal_add, Complex.ofReal_pow]
      ring
    · simp only [Function.update_of_ne hnl, hnl, ↓reduceDIte]
      ring
  rw [hfun]
  have hd_id : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (α l) := hasDerivAt_ofReal_complex (α l)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ H₀ n l * ((t : ℂ) + (β l : ℂ) * Complex.I))
      (H₀ n l) (α l) := by
    simpa using (hd_id.add_const ((β l : ℂ) * Complex.I)).const_mul (H₀ n l)
  by_cases hnl : n = l
  · subst hnl
    simp only [↓reduceDIte]
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 + ((β n ^ 2 : ℝ) : ℂ))
        (2 * (α n : ℂ)) (α n) := by
      have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (t : ℂ))
          (1 * (α n : ℂ) + (α n : ℂ) * 1) (α n) := hd_id.mul hd_id
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (α n : ℂ)) (α n) := by
        convert hmul using 1
        · ext t; ring
        · ring
      simpa using hsq.add_const (((β n ^ 2 : ℝ) : ℂ))
    have hd_psi : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (β n : ℂ) * Complex.I) 1 (α n) :=
      hd_id.add_const _
    have hd_nonlin :
        HasDerivAt
          (fun t : ℝ ↦
            (g : ℂ) * ((t : ℂ) ^ 2 + ((β n ^ 2 : ℝ) : ℂ)) * ((t : ℂ) + (β n : ℂ) * Complex.I))
          ((g : ℂ) * (2 * (α n : ℂ) * ((α n : ℂ) + (β n : ℂ) * Complex.I) +
            ((α n : ℂ) ^ 2 + ((β n ^ 2 : ℝ) : ℂ)) * 1)) (α n) := by
      simpa [mul_assoc] using ((hd_sq.mul hd_psi).const_mul (g : ℂ))
    have hd_en : HasDerivAt (fun t : ℝ ↦ E * ((t : ℂ) + (β n : ℂ) * Complex.I)) E (α n) := by
      simpa using hd_psi.const_mul E
    have htot :=
      ((hd_lin.const_add
        (∑ k ∈ Finset.univ.erase n, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I))).add
        (hd_nonlin.sub hd_en))
    convert htot using 1
    push_cast
    ring
  · simp only [hnl, ↓reduceDIte]
    simpa using
      (hd_lin.const_add
        (∑ k ∈ Finset.univ.erase l, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I))).add_const
        ((g : ℂ) * (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ)) * ((α n : ℂ) + (β n : ℂ) * Complex.I) -
          E * ((α n : ℂ) + (β n : ℂ) * Complex.I))

/-- Exact partial derivative `∂F_n / ∂β_l` of the on-site Kerr residual (`eq:jacobian_F_beta`):
`i * [H₀]_{nl} + g * (2 * β_n * (α_n + i β_n) + i * (α_n^2 + β_n^2)) * δ_{nl} - i * E * δ_{nl}`. -/
theorem hasDerivAt_kerrResidualCoord_beta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : Matrix ι ι ℂ) (g : ℝ) (α β : ι → ℝ) (E : ℂ) (n l : ι) :
    HasDerivAt (fun t : ℝ ↦ kerrResidualCoord H₀ g α (Function.update β l t) E n)
      (Complex.I * H₀ n l +
        (if n = l then
          (g : ℂ) * (2 * (β n : ℂ) * ((α n : ℂ) + (β n : ℂ) * Complex.I) +
            Complex.I * (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ))) - Complex.I * E
        else 0))
      (β l) := by
  have hfun : (fun t : ℝ ↦ kerrResidualCoord H₀ g α (Function.update β l t) E n) =
      fun t : ℝ ↦
        (∑ k ∈ Finset.univ.erase l, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I)) +
          H₀ n l * ((α l : ℂ) + (t : ℂ) * Complex.I) +
          if hnl : n = l then
            (g : ℂ) * (((α n ^ 2 : ℝ) : ℂ) + (t : ℂ) ^ 2) * ((α n : ℂ) + (t : ℂ) * Complex.I) -
              E * ((α n : ℂ) + (t : ℂ) * Complex.I)
          else
            (g : ℂ) * (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ)) * ((α n : ℂ) + (β n : ℂ) * Complex.I) -
              E * ((α n : ℂ) + (β n : ℂ) * Complex.I) := by
    ext t
    rw [kerrResidualCoord_expand, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
    have herase :
        (∑ k ∈ Finset.univ.erase l,
            H₀ n k * ((α k : ℂ) + (Function.update β l t k : ℂ) * Complex.I)) =
          ∑ k ∈ Finset.univ.erase l, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase, Function.update_self]
    by_cases hnl : n = l
    · subst hnl
      simp only [Function.update_self, ↓reduceDIte, Complex.ofReal_add, Complex.ofReal_pow]
      ring
    · simp only [Function.update_of_ne hnl, hnl, ↓reduceDIte]
      ring
  rw [hfun]
  have hd_id : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (β l) := hasDerivAt_ofReal_complex (β l)
  have hd_psi_l : HasDerivAt (fun t : ℝ ↦ (α l : ℂ) + (t : ℂ) * Complex.I) Complex.I (β l) := by
    simpa using (hd_id.mul_const Complex.I).const_add (α l : ℂ)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ H₀ n l * ((α l : ℂ) + (t : ℂ) * Complex.I))
      (Complex.I * H₀ n l) (β l) := by
    simpa [mul_comm] using hd_psi_l.const_mul (H₀ n l)
  by_cases hnl : n = l
  · subst hnl
    simp only [↓reduceDIte]
    have hd_sq : HasDerivAt (fun t : ℝ ↦ ((α n ^ 2 : ℝ) : ℂ) + (t : ℂ) ^ 2)
        (2 * (β n : ℂ)) (β n) := by
      have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (t : ℂ))
          (1 * (β n : ℂ) + (β n : ℂ) * 1) (β n) := hd_id.mul hd_id
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (β n : ℂ)) (β n) := by
        convert hmul using 1
        · ext t; ring
        · ring
      simpa using hsq.const_add (((α n ^ 2 : ℝ) : ℂ))
    have hd_nonlin :
        HasDerivAt
          (fun t : ℝ ↦
            (g : ℂ) * (((α n ^ 2 : ℝ) : ℂ) + (t : ℂ) ^ 2) * ((α n : ℂ) + (t : ℂ) * Complex.I))
          ((g : ℂ) * (2 * (β n : ℂ) * ((α n : ℂ) + (β n : ℂ) * Complex.I) +
            (((α n ^ 2 : ℝ) : ℂ) + (β n : ℂ) ^ 2) * Complex.I)) (β n) := by
      simpa [mul_assoc] using ((hd_sq.mul hd_psi_l).const_mul (g : ℂ))
    have hd_en : HasDerivAt (fun t : ℝ ↦ E * ((α n : ℂ) + (t : ℂ) * Complex.I))
        (Complex.I * E) (β n) := by
      simpa [mul_comm] using hd_psi_l.const_mul E
    have htot :=
      ((hd_lin.const_add
        (∑ k ∈ Finset.univ.erase n, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I))).add
        (hd_nonlin.sub hd_en))
    convert htot using 1
    push_cast
    ring
  · simp only [hnl, ↓reduceDIte]
    simpa using
      (hd_lin.const_add
        (∑ k ∈ Finset.univ.erase l, H₀ n k * ((α k : ℂ) + (β k : ℂ) * Complex.I))).add_const
        ((g : ℂ) * (((α n ^ 2 + β n ^ 2 : ℝ) : ℂ)) * ((α n : ℂ) + (β n : ℂ) * Complex.I) -
          E * ((α n : ℂ) + (β n : ℂ) * Complex.I))

/-- Discrepancy witness for `eq:jacobian_F_beta`: if `H_{nl}` in line 943 were read as the full
nonlinear Hamiltonian `[H_NL(α + iβ)]_{nl}` rather than the linear Hamiltonian `[H₀]_{nl}`, the
diagonal (`n = l`) entry would double count `i * g * (α_n^2 + β_n^2)` whenever `g ≠ 0` and
`α_n^2 + β_n^2 ≠ 0`. -/
theorem eq_jacobian_F_beta_literal_HNL_counterexample :
    ∃ (H₀ : Matrix (Fin 1) (Fin 1) ℂ) (g : ℝ) (α β : Fin 1 → ℝ) (E : ℂ),
      H₀.IsHermitian ∧
      ¬ HasDerivAt (fun t : ℝ ↦ kerrResidualCoord H₀ g α (Function.update β 0 t) E 0)
        (Complex.I * kerrHamiltonian H₀ g (complexVecOfRealImag α β) 0 0 +
          ((g : ℂ) * (2 * (β 0 : ℂ) * ((α 0 : ℂ) + (β 0 : ℂ) * Complex.I) +
            Complex.I * (((α 0 ^ 2 + β 0 ^ 2 : ℝ) : ℂ))) - Complex.I * E))
        (β 0) := by
  refine ⟨0, 1, fun _ ↦ 1, fun _ ↦ 0, 0, isHermitian_zero, ?_⟩
  intro hbad
  have htrue := hasDerivAt_kerrResidualCoord_beta (0 : Matrix (Fin 1) (Fin 1) ℂ) 1
    (fun _ ↦ 1) (fun _ ↦ 0) 0 0 0
  have heq := hbad.unique htrue
  simp [complexVecOfRealImag] at heq

/-- Exact partial derivative `∂F_n / ∂E = -(α_n + i * β_n)` of the nonlinear residual with respect
to the energy parameter `E` (`eq:jacobian_F_E`). -/
theorem hasDerivAt_nonlinearResidual_energy {ι : Type*} [Fintype ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (α β : ι → ℝ) (E : ℂ) (n : ι) :
    HasDerivAt (fun z : ℂ ↦ nonlinearResidual H_NL (complexVecOfRealImag α β) z n)
      (-((α n : ℂ) + (β n : ℂ) * Complex.I)) E := by
  have hfun : (fun z : ℂ ↦ nonlinearResidual H_NL (complexVecOfRealImag α β) z n) =
      fun z : ℂ ↦
        (H_NL (complexVecOfRealImag α β) *ᵥ complexVecOfRealImag α β) n -
          z * ((α n : ℂ) + (β n : ℂ) * Complex.I) := by
    ext z
    simp [nonlinearResidual, complexVecOfRealImag]
  rw [hfun]
  have hd : HasDerivAt (fun z : ℂ ↦ z * ((α n : ℂ) + (β n : ℂ) * Complex.I))
      ((α n : ℂ) + (β n : ℂ) * Complex.I) E := by
    simpa using (hasDerivAt_id E).mul_const ((α n : ℂ) + (β n : ℂ) * Complex.I)
  simpa using hd.const_sub ((H_NL (complexVecOfRealImag α β) *ᵥ complexVecOfRealImag α β) n)

/-- Real-variable partial derivative `∂F_n / ∂E = -(α_n + i * β_n)` for real energy parameter
`E : ℝ` (`eq:jacobian_F_E`). -/
theorem hasDerivAt_nonlinearResidual_realEnergy {ι : Type*} [Fintype ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (α β : ι → ℝ) (E : ℝ) (n : ι) :
    HasDerivAt (fun t : ℝ ↦ nonlinearResidual H_NL (complexVecOfRealImag α β) (t : ℂ) n)
      (-((α n : ℂ) + (β n : ℂ) * Complex.I)) E := by
  have hcomp := (hasDerivAt_nonlinearResidual_energy H_NL α β (E : ℂ) n).scomp E
    (hasDerivAt_ofReal_complex E)
  simpa [Function.comp_def] using hcomp

/-- `U(1)` gauge invariance of nonlinear eigenpairs whenever `H_NL (c • ψ) = H_NL ψ`. -/
theorem isNonlinearEigenpair_smul_iff {ι : Type*} [Fintype ι] {H_NL : (ι → ℂ) → Matrix ι ι ℂ}
    {c : ℂ} (hc : c ≠ 0) (hinv : ∀ ψ, H_NL (c • ψ) = H_NL ψ) (ψ : ι → ℂ) (E : ℂ) :
    IsNonlinearEigenpair H_NL (c • ψ) E ↔ IsNonlinearEigenpair H_NL ψ E := by
  rw [isNonlinearEigenpair_iff, isNonlinearEigenpair_iff, hinv ψ, mulVec_smul, smul_comm,
    smul_ne_zero_iff]
  simp only [hc, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hψ, heq⟩
    refine ⟨hψ, ?_⟩
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hc hi
  · rintro ⟨hψ, heq⟩
    exact ⟨hψ, by rw [heq]⟩

/-- Reference site `ν = arg max_{j} |(ψ j).re|` used to fix the `U(1)` gauge (`Z = α_ν`) in
`sect:fsolve_gauge`. -/
noncomputable def argmaxRealPartSite {ι : Type*} [Fintype ι] [Nonempty ι] (ψ : ι → ℂ) : ι :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι ↦ |(ψ j).re|)).choose

/-- Every lattice site `j` satisfies `|(ψ j).re| ≤ |(ψ (argmaxRealPartSite ψ)).re|`. -/
theorem abs_le_abs_argmaxRealPartSite {ι : Type*} [Fintype ι] [Nonempty ι] (ψ : ι → ℂ) (j : ι) :
    |(ψ j).re| ≤ |(ψ (argmaxRealPartSite ψ)).re| := by
  have hspec :=
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : ι ↦ |(ψ k).re|)).choose_spec.2
  unfold argmaxRealPartSite
  rw [← hspec]
  exact Finset.le_sup' (fun k : ι ↦ |(ψ k).re|) (Finset.mem_univ j)

/-- If some site has nonzero real part, then `Z = (ψ (argmaxRealPartSite ψ)).re ≠ 0`. -/
theorem re_argmaxRealPartSite_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] {ψ : ι → ℂ}
    (hre : ∃ j, (ψ j).re ≠ 0) :
    (ψ (argmaxRealPartSite ψ)).re ≠ 0 := by
  obtain ⟨j, hj⟩ := hre
  have hpos : 0 < |(ψ j).re| := abs_pos.mpr hj
  have hle := abs_le_abs_argmaxRealPartSite ψ j
  exact abs_pos.mp (lt_of_lt_of_le hpos hle)

/-- Every nonzero state `ψ ≠ 0` admits a unit-modulus `U(1)` phase `c` (`‖c‖ = 1`) such that the
rotated state `c • ψ` has nonzero real part at `argmaxRealPartSite (c • ψ)`. -/
theorem exists_phase_realPart_nonzero {ι : Type*} [Fintype ι] [Nonempty ι] {ψ : ι → ℂ}
    (hψ : ψ ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ((c • ψ) (argmaxRealPartSite (c • ψ))).re ≠ 0 := by
  have hex : ∃ j : ι, ψ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ (funext h)
  obtain ⟨j, hj⟩ := hex
  by_cases hjre : (ψ j).re ≠ 0
  · refine ⟨1, norm_one, re_argmaxRealPartSite_ne_zero ⟨j, ?_⟩⟩
    simpa using hjre
  · have hjim : (ψ j).im ≠ 0 := by
      intro him
      apply hj
      exact Complex.ext (not_not.mp hjre) him
    refine ⟨-Complex.I, by simp, re_argmaxRealPartSite_ne_zero ⟨j, ?_⟩⟩
    simpa using hjim

/-- Under the gauge choice `Z = α ν` (`Z ≠ 0`), the rescaled real component `α̃ n = α n / Z`
equals `1` at the reference site `ν` (removing one real unknown in `eq:fsolve_nl_eq_gauge`). -/
theorem gaugeFixedAlpha_at_ref {ι : Type*} (α : ι → ℝ) (ν : ι) (hZ : α ν ≠ 0) :
    (fun n ↦ α n / α ν) ν = 1 :=
  div_self hZ

/-- Gauged residual relation `F̃(α̃, β̃, E) = Z⁻¹ • F(Z • α̃, Z • β̃, E)` for a nonzero real gauge
factor `Z` (Eqs. 27, 30). -/
theorem nonlinearResidual_real_smul {ι : Type*} [Fintype ι] {H_NL : (ι → ℂ) → Matrix ι ι ℂ}
    {Z : ℝ} (hZ : Z ≠ 0) (hinv : ∀ ψ, H_NL ((Z : ℂ) • ψ) = H_NL ψ)
    (αtilde βtilde : ι → ℝ) (E : ℂ) :
    nonlinearResidual H_NL (complexVecOfRealImag αtilde βtilde) E =
      (Z : ℂ)⁻¹ • nonlinearResidual H_NL (complexVecOfRealImag (Z • αtilde) (Z • βtilde)) E := by
  have hvec : complexVecOfRealImag (Z • αtilde) (Z • βtilde) =
      (Z : ℂ) • complexVecOfRealImag αtilde βtilde := by
    ext n
    simp only [complexVecOfRealImag, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  ext n
  simp only [nonlinearResidual, hvec, hinv, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hZc]

/-- Gauge-rescaled Jacobian identity `∂F̃_n / ∂α̃_l = (∂F_n / ∂α_l)(Z α̃, Z β̃, E)` for `Z ≠ 0`
(`eq:jacobian_F_alpha_gauge`). -/
theorem hasDerivAt_gaugedResidual_alpha {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → (ι → ℝ) → ℂ → ι → ℂ}
    {Z : ℝ} (hZ : Z ≠ 0) (αtilde βtilde : ι → ℝ) (E : ℂ) (n l : ι) {D : ℂ}
    (hD : HasDerivAt (fun s : ℝ ↦ F (Function.update (Z • αtilde) l s) (Z • βtilde) E n)
      D (Z * αtilde l)) :
    HasDerivAt
      (fun t : ℝ ↦ (Z : ℂ)⁻¹ • F (Z • Function.update αtilde l t) (Z • βtilde) E n)
      D (αtilde l) := by
  have hupd :
      ∀ t : ℝ, Z • Function.update αtilde l t = Function.update (Z • αtilde) l (Z * t) := by
    intro t
    ext k
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  simp_rw [hupd]
  have hlin : HasDerivAt (fun t : ℝ ↦ Z * t) Z (αtilde l) := by
    simpa using (hasDerivAt_id (αtilde l)).const_mul Z
  have hcomp : HasDerivAt
      ((fun s : ℝ ↦ F (Function.update (Z • αtilde) l s) (Z • βtilde) E n) ∘ fun t : ℝ ↦ Z * t)
      (Z • D) (αtilde l) :=
    hD.scomp (αtilde l) hlin
  have hscaled := hcomp.const_mul ((Z : ℂ)⁻¹)
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  have hderiv : (Z : ℂ)⁻¹ * (Z • D) = D := by
    rw [Complex.real_smul]
    field_simp [hZc]
  rw [← hderiv]
  exact hscaled

/-- Gauge-rescaled Jacobian identity `∂F̃_n / ∂β̃_l = (∂F_n / ∂β_l)(Z α̃, Z β̃, E)` for `Z ≠ 0`
(`eq:jacobian_F_beta_gauge`). -/
theorem hasDerivAt_gaugedResidual_beta {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → (ι → ℝ) → ℂ → ι → ℂ}
    {Z : ℝ} (hZ : Z ≠ 0) (αtilde βtilde : ι → ℝ) (E : ℂ) (n l : ι) {D : ℂ}
    (hD : HasDerivAt (fun s : ℝ ↦ F (Z • αtilde) (Function.update (Z • βtilde) l s) E n)
      D (Z * βtilde l)) :
    HasDerivAt
      (fun t : ℝ ↦ (Z : ℂ)⁻¹ • F (Z • αtilde) (Z • Function.update βtilde l t) E n)
      D (βtilde l) := by
  have hupd :
      ∀ t : ℝ, Z • Function.update βtilde l t = Function.update (Z • βtilde) l (Z * t) := by
    intro t
    ext k
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  simp_rw [hupd]
  have hlin : HasDerivAt (fun t : ℝ ↦ Z * t) Z (βtilde l) := by
    simpa using (hasDerivAt_id (βtilde l)).const_mul Z
  have hcomp : HasDerivAt
      ((fun s : ℝ ↦ F (Z • αtilde) (Function.update (Z • βtilde) l s) E n) ∘ fun t : ℝ ↦ Z * t)
      (Z • D) (βtilde l) :=
    hD.scomp (βtilde l) hlin
  have hscaled := hcomp.const_mul ((Z : ℂ)⁻¹)
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  have hderiv : (Z : ℂ)⁻¹ * (Z • D) = D := by
    rw [Complex.real_smul]
    field_simp [hZc]
  rw [← hderiv]
  exact hscaled

/-- Gauge-rescaled energy derivative `∂F̃_n / ∂E = Z⁻¹ * (∂F_n / ∂E)(Z α̃, Z β̃, E)`
(`eq:jacobian_F_E_gauge`). -/
theorem hasDerivAt_gaugedResidual_energy {ι : Type*} {F : (ι → ℝ) → (ι → ℝ) → ℂ → ι → ℂ}
    (Z : ℝ) (αtilde βtilde : ι → ℝ) (E : ℂ) (n : ι) {D : ℂ}
    (hD : HasDerivAt (fun z : ℂ ↦ F (Z • αtilde) (Z • βtilde) z n) D E) :
    HasDerivAt (fun z : ℂ ↦ (Z : ℂ)⁻¹ • F (Z • αtilde) (Z • βtilde) z n)
      ((Z : ℂ)⁻¹ * D) E := by
  simpa [smul_eq_mul] using hD.const_mul ((Z : ℂ)⁻¹)

/-- Power-constrained residual consistency: when `ψ` has `L^2` norm `√P` with `0 < P`, the
power-normalized argument `(√P / ‖ψ‖) • ψ` equals `ψ`, so the power-constrained equation
reduces to `nonlinearResidual H_NL ψ E = 0` (`eq:fsolve_nl_eq_gauge_constraint`). -/
theorem powerConstrained_eq_nonlinearResidual {ι : Type*} [Fintype ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (ψ : ι → ℂ) (E : ℂ) {P nrm : ℝ}
    (hP : 0 < P) (hnrm : nrm = Real.sqrt P) :
    (H_NL (((Real.sqrt P / nrm : ℝ) : ℂ) • ψ) *ᵥ ψ - E • ψ) =
      nonlinearResidual H_NL ψ E := by
  have hpos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hdiv : Real.sqrt P / nrm = 1 := by
    rw [hnrm, div_self hpos.ne']
  rw [hdiv, Complex.ofReal_one, one_smul]
  rfl

/-- Equivalence between solving the power-constrained gauged equation
`H_NL((√P / ‖ψ̃‖) • ψ̃) *ᵥ ψ̃ - E • ψ̃ = 0` for `ψ̃ ≠ 0` (`0 < P`) and producing a nonlinear
eigenpair `(ψ, E)` of total Euclidean power `∑ i, ‖ψ i‖^2 = P` via `ψ = (√P / ‖ψ̃‖) • ψ̃`. -/
theorem powerConstrainedGaugedResidual_eq_zero_iff {ι : Type*} [Fintype ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) {ψtilde : EuclideanSpace ℂ ι} (hψ : ψtilde ≠ 0)
    {P : ℝ} (hP : 0 < P) (E : ℂ) :
    (H_NL (((Real.sqrt P / ‖ψtilde‖ : ℝ) : ℂ) • ψtilde.ofLp) *ᵥ ψtilde.ofLp -
        E • ψtilde.ofLp = 0) ↔
      let ψ := ((Real.sqrt P / ‖ψtilde‖ : ℝ) : ℂ) • ψtilde.ofLp
      IsNonlinearEigenpair H_NL ψ E ∧ ∑ i : ι, ‖ψ i‖ ^ 2 = P := by
  have hnrm_pos : 0 < ‖ψtilde‖ := norm_pos_iff.mpr hψ
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  let c : ℝ := Real.sqrt P / ‖ψtilde‖
  have hc_pos : 0 < c := div_pos hsqrt_pos hnrm_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hpow : ∑ i : ι, ‖(((c : ℂ) • ψtilde.ofLp) i)‖ ^ 2 = P := by
    have hsum_norm : ∑ i : ι, ‖ψtilde.ofLp i‖ ^ 2 = ‖ψtilde‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hterm : ∀ i : ι, ‖((c : ℂ) • ψtilde.ofLp) i‖ ^ 2 = c ^ 2 * ‖ψtilde.ofLp i‖ ^ 2 := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum, hsum_norm]
    dsimp [c]
    rw [div_pow, Real.sq_sqrt hP.le, div_mul_cancel₀ _ (pow_ne_zero 2 hnrm_pos.ne')]
  have hψc_ne : (c : ℂ) • ψtilde.ofLp ≠ 0 :=
    smul_ne_zero hc_ne (fun h0 ↦ hψ ((EuclideanSpace.equiv ι ℂ).injective h0))
  dsimp only
  change (H_NL ((c : ℂ) • ψtilde.ofLp) *ᵥ ψtilde.ofLp - E • ψtilde.ofLp = 0) ↔
    IsNonlinearEigenpair H_NL ((c : ℂ) • ψtilde.ofLp) E ∧
      ∑ i : ι, ‖(((c : ℂ) • ψtilde.ofLp) i)‖ ^ 2 = P
  rw [isNonlinearEigenpair_iff]
  constructor
  · intro h0
    have heq := sub_eq_zero.mp h0
    refine ⟨⟨hψc_ne, ?_⟩, hpow⟩
    rw [mulVec_smul, heq, smul_comm]
  · rintro ⟨⟨_, heig⟩, _⟩
    rw [mulVec_smul, smul_comm] at heig
    refine sub_eq_zero.mpr ?_
    ext i
    have hi := congrFun heig i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ hc_ne hi

/-- Linear operator `M = -(H₀ - E • I)` in the Petviashvili reformulation (Eq. 37). -/
def petviashviliLinearOp {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (E : ℂ) : Matrix ι ι ℂ :=
  -(H₀ - E • (1 : Matrix ι ι ℂ))

/-- For an additive decomposition `H_NL(ψ) = H₀ + H₁(ψ)`, the nonlinear eigenvalue equation
`(H₀ + H₁(ψ)) *ᵥ ψ = E • ψ` is equivalent to the Petviashvili equation
`petviashviliLinearOp H₀ E *ᵥ ψ = H₁(ψ) *ᵥ ψ` (`eq:petviashvili`). -/
theorem petviashviliLinearOp_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : Matrix ι ι ℂ) (H₁ : (ι → ℂ) → Matrix ι ι ℂ) (ψ : ι → ℂ) (E : ℂ) :
    petviashviliLinearOp H₀ E *ᵥ ψ = H₁ ψ *ᵥ ψ ↔ (H₀ + H₁ ψ) *ᵥ ψ = E • ψ := by
  simp only [petviashviliLinearOp, neg_sub, sub_mulVec, smul_mulVec, one_mulVec, add_mulVec]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢
    linear_combination -hi
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢
    linear_combination -hi

/-- Stabilizing quotient `S_k = ⟨M ψ, ψ⟩ / ⟨ψ_p(ψ), ψ⟩` in the Petviashvili iteration, with
sesquilinear inner product `⟨v, w⟩ = ∑ i, star (v i) * w i` (`eq:petviashvili_S_k`). -/
noncomputable def petviashviliFactor {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ_p : (ι → ℂ) → (ι → ℂ)) (ψ : ι → ℂ) : ℂ :=
  (star (M *ᵥ ψ) ⬝ᵥ ψ) / (star (ψ_p ψ) ⬝ᵥ ψ)

/-- Single step `ψ_{k+1} = S_k ^ γ • (M⁻¹ *ᵥ ψ_p(ψ_k))` of the Petviashvili iteration
(`eq:petviashvili_psi_np1`). -/
noncomputable def petviashviliStep {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (ψ_p : (ι → ℂ) → (ι → ℂ)) (γ : ℂ) (ψ : ι → ℂ) : ι → ℂ :=
  (petviashviliFactor M ψ_p ψ ^ γ) • (M⁻¹ *ᵥ ψ_p ψ)

/-- Stopping residual `‖ψ_p(ψ) - M *ᵥ ψ‖₁ = ∑ i, ‖(ψ_p ψ - M *ᵥ ψ) i‖` in the Petviashvili
iteration (`eq:petviashvili_tol`). -/
noncomputable def petviashviliResidualL1 {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ_p : (ι → ℂ) → (ι → ℂ)) (ψ : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖(ψ_p ψ - M *ᵥ ψ) i‖

/-- Heuristic exponent `γ = p / (p - 1)` for homogeneous degree-`p` nonlinearities (Eq. 43). -/
noncomputable def petviashviliHeuristicExponent (p : ℝ) : ℝ :=
  p / (p - 1)

/-- Scaling homogeneity of `petviashviliFactor`: when `ψ_p` is real-homogeneous of degree `p`
(`ψ_p(r • ψ) = r^p • ψ_p(ψ)` for `0 < r`), `S_k(r • ψ) = (r / r^p) * S_k(ψ)`. -/
theorem petviashviliFactor_smul_pos {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    {ψ_p : (ι → ℂ) → (ι → ℂ)} {p : ℕ}
    (hhom : ∀ (r : ℝ), 0 < r → ∀ φ, ψ_p ((r : ℂ) • φ) = ((r ^ p : ℝ) : ℂ) • ψ_p φ)
    {r : ℝ} (hr : 0 < r) (ψ : ι → ℂ) :
    petviashviliFactor M ψ_p ((r : ℂ) • ψ) =
      (((r / r ^ p : ℝ)) : ℂ) * petviashviliFactor M ψ_p ψ := by
  unfold petviashviliFactor
  have hnum : star (M *ᵥ ((r : ℂ) • ψ)) ⬝ᵥ ((r : ℂ) • ψ) =
      ((r ^ 2 : ℝ) : ℂ) * (star (M *ᵥ ψ) ⬝ᵥ ψ) := by
    simp only [mulVec_smul, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hden : star (ψ_p ((r : ℂ) • ψ)) ⬝ᵥ ((r : ℂ) • ψ) =
      ((r ^ p * r : ℝ) : ℂ) * (star (ψ_p ψ) ⬝ᵥ ψ) := by
    rw [hhom r hr ψ]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hnum, hden]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr_ne]

/-- At the heuristic exponent `γ = petviashviliHeuristicExponent p = p / (p - 1)` for `1 < p`,
the radial scaling factors `(r / r^p)^γ` and `r^p` cancel identically (`(r^(1 - p))^γ * r^p = 1`)
for every `0 < r`. -/
theorem rpow_petviashviliHeuristicExponent_cancel {p : ℕ} (hp : 1 < p) {r : ℝ} (hr : 0 < r) :
    (r / r ^ p) ^ petviashviliHeuristicExponent (p : ℝ) * r ^ p = 1 := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp
    linarith
  have hdiv : r / r ^ p = r ^ (1 - (p : ℝ)) := by
    rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_natCast]
  rw [hdiv, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r p, ← Real.rpow_add hr]
  have hexp : (1 - (p : ℝ)) * petviashviliHeuristicExponent (p : ℝ) + (p : ℝ) = 0 := by
    unfold petviashviliHeuristicExponent
    field_simp [hp1]
    ring
  rw [hexp, Real.rpow_zero]

/-- Exact fixed-point property of the Petviashvili iteration: if `M` is invertible,
`M *ᵥ ψ = ψ_p ψ`, and `⟨ψ_p ψ, ψ⟩ ≠ 0`, then `S_k = 1`, `petviashviliResidualL1 M ψ_p ψ = 0`,
and `petviashviliStep M ψ_p γ ψ = ψ`. -/
theorem petviashviliStep_fixedPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M) (ψ_p : (ι → ℂ) → (ι → ℂ)) (γ : ℂ) {ψ : ι → ℂ}
    (hsol : M *ᵥ ψ = ψ_p ψ) (hden : star (ψ_p ψ) ⬝ᵥ ψ ≠ 0) :
    petviashviliFactor M ψ_p ψ = 1 ∧
      petviashviliResidualL1 M ψ_p ψ = 0 ∧
      petviashviliStep M ψ_p γ ψ = ψ := by
  have hS : petviashviliFactor M ψ_p ψ = 1 := by
    unfold petviashviliFactor
    rw [hsol, div_self hden]
  refine ⟨hS, ?_, ?_⟩
  · unfold petviashviliResidualL1
    simp [hsol]
  · unfold petviashviliStep
    rw [hS, Complex.one_cpow, one_smul, ← hsol, mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), one_mulVec]

end Papers.arxiv_2307_08374
