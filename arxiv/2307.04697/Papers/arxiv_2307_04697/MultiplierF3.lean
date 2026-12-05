module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.Multipliers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact Time Derivatives of Auxiliary Multipliers `I₁`, `I₂`, `I₃` and Combined Multiplier `F₃`

Exact classical trajectory derivatives of $I_1$, $I_2$, $I_3$, and the combined multiplier
$F_3 = I_1 + \frac{\rho \beta \mu}{b \gamma_g} I_2 + \frac{\mu c}{\gamma_g} I_3$ when
$\gamma_g \neq 0$ and $\chi_g = 0$ (`\eqref{29a}`, `\eqref{30a}`, `\eqref{31}`, `\eqref{32b}`) for
Ahmima and Fareh (`arXiv:2307.04697`, Section 4), formalized under standard Lean axioms.

## Main declarations

* Auxiliary multiplier derivatives: `hasDerivWithinAt_functionalI1`, `hasDerivAt_functionalI1`,
  `hasDerivWithinAt_functionalI2`, `hasDerivAt_functionalI2`, `hasDerivWithinAt_functionalI3`,
  `hasDerivAt_functionalI3`.
* Combined multiplier `F₃` derivative (`\eqref{32b}`): `hasDerivWithinAt_functionalF3`,
  `hasDerivAt_functionalF3`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 4, Lemma `\ref{32a}` / `\ref{35}` (`\eqref{29a}`–`\eqref{32b}`):
  `hasDerivWithinAt_functionalI1`, `hasDerivAt_functionalI1`, `hasDerivWithinAt_functionalI2`,
  `hasDerivAt_functionalI2`, `hasDerivWithinAt_functionalI3`, `hasDerivAt_functionalI3`,
  `hasDerivWithinAt_functionalF3`, `hasDerivAt_functionalF3`.

## Formalization Notes

* None in these exact derivative identities; note that `\eqref{29a}` prints $a$ for $\mu$ in
  $\frac{J a}{b}$ and `\eqref{30a}` omits a minus sign before $\beta \langle \phi_{xt}, u_t
  \rangle$ on the display preceding `\eqref{30a}` while recovering $+\beta \langle \phi_{xt}, u_t
  \rangle$ in `\eqref{30a}`; the formalized identities prove the exact coefficients matching
  `\eqref{8}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

section CombinedMultiplierDerivatives

variable (P : PorousMedium) (K : MemoryKernel)

private lemma inner_lincomb2_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ : ℝ) (x₁ x₂ y : E) :
    ⟪c₁ • x₁ + c₂ • x₂, y⟫_ℝ = c₁ * ⟪x₁, y⟫_ℝ + c₂ * ⟪x₂, y⟫_ℝ := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

private lemma inner_lincomb4_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ c₃ c₄ : ℝ) (x₁ x₂ x₃ x₄ y : E) :
    ⟪c₁ • x₁ - c₂ • x₂ - c₃ • x₃ - c₄ • x₄, y⟫_ℝ =
      c₁ * ⟪x₁, y⟫_ℝ - c₂ * ⟪x₂, y⟫_ℝ - c₃ * ⟪x₃, y⟫_ℝ - c₄ * ⟪x₄, y⟫_ℝ := by
  rw [inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]

private lemma inner_right_lincomb4_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (c₁ c₂ c₃ c₄ : ℝ) (x₁ x₂ x₃ x₄ : E) :
    ⟪y, c₁ • x₁ - c₂ • x₂ - c₃ • x₃ - c₄ • x₄⟫_ℝ =
      c₁ * ⟪y, x₁⟫_ℝ - c₂ * ⟪y, x₂⟫_ℝ - c₃ * ⟪y, x₃⟫_ℝ - c₄ * ⟪y, x₄⟫_ℝ := by
  rw [inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]

private lemma hasDerivWithinAt_of_eq {f g : ℝ → ℝ} {d₁ d₂ : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f d₁ s t) (hfg : ∀ τ, f τ = g τ) (hd : d₁ = d₂) :
    HasDerivWithinAt g d₂ s t := by
  have heq : f = g := funext hfg
  rwa [heq, hd] at hf

private lemma norm_psi_coe_sq {P : PorousMedium} {K : MemoryKernel} (U : EnergySpace P K) :
    ‖(U.psi : L2ZeroPi)‖ ^ 2 = ‖U.psi‖ ^ 2 := rfl

private lemma i1_algebra (α ρ b μ J ξ β : ℝ) (hb : b ≠ 0) (hρ : ρ ≠ 0) (hJ : J ≠ 0)
    (iphixux npg ivxpsi iphiux nux ithxux npv iphithx npsi ivPpsi nS : ℝ)
    (hmech : μ * nux + ξ * npv + 2 * b * iphiux = nS + (ξ - b ^ 2 / μ) * npv) :
    (α * ρ / b) * ((-(μ / ρ) * iphixux + (b / ρ) * npg) + -ivxpsi) +
      (J * μ / b) *
        (ivxpsi + ((α / J) * iphixux - (ξ / J) * iphiux - (b / J) * nux - (β / J) * ithxux)) +
      2 * J * ((-(α / J) * npg - (ξ / J) * npv - (b / J) * iphiux - (β / J) * iphithx) + npsi) -
      (ρ * ξ / b) * (ivPpsi + (-(μ / ρ) * iphiux - (b / ρ) * npv)) =
    -nS - (ξ - b ^ 2 / μ) * npv - α * npg + 2 * J * npsi -
      2 * β * iphithx - (μ * β / b) * ithxux - (ρ * ξ / b) * ivPpsi +
      (J * μ / b - α * ρ / b) * ivxpsi := by
  have h1 : (α * ρ / b) * ((-(μ / ρ) * iphixux + (b / ρ) * npg) + -ivxpsi) +
      (J * μ / b) *
        (ivxpsi + ((α / J) * iphixux - (ξ / J) * iphiux - (b / J) * nux - (β / J) * ithxux)) +
      2 * J * ((-(α / J) * npg - (ξ / J) * npv - (b / J) * iphiux - (β / J) * iphithx) + npsi) -
      (ρ * ξ / b) * (ivPpsi + (-(μ / ρ) * iphiux - (b / ρ) * npv)) =
      -(μ * nux + ξ * npv + 2 * b * iphiux) - α * npg + 2 * J * npsi -
        2 * β * iphithx - (μ * β / b) * ithxux - (ρ * ξ / b) * ivPpsi +
        (J * μ / b - α * ρ / b) * ivxpsi := by
    field_simp [hb, hρ, hJ]; ring
  linarith [h1, hmech]

/-- Exact time derivative of `functionalI1` along a classical solution (`\eqref{29a}`). -/
theorem hasDerivWithinAt_functionalI1
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    let Ut := solutionDomainElem P K hU₀ t
    HasDerivWithinAt (fun τ ↦ functionalI1 P K (U τ))
      (-‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        (P.ξ - P.b ^ 2 / P.μ) * ‖H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        P.α * ‖H1ZeroMean.gradientL (U t).phi‖ ^ 2 + 2 * P.J * ‖(U t).psi‖ ^ 2 -
        2 * P.β * ⟪H1ZeroMean.valueL (U t).phi, DirichletH1.gradientL (domTheta1 P K Ut)⟫_ℝ -
        (P.μ * P.β / P.b) *
          ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ -
        (P.ρ * P.ξ / P.b) *
          ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ +
        (P.J * P.μ / P.b - P.α * P.ρ / P.b) *
          ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ)
      (Ici 0) t := by
  intro U Ut
  have hd1 := ((hasDerivWithinAt_solution_phi_gradientL P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_v P K hU₀ ht)).const_mul (P.α * P.ρ / P.b)
  have hd2 := ((hasDerivWithinAt_solution_psi_coe P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_u_gradientL P K hU₀ ht)).const_mul (P.J * P.μ / P.b)
  have hd3 := ((hasDerivWithinAt_solution_phi_valueL P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_psi_coe P K hU₀ ht)).const_mul (2 * P.J)
  have hd4 := ((hasDerivWithinAt_solution_v P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_primitive_phi_valueL P K hU₀ ht)).const_mul (P.ρ * P.ξ / P.b)
  have hd := ((hd1.fun_add hd2).fun_add hd3).fun_sub hd4
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalI1_def P K (U τ)).symm) ?_
  let ux : L2ZeroPi := DirichletH1.gradientL (U t).u
  let pv : L2ZeroPi := H1ZeroMean.valueL (U t).phi
  let pg : L2ZeroPi := H1ZeroMean.gradientL (U t).phi
  let Pφ := zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi)
  let Pψ := zeroMeanPrimitiveL (U t).psi
  have h_ibp_uv : ⟪H1ZeroMean.gradientL (domPsi1 P K Ut), (U t).v⟫_ℝ =
      -⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ := by
    have hv : (U t).v = DirichletH1.valueL (domV1 P K Ut) :=
      ((domV1_valueL P K Ut).trans (by rw [coe_solutionDomainElem])).symm
    rw [hv, H1ZeroMean.inner_gradient_dirichlet_eq_neg, domPsi1_valueL, coe_solutionDomainElem,
      real_inner_comm]
  have h_ibp_uxx : ⟪pg, domUxx P K Ut⟫_ℝ = -⟪domPhixx P K Ut, ux⟫_ℝ := by
    have h := inner_domUxx_phi_gradientL P K Ut
    rw [coe_solutionDomainElem] at h
    exact (real_inner_comm (domUxx P K Ut) pg).trans
      (h.trans (congrArg Neg.neg (real_inner_comm (domPhixx P K Ut) ux)))
  have h1a : ⟪pg, (P.μ / P.ρ) • domUxx P K Ut + (P.b / P.ρ) • pg⟫_ℝ =
      -(P.μ / P.ρ) * ⟪domPhixx P K Ut, ux⟫_ℝ + (P.b / P.ρ) * ‖pg‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h_ibp_uxx,
      real_inner_self_eq_norm_sq]; ring
  have h2a : ⟪((U t).psi : L2ZeroPi), DirichletH1.gradientL (domV1 P K Ut)⟫_ℝ =
      ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ := real_inner_comm _ _
  have h2b : ⟪(P.α / P.J) • domPhixx P K Ut - (P.ξ / P.J) • pv -
      (P.b / P.J) • ux - (P.β / P.J) • DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ =
      (P.α / P.J) * ⟪domPhixx P K Ut, ux⟫_ℝ - (P.ξ / P.J) * ⟪pv, ux⟫_ℝ -
        (P.b / P.J) * ‖ux‖ ^ 2 -
        (P.β / P.J) * ⟪DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ := by
    rw [inner_lincomb4_sub, real_inner_self_eq_norm_sq]
  have h3a : ⟪pv, (P.α / P.J) • domPhixx P K Ut - (P.ξ / P.J) • pv -
      (P.b / P.J) • ux - (P.β / P.J) • DirichletH1.gradientL (domTheta1 P K Ut)⟫_ℝ =
      -(P.α / P.J) * ‖pg‖ ^ 2 - (P.ξ / P.J) * ‖pv‖ ^ 2 - (P.b / P.J) * ⟪pv, ux⟫_ℝ -
        (P.β / P.J) * ⟪pv, DirichletH1.gradientL (domTheta1 P K Ut)⟫_ℝ := by
    have hibp : ⟪pv, domPhixx P K Ut⟫_ℝ = -‖pg‖ ^ 2 := by
      have h := inner_domPhixx_zeroMean P K Ut (U t).phi
      rw [coe_solutionDomainElem] at h
      exact (real_inner_comm (domPhixx P K Ut) pv).trans
        (h.trans (congrArg Neg.neg (real_inner_self_eq_norm_sq pg)))
    rw [inner_right_lincomb4_sub, hibp, real_inner_self_eq_norm_sq]; ring
  have h3b : ⟪((U t).psi : L2ZeroPi), ((U t).psi : L2ZeroPi)⟫_ℝ = ‖(U t).psi‖ ^ 2 :=
    (real_inner_self_eq_norm_sq _).trans (norm_psi_coe_sq (U t))
  have h4b : ⟪(P.μ / P.ρ) • domUxx P K Ut + (P.b / P.ρ) • pg, DirichletH1.valueL Pφ⟫_ℝ =
      -(P.μ / P.ρ) * ⟪pv, ux⟫_ℝ - (P.b / P.ρ) * ‖pv‖ ^ 2 := by
    have h4b0 := inner_domUxx_primitive_phi P K Ut
    rw [coe_solutionDomainElem] at h4b0
    have h4b1 : ⟪domUxx P K Ut, DirichletH1.valueL Pφ⟫_ℝ = -⟪pv, ux⟫_ℝ := h4b0
    have h4b2 : ⟪pg, DirichletH1.valueL Pφ⟫_ℝ = -‖pv‖ ^ 2 :=
      inner_H1ZeroMean_gradientL_primitive_phi (U t).phi
    rw [inner_lincomb2_add, h4b1, h4b2]; ring
  have halg := i1_algebra P.α P.ρ P.b P.μ P.J P.ξ P.β P.hb.ne' P.hρ.ne' P.hJ.ne'
    ⟪domPhixx P K Ut, ux⟫_ℝ (‖pg‖ ^ 2)
    ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ
    ⟪pv, ux⟫_ℝ (‖ux‖ ^ 2) ⟪DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ
    (‖pv‖ ^ 2) ⟪pv, DirichletH1.gradientL (domTheta1 P K Ut)⟫_ℝ (‖(U t).psi‖ ^ 2)
    ⟪(U t).v, DirichletH1.valueL Pψ⟫_ℝ
    (‖Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv‖ ^ 2) (mechanical_energy_identity P ux pv)
  dsimp only [ux, pv, pg, Pφ, Pψ] at h1a h2b h3a h4b halg
  linear_combination
    (P.α * P.ρ / P.b) * (h1a + h_ibp_uv) + (P.J * P.μ / P.b) * (h2a + h2b) +
      2 * P.J * (h3a + h3b) - (P.ρ * P.ξ / P.b) * h4b + halg

/-- Two-sided derivative of `functionalI1` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalI1
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    let Ut := solutionDomainElem P K hU₀ t
    HasDerivAt (fun τ ↦ functionalI1 P K (U τ))
      (-‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        (P.ξ - P.b ^ 2 / P.μ) * ‖H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        P.α * ‖H1ZeroMean.gradientL (U t).phi‖ ^ 2 + 2 * P.J * ‖(U t).psi‖ ^ 2 -
        2 * P.β * ⟪H1ZeroMean.valueL (U t).phi, DirichletH1.gradientL (domTheta1 P K Ut)⟫_ℝ -
        (P.μ * P.β / P.b) *
          ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ -
        (P.ρ * P.ξ / P.b) *
          ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ +
        (P.J * P.μ / P.b - P.α * P.ρ / P.b) *
          ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ) t :=
  (hasDerivWithinAt_functionalI1 P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma i2_algebra_aux (s b g0 c β : ℝ) (hs : s ≠ 0)
    (cθtv ivxpsi iWxpsi ithxux ithphix iκ'S : ℝ) :
    -(1 / s) *
      ((-s * (c * cθtv - β * ivxpsi) + (b / s) * iWxpsi) +
        (g0 * s * ithxux - g0 * (b / s) * ithphix + iκ'S)) =
    -g0 * ithxux + (b / s ^ 2) * g0 * ithphix - (1 / s) * iκ'S +
      c * cθtv - β * ivxpsi - (b / s ^ 2) * iWxpsi := by
  field_simp [hs]
  ring

private lemma i2_algebra (μ b g0 c β : ℝ) (hμ : 0 < μ)
    (cθtv ivxpsi iWxpsi ithxux ithphix iκ'S : ℝ) :
    -(1 / Real.sqrt μ) *
      ((-Real.sqrt μ * (c * cθtv - β * ivxpsi) + (b / Real.sqrt μ) * iWxpsi) +
        (g0 * Real.sqrt μ * ithxux - g0 * (b / Real.sqrt μ) * ithphix + iκ'S)) =
    -g0 * ithxux + (b / μ) * g0 * ithphix - (1 / Real.sqrt μ) * iκ'S +
      c * cθtv - β * ivxpsi - (b / μ) * iWxpsi := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  simpa only [hsq] using i2_algebra_aux (Real.sqrt μ) b g0 c β (Real.sqrt_pos.2 hμ).ne'
    cθtv ivxpsi iWxpsi ithxux ithphix iκ'S

/-- Exact time derivative of `functionalI2` along a classical solution (`\eqref{30a}`). -/
theorem hasDerivWithinAt_functionalI2
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    let Ut := solutionDomainElem P K hU₀ t
    HasDerivWithinAt (fun τ ↦ functionalI2 P K (U τ))
      (-K.gZero * ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ +
        (P.b / P.μ) * K.gZero * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ -
        (1 / Real.sqrt P.μ) *
          ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s),
            Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
              (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi⟫_ℝ +
        P.c * ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
            (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ -
        P.β * ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ -
        (P.b / P.μ) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ)
      (Ici 0) t := by
  intro U Ut
  have hWx := hasDerivWithinAt_solution_historyIntegral_gradientL P K hU₀ ht
  have hS := ((hasDerivWithinAt_solution_u_gradientL P K hU₀ ht).const_smul (Real.sqrt P.μ)).fun_add
    ((hasDerivWithinAt_solution_phi_valueL P K hU₀ ht).const_smul (P.b / Real.sqrt P.μ))
  have hd := (hWx.inner ℝ hS).const_mul (-(1 / Real.sqrt P.μ))
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalI2_def P K (U τ)).symm) ?_
  let ux : L2ZeroPi := DirichletH1.gradientL (U t).u
  let pv : L2ZeroPi := H1ZeroMean.valueL (U t).phi
  let pg : L2ZeroPi := H1ZeroMean.gradientL (U t).phi
  let S : L2ZeroPi := Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv
  have hWxx_id : ⟪domWxx P K Ut, (U t).v⟫_ℝ =
      P.c * ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
          (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ -
        P.β * ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ := by
    rw [inner_lincomb2_add]
    have hv : (U t).v = DirichletH1.valueL (domV1 P K Ut) :=
      ((domV1_valueL P K Ut).trans (by rw [coe_solutionDomainElem])).symm
    have hibp : ⟪H1ZeroMean.gradientL (domPsi1 P K Ut), (U t).v⟫_ℝ =
        -⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ := by
      rw [hv, H1ZeroMean.inner_gradient_dirichlet_eq_neg, domPsi1_valueL, coe_solutionDomainElem,
        real_inner_comm]
    rw [hibp]; field_simp [P.hc.ne']; ring
  have h1 : ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta),
      Real.sqrt P.μ • DirichletH1.gradientL (domV1 P K Ut) +
        (P.b / Real.sqrt P.μ) • ((U t).psi : L2ZeroPi)⟫_ℝ =
      -Real.sqrt P.μ *
          (P.c * ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
              (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ -
            P.β * ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ) +
        (P.b / Real.sqrt P.μ) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hibp := inner_domWxx_dirichlet P K Ut (domV1 P K Ut)
    rw [domV1_valueL, coe_solutionDomainElem] at hibp
    linarith [hWxx_id, congrArg (Real.sqrt P.μ * ·) hibp, congrArg (Real.sqrt P.μ * ·) hWxx_id]
  have h2 : ⟪K.gZero • DirichletH1.gradientL (domTheta1 P K Ut) +
      ∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s), S⟫_ℝ =
      K.gZero * Real.sqrt P.μ * ⟪DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ -
        K.gZero * (P.b / Real.sqrt P.μ) * ⟪(U t).theta, pg⟫_ℝ +
        ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s), S⟫_ℝ := by
    have hθ_pv : ⟪DirichletH1.gradientL (domTheta1 P K Ut), pv⟫_ℝ = -⟪(U t).theta, pg⟫_ℝ := by
      have h := H1ZeroMean.inner_value_gradient_eq_neg_of_dirichlet (U t).phi (domTheta1 P K Ut)
      rw [domTheta1_valueL, coe_solutionDomainElem] at h
      exact (real_inner_comm _ _).trans (h.trans (congrArg Neg.neg (real_inner_comm _ _)))
    have hθS : ⟪DirichletH1.gradientL (domTheta1 P K Ut), S⟫_ℝ =
        Real.sqrt P.μ * ⟪DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ -
          (P.b / Real.sqrt P.μ) * ⟪(U t).theta, pg⟫_ℝ := by
      dsimp only [S]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hθ_pv]; ring
    rw [inner_add_left, real_inner_smul_left, hθS]; ring
  have halg := i2_algebra P.μ P.b K.gZero P.c P.β P.hμ
    ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) + (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ
    ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ
    ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ
    ⟪DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ ⟪(U t).theta, pg⟫_ℝ
    ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s), S⟫_ℝ
  dsimp only [ux, pv, pg, S] at h2 halg
  linear_combination -(1 / Real.sqrt P.μ) * (h1 + h2) + halg

/-- Two-sided derivative of `functionalI2` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalI2
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    let Ut := solutionDomainElem P K hU₀ t
    HasDerivAt (fun τ ↦ functionalI2 P K (U τ))
      (-K.gZero * ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ +
        (P.b / P.μ) * K.gZero * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ -
        (1 / Real.sqrt P.μ) *
          ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s),
            Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
              (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi⟫_ℝ +
        P.c * ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
            (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ -
        P.β * ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ -
        (P.b / P.μ) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ) t :=
  (hasDerivWithinAt_functionalI2 P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Exact time derivative of `functionalI3` along a classical solution (`\eqref{31}`). -/
theorem hasDerivWithinAt_functionalI3
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    let Ut := solutionDomainElem P K hU₀ t
    HasDerivWithinAt (fun τ ↦ functionalI3 P K (U τ))
      (-(P.β * P.ρ / P.b) *
          ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
            (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ +
        (P.β * P.μ / P.b) *
          ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ -
        P.β * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ)
      (Ici 0) t := by
  intro U Ut
  have hd := ((hasDerivWithinAt_solution_theta P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_v P K hU₀ ht)).const_mul (-(P.β * P.ρ / P.b))
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalI3_def P K (U τ)).symm) ?_
  have h1 : ⟪(U t).theta, (P.μ / P.ρ) • domUxx P K Ut +
      (P.b / P.ρ) • H1ZeroMean.gradientL (U t).phi⟫_ℝ =
      -(P.μ / P.ρ) * ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ +
        (P.b / P.ρ) * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hθ_eq : (U t).theta = DirichletH1.valueL (domTheta1 P K Ut) :=
      ((domTheta1_valueL P K Ut).trans (by rw [coe_solutionDomainElem])).symm
    have hu : DirichletH1.gradientL Ut.1.u = DirichletH1.gradientL (U t).u := by
      rw [coe_solutionDomainElem]
    have hibp : ⟪(U t).theta, domUxx P K Ut⟫_ℝ =
        -⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ := by
      rw [hθ_eq, real_inner_comm, inner_domUxx_dirichlet P K Ut (domTheta1 P K Ut), hu,
        real_inner_comm]
    rw [hibp]; ring
  change -(P.β * P.ρ / P.b) *
    (⟪(U t).theta, (P.μ / P.ρ) • domUxx P K Ut + (P.b / P.ρ) • H1ZeroMean.gradientL (U t).phi⟫_ℝ +
      ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
        (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ) = _
  rw [h1]; field_simp [P.hb.ne', P.hρ.ne']; ring

/-- Two-sided derivative of `functionalI3` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalI3
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    let Ut := solutionDomainElem P K hU₀ t
    HasDerivAt (fun τ ↦ functionalI3 P K (U τ))
      (-(P.β * P.ρ / P.b) *
          ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
            (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ +
        (P.β * P.μ / P.b) *
          ⟪DirichletH1.gradientL (domTheta1 P K Ut), DirichletH1.gradientL (U t).u⟫_ℝ -
        P.β * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ) t :=
  (hasDerivWithinAt_functionalI3 P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma f3_algebra_aux {ρ β s b c J α g0 γ : ℝ} (hb : b ≠ 0) (hs : s ≠ 0) (hα : α ≠ 0)
    (hγ : γ ≠ 0) (hγ_eq : c * s ^ 2 - ρ * g0 = γ)
    (hχ : ρ / s ^ 2 - J / α + ρ * β ^ 2 / (α * γ) = 0)
    (nS cnpv npg npsi ithphix ithxux ivPpsi ivxpsi iκ'S iθt_v iWxpsi : ℝ) :
    (-nS - cnpv - α * npg + 2 * J * npsi - 2 * β * (-ithphix) - (s ^ 2 * β / b) * ithxux -
        ivPpsi + (J * s ^ 2 / b - α * ρ / b) * ivxpsi) +
      (ρ * β * s ^ 2 / (b * γ)) *
        (-g0 * ithxux + (b / s ^ 2) * g0 * ithphix - (1 / s) * iκ'S + c * iθt_v -
          β * ivxpsi - (b / s ^ 2) * iWxpsi) +
      (s ^ 2 * c / γ) * (-(β * ρ / b) * iθt_v + (β * s ^ 2 / b) * ithxux - β * ithphix) =
    -nS - cnpv - α * npg + 2 * J * npsi - ivPpsi -
      (ρ * β * s / (b * γ)) * iκ'S + β * ithphix - (ρ * β / γ) * iWxpsi := by
  have hχ_mul : J * s ^ 2 * γ - α * ρ * γ - ρ * β ^ 2 * s ^ 2 = 0 := by
    have h := hχ; field_simp [hs, hα, hγ] at h; linarith
  field_simp [hb, hs, hγ]
  linear_combination (β * s ^ 2 * ithxux - b * β * ithphix) * hγ_eq + ivxpsi * hχ_mul

private lemma f3_algebra {ρ β μ b c J α g0 γ : ℝ} (hb : b ≠ 0) (hμ : 0 < μ) (hα : α ≠ 0)
    (hγ : γ ≠ 0) (hγ_eq : c * μ - ρ * g0 = γ)
    (hχ : ρ / μ - J / α + ρ * β ^ 2 / (α * γ) = 0)
    (nS cnpv npg npsi ithphix ithxux ivPpsi ivxpsi iκ'S iθt_v iWxpsi : ℝ) :
    (-nS - cnpv - α * npg + 2 * J * npsi - 2 * β * (-ithphix) - (μ * β / b) * ithxux -
        ivPpsi + (J * μ / b - α * ρ / b) * ivxpsi) +
      (ρ * β * μ / (b * γ)) *
        (-g0 * ithxux + (b / μ) * g0 * ithphix - (1 / Real.sqrt μ) * iκ'S + c * iθt_v -
          β * ivxpsi - (b / μ) * iWxpsi) +
      (μ * c / γ) * (-(β * ρ / b) * iθt_v + (β * μ / b) * ithxux - β * ithphix) =
    -nS - cnpv - α * npg + 2 * J * npsi - ivPpsi -
      (ρ * β * Real.sqrt μ / (b * γ)) * iκ'S + β * ithphix - (ρ * β / γ) * iWxpsi := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hrt : Real.sqrt (Real.sqrt μ ^ 2) = Real.sqrt μ := Real.sqrt_sq (Real.sqrt_nonneg μ)
  rw [← hsq] at hγ_eq hχ ⊢
  rw [hrt]
  exact f3_algebra_aux hb (Real.sqrt_pos.2 hμ).ne' hα hγ hγ_eq hχ
    nS cnpv npg npsi ithphix ithxux ivPpsi ivxpsi iκ'S iθt_v iWxpsi

/-- Exact time derivative of `functionalF3` along a classical solution when $\gamma_g \neq 0$ and
$\chi_g = 0$ (`\eqref{32b}`). -/
theorem hasDerivWithinAt_functionalF3
    (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0)
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivWithinAt (fun τ ↦ functionalF3 P K (U τ))
      (-‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        (P.ξ - P.b ^ 2 / P.μ) * ‖H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        P.α * ‖H1ZeroMean.gradientL (U t).phi‖ ^ 2 + 2 * P.J * ‖(U t).psi‖ ^ 2 -
        (P.ρ * P.ξ / P.b) * ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ -
        (P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) *
          ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s),
            Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
              (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi⟫_ℝ +
        P.β * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ -
        (P.ρ * P.β / gammaG P K) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ)
      (Ici 0) t := by
  intro U
  let Ut := solutionDomainElem P K hU₀ t
  have hd1 := hasDerivWithinAt_functionalI1 P K hU₀ ht
  have hd2 := (hasDerivWithinAt_functionalI2 P K hU₀ ht).const_mul
    (P.ρ * P.β * P.μ / (P.b * gammaG P K))
  have hd3 := (hasDerivWithinAt_functionalI3 P K hU₀ ht).const_mul (P.μ * P.c / gammaG P K)
  have hd := (hd1.fun_add hd2).fun_add hd3
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalF3_def P K (U τ)).symm) ?_
  let ux : L2ZeroPi := DirichletH1.gradientL (U t).u
  let pv : L2ZeroPi := H1ZeroMean.valueL (U t).phi
  let pg : L2ZeroPi := H1ZeroMean.gradientL (U t).phi
  let S : L2ZeroPi := Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv
  have hθφ : ⟪pv, DirichletH1.gradientL (domTheta1 P K Ut)⟫_ℝ = -⟪(U t).theta, pg⟫_ℝ := by
    have h := H1ZeroMean.inner_value_gradient_eq_neg_of_dirichlet (U t).phi (domTheta1 P K Ut)
    rw [domTheta1_valueL, coe_solutionDomainElem] at h
    exact h.trans (congrArg Neg.neg (real_inner_comm _ _))
  have halg := f3_algebra P.hb.ne' P.hμ P.hα.ne' hγ (gammaG_def P K).symm
    ((chiG_def P K).symm.trans hχ)
    (‖S‖ ^ 2) ((P.ξ - P.b ^ 2 / P.μ) * ‖pv‖ ^ 2) (‖pg‖ ^ 2) (‖(U t).psi‖ ^ 2)
    ⟪(U t).theta, pg⟫_ℝ ⟪DirichletH1.gradientL (domTheta1 P K Ut), ux⟫_ℝ
    ((P.ρ * P.ξ / P.b) * ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ)
    ⟪DirichletH1.gradientL (domV1 P K Ut), ((U t).psi : L2ZeroPi)⟫_ℝ
    ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s), S⟫_ℝ
    ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) + (1 / P.c) • domWxx P K Ut, (U t).v⟫_ℝ
    ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ
  dsimp only [ux, pv, pg, S] at hθφ halg
  linear_combination -2 * P.β * hθφ + halg

/-- Two-sided derivative of `functionalF3` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalF3
    (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0)
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivAt (fun τ ↦ functionalF3 P K (U τ))
      (-‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        (P.ξ - P.b ^ 2 / P.μ) * ‖H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        P.α * ‖H1ZeroMean.gradientL (U t).phi‖ ^ 2 + 2 * P.J * ‖(U t).psi‖ ^ 2 -
        (P.ρ * P.ξ / P.b) * ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ -
        (P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) *
          ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s),
            Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
              (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi⟫_ℝ +
        P.β * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ -
        (P.ρ * P.β / gammaG P K) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ) t :=
  (hasDerivWithinAt_functionalF3 P K hγ hχ hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

end CombinedMultiplierDerivatives

end Papers.arxiv_2307_04697

end
