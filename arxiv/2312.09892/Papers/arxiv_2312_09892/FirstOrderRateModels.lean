module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.BasicLocalModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed

/-!
# First-Order Rate-Type Models and Green--Naghdi Type II Heat Conductors

Formalization of Sections 4 and 4.1 of Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal
models of heat conduction in continuum thermodynamics* (`arXiv:2312.09892v1`), verified under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_09892.rate_local_clausius_duhem_substitution`,
  `Papers.arxiv_2312_09892.rate_local_coleman_noll_iff`,
  `Papers.arxiv_2312_09892.rate_local_psi_independent`,
  `Papers.arxiv_2312_09892.rate_local_decoupled_split`: Section 4 rate-type Coleman--Noll
  reduction (`\eqref{eq:psi_first_ord}`--`\eqref{eq:ineETqq}`).
* `Papers.arxiv_2312_09892.gnII_thermal_displacement_rate`,
  `Papers.arxiv_2312_09892.greenNaghdiConductivity`,
  `Papers.arxiv_2312_09892.gnII_representation_and_compact_law`,
  `Papers.arxiv_2312_09892.gnII_conductivity_not_symm_or_posSemidef`,
  `Papers.arxiv_2312_09892.gnII_power_law_example`,
  `Papers.arxiv_2312_09892.gnII_inverse_consistency_pos_iff`,
  `Papers.arxiv_2312_09892.gnII_inverse_consistency_neg_iff`,
  `Papers.arxiv_2312_09892.gnII_quadratic_free_energy_consistency`,
  `Papers.arxiv_2312_09892.counterexample_gnII_quadratic_free_energy_pos_sign`,
  `Papers.arxiv_2312_09892.gnII_isotropic_power_free_energy_consistency_iff`,
  `Papers.arxiv_2312_09892.counterexample_gnII_isotropic_power_missing_factor_n`: Section 4.1
  Green--Naghdi type II constitutive theory, power-law conductivity, inverse consistency, repairs,
  and genuine-carrier counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 4 (`main.tex:601-646`): `\eqref{eq:psi_first_ord}`, `\eqref{eq:ine0}`,
    `\eqref{eq:ineETq}`, `\eqref{eq:ineETqq}`.
  * Section 4.1 (`main.tex:649-726`): `\eqref{GNII_original}`, `\eqref{Nondissipative_cond}`,
    `\eqref{Hypoelastic_mat2}`, `\eqref{K_R0}`, `\eqref{Hypo_mat_2}`, `\eqref{Hypo_mat_hat}`,
    `\eqref{Hypoel_cond0}`.

## Formalization notes

* Section 4.1 (`main.tex:700-725`): `\eqref{Hypo_mat_hat}` writes $\dot{\mathbf{q}}_{\mathrm{R}} =
  +\hat{\mathbf{K}}_{\mathrm{R}} \nabla_{\mathrm{R}} \theta$ (opposite to `\eqref{Hypo_mat_2}`
  $\dot{\mathbf{q}}_{\mathrm{R}} = -\mathbf{K}_{\mathrm{R}} \nabla_{\mathrm{R}} \theta$), whereas
  the displayed conductivity substitution (`main.tex:713`) and quadratic/isotropic free energies
  (`main.tex:718, 723-725`) correspond to the $-\hat{\mathbf{K}}_{\mathrm{R}}$ sign convention;
  in addition, `main.tex:725` omits the chain-rule factor $1/n$ coming from
  $\partial_{\mathbf{q}_{\mathrm{R}}} |\mathbf{q}_{\mathrm{R}}|^n =
  n |\mathbf{q}_{\mathrm{R}}|^{n-2} \mathbf{q}_{\mathrm{R}}$. Both sign conventions, the repaired
  formulas, and genuine-carrier counterexamples are proved below.
-/

public section

namespace Papers.arxiv_2312_09892

open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 4: Rate-Type Local Models (`main.tex:601-646`) -/

/-- Chain-rule substitution of $\psi(\theta, \mathbf{E}, \mathbf{T}_{\mathrm{RR}},
\mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}} \theta, \dot{\mathbf{E}})$ along a smooth rate-type
process into the local material Clausius--Duhem equation. -/
theorem rate_local_clausius_duhem_substitution
    {ψ : ℝ → Mat3 → Mat3 → Vec3 → Vec3 → Mat3 → ℝ}
    {θ : Vec3 → ℝ → ℝ} {E TRR Edot : ℝ → Mat3} {qR : ℝ → Vec3}
    {ρR η σ : ℝ} {X : Vec3} {t : ℝ}
    (hθ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t))
    (hE_deriv : HasDerivAt E (Edot t) t)
    (hTRR_diff : DifferentiableAt ℝ TRR t)
    (hqR_diff : DifferentiableAt ℝ qR t)
    (hEdot_diff : DifferentiableAt ℝ Edot t)
    (hψ_diff : DifferentiableAt ℝ
      (fun p : ℝ × Mat3 × Mat3 × Vec3 × Vec3 × Mat3 ↦
        ψ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (θ X t, E t, TRR t, qR t, gradScalar3 (fun Y ↦ θ Y t) X, Edot t))
    (hCD : -ρR * (deriv (fun s ↦
        ψ (θ X s) (E s) (TRR s) (qR s) (gradScalar3 (fun Y ↦ θ Y s) X) (Edot s)) t +
        η * deriv (fun s ↦ θ X s) t) +
      frobeniusInner (TRR t) (Edot t) -
      (θ X t)⁻¹ * ⟪qR t, gradScalar3 (fun Y ↦ θ Y t) X⟫_ℝ = ρR * θ X t * σ) :
    let θ₀ := θ X t
    let E₀ := E t
    let TRR₀ := TRR t
    let qR₀ := qR t
    let g₀ := gradScalar3 (fun Y ↦ θ Y t) X
    let Edot₀ := Edot t
    let θ_dot := deriv (fun s ↦ θ X s) t
    let TRR_dot := deriv TRR t
    let qR_dot := deriv qR t
    let g_dot := gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X
    let Eddot := deriv Edot t
    ρR * (deriv (fun τ ↦ ψ τ E₀ TRR₀ qR₀ g₀ Edot₀) θ₀ + η) * θ_dot +
      frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ₀ E' TRR₀ qR₀ g₀ Edot₀) E₀ - TRR₀) Edot₀ +
      ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ₀ E₀ T' qR₀ g₀ Edot₀) TRR₀) TRR_dot +
      ρR * ⟪gradScalar3 (fun q' ↦ ψ θ₀ E₀ TRR₀ q' g₀ Edot₀) qR₀, qR_dot⟫_ℝ +
      ρR * ⟪gradScalar3 (fun g' ↦ ψ θ₀ E₀ TRR₀ qR₀ g' Edot₀) g₀, g_dot⟫_ℝ +
      ρR * frobeniusInner (gradMat3 (fun Ed' ↦ ψ θ₀ E₀ TRR₀ qR₀ g₀ Ed') Edot₀) Eddot +
      θ₀⁻¹ * ⟪qR₀, g₀⟫_ℝ = -ρR * θ₀ * σ := by
  intro θ₀ E₀ TRR₀ qR₀ g₀ Edot₀ θ_dot TRR_dot qR_dot g_dot Eddot
  have hθ_t : DifferentiableAt ℝ (fun s ↦ θ X s) t :=
    (hθ_C2.differentiableAt (by simp)).comp t
      ((differentiableAt_const X).prodMk differentiableAt_id)
  have hg_deriv : HasDerivAt (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) g_dot t :=
    deriv_gradScalar3_comm hθ_C2
  have hg_diff : DifferentiableAt ℝ (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t :=
    hg_deriv.differentiableAt
  have hE_diff : DifferentiableAt ℝ E t := hE_deriv.differentiableAt
  let d45 := hg_diff.prodMk hEdot_diff
  let d345 := hqR_diff.prodMk d45
  let d2345 := hTRR_diff.prodMk d345
  let d12345 := hE_diff.prodMk d2345
  rcases deriv_comp_prod2 (F := fun τ (p : Mat3 × Mat3 × Vec3 × Vec3 × Mat3) ↦
    ψ τ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hψ_diff hθ_t d12345 with ⟨hr1, hd1⟩
  rcases deriv_comp_prod2 (F := fun E' (p : Mat3 × Vec3 × Vec3 × Mat3) ↦
    ψ θ₀ E' p.1 p.2.1 p.2.2.1 p.2.2.2) hr1 hE_diff d2345 with ⟨hr2, hd2⟩
  rcases deriv_comp_prod2 (F := fun T' (p : Vec3 × Vec3 × Mat3) ↦
    ψ θ₀ E₀ T' p.1 p.2.1 p.2.2) hr2 hTRR_diff d345 with ⟨hr3, hd3⟩
  rcases deriv_comp_prod2 (F := fun q' (p : Vec3 × Mat3) ↦
    ψ θ₀ E₀ TRR₀ q' p.1 p.2) hr3 hqR_diff d45 with ⟨hr4, hd4⟩
  rcases deriv_comp_prod2 (F := fun g' Ed' ↦
    ψ θ₀ E₀ TRR₀ qR₀ g' Ed') hr4 hg_diff hEdot_diff with ⟨hr5, hd5⟩
  have hd6 : deriv (fun s ↦ ψ θ₀ E₀ TRR₀ qR₀ g₀ (Edot s)) t =
      fderiv ℝ (fun Ed' ↦ ψ θ₀ E₀ TRR₀ qR₀ g₀ Ed') Edot₀ Eddot :=
    (HasFDerivAt.comp_hasDerivAt t hr5.hasFDerivAt hEdot_diff.hasDerivAt).deriv
  have hd_total :
      deriv (fun s ↦ ψ (θ X s) (E s) (TRR s) (qR s) (gradScalar3 (fun Y ↦ θ Y s) X) (Edot s)) t =
        deriv (fun τ ↦ ψ τ E₀ TRR₀ qR₀ g₀ Edot₀) θ₀ * θ_dot +
          frobeniusInner (gradMat3 (fun E' ↦ ψ θ₀ E' TRR₀ qR₀ g₀ Edot₀) E₀) Edot₀ +
          frobeniusInner (gradMat3 (fun T' ↦ ψ θ₀ E₀ T' qR₀ g₀ Edot₀) TRR₀) TRR_dot +
          ⟪gradScalar3 (fun q' ↦ ψ θ₀ E₀ TRR₀ q' g₀ Edot₀) qR₀, qR_dot⟫_ℝ +
          ⟪gradScalar3 (fun g' ↦ ψ θ₀ E₀ TRR₀ qR₀ g' Edot₀) g₀, g_dot⟫_ℝ +
          frobeniusInner (gradMat3 (fun Ed' ↦ ψ θ₀ E₀ TRR₀ qR₀ g₀ Ed') Edot₀) Eddot := by
    dsimp only [θ₀, E₀, TRR₀, qR₀, g₀, Edot₀, θ_dot, TRR_dot, qR_dot, Eddot]
      at hd1 hd2 hd3 hd4 hd5 hd6 ⊢
    rw [hd1, hd2, hd3, hd4, hd5, hd6, fderiv_real_scalar_apply, hE_deriv.deriv, hg_deriv.deriv]
    simp only [frobeniusInner_gradMat3_left, inner_gradScalar3_left, add_assoc]
    rfl
  rw [hd_total] at hCD
  rw [frobeniusInner_sub_left, frobeniusInner_smul_left]
  dsimp only [θ₀, θ_dot] at hCD ⊢
  linarith [hCD]

/-- Coleman--Noll characterization for first-order rate-type local models on
$\Xi_{\mathrm{R}} = (\theta, \mathbf{E}, \mathbf{T}_{\mathrm{RR}}, \mathbf{q}_{\mathrm{R}},
\nabla_{\mathrm{R}} \theta, \dot{\mathbf{E}})$. -/
theorem rate_local_coleman_noll_iff
    {ψ : ℝ → Mat3 → Mat3 → Vec3 → Vec3 → Mat3 → ℝ}
    {ρR θ η σ : ℝ} {E TRR Edot TRR_dot : Mat3} {qR g qR_dot : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hσ : 0 ≤ σ) :
    (∀ (θ_dot : ℝ) (Eddot : Mat3) (g_dot : Vec3),
      ρR * (deriv (fun τ ↦ ψ τ E TRR qR g Edot) θ + η) * θ_dot +
        frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' TRR qR g Edot) E - TRR) Edot +
        ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ E T' qR g Edot) TRR) TRR_dot +
        ρR * ⟪gradScalar3 (fun q' ↦ ψ θ E TRR q' g Edot) qR, qR_dot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g' ↦ ψ θ E TRR qR g' Edot) g, g_dot⟫_ℝ +
        ρR * frobeniusInner (gradMat3 (fun Ed' ↦ ψ θ E TRR qR g Ed') Edot) Eddot +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ) ↔
      gradScalar3 (fun g' ↦ ψ θ E TRR qR g' Edot) g = 0 ∧
        gradMat3 (fun Ed' ↦ ψ θ E TRR qR g Ed') Edot = 0 ∧
        η = -deriv (fun τ ↦ ψ τ E TRR qR g Edot) θ ∧
        frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' TRR qR g Edot) E - TRR) Edot +
          ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ E T' qR g Edot) TRR) TRR_dot +
          ρR * ⟪gradScalar3 (fun q' ↦ ψ θ E TRR q' g Edot) qR, qR_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ ∧
        -ρR * θ * σ ≤ 0 := by
  have hneg : -ρR * θ * σ ≤ 0 := by
    have hp : 0 ≤ ρR * θ * σ := mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hσ
    linarith
  let const_lhs :=
    frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' TRR qR g Edot) E - TRR) Edot +
      ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ E T' qR g Edot) TRR) TRR_dot +
      ρR * ⟪gradScalar3 (fun q' ↦ ψ θ E TRR q' g Edot) qR, qR_dot⟫_ℝ +
      θ⁻¹ * ⟪qR, g⟫_ℝ
  have hlin := linear_rates_zero_iff (ρR := ρR)
    (c_θ := deriv (fun τ ↦ ψ τ E TRR qR g Edot) θ + η)
    (const_lhs := const_lhs)
    (rhs := -ρR * θ * σ)
    (u_g := gradScalar3 (fun g' ↦ ψ θ E TRR qR g' Edot) g)
    (M_E := gradMat3 (fun Ed' ↦ ψ θ E TRR qR g Ed') Edot) hρR
  constructor
  · intro hall
    have hall' : ∀ (θ_dot : ℝ) (Eddot : Mat3) (g_dot : Vec3),
        ρR * (deriv (fun τ ↦ ψ τ E TRR qR g Edot) θ + η) * θ_dot + const_lhs +
          ρR * ⟪gradScalar3 (fun g' ↦ ψ θ E TRR qR g' Edot) g, g_dot⟫_ℝ +
          ρR * frobeniusInner (gradMat3 (fun Ed' ↦ ψ θ E TRR qR g Ed') Edot) Eddot =
        -ρR * θ * σ := by
      intro θ_dot Eddot g_dot
      dsimp only [const_lhs]
      linarith [hall θ_dot Eddot g_dot]
    rcases hlin.mp hall' with ⟨hg0, hE0, hc0, hred⟩
    exact ⟨hg0, hE0, by linarith, hred, hneg⟩
  · rintro ⟨hg0, hE0, hη, hred, _⟩ θ_dot Eddot g_dot
    have hc0 : deriv (fun τ ↦ ψ τ E TRR qR g Edot) θ + η = 0 := by linarith
    have h := hlin.mpr ⟨hg0, hE0, hc0, hred⟩ θ_dot Eddot g_dot
    dsimp only [const_lhs] at h
    linarith

/-- State-variable reduction $\psi = \psi(\theta, \mathbf{E}, \mathbf{T}_{\mathrm{RR}},
\mathbf{q}_{\mathrm{R}})$ on $\Sigma_{\mathrm{R}}$ when $\partial_{\nabla_{\mathrm{R}} \theta}
\psi = \mathbf{0}$ and $\partial_{\dot{\mathbf{E}}} \psi = \mathbf{0}$ everywhere. -/
theorem rate_local_psi_independent
    {ψ : ℝ → Mat3 → Mat3 → Vec3 → Vec3 → Mat3 → ℝ}
    {θ : ℝ} {E TRR : Mat3} {qR : Vec3}
    (hg_diff : ∀ Edot : Mat3, Differentiable ℝ (fun g ↦ ψ θ E TRR qR g Edot))
    (hEdot_diff : ∀ g : Vec3, Differentiable ℝ (fun Edot ↦ ψ θ E TRR qR g Edot))
    (hg_zero : ∀ (g : Vec3) (Edot : Mat3), gradScalar3 (fun g' ↦ ψ θ E TRR qR g' Edot) g = 0)
    (hEdot_zero : ∀ (g : Vec3) (Edot : Mat3), gradMat3 (fun Ed' ↦ ψ θ E TRR qR g Ed') Edot = 0)
    (g₁ g₂ : Vec3) (Edot₁ Edot₂ : Mat3) :
    ψ θ E TRR qR g₁ Edot₁ = ψ θ E TRR qR g₂ Edot₂ :=
  basic_local_psi_independent (ψ := fun τ E' g' Ed' ↦ ψ τ E' TRR qR g' Ed')
    hg_diff hEdot_diff hg_zero hEdot_zero g₁ g₂ Edot₁ Edot₂

/-- Decoupled mechanical and thermal rate inequalities and additive entropy-production split
$\sigma = \sigma^{\mathrm{ET}} + \sigma^q$ for rate-type local models when $(\dot{\mathbf{E}},
\dot{\mathbf{T}}_{\mathrm{RR}})$ and $(\dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}} \theta)$
vary independently. -/
theorem rate_local_decoupled_split
    {ψ : ℝ → Mat3 → Mat3 → Vec3 → ℝ}
    {σ : Mat3 → Mat3 → Vec3 → Vec3 → ℝ}
    {ρR θ : ℝ} {E TRR : Mat3} {qR : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ)
    (hσ_nonneg : ∀ Edot TRR_dot qR_dot g, 0 ≤ σ Edot TRR_dot qR_dot g)
    (hine0 : ∀ (Edot TRR_dot : Mat3) (qR_dot g : Vec3),
      frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' TRR qR) E - TRR) Edot +
        ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ E T' qR) TRR) TRR_dot +
        ρR * ⟪gradScalar3 (fun q' ↦ ψ θ E TRR q') qR, qR_dot⟫_ℝ +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ Edot TRR_dot qR_dot g) :
    let σET := fun Edot TRR_dot ↦ σ Edot TRR_dot 0 0
    let σq := fun qR_dot g ↦ σ 0 0 qR_dot g
    (∀ Edot TRR_dot, 0 ≤ σET Edot TRR_dot ∧
      frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' TRR qR) E - TRR) Edot +
        ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ E T' qR) TRR) TRR_dot =
          -ρR * θ * σET Edot TRR_dot ∧
      -ρR * θ * σET Edot TRR_dot ≤ 0) ∧
    (∀ qR_dot g, 0 ≤ σq qR_dot g ∧
      ρR * ⟪gradScalar3 (fun q' ↦ ψ θ E TRR q') qR, qR_dot⟫_ℝ +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σq qR_dot g ∧
      -ρR * θ * σq qR_dot g ≤ 0) ∧
    (∀ Edot TRR_dot qR_dot g,
      σ Edot TRR_dot qR_dot g = σET Edot TRR_dot + σq qR_dot g) := by
  intro σET σq
  have hρθ : ρR * θ ≠ 0 := mul_ne_zero (ne_of_gt hρR) (ne_of_gt hθ)
  have hmech : ∀ Edot TRR_dot,
      frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' TRR qR) E - TRR) Edot +
        ρR * frobeniusInner (gradMat3 (fun T' ↦ ψ θ E T' qR) TRR) TRR_dot =
          -ρR * θ * σET Edot TRR_dot := by
    intro Edot TRR_dot
    simpa [σET] using hine0 Edot TRR_dot 0 0
  have htherm : ∀ qR_dot g,
      ρR * ⟪gradScalar3 (fun q' ↦ ψ θ E TRR q') qR, qR_dot⟫_ℝ +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σq qR_dot g := by
    intro qR_dot g
    simpa [σq] using hine0 0 0 qR_dot g
  refine ⟨fun Edot TRR_dot ↦ ?_, fun qR_dot g ↦ ?_, fun Edot TRR_dot qR_dot g ↦ ?_⟩
  · have hnn := hσ_nonneg Edot TRR_dot 0 0
    have hp : 0 ≤ ρR * θ * σET Edot TRR_dot :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hnn
    exact ⟨hnn, hmech Edot TRR_dot, by linarith⟩
  · have hnn := hσ_nonneg 0 0 qR_dot g
    have hp : 0 ≤ ρR * θ * σq qR_dot g :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hnn
    exact ⟨hnn, htherm qR_dot g, by linarith⟩
  · have hfull := hine0 Edot TRR_dot qR_dot g
    have hm := hmech Edot TRR_dot
    have ht := htherm qR_dot g
    have hmul : ρR * θ * σ Edot TRR_dot qR_dot g =
        ρR * θ * (σET Edot TRR_dot + σq qR_dot g) := by linarith
    exact mul_left_cancel₀ hρθ hmul

/-! ### Section 4.1: Green--Naghdi Type II Heat Conductors (`main.tex:649-726`) -/

/-- Time differentiation of the original Green--Naghdi type II law
$\mathbf{q}_{\mathrm{R}} = -\boldsymbol{\xi} \nabla_{\mathrm{R}} \alpha$ with thermal displacement
$\dot{\alpha} = \theta$ yields the rate equation $\dot{\mathbf{q}}_{\mathrm{R}} =
-\boldsymbol{\xi} \nabla_{\mathrm{R}} \theta$. -/
theorem gnII_thermal_displacement_rate
    {α θ : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3} {ξ : Mat3} {X : Vec3} {t : ℝ}
    (hα_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ α p.1 p.2) (X, t))
    (hα_dot : ∀ Y, deriv (fun s ↦ α Y s) t = θ Y t)
    (hqR : ∀ s, qR X s = -matAct ξ (gradScalar3 (fun Y ↦ α Y s) X)) :
    deriv (fun s ↦ qR X s) t = -matAct ξ (gradScalar3 (fun Y ↦ θ Y t) X) := by
  have hg := deriv_gradScalar3_comm hα_C2
  let L : Vec3 →L[ℝ] Vec3 := -LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ξ)
  have hcomp : HasDerivAt (L ∘ fun s ↦ gradScalar3 (fun Y ↦ α Y s) X)
      (L (gradScalar3 (fun Y ↦ deriv (fun s ↦ α Y s) t) X)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hg
  have hfn : (fun s ↦ qR X s) = L ∘ fun s ↦ gradScalar3 (fun Y ↦ α Y s) X := by
    ext s i; simp [hqR s, L, matAct_def]
  have hθ_eq : (fun Y ↦ deriv (fun s ↦ α Y s) t) = fun Y ↦ θ Y t := funext hα_dot
  rw [hfn, hcomp.deriv, hθ_eq]
  ext i; simp [L, matAct_def]

/-- Nondissipative characterization ($\sigma^q = 0$) of the thermal rate inequality. -/
theorem gnII_nondissipative_iff
    {ρR θ σq : ℝ} {p qR qR_dot gradθ : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ)
    (hine : ρR * ⟪p, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq) :
    σq = 0 ↔ ρR * ⟪p, qR_dot⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ := by
  have hρθ : ρR * θ ≠ 0 := mul_ne_zero (ne_of_gt hρR) (ne_of_gt hθ)
  constructor
  · rintro rfl; linarith
  · intro h
    have h0 : ρR * θ * σq = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hρθ

/-- Green--Naghdi type II conductivity tensor family
$\mathbf{K}_{\mathrm{R}}(\theta, \mathbf{q}_{\mathrm{R}})$ parameterized by an arbitrary
second-order tensor $\mathbf{J}_{\mathrm{R}}$. -/
noncomputable def greenNaghdiConductivity (ρR θ : ℝ) (qR p : Vec3) (JR : Mat3) : Mat3 :=
  (ρR * θ * ‖p‖)⁻¹ • vecOuter (‖p‖⁻¹ • p) qR -
    (1 - vecOuter (‖p‖⁻¹ • p) (‖p‖⁻¹ • p)) * JR

lemma greenNaghdiConductivity_def (ρR θ : ℝ) (qR p : Vec3) (JR : Mat3) :
    greenNaghdiConductivity ρR θ qR p JR =
      (ρR * θ * ‖p‖)⁻¹ • vecOuter (‖p‖⁻¹ • p) qR -
        (1 - vecOuter (‖p‖⁻¹ • p) (‖p‖⁻¹ • p)) * JR := by rfl

/-- Equivalence of the two conductivity tensor expressions in Section 4.1. -/
theorem greenNaghdiConductivity_eq_alt
    {ρR θ : ℝ} {qR p : Vec3} (JR : Mat3) (hρR : ρR ≠ 0) (hp : p ≠ 0) :
    greenNaghdiConductivity ρR θ qR p JR =
      -JR + (ρR * ‖p‖ ^ 2)⁻¹ • vecOuter p (θ⁻¹ • qR + ρR • matAct JRᵀ p) := by
  have hnorm_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [greenNaghdiConductivity_def, sub_mul, one_mul, vecOuter_mul_right]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    vecOuter_apply, PiLp.smul_apply, PiLp.add_apply, matAct_smul_right, smul_eq_mul]
  field_simp [hρR, hnorm_ne]
  ring

/-- Representation formula and compact rate law $\dot{\mathbf{q}}_{\mathrm{R}} =
-\mathbf{K}_{\mathrm{R}} \nabla_{\mathrm{R}} \theta$ for nondissipative Green--Naghdi type II heat
conductors, satisfied for every second-order tensor $\mathbf{J}_{\mathrm{R}}$. -/
theorem gnII_representation_and_compact_law
    {ρR θ : ℝ} {qR p gradθ : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hp : p ≠ 0) :
    let N := ‖p‖⁻¹ • p
    (∀ qR_dot : Vec3,
      (ρR * ⟪p, qR_dot⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ ↔
        ∃ G : Vec3,
          qR_dot = -(⟪qR, gradθ⟫_ℝ / (ρR * θ * ‖p‖ ^ 2)) • p +
            matAct (1 - vecOuter N N) G)) ∧
    (∀ JR : Mat3,
      -(⟪qR, gradθ⟫_ℝ / (ρR * θ * ‖p‖ ^ 2)) • p +
          matAct (1 - vecOuter N N) (matAct JR gradθ) =
        -matAct (greenNaghdiConductivity ρR θ qR p JR) gradθ ∧
      ρR * ⟪p, -matAct (greenNaghdiConductivity ρR θ qR p JR) gradθ⟫_ℝ =
        -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) := by
  intro N
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hnorm_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  let g := -(⟪qR, gradθ⟫_ℝ / (ρR * θ * ‖p‖))
  have hscalar : g • N = -(⟪qR, gradθ⟫_ℝ / (ρR * θ * ‖p‖ ^ 2)) • p := by
    dsimp only [g, N]; rw [smul_smul]
    congr 1; field_simp [hρne, hθne, hnorm_ne]
  have hproj_iff : ∀ qR_dot : Vec3,
      ρR * ⟪p, qR_dot⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ ↔ ⟪qR_dot, N⟫_ℝ = g := by
    intro qR_dot
    dsimp only [N, g]
    rw [real_inner_smul_right, real_inner_comm qR_dot p]
    constructor
    · intro h
      have hm := congrArg (fun z ↦ (ρR * ‖p‖)⁻¹ * z) h
      field_simp [hρne, hθne, hnorm_ne] at hm ⊢
      linarith
    · intro h
      have hm := congrArg (fun z ↦ ρR * ‖p‖ * z) h
      field_simp [hρne, hθne, hnorm_ne] at hm ⊢
      linarith
  refine ⟨fun qR_dot ↦ ?_, fun JR ↦ ?_⟩
  · rw [hproj_iff qR_dot]
    have hrep := (representation_lemma_vec3 (A := p) (Z := qR_dot) (g := g) hp).1
    rw [hrep]
    exact exists_congr fun G ↦ by rw [hscalar]
  · have hcompact : -(⟪qR, gradθ⟫_ℝ / (ρR * θ * ‖p‖ ^ 2)) • p +
        matAct (1 - vecOuter N N) (matAct JR gradθ) =
        -matAct (greenNaghdiConductivity ρR θ qR p JR) gradθ := by
      simp only [← hscalar, greenNaghdiConductivity_def, matAct_sub_left, matAct_smul_left,
        matAct_one, matAct_vecOuter, matAct_mul]
      dsimp only [g, N]
      rw [real_inner_smul_left]
      ext i
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hρne, hθne, hnorm_ne]
      ring
    refine ⟨hcompact, ?_⟩
    rw [← hcompact, hproj_iff, ← hscalar]
    exact (representation_lemma_vec3 (A := p) (Z := qR) (g := g) hp).2.1 (matAct JR gradθ)

/-- Genuine-carrier witness showing that $\mathbf{K}_{\mathrm{R}}$ need be neither symmetric nor
positive semidefinite even when $\rho_{\mathrm{R}} > 0$, $\theta > 0$, $\mathbf{q}_{\mathrm{R}}
\neq \mathbf{0}$, and $\partial_{\mathbf{q}_{\mathrm{R}}} \psi \neq \mathbf{0}$. -/
theorem gnII_conductivity_not_symm_or_posSemidef :
    let e₀ : Vec3 := EuclideanSpace.single 0 1
    let e₁ : Vec3 := EuclideanSpace.single 1 1
    let e₂ : Vec3 := EuclideanSpace.single 2 1
    (e₀ ≠ 0) ∧
      ¬ (greenNaghdiConductivity 1 1 e₀ e₀ (vecOuter e₁ e₂)).IsSymm ∧
      ¬ (greenNaghdiConductivity 1 1 e₀ e₀ 1).PosSemidef := by
  intro e₀ e₁ e₂
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Vec3 ↦ v 0) h
    simp [e₀] at h0
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨he₀, ?_, ?_⟩
  · intro hsymm
    have h12 := congrArg (fun M : Mat3 ↦ M 1 2) hsymm.eq
    simp [greenNaghdiConductivity_def, hnorm_e₀, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.one_apply, e₀, e₁, e₂] at h12
  · intro hpsd
    have h := (posSemidef_iff_inner_matAct.mp hpsd).2 e₁
    have hcalc : ⟪e₁, matAct (greenNaghdiConductivity 1 1 e₀ e₀ 1) e₁⟫_ℝ = -1 := by
      simp [greenNaghdiConductivity_def, hnorm_e₀, matAct_sub_left, matAct_vecOuter,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e₀, e₁]
    linarith

/-- Isotropic power-law Green--Naghdi type II example $\psi(\theta, \mathbf{q}_{\mathrm{R}}) =
\tilde{\psi}(\theta, \|\mathbf{q}_{\mathrm{R}}\|^n)$ ($n \ge 2$): explicit flux gradient, general
conductivity formula, and isotropic reduction under the canonical choice of
$\mathbf{J}_{\mathrm{R}}$. -/
theorem gnII_power_law_example
    {ψ_tilde : ℝ → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {ρR θ : ℝ} {qR gradθ : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hqR : qR ≠ 0)
    (hψ_diff : DifferentiableAt ℝ (ψ_tilde θ) (‖qR‖ ^ n))
    (hdψ_ne : deriv (ψ_tilde θ) (‖qR‖ ^ n) ≠ 0) :
    let dψ_ξ := deriv (ψ_tilde θ) (‖qR‖ ^ n)
    let p := gradScalar3 (fun q ↦ ψ_tilde θ (‖q‖ ^ n)) qR
    let JR_iso : Mat3 := -(((n : ℝ) * θ * ρR * dψ_ξ * ‖qR‖ ^ (n - 2))⁻¹ • (1 : Mat3))
    p = ((n : ℝ) * dψ_ξ * ‖qR‖ ^ (n - 2)) • qR ∧
      p ≠ 0 ∧
      (∀ JR : Mat3,
        greenNaghdiConductivity ρR θ qR p JR =
          -JR + (ρR * dψ_ξ * (n : ℝ) * ‖qR‖ ^ n)⁻¹ •
            vecOuter qR
              (θ⁻¹ • qR + ((n : ℝ) * ρR * dψ_ξ * ‖qR‖ ^ (n - 2)) • matAct JRᵀ qR)) ∧
      greenNaghdiConductivity ρR θ qR p JR_iso = -JR_iso ∧
      greenNaghdiConductivity ρR θ qR p JR_iso =
        ((n : ℝ) * θ * ρR * dψ_ξ * ‖qR‖ ^ (n - 2))⁻¹ • (1 : Mat3) ∧
      -matAct (greenNaghdiConductivity ρR θ qR p JR_iso) gradθ =
        -(((n : ℝ) * θ * ρR * dψ_ξ * ‖qR‖ ^ (n - 2))⁻¹ • gradθ) := by
  intro dψ_ξ p JR_iso
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdψ_ne' : dψ_ξ ≠ 0 := hdψ_ne
  have hnorm_pos : 0 < ‖qR‖ := norm_pos_iff.mpr hqR
  have hnorm_ne : ‖qR‖ ≠ 0 := ne_of_gt hnorm_pos
  have hp_eq : p = ((n : ℝ) * dψ_ξ * ‖qR‖ ^ (n - 2)) • qR := by
    have hg := gradScalar3_comp_norm_pow hn hqR 0 1 hψ_diff
    have hfn : (fun q : Vec3 ↦ ψ_tilde θ (‖q‖ ^ n)) =
        fun q : Vec3 ↦ 0 + 1 * ψ_tilde θ (‖q‖ ^ n) := by ext q; ring
    dsimp only [p, dψ_ξ]
    rw [hfn, hg, one_mul]
  let c : ℝ := (n : ℝ) * dψ_ξ * ‖qR‖ ^ (n - 2)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn_ne hdψ_ne) (pow_ne_zero (n - 2) hnorm_ne)
  have hp_ne : p ≠ 0 := by
    rw [hp_eq]
    exact smul_ne_zero hc_ne hqR
  have hKR : ∀ JR : Mat3,
      greenNaghdiConductivity ρR θ qR p JR =
        -JR + (ρR * dψ_ξ * (n : ℝ) * ‖qR‖ ^ n)⁻¹ •
          vecOuter qR
            (θ⁻¹ • qR + ((n : ℝ) * ρR * dψ_ξ * ‖qR‖ ^ (n - 2)) • matAct JRᵀ qR) := by
    intro JR
    rw [greenNaghdiConductivity_eq_alt JR hρne hp_ne, hp_eq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hpow_n : ‖qR‖ ^ (n - 2) * ‖qR‖ ^ 2 = ‖qR‖ ^ n := by
      rw [← pow_add]; congr 1; omega
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, vecOuter_apply,
      PiLp.add_apply, PiLp.smul_apply, matAct_smul_right, smul_eq_mul]
    have hden : ρR * (c ^ 2 * ‖qR‖ ^ 2) = c * (ρR * dψ_ξ * (n : ℝ) * ‖qR‖ ^ n) := by
      calc ρR * (c ^ 2 * ‖qR‖ ^ 2)
          = c * (ρR * ((n : ℝ) * dψ_ξ * (‖qR‖ ^ (n - 2) * ‖qR‖ ^ 2))) := by
            dsimp only [c]; ring
        _ = c * (ρR * dψ_ξ * (n : ℝ) * ‖qR‖ ^ n) := by rw [hpow_n]; ring
    change -JR i j + (ρR * (c ^ 2 * ‖qR‖ ^ 2))⁻¹ *
        ((c * qR i) * (θ⁻¹ * qR j + ρR * (c * matAct JRᵀ qR j))) =
      -JR i j + (ρR * dψ_ξ * (n : ℝ) * ‖qR‖ ^ n)⁻¹ *
        (qR i * (θ⁻¹ * qR j + (n : ℝ) * ρR * dψ_ξ * ‖qR‖ ^ (n - 2) * matAct JRᵀ qR j))
    rw [hden]
    have hprod_ne : ρR * dψ_ξ * (n : ℝ) * ‖qR‖ ^ n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hρne hdψ_ne) hn_ne) (pow_ne_zero n hnorm_ne)
    have h1 : (n : ℝ) * ρR * dψ_ξ * ‖qR‖ ^ (n - 2) = ρR * c := by dsimp only [c]; ring
    rw [h1]
    field_simp [hc_ne, hprod_ne]
  have hJR_iso : greenNaghdiConductivity ρR θ qR p JR_iso = -JR_iso := by
    rw [hKR JR_iso]
    have hvec0 : θ⁻¹ • qR + ((n : ℝ) * ρR * dψ_ξ * ‖qR‖ ^ (n - 2)) • matAct JR_isoᵀ qR = 0 := by
      dsimp only [JR_iso]
      rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_one]
      ext i
      simp only [matAct_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      simp
      field_simp [hn_ne, hθne, hρne, hdψ_ne', hnorm_ne]
      ring
    rw [hvec0]
    ext i j
    simp [vecOuter_apply]
  have hneg_JR : -JR_iso = ((n : ℝ) * θ * ρR * dψ_ξ * ‖qR‖ ^ (n - 2))⁻¹ • (1 : Mat3) :=
    neg_neg _
  refine ⟨hp_eq, hp_ne, hKR, hJR_iso, hJR_iso.trans hneg_JR, ?_⟩
  rw [hJR_iso, hneg_JR, matAct_smul_left, matAct_one]

/-- Inverse thermodynamic consistency for the literal positive-sign rate law
$\dot{\mathbf{q}}_{\mathrm{R}} = +\hat{\mathbf{K}}_{\mathrm{R}} \nabla_{\mathrm{R}} \theta$:
nondissipativity holds for all $\nabla_{\mathrm{R}} \theta$ if and only if
$\mathbf{q}_{\mathrm{R}} = -\rho_{\mathrm{R}} \theta \hat{\mathbf{K}}_{\mathrm{R}}^T
\partial_{\mathbf{q}_{\mathrm{R}}} \psi$, under which $-\mathbf{K}_{\mathrm{R}}$ matches the
displayed substitution formula and $-\mathbf{K}_{\mathrm{R}} = \hat{\mathbf{K}}_{\mathrm{R}}$ at
$\mathbf{J}_{\mathrm{R}} = \hat{\mathbf{K}}_{\mathrm{R}}$. -/
theorem gnII_inverse_consistency_pos_iff
    {ρR θ : ℝ} {qR p : Vec3} {Khat : Mat3} (hρR : 0 < ρR) (hθ : 0 < θ) :
    ((∀ gradθ : Vec3,
        ρR * ⟪p, matAct Khat gradθ⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) ↔
      qR = -(ρR * θ) • matAct Khatᵀ p) ∧
    (p ≠ 0 → qR = -(ρR * θ) • matAct Khatᵀ p →
      (∀ JR : Mat3,
        -greenNaghdiConductivity ρR θ qR p JR =
          JR + (‖p‖ ^ 2)⁻¹ • vecOuter p (matAct (Khatᵀ - JRᵀ) p)) ∧
      -greenNaghdiConductivity ρR θ qR p Khat = Khat) := by
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  refine ⟨?_, fun hp hqR ↦ ?_⟩
  · constructor
    · intro hall
      refine eq_of_forall_real_inner_eq fun gradθ ↦ ?_
      have h := hall gradθ
      rw [real_inner_comm (matAct Khat gradθ) p, inner_matAct_left Khat gradθ p,
        real_inner_comm (matAct Khatᵀ p) gradθ] at h
      have hm := congrArg (fun z ↦ -θ * z) h
      rw [real_inner_smul_left, neg_mul]
      field_simp [hθne] at hm
      linarith
    · intro hqR gradθ
      rw [hqR, real_inner_smul_left, real_inner_comm (matAct Khat gradθ) p,
        inner_matAct_left Khat gradθ p, real_inner_comm (matAct Khatᵀ p) gradθ]
      field_simp [hθne]
  · have hnorm_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hsub : ∀ JR : Mat3,
        -greenNaghdiConductivity ρR θ qR p JR =
          JR + (‖p‖ ^ 2)⁻¹ • vecOuter p (matAct (Khatᵀ - JRᵀ) p) := by
      intro JR
      rw [greenNaghdiConductivity_eq_alt JR hρne hp, hqR]
      ext i j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, vecOuter_apply,
        PiLp.add_apply, PiLp.smul_apply, matAct_sub_left, PiLp.sub_apply, smul_eq_mul]
      field_simp [hρne, hθne, hnorm_ne]
      ring
    refine ⟨hsub, ?_⟩
    rw [hsub Khat, sub_self, matAct_zero_left]
    ext i j; simp [vecOuter_apply]

/-- Inverse thermodynamic consistency for the standard negative-sign Green--Naghdi type II rate law
$\dot{\mathbf{q}}_{\mathrm{R}} = -\hat{\mathbf{K}}_{\mathrm{R}} \nabla_{\mathrm{R}} \theta$:
nondissipativity holds for all $\nabla_{\mathrm{R}} \theta$ if and only if
$\mathbf{q}_{\mathrm{R}} = +\rho_{\mathrm{R}} \theta \hat{\mathbf{K}}_{\mathrm{R}}^T
\partial_{\mathbf{q}_{\mathrm{R}}} \psi$, under which $\mathbf{K}_{\mathrm{R}} =
\hat{\mathbf{K}}_{\mathrm{R}}$ at $\mathbf{J}_{\mathrm{R}} = -\hat{\mathbf{K}}_{\mathrm{R}}$. -/
theorem gnII_inverse_consistency_neg_iff
    {ρR θ : ℝ} {qR p : Vec3} {Khat : Mat3} (hρR : 0 < ρR) (hθ : 0 < θ) :
    ((∀ gradθ : Vec3,
        ρR * ⟪p, -matAct Khat gradθ⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) ↔
      qR = (ρR * θ) • matAct Khatᵀ p) ∧
    (p ≠ 0 → qR = (ρR * θ) • matAct Khatᵀ p →
      greenNaghdiConductivity ρR θ qR p (-Khat) = Khat) := by
  have hpos := gnII_inverse_consistency_pos_iff (ρR := ρR) (θ := θ) (qR := qR) (p := p)
    (Khat := -Khat) hρR hθ
  have hact : ∀ gradθ, matAct (-Khat) gradθ = -matAct Khat gradθ := fun gradθ ↦ by
    have : (-Khat : Mat3) = (-1 : ℝ) • Khat := by simp
    rw [this, matAct_smul_left, neg_one_smul]
  have htr : -(ρR * θ) • matAct (-Khat)ᵀ p = (ρR * θ) • matAct Khatᵀ p := by
    have : (-Khat : Mat3)ᵀ = (-1 : ℝ) • Khatᵀ := by ext i j; simp
    rw [this, matAct_smul_left, smul_smul]; ring_nf
  refine ⟨?_, fun hp hqR ↦ ?_⟩
  · simpa only [hact, htr] using hpos.1
  · have hqR' : qR = -(ρR * θ) • matAct (-Khat)ᵀ p := hqR.trans htr.symm
    have h2 := (hpos.2 hp hqR').2
    exact neg_inj.mp (by simpa [neg_neg] using h2)

/-- Repaired quadratic free-energy consistency for constant $\hat{\mathbf{K}}_{\mathrm{R}} \in
\mathrm{Sym}^*$: the positive quadratic free energy
$\rho_{\mathrm{R}} \psi_+ = \rho_{\mathrm{R}} \psi_0(\theta) + \frac{1}{2\theta}
\mathbf{q}_{\mathrm{R}} \cdot \hat{\mathbf{K}}_{\mathrm{R}}^{-1} \mathbf{q}_{\mathrm{R}}$ is
consistent with $\dot{\mathbf{q}}_{\mathrm{R}} = -\hat{\mathbf{K}}_{\mathrm{R}}
\nabla_{\mathrm{R}} \theta$, whereas $\dot{\mathbf{q}}_{\mathrm{R}} =
+\hat{\mathbf{K}}_{\mathrm{R}} \nabla_{\mathrm{R}} \theta$ requires the minus sign
$\rho_{\mathrm{R}} \psi_- = \rho_{\mathrm{R}} \psi_0(\theta) - \frac{1}{2\theta}
\mathbf{q}_{\mathrm{R}} \cdot \hat{\mathbf{K}}_{\mathrm{R}}^{-1} \mathbf{q}_{\mathrm{R}}$. -/
theorem gnII_quadratic_free_energy_consistency
    {Khat : Mat3} (hK : IsSymmNonSingular Khat)
    {ψ₀ : ℝ → ℝ} {ρR θ : ℝ} (hρR : 0 < ρR) (hθ : 0 < θ) (qR : Vec3) :
    let ψ_pos := fun q : Vec3 ↦ ψ₀ θ + (2 * ρR * θ)⁻¹ * ⟪q, matAct Khat⁻¹ q⟫_ℝ
    let ψ_neg := fun q : Vec3 ↦ ψ₀ θ - (2 * ρR * θ)⁻¹ * ⟪q, matAct Khat⁻¹ q⟫_ℝ
    (qR = (ρR * θ) • matAct Khatᵀ (gradScalar3 ψ_pos qR) ∧
      ∀ gradθ : Vec3,
        ρR * ⟪gradScalar3 ψ_pos qR, -matAct Khat gradθ⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) ∧
    (qR = -(ρR * θ) • matAct Khatᵀ (gradScalar3 ψ_neg qR) ∧
      ∀ gradθ : Vec3,
        ρR * ⟪gradScalar3 ψ_neg qR, matAct Khat gradθ⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) := by
  intro ψ_pos ψ_neg
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hgrad_pos : gradScalar3 ψ_pos qR = (ρR * θ)⁻¹ • matAct Khat⁻¹ qR := by
    have hq := gradScalar3_quadratic_symm hK.inv.isSymm (ψ₀ θ) (2 * ρR * θ)⁻¹ qR
    dsimp only [ψ_pos]
    rw [hq]; congr 1; field_simp [hρne, hθne]
  have hgrad_neg : gradScalar3 ψ_neg qR = -((ρR * θ)⁻¹ • matAct Khat⁻¹ qR) := by
    have hfn : ψ_neg = fun q : Vec3 ↦ ψ₀ θ + (-(2 * ρR * θ)⁻¹) * ⟪q, matAct Khat⁻¹ q⟫_ℝ := by
      ext q; dsimp only [ψ_neg]; ring
    rw [hfn, gradScalar3_quadratic_symm hK.inv.isSymm (ψ₀ θ) (-(2 * ρR * θ)⁻¹) qR, ← neg_smul]
    congr 1; field_simp [hρne, hθne]
  have hcancel : (ρR * θ) • matAct Khatᵀ ((ρR * θ)⁻¹ • matAct Khat⁻¹ qR) = qR := by
    rw [hK.isSymm.eq, matAct_smul_right, ← matAct_mul, hK.mul_inv_cancel, matAct_one,
      smul_smul, mul_inv_cancel₀ (mul_ne_zero hρne hθne), one_smul]
  have h1 : qR = (ρR * θ) • matAct Khatᵀ (gradScalar3 ψ_pos qR) := by
    rw [hgrad_pos, hcancel]
  have h2 : qR = -(ρR * θ) • matAct Khatᵀ (gradScalar3 ψ_neg qR) := by
    rw [hgrad_neg, matAct_neg_right, smul_neg, neg_smul, neg_neg, hcancel]
  exact ⟨⟨h1, (gnII_inverse_consistency_neg_iff hρR hθ).1.mpr h1⟩,
    ⟨h2, (gnII_inverse_consistency_pos_iff hρR hθ).1.mpr h2⟩⟩

/-- Genuine-carrier counterexample showing that the positive quadratic free energy in Section 4.1
violates both $\mathbf{q}_{\mathrm{R}} = -\rho_{\mathrm{R}} \theta \hat{\mathbf{K}}_{\mathrm{R}}^T
\partial_{\mathbf{q}_{\mathrm{R}}} \psi$ and nondissipativity when paired with the positive-sign
rate law $\dot{\mathbf{q}}_{\mathrm{R}} = +\hat{\mathbf{K}}_{\mathrm{R}} \nabla_{\mathrm{R}}
\theta$. -/
theorem counterexample_gnII_quadratic_free_energy_pos_sign :
    let Khat : Mat3 := 1
    let ρR : ℝ := 1
    let θ : ℝ := 1
    let qR : Vec3 := EuclideanSpace.single 0 1
    let gradθ : Vec3 := EuclideanSpace.single 0 1
    let ψ := fun q : Vec3 ↦ (2 * ρR * θ)⁻¹ * ⟪q, matAct Khat⁻¹ q⟫_ℝ
    IsSymmNonSingular Khat ∧
      0 < ρR ∧ 0 < θ ∧ qR ≠ 0 ∧
      qR ≠ -(ρR * θ) • matAct Khatᵀ (gradScalar3 ψ qR) ∧
      ρR * ⟪gradScalar3 ψ qR, matAct Khat gradθ⟫_ℝ ≠ -θ⁻¹ * ⟪qR, gradθ⟫_ℝ := by
  intro Khat ρR θ qR gradθ ψ
  have hK : IsSymmNonSingular Khat := by
    rw [isSymmNonSingular_iff]
    exact ⟨Matrix.isSymm_one, by simp [Khat]⟩
  have hqR : qR ≠ 0 := by
    intro h; have h0 := congrArg (fun v : Vec3 ↦ v 0) h; simp [qR] at h0
  have hgrad : gradScalar3 ψ qR = qR := by
    have hfn : ψ = fun q : Vec3 ↦ 0 + (2 : ℝ)⁻¹ * ⟪q, matAct 1 q⟫_ℝ := by
      ext q; simp [ψ, Khat, ρR, θ]
    rw [hfn, gradScalar3_quadratic_symm Matrix.isSymm_one 0 (2 : ℝ)⁻¹ qR]
    norm_num [matAct_one]
  refine ⟨hK, by norm_num, by norm_num, hqR, ?_, ?_⟩
  · intro heq
    rw [hgrad] at heq
    have h0 := congrArg (fun v : Vec3 ↦ v 0) heq
    simp [Khat, ρR, θ, qR] at h0
    norm_num at h0
  · rw [hgrad]
    simp [Khat, ρR, θ, qR, gradθ]
    norm_num

/-- Sharp repaired characterization for the isotropic power-law free energy
$\rho_{\mathrm{R}} \psi = \rho_{\mathrm{R}} \psi_0(\theta) + \theta^{-1} g(\theta,
\|\mathbf{q}_{\mathrm{R}}\|^n)$ ($n \ge 2$) with $\hat{\mathbf{K}}_{\mathrm{R}} =
f(\theta, \|\mathbf{q}_{\mathrm{R}}\|) \mathbf{1}$, including the chain-rule factor $1/n$ under
both sign conventions. -/
theorem gnII_isotropic_power_free_energy_consistency_iff
    {n : ℕ} (hn : 2 ≤ n)
    {ψ₀ : ℝ → ℝ} {g f : ℝ → ℝ → ℝ}
    {ρR θ : ℝ} {qR : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hqR : qR ≠ 0)
    (hf_ne : f θ ‖qR‖ ≠ 0)
    (hg_diff : DifferentiableAt ℝ (g θ) (‖qR‖ ^ n)) :
    let Khat : Mat3 := f θ ‖qR‖ • (1 : Mat3)
    let ψ := fun q : Vec3 ↦ ψ₀ θ + (ρR * θ)⁻¹ * g θ (‖q‖ ^ n)
    let p := gradScalar3 ψ qR
    ((∀ gradθ : Vec3, ρR * ⟪p, -matAct Khat gradθ⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) ↔
      deriv (g θ) (‖qR‖ ^ n) = ((n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2))⁻¹) ∧
    ((∀ gradθ : Vec3, ρR * ⟪p, matAct Khat gradθ⟫_ℝ = -θ⁻¹ * ⟪qR, gradθ⟫_ℝ) ↔
      deriv (g θ) (‖qR‖ ^ n) = -((n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2))⁻¹) := by
  intro Khat ψ p
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_ne : ‖qR‖ ≠ 0 := norm_ne_zero_iff.mpr hqR
  have hden_ne : (n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn_ne hf_ne) (pow_ne_zero (n - 2) hnorm_ne)
  have hp_eq : p = ((ρR * θ)⁻¹ * (n : ℝ) * deriv (g θ) (‖qR‖ ^ n) * ‖qR‖ ^ (n - 2)) • qR :=
    gradScalar3_comp_norm_pow hn hqR (ψ₀ θ) (ρR * θ)⁻¹ hg_diff
  have hKact : (ρR * θ) • matAct Khatᵀ p =
      ((n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2) * deriv (g θ) (‖qR‖ ^ n)) • qR := by
    dsimp only [Khat]
    rw [Matrix.transpose_smul, Matrix.transpose_one, hp_eq, matAct_smul_left, matAct_one,
      smul_smul, smul_smul]
    congr 1
    field_simp [hρne, hθne]
  have hsmul_eq_iff : ∀ c : ℝ, qR = c • qR ↔ c = 1 := fun c ↦ by
    constructor
    · intro h
      have h0 : (1 - c) • qR = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      rcases smul_eq_zero.mp h0 with h1 | h2
      · linarith
      · exact False.elim (hqR h2)
    · rintro rfl; rw [one_smul]
  refine ⟨?_, ?_⟩
  · rw [(gnII_inverse_consistency_neg_iff hρR hθ).1, hKact, hsmul_eq_iff]
    constructor
    · intro h
      exact mul_left_cancel₀ hden_ne (h.trans (mul_inv_cancel₀ hden_ne).symm)
    · intro h; rw [h, mul_inv_cancel₀ hden_ne]
  · rw [(gnII_inverse_consistency_pos_iff hρR hθ).1, neg_smul, hKact, ← neg_smul, hsmul_eq_iff]
    constructor
    · intro h
      have h' : (n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2) * deriv (g θ) (‖qR‖ ^ n) =
          (n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2) * (-((n : ℝ) * f θ ‖qR‖ * ‖qR‖ ^ (n - 2))⁻¹) := by
        rw [mul_neg, mul_inv_cancel₀ hden_ne]; linarith
      exact mul_left_cancel₀ hden_ne h'
    · intro h; rw [h, mul_neg, mul_inv_cancel₀ hden_ne, neg_neg]

/-- Genuine-carrier counterexample showing that for every $n \ge 2$ (including $n = 2$ and
$n = 3$), omitting the factor $1/n$ in $\partial_\xi g = (f(\theta, \|\mathbf{q}_{\mathrm{R}}\|)
\|\mathbf{q}_{\mathrm{R}}\|^{n-2})^{-1}$ violates nondissipativity under both the negative-sign
and positive-sign rate laws. -/
theorem counterexample_gnII_isotropic_power_missing_factor_n {n : ℕ} (hn : 2 ≤ n) :
    let ρR : ℝ := 1
    let θ : ℝ := 1
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ → ℝ := fun _ ξ ↦ ξ
    let qR : Vec3 := EuclideanSpace.single 0 1
    let gradθ : Vec3 := EuclideanSpace.single 0 1
    let Khat : Mat3 := f θ ‖qR‖ • (1 : Mat3)
    let ψ := fun q : Vec3 ↦ (ρR * θ)⁻¹ * g θ (‖q‖ ^ n)
    0 < ρR ∧ 0 < θ ∧ qR ≠ 0 ∧ f θ ‖qR‖ ≠ 0 ∧
      deriv (g θ) (‖qR‖ ^ n) = (f θ ‖qR‖ * ‖qR‖ ^ (n - 2))⁻¹ ∧
      ρR * ⟪gradScalar3 ψ qR, -matAct Khat gradθ⟫_ℝ ≠ -θ⁻¹ * ⟪qR, gradθ⟫_ℝ ∧
      ρR * ⟪gradScalar3 ψ qR, matAct Khat gradθ⟫_ℝ ≠ -θ⁻¹ * ⟪qR, gradθ⟫_ℝ := by
  intro ρR θ f g qR gradθ Khat ψ
  have hqR : qR ≠ 0 := by
    intro h; have h0 := congrArg (fun v : Vec3 ↦ v 0) h; simp [qR] at h0
  have hnorm : ‖qR‖ = 1 := by simp [qR]
  have hd_g : deriv (g θ) (‖qR‖ ^ n) = 1 := by simp [g]
  have hp : gradScalar3 ψ qR = (n : ℝ) • qR := by
    have hfn : ψ = fun q : Vec3 ↦ 0 + 1 * g θ (‖q‖ ^ n) := by ext q; simp [ψ, ρR, θ]
    have hg := gradScalar3_comp_norm_pow (g := g θ) hn hqR 0 1 differentiableAt_id
    rw [hfn, hg, hd_g, hnorm, one_pow, one_mul, mul_one, mul_one]
  have hqq : ⟪qR, gradθ⟫_ℝ = 1 := by simp [qR, gradθ]
  have hK : matAct Khat gradθ = gradθ := by simp [Khat, f, matAct_one]
  have hn_gt : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by norm_num, by norm_num, hqR, by norm_num [f], ?_, ?_, ?_⟩
  · rw [hd_g, hnorm]; simp [f]
  · rw [hp, hK, inner_neg_right, real_inner_smul_left, hqq]
    simp only [ρR, θ, inv_one, neg_one_mul, one_mul]
    linarith
  · rw [hp, hK, real_inner_smul_left, hqq]
    simp only [ρR, θ, inv_one, neg_one_mul, one_mul]
    linarith

end Papers.arxiv_2312_09892
