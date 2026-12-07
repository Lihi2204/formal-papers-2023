module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yayu Guo, Mejdi Azaïez, and Chuanju Xu,
"An efficient numerical method for the anisotropic phase field dendritic crystal growth model",
arXiv:2310.10506 (v1), https://arxiv.org/abs/2310.10506.
Original paper copyright (c) 2023 Yayu Guo, Mejdi Azaïez, and Chuanju Xu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10506.SpectralScheme

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Full Coupled Step-1/Step-2 Semi-Discrete and Spectral Schemes (`arxiv-2310-10506`)

This module assembles the complete coupled Step 1 + Step 2 semi-discrete BDF-$k$ + relaxed SAV
scheme `(3.1a)`–`(3.5)` and the fully discrete Fourier-spectral scheme
`(3.13)`–`(3.18)` from Sections 3.1–3.2 of Yayu Guo, Mejdi Azaïez, and Chuanju Xu,
*"An efficient numerical method for the anisotropic phase field dendritic crystal growth model"*
(`arXiv:2310.10506v1`), complementing the Remark 3.2(3) Step-1-independent stability results in
`SpectralScheme.lean`:

* **Coupled semi-discrete scheme (`(3.1a)`–`(3.5)`, Theorem 3.1)**:
  `semiDiscretePhaseEq`, `semiDiscreteHeatEq`, `IsSemiDiscreteScheme`, and the full-scheme
  stability theorems `semiDiscrete_scheme_energy_dissipation_and_stability_of_sq_lower`,
  `semiDiscrete_scheme_energy_dissipation_and_stability_2d`,
  `semiDiscrete_scheme_energy_dissipation_and_stability_fourfold_2d`, and
  `semiDiscrete_scheme_energy_dissipation_and_stability_fourfold_3d`.
* **Exact Fourier-spectral Step 1 RHS and coupled scheme (`(3.13)`–`(3.18)`,
  Theorem 3.2)**: `fourierModeCoeff` (the `\{\cdot\}_k` Fourier projection on `(0, 2π)^d`,
  bridged to `PeriodicBox.boxFourierCoeff` with automatic Hermitian preservation and projection
  idempotence `fourierModeCoeff_realFourierTruncSum`), `spectralPhaseStep1Rhs`,
  `spectralHeatStep1Rhs`, `spectralPhase_step1_pde_of_modal`, `spectralHeat_step1_pde_of_modal`,
  `IsFullDiscreteSpectralScheme`, and `fullDiscrete_scheme_energy_dissipation_and_stability_2d`,
  `fullDiscrete_scheme_energy_dissipation_and_stability_fourfold_2d`, and
  `fullDiscrete_scheme_energy_dissipation_and_stability_fourfold_3d`.
* **Non-vacuity witnesses**: `exists_nonvacuous_full_semiDiscrete_scheme` and
  `exists_nonvacuous_full_spectral_scheme`, witnessing joint satisfiability of all coupled Step 1
  and Step 2 equations with `1 < q 0`.
-/

public section

namespace Papers.arxiv_2310_10506

open InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Full coupled semi-discrete scheme (`(3.1a)`–`(3.5)`) -/

/-- Step 1 phase-field semi-discrete PDE `(3.1a)` (`v11.tex:352–353`):
`τ ((α_k φ̄^{n+1} - A_k(φ^n)) / δt) - S₁ Δ φ̄^{n+1} + (S₂ / ε²) φ̄^{n+1} =
-δE₁/δφ (B_k(φ^n)) - 4 λ ε F(B_k(φ^n)) B_k(u^n)` on `Ω`. -/
@[expose]
def semiDiscretePhaseEq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δt τ ε lam S₁ S₂ : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φbar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (n : ℕ), ∀ x ∈ Ω,
    τ * ((bdfAlpha k * φbar n x - bdfA k φ n x) / δt) -
        S₁ * Δ (φbar n) x + S₂ / ε ^ 2 * φbar n x =
      -varDerivE1 m H ε S₁ S₂ (bdfB k φ n) x -
        4 * lam * ε * doubleWell ε (bdfB k φ n x) * bdfB k u n x

/-- Step 1 temperature semi-discrete PDE `(3.1b)` (`v11.tex:354`):
`(α_k ū^{n+1} - A_k(u^n)) / δt - D Δ ū^{n+1} =
4 ε² K F(B_k(φ^n)) ((α_k φ̄^{n+1} - A_k(φ^n)) / δt)` on `Ω`. -/
@[expose]
def semiDiscreteHeatEq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (δt ε K D : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φbar ubar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (n : ℕ), ∀ x ∈ Ω,
    (bdfAlpha k * ubar n x - bdfA k u n x) / δt - D * Δ (ubar n) x =
      4 * ε ^ 2 * K * doubleWell ε (bdfB k φ n x) *
        ((bdfAlpha k * φbar n x - bdfA k φ n x) / δt)

/-- Complete coupled BDF-$k$ + relaxed SAV semi-discrete scheme `(3.1a)`–`(3.5)`
(`v11.tex:351–392`), assembling Step 1 PDEs `(3.1a)`–`(3.1b)`, scalar predictor
`(3.1c)`, SAV scaling updates `(3.2)`–`(3.3)`, and convex relaxation
`(3.4)`–`(3.5)`. Here `φ, u : ℤ → ...` store initialization history at `n < 0` and
iterates at `n ≥ 0`, while `φbar n, ubar n, qbar n` represent `φ̄^{n+1}, ū^{n+1}, q̄^{n+1}`. -/
@[expose]
def IsSemiDiscreteScheme {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δt τ ε lam K D S₁ S₂ : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φbar ubar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (q qbar ζ : ℕ → ℝ) : Prop :=
  q 0 = freeEnergy Ω m ε lam K (φ 0) (u 0) ∧
    semiDiscretePhaseEq Ω m H k δt τ ε lam S₁ S₂ φ u φbar ∧
    semiDiscreteHeatEq Ω k δt ε K D φ u φbar ubar ∧
    (∀ n,
      (qbar n - q n) / δt =
        -(qbar n / freeEnergy Ω m ε lam K (φbar n) (ubar n)) *
          dissipationH Ω m H τ ε lam K D (φbar n) (ubar n)) ∧
    (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      φ ((n + 1 : ℕ) : ℤ) x =
        savEta k (savXi (qbar n) (freeEnergy Ω m ε lam K (φbar n) (ubar n))) * φbar n x) ∧
    (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      u ((n + 1 : ℕ) : ℤ) x =
        savEta k (savXi (qbar n) (freeEnergy Ω m ε lam K (φbar n) (ubar n))) * ubar n x) ∧
    (∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy Ω m ε lam K (φ ((n + 1 : ℕ) : ℤ)) (u ((n + 1 : ℕ) : ℤ)))) ∧
    (∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy Ω m ε lam K (φbar n) (ubar n)) *
          dissipationH Ω m H τ ε lam K D (φbar n) (ubar n))

/-- **Theorem 3.1 (full coupled scheme, general coercive anisotropy)**: any
trajectory satisfying `IsSemiDiscreteScheme` (`(3.1a)`–`(3.5)`) with `(m g)² ≥ cₘ > 0`
satisfies `qⁿ⁺¹ ≤ qⁿ`, `0 < q̄ⁿ⁺¹ ≤ qⁿ ≤ q⁰`, and uniform bounds on `‖∇φⁿ‖₀²` and `‖uⁿ‖₀²`
for all `n : ℕ`. -/
theorem semiDiscrete_scheme_energy_dissipation_and_stability_of_sq_lower {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {δt τ ε lam K D S₁ S₂ cₘ : ℝ}
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    (hcm_pos : 0 < cₘ) (hcm : ∀ g : EuclideanSpace ℝ (Fin d), cₘ ≤ (m g) ^ 2)
    {φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ} {φbar ubar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q qbar ζ : ℕ → ℝ}
    (hint_st0 : IntegrableOn
      (fun x ↦ surfaceDensity m (∇ (φ 0) x) + lam / (2 * ε * K) * (u 0 x) ^ 2) Ω)
    (hint_dw0 : IntegrableOn (fun x ↦ doubleWell ε (φ 0 x)) Ω)
    (hint_grad0 : IntegrableOn (fun x ↦ ‖∇ (φ 0) x‖ ^ 2) Ω)
    (hint_u0 : IntegrableOn (fun x ↦ (u 0 x) ^ 2) Ω)
    (hint_st_bar : ∀ n, IntegrableOn
      (fun x ↦ surfaceDensity m (∇ (φbar n) x) + lam / (2 * ε * K) * (ubar n x) ^ 2) Ω)
    (hint_dw_bar : ∀ n, IntegrableOn (fun x ↦ doubleWell ε (φbar n x)) Ω)
    (hint_grad_bar : ∀ n, IntegrableOn (fun x ↦ ‖∇ (φbar n) x‖ ^ 2) Ω)
    (hint_u_bar : ∀ n, IntegrableOn (fun x ↦ (ubar n x) ^ 2) Ω)
    (hscheme : IsSemiDiscreteScheme Ω m H k δt τ ε lam K D S₁ S₂ φ u φbar ubar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, 1 / 2 * cₘ * gradL2NormSq Ω (φ (n : ℤ)) +
        lam / (2 * ε * K) * l2NormSq Ω (u (n : ℤ)) ≤ savStabilityBound k (q 0)) ∧
      (∀ n : ℕ, gradL2NormSq Ω (φ (n : ℤ)) ≤ 2 * savStabilityBound k (q 0) / cₘ) ∧
      (∀ n : ℕ, l2NormSq Ω (u (n : ℤ)) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  rcases hscheme with ⟨hq0, _, _, hpred_q, hupd_phi, hupd_u, hζ, hrel_q, hstab_q⟩
  exact semiDiscrete_energy_dissipation_and_stability_of_sq_lower
    (φ := fun n : ℕ ↦ φ (n : ℤ)) (u := fun n : ℕ ↦ u (n : ℤ)) (k := k)
    hδt hτ hε hlam hK hD hcm_pos hcm hq0
    hint_st0 hint_dw0 hint_grad0 hint_u0 hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar
    hpred_q
    (fun n x ↦ by simpa [Int.natCast_add] using hupd_phi n x)
    (fun n x ↦ by simpa [Int.natCast_add] using hupd_u n x)
    hζ
    (fun n ↦ by simpa [Int.natCast_add] using hrel_q n)
    hstab_q

/-- **Theorem 3.1 (full coupled scheme, 2D `β`-fold anisotropy)**: for
`0 ≤ σ < 1` and `m = anisotropy2D σ β`, any trajectory satisfying `IsSemiDiscreteScheme`
(`(3.1a)`–`(3.5)`) satisfies `qⁿ⁺¹ ≤ qⁿ` and uniform bounds
`‖∇φⁿ‖₀² ≤ 2 C / (1 - σ)²` and `‖uⁿ‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ`. -/
theorem semiDiscrete_scheme_energy_dissipation_and_stability_2d
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {β k : ℕ} {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ u : ℤ → EuclideanSpace ℝ (Fin 2) → ℝ} {φbar ubar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {q qbar ζ : ℕ → ℝ}
    (hint_st0 : IntegrableOn
      (fun x ↦ surfaceDensity (anisotropy2D σ β) (∇ (φ 0) x) +
        lam / (2 * ε * K) * (u 0 x) ^ 2) Ω)
    (hint_dw0 : IntegrableOn (fun x ↦ doubleWell ε (φ 0 x)) Ω)
    (hint_grad0 : IntegrableOn (fun x ↦ ‖∇ (φ 0) x‖ ^ 2) Ω)
    (hint_u0 : IntegrableOn (fun x ↦ (u 0 x) ^ 2) Ω)
    (hint_st_bar : ∀ n, IntegrableOn
      (fun x ↦ surfaceDensity (anisotropy2D σ β) (∇ (φbar n) x) +
        lam / (2 * ε * K) * (ubar n x) ^ 2) Ω)
    (hint_dw_bar : ∀ n, IntegrableOn (fun x ↦ doubleWell ε (φbar n x)) Ω)
    (hint_grad_bar : ∀ n, IntegrableOn (fun x ↦ ‖∇ (φbar n) x‖ ^ 2) Ω)
    (hint_u_bar : ∀ n, IntegrableOn (fun x ↦ (ubar n x) ^ 2) Ω)
    (hscheme : IsSemiDiscreteScheme Ω (anisotropy2D σ β) H k δt τ ε lam K D S₁ S₂
      φ u φbar ubar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, gradL2NormSq Ω (φ (n : ℤ)) ≤ 2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n : ℕ, l2NormSq Ω (u (n : ℤ)) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    semiDiscrete_scheme_energy_dissipation_and_stability_of_sq_lower
      (cₘ := (1 - σ) ^ 2) hδt hτ hε hlam hK hD (sq_pos_of_pos (sub_pos.mpr hσ1))
      (one_sub_sq_le_anisotropy2D_sq hσ0 hσ1 β) hint_st0 hint_dw0 hint_grad0 hint_u0
      hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar hscheme
  exact ⟨h1, h2, h4, h5⟩

/-- **Theorem 3.1 (full coupled scheme, 2D fourfold anisotropy)**: for `0 ≤ σ < 1`
and `m = anisotropyFourfold (d := 2) σ`, any trajectory satisfying `IsSemiDiscreteScheme`
(`(3.1a)`–`(3.5)`) satisfies `qⁿ⁺¹ ≤ qⁿ` and uniform bounds
`‖∇φⁿ‖₀² ≤ 2 C / (1 - σ)²` and `‖uⁿ‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ`. -/
theorem semiDiscrete_scheme_energy_dissipation_and_stability_fourfold_2d
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {φ u : ℤ → EuclideanSpace ℝ (Fin 2) → ℝ} {φbar ubar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {q qbar ζ : ℕ → ℝ}
    (hint_st0 : IntegrableOn
      (fun x ↦ surfaceDensity (anisotropyFourfold σ) (∇ (φ 0) x) +
        lam / (2 * ε * K) * (u 0 x) ^ 2) Ω)
    (hint_dw0 : IntegrableOn (fun x ↦ doubleWell ε (φ 0 x)) Ω)
    (hint_grad0 : IntegrableOn (fun x ↦ ‖∇ (φ 0) x‖ ^ 2) Ω)
    (hint_u0 : IntegrableOn (fun x ↦ (u 0 x) ^ 2) Ω)
    (hint_st_bar : ∀ n, IntegrableOn
      (fun x ↦ surfaceDensity (anisotropyFourfold σ) (∇ (φbar n) x) +
        lam / (2 * ε * K) * (ubar n x) ^ 2) Ω)
    (hint_dw_bar : ∀ n, IntegrableOn (fun x ↦ doubleWell ε (φbar n x)) Ω)
    (hint_grad_bar : ∀ n, IntegrableOn (fun x ↦ ‖∇ (φbar n) x‖ ^ 2) Ω)
    (hint_u_bar : ∀ n, IntegrableOn (fun x ↦ (ubar n x) ^ 2) Ω)
    (hscheme : IsSemiDiscreteScheme Ω (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
      k δt τ ε lam K D S₁ S₂ φ u φbar ubar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, gradL2NormSq Ω (φ (n : ℤ)) ≤ 2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n : ℕ, l2NormSq Ω (u (n : ℤ)) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    semiDiscrete_scheme_energy_dissipation_and_stability_of_sq_lower
      (cₘ := (1 - σ) ^ 2) hδt hτ hε hlam hK hD (sq_pos_of_pos (sub_pos.mpr hσ1))
      (one_sub_sq_le_anisotropyFourfold_two_sq hσ0 hσ1) hint_st0 hint_dw0 hint_grad0 hint_u0
      hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar hscheme
  exact ⟨h1, h2, h4, h5⟩

/-- **Theorem 3.1 (full coupled scheme, 3D fourfold anisotropy)**: for
`0 ≤ σ < 3 / 5` and `m = anisotropyFourfold (d := 3) σ`, any trajectory satisfying
`IsSemiDiscreteScheme` (`(3.1a)`–`(3.5)`) satisfies `qⁿ⁺¹ ≤ qⁿ` and uniform bounds
`‖∇φⁿ‖₀² ≤ 2 C / (1 - (5 / 3) σ)²` and `‖uⁿ‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ`. -/
theorem semiDiscrete_scheme_energy_dissipation_and_stability_fourfold_3d
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 3 / 5)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {φ u : ℤ → EuclideanSpace ℝ (Fin 3) → ℝ} {φbar ubar : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {q qbar ζ : ℕ → ℝ}
    (hint_st0 : IntegrableOn
      (fun x ↦ surfaceDensity (anisotropyFourfold σ) (∇ (φ 0) x) +
        lam / (2 * ε * K) * (u 0 x) ^ 2) Ω)
    (hint_dw0 : IntegrableOn (fun x ↦ doubleWell ε (φ 0 x)) Ω)
    (hint_grad0 : IntegrableOn (fun x ↦ ‖∇ (φ 0) x‖ ^ 2) Ω)
    (hint_u0 : IntegrableOn (fun x ↦ (u 0 x) ^ 2) Ω)
    (hint_st_bar : ∀ n, IntegrableOn
      (fun x ↦ surfaceDensity (anisotropyFourfold σ) (∇ (φbar n) x) +
        lam / (2 * ε * K) * (ubar n x) ^ 2) Ω)
    (hint_dw_bar : ∀ n, IntegrableOn (fun x ↦ doubleWell ε (φbar n x)) Ω)
    (hint_grad_bar : ∀ n, IntegrableOn (fun x ↦ ‖∇ (φbar n) x‖ ^ 2) Ω)
    (hint_u_bar : ∀ n, IntegrableOn (fun x ↦ (ubar n x) ^ 2) Ω)
    (hscheme : IsSemiDiscreteScheme Ω (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
      k δt τ ε lam K D S₁ S₂ φ u φbar ubar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, gradL2NormSq Ω (φ (n : ℤ)) ≤
        2 * savStabilityBound k (q 0) / (1 - 5 / 3 * σ) ^ 2) ∧
      (∀ n : ℕ, l2NormSq Ω (u (n : ℤ)) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    semiDiscrete_scheme_energy_dissipation_and_stability_of_sq_lower
      (cₘ := (1 - 5 / 3 * σ) ^ 2) hδt hτ hε hlam hK hD
      (sq_pos_of_pos (by linarith))
      (one_sub_five_thirds_mul_sq_le_anisotropyFourfold_three_sq hσ0 hσ1)
      hint_st0 hint_dw0 hint_grad0 hint_u0
      hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar hscheme
  exact ⟨h1, h2, h4, h5⟩

/-! ### Fourier mode projection and exact Step 1 RHS (`(3.13)`–`(3.14)`) -/

/-- The `m`-th Fourier mode coefficient `\{f\}_m = (2π)^{-d} ∫_{(0,2π)^d} f(x) exp(i m · x) dx`
associated with the expansion `∑ c_m exp(-i m · x)` (`(3.12)`, `(3.13)`,
`(3.14)`). -/
@[expose]
noncomputable def fourierModeCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin d → ℤ) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
    ∫ x in periodicCube d, (f x : ℂ) * star (fourierBasis m x)

theorem fourierModeCoeff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : Fin d → ℤ) :
    fourierModeCoeff f m =
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicCube d, (f x : ℂ) * star (fourierBasis m x) := rfl

/-- Any real-valued function `f` has Hermitian conjugate-symmetric Fourier modes
`\{f\}_{-m} = star (\{f\}_m)`. -/
theorem isHermitianModes_fourierModeCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHermitianModes (fourierModeCoeff f) := by
  rw [isHermitianModes_iff]
  intro m
  simp only [fourierModeCoeff, fourierBasis_neg, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  refine setIntegral_congr_fun (measurableSet_periodicCube d) fun x _ ↦ ?_
  simp [map_mul, Complex.conj_ofReal]

/-- Bridge identifying `fourierModeCoeff` of a single weighted Fourier mode with
`PeriodicBox.boxFourierCoeff` on `boxDomain 0 (2π)`. -/
private lemma fourierModeCoeff_single_mode {d : ℕ} (z : ℂ) (k m : Fin d → ℤ) :
    (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ x in periodicCube d, (z * fourierBasis k x) * star (fourierBasis m x) =
      if m = k then z else 0 := by
  let a : Fin d → ℝ := fun _ ↦ 0
  let b : Fin d → ℝ := fun _ ↦ 2 * Real.pi
  have hab : ∀ j, a j < b j := fun _ ↦ by positivity
  have hvol : PeriodicBox.boxVol (fun j ↦ b j - a j) = (2 * Real.pi) ^ d := by
    rw [PeriodicBox.boxVol_eq_prod (fun j ↦ by simp only [a, b, sub_zero]; positivity)]
    simp [a, b]
  have hpre : periodicCube d =
      WithLp.ofLp ⁻¹' PeriodicBox.boxDomain a b := by
    ext x
    simp [mem_periodicCube, PeriodicBox.mem_boxDomain, a, b]
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      volume volume := PiLp.volume_preserving_ofLp (Fin d)
  let hhome : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_ofLp 2 _
      continuous_invFun := PiLp.continuous_toLp 2 _ }
  have hint :
      (∫ x in periodicCube d, (z * fourierBasis k x) * star (fourierBasis m x)) =
        ∫ y in PeriodicBox.boxDomain a b,
          (z * PeriodicBox.boxChar a b (-k) y) *
            starRingEnd ℂ (PeriodicBox.boxChar a b (-m) y) := by
    rw [hpre]
    have hmap := hmp.setIntegral_preimage_emb hhome.measurableEmbedding
      (fun y : Fin d → ℝ ↦
        (z * PeriodicBox.boxChar a b (-k) y) * starRingEnd ℂ (PeriodicBox.boxChar a b (-m) y))
      (PeriodicBox.boxDomain a b)
    simpa [hhome, fourierBasis_eq_periodicBox_boxChar, a, b] using hmap
  have hbox :
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
          ∫ x in periodicCube d, (z * fourierBasis k x) * star (fourierBasis m x) =
        PeriodicBox.boxFourierCoeff a b (fun y ↦ z * PeriodicBox.boxChar a b (-k) y) (-m) := by
    rw [PeriodicBox.boxFourierCoeff_def, hvol, hint]
  rw [hbox]
  have hL2 :
      PeriodicBox.boxFourierCoeff a b (fun y ↦ z * PeriodicBox.boxChar a b (-k) y) (-m) =
        PeriodicBox.boxFourierCoeff a b
          (PeriodicBox.toL2 a b hab (PeriodicBox.single (fun j ↦ b j - a j) 0 (-k) z)) (-m) := by
    simp_rw [PeriodicBox.boxFourierCoeff_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [PeriodicBox.toL2_single a b hab (-k) z] with y hy
    rw [hy]
  rw [hL2, PeriodicBox.boxFourierCoeff_toL2, PeriodicBox.single_coeff]
  by_cases hmk : m = k
  · simp [hmk]
  · have hneg : -m ≠ -k := fun h ↦ hmk (neg_inj.mp h)
    simp [hmk, hneg]

private lemma setIntegral_finset_sum_of_integrableOn {d : ℕ} {ι : Type*}
    {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin d) → ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hf : ∀ k ∈ s, IntegrableOn (f k) Ω) :
    IntegrableOn (fun x ↦ ∑ k ∈ s, f k x) Ω ∧
      (∫ x in Ω, ∑ k ∈ s, f k x) = ∑ k ∈ s, ∫ x in Ω, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨integrableOn_zero, by simp⟩
  | @insert a s ha ih =>
    have ha_int : IntegrableOn (f a) Ω := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    refine ⟨?_, ?_⟩
    · have heq : (fun x ↦ ∑ k ∈ insert a s, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq]
      exact ha_int.add hs_int
    · have heq : (fun x ↦ ∑ k ∈ insert a s, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]

/-- Exact Fourier projection idempotence: for Hermitian coefficients `c`, taking the `m`-th Fourier
mode of `realFourierTruncSum N c` recovers `c m` for `m ∈ fourierModes d N` and `0` otherwise. -/
theorem fourierModeCoeff_realFourierTruncSum {d N : ℕ} {c : (Fin d → ℤ) → ℂ}
    (hc : IsHermitianModes c) (m : Fin d → ℤ) :
    fourierModeCoeff (realFourierTruncSum N c) m =
      if m ∈ fourierModes d N then c m else 0 := by
  rw [fourierModeCoeff]
  have hfn : (fun x ↦ ((realFourierTruncSum N c x : ℝ) : ℂ) * star (fourierBasis m x)) =
      fun x ↦ ∑ k ∈ fourierModes d N, (c k * fourierBasis k x) * star (fourierBasis m x) := by
    ext x
    rw [← fourierTruncSum_eq_ofReal_of_hermitian N hc x, fourierTruncSum_def, Finset.sum_mul]
  have hint :
      ∀ k ∈ fourierModes d N,
        IntegrableOn (fun x ↦ (c k * fourierBasis k x) * star (fourierBasis m x))
          (periodicCube d) := by
    intro k _
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (c k * fourierBasis k x) * star (fourierBasis m x) :=
      (continuous_const.mul (contDiff_fourierBasis k).continuous).mul
        (continuous_star.comp (contDiff_fourierBasis m).continuous)
    exact hcont.continuousOn.integrableOn_of_subset_isCompact
      (isBounded_periodicCube d).isCompact_closure (measurableSet_periodicCube d) subset_closure
      (isBounded_periodicCube d).measure_lt_top.ne
  rw [hfn, (setIntegral_finset_sum_of_integrableOn hint).2, Finset.mul_sum]
  simp_rw [fourierModeCoeff_single_mode]
  simp

/-- Fourier modes of any constant field `fun _ ↦ a`: `a` at `m = 0` and `0` for `m ≠ 0`. -/
theorem fourierModeCoeff_const {d : ℕ} (a : ℝ) (m : Fin d → ℤ) :
    fourierModeCoeff (fun _ ↦ a) m = if m = 0 then (a : ℂ) else 0 := by
  have hc : IsHermitianModes (fun _ : Fin d → ℤ ↦ (a : ℂ)) := by
    rw [isHermitianModes_iff]; intro k; simp
  have hzero : realFourierTruncSum 0 (fun _ : Fin d → ℤ ↦ (a : ℂ)) = fun _ ↦ a := by
    ext x
    have hmodes : fourierModes d 0 = ({0} : Finset (Fin d → ℤ)) := by
      ext k
      simp only [mem_fourierModes, Nat.cast_zero, neg_zero, Finset.mem_singleton]
      constructor
      · intro h; ext j; exact le_antisymm (h j).2 (h j).1
      · rintro rfl j; simp
    simp [realFourierTruncSum_def, fourierTruncSum_def, hmodes, fourierBasis_def]
  have hmem : m ∈ fourierModes d 0 ↔ m = 0 := by
    simp only [mem_fourierModes, Nat.cast_zero, neg_zero]
    constructor
    · intro h; ext j; exact le_antisymm (h j).2 (h j).1
    · rintro rfl j; simp
  simpa [hzero, hmem] using fourierModeCoeff_realFourierTruncSum (d := d) (N := 0) hc m

/-- Physical-space right-hand side inside `\{\cdot\}_k` of the spectral phase-field equation
`(3.13)` (`v11.tex:581–583`):
`(τ / δt) A_k(φ_N^n) - δE₁/δφ (B_k(φ_N^n)) - 4 λ ε F(B_k(φ_N^n)) B_k(u_N^n)`. -/
@[expose]
noncomputable def spectralPhaseStep1Rhs {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δt τ ε lam S₁ S₂ : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  τ / δt * bdfA k φ n x - varDerivE1 m H ε S₁ S₂ (bdfB k φ n) x -
    4 * lam * ε * doubleWell ε (bdfB k φ n x) * bdfB k u n x

/-- Physical-space right-hand side inside `\{\cdot\}_k` of the spectral temperature equation
`(3.14)` (`v11.tex:585–588`):
`(1 / δt) A_k(u_N^n) + 4 ε² K F(B_k(φ_N^n)) ((α_k φ̄_N^{n+1} - A_k(φ_N^n)) / δt)`. -/
@[expose]
noncomputable def spectralHeatStep1Rhs {d : ℕ}
    (k : ℕ) (δt ε K : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ) (φbar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / δt * bdfA k u n x +
    4 * ε ^ 2 * K * doubleWell ε (bdfB k φ n x) *
      ((bdfAlpha k * φbar n x - bdfA k φ n x) / δt)

theorem spectralPhaseStep1Rhs_def {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δt τ ε lam S₁ S₂ : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralPhaseStep1Rhs m H k δt τ ε lam S₁ S₂ φ u n x =
      τ / δt * bdfA k φ n x - varDerivE1 m H ε S₁ S₂ (bdfB k φ n) x -
        4 * lam * ε * doubleWell ε (bdfB k φ n x) * bdfB k u n x := rfl

theorem spectralHeatStep1Rhs_def {d : ℕ}
    (k : ℕ) (δt ε K : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ) (φbar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    spectralHeatStep1Rhs k δt ε K φ u φbar n x =
      1 / δt * bdfA k u n x +
        4 * ε ^ 2 * K * doubleWell ε (bdfB k φ n x) *
          ((bdfAlpha k * φbar n x - bdfA k φ n x) / δt) := rfl

/-- The spectral solver `spectralPhaseCoeff` applied to
`fourierModeCoeff (spectralPhaseStep1Rhs ...)` preserves Hermitian symmetry automatically. -/
theorem isHermitianModes_spectralPhaseCoeff_step1 {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (δt τ ε lam S₁ S₂ : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    IsHermitianModes
      (spectralPhaseCoeff τ k δt ε S₁ S₂
        (fourierModeCoeff (spectralPhaseStep1Rhs m H k δt τ ε lam S₁ S₂ φ u n))) :=
  isHermitianModes_spectralPhaseCoeff τ k δt ε S₁ S₂ (isHermitianModes_fourierModeCoeff _)

/-- The spectral solver `spectralHeatCoeff` applied to `fourierModeCoeff (spectralHeatStep1Rhs ...)`
preserves Hermitian symmetry automatically. -/
theorem isHermitianModes_spectralHeatCoeff_step1 {d : ℕ}
    (k : ℕ) (δt ε K D : ℝ)
    (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ) (φbar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) :
    IsHermitianModes
      (spectralHeatCoeff k δt D
        (fourierModeCoeff (spectralHeatStep1Rhs k δt ε K φ u φbar n))) :=
  isHermitianModes_spectralHeatCoeff k δt D (isHermitianModes_fourierModeCoeff _)

/-- **Exact spatial PDE equivalence for the full Step-1 spectral phase-field equation
`(3.13)`**: if `cPhiBar` solves `(3.13)` mode-by-mode with exact Fourier RHS
`fourierModeCoeff (spectralPhaseStep1Rhs ...)`, then `φ̄_N = realFourierTruncSum N cPhiBar` solves
the projected Helmholtz PDE everywhere. -/
theorem spectralPhase_step1_pde_of_modal {d N k : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ δt ε lam S₁ S₂ : ℝ} {φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    {cPhiBar : (Fin d → ℤ) → ℂ}
    (hmodal : ∀ mode ∈ fourierModes d N,
      (spectralPhaseSymbol τ k δt ε S₁ S₂ mode : ℂ) * cPhiBar mode =
        fourierModeCoeff (spectralPhaseStep1Rhs m H k δt τ ε lam S₁ S₂ φ u n) mode)
    (x : EuclideanSpace ℝ (Fin d)) :
    τ * (bdfAlpha k / δt) * realFourierTruncSum N cPhiBar x -
        S₁ * Δ (realFourierTruncSum N cPhiBar) x +
        S₂ / ε ^ 2 * realFourierTruncSum N cPhiBar x =
      realFourierTruncSum N
        (fourierModeCoeff (spectralPhaseStep1Rhs m H k δt τ ε lam S₁ S₂ φ u n)) x :=
  spectralPhase_pde_of_modal hmodal x

/-- **Exact spatial PDE equivalence for the full Step-1 spectral temperature equation
`(3.14)`**: if `cUBar` solves `(3.14)` mode-by-mode with exact Fourier RHS
`fourierModeCoeff (spectralHeatStep1Rhs ...)`, then `ū_N = realFourierTruncSum N cUBar` solves the
projected temperature Helmholtz PDE everywhere. -/
theorem spectralHeat_step1_pde_of_modal {d N k : ℕ}
    {δt ε K D : ℝ} {φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ}
    {φbar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ} {cUBar : (Fin d → ℤ) → ℂ}
    (hmodal : ∀ mode ∈ fourierModes d N,
      (spectralHeatSymbol k δt D mode : ℂ) * cUBar mode =
        fourierModeCoeff (spectralHeatStep1Rhs k δt ε K φ u φbar n) mode)
    (x : EuclideanSpace ℝ (Fin d)) :
    (bdfAlpha k / δt) * realFourierTruncSum N cUBar x -
        D * Δ (realFourierTruncSum N cUBar) x =
      realFourierTruncSum N
        (fourierModeCoeff (spectralHeatStep1Rhs k δt ε K φ u φbar n)) x :=
  spectralHeat_pde_of_modal hmodal x

/-! ### Complete coupled Fourier-spectral scheme (`(3.13)`–`(3.18)`, Theorem 3.2) -/

/-- Complete coupled Fourier-spectral + BDF-$k$ + relaxed SAV fully discrete scheme
`(3.13)`–`(3.18)` (`v11.tex:580–622`), assembling the modal Helmholtz
systems `(3.13)`–`(3.14)` with exact Fourier-projected Step 1 RHS, the scalar
predictor `(3.15)`, SAV updates `(3.16)`–`(3.17)`, and convex relaxation
`(3.18)`. -/
@[expose]
def IsFullDiscreteSpectralScheme {d : ℕ} (N k : ℕ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δt τ ε lam K D S₁ S₂ : ℝ)
    (cPhi cU : ℤ → (Fin d → ℤ) → ℂ) (cPhiBar cUBar : ℕ → (Fin d → ℤ) → ℂ)
    (q qbar ζ : ℕ → ℝ) : Prop :=
  let φN : ℤ → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦ realFourierTruncSum N (cPhi j)
  let uN : ℤ → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦ realFourierTruncSum N (cU j)
  let φBarN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ realFourierTruncSum N (cPhiBar n)
  let uBarN : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ realFourierTruncSum N (cUBar n)
  q 0 = freeEnergy (periodicCube d) m ε lam K (φN 0) (uN 0) ∧
    (∀ (n : ℕ), ∀ mode ∈ fourierModes d N,
      (spectralPhaseSymbol τ k δt ε S₁ S₂ mode : ℂ) * cPhiBar n mode =
        fourierModeCoeff (spectralPhaseStep1Rhs m H k δt τ ε lam S₁ S₂ φN uN n) mode) ∧
    (∀ (n : ℕ), ∀ mode ∈ fourierModes d N,
      (spectralHeatSymbol k δt D mode : ℂ) * cUBar n mode =
        fourierModeCoeff (spectralHeatStep1Rhs k δt ε K φN uN φBarN n) mode) ∧
    (∀ n,
      (qbar n - q n) / δt =
        -(qbar n / freeEnergy (periodicCube d) m ε lam K (φBarN n) (uBarN n)) *
          dissipationH (periodicCube d) m H τ ε lam K D (φBarN n) (uBarN n)) ∧
    (∀ (n : ℕ) mode,
      cPhi ((n + 1 : ℕ) : ℤ) mode =
        (savEta k (savXi (qbar n)
          (freeEnergy (periodicCube d) m ε lam K (φBarN n) (uBarN n))) : ℂ) *
          cPhiBar n mode) ∧
    (∀ (n : ℕ) mode,
      cU ((n + 1 : ℕ) : ℤ) mode =
        (savEta k (savXi (qbar n)
          (freeEnergy (periodicCube d) m ε lam K (φBarN n) (uBarN n))) : ℂ) *
          cUBar n mode) ∧
    (∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy (periodicCube d) m ε lam K
            (φN ((n + 1 : ℕ) : ℤ)) (uN ((n + 1 : ℕ) : ℤ)))) ∧
    (∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy (periodicCube d) m ε lam K (φBarN n) (uBarN n)) *
          dissipationH (periodicCube d) m H τ ε lam K D (φBarN n) (uBarN n))

private lemma fullDiscrete_scheme_step2_unpack {d N k : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δt τ ε lam K D S₁ S₂ : ℝ}
    {cPhi cU : ℤ → (Fin d → ℤ) → ℂ} {cPhiBar cUBar : ℕ → (Fin d → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hscheme : IsFullDiscreteSpectralScheme N k m H δt τ ε lam K D S₁ S₂
      cPhi cU cPhiBar cUBar q qbar ζ) :
    q 0 = freeEnergy (periodicCube d) m ε lam K
        (realFourierTruncSum N (cPhi (0 : ℕ))) (realFourierTruncSum N (cU (0 : ℕ))) ∧
      (∀ n : ℕ, (qbar n - q n) / δt =
        -(qbar n / freeEnergy (periodicCube d) m ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH (periodicCube d) m H τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) ∧
      (∀ (n : ℕ) mode, cPhi ((n + 1 : ℕ) : ℤ) mode =
        (savEta k (savXi (qbar n) (freeEnergy (periodicCube d) m ε lam K
          (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cPhiBar n mode) ∧
      (∀ (n : ℕ) mode, cU ((n + 1 : ℕ) : ℤ) mode =
        (savEta k (savXi (qbar n) (freeEnergy (periodicCube d) m ε lam K
          (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cUBar n mode) ∧
      (∀ n : ℕ, ζ n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, q (n + 1) = relaxedQ (ζ n) (qbar n)
        (freeEnergy (periodicCube d) m ε lam K
          (realFourierTruncSum N (cPhi ((n + 1 : ℕ) : ℤ)))
          (realFourierTruncSum N (cU ((n + 1 : ℕ) : ℤ))))) ∧
      (∀ n : ℕ, (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy (periodicCube d) m ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH (periodicCube d) m H τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) := by
  rcases hscheme with ⟨hq0, _, _, hpred_q, hupd_phi, hupd_u, hζ, hrel_q, hstab_q⟩
  exact ⟨hq0, hpred_q, fun n mode ↦ by simpa [Int.natCast_add] using hupd_phi n mode,
    fun n mode ↦ by simpa [Int.natCast_add] using hupd_u n mode, hζ,
    fun n ↦ by simpa [Int.natCast_add] using hrel_q n, hstab_q⟩

/-- **Theorem 3.2 (full coupled scheme, 2D `β`-fold anisotropy)**: on
`periodicSquare = (0, 2π)²`, any trajectory satisfying `IsFullDiscreteSpectralScheme`
(`(3.13)`–`(3.18)`) with `0 ≤ σ < 1` satisfies `q_N^{n+1} ≤ q_N^n` and uniform
bounds `‖∇φ_N^n‖₀² ≤ 2 C / (1 - σ)²` and `‖u_N^n‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ`. -/
theorem fullDiscrete_scheme_energy_dissipation_and_stability_2d {N β k : ℕ}
    {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {cPhi cU : ℤ → (Fin 2 → ℤ) → ℂ} {cPhiBar cUBar : ℕ → (Fin 2 → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hscheme : IsFullDiscreteSpectralScheme N k (anisotropy2D σ β) H δt τ ε lam K D S₁ S₂
      cPhi cU cPhiBar cUBar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, gradL2NormSq periodicSquare (realFourierTruncSum N (cPhi (n : ℤ))) ≤
        2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n : ℕ, l2NormSq periodicSquare (realFourierTruncSum N (cU (n : ℤ))) ≤
        (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨hq0, hpred_q, hupd_phi, hupd_u, hζ, hrel_q, hstab_q⟩ :=
    fullDiscrete_scheme_step2_unpack hscheme
  simp only [← periodicSquare_def] at hq0 hpred_q hupd_phi hupd_u hrel_q hstab_q
  exact fullDiscrete_energy_dissipation_and_stability_2d hσ0 hσ1 hδt hτ hε hlam hK hD
    hq0 hpred_q hupd_phi hupd_u hζ hrel_q hstab_q

/-- **Theorem 3.2 (full coupled scheme, 2D fourfold anisotropy)**: on
`periodicSquare = (0, 2π)²`, any trajectory satisfying `IsFullDiscreteSpectralScheme`
(`(3.13)`–`(3.18)`) with `0 ≤ σ < 1` and fourfold anisotropy satisfies
`q_N^{n+1} ≤ q_N^n` and uniform bounds `‖∇φ_N^n‖₀² ≤ 2 C / (1 - σ)²` and
`‖u_N^n‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ`. -/
theorem fullDiscrete_scheme_energy_dissipation_and_stability_fourfold_2d {N k : ℕ}
    {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {cPhi cU : ℤ → (Fin 2 → ℤ) → ℂ} {cPhiBar cUBar : ℕ → (Fin 2 → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hscheme : IsFullDiscreteSpectralScheme N k (anisotropyFourfold σ)
      (anisotropyFourfoldGrad σ) δt τ ε lam K D S₁ S₂ cPhi cU cPhiBar cUBar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, gradL2NormSq periodicSquare (realFourierTruncSum N (cPhi (n : ℤ))) ≤
        2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n : ℕ, l2NormSq periodicSquare (realFourierTruncSum N (cU (n : ℤ))) ≤
        (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨hq0, hpred_q, hupd_phi, hupd_u, hζ, hrel_q, hstab_q⟩ :=
    fullDiscrete_scheme_step2_unpack hscheme
  simp only [← periodicSquare_def] at hq0 hpred_q hupd_phi hupd_u hrel_q hstab_q
  exact fullDiscrete_energy_dissipation_and_stability_fourfold_2d hσ0 hσ1 hδt hτ hε hlam hK hD
    hq0 hpred_q hupd_phi hupd_u hζ hrel_q hstab_q

/-- **Theorem 3.2 (full coupled scheme, 3D fourfold anisotropy)**: on
`periodicCube 3 = (0, 2π)³`, any trajectory satisfying `IsFullDiscreteSpectralScheme`
(`(3.13)`–`(3.18)`) with `0 ≤ σ < 3 / 5` and fourfold anisotropy satisfies
`q_N^{n+1} ≤ q_N^n` and uniform bounds `‖∇φ_N^n‖₀² ≤ 2 C / (1 - (5 / 3) σ)²` and
`‖u_N^n‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ`. -/
theorem fullDiscrete_scheme_energy_dissipation_and_stability_fourfold_3d {N k : ℕ}
    {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 3 / 5)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {cPhi cU : ℤ → (Fin 3 → ℤ) → ℂ} {cPhiBar cUBar : ℕ → (Fin 3 → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hscheme : IsFullDiscreteSpectralScheme N k (anisotropyFourfold σ)
      (anisotropyFourfoldGrad σ) δt τ ε lam K D S₁ S₂ cPhi cU cPhiBar cUBar q qbar ζ) :
    Antitone q ∧
      (∀ n : ℕ, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n : ℕ, gradL2NormSq (periodicCube 3) (realFourierTruncSum N (cPhi (n : ℤ))) ≤
        2 * savStabilityBound k (q 0) / (1 - 5 / 3 * σ) ^ 2) ∧
      (∀ n : ℕ, l2NormSq (periodicCube 3) (realFourierTruncSum N (cU (n : ℤ))) ≤
        (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨hq0, hpred_q, hupd_phi, hupd_u, hζ, hrel_q, hstab_q⟩ :=
    fullDiscrete_scheme_step2_unpack hscheme
  exact fullDiscrete_energy_dissipation_and_stability_fourfold_3d hσ0 hσ1 hδt hτ hε hlam hK hD
    hq0 hpred_q hupd_phi hupd_u hζ hrel_q hstab_q

/-! ### Non-vacuity witnesses for the full coupled semi-discrete and spectral schemes -/

private lemma freeEnergy_periodicCube_const_one {d : ℕ} (σ ε lam K : ℝ) :
    freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (fun _ ↦ 1) (fun _ ↦ 1) =
      (2 * Real.pi) ^ d * (lam / (2 * ε * K)) + 1 := by
  rw [freeEnergy_def]
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      surfaceDensity (anisotropyFourfold σ) (∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x) +
        lam / (2 * ε * K) * ((1 : ℝ)) ^ 2 + doubleWell ε 1) =
      fun _ ↦ lam / (2 * ε * K) := by
    ext x
    have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := by
      simp [gradient]
    simp [hgrad]
  rw [hfn, setIntegral_const, smul_eq_mul, volume_real_periodicCube]

private lemma one_lt_freeEnergy_periodicCube_const_one {d : ℕ} (σ ε lam K : ℝ)
    (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) :
    1 < freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [freeEnergy_periodicCube_const_one σ ε lam K]
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  have hcoef : 0 < lam / (2 * ε * K) := by positivity
  linarith [mul_pos hpi hcoef]

private lemma laplacian_const_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := by
  have hf0 : DifferentiableAt ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) x := by
    have : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 := by ext y v; simp
    rw [this]; exact differentiableAt_const 0
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf0]
  simp

private lemma varDerivE_const_one {d : ℕ} (σ ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (fun _ ↦ 1) x = 0 := by
  have hflux : (fun y : EuclideanSpace ℝ (Fin d) ↦
      anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
        (∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y)) = 0 := by
    ext y i
    have hgrad : ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y = 0 := by
      simp [gradient]
    simp [hgrad]
  have hfd : fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
    ext v i; simp
  rw [varDerivE_def, hflux, eucDiv_def, hfd]
  simp

private lemma varDerivE1_const_one {d : ℕ} (σ ε S₁ S₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varDerivE1 (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε S₁ S₂ (fun _ ↦ 1) x =
      -(S₂ / ε ^ 2) := by
  have h := varDerivE1_add_varDerivE2_eq_varDerivE (anisotropyFourfold σ)
    (anisotropyFourfoldGrad σ) ε S₁ S₂ (fun _ ↦ 1) x
  rw [varDerivE_const_one, varDerivE2_def, laplacian_const_one x] at h
  linarith

private lemma dissipationH_const_one {d : ℕ} (σ τ ε lam K D : ℝ) :
    dissipationH (periodicCube d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
      τ ε lam K D (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  have hgrad : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x) = 0 := by
    ext x i; simp [gradient]
  simp [dissipationH_def, varDerivE_const_one, l2NormSq_def, gradL2NormSq_def, hgrad]

/-- **Joint non-vacuity witness for the full coupled semi-discrete scheme (Theorem 3.1)**: for
every spatial dimension `d`, BDF order `k`, and positive physical parameters (`δt, τ, ε, λ, K > 0`,
`D, S₁, S₂ ≥ 0`), there exist trajectories satisfying every coupled equation in
`IsSemiDiscreteScheme` (`(3.1a)`–`(3.5)`) on `periodicCube d` with `1 < q 0`. -/
theorem exists_nonvacuous_full_semiDiscrete_scheme {d k : ℕ} {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (_hδt : 0 < δt) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) :
    ∃ (φ u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ)
      (φbar ubar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (q qbar ζ : ℕ → ℝ),
      1 < q 0 ∧
      IsSemiDiscreteScheme (periodicCube d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
        k δt τ ε lam K D S₁ S₂ φ u φbar ubar q qbar ζ := by
  let φ : ℤ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let u : ℤ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let φbar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let ubar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let E0 : ℝ := freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (fun _ ↦ 1) (fun _ ↦ 1)
  let q : ℕ → ℝ := fun _ ↦ E0
  let qbar : ℕ → ℝ := fun _ ↦ E0
  let ζ : ℕ → ℝ := fun _ ↦ 0
  have hE0_gt : 1 < E0 := one_lt_freeEnergy_periodicCube_const_one σ ε lam K hε hlam hK
  have hH0 : dissipationH (periodicCube d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
      τ ε lam K D (fun _ ↦ 1) (fun _ ↦ 1) = 0 := dissipationH_const_one σ τ ε lam K D
  have hlap : ∀ x : EuclideanSpace ℝ (Fin d),
      Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := laplacian_const_one
  have hbdfA : ∀ n : ℕ, bdfA k φ (n : ℤ) = fun _ ↦ bdfAlpha k := by
    intro n
    rw [bdfA_const]
    ext x; simp
  have hbdfB : ∀ n : ℕ, bdfB k φ (n : ℤ) = fun _ ↦ 1 := by
    intro n
    simp [φ]
  have hxi : ∀ n : ℕ, savXi (qbar n) E0 = 1 := fun n ↦ by
    rw [savXi_def, div_self (lt_trans zero_lt_one hE0_gt).ne']
  refine ⟨φ, u, φbar, ubar, q, qbar, ζ, hE0_gt, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x _
    rw [hbdfA n, hbdfB n, hlap x, varDerivE1_const_one]
    simp [φbar]
  · intro n x _
    rw [hbdfA n, hbdfB n, hlap x]
    simp [ubar, φbar]
  · intro n
    rw [hH0]
    simp [qbar, q]
  · intro n x
    change (1 : ℝ) = savEta k (savXi (qbar n) E0) * 1
    rw [hxi n, savEta_one_right, mul_one]
  · intro n x
    change (1 : ℝ) = savEta k (savXi (qbar n) E0) * 1
    rw [hxi n, savEta_one_right, mul_one]
  · intro n; exact ⟨le_rfl, zero_le_one⟩
  · intro n; simp [q, qbar, ζ, E0, φ, u]
  · intro n; rw [hH0]; simp [q, qbar]

/-- **Joint non-vacuity witness for the full coupled Fourier-spectral scheme (Theorem 3.2)**:
for every dimension `d`, truncation `N`, BDF order `k`, and positive physical parameters
(`δt, τ, ε, λ, K > 0`, `D, S₁, S₂ ≥ 0`), there exist modal trajectories satisfying every coupled
equation in `IsFullDiscreteSpectralScheme` (`(3.13)`–`(3.18)`) on `periodicCube d`
with `1 < q 0`. -/
theorem exists_nonvacuous_full_spectral_scheme {d N k : ℕ} {σ δt τ ε lam K D S₁ S₂ : ℝ}
    (_hδt : 0 < δt) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) :
    ∃ (cPhi cU : ℤ → (Fin d → ℤ) → ℂ) (cPhiBar cUBar : ℕ → (Fin d → ℤ) → ℂ)
      (q qbar ζ : ℕ → ℝ),
      1 < q 0 ∧
      IsFullDiscreteSpectralScheme N k (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
        δt τ ε lam K D S₁ S₂ cPhi cU cPhiBar cUBar q qbar ζ := by
  let c0 : (Fin d → ℤ) → ℂ := Pi.single 0 1
  have hsum : ∀ x : EuclideanSpace ℝ (Fin d), realFourierTruncSum N c0 x = 1 := by
    intro x
    have h0mem : (0 : Fin d → ℤ) ∈ fourierModes d N := by
      rw [mem_fourierModes]; intro j; simp
    rw [realFourierTruncSum_def, fourierTruncSum_def,
      Finset.sum_eq_single (0 : Fin d → ℤ)]
    · simp [c0, fourierBasis_def]
    · intro k _ hk; simp [c0, hk]
    · intro h; exact False.elim (h h0mem)
  let cPhi : ℤ → (Fin d → ℤ) → ℂ := fun _ ↦ c0
  let cU : ℤ → (Fin d → ℤ) → ℂ := fun _ ↦ c0
  let cPhiBar : ℕ → (Fin d → ℤ) → ℂ := fun _ ↦ c0
  let cUBar : ℕ → (Fin d → ℤ) → ℂ := fun _ ↦ c0
  let E0 : ℝ := freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (fun _ ↦ 1) (fun _ ↦ 1)
  let q : ℕ → ℝ := fun _ ↦ E0
  let qbar : ℕ → ℝ := fun _ ↦ E0
  let ζ : ℕ → ℝ := fun _ ↦ 0
  have hE0_gt : 1 < E0 := one_lt_freeEnergy_periodicCube_const_one σ ε lam K hε hlam hK
  have hH0 : dissipationH (periodicCube d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
      τ ε lam K D (fun _ ↦ 1) (fun _ ↦ 1) = 0 := dissipationH_const_one σ τ ε lam K D
  have hφN : (fun j : ℤ ↦ realFourierTruncSum N (cPhi j)) = fun _ _ ↦ 1 := by
    ext j x; exact hsum x
  have hφBarN : (fun n : ℕ ↦ realFourierTruncSum N (cPhiBar n)) = fun _ _ ↦ 1 := by
    ext n x; exact hsum x
  have hxi : savXi E0 E0 = 1 := by rw [savXi_def, div_self (lt_trans zero_lt_one hE0_gt).ne']
  refine ⟨cPhi, cU, cPhiBar, cUBar, q, qbar, ζ, hE0_gt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [congr_fun hφN 0]
  · intro n mode _
    have hrhs : spectralPhaseStep1Rhs (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
        k δt τ ε lam S₁ S₂ (fun j ↦ realFourierTruncSum N (cPhi j))
        (fun j ↦ realFourierTruncSum N (cU j)) n =
        fun _ ↦ τ / δt * bdfAlpha k + S₂ / ε ^ 2 := by
      ext x
      rw [spectralPhaseStep1Rhs_def, hφN, bdfA_const, bdfB_const, varDerivE1_const_one]
      simp
    rw [hrhs, fourierModeCoeff_const]
    by_cases hm : mode = 0
    · subst hm
      simp [cPhiBar, c0, spectralPhaseSymbol_def]
      ring
    · simp [cPhiBar, c0, hm]
  · intro n mode _
    have hrhs : spectralHeatStep1Rhs k δt ε K
        (fun j ↦ realFourierTruncSum N (cPhi j))
        (fun j ↦ realFourierTruncSum N (cU j))
        (fun n ↦ realFourierTruncSum N (cPhiBar n)) n =
        fun _ ↦ bdfAlpha k / δt := by
      ext x
      rw [spectralHeatStep1Rhs_def, hφN, congr_fun hφBarN n, bdfA_const, bdfB_const]
      simp; ring
    rw [hrhs, fourierModeCoeff_const]
    by_cases hm : mode = 0
    · subst hm
      simp [cUBar, c0, spectralHeatSymbol_def]
    · simp [cUBar, c0, hm]
  · intro n
    dsimp only
    rw [congr_fun hφBarN n, hH0]
    simp [q, qbar]
  · intro n mode
    dsimp only
    rw [congr_fun hφBarN n]
    change c0 mode = (savEta k (savXi E0 E0) : ℂ) * c0 mode
    rw [hxi, savEta_one_right, Complex.ofReal_one, one_mul]
  · intro n mode
    dsimp only
    rw [congr_fun hφBarN n]
    change c0 mode = (savEta k (savXi E0 E0) : ℂ) * c0 mode
    rw [hxi, savEta_one_right, Complex.ofReal_one, one_mul]
  · intro n; exact ⟨le_rfl, zero_le_one⟩
  · intro n
    dsimp only
    rw [congr_fun hφN ((n + 1 : ℕ) : ℤ)]
    simp [q, qbar, ζ, E0]
  · intro n
    dsimp only
    rw [congr_fun hφBarN n, hH0]
    simp [q, qbar]

end Papers.arxiv_2310_10506

end
