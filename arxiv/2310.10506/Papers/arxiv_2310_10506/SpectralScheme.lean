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

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Papers.arxiv_2310_10506.Anisotropy
public import Papers.arxiv_2310_10506.BDFRelaxation
public import Papers.arxiv_2310_10506.EnergyDissipation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Semi-Discrete and Fourier-Spectral Full-Discrete Energy Stability (`arxiv-2310-10506`)

This file formalizes Section 3.1 (Theorem 3.1) and Section 3.2 (Fourier spectral spatial
discretization and Theorem 3.2) of Yayu Guo, Mejdi Azaïez, and Chuanju Xu, *"An efficient
numerical method for the anisotropic phase field dendritic crystal growth model"*
(`arXiv:2310.10506v1`):

- **Semi-discrete energy dissipation and uniform stability (Theorem 3.1)**:
  combining the Step 1 scalar predictor `(3.1c)` and Step 2 relaxed SAV updates
  `(3.2)`–`(3.5)` (Step-1-independent stability as noted in Remark 3.2(3); see
  `CoupledScheme.lean` for the full coupled `(3.1a)`–`(3.5)` predicate and theorems)
  with `freeEnergy` and `dissipationH`, we prove
  unconditional discrete energy dissipation `q (n + 1) ≤ q n`, uniform bounds
  `0 < qbar n ≤ q n ≤ q 0`, and uniform $H^1$-gradient and $L^2$-temperature bounds for all
  `n : ℕ` in two dimensions (`0 ≤ σ < 1`) and in three dimensions with fourfold anisotropy
  (`0 ≤ σ < 3 / 5`, the sharp 3D coercivity bound).
- **Fourier spectral spatial discretization (`(3.12)`–`(3.18)`)**:
  defining the truncated Fourier synthesis operator on `EuclideanSpace ℝ (Fin d)` (bridged to
  `PeriodicBox.boxChar` and `PeriodicBox.freqSq`), we prove Hermitian real-valuedness,
  $2\pi$-periodicity, $C^\infty$ smoothness, the exact Laplacian eigenvalue identity
  `Δ (realFourierTruncSum N c) x = -realFourierTruncSum N (fun k ↦ (modeNormSq k : ℂ) * c k) x`,
  strict positivity and diagonal mode-by-mode solvability of the decoupled Helmholtz/Poisson
  spectral systems `(3.13)` and `(3.14)`, preservation of Hermitian symmetry,
  and equivalence between the modal equations and the spatial PDEs on the truncated Fourier space.
- **Fully discrete energy dissipation and uniform stability (Theorem 3.2)**:
  proving `q_N (n + 1) ≤ q_N n` and uniform bounds on `‖∇ φ_N n‖₀` and `‖u_N n‖₀` for all
  `n : ℕ` for the fully discrete Fourier-spectral + BDF-$k$ + relaxed SAV scheme.
- **Concrete non-vacuity witness (Examples 4.1–4.2)**:
  instantiating the smooth $2\pi$-periodic initial profile
  `φ₀(x, y) = sin x cos y`, `u₀(x, y) = cos x sin y` on `(0, 2π)²` with `1 < freeEnergy` and a
  complete non-trivial trajectory satisfying all hypotheses of Theorem 3.1.

## Main declarations

* `Papers.arxiv_2310_10506.savStabilityBound`: explicit uniform energy-norm stability bound
  `max (q₀ - 1) ((q₀ * savPolyBound k q₀) ^ 2)` depending only on `q₀` and `k`.
* `Papers.arxiv_2310_10506.semiDiscrete_energy_dissipation_and_stability_of_sq_lower`: general
  Theorem 3.1 energy dissipation `q (n + 1) ≤ q n` and uniform $H^1$/$L^2$
  stability under a coercive anisotropy lower bound `cₘ ≤ (m g)²`.
* `Papers.arxiv_2310_10506.semiDiscrete_energy_dissipation_and_stability_2d`,
  `Papers.arxiv_2310_10506.semiDiscrete_energy_dissipation_and_stability_fourfold_2d`,
  `Papers.arxiv_2310_10506.semiDiscrete_energy_dissipation_and_stability_fourfold_3d`:
  Theorem 3.1 specialized to 2D $\beta$-fold anisotropy (`0 ≤ σ < 1`), 2D fourfold anisotropy
  (`0 ≤ σ < 1`), and 3D fourfold anisotropy (`0 ≤ σ < 3 / 5`).
* `Papers.arxiv_2310_10506.fourierModes`, `Papers.arxiv_2310_10506.modeNormSq`,
  `Papers.arxiv_2310_10506.fourierBasis`, `Papers.arxiv_2310_10506.fourierTruncSum`,
  `Papers.arxiv_2310_10506.realFourierTruncSum`, `Papers.arxiv_2310_10506.IsHermitianModes`:
  truncated Fourier spectral expansion `(3.12)`, Hermitian real-valuedness,
  $2\pi$-periodicity, $C^\infty$ regularity, and exact Laplacian spectral action.
* `Papers.arxiv_2310_10506.spectralPhaseSymbol`, `Papers.arxiv_2310_10506.spectralHeatSymbol`,
  `Papers.arxiv_2310_10506.spectralPhaseCoeff`, `Papers.arxiv_2310_10506.spectralHeatCoeff`,
  `Papers.arxiv_2310_10506.spectralPhase_pde_of_modal`,
  `Papers.arxiv_2310_10506.spectralHeat_pde_of_modal`: decoupled spectral Helmholtz/Poisson
  symbols, mode-by-mode solvers, Hermitian symmetry preservation, and spatial PDE equivalence for
  `(3.13)` and `(3.14)`.
* `Papers.arxiv_2310_10506.fullDiscrete_energy_dissipation_and_stability_2d`,
  `Papers.arxiv_2310_10506.fullDiscrete_energy_dissipation_and_stability_fourfold_2d`,
  `Papers.arxiv_2310_10506.fullDiscrete_energy_dissipation_and_stability_fourfold_3d`:
  Theorem 3.2 discrete energy dissipation and uniform stability for the fully
  discrete Fourier-spectral scheme.
* `Papers.arxiv_2310_10506.exampleProfilePhi0`, `Papers.arxiv_2310_10506.exampleProfileU0`,
  `Papers.arxiv_2310_10506.one_lt_freeEnergy_exampleProfile`,
  `Papers.arxiv_2310_10506.exists_nonvacuous_semiDiscrete_trajectory`: non-degenerate smooth
  $2\pi$-periodic witness confirming joint satisfiability of Theorem 3.1.

## Source correspondence

* Section 3.1 (`arXiv:2310.10506v1`, Theorem 3.1, eqs. `(3.8)`, `(3.9)`, `(3.11)`):
  `savStabilityBound`, `semiDiscrete_energy_dissipation_and_stability_of_sq_lower`,
  `semiDiscrete_energy_dissipation_and_stability_2d`,
  `semiDiscrete_energy_dissipation_and_stability_fourfold_2d`,
  `semiDiscrete_energy_dissipation_and_stability_fourfold_3d`.
* Section 3.2 (`arXiv:2310.10506v1`, eqs. `(3.12)`–`(3.18)` and Theorem 3.2):
  `fourierModes`, `modeNormSq`, `fourierBasis`, `fourierTruncSum`, `realFourierTruncSum`,
  `IsHermitianModes`, `laplacian_realFourierTruncSum`, `spectralPhaseSymbol`,
  `spectralHeatSymbol`, `spectralPhaseCoeff`, `spectralHeatCoeff`, `spectralPhase_pde_of_modal`,
  `spectralHeat_pde_of_modal`, `fullDiscrete_energy_dissipation_and_stability_2d`,
  `fullDiscrete_energy_dissipation_and_stability_fourfold_2d`,
  `fullDiscrete_energy_dissipation_and_stability_fourfold_3d`.
* Section 4 (`arXiv:2310.10506v1`, Examples 4.1–4.2):
  `exampleProfilePhi0`, `exampleProfileU0`, `one_lt_freeEnergy_exampleProfile`,
  `exists_nonvacuous_semiDiscrete_trajectory`.

## Formalization Notes

* Consistent with `Anisotropy.lean`, the three-dimensional fourfold stability bound in Theorems 3.1
  and 3.2 (`semiDiscrete_energy_dissipation_and_stability_fourfold_3d`,
  `fullDiscrete_energy_dissipation_and_stability_fourfold_3d`) uses the sharp coercivity constant
  `(1 - (5 / 3) σ)² > 0` for `0 ≤ σ < 3 / 5`, rather than the two-dimensional constant `(1 - σ)²`
  stated for general dimension in `v11.tex` line 508.
-/

public section

namespace Papers.arxiv_2310_10506

open InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Semi-discrete energy dissipation and uniform stability (Theorem 3.1) -/

/-- Uniform energy-norm stability constant `C(q₀, k)` bounding
`(1 / 2) cₘ ‖∇φⁿ‖₀² + (λ / (2 ε K)) ‖uⁿ‖₀²` for all `n ≥ 0` in Theorems 3.1 and 3.2. -/
@[expose]
noncomputable def savStabilityBound (k : ℕ) (q0 : ℝ) : ℝ :=
  max (q0 - 1) ((q0 * savPolyBound k q0) ^ 2)

theorem savStabilityBound_def (k : ℕ) (q0 : ℝ) :
    savStabilityBound k q0 = max (q0 - 1) ((q0 * savPolyBound k q0) ^ 2) := by rfl

/-- For `1 ≤ q₀`, `savStabilityBound k q₀` is nonnegative. -/
theorem savStabilityBound_nonneg (k : ℕ) {q0 : ℝ} (hq0 : 1 ≤ q0) :
    0 ≤ savStabilityBound k q0 :=
  le_trans (sub_nonneg.mpr hq0) (le_max_left _ _)

/-- **Theorem 3.1 (general coercive anisotropy, Remark 3.2(3) Step-1-independent form)**:
along any trajectory `(φⁿ, uⁿ, qⁿ, φ̄ⁿ⁺¹, ūⁿ⁺¹, q̄ⁿ⁺¹)` satisfying `(3.1c)` and Step 2
`(3.2)`–`(3.5)` with `q⁰ = E(φ⁰, u⁰)` and `(m g)² ≥ cₘ > 0`, the auxiliary energy
`qⁿ` is non-increasing (`qⁿ⁺¹ ≤ qⁿ`), `0 < q̄ⁿ⁺¹ ≤ qⁿ ≤ q⁰`, and `‖∇φⁿ‖₀²` and `‖uⁿ‖₀²` remain
uniformly bounded for all `n : ℕ` (see `CoupledScheme.lean` for the full coupled
`(3.1a)`–`(3.5)` formulation). -/
theorem semiDiscrete_energy_dissipation_and_stability_of_sq_lower {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {δt τ ε lam K D cₘ : ℝ}
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    (hcm_pos : 0 < cₘ) (hcm : ∀ g : EuclideanSpace ℝ (Fin d), cₘ ≤ (m g) ^ 2)
    {φ u φbar ubar : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 = freeEnergy Ω m ε lam K (φ 0) (u 0))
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
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n / freeEnergy Ω m ε lam K (φbar n) (ubar n)) *
          dissipationH Ω m H τ ε lam K D (φbar n) (ubar n))
    (hupd_phi : ∀ n x,
      φ (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω m ε lam K (φbar n) (ubar n))) * φbar n x)
    (hupd_u : ∀ n x,
      u (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω m ε lam K (φbar n) (ubar n))) * ubar n x)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n) (freeEnergy Ω m ε lam K (φ (n + 1)) (u (n + 1))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy Ω m ε lam K (φbar n) (ubar n)) *
          dissipationH Ω m H τ ε lam K D (φbar n) (ubar n)) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, 1 / 2 * cₘ * gradL2NormSq Ω (φ n) + lam / (2 * ε * K) * l2NormSq Ω (u n) ≤
        savStabilityBound k (q 0)) ∧
      (∀ n, gradL2NormSq Ω (φ n) ≤ 2 * savStabilityBound k (q 0) / cₘ) ∧
      (∀ n, l2NormSq Ω (u n) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  have hE_ge : ∀ ψ w, 1 ≤ freeEnergy Ω m ε lam K ψ w := fun ψ w ↦
    one_le_freeEnergy Ω m hlam.le hε.le hK.le ψ w
  have hE_pos : ∀ ψ w, 0 < freeEnergy Ω m ε lam K ψ w := fun ψ w ↦
    freeEnergy_pos Ω m hlam.le hε.le hK.le ψ w
  have hH_nonneg : ∀ ψ w, 0 ≤ dissipationH Ω m H τ ε lam K D ψ w := fun ψ w ↦
    dissipationH_nonneg Ω m H hτ.le hε.le hlam.le hK.le hD ψ w
  have hq0_ge : 1 ≤ q 0 := hq0 ▸ hE_ge (φ 0) (u 0)
  have hq0_pos : 0 < q 0 := lt_of_lt_of_le zero_lt_one hq0_ge
  have hstep_pos_dec : ∀ n, 0 < q n →
      0 < qbar n ∧ qbar n ≤ q n ∧ q (n + 1) ≤ q n ∧ 0 < q (n + 1) := by
    intro n hqn
    let Ebar := freeEnergy Ω m ε lam K (φbar n) (ubar n)
    let Hbar := dissipationH Ω m H τ ε lam K D (φbar n) (ubar n)
    let Enew := freeEnergy Ω m ε lam K (φ (n + 1)) (u (n + 1))
    have hqbar_eq : qbar n = predictorBarQ δt (q n) Ebar Hbar :=
      (predictor_eq_iff_barQ hδt (hE_pos _ _) (hH_nonneg _ _)).mp (hpred_q n)
    have hqbar_pos : 0 < qbar n :=
      hqbar_eq ▸ predictorBarQ_pos hδt (hE_pos _ _) (hH_nonneg _ _) hqn
    have hqbar_le : qbar n ≤ q n :=
      hqbar_eq ▸ predictorBarQ_le hδt (hE_pos _ _) (hH_nonneg _ _) hqn.le
    have hrel_eq : q (n + 1) = relaxedQ (ζ n) (qbar n) Enew := hrel_q n
    have hdec : q (n + 1) ≤ q n :=
      hrel_eq ▸ relaxedQ_le_of_predictor hδt (hpred_q n) (hrel_eq ▸ hstab_q n)
    have hqnext_pos : 0 < q (n + 1) :=
      hrel_eq ▸ (relaxedQ_pos_of_predictor hδt (hE_pos _ _) (hH_nonneg _ _)
        (hpred_q n) (hζ n) hqn (hE_pos _ _)).2
    exact ⟨hqbar_pos, hqbar_le, hdec, hqnext_pos⟩
  have hqn_pos : ∀ n, 0 < q n := fun n ↦ by
    induction n with
    | zero => exact hq0_pos
    | succ n ih => exact (hstep_pos_dec n ih).2.2.2
  have hant : Antitone q := antitone_nat_of_succ_le fun n ↦ (hstep_pos_dec n (hqn_pos n)).2.2.1
  have hqbar_chain : ∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0 := fun n ↦
    ⟨(hstep_pos_dec n (hqn_pos n)).1, (hstep_pos_dec n (hqn_pos n)).2.1, hant (Nat.zero_le n)⟩
  have hcoercive : ∀ (ψ w : EuclideanSpace ℝ (Fin d) → ℝ),
      IntegrableOn (fun x ↦ surfaceDensity m (∇ ψ x) + lam / (2 * ε * K) * (w x) ^ 2) Ω →
      IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ 2) Ω → IntegrableOn (fun x ↦ (w x) ^ 2) Ω →
      1 / 2 * cₘ * gradL2NormSq Ω ψ + lam / (2 * ε * K) * l2NormSq Ω w ≤
        ∫ x in Ω, (surfaceDensity m (∇ ψ x) + lam / (2 * ε * K) * (w x) ^ 2) := by
    intro ψ w hst hgrad hw
    have h1 : IntegrableOn (fun x ↦ 1 / 2 * cₘ * ‖∇ ψ x‖ ^ 2) Ω := hgrad.const_mul _
    have h2 : IntegrableOn (fun x ↦ lam / (2 * ε * K) * (w x) ^ 2) Ω := hw.const_mul _
    rw [gradL2NormSq_def, l2NormSq_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h1 h2]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ ?_) hst
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · dsimp
      positivity
    · dsimp
      have hsd := surfaceDensity_eq_half_sq_mul_norm_sq m (∇ ψ x)
      have hm := hcm (∇ ψ x)
      nlinarith [sq_nonneg ‖∇ ψ x‖]
  have henergy_bd : ∀ n,
      1 / 2 * cₘ * gradL2NormSq Ω (φ n) + lam / (2 * ε * K) * l2NormSq Ω (u n) ≤
        savStabilityBound k (q 0) := by
    intro n
    cases n with
    | zero =>
      have hst0 := surface_thermal_add_one_le_freeEnergy hint_st0 hint_dw0
      have hc0 := hcoercive (φ 0) (u 0) hint_st0 hint_grad0 hint_u0
      have hle0 : 1 / 2 * cₘ * gradL2NormSq Ω (φ 0) + lam / (2 * ε * K) * l2NormSq Ω (u 0) ≤
          q 0 - 1 := by linarith
      exact hle0.trans (le_max_left _ _)
    | succ n =>
      let Ebar := freeEnergy Ω m ε lam K (φbar n) (ubar n)
      let η := savEta k (savXi (qbar n) Ebar)
      have hφ_eq : φ (n + 1) = fun x ↦ η * φbar n x := funext (hupd_phi n)
      have hu_eq : u (n + 1) = fun x ↦ η * ubar n x := funext (hupd_u n)
      rw [hφ_eq, hu_eq, gradL2NormSq_const_smul, l2NormSq_const_smul]
      have hfactor :
          1 / 2 * cₘ * (η ^ 2 * gradL2NormSq Ω (φbar n)) +
            lam / (2 * ε * K) * (η ^ 2 * l2NormSq Ω (ubar n)) =
          η ^ 2 *
            (1 / 2 * cₘ * gradL2NormSq Ω (φbar n) + lam / (2 * ε * K) * l2NormSq Ω (ubar n)) := by
        ring
      rw [hfactor]
      let Ibar := ∫ x in Ω, (surfaceDensity m (∇ (φbar n) x) + lam / (2 * ε * K) * (ubar n x) ^ 2)
      have hIbar_nonneg : 0 ≤ Ibar := integral_nonneg fun x ↦ by
        dsimp
        have h1 := surfaceDensity_nonneg m (∇ (φbar n) x)
        have h2 : 0 ≤ lam / (2 * ε * K) * (ubar n x) ^ 2 := by positivity
        linarith
      have hIbar_le : Ibar + 1 ≤ Ebar :=
        surface_thermal_add_one_le_freeEnergy (hint_st_bar n) (hint_dw_bar n)
      have hc_bar := hcoercive (φbar n) (ubar n) (hint_st_bar n) (hint_grad_bar n) (hint_u_bar n)
      have hqbar_n := hqbar_chain n
      have hrat := savEta_savXi_sq_mul_le k hqbar_n.1.le (hqbar_n.2.1.trans hqbar_n.2.2)
        hIbar_nonneg hIbar_le
      calc
        η ^ 2 *
            (1 / 2 * cₘ * gradL2NormSq Ω (φbar n) + lam / (2 * ε * K) * l2NormSq Ω (ubar n))
            ≤ η ^ 2 * Ibar := mul_le_mul_of_nonneg_left hc_bar (sq_nonneg η)
        _ ≤ (q 0 * savPolyBound k (q 0)) ^ 2 := hrat
        _ ≤ savStabilityBound k (q 0) := le_max_right _ _
  have hgrad_bd : ∀ n, gradL2NormSq Ω (φ n) ≤ 2 * savStabilityBound k (q 0) / cₘ := by
    intro n
    have h1 := henergy_bd n
    have h2 : 0 ≤ lam / (2 * ε * K) * l2NormSq Ω (u n) :=
      mul_nonneg (by positivity) (l2NormSq_nonneg Ω (u n))
    have h3 : 1 / 2 * cₘ * gradL2NormSq Ω (φ n) ≤ savStabilityBound k (q 0) := by linarith
    rw [le_div_iff₀ hcm_pos]
    linarith
  have hu_bd : ∀ n, l2NormSq Ω (u n) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0) := by
    intro n
    have h1 := henergy_bd n
    have h2 : 0 ≤ 1 / 2 * cₘ * gradL2NormSq Ω (φ n) :=
      mul_nonneg (by positivity) (gradL2NormSq_nonneg Ω (φ n))
    have h3 : lam / (2 * ε * K) * l2NormSq Ω (u n) ≤ savStabilityBound k (q 0) := by linarith
    calc
      l2NormSq Ω (u n) =
          (2 * ε * K / lam) * (lam / (2 * ε * K) * l2NormSq Ω (u n)) := by
        field_simp [hlam.ne', hε.ne', hK.ne']
      _ ≤ (2 * ε * K / lam) * savStabilityBound k (q 0) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
  exact ⟨hant, hqbar_chain, henergy_bd, hgrad_bd, hu_bd⟩

/-- **Theorem 3.1 (2D `β`-fold anisotropy, Remark 3.2(3) Step-1-independent form)**:
for `0 ≤ σ < 1` and `m = anisotropy2D σ β`, any trajectory of `(3.1c)` and
`(3.2)`–`(3.5)` satisfies `qⁿ⁺¹ ≤ qⁿ` and uniform bounds
`‖∇φⁿ‖₀² ≤ 2 C / (1 - σ)²` and `‖uⁿ‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ` (see
`CoupledScheme.lean` for the full coupled `(3.1a)`–`(3.5)` formulation). -/
theorem semiDiscrete_energy_dissipation_and_stability_2d
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {β k : ℕ} {σ δt τ ε lam K D : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ u φbar ubar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 = freeEnergy Ω (anisotropy2D σ β) ε lam K (φ 0) (u 0))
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
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n / freeEnergy Ω (anisotropy2D σ β) ε lam K (φbar n) (ubar n)) *
          dissipationH Ω (anisotropy2D σ β) H τ ε lam K D (φbar n) (ubar n))
    (hupd_phi : ∀ n x,
      φ (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω (anisotropy2D σ β) ε lam K (φbar n) (ubar n))) *
          φbar n x)
    (hupd_u : ∀ n x,
      u (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω (anisotropy2D σ β) ε lam K (φbar n) (ubar n))) *
          ubar n x)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy Ω (anisotropy2D σ β) ε lam K (φ (n + 1)) (u (n + 1))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy Ω (anisotropy2D σ β) ε lam K (φbar n) (ubar n)) *
          dissipationH Ω (anisotropy2D σ β) H τ ε lam K D (φbar n) (ubar n)) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, gradL2NormSq Ω (φ n) ≤ 2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n, l2NormSq Ω (u n) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    semiDiscrete_energy_dissipation_and_stability_of_sq_lower
      (cₘ := (1 - σ) ^ 2) hδt hτ hε hlam hK hD (sq_pos_of_pos (sub_pos.mpr hσ1))
      (one_sub_sq_le_anisotropy2D_sq hσ0 hσ1 β) hq0 hint_st0 hint_dw0 hint_grad0 hint_u0
      hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar hpred_q hupd_phi hupd_u hζ hrel_q hstab_q
  exact ⟨h1, h2, h4, h5⟩

/-- **Theorem 3.1 (2D fourfold anisotropy, Remark 3.2(3) Step-1-independent form)**:
for `0 ≤ σ < 1` and `m = anisotropyFourfold (d := 2) σ`, any trajectory of `(3.1c)` and
`(3.2)`–`(3.5)` satisfies `qⁿ⁺¹ ≤ qⁿ` and uniform bounds
`‖∇φⁿ‖₀² ≤ 2 C / (1 - σ)²` and `‖uⁿ‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ` (see
`CoupledScheme.lean` for the full coupled `(3.1a)`–`(3.5)` formulation). -/
theorem semiDiscrete_energy_dissipation_and_stability_fourfold_2d
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {σ δt τ ε lam K D : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {φ u φbar ubar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 = freeEnergy Ω (anisotropyFourfold σ) ε lam K (φ 0) (u 0))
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
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n / freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n)) *
          dissipationH Ω (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) τ ε lam K D
            (φbar n) (ubar n))
    (hupd_phi : ∀ n x,
      φ (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n))) *
          φbar n x)
    (hupd_u : ∀ n x,
      u (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n))) *
          ubar n x)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy Ω (anisotropyFourfold σ) ε lam K (φ (n + 1)) (u (n + 1))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n)) *
          dissipationH Ω (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) τ ε lam K D
            (φbar n) (ubar n)) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, gradL2NormSq Ω (φ n) ≤ 2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n, l2NormSq Ω (u n) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    semiDiscrete_energy_dissipation_and_stability_of_sq_lower
      (cₘ := (1 - σ) ^ 2) hδt hτ hε hlam hK hD (sq_pos_of_pos (sub_pos.mpr hσ1))
      (one_sub_sq_le_anisotropyFourfold_two_sq hσ0 hσ1) hq0 hint_st0 hint_dw0 hint_grad0 hint_u0
      hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar hpred_q hupd_phi hupd_u hζ hrel_q hstab_q
  exact ⟨h1, h2, h4, h5⟩

/-- **Theorem 3.1 (3D fourfold anisotropy, Remark 3.2(3) Step-1-independent form)**:
for `0 ≤ σ < 3 / 5` and `m = anisotropyFourfold (d := 3) σ`, any trajectory of `(3.1c)` and
`(3.2)`–`(3.5)` satisfies `qⁿ⁺¹ ≤ qⁿ` and uniform bounds
`‖∇φⁿ‖₀² ≤ 2 C / (1 - (5 / 3) σ)²` and `‖uⁿ‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ` (see
`CoupledScheme.lean` for the full coupled `(3.1a)`–`(3.5)` formulation). -/
theorem semiDiscrete_energy_dissipation_and_stability_fourfold_3d
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {σ δt τ ε lam K D : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 3 / 5)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {φ u φbar ubar : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 = freeEnergy Ω (anisotropyFourfold σ) ε lam K (φ 0) (u 0))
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
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n / freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n)) *
          dissipationH Ω (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) τ ε lam K D
            (φbar n) (ubar n))
    (hupd_phi : ∀ n x,
      φ (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n))) *
          φbar n x)
    (hupd_u : ∀ n x,
      u (n + 1) x =
        savEta k (savXi (qbar n) (freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n))) *
          ubar n x)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy Ω (anisotropyFourfold σ) ε lam K (φ (n + 1)) (u (n + 1))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n / freeEnergy Ω (anisotropyFourfold σ) ε lam K (φbar n) (ubar n)) *
          dissipationH Ω (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) τ ε lam K D
            (φbar n) (ubar n)) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, gradL2NormSq Ω (φ n) ≤ 2 * savStabilityBound k (q 0) / (1 - 5 / 3 * σ) ^ 2) ∧
      (∀ n, l2NormSq Ω (u n) ≤ (2 * ε * K / lam) * savStabilityBound k (q 0)) := by
  have hcm_pos : 0 < (1 - 5 / 3 * σ) ^ 2 := sq_pos_of_pos (by linarith)
  obtain ⟨h1, h2, _, h4, h5⟩ :=
    semiDiscrete_energy_dissipation_and_stability_of_sq_lower
      (cₘ := (1 - 5 / 3 * σ) ^ 2) hδt hτ hε hlam hK hD hcm_pos
      (one_sub_five_thirds_mul_sq_le_anisotropyFourfold_three_sq hσ0 hσ1) hq0 hint_st0 hint_dw0
      hint_grad0 hint_u0 hint_st_bar hint_dw_bar hint_grad_bar hint_u_bar
      hpred_q hupd_phi hupd_u hζ hrel_q hstab_q
  exact ⟨h1, h2, h4, h5⟩

/-! ### Fourier spectral spatial discretization (`(3.12)`–`(3.18)`) -/

/-- The symmetric hypercube of integer Fourier wavenumbers `{-N, …, N}^d`. -/
@[expose]
def fourierModes (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem fourierModes_def (d N : ℕ) :
    fourierModes d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := rfl

@[simp, grind =]
theorem mem_fourierModes {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ fourierModes d N ↔ ∀ j : Fin d, -(N : ℤ) ≤ k j ∧ k j ≤ (N : ℤ) := by
  simp [fourierModes, Fintype.mem_piFinset, Finset.mem_Icc]

/-- `fourierModes d N` is closed under negation `k ↦ -k`. -/
theorem neg_mem_fourierModes {d N : ℕ} {k : Fin d → ℤ} (hk : k ∈ fourierModes d N) :
    -k ∈ fourierModes d N := by
  rw [mem_fourierModes] at hk ⊢
  intro j
  obtain ⟨h1, h2⟩ := hk j
  exact ⟨by simp; omega, by simp; omega⟩

/-- Squared Euclidean wavenumber `|k|² = ∑_{j=1}^d k_j²`. -/
@[expose]
noncomputable def modeNormSq {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, (k j : ℝ) ^ 2

theorem modeNormSq_def {d : ℕ} (k : Fin d → ℤ) :
    modeNormSq k = ∑ j : Fin d, (k j : ℝ) ^ 2 := rfl

@[simp, grind =]
theorem modeNormSq_zero {d : ℕ} : modeNormSq (0 : Fin d → ℤ) = 0 := by simp [modeNormSq]

@[simp, grind =]
theorem modeNormSq_neg {d : ℕ} (k : Fin d → ℤ) : modeNormSq (-k) = modeNormSq k := by
  simp [modeNormSq]

/-- `modeNormSq k` is nonnegative for all `k`. -/
theorem modeNormSq_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ modeNormSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact identification of `modeNormSq k` with `PeriodicBox.freqSq` on `(0, 2π)^d`. -/
theorem modeNormSq_eq_periodicBox_freqSq {d : ℕ} (k : Fin d → ℤ) :
    modeNormSq k = PeriodicBox.freqSq (fun _ ↦ 2 * Real.pi) k := by
  rw [modeNormSq, PeriodicBox.freqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PeriodicBox.freq_of_pos (by positivity)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- Complex Fourier plane-wave basis function `exp(-i k · x)` on `EuclideanSpace ℝ (Fin d)`
(`(3.12)`). -/
@[expose]
noncomputable def fourierBasis {d : ℕ} (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ))

theorem fourierBasis_def {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierBasis k x = Complex.exp (-Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) := rfl

/-- Exact bridge between `fourierBasis k` and `PeriodicBox.boxChar` on `(0, 2π)^d`. -/
theorem fourierBasis_eq_periodicBox_boxChar {d : ℕ} (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierBasis k x =
      PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi) (-k) x.ofLp := by
  rw [fourierBasis, PeriodicBox.boxChar_def]
  congr 1
  simp only [sub_zero, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [PeriodicBox.freq_of_pos h2pi]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_intCast]
  field_simp [hpi]

/-- Conjugation symmetry `fourierBasis (-k) x = star (fourierBasis k x)`. -/
theorem fourierBasis_neg {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierBasis (-k) x = star (fourierBasis k x) := by
  rw [fourierBasis, fourierBasis, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg,
    map_neg, map_mul, Complex.conj_I, map_sum, map_intCast, Complex.conj_ofReal]

/-- Every Fourier basis mode `fourierBasis k` is coordinatewise `2π`-periodic. -/
theorem isTwoPiPeriodic_fourierBasis {d : ℕ} (k : Fin d → ℤ) :
    IsTwoPiPeriodic (fourierBasis k) := by
  rw [isTwoPiPeriodic_iff, isBoxPeriodic_iff]
  intro i x
  rw [fourierBasis, fourierBasis]
  have hsum :
      (∑ j : Fin d, (k j : ℂ) * ((x + (2 * Real.pi) • EuclideanSpace.single i (1 : ℝ)) j : ℂ)) =
        (∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) + (k i : ℂ) * (2 * Real.pi) := by
    have hterm : ∀ j : Fin d,
        (k j : ℂ) * ((x + (2 * Real.pi) • EuclideanSpace.single i (1 : ℝ)) j : ℂ) =
          (k j : ℂ) * (x j : ℂ) + if j = i then (k i : ℂ) * (2 * Real.pi) else 0 := fun j ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [mul_add]
      · simp [hji]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, mul_add, Complex.exp_add]
  have hexp1 : Complex.exp (-Complex.I * ((k i : ℂ) * (2 * Real.pi))) = 1 := by
    have heq :
        -Complex.I * ((k i : ℂ) * (2 * Real.pi)) = (-k i : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp1, mul_one]

/-- Every Fourier basis mode `fourierBasis k` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_fourierBasis {d : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (fourierBasis k) := by
  have hlin : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin d) ↦ -Complex.I * ∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) := by
    refine contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul ?_)
    exact Complex.ofRealCLM.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).contDiff)
  exact Complex.contDiff_exp.comp hlin

/-- Truncated complex Fourier spectral expansion `∑_{k ∈ {-N,…,N}^d} c_k exp(-i k · x)`
(`(3.12)`). -/
@[expose]
noncomputable def fourierTruncSum {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ fourierModes d N, c k * fourierBasis k x

/-- Real-part physical-space field reconstructed from truncated Fourier coefficients `c`. -/
@[expose]
noncomputable def realFourierTruncSum {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fourierTruncSum N c x).re

theorem fourierTruncSum_def {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierTruncSum N c x = ∑ k ∈ fourierModes d N, c k * fourierBasis k x := rfl

theorem realFourierTruncSum_def {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    realFourierTruncSum N c x = (fourierTruncSum N c x).re := rfl

/-- Hermitian conjugate symmetry `c (-k) = star (c k)` characterizing real-valued Fourier
representations. -/
def IsHermitianModes {d : ℕ} (c : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ k : Fin d → ℤ, c (-k) = star (c k)

@[simp, grind =]
theorem isHermitianModes_iff {d : ℕ} {c : (Fin d → ℤ) → ℂ} :
    IsHermitianModes c ↔ ∀ k : Fin d → ℤ, c (-k) = star (c k) := Iff.rfl

/-- For Hermitian modal coefficients (`c (-k) = star (c k)`), the truncated Fourier sum
`fourierTruncSum N c x` has zero imaginary part everywhere, hence equals
`(realFourierTruncSum N c x : ℂ)`. -/
theorem fourierTruncSum_im_eq_zero_of_hermitian {d : ℕ} (N : ℕ) {c : (Fin d → ℤ) → ℂ}
    (hc : IsHermitianModes c) (x : EuclideanSpace ℝ (Fin d)) :
    (fourierTruncSum N c x).im = 0 := by
  have hconj : star (fourierTruncSum N c x) = fourierTruncSum N c x := by
    rw [fourierTruncSum, star_sum]
    have hbij :
        (∑ k ∈ fourierModes d N, star (c k * fourierBasis k x)) =
          ∑ k ∈ fourierModes d N, star (c (-k) * fourierBasis (-k) x) :=
      Finset.sum_bijective (fun k : Fin d → ℤ ↦ -k)
        ⟨fun a b hab ↦ neg_inj.mp hab, fun b ↦ ⟨-b, neg_neg b⟩⟩
        (fun k ↦ ⟨fun hk ↦ neg_mem_fourierModes hk, fun hk ↦ by
          simpa using neg_mem_fourierModes hk⟩)
        (fun _ _ ↦ by simp)
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', hc k, fourierBasis_neg, star_star, star_star]
  have him : -(fourierTruncSum N c x).im = (fourierTruncSum N c x).im := by
    simpa [RCLike.star_def] using congr_arg Complex.im hconj
  linarith

/-- For Hermitian modal coefficients, `fourierTruncSum N c x = (realFourierTruncSum N c x : ℂ)`. -/
theorem fourierTruncSum_eq_ofReal_of_hermitian {d : ℕ} (N : ℕ) {c : (Fin d → ℤ) → ℂ}
    (hc : IsHermitianModes c) (x : EuclideanSpace ℝ (Fin d)) :
    fourierTruncSum N c x = (realFourierTruncSum N c x : ℂ) :=
  Complex.ext rfl (by simpa using fourierTruncSum_im_eq_zero_of_hermitian N hc x)

/-- `realFourierTruncSum N c` is coordinatewise `2π`-periodic for all `N` and `c`. -/
theorem isTwoPiPeriodic_realFourierTruncSum {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ) :
    IsTwoPiPeriodic (realFourierTruncSum N c) := by
  rw [isTwoPiPeriodic_iff, isBoxPeriodic_iff]
  intro i x
  simp only [realFourierTruncSum, fourierTruncSum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [isBoxPeriodic_iff.mp (isTwoPiPeriodic_iff.mp (isTwoPiPeriodic_fourierBasis k)) i x]

/-- `realFourierTruncSum N c` is smooth (`ContDiff ℝ ∞`) for all `N` and `c`. -/
theorem contDiff_realFourierTruncSum {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ) :
    ContDiff ℝ ∞ (realFourierTruncSum N c) := by
  have hsum : ContDiff ℝ ∞ (fourierTruncSum N c) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_fourierBasis k)
  exact Complex.reCLM.contDiff.comp hsum

/-- Exact Laplacian eigenvalue action on a single weighted Fourier mode:
`Δ (fun x ↦ (z * fourierBasis k x).re) x = -(modeNormSq k * (z * fourierBasis k x).re)`. -/
theorem laplacian_real_fourierBasis {d : ℕ} (z : ℂ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ (z * fourierBasis k y).re) x = -(modeNormSq k * (z * fourierBasis k x).re) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    ∑ j : Fin d, (-Complex.I * (k j : ℂ)) •
      (Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j))
  have harg_eq :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ -Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) =
        L := by
    ext y
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Finset.mul_sum]
    congr 1; ext j
    ring
  have hfd_basis : ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fourierBasis k) ((fourierBasis k y) • L) y := fun y ↦ by
    have h1 : HasFDerivAt (fun w ↦ Complex.exp (L w)) (Complex.exp (L y) • L) y :=
      (Complex.hasDerivAt_exp (L y)).comp_hasFDerivAt y L.hasFDerivAt
    have hfn : (fun w ↦ Complex.exp (L w)) = fourierBasis k := by
      ext w
      rw [fourierBasis, congr_fun harg_eq w]
    have hval : Complex.exp (L y) = fourierBasis k y := congr_fun hfn y
    rw [hfn, hval] at h1
    exact h1
  have hfd1 : ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun w ↦ (z * fourierBasis k w).re)
        (Complex.reCLM.comp ((z * fourierBasis k y) • L)) y := fun y ↦ by
    have hmul : HasFDerivAt (fun w ↦ z * fourierBasis k w)
        ((z * fourierBasis k y) • L) y := by
      simpa [smul_smul, mul_assoc] using (hfd_basis y).const_mul z
    exact Complex.reCLM.hasFDerivAt.comp y hmul
  let S : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
    (ContinuousLinearMap.lsmul ℝ ℂ).flip L
  have hfd2 :
      HasFDerivAt (fderiv ℝ fun w ↦ (z * fourierBasis k w).re)
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℂ ℝ Complex.reCLM).comp
          (S.comp ((z * fourierBasis k x) • L))) x := by
    rw [show (fderiv ℝ fun w ↦ (z * fourierBasis k w).re) =
        fun w ↦ Complex.reCLM.comp (S (z * fourierBasis k w)) from
      funext fun w ↦ (hfd1 w).fderiv]
    have hmul : HasFDerivAt (fun w ↦ z * fourierBasis k w)
        ((z * fourierBasis k x) • L) x := by
      simpa [smul_smul, mul_assoc] using (hfd_basis x).const_mul z
    exact (Complex.reCLM.compL ℝ (EuclideanSpace ℝ (Fin d)) ℂ ℝ).hasFDerivAt.comp x
      (S.hasFDerivAt.comp x hmul)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
    hfd2.differentiableAt, modeNormSq]
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hclm : HasFDerivAt
      (fun y ↦ fderiv ℝ (fun w ↦ (z * fourierBasis k w).re) y
        (EuclideanSpace.basisFun (Fin d) ℝ j))
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℂ ℝ Complex.reCLM).comp
        (S.comp ((z * fourierBasis k x) • L))).flip (EuclideanSpace.basisFun (Fin d) ℝ j)) x := by
    simpa using hfd2.clm_apply (hasFDerivAt_const ((EuclideanSpace.basisFun (Fin d) ℝ) j) x)
  rw [hclm.fderiv, ContinuousLinearMap.flip_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, S,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_apply,
    Complex.reCLM_apply, smul_eq_mul]
  have hLe : L (EuclideanSpace.basisFun (Fin d) ℝ j) = -Complex.I * (k j : ℂ) := by
    simp [L, sum_apply, smul_apply, EuclideanSpace.basisFun_apply, apply_ite]
  rw [hLe]
  have hcoeff :
      ((z * fourierBasis k x) * (-Complex.I * (k j : ℂ))) * (-Complex.I * (k j : ℂ)) =
        -(((k j : ℝ) ^ 2 : ℝ) : ℂ) * (z * fourierBasis k x) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (k j : ℂ) ^ 2 * (z * fourierBasis k x) * hI
  rw [hcoeff, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]

/-- **Exact Laplacian spectral action on truncated Fourier expansions**:
`Δ (realFourierTruncSum N c) x = -realFourierTruncSum N (fun k ↦ (modeNormSq k : ℂ) * c k) x`. -/
theorem laplacian_realFourierTruncSum {d : ℕ} (N : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (realFourierTruncSum N c) x =
      -realFourierTruncSum N (fun k ↦ (modeNormSq k : ℂ) * c k) x := by
  have hsum_fn : realFourierTruncSum N c =
      ∑ k ∈ fourierModes d N, fun y ↦ (c k * fourierBasis k y).re := by
    ext y; simp [realFourierTruncSum, fourierTruncSum]
  have hc2 : ∀ k ∈ fourierModes d N, ContDiff ℝ 2 (fun y ↦ (c k * fourierBasis k y).re) :=
    fun k _ ↦ (Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_fourierBasis k))).of_le
      (by norm_num)
  have hlap_sum : ∀ s : Finset (Fin d → ℤ),
      (∀ k ∈ s, ContDiff ℝ 2 (fun y ↦ (c k * fourierBasis k y).re)) →
      Δ (∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re) x =
        ∑ k ∈ s, Δ (fun y ↦ (c k * fourierBasis k y).re) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have hf0 : DifferentiableAt ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) x := by
        have : fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext y v; simp
        rw [this]; exact differentiableAt_const 0
      rw [Finset.sum_empty,
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf0]
      simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ← ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)]
      have ha2 : ContDiff ℝ 2 (fun y ↦ (c a * fourierBasis a y).re) :=
        hs a (Finset.mem_insert_self a s)
      have hs2 : ContDiff ℝ 2 (∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re) := by
        have hfn : (∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re) =
            fun y ↦ ∑ k ∈ s, (c k * fourierBasis k y).re := by ext y; simp
        rw [hfn]
        exact ContDiff.sum fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have hdf_a : Differentiable ℝ (fderiv ℝ (fun y ↦ (c a * fourierBasis a y).re)) :=
        (ha2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      have hdf_s : Differentiable ℝ (fderiv ℝ (∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re)) :=
        (hs2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      have hdf_as :
          Differentiable ℝ (fderiv ℝ ((fun y ↦ (c a * fourierBasis a y).re) +
            ∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re)) :=
        ((ha2.add hs2).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
          (hdf_as x),
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
          (hdf_a x),
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
          (hdf_s x),
        ← Finset.sum_add_distrib]
      congr 1; ext j
      have hfd_eq :
          fderiv ℝ ((fun y ↦ (c a * fourierBasis a y).re) +
            ∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re) =
          fderiv ℝ (fun y ↦ (c a * fourierBasis a y).re) +
            fderiv ℝ (∑ k ∈ s, fun y ↦ (c k * fourierBasis k y).re) :=
        funext fun y ↦ fderiv_fun_add
          ((ha2.differentiable (by norm_num)) y)
          ((hs2.differentiable (by norm_num)) y)
      rw [hfd_eq]
      have h1 : DifferentiableAt ℝ
          (fun y ↦ fderiv ℝ (fun w ↦ (c a * fourierBasis a w).re) y
            (EuclideanSpace.basisFun (Fin d) ℝ j)) x :=
        ((hdf_a x).clm_apply (differentiableAt_const _))
      have h2 : DifferentiableAt ℝ
          (fun y ↦ fderiv ℝ (∑ k ∈ s, fun w ↦ (c k * fourierBasis k w).re) y
            (EuclideanSpace.basisFun (Fin d) ℝ j)) x :=
        ((hdf_s x).clm_apply (differentiableAt_const _))
      exact congr_arg (· (EuclideanSpace.basisFun (Fin d) ℝ j)) (fderiv_fun_add h1 h2)
  rw [hsum_fn, hlap_sum (fourierModes d N) hc2,
    realFourierTruncSum, fourierTruncSum, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [laplacian_real_fourierBasis, mul_assoc, Complex.re_ofReal_mul]

/-! ### Decoupled spectral Helmholtz/Poisson solvers (`(3.13)`, `(3.14)`) -/

/-- Diagonal spectral symbol `τ (αₖ / δt) + S₂ / ε² + S₁ |m|²` for the phase-field Helmholtz
equation `(3.13)`. -/
@[expose]
noncomputable def spectralPhaseSymbol {d : ℕ} (τ : ℝ) (k : ℕ) (δt ε S₁ S₂ : ℝ)
    (m : Fin d → ℤ) : ℝ :=
  τ * bdfAlpha k / δt + S₂ / ε ^ 2 + S₁ * modeNormSq m

/-- Diagonal spectral symbol `(αₖ / δt) + D |m|²` for the temperature Helmholtz equation
`(3.14)`. -/
@[expose]
noncomputable def spectralHeatSymbol {d : ℕ} (k : ℕ) (δt D : ℝ) (m : Fin d → ℤ) : ℝ :=
  bdfAlpha k / δt + D * modeNormSq m

theorem spectralPhaseSymbol_def {d : ℕ} (τ : ℝ) (k : ℕ) (δt ε S₁ S₂ : ℝ) (m : Fin d → ℤ) :
    spectralPhaseSymbol τ k δt ε S₁ S₂ m =
      τ * bdfAlpha k / δt + S₂ / ε ^ 2 + S₁ * modeNormSq m := by rfl

theorem spectralHeatSymbol_def {d : ℕ} (k : ℕ) (δt D : ℝ) (m : Fin d → ℤ) :
    spectralHeatSymbol k δt D m = bdfAlpha k / δt + D * modeNormSq m := by rfl

/-- `spectralPhaseSymbol` is strictly positive for `0 < τ`, `0 < δt`, `0 ≤ S₁`, and `0 ≤ S₂`. -/
theorem spectralPhaseSymbol_pos {d : ℕ} {τ δt S₁ S₂ : ℝ} (k : ℕ) (ε : ℝ)
    (hτ : 0 < τ) (hδt : 0 < δt) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (m : Fin d → ℤ) :
    0 < spectralPhaseSymbol τ k δt ε S₁ S₂ m := by
  rw [spectralPhaseSymbol]
  have h1 : 0 < τ * bdfAlpha k / δt := div_pos (mul_pos hτ (bdfAlpha_pos k)) hδt
  have h2 : 0 ≤ S₂ / ε ^ 2 := div_nonneg hS₂ (sq_nonneg ε)
  have h3 : 0 ≤ S₁ * modeNormSq m := mul_nonneg hS₁ (modeNormSq_nonneg m)
  linarith

/-- `spectralHeatSymbol` is strictly positive for `0 < δt` and `0 ≤ D`. -/
theorem spectralHeatSymbol_pos {d : ℕ} {δt D : ℝ} (k : ℕ)
    (hδt : 0 < δt) (hD : 0 ≤ D) (m : Fin d → ℤ) :
    0 < spectralHeatSymbol k δt D m := by
  rw [spectralHeatSymbol]
  have h1 : 0 < bdfAlpha k / δt := div_pos (bdfAlpha_pos k) hδt
  have h2 : 0 ≤ D * modeNormSq m := mul_nonneg hD (modeNormSq_nonneg m)
  linarith

/-- Mode-by-mode spectral solution `rhs m / spectralPhaseSymbol ... m` of `(3.13)`. -/
@[expose]
noncomputable def spectralPhaseCoeff {d : ℕ} (τ : ℝ) (k : ℕ) (δt ε S₁ S₂ : ℝ)
    (rhs : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  rhs m / (spectralPhaseSymbol τ k δt ε S₁ S₂ m : ℂ)

/-- Mode-by-mode spectral solution `rhs m / spectralHeatSymbol ... m` of `(3.14)`. -/
@[expose]
noncomputable def spectralHeatCoeff {d : ℕ} (k : ℕ) (δt D : ℝ)
    (rhs : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  rhs m / (spectralHeatSymbol k δt D m : ℂ)

/-- `spectralPhaseCoeff` solves `(3.13)` mode-by-mode whenever `spectralPhaseSymbol ≠ 0`. -/
theorem spectralPhaseCoeff_eq_iff {d : ℕ} {τ δt ε S₁ S₂ : ℝ} {k : ℕ}
    (hpos : ∀ m : Fin d → ℤ, spectralPhaseSymbol τ k δt ε S₁ S₂ m ≠ 0)
    (hatPhi rhs : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    (spectralPhaseSymbol τ k δt ε S₁ S₂ m : ℂ) * hatPhi m = rhs m ↔
      hatPhi m = spectralPhaseCoeff τ k δt ε S₁ S₂ rhs m := by
  have hc : (spectralPhaseSymbol τ k δt ε S₁ S₂ m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpos m)
  rw [spectralPhaseCoeff, eq_div_iff hc, mul_comm]

/-- `spectralHeatCoeff` solves `(3.14)` mode-by-mode whenever `spectralHeatSymbol ≠ 0`. -/
theorem spectralHeatCoeff_eq_iff {d : ℕ} {δt D : ℝ} {k : ℕ}
    (hpos : ∀ m : Fin d → ℤ, spectralHeatSymbol k δt D m ≠ 0)
    (hatU rhs : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    (spectralHeatSymbol k δt D m : ℂ) * hatU m = rhs m ↔
      hatU m = spectralHeatCoeff k δt D rhs m := by
  have hc : (spectralHeatSymbol k δt D m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpos m)
  rw [spectralHeatCoeff, eq_div_iff hc, mul_comm]

/-- `spectralPhaseCoeff` preserves Hermitian conjugate symmetry (`c (-m) = star (c m)`), so the
reconstructed field `realFourierTruncSum` represents the exact complex Fourier sum with zero
imaginary residual. -/
theorem isHermitianModes_spectralPhaseCoeff {d : ℕ} (τ : ℝ) (k : ℕ) (δt ε S₁ S₂ : ℝ)
    {rhs : (Fin d → ℤ) → ℂ} (hrhs : IsHermitianModes rhs) :
    IsHermitianModes (spectralPhaseCoeff τ k δt ε S₁ S₂ rhs) := by
  intro m
  have hsym : spectralPhaseSymbol τ k δt ε S₁ S₂ (-m) = spectralPhaseSymbol τ k δt ε S₁ S₂ m := by
    simp [spectralPhaseSymbol]
  rw [spectralPhaseCoeff, spectralPhaseCoeff, hsym, hrhs m, RCLike.star_def, map_div₀,
    Complex.conj_ofReal]

/-- `spectralHeatCoeff` preserves Hermitian conjugate symmetry (`c (-m) = star (c m)`). -/
theorem isHermitianModes_spectralHeatCoeff {d : ℕ} (k : ℕ) (δt D : ℝ)
    {rhs : (Fin d → ℤ) → ℂ} (hrhs : IsHermitianModes rhs) :
    IsHermitianModes (spectralHeatCoeff k δt D rhs) := by
  intro m
  have hsym : spectralHeatSymbol k δt D (-m) = spectralHeatSymbol k δt D m := by
    simp [spectralHeatSymbol]
  rw [spectralHeatCoeff, spectralHeatCoeff, hsym, hrhs m, RCLike.star_def, map_div₀,
    Complex.conj_ofReal]

/-- **Exact equivalence between the spectral Helmholtz system `(3.13)` and the linear
spatial PDE operator on truncated Fourier space**: if `hatPhi` satisfies `(3.13)` on
`fourierModes d N`, then `φ̄_N = realFourierTruncSum N hatPhi` solves
`τ (αₖ / δt) φ̄_N - S₁ Δ φ̄_N + (S₂ / ε²) φ̄_N = realFourierTruncSum N rhs` everywhere. -/
theorem spectralPhase_pde_of_modal {d N k : ℕ} {τ δt ε S₁ S₂ : ℝ}
    {hatPhi rhs : (Fin d → ℤ) → ℂ}
    (hmodal : ∀ m ∈ fourierModes d N,
      (spectralPhaseSymbol τ k δt ε S₁ S₂ m : ℂ) * hatPhi m = rhs m)
    (x : EuclideanSpace ℝ (Fin d)) :
    τ * (bdfAlpha k / δt) * realFourierTruncSum N hatPhi x -
        S₁ * Δ (realFourierTruncSum N hatPhi) x +
        S₂ / ε ^ 2 * realFourierTruncSum N hatPhi x =
      realFourierTruncSum N rhs x := by
  rw [laplacian_realFourierTruncSum]
  simp only [realFourierTruncSum, fourierTruncSum, Complex.re_sum, Finset.mul_sum, mul_neg,
    sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h1 := congr_arg Complex.re (congr_arg (· * fourierBasis m x) (hmodal m hm))
  rw [← h1]
  have hlin : ((spectralPhaseSymbol τ k δt ε S₁ S₂ m : ℂ) * hatPhi m) * fourierBasis m x =
      (τ * bdfAlpha k / δt : ℝ) * (hatPhi m * fourierBasis m x) +
        (S₂ / ε ^ 2 : ℝ) * (hatPhi m * fourierBasis m x) +
        S₁ * (((modeNormSq m : ℂ) * hatPhi m) * fourierBasis m x) := by
    rw [spectralPhaseSymbol]
    push_cast
    ring
  rw [hlin]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- **Exact equivalence between the spectral temperature Helmholtz system `(3.14)` and
the linear spatial PDE operator on truncated Fourier space**: if `hatU` satisfies `(3.14)`
on `fourierModes d N`, then `ū_N = realFourierTruncSum N hatU` solves
`(αₖ / δt) ū_N - D Δ ū_N = realFourierTruncSum N rhs` everywhere. -/
theorem spectralHeat_pde_of_modal {d N k : ℕ} {δt D : ℝ}
    {hatU rhs : (Fin d → ℤ) → ℂ}
    (hmodal : ∀ m ∈ fourierModes d N,
      (spectralHeatSymbol k δt D m : ℂ) * hatU m = rhs m)
    (x : EuclideanSpace ℝ (Fin d)) :
    (bdfAlpha k / δt) * realFourierTruncSum N hatU x -
        D * Δ (realFourierTruncSum N hatU) x =
      realFourierTruncSum N rhs x := by
  rw [laplacian_realFourierTruncSum]
  simp only [realFourierTruncSum, fourierTruncSum, Complex.re_sum, Finset.mul_sum, mul_neg,
    sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h1 := congr_arg Complex.re (congr_arg (· * fourierBasis m x) (hmodal m hm))
  rw [← h1]
  have hlin : ((spectralHeatSymbol k δt D m : ℂ) * hatU m) * fourierBasis m x =
      (bdfAlpha k / δt : ℝ) * (hatU m * fourierBasis m x) +
        D * (((modeNormSq m : ℂ) * hatU m) * fourierBasis m x) := by
    rw [spectralHeatSymbol]
    push_cast
    ring
  rw [hlin]
  simp only [Complex.add_re, Complex.re_ofReal_mul]

/-! ### Fully discrete energy dissipation and stability (Theorem 3.2) -/

private lemma integrableOn_realFourierTruncSum_sq {d N : ℕ} (c : (Fin d → ℤ) → ℂ) :
    IntegrableOn (fun x ↦ (realFourierTruncSum N c x) ^ 2) (periodicCube d) := by
  have hcont : Continuous fun x ↦ (realFourierTruncSum N c x) ^ 2 :=
    (contDiff_realFourierTruncSum N c).continuous.pow 2
  exact hcont.continuousOn.integrableOn_of_subset_isCompact
    (isBounded_periodicCube d).isCompact_closure (measurableSet_periodicCube d) subset_closure
    (isBounded_periodicCube d).measure_lt_top.ne

private lemma integrableOn_grad_realFourierTruncSum_sq {d N : ℕ} (c : (Fin d → ℤ) → ℂ) :
    IntegrableOn (fun x ↦ ‖∇ (realFourierTruncSum N c) x‖ ^ 2) (periodicCube d) := by
  have hc2 : ContDiff ℝ 2 (realFourierTruncSum N c) :=
    (contDiff_realFourierTruncSum N c).of_le (by norm_num)
  have hcont_grad : Continuous fun x ↦ ∇ (realFourierTruncSum N c) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hc2.fderiv_right (m := 1) le_rfl).continuous
  have hcont : Continuous fun x ↦ ‖∇ (realFourierTruncSum N c) x‖ ^ 2 :=
    hcont_grad.norm.pow 2
  exact hcont.continuousOn.integrableOn_of_subset_isCompact
    (isBounded_periodicCube d).isCompact_closure (measurableSet_periodicCube d) subset_closure
    (isBounded_periodicCube d).measure_lt_top.ne

private lemma integrableOn_doubleWell_realFourierTruncSum {d N : ℕ} (ε : ℝ)
    (c : (Fin d → ℤ) → ℂ) :
    IntegrableOn (fun x ↦ doubleWell ε (realFourierTruncSum N c x)) (periodicCube d) := by
  have hdw : Continuous (doubleWell ε) :=
    show Continuous fun r ↦ doubleWell ε r by simp_rw [doubleWell_def]; fun_prop
  have hcont : Continuous fun x ↦ doubleWell ε (realFourierTruncSum N c x) :=
    hdw.comp (contDiff_realFourierTruncSum N c).continuous
  exact hcont.continuousOn.integrableOn_of_subset_isCompact
    (isBounded_periodicCube d).isCompact_closure (measurableSet_periodicCube d) subset_closure
    (isBounded_periodicCube d).measure_lt_top.ne

private lemma integrableOn_surface_thermal_spectral_fourfold {d N : ℕ} (σ ε lam K : ℝ)
    (cPhi cU : (Fin d → ℤ) → ℂ) :
    IntegrableOn
      (fun x ↦
        surfaceDensity (anisotropyFourfold σ) (∇ (realFourierTruncSum N cPhi) x) +
          lam / (2 * ε * K) * (realFourierTruncSum N cU x) ^ 2)
      (periodicCube d) := by
  have hcont_sd : Continuous (surfaceDensity (d := d) (anisotropyFourfold σ)) :=
    continuous_iff_continuousAt.mpr fun g ↦ (hasGradientAt_surfaceDensity_fourfold σ g).continuousAt
  have hc2 : ContDiff ℝ 2 (realFourierTruncSum N cPhi) :=
    (contDiff_realFourierTruncSum N cPhi).of_le (by norm_num)
  have hcont_grad : Continuous fun x ↦ ∇ (realFourierTruncSum N cPhi) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hc2.fderiv_right (m := 1) le_rfl).continuous
  have hcont : Continuous fun x ↦
      surfaceDensity (anisotropyFourfold σ) (∇ (realFourierTruncSum N cPhi) x) +
        lam / (2 * ε * K) * (realFourierTruncSum N cU x) ^ 2 :=
    (hcont_sd.comp hcont_grad).add
      (continuous_const.mul ((contDiff_realFourierTruncSum N cU).continuous.pow 2))
  exact hcont.continuousOn.integrableOn_of_subset_isCompact
    (isBounded_periodicCube d).isCompact_closure (measurableSet_periodicCube d) subset_closure
    (isBounded_periodicCube d).measure_lt_top.ne

private lemma integrableOn_surface_thermal_spectral_2d {N β : ℕ} (σ ε lam K : ℝ)
    (cPhi cU : (Fin 2 → ℤ) → ℂ) :
    IntegrableOn
      (fun x ↦
        surfaceDensity (anisotropy2D σ β) (∇ (realFourierTruncSum N cPhi) x) +
          lam / (2 * ε * K) * (realFourierTruncSum N cU x) ^ 2)
      periodicSquare := by
  have hc2 : ContDiff ℝ 2 (realFourierTruncSum N cPhi) :=
    (contDiff_realFourierTruncSum N cPhi).of_le (by norm_num)
  have hcont_grad : Continuous fun x ↦ ∇ (realFourierTruncSum N cPhi) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      (hc2.fderiv_right (m := 1) le_rfl).continuous
  have hcont_cplx : Continuous fun g : EuclideanSpace ℝ (Fin 2) ↦ (⟨g 0, g 1⟩ : ℂ) := by
    have hfun : (fun g : EuclideanSpace ℝ (Fin 2) ↦ (⟨g 0, g 1⟩ : ℂ)) =
        fun g ↦ (g 0 : ℂ) + (g 1 : ℂ) * Complex.I := by
      ext1 g; apply Complex.ext <;> simp
    rw [hfun]
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)
  have hmeas_angle : Measurable (polarAngle2D) := by
    have hfn : polarAngle2D = fun g ↦ Complex.arg ⟨g 0, g 1⟩ := funext polarAngle2D_def
    rw [hfn]
    exact Complex.measurable_arg.comp hcont_cplx.measurable
  have hmeas_aniso : Measurable (anisotropy2D σ β) := by
    have hfn : anisotropy2D σ β =
        fun g ↦ if g = 0 then 1 else 1 + σ * Real.cos ((β : ℝ) * polarAngle2D g) :=
      funext (anisotropy2D_def σ β)
    rw [hfn]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.add
        (measurable_const.mul (Real.continuous_cos.measurable.comp
          (measurable_const.mul hmeas_angle))))
  have hmeas_sd :
      Measurable fun x ↦ surfaceDensity (anisotropy2D σ β) (∇ (realFourierTruncSum N cPhi) x) := by
    simp_rw [surfaceDensity_eq_half_sq_mul_norm_sq]
    exact (measurable_const.mul ((hmeas_aniso.comp hcont_grad.measurable).pow_const 2)).mul
      (hcont_grad.norm.pow 2).measurable
  have hbound :
      IntegrableOn (fun x ↦ 1 / 2 * (1 + |σ|) ^ 2 * ‖∇ (realFourierTruncSum N cPhi) x‖ ^ 2)
        periodicSquare :=
    (periodicSquare_def ▸ integrableOn_grad_realFourierTruncSum_sq cPhi).const_mul _
  have hsd : IntegrableOn
      (fun x ↦ surfaceDensity (anisotropy2D σ β) (∇ (realFourierTruncSum N cPhi) x))
      periodicSquare := by
    refine hbound.mono' hmeas_sd.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (surfaceDensity_nonneg _ _), surfaceDensity_eq_half_sq_mul_norm_sq]
    have habs : (anisotropy2D σ β (∇ (realFourierTruncSum N cPhi) x)) ^ 2 ≤ (1 + |σ|) ^ 2 := by
      rw [← sq_abs (anisotropy2D σ β _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_anisotropy2D_le σ β _) 2
    nlinarith [sq_nonneg ‖∇ (realFourierTruncSum N cPhi) x‖]
  exact hsd.add ((periodicSquare_def ▸ integrableOn_realFourierTruncSum_sq cU).const_mul _)

private lemma realFourierTruncSum_of_pointwise_mul {d N : ℕ} {a : ℝ}
    {cNew cOld : (Fin d → ℤ) → ℂ} (hupd : ∀ m, cNew m = (a : ℂ) * cOld m)
    (x : EuclideanSpace ℝ (Fin d)) :
    realFourierTruncSum N cNew x = a * realFourierTruncSum N cOld x := by
  simp only [realFourierTruncSum, fourierTruncSum, hupd, mul_assoc, ← Finset.mul_sum,
    Complex.re_ofReal_mul]

/-- **Theorem 3.2 (2D `β`-fold anisotropy, Remark 3.2(3) Step-1-independent form)**:
on `periodicSquare = (0, 2π)²`, any trajectory of `(3.15)`–`(3.18)` with `0 ≤ σ < 1`
satisfies `q_N^{n+1} ≤ q_N^n` and uniform bounds `‖∇φ_N^n‖₀² ≤ 2 C / (1 - σ)²` and
`‖u_N^n‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ` (with automatic integrability of all smooth truncated
Fourier fields; see `CoupledScheme.lean` for the full coupled `(3.13)`–`(3.18)`
formulation). -/
theorem fullDiscrete_energy_dissipation_and_stability_2d {N β k : ℕ} {σ δt τ ε lam K D : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {cPhi cU cPhiBar cUBar : ℕ → (Fin 2 → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 =
      freeEnergy periodicSquare (anisotropy2D σ β) ε lam K
        (realFourierTruncSum N (cPhi 0)) (realFourierTruncSum N (cU 0)))
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n /
            freeEnergy periodicSquare (anisotropy2D σ β) ε lam K
              (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH periodicSquare (anisotropy2D σ β) H τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))
    (hupd_phi : ∀ n m,
      cPhi (n + 1) m =
        (savEta k (savXi (qbar n)
          (freeEnergy periodicSquare (anisotropy2D σ β) ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cPhiBar n m)
    (hupd_u : ∀ n m,
      cU (n + 1) m =
        (savEta k (savXi (qbar n)
          (freeEnergy periodicSquare (anisotropy2D σ β) ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cUBar n m)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy periodicSquare (anisotropy2D σ β) ε lam K
            (realFourierTruncSum N (cPhi (n + 1))) (realFourierTruncSum N (cU (n + 1)))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n /
            freeEnergy periodicSquare (anisotropy2D σ β) ε lam K
              (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH periodicSquare (anisotropy2D σ β) H τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, gradL2NormSq periodicSquare (realFourierTruncSum N (cPhi n)) ≤
        2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n, l2NormSq periodicSquare (realFourierTruncSum N (cU n)) ≤
        (2 * ε * K / lam) * savStabilityBound k (q 0)) :=
  semiDiscrete_energy_dissipation_and_stability_2d hσ0 hσ1 hδt hτ hε hlam hK hD
    hq0 (integrableOn_surface_thermal_spectral_2d σ ε lam K (cPhi 0) (cU 0))
    (periodicSquare_def ▸ integrableOn_doubleWell_realFourierTruncSum ε (cPhi 0))
    (periodicSquare_def ▸ integrableOn_grad_realFourierTruncSum_sq (cPhi 0))
    (periodicSquare_def ▸ integrableOn_realFourierTruncSum_sq (cU 0))
    (fun n ↦ integrableOn_surface_thermal_spectral_2d σ ε lam K (cPhiBar n) (cUBar n))
    (fun n ↦ periodicSquare_def ▸ integrableOn_doubleWell_realFourierTruncSum ε (cPhiBar n))
    (fun n ↦ periodicSquare_def ▸ integrableOn_grad_realFourierTruncSum_sq (cPhiBar n))
    (fun n ↦ periodicSquare_def ▸ integrableOn_realFourierTruncSum_sq (cUBar n))
    hpred_q
    (fun n x ↦ realFourierTruncSum_of_pointwise_mul (hupd_phi n) x)
    (fun n x ↦ realFourierTruncSum_of_pointwise_mul (hupd_u n) x)
    hζ hrel_q hstab_q

/-- **Theorem 3.2 (2D fourfold anisotropy, Remark 3.2(3) Step-1-independent form)**:
on `periodicSquare = (0, 2π)²`, any trajectory of `(3.15)`–`(3.18)` with `0 ≤ σ < 1`
and fourfold anisotropy satisfies `q_N^{n+1} ≤ q_N^n` and uniform bounds
`‖∇φ_N^n‖₀² ≤ 2 C / (1 - σ)²` and `‖u_N^n‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ` (see
`CoupledScheme.lean` for the full coupled `(3.13)`–`(3.18)` formulation). -/
theorem fullDiscrete_energy_dissipation_and_stability_fourfold_2d {N k : ℕ} {σ δt τ ε lam K D : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {cPhi cU cPhiBar cUBar : ℕ → (Fin 2 → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 =
      freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
        (realFourierTruncSum N (cPhi 0)) (realFourierTruncSum N (cU 0)))
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n /
            freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
              (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH periodicSquare (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
            τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))
    (hupd_phi : ∀ n m,
      cPhi (n + 1) m =
        (savEta k (savXi (qbar n)
          (freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cPhiBar n m)
    (hupd_u : ∀ n m,
      cU (n + 1) m =
        (savEta k (savXi (qbar n)
          (freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cUBar n m)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
            (realFourierTruncSum N (cPhi (n + 1))) (realFourierTruncSum N (cU (n + 1)))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n /
            freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
              (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH periodicSquare (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
            τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, gradL2NormSq periodicSquare (realFourierTruncSum N (cPhi n)) ≤
        2 * savStabilityBound k (q 0) / (1 - σ) ^ 2) ∧
      (∀ n, l2NormSq periodicSquare (realFourierTruncSum N (cU n)) ≤
        (2 * ε * K / lam) * savStabilityBound k (q 0)) :=
  semiDiscrete_energy_dissipation_and_stability_fourfold_2d hσ0 hσ1 hδt hτ hε hlam hK hD
    hq0
    (periodicSquare_def ▸
      integrableOn_surface_thermal_spectral_fourfold σ ε lam K (cPhi 0) (cU 0))
    (periodicSquare_def ▸ integrableOn_doubleWell_realFourierTruncSum ε (cPhi 0))
    (periodicSquare_def ▸ integrableOn_grad_realFourierTruncSum_sq (cPhi 0))
    (periodicSquare_def ▸ integrableOn_realFourierTruncSum_sq (cU 0))
    (fun n ↦ periodicSquare_def ▸
      integrableOn_surface_thermal_spectral_fourfold σ ε lam K (cPhiBar n) (cUBar n))
    (fun n ↦ periodicSquare_def ▸ integrableOn_doubleWell_realFourierTruncSum ε (cPhiBar n))
    (fun n ↦ periodicSquare_def ▸ integrableOn_grad_realFourierTruncSum_sq (cPhiBar n))
    (fun n ↦ periodicSquare_def ▸ integrableOn_realFourierTruncSum_sq (cUBar n))
    hpred_q
    (fun n x ↦ realFourierTruncSum_of_pointwise_mul (hupd_phi n) x)
    (fun n x ↦ realFourierTruncSum_of_pointwise_mul (hupd_u n) x)
    hζ hrel_q hstab_q

/-- **Theorem 3.2 (3D fourfold anisotropy, Remark 3.2(3) Step-1-independent form)**:
on `periodicCube 3 = (0, 2π)³`, any trajectory of `(3.15)`–`(3.18)` with
`0 ≤ σ < 3 / 5` and fourfold anisotropy satisfies `q_N^{n+1} ≤ q_N^n` and uniform bounds
`‖∇φ_N^n‖₀² ≤ 2 C / (1 - (5 / 3) σ)²` and `‖u_N^n‖₀² ≤ (2 ε K / λ) C` for all `n : ℕ` (see
`CoupledScheme.lean` for the full coupled `(3.13)`–`(3.18)` formulation). -/
theorem fullDiscrete_energy_dissipation_and_stability_fourfold_3d {N k : ℕ} {σ δt τ ε lam K D : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 3 / 5)
    (hδt : 0 < δt) (hτ : 0 < τ) (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) (hD : 0 ≤ D)
    {cPhi cU cPhiBar cUBar : ℕ → (Fin 3 → ℤ) → ℂ} {q qbar ζ : ℕ → ℝ}
    (hq0 : q 0 =
      freeEnergy (periodicCube 3) (anisotropyFourfold σ) ε lam K
        (realFourierTruncSum N (cPhi 0)) (realFourierTruncSum N (cU 0)))
    (hpred_q : ∀ n,
      (qbar n - q n) / δt =
        -(qbar n /
            freeEnergy (periodicCube 3) (anisotropyFourfold σ) ε lam K
              (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH (periodicCube 3) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
            τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))
    (hupd_phi : ∀ n m,
      cPhi (n + 1) m =
        (savEta k (savXi (qbar n)
          (freeEnergy (periodicCube 3) (anisotropyFourfold σ) ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cPhiBar n m)
    (hupd_u : ∀ n m,
      cU (n + 1) m =
        (savEta k (savXi (qbar n)
          (freeEnergy (periodicCube 3) (anisotropyFourfold σ) ε lam K
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n)))) : ℂ) *
          cUBar n m)
    (hζ : ∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1)
    (hrel_q : ∀ n,
      q (n + 1) =
        relaxedQ (ζ n) (qbar n)
          (freeEnergy (periodicCube 3) (anisotropyFourfold σ) ε lam K
            (realFourierTruncSum N (cPhi (n + 1))) (realFourierTruncSum N (cU (n + 1)))))
    (hstab_q : ∀ n,
      (q (n + 1) - qbar n) / δt ≤
        (qbar n /
            freeEnergy (periodicCube 3) (anisotropyFourfold σ) ε lam K
              (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) *
          dissipationH (periodicCube 3) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
            τ ε lam K D
            (realFourierTruncSum N (cPhiBar n)) (realFourierTruncSum N (cUBar n))) :
    Antitone q ∧
      (∀ n, 0 < qbar n ∧ qbar n ≤ q n ∧ q n ≤ q 0) ∧
      (∀ n, gradL2NormSq (periodicCube 3) (realFourierTruncSum N (cPhi n)) ≤
        2 * savStabilityBound k (q 0) / (1 - 5 / 3 * σ) ^ 2) ∧
      (∀ n, l2NormSq (periodicCube 3) (realFourierTruncSum N (cU n)) ≤
        (2 * ε * K / lam) * savStabilityBound k (q 0)) :=
  semiDiscrete_energy_dissipation_and_stability_fourfold_3d hσ0 hσ1 hδt hτ hε hlam hK hD
    hq0 (integrableOn_surface_thermal_spectral_fourfold σ ε lam K (cPhi 0) (cU 0))
    (integrableOn_doubleWell_realFourierTruncSum ε (cPhi 0))
    (integrableOn_grad_realFourierTruncSum_sq (cPhi 0))
    (integrableOn_realFourierTruncSum_sq (cU 0))
    (fun n ↦ integrableOn_surface_thermal_spectral_fourfold σ ε lam K (cPhiBar n) (cUBar n))
    (fun n ↦ integrableOn_doubleWell_realFourierTruncSum ε (cPhiBar n))
    (fun n ↦ integrableOn_grad_realFourierTruncSum_sq (cPhiBar n))
    (fun n ↦ integrableOn_realFourierTruncSum_sq (cUBar n))
    hpred_q
    (fun n x ↦ realFourierTruncSum_of_pointwise_mul (hupd_phi n) x)
    (fun n x ↦ realFourierTruncSum_of_pointwise_mul (hupd_u n) x)
    hζ hrel_q hstab_q

/-! ### Concrete smooth `2π`-periodic non-vacuity witness (Examples 4.1–4.2) -/

/-- Exact initial phase-field profile `φ₀(x, y) = sin(x) cos(y)` from Examples 4.1–4.2. -/
@[expose]
noncomputable def exampleProfilePhi0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) * Real.cos (x 1)

/-- Exact initial temperature profile `u₀(x, y) = cos(x) sin(y)` from Examples 4.1–4.2. -/
@[expose]
noncomputable def exampleProfileU0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (x 0) * Real.sin (x 1)

theorem exampleProfilePhi0_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleProfilePhi0 x = Real.sin (x 0) * Real.cos (x 1) := rfl

theorem exampleProfileU0_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleProfileU0 x = Real.cos (x 0) * Real.sin (x 1) := rfl

/-- `exampleProfilePhi0` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_exampleProfilePhi0 : ContDiff ℝ ∞ exampleProfilePhi0 :=
  (Real.contDiff_sin.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff).mul
    (Real.contDiff_cos.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff)

/-- `exampleProfileU0` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_exampleProfileU0 : ContDiff ℝ ∞ exampleProfileU0 :=
  (Real.contDiff_cos.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff).mul
    (Real.contDiff_sin.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff)

/-- `exampleProfilePhi0` is coordinatewise `2π`-periodic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTwoPiPeriodic_exampleProfilePhi0 : IsTwoPiPeriodic exampleProfilePhi0 := by
  rw [isTwoPiPeriodic_iff, isBoxPeriodic_iff]
  intro i x
  fin_cases i
  · simp [exampleProfilePhi0, PiLp.add_apply, Real.sin_add_two_pi]
  · simp [exampleProfilePhi0, PiLp.add_apply, Real.cos_add_two_pi]

/-- `exampleProfileU0` is coordinatewise `2π`-periodic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTwoPiPeriodic_exampleProfileU0 : IsTwoPiPeriodic exampleProfileU0 := by
  rw [isTwoPiPeriodic_iff, isBoxPeriodic_iff]
  intro i x
  fin_cases i
  · simp [exampleProfileU0, PiLp.add_apply, Real.cos_add_two_pi]
  · simp [exampleProfileU0, PiLp.add_apply, Real.sin_add_two_pi]

/-- Non-degeneracy of the Examples 4.1–4.2 initial state on `periodicSquare = (0, 2π)²`: for every
`σ ∈ ℝ` and `0 < ε`, `0 < lam`, `0 < K`, the shifted free energy satisfies
`1 < freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K exampleProfilePhi0 exampleProfileU0`.
-/
theorem one_lt_freeEnergy_exampleProfile (σ : ℝ) {ε lam K : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hK : 0 < K) :
    1 < freeEnergy periodicSquare (anisotropyFourfold σ) ε lam K
      exampleProfilePhi0 exampleProfileU0 := by
  rw [freeEnergy_def]
  suffices hpos :
      0 < ∫ x in periodicSquare,
        (surfaceDensity (anisotropyFourfold σ) (∇ exampleProfilePhi0 x) +
          lam / (2 * ε * K) * (exampleProfileU0 x) ^ 2 +
          doubleWell ε (exampleProfilePhi0 x)) by linarith
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    surfaceDensity (anisotropyFourfold σ) (∇ exampleProfilePhi0 x) +
      lam / (2 * ε * K) * (exampleProfileU0 x) ^ 2 +
      doubleWell ε (exampleProfilePhi0 x)
  have hcont_sd : Continuous (surfaceDensity (d := 2) (anisotropyFourfold σ)) :=
    continuous_iff_continuousAt.mpr fun g ↦ (hasGradientAt_surfaceDensity_fourfold σ g).continuousAt
  have hcont_dw : Continuous (doubleWell ε) :=
    show Continuous fun r ↦ doubleWell ε r by simp_rw [doubleWell_def]; fun_prop
  have hc2_phi : ContDiff ℝ 2 exampleProfilePhi0 :=
    contDiff_exampleProfilePhi0.of_le (by norm_num)
  have hcont_grad_phi : Continuous fun x ↦ ∇ exampleProfilePhi0 x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      (hc2_phi.fderiv_right (m := 1) le_rfl).continuous
  have hcont_f : Continuous f :=
    ((hcont_sd.comp hcont_grad_phi).add
      (continuous_const.mul (contDiff_exampleProfileU0.continuous.pow 2))).add
      (hcont_dw.comp contDiff_exampleProfilePhi0.continuous)
  have hint_f : IntegrableOn f periodicSquare :=
    hcont_f.continuousOn.integrableOn_of_subset_isCompact
      (periodicSquare_def ▸ isBounded_periodicCube 2).isCompact_closure measurableSet_periodicSquare
      subset_closure (periodicSquare_def ▸ isBounded_periodicCube 2).measure_lt_top.ne
  let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi / 2, Real.pi / 2]
  have hx₀_mem : x₀ ∈ periodicSquare := by
    rw [periodicSquare_def, mem_periodicCube]
    intro i; fin_cases i
    · refine ⟨by simp [x₀, Real.pi_pos], ?_⟩
      simp [x₀]; linarith [Real.pi_pos]
    · refine ⟨by simp [x₀, Real.pi_pos], ?_⟩
      simp [x₀]; linarith [Real.pi_pos]
  have hfx₀_pos : 0 < f x₀ := by
    have hphi_x0 : exampleProfilePhi0 x₀ = 0 := by
      simp [exampleProfilePhi0, x₀, Real.cos_pi_div_two]
    have hu_x0 : exampleProfileU0 x₀ = 0 := by
      simp [exampleProfileU0, x₀, Real.cos_pi_div_two]
    have hdw_x0 : 0 < doubleWell ε (exampleProfilePhi0 x₀) := by
      rw [hphi_x0, doubleWell_def]
      positivity
    have hsd_x0 : 0 ≤ surfaceDensity (anisotropyFourfold σ) (∇ exampleProfilePhi0 x₀) :=
      surfaceDensity_nonneg _ _
    dsimp [f]
    rw [hu_x0]
    linarith
  have hopen : IsOpen (periodicSquare ∩ {x | 0 < f x}) := by
    rw [periodicSquare_def, periodicCube_def, periodicBox_def]
    exact ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (PiLp.continuous_ofLp 2 _)).inter (isOpen_lt continuous_const hcont_f)
  have hmeas_pos : 0 < volume.restrict periodicSquare {x | 0 < f x} := by
    rw [Measure.restrict_apply' measurableSet_periodicSquare, Set.inter_comm]
    exact hopen.measure_pos volume ⟨x₀, hx₀_mem, hfx₀_pos⟩
  exact (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp [f]
      have h1 := surfaceDensity_nonneg (anisotropyFourfold σ) (∇ exampleProfilePhi0 x)
      have h2 : 0 ≤ lam / (2 * ε * K) * (exampleProfileU0 x) ^ 2 := by positivity
      have h3 := doubleWell_nonneg ε (exampleProfilePhi0 x)
      linarith) hint_f).mpr (lt_of_lt_of_le hmeas_pos (measure_mono fun x hx ↦ ne_of_gt hx))

/-- **Joint non-vacuity witness for Theorem 3.1**: starting from the non-trivial smooth
$2\pi$-periodic initial state `(exampleProfilePhi0, exampleProfileU0)` on `periodicSquare` with
parameters from Example 4.2 (`τ = 4000, ε = 1, lam = 1, D = 1, K = 1 / 100, σ = 1 / 20`), there
exist trajectories `(φ, u, q, φ̄, ū, q̄, ζ)` satisfying all hypotheses of
`semiDiscrete_energy_dissipation_and_stability_fourfold_2d` with `1 < q 0`. -/
theorem exists_nonvacuous_semiDiscrete_trajectory {k : ℕ} {δt : ℝ} (hδt : 0 < δt) :
    ∃ (φ u φbar ubar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (q qbar ζ : ℕ → ℝ),
      1 < q 0 ∧
      q 0 = freeEnergy periodicSquare (anisotropyFourfold (1 / 20)) 1 1 (1 / 100) (φ 0) (u 0) ∧
      (∀ n,
        (qbar n - q n) / δt =
          -(qbar n /
              freeEnergy periodicSquare (anisotropyFourfold (1 / 20)) 1 1 (1 / 100)
                (φbar n) (ubar n)) *
            dissipationH periodicSquare (anisotropyFourfold (1 / 20))
              (anisotropyFourfoldGrad (1 / 20)) 4000 1 1 (1 / 100) 1 (φbar n) (ubar n)) ∧
      (∀ n x,
        φ (n + 1) x =
          savEta k (savXi (qbar n)
            (freeEnergy periodicSquare (anisotropyFourfold (1 / 20)) 1 1 (1 / 100)
              (φbar n) (ubar n))) * φbar n x) ∧
      (∀ n x,
        u (n + 1) x =
          savEta k (savXi (qbar n)
            (freeEnergy periodicSquare (anisotropyFourfold (1 / 20)) 1 1 (1 / 100)
              (φbar n) (ubar n))) * ubar n x) ∧
      (∀ n, ζ n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n,
        q (n + 1) =
          relaxedQ (ζ n) (qbar n)
            (freeEnergy periodicSquare (anisotropyFourfold (1 / 20)) 1 1 (1 / 100)
              (φ (n + 1)) (u (n + 1)))) ∧
      (∀ n,
        (q (n + 1) - qbar n) / δt ≤
          (qbar n /
              freeEnergy periodicSquare (anisotropyFourfold (1 / 20)) 1 1 (1 / 100)
                (φbar n) (ubar n)) *
            dissipationH periodicSquare (anisotropyFourfold (1 / 20))
              (anisotropyFourfoldGrad (1 / 20)) 4000 1 1 (1 / 100) 1 (φbar n) (ubar n)) := by
  let σ : ℝ := 1 / 20
  let m := anisotropyFourfold (d := 2) σ
  let H := anisotropyFourfoldGrad (d := 2) σ
  let φbar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ exampleProfilePhi0
  let ubar : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ exampleProfileU0
  let Ebar : ℝ := freeEnergy periodicSquare m 1 1 (1 / 100) exampleProfilePhi0 exampleProfileU0
  let Hbar : ℝ := dissipationH periodicSquare m H 4000 1 1 (1 / 100) 1
    exampleProfilePhi0 exampleProfileU0
  have hEbar_pos : 0 < Ebar :=
    freeEnergy_pos periodicSquare m zero_le_one zero_le_one (by norm_num) _ _
  have hHbar_nonneg : 0 ≤ Hbar :=
    dissipationH_nonneg periodicSquare m H (by norm_num) zero_le_one zero_le_one
      (by norm_num) zero_le_one _ _
  let stepFn : ℝ → ℝ := fun qn ↦
    let qb := predictorBarQ δt qn Ebar Hbar
    let η := savEta k (savXi qb Ebar)
    let Enew := freeEnergy periodicSquare m 1 1 (1 / 100)
      (fun x ↦ η * exampleProfilePhi0 x) (fun x ↦ η * exampleProfileU0 x)
    relaxedQ (selectZeta δt qb Ebar Hbar Enew) qb Enew
  let q : ℕ → ℝ := Nat.rec Ebar (fun _ qn ↦ stepFn qn)
  let qbar : ℕ → ℝ := fun n ↦ predictorBarQ δt (q n) Ebar Hbar
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    Nat.rec exampleProfilePhi0 fun n _ x ↦ savEta k (savXi (qbar n) Ebar) * φbar n x
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    Nat.rec exampleProfileU0 fun n _ x ↦ savEta k (savXi (qbar n) Ebar) * ubar n x
  let ζ : ℕ → ℝ := fun n ↦
    selectZeta δt (qbar n) Ebar Hbar
      (freeEnergy periodicSquare m 1 1 (1 / 100) (φ (n + 1)) (u (n + 1)))
  have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by
    induction n with
    | zero => exact hEbar_pos.le
    | succ n ih =>
      change 0 ≤ stepFn (q n)
      dsimp only [stepFn]
      have hqb : 0 ≤ qbar n := predictorBarQ_nonneg hδt hEbar_pos hHbar_nonneg ih
      exact (relaxedQ_nonneg_of_predictor hδt hEbar_pos hHbar_nonneg
        (predictorBarQ_satisfies hδt hEbar_pos hHbar_nonneg)
        (selectZeta_mem_Icc hδt hqb hEbar_pos hHbar_nonneg) ih
        (freeEnergy_pos periodicSquare m zero_le_one zero_le_one (by norm_num) _ _).le).2
  refine ⟨φ, u, φbar, ubar, q, qbar, ζ, ?_, rfl, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_,
    fun _ ↦ rfl, ?_⟩
  · exact one_lt_freeEnergy_exampleProfile (1 / 20) zero_lt_one zero_lt_one (by norm_num)
  · intro n
    exact predictorBarQ_satisfies hδt hEbar_pos hHbar_nonneg
  · intro n
    exact selectZeta_mem_Icc hδt
      (predictorBarQ_nonneg hδt hEbar_pos hHbar_nonneg (hq_nonneg n)) hEbar_pos hHbar_nonneg
  · intro n
    exact relaxedQ_selectZeta_satisfies hδt
      (predictorBarQ_nonneg hδt hEbar_pos hHbar_nonneg (hq_nonneg n)) hEbar_pos hHbar_nonneg

end Papers.arxiv_2310_10506

end
