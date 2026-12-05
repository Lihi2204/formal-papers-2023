module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02269.IntegrationByParts

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Quantitative Upper and Lower Bounds and Strong RWA Convergence

Formalizes Appendix Sections 2.1 and 2.2 of Burgarth–Facchi–Hillier–Ligabò (`arXiv:2301.02269v1`):
- Spectral fractional-power operators `N^{1/2}`, `(N + 1)^{1/2}`, `(N + 2)^{1/2}`,
  `((N + 1)(N + 2))^{1/2}`, `((N + 2)(N + 3))^{1/2}`, and `(N - 1)_+^{1/2}` via `diagSpinBosonOp`.
- Total excitation conservation `[H₂, 𝒩] = 0`, `U₂(t)† N U₂(t) = N + (P_+ - U₂(t)† P_+ U₂(t))`,
  and Jaynes–Cummings 2×2 block conservation bounds for functions of `N` along `U₂(t)`.
- Exact commutator expansion `X(t) = S₂₁(t) H₂ - H₁(t) S₂₁(t)` (`eq:Xt`) and norm estimates
  for `S₂₁(t) U₂(t) Ψ` (`estact`) and `X(s) U₂(s) Ψ` (`boundXt`).
- Theorem `upperbound` (upper bound on `‖(U₂(t) - U₁(t)) Ψ‖` for `Ψ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`),
  Theorem `approxim` / Eq. `eq:main` (strong convergence `e^{-i t H_RWA} Ψ - e^{-i t H} Ψ → 0`
  uniformly on compact time intervals as `ω → +∞` at fixed detuning `Δ = Ω - ω`, and as `λ → 0`
  at fixed `ω > 0, Ω`), and the Section 2.2 Lower Bound Theorem for `0 ≤ t ≤ π / ω`.

All results are proved under standard Lean axioms.

## Main declarations

- **Spectral number-power operators**:
  - `Papers.arxiv_2301_02269.numberSqrtOp`,
    `Papers.arxiv_2301_02269.numberAddOneSqrtOp`,
    `Papers.arxiv_2301_02269.numberAddTwoSqrtOp`,
    `Papers.arxiv_2301_02269.numberAddOneTwoSqrtOp`,
    `Papers.arxiv_2301_02269.numberAddTwoThreeSqrtOp`,
    `Papers.arxiv_2301_02269.numberSubOnePosSqrtOp`
- **Conservation & norm estimates**:
  - `Papers.arxiv_2301_02269.H2Core_comm_NtotCoreOp`,
    `Papers.arxiv_2301_02269.re_inner_numberOp_U2_eq`,
    `Papers.arxiv_2301_02269.norm_S21Core_coreU2Flow_le`,
    `Papers.arxiv_2301_02269.norm_S21Core_coreU2Flow_ge`,
    `Papers.arxiv_2301_02269.XCore_eq`,
    `Papers.arxiv_2301_02269.norm_XCore_coreU2Flow_le`
- **Main Section 2.1 & 2.2 theorems**:
  - `Papers.arxiv_2301_02269.upper_bound`,
    `Papers.arxiv_2301_02269.upper_bound_evol`,
    `Papers.arxiv_2301_02269.rwa_tendstoUniformlyOn_freq`,
    `Papers.arxiv_2301_02269.rwa_tendstoUniformlyOn_coupling`,
    `Papers.arxiv_2301_02269.lower_bound`,
    `Papers.arxiv_2301_02269.lower_bound_evol`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Main text, Eq. `eq:main` (`lines 312–314`): strong convergence as `g → 0`.
- Appendix, Section 2.1, Theorem (`upperbound`, `approxim`, `lines 544–662`): upper bound on
  `ℂ² ⊗ 𝓢(ℝ, ℂ)` and uniform strong convergence on compact time sets.
- Appendix, Section 2.2, Theorem (`lines 666–713`): lower bound on `0 ≤ t ≤ π / ω`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. Spectral Fractional-Power Operators of `N = I ⊗ a† a` -/

/-- Spectral square root `N^{1/2}` of the bosonic number operator `numberOp`. -/
noncomputable def numberSqrtOp : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (p.2 : ℝ))

/-- Spectral operator `(N + 1)^{1/2}` on `SpinBosonH`. -/
noncomputable def numberAddOneSqrtOp : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt ((p.2 : ℝ) + 1))

/-- Spectral operator `(N + 2)^{1/2}` on `SpinBosonH`. -/
noncomputable def numberAddTwoSqrtOp : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt ((p.2 : ℝ) + 2))

/-- Spectral operator `((N + 1)(N + 2))^{1/2}` on `SpinBosonH`. -/
noncomputable def numberAddOneTwoSqrtOp : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2)))

/-- Spectral operator `((N + 2)(N + 3))^{1/2}` on `SpinBosonH`. -/
noncomputable def numberAddTwoThreeSqrtOp : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (((p.2 : ℝ) + 2) * ((p.2 : ℝ) + 3)))

/-- Spectral operator `(N - 1)_+^{1/2}` (square root of the positive part of `N - 1`). -/
noncomputable def numberSubOnePosSqrtOp : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (max ((p.2 : ℝ) - 1) 0))

theorem numberSqrtOp_def :
    numberSqrtOp = diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (p.2 : ℝ)) := by rfl

theorem numberAddOneSqrtOp_def :
    numberAddOneSqrtOp = diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt ((p.2 : ℝ) + 1)) := by rfl

theorem numberAddTwoSqrtOp_def :
    numberAddTwoSqrtOp = diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt ((p.2 : ℝ) + 2)) := by rfl

theorem numberAddOneTwoSqrtOp_def :
    numberAddOneTwoSqrtOp =
      diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) := by rfl

theorem numberAddTwoThreeSqrtOp_def :
    numberAddTwoThreeSqrtOp =
      diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (((p.2 : ℝ) + 2) * ((p.2 : ℝ) + 3))) := by rfl

theorem numberSubOnePosSqrtOp_def :
    numberSubOnePosSqrtOp =
      diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (max ((p.2 : ℝ) - 1) 0)) := by rfl

private theorem linearPMap_eval_of_eq {A B : SpinBosonH →ₗ.[ℂ] SpinBosonH} (hAB : A = B)
    {x : SpinBosonH} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  cases hAB; rfl

private theorem norm_linearPMap_of_eq {A B : SpinBosonH →ₗ.[ℂ] SpinBosonH} (hAB : A = B)
    {x : SpinBosonH} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    ‖A ⟨x, hxA⟩‖ = ‖B ⟨x, hxB⟩‖ :=
  congrArg norm (linearPMap_eval_of_eq hAB hxA hxB)

private theorem e₁_eq_single : e₁ = EuclideanSpace.single 0 (1 : ℂ) := by
  ext i; fin_cases i <;> simp

private theorem e₂_eq_single : e₂ = EuclideanSpace.single 1 (1 : ℂ) := by
  ext i; fin_cases i <;> simp

private theorem fockHilbertBasis_repr_coreToHilbert_zero (Φ : SpinBosonCore) (n : ℕ) :
    fockHilbertBasis.repr (coreToHilbert Φ) (0, n) =
      ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (coreProdEquiv Φ).1⟫_ℂ := by
  rw [fockHilbertBasis_repr_apply, fockState_def, ← e₁_eq_single]
  conv_lhs => rw [spinBosonCore_decomp Φ, map_add, coreToHilbert_tmul, coreToHilbert_tmul]
  simp only [inner_add_right, TensorProduct.inner_tmul, inner_e₁_e₂, zero_mul, add_zero]
  have h1 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_e₁]; norm_num
  rw [h1, one_mul]

private theorem fockHilbertBasis_repr_coreToHilbert_one (Φ : SpinBosonCore) (n : ℕ) :
    fockHilbertBasis.repr (coreToHilbert Φ) (1, n) =
      ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (coreProdEquiv Φ).2⟫_ℂ := by
  rw [fockHilbertBasis_repr_apply, fockState_def, ← e₂_eq_single]
  conv_lhs => rw [spinBosonCore_decomp Φ, map_add, coreToHilbert_tmul, coreToHilbert_tmul]
  simp only [inner_add_right, TensorProduct.inner_tmul, inner_e₂_e₁, zero_mul, zero_add]
  have h2 : ⟪e₂, e₂⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_e₂]; norm_num
  rw [h2, one_mul]

private theorem summable_fin2_prod_iff {f : Fin 2 × ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    Summable f ↔ Summable (fun n : ℕ ↦ f (0, n)) ∧ Summable (fun n : ℕ ↦ f (1, n)) := by
  rw [summable_prod_of_nonneg hf]
  constructor
  · intro ⟨h0, _⟩
    exact ⟨h0 0, h0 1⟩
  · intro ⟨h0, h1⟩
    refine ⟨fun j ↦ by fin_cases j <;> assumption, ?_⟩
    exact hasSum_fintype _ |>.summable

/-- Any polynomial-growth diagonal operator `diagSpinBosonOp Λ` contains `schwartzCore` in its
domain. -/
theorem coreToHilbert_mem_diagSpinBosonOp_domain_of_poly {Λ : Fin 2 × ℕ → ℝ} {C : ℝ} {K : ℕ}
    (hΛ : ∀ p : Fin 2 × ℕ, |Λ p| ≤ C * ((p.2 : ℝ) + 1) ^ K) (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ (diagSpinBosonOp Λ).domain := by
  rw [mem_diagSpinBosonOp_domain_iff, summable_fin2_prod_iff (fun _ ↦ by positivity)]
  have hbranch (j : Fin 2) (ψ : 𝓢(ℝ, ℂ))
      (hrepr : ∀ n, fockHilbertBasis.repr (coreToHilbert Φ) (j, n) =
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) :
      Summable (fun n : ℕ ↦
        (Λ (j, n)) ^ 2 * ‖⟪fockState (j, n).1 (j, n).2, coreToHilbert Φ⟫_ℂ‖ ^ 2) := by
    have hdom : Summable (fun n : ℕ ↦
        (C ^ 2 * ‖toL2CLM ψ‖) *
          (((n : ℝ) + 1) ^ (2 * K) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖)) :=
      (summable_nat_pow_mul_norm_inner_toL2CLM ψ (2 * K)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    have hinner : ⟪fockState (j, n).1 (j, n).2, coreToHilbert Φ⟫_ℂ =
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
      rw [← fockHilbertBasis_repr_apply, hrepr n]
    rw [hinner, ← sq_abs (Λ (j, n))]
    have hΛsq : |Λ (j, n)| ^ 2 ≤ C ^ 2 * ((n : ℝ) + 1) ^ (2 * K) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hΛ (j, n)) 2
      simpa only [mul_pow, ← pow_mul, mul_comm K 2] using h1
    have hcs : ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤ ‖toL2CLM ψ‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (TauCeti.hermiteFunctionLp ℂ n) (toL2CLM ψ)
      have hnorm : ‖TauCeti.hermiteFunctionLp ℂ n‖ = 1 := by
        have horth := (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 n
        rwa [TauCeti.coe_hermiteHilbertBasis] at horth
      rwa [hnorm, one_mul] at h
    calc |Λ (j, n)| ^ 2 * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2
        ≤ (C ^ 2 * ((n : ℝ) + 1) ^ (2 * K)) *
            (‖toL2CLM ψ‖ * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖) := by
          rw [sq (‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖)]
          exact mul_le_mul hΛsq (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
            (by positivity) (by positivity)
      _ = C ^ 2 * ‖toL2CLM ψ‖ *
            (((n : ℝ) + 1) ^ (2 * K) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖) := by ring
  exact ⟨hbranch 0 (coreProdEquiv Φ).1 (fockHilbertBasis_repr_coreToHilbert_zero Φ),
    hbranch 1 (coreProdEquiv Φ).2 (fockHilbertBasis_repr_coreToHilbert_one Φ)⟩

theorem coreToHilbert_mem_numberSqrtOp_domain (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ numberSqrtOp.domain := by
  rw [numberSqrtOp_def]
  refine coreToHilbert_mem_diagSpinBosonOp_domain_of_poly (C := 1) (K := 1) (fun p ↦ ?_) Φ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one, Real.sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) p.2]

theorem coreToHilbert_mem_numberAddOneSqrtOp_domain (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ numberAddOneSqrtOp.domain := by
  rw [numberAddOneSqrtOp_def]
  refine coreToHilbert_mem_diagSpinBosonOp_domain_of_poly (C := 1) (K := 1) (fun p ↦ ?_) Φ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one, Real.sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) p.2]

theorem coreToHilbert_mem_numberAddTwoSqrtOp_domain (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ numberAddTwoSqrtOp.domain := by
  rw [numberAddTwoSqrtOp_def]
  refine coreToHilbert_mem_diagSpinBosonOp_domain_of_poly (C := 2) (K := 1) (fun p ↦ ?_) Φ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_one, Real.sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) p.2]

theorem coreToHilbert_mem_numberAddOneTwoSqrtOp_domain (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ numberAddOneTwoSqrtOp.domain := by
  rw [numberAddOneTwoSqrtOp_def]
  refine coreToHilbert_mem_diagSpinBosonOp_domain_of_poly (C := 2) (K := 1) (fun p ↦ ?_) Φ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_one, Real.sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) p.2]

theorem coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ numberAddTwoThreeSqrtOp.domain := by
  rw [numberAddTwoThreeSqrtOp_def]
  refine coreToHilbert_mem_diagSpinBosonOp_domain_of_poly (C := 3) (K := 1) (fun p ↦ ?_) Φ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_one, Real.sqrt_le_left (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) p.2]

theorem coreToHilbert_mem_numberSubOnePosSqrtOp_domain (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ numberSubOnePosSqrtOp.domain := by
  rw [numberSubOnePosSqrtOp_def]
  refine coreToHilbert_mem_diagSpinBosonOp_domain_of_poly (C := 1) (K := 1) (fun p ↦ ?_) Φ
  rw [abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one, Real.sqrt_le_left (by positivity)]
  have h1 : max ((p.2 : ℝ) - 1) 0 ≤ (p.2 : ℝ) + 1 :=
    max_le (by linarith) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) p.2]

private theorem norm_diagSpinBosonOp_fockCore (Λ : Fin 2 × ℕ → ℝ) (hΛ : ∀ p, 0 ≤ Λ p)
    (j : Fin 2) (n : ℕ) (hmem : coreToHilbert (fockCore j n) ∈ (diagSpinBosonOp Λ).domain) :
    ‖diagSpinBosonOp Λ ⟨coreToHilbert (fockCore j n), hmem⟩‖ = Λ (j, n) := by
  have hpt : (⟨coreToHilbert (fockCore j n), hmem⟩ : (diagSpinBosonOp Λ).domain) =
      ⟨fockState j n, fockState_mem_diagSpinBosonOp_domain Λ j n⟩ :=
    Subtype.ext (coreToHilbert_fockCore j n)
  rw [hpt, diagSpinBosonOp_fockState, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hΛ (j, n)), norm_fockState, mul_one]

theorem norm_numberAddTwoSqrtOp_fockCore (j : Fin 2) (n : ℕ) :
    ‖numberAddTwoSqrtOp
      ⟨coreToHilbert (fockCore j n), coreToHilbert_mem_numberAddTwoSqrtOp_domain _⟩‖ =
      Real.sqrt ((n : ℝ) + 2) := by
  have hmem : coreToHilbert (fockCore j n) ∈
      (diagSpinBosonOp fun p : Fin 2 × ℕ ↦ Real.sqrt ((p.2 : ℝ) + 2)).domain := by
    rw [← numberAddTwoSqrtOp_def]; exact coreToHilbert_mem_numberAddTwoSqrtOp_domain _
  exact (norm_linearPMap_of_eq numberAddTwoSqrtOp_def _ hmem).trans
    (norm_diagSpinBosonOp_fockCore _ (fun _ ↦ Real.sqrt_nonneg _) j n hmem)

theorem norm_numberAddTwoThreeSqrtOp_fockCore (j : Fin 2) (n : ℕ) :
    ‖numberAddTwoThreeSqrtOp
      ⟨coreToHilbert (fockCore j n), coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain _⟩‖ =
      Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hmem : coreToHilbert (fockCore j n) ∈
      (diagSpinBosonOp fun p : Fin 2 × ℕ ↦
        Real.sqrt (((p.2 : ℝ) + 2) * ((p.2 : ℝ) + 3))).domain := by
    rw [← numberAddTwoThreeSqrtOp_def]; exact coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain _
  exact (norm_linearPMap_of_eq numberAddTwoThreeSqrtOp_def _ hmem).trans
    (norm_diagSpinBosonOp_fockCore _ (fun _ ↦ Real.sqrt_nonneg _) j n hmem)

theorem norm_numberSubOnePosSqrtOp_fockCore (j : Fin 2) (n : ℕ) :
    ‖numberSubOnePosSqrtOp
      ⟨coreToHilbert (fockCore j n), coreToHilbert_mem_numberSubOnePosSqrtOp_domain _⟩‖ =
      Real.sqrt (max ((n : ℝ) - 1) 0) := by
  have hmem : coreToHilbert (fockCore j n) ∈
      (diagSpinBosonOp fun p : Fin 2 × ℕ ↦ Real.sqrt (max ((p.2 : ℝ) - 1) 0)).domain := by
    rw [← numberSubOnePosSqrtOp_def]; exact coreToHilbert_mem_numberSubOnePosSqrtOp_domain _
  exact (norm_linearPMap_of_eq numberSubOnePosSqrtOp_def _ hmem).trans
    (norm_diagSpinBosonOp_fockCore _ (fun _ ↦ Real.sqrt_nonneg _) j n hmem)

private theorem summable_diagSpinBosonOp_split {Λ : Fin 2 × ℕ → ℝ}
    {Ψ : SpinBosonH} (hΨ : Ψ ∈ (diagSpinBosonOp Λ).domain) :
    Summable (fun p : Fin 2 × ℕ ↦ (Λ p) ^ 2 * ‖fockHilbertBasis.repr Ψ p‖ ^ 2) ∧
    Summable (fun n : ℕ ↦ (Λ (0, n)) ^ 2 * ‖fockHilbertBasis.repr Ψ (0, n)‖ ^ 2) ∧
    Summable (fun n : ℕ ↦ (Λ (1, n)) ^ 2 * ‖fockHilbertBasis.repr Ψ (1, n)‖ ^ 2) := by
  have hsum : Summable (fun p : Fin 2 × ℕ ↦
      (Λ p) ^ 2 * ‖fockHilbertBasis.repr Ψ p‖ ^ 2) := by
    have h0 := (mem_diagSpinBosonOp_domain_iff Λ Ψ).mp hΨ
    simpa only [← fockHilbertBasis_repr_apply] using h0
  exact ⟨hsum, (summable_fin2_prod_iff (fun _ ↦ by positivity)).mp hsum⟩

private theorem norm_sq_diagSpinBosonOp_split {Λ : Fin 2 × ℕ → ℝ}
    {Ψ : SpinBosonH} (hΨ : Ψ ∈ (diagSpinBosonOp Λ).domain) :
    ‖diagSpinBosonOp Λ ⟨Ψ, hΨ⟩‖ ^ 2 =
      (∑' n : ℕ, (Λ (0, n)) ^ 2 * ‖fockHilbertBasis.repr Ψ (0, n)‖ ^ 2) +
        (∑' n : ℕ, (Λ (1, n)) ^ 2 * ‖fockHilbertBasis.repr Ψ (1, n)‖ ^ 2) := by
  have hsum0 := (mem_diagSpinBosonOp_domain_iff Λ Ψ).mp hΨ
  obtain ⟨h0, h1⟩ := (summable_fin2_prod_iff (fun _ ↦ by positivity)).mp hsum0
  have hbranch : ∀ j : Fin 2,
      Summable (fun n : ℕ ↦ (Λ (j, n)) ^ 2 * ‖⟪fockState j n, Ψ⟫_ℂ‖ ^ 2) :=
    fun j ↦ by fin_cases j <;> assumption
  have htp := hsum0.tsum_prod' hbranch
  have htf :
      (∑' j : Fin 2, ∑' n : ℕ, (Λ (j, n)) ^ 2 * ‖⟪fockState j n, Ψ⟫_ℂ‖ ^ 2) =
        ∑ j : Fin 2, ∑' n : ℕ, (Λ (j, n)) ^ 2 * ‖⟪fockState j n, Ψ⟫_ℂ‖ ^ 2 :=
    tsum_fintype _
  dsimp only at htp
  rw [norm_sq_diagSpinBosonOp_eq_tsum, htp, htf, Fin.sum_univ_two]
  simp only [fockHilbertBasis_repr_apply]

/-- `RWA_22_12_31_arXiv7.tex:562`: `‖(I ⊗ a) Ψ‖ = ‖N^{1/2} Ψ‖` on `SpinBosonCore`. -/
theorem norm_annihilCoreOp_eq_numberSqrtOp (Φ : SpinBosonCore) :
    ‖coreToHilbert (annihilCoreOp Φ)‖ =
      ‖numberSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberSqrtOp_domain Φ⟩‖ := by
  have hsq : ‖coreToHilbert (annihilCoreOp Φ)‖ ^ 2 =
      ‖numberSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberSqrtOp_domain Φ⟩‖ ^ 2 := by
    have h1 := coreToHilbert_norm_sq_annihilCoreOp Φ
    have hnum : coreToHilbert Φ ∈ numberOp.domain :=
      (core_le_numberOp).1 (coreToHilbert_mem_schwartzCore Φ)
    have hnum_diag : coreToHilbert Φ ∈ (diagSpinBosonOp numberEig).domain :=
      numberOp_def ▸ hnum
    have hsqrt_diag : coreToHilbert Φ ∈
        (diagSpinBosonOp fun p : Fin 2 × ℕ ↦ Real.sqrt (p.2 : ℝ)).domain :=
      numberSqrtOp_def ▸ coreToHilbert_mem_numberSqrtOp_domain Φ
    have hval : numberOp ⟨coreToHilbert Φ, hnum⟩ = coreToHilbert (numberCoreOp Φ) := by
      have h := core_le_numberOp.2
        (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
        (y := ⟨coreToHilbert Φ, hnum⟩) rfl
      rw [← h, liftCorePMap_coreToHilbert]
    rw [h1, ← hval, linearPMap_eval_of_eq numberOp_def hnum hnum_diag,
      re_inner_diagSpinBosonOp_eq_tsum numberEig ⟨coreToHilbert Φ, hnum_diag⟩,
      norm_linearPMap_of_eq numberSqrtOp_def _ hsqrt_diag,
      norm_sq_diagSpinBosonOp_eq_tsum _ ⟨coreToHilbert Φ, hsqrt_diag⟩]
    congr 1; ext p
    rw [numberEig_apply, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [norm_nonneg (coreToHilbert (annihilCoreOp Φ)),
    norm_nonneg (numberSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberSqrtOp_domain Φ⟩)]

/-- `RWA_22_12_31_arXiv7.tex:565`: `‖(I ⊗ a†) Ψ‖ = ‖(N + 1)^{1/2} Ψ‖` on `SpinBosonCore`. -/
theorem norm_createCoreOp_eq_numberAddOneSqrtOp (Φ : SpinBosonCore) :
    ‖coreToHilbert (createCoreOp Φ)‖ =
      ‖numberAddOneSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddOneSqrtOp_domain Φ⟩‖ := by
  have hsq : ‖coreToHilbert (createCoreOp Φ)‖ ^ 2 =
      ‖numberAddOneSqrtOp
        ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddOneSqrtOp_domain Φ⟩‖ ^ 2 := by
    have h1 := coreToHilbert_norm_sq_createCoreOp Φ
    have hnum : coreToHilbert Φ ∈ numberOp.domain :=
      (core_le_numberOp).1 (coreToHilbert_mem_schwartzCore Φ)
    have hnum_diag : coreToHilbert Φ ∈ (diagSpinBosonOp numberEig).domain :=
      numberOp_def ▸ hnum
    have hadd1_diag : coreToHilbert Φ ∈
        (diagSpinBosonOp fun p : Fin 2 × ℕ ↦ Real.sqrt ((p.2 : ℝ) + 1)).domain :=
      numberAddOneSqrtOp_def ▸ coreToHilbert_mem_numberAddOneSqrtOp_domain Φ
    have hval : numberOp ⟨coreToHilbert Φ, hnum⟩ = coreToHilbert (numberCoreOp Φ) := by
      have h := core_le_numberOp.2
        (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
        (y := ⟨coreToHilbert Φ, hnum⟩) rfl
      rw [← h, liftCorePMap_coreToHilbert]
    have htsum_one : ∑' p : Fin 2 × ℕ, ‖⟪fockState p.1 p.2, coreToHilbert Φ⟫_ℂ‖ ^ 2 =
        ‖coreToHilbert Φ‖ ^ 2 := by
      simpa only [coe_fockHilbertBasis] using
        (fockHilbertBasis.hasSum_norm_sq_inner (coreToHilbert Φ)).tsum_eq
    rw [h1, ← hval, linearPMap_eval_of_eq numberOp_def hnum hnum_diag,
      re_inner_diagSpinBosonOp_eq_tsum numberEig ⟨coreToHilbert Φ, hnum_diag⟩, ← htsum_one,
      norm_linearPMap_of_eq numberAddOneSqrtOp_def _ hadd1_diag,
      norm_sq_diagSpinBosonOp_eq_tsum _ ⟨coreToHilbert Φ, hadd1_diag⟩]
    have hs1 : Summable (fun p : Fin 2 × ℕ ↦
        numberEig p * ‖⟪fockState p.1 p.2, coreToHilbert Φ⟫_ℂ‖ ^ 2) := by
      have h0 := (mem_diagSpinBosonOp_domain_iff (fun p : Fin 2 × ℕ ↦
          Real.sqrt (p.2 : ℝ)) (coreToHilbert Φ)).mp
        (numberSqrtOp_def ▸ coreToHilbert_mem_numberSqrtOp_domain Φ)
      exact h0.congr fun p ↦ by rw [Real.sq_sqrt (Nat.cast_nonneg _), numberEig_apply]
    have hs2 : Summable (fun p : Fin 2 × ℕ ↦
        ‖⟪fockState p.1 p.2, coreToHilbert Φ⟫_ℂ‖ ^ 2) := by
      simpa only [coe_fockHilbertBasis] using
        (fockHilbertBasis.hasSum_norm_sq_inner (coreToHilbert Φ)).summable
    rw [← hs1.tsum_add hs2]
    congr 1; ext p
    rw [numberEig_apply, Real.sq_sqrt (by positivity)]; ring
  nlinarith [norm_nonneg (coreToHilbert (createCoreOp Φ)),
    norm_nonneg (numberAddOneSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddOneSqrtOp_domain Φ⟩)]

/-! ### 2. Excitation Conservation and Jaynes–Cummings Block Bounds -/

/-- Conservation law `[H₂, 𝒩] = 0` on `SpinBosonCore` (`RWA_22_12_31_arXiv7.tex:569`). -/
theorem H2Core_comm_NtotCoreOp (lam Δ : ℝ) (Φ : SpinBosonCore) :
    H2Core lam Δ (NtotCoreOp Φ) = NtotCoreOp (H2Core lam Δ Φ) := by
  have haN (ψ : 𝓢(ℝ, ℂ)) : annihilCLM (numberCLM ψ) = numberCLM (annihilCLM ψ) + annihilCLM ψ := by
    rw [numberCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h := annihilCLM_createCLM_sub (annihilCLM ψ)
    exact eq_add_of_sub_eq' h
  have hcN (ψ : 𝓢(ℝ, ℂ)) : createCLM (numberCLM ψ) + createCLM ψ = numberCLM (createCLM ψ) := by
    rw [numberCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h := congrArg createCLM (annihilCLM_createCLM_sub ψ)
    rw [map_sub] at h
    exact (eq_add_of_sub_eq' h).symm
  refine TensorProduct.inductionOn
    (motive := fun Ξ ↦ H2Core lam Δ (NtotCoreOp Ξ) = NtotCoreOp (H2Core lam Δ Ξ)) Φ
    (fun v ψ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  rw [euclidean_fin2_decomp v, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul']
  simp only [map_add, map_smul]
  refine congrArg₂ (· + ·) (congrArg (v 0 • ·) ?_) (congrArg (v 1 • ·) ?_)
  · simp only [NtotCoreOp_tmul, H2Core_tmul, projPlus_e₁, projPlus_e₂, sigmaZ_e₁,
      sigmaPlus_e₁, sigmaMinus_e₁, TensorProduct.zero_tmul, zero_add,
      map_add, map_smul, ← hcN ψ, TensorProduct.tmul_add]
    module
  · simp only [NtotCoreOp_tmul, H2Core_tmul, projPlus_e₁, projPlus_e₂, sigmaZ_e₂,
      sigmaPlus_e₂, sigmaMinus_e₂, TensorProduct.zero_tmul, zero_add,
      add_zero, TensorProduct.neg_tmul, map_add, map_smul, map_neg, haN ψ, TensorProduct.tmul_add]
    module

/-- Conservation identity (`RWA_22_12_31_arXiv7.tex:575`, `eqn:consN`):
`⟨U₂(t) Ψ, N U₂(t) Ψ⟩ = ⟨Ψ, N Ψ⟩ + ⟨Ψ, P_+ Ψ⟩ - ⟨U₂(t) Ψ, P_+ U₂(t) Ψ⟩`. -/
theorem re_inner_numberOp_U2_eq (lam Δ t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ numberOp.domain)
    (hUΨ : U2 lam Δ t Ψ ∈ numberOp.domain) :
    RCLike.re ⟪U2 lam Δ t Ψ, numberOp ⟨U2 lam Δ t Ψ, hUΨ⟩⟫_ℂ =
      RCLike.re ⟪Ψ, numberOp ⟨Ψ, hΨ⟩⟫_ℂ +
        (RCLike.re ⟪Ψ, boundedSpinOp projPlus Ψ⟫_ℂ -
          RCLike.re ⟪U2 lam Δ t Ψ, boundedSpinOp projPlus (U2 lam Δ t Ψ)⟫_ℂ) := by
  have hdom : NtotOp.domain = numberOp.domain := by
    rw [NtotOp_eq_numberOp_add_projPlus, LinearPMap.addBounded_domain]
  have hNΨ : Ψ ∈ NtotOp.domain := hdom.symm ▸ hΨ
  have hNUΨ : U2 lam Δ t Ψ ∈ NtotOp.domain := hdom.symm ▸ hUΨ
  have hcons := re_inner_NtotOp_evolH2 lam Δ t ⟨Ψ, hNΨ⟩
  have hNtot_eq : ∀ {Φ : SpinBosonH} (hN : Φ ∈ NtotOp.domain) (hnum : Φ ∈ numberOp.domain),
      NtotOp ⟨Φ, hN⟩ = numberOp ⟨Φ, hnum⟩ + boundedSpinOp projPlus Φ := by
    intro Φ hN hnum
    have hadd : Φ ∈ (numberOp.addBounded (boundedSpinOp projPlus)).domain := by
      rw [LinearPMap.addBounded_domain]; exact hnum
    exact (linearPMap_eval_of_eq NtotOp_eq_numberOp_add_projPlus hN hadd).trans
      (LinearPMap.addBounded_apply numberOp (boundedSpinOp projPlus) ⟨Φ, hadd⟩)
  have h1 := hNtot_eq hNΨ hΨ
  have h2 := hNtot_eq hNUΨ hUΨ
  have hUe : evolH2 lam Δ t Ψ = U2 lam Δ t Ψ := by rw [U2_def]
  have hpt : (⟨evolH2 lam Δ t Ψ, evolH2_mem_NtotOp_domain lam Δ t hNΨ⟩ : NtotOp.domain) =
      ⟨U2 lam Δ t Ψ, hNUΨ⟩ := Subtype.ext hUe
  dsimp only at hcons
  rw [hpt, hUe, h2, h1, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re] at hcons
  simp only [RCLike.re_to_complex]
  linarith

private theorem conj_u2CoeffA (lam Δ t : ℝ) (n : ℕ) :
    starRingEnd ℂ (u2CoeffA lam Δ t n) = u2CoeffD lam Δ t (n + 1) := by
  rw [u2CoeffA_eq_jcBlock, u2CoeffD_succ_eq_jcBlock]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I]
  have h1 : -(-Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) =
      Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ) := by ring
  have h2 : -Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ) =
      -(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) := by ring
  rw [h1, h2]; ring

private theorem conj_u2CoeffB (lam Δ t : ℝ) (n : ℕ) :
    starRingEnd ℂ (u2CoeffB lam Δ t n) = -u2CoeffB lam Δ t n := by
  rw [u2CoeffB_eq_jcBlock]
  simp only [map_sub, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  have h1 : -(-Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) =
      Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ) := by ring
  have h2 : -Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ) =
      -(Complex.I * (t : ℂ) * (jcEigRad lam Δ n : ℂ)) := by ring
  rw [h1, h2]; ring

private theorem norm_u2CoeffA_sq_add_B_sq (lam Δ t : ℝ) (n : ℕ) :
    ‖u2CoeffA lam Δ t n‖ ^ 2 + ‖u2CoeffB lam Δ t n‖ ^ 2 = 1 := by
  have hU := norm_U2 lam Δ t (fockState 0 n)
  rw [norm_fockState] at hU
  have hsq : ‖U2 lam Δ t (fockState 0 n)‖ ^ 2 = 1 := by rw [hU, one_pow]
  rw [U2_fockState_zero] at hsq
  have horth :
      ⟪u2CoeffA lam Δ t n • fockState 0 n, u2CoeffB lam Δ t n • fockState 1 (n + 1)⟫_ℂ = 0 := by
    rw [spinBoson_inner_smul_left, spinBoson_inner_smul_right,
      (orthonormal_iff_ite.mp orthonormal_fockState) (0, n) (1, n + 1)]
    simp
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_smul, norm_smul,
    norm_fockState, norm_fockState, mul_one, mul_one] at hsq
  exact hsq

private theorem fock_block_norm_sq_U2_vacuum (lam Δ t : ℝ) (Ψ : SpinBosonH) :
    ‖fockHilbertBasis.repr (U2 lam Δ t Ψ) (1, 0)‖ ^ 2 =
      ‖fockHilbertBasis.repr Ψ (1, 0)‖ ^ 2 := by
  rw [fockHilbertBasis_repr_apply, fockHilbertBasis_repr_apply,
    ← ContinuousLinearMap.adjoint_inner_left, U2_adjoint, U2_fockState_one, u2CoeffC_zero,
    zero_smul, zero_add, spinBoson_inner_smul_left, norm_mul, RCLike.norm_conj,
    u2CoeffD_zero_eq_exp,
    show Complex.I * ((-t : ℝ) : ℂ) * ((Δ / 2 : ℝ) : ℂ) =
      Complex.I * ((((-t) * (Δ / 2) : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem fock_block_norm_sq_U2 (lam Δ t : ℝ) (Ψ : SpinBosonH) (n : ℕ) :
    ‖fockHilbertBasis.repr (U2 lam Δ t Ψ) (0, n)‖ ^ 2 +
        ‖fockHilbertBasis.repr (U2 lam Δ t Ψ) (1, n + 1)‖ ^ 2 =
      ‖fockHilbertBasis.repr Ψ (0, n)‖ ^ 2 +
        ‖fockHilbertBasis.repr Ψ (1, n + 1)‖ ^ 2 := by
  set a := u2CoeffA lam Δ (-t) n
  set b := u2CoeffB lam Δ (-t) n
  set x := fockHilbertBasis.repr Ψ (0, n)
  set y := fockHilbertBasis.repr Ψ (1, n + 1)
  have h0 : fockHilbertBasis.repr (U2 lam Δ t Ψ) (0, n) =
      starRingEnd ℂ a * x + starRingEnd ℂ b * y := by
    rw [fockHilbertBasis_repr_apply, ← ContinuousLinearMap.adjoint_inner_left, U2_adjoint,
      U2_fockState_zero]
    dsimp only
    rw [inner_add_left, spinBoson_inner_smul_left, spinBoson_inner_smul_left,
      ← fockHilbertBasis_repr_apply Ψ (0, n), ← fockHilbertBasis_repr_apply Ψ (1, n + 1)]
  have h1 : fockHilbertBasis.repr (U2 lam Δ t Ψ) (1, n + 1) =
      starRingEnd ℂ b * x + a * y := by
    rw [fockHilbertBasis_repr_apply, ← ContinuousLinearMap.adjoint_inner_left, U2_adjoint,
      U2_fockState_one]
    dsimp only
    rw [u2CoeffC_succ_eq_u2CoeffB, Nat.add_sub_cancel, ← conj_u2CoeffA,
      inner_add_left, spinBoson_inner_smul_left, spinBoson_inner_smul_left,
      RingHomCompTriple.comp_apply, RingHom.id_apply,
      ← fockHilbertBasis_repr_apply Ψ (0, n), ← fockHilbertBasis_repr_apply Ψ (1, n + 1)]
  have hnorm : Complex.normSq a + Complex.normSq b = 1 := by
    simpa only [Complex.sq_norm] using norm_u2CoeffA_sq_add_B_sq lam Δ (-t) n
  have hconjB : starRingEnd ℂ b = -b := conj_u2CoeffB lam Δ (-t) n
  have hcast : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z ↦ Complex.sq_norm z
  rw [h0, h1, hconjB, hcast, hcast, hcast, hcast]
  have hre : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦
    (Complex.mul_conj z).symm
  apply Complex.ofReal_injective
  push_cast
  rw [hre, hre, hre, hre]
  simp only [map_add, map_mul, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hconjB]
  have hnormC : a * starRingEnd ℂ a + b * (-b) = 1 := by
    rw [← hconjB, ← hre, ← hre]; exact_mod_cast hnorm
  linear_combination (x * starRingEnd ℂ x + y * starRingEnd ℂ y) * hnormC

/-- Monotone shift upper bound along `U₂(t)`: if `0 ≤ f n` is nondecreasing, then
`‖f(N)^{1/2} U₂(t) Ψ‖² ≤ ‖f(N + 1)^{1/2} Ψ‖²`. -/
private theorem norm_sq_diagSpinBosonOp_U2_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf_mono : Monotone f) (lam Δ t : ℝ) (Φ : SpinBosonCore)
    (h1 : U2 lam Δ t (coreToHilbert Φ) ∈
      (diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (f p.2))).domain)
    (h2 : coreToHilbert Φ ∈
      (diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (f (p.2 + 1)))).domain) :
    ‖diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (f p.2))
        ⟨U2 lam Δ t (coreToHilbert Φ), h1⟩‖ ^ 2 ≤
      ‖diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (f (p.2 + 1)))
        ⟨coreToHilbert Φ, h2⟩‖ ^ 2 := by
  rw [norm_sq_diagSpinBosonOp_split h1, norm_sq_diagSpinBosonOp_split h2]
  simp_rw [Real.sq_sqrt (hf0 _)]
  obtain ⟨-, hL0, hL1⟩ := summable_diagSpinBosonOp_split h1
  obtain ⟨-, hR0, hR1⟩ := summable_diagSpinBosonOp_split h2
  simp_rw [Real.sq_sqrt (hf0 _)] at hL0 hL1 hR0 hR1
  have hL1' := hL1.tsum_eq_zero_add
  have hR1' := hR1.tsum_eq_zero_add
  rw [hL1', hR1']
  have hL1_shift : Summable (fun n : ℕ ↦
      f (n + 1) * ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (1, n + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hL1
  have hR1_shift : Summable (fun n : ℕ ↦
      f (n + 1 + 1) * ‖fockHilbertBasis.repr (coreToHilbert Φ) (1, n + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hR1
  have hvac : f 0 * ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (1, 0)‖ ^ 2 ≤
      f 1 * ‖fockHilbertBasis.repr (coreToHilbert Φ) (1, 0)‖ ^ 2 := by
    rw [fock_block_norm_sq_U2_vacuum]
    exact mul_le_mul_of_nonneg_right (hf_mono (Nat.zero_le 1)) (by positivity)
  have hpair : ∑' n : ℕ,
        (f n * ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (0, n)‖ ^ 2 +
          f (n + 1) * ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (1, n + 1)‖ ^ 2) ≤
      ∑' n : ℕ,
        (f (n + 1) * ‖fockHilbertBasis.repr (coreToHilbert Φ) (0, n)‖ ^ 2 +
          f (n + 1 + 1) * ‖fockHilbertBasis.repr (coreToHilbert Φ) (1, n + 1)‖ ^ 2) := by
    refine (hL0.add hL1_shift).tsum_le_tsum (fun n ↦ ?_) (hR0.add hR1_shift)
    have hblk := fock_block_norm_sq_U2 lam Δ t (coreToHilbert Φ) n
    have hle1 : f n ≤ f (n + 1) := hf_mono (Nat.le_succ n)
    have hle2 : f (n + 1) ≤ f (n + 1 + 1) := hf_mono (Nat.le_succ (n + 1))
    set u0 := ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (0, n)‖ ^ 2
    set u1 := ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (1, n + 1)‖ ^ 2
    set v0 := ‖fockHilbertBasis.repr (coreToHilbert Φ) (0, n)‖ ^ 2
    set v1 := ‖fockHilbertBasis.repr (coreToHilbert Φ) (1, n + 1)‖ ^ 2
    calc f n * u0 + f (n + 1) * u1
        ≤ f (n + 1) * u0 + f (n + 1) * u1 := by gcongr
      _ = f (n + 1) * (u0 + u1) := by ring
      _ = f (n + 1) * (v0 + v1) := by rw [hblk]
      _ = f (n + 1) * v0 + f (n + 1) * v1 := by ring
      _ ≤ f (n + 1) * v0 + f (n + 1 + 1) * v1 := by gcongr
  rw [hL0.tsum_add hL1_shift, hR0.tsum_add hR1_shift] at hpair
  linarith

private theorem norm_diagSpinBosonOp_U2_le {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf_mono : Monotone f) (hg : ∀ n, g n = f (n + 1)) (lam Δ t : ℝ) (Φ : SpinBosonCore)
    (A₁ A₂ : SpinBosonH →ₗ.[ℂ] SpinBosonH)
    (hA₁ : A₁ = diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (f p.2)))
    (hA₂ : A₂ = diagSpinBosonOp (fun p : Fin 2 × ℕ ↦ Real.sqrt (g p.2)))
    (h1' : coreToHilbert (coreU2Flow lam Δ t Φ) ∈ A₁.domain)
    (h2' : coreToHilbert Φ ∈ A₂.domain) :
    ‖A₁ ⟨coreToHilbert (coreU2Flow lam Δ t Φ), h1'⟩‖ ≤ ‖A₂ ⟨coreToHilbert Φ, h2'⟩‖ := by
  let Λ₁ : Fin 2 × ℕ → ℝ := fun p ↦ Real.sqrt (f p.2)
  let Λ₂ : Fin 2 × ℕ → ℝ := fun p ↦ Real.sqrt (f (p.2 + 1))
  have hΛ : (fun p : Fin 2 × ℕ ↦ Real.sqrt (g p.2)) = Λ₂ := by ext p; simp [hg, Λ₂]
  have hop2 : A₂ = diagSpinBosonOp Λ₂ := hA₂.trans (congrArg diagSpinBosonOp hΛ)
  have h1 : U2 lam Δ t (coreToHilbert Φ) ∈ (diagSpinBosonOp Λ₁).domain := by
    rw [← hA₁, ← coreToHilbert_coreU2Flow]; exact h1'
  have h2 : coreToHilbert Φ ∈ (diagSpinBosonOp Λ₂).domain := by rw [← hop2]; exact h2'
  have hlhs : ‖A₁ ⟨coreToHilbert (coreU2Flow lam Δ t Φ), h1'⟩‖ =
      ‖diagSpinBosonOp Λ₁ ⟨U2 lam Δ t (coreToHilbert Φ), h1⟩‖ := by
    have hpt : (⟨coreToHilbert (coreU2Flow lam Δ t Φ), h1'⟩ : A₁.domain) =
        ⟨U2 lam Δ t (coreToHilbert Φ), coreToHilbert_coreU2Flow lam Δ t Φ ▸ h1'⟩ :=
      Subtype.ext (coreToHilbert_coreU2Flow lam Δ t Φ)
    rw [hpt]; exact norm_linearPMap_of_eq hA₁ _ h1
  have hrhs : ‖A₂ ⟨coreToHilbert Φ, h2'⟩‖ = ‖diagSpinBosonOp Λ₂ ⟨coreToHilbert Φ, h2⟩‖ :=
    norm_linearPMap_of_eq hop2 h2' h2
  have hsq := norm_sq_diagSpinBosonOp_U2_le hf0 hf_mono lam Δ t Φ h1 h2
  rw [hlhs, hrhs]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `RWA_22_12_31_arXiv7.tex:602`: `‖(N + 1)^{1/2} U₂(t) Ψ‖ ≤ ‖(N + 2)^{1/2} Ψ‖`. -/
theorem norm_numberAddOneSqrtOp_U2_le (lam Δ t : ℝ) (Φ : SpinBosonCore) :
    ‖numberAddOneSqrtOp
        ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
          coreToHilbert_mem_numberAddOneSqrtOp_domain _⟩‖ ≤
      ‖numberAddTwoSqrtOp
        ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ :=
  norm_diagSpinBosonOp_U2_le (f := fun n ↦ (n : ℝ) + 1) (g := fun n ↦ (n : ℝ) + 2)
    (fun _ ↦ by positivity) (fun _ _ h ↦ by dsimp only; gcongr)
    (fun n ↦ by push_cast; ring) lam Δ t Φ numberAddOneSqrtOp numberAddTwoSqrtOp
    numberAddOneSqrtOp_def numberAddTwoSqrtOp_def _ _

/-- `RWA_22_12_31_arXiv7.tex:645`:
`‖((N + 1)(N + 2))^{1/2} U₂(t) Ψ‖ ≤ ‖((N + 2)(N + 3))^{1/2} Ψ‖`. -/
theorem norm_numberAddOneTwoSqrtOp_U2_le (lam Δ t : ℝ) (Φ : SpinBosonCore) :
    ‖numberAddOneTwoSqrtOp
        ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
          coreToHilbert_mem_numberAddOneTwoSqrtOp_domain _⟩‖ ≤
      ‖numberAddTwoThreeSqrtOp
        ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖ :=
  norm_diagSpinBosonOp_U2_le (f := fun n ↦ ((n : ℝ) + 1) * ((n : ℝ) + 2))
    (g := fun n ↦ ((n : ℝ) + 2) * ((n : ℝ) + 3))
    (fun _ ↦ by positivity) (fun _ _ h ↦ by dsimp only; gcongr)
    (fun n ↦ by push_cast; ring) lam Δ t Φ numberAddOneTwoSqrtOp numberAddTwoThreeSqrtOp
    numberAddOneTwoSqrtOp_def numberAddTwoThreeSqrtOp_def _ _

/-- `RWA_22_12_31_arXiv7.tex:698`: `‖(N - 1)_+^{1/2} Ψ‖ ≤ ‖N^{1/2} U₂(t) Ψ‖`. -/
theorem norm_numberSubOnePosSqrtOp_le_numberSqrtOp_U2 (lam Δ t : ℝ) (Φ : SpinBosonCore) :
    ‖numberSubOnePosSqrtOp
        ⟨coreToHilbert Φ, coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ⟩‖ ≤
      ‖numberSqrtOp
        ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
          coreToHilbert_mem_numberSqrtOp_domain _⟩‖ := by
  let Λ₁ : Fin 2 × ℕ → ℝ := fun p ↦ Real.sqrt (max ((p.2 : ℝ) - 1) 0)
  let Λ₂ : Fin 2 × ℕ → ℝ := fun p ↦ Real.sqrt (p.2 : ℝ)
  have h1 : coreToHilbert Φ ∈ (diagSpinBosonOp Λ₁).domain := by
    rw [← numberSubOnePosSqrtOp_def]; exact coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ
  have hU' : U2 lam Δ t (coreToHilbert Φ) ∈ numberSqrtOp.domain := by
    rw [← coreToHilbert_coreU2Flow]; exact coreToHilbert_mem_numberSqrtOp_domain _
  have hU : U2 lam Δ t (coreToHilbert Φ) ∈ (diagSpinBosonOp Λ₂).domain := by
    rw [← numberSqrtOp_def]; exact hU'
  have hlhs : ‖numberSubOnePosSqrtOp ⟨coreToHilbert Φ,
        coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ⟩‖ =
      ‖diagSpinBosonOp Λ₁ ⟨coreToHilbert Φ, h1⟩‖ :=
    norm_linearPMap_of_eq numberSubOnePosSqrtOp_def _ h1
  have hrhs1 : numberSqrtOp ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
        coreToHilbert_mem_numberSqrtOp_domain _⟩ =
      numberSqrtOp ⟨U2 lam Δ t (coreToHilbert Φ), hU'⟩ :=
    congrArg (fun x : numberSqrtOp.domain ↦ numberSqrtOp x)
      (Subtype.ext (coreToHilbert_coreU2Flow lam Δ t Φ))
  have hrhs : ‖numberSqrtOp ⟨coreToHilbert (coreU2Flow lam Δ t Φ),
        coreToHilbert_mem_numberSqrtOp_domain _⟩‖ =
      ‖diagSpinBosonOp Λ₂ ⟨U2 lam Δ t (coreToHilbert Φ), hU⟩‖ := by
    rw [hrhs1]
    exact norm_linearPMap_of_eq numberSqrtOp_def hU' hU
  have hsq : ‖diagSpinBosonOp Λ₁ ⟨coreToHilbert Φ, h1⟩‖ ^ 2 ≤
      ‖diagSpinBosonOp Λ₂ ⟨U2 lam Δ t (coreToHilbert Φ), hU⟩‖ ^ 2 := by
    rw [norm_sq_diagSpinBosonOp_split h1, norm_sq_diagSpinBosonOp_split hU]
    obtain ⟨-, hL0, hL1⟩ := summable_diagSpinBosonOp_split h1
    obtain ⟨-, hR0, hR1⟩ := summable_diagSpinBosonOp_split hU
    simp only [Λ₁, Λ₂, Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (Nat.cast_nonneg _)] at *
    rw [hL1.tsum_eq_zero_add, hR1.tsum_eq_zero_add]
    have hvacL : max ((0 : ℕ) - 1 : ℝ) 0 *
        ‖fockHilbertBasis.repr (coreToHilbert Φ) (1, 0)‖ ^ 2 = 0 := by norm_num
    have hvacR : ((0 : ℕ) : ℝ) *
        ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (1, 0)‖ ^ 2 = 0 := by norm_num
    rw [hvacL, hvacR, zero_add, zero_add]
    have hL1_shift := (summable_nat_add_iff 1).mpr hL1
    have hR1_shift := (summable_nat_add_iff 1).mpr hR1
    rw [← hL0.tsum_add hL1_shift, ← hR0.tsum_add hR1_shift]
    refine (hL0.add hL1_shift).tsum_le_tsum (fun n ↦ ?_) (hR0.add hR1_shift)
    have hblk := fock_block_norm_sq_U2 lam Δ t (coreToHilbert Φ) n
    have hmax1 : max ((n : ℝ) - 1) 0 ≤ (n : ℝ) := max_le (by linarith) (Nat.cast_nonneg _)
    have hmax2 : max (((n + 1 : ℕ) : ℝ) - 1) 0 = (n : ℝ) := by
      push_cast; simp [Nat.cast_nonneg]
    rw [hmax2]
    set u0 := ‖fockHilbertBasis.repr (coreToHilbert Φ) (0, n)‖ ^ 2
    set u1 := ‖fockHilbertBasis.repr (coreToHilbert Φ) (1, n + 1)‖ ^ 2
    set v0 := ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (0, n)‖ ^ 2
    set v1 := ‖fockHilbertBasis.repr (U2 lam Δ t (coreToHilbert Φ)) (1, n + 1)‖ ^ 2
    calc max ((n : ℝ) - 1) 0 * u0 + (n : ℝ) * u1
        ≤ (n : ℝ) * u0 + (n : ℝ) * u1 := by gcongr
      _ = (n : ℝ) * (u0 + u1) := by ring
      _ = (n : ℝ) * (v0 + v1) := by rw [← hblk]
      _ = (n : ℝ) * v0 + (n : ℝ) * v1 := by ring
      _ ≤ (n : ℝ) * v0 + ((n + 1 : ℕ) : ℝ) * v1 := by
          gcongr; exact_mod_cast Nat.le_succ n
  rw [hlhs, hrhs]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### 3. Norm Estimates for `S₂₁(t) U₂(t) Ψ` and `X(s) U₂(s) Ψ` -/

private theorem norm_sq_e1_add_e2_tmul (f g : L2C) :
    ‖e₁ ⊗ₜ[ℂ] f + e₂ ⊗ₜ[ℂ] g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have horth : ⟪e₁ ⊗ₜ[ℂ] f, e₂ ⊗ₜ[ℂ] g⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_e₁_e₂, zero_mul]
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, TensorProduct.norm_tmul,
    TensorProduct.norm_tmul, norm_e₁, norm_e₂, one_mul, one_mul]

private theorem norm_sq_S21Core (lam ω t : ℝ) (Ξ : SpinBosonCore) :
    ‖coreToHilbert (S21Core lam ω t Ξ)‖ ^ 2 =
      (lam * Real.sin (t * ω) / ω) ^ 2 *
        (‖toL2CLM (annihilCLM (coreProdEquiv Ξ).1)‖ ^ 2 +
          ‖toL2CLM (createCLM (coreProdEquiv Ξ).2)‖ ^ 2) := by
  conv_lhs => rw [spinBosonCore_decomp Ξ]
  simp only [map_add, S21Core_tmul, sigmaPlus_e₁, sigmaPlus_e₂, sigmaMinus_e₁, sigmaMinus_e₂,
    TensorProduct.zero_tmul, smul_zero, zero_add, add_zero, map_smul, coreToHilbert_tmul]
  rw [← smul_add, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, add_comm, norm_sq_e1_add_e2_tmul,
    norm_smul, norm_smul,
    show Complex.I * (t : ℂ) * (ω : ℂ) = Complex.I * ((t * ω : ℝ) : ℂ) by push_cast; ring,
    show -(Complex.I * ((t * ω : ℝ) : ℂ)) = Complex.I * ((-(t * ω) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, one_mul, one_mul, add_comm]

private theorem norm_sq_numberSqrtOp_eq_components (Ξ : SpinBosonCore) :
    ‖numberSqrtOp ⟨coreToHilbert Ξ, coreToHilbert_mem_numberSqrtOp_domain Ξ⟩‖ ^ 2 =
      ‖toL2CLM (annihilCLM (coreProdEquiv Ξ).1)‖ ^ 2 +
        ‖toL2CLM (annihilCLM (coreProdEquiv Ξ).2)‖ ^ 2 := by
  rw [← norm_annihilCoreOp_eq_numberSqrtOp Ξ]
  conv_lhs => rw [spinBosonCore_decomp Ξ]
  simp only [map_add, annihilCoreOp_tmul, coreToHilbert_tmul]
  exact norm_sq_e1_add_e2_tmul _ _

private theorem norm_sq_numberAddOneSqrtOp_eq_components (Ξ : SpinBosonCore) :
    ‖numberAddOneSqrtOp ⟨coreToHilbert Ξ, coreToHilbert_mem_numberAddOneSqrtOp_domain Ξ⟩‖ ^ 2 =
      ‖toL2CLM (createCLM (coreProdEquiv Ξ).1)‖ ^ 2 +
        ‖toL2CLM (createCLM (coreProdEquiv Ξ).2)‖ ^ 2 := by
  rw [← norm_createCoreOp_eq_numberAddOneSqrtOp Ξ]
  conv_lhs => rw [spinBosonCore_decomp Ξ]
  simp only [map_add, createCoreOp_tmul, coreToHilbert_tmul]
  exact norm_sq_e1_add_e2_tmul _ _

private theorem norm_sq_annihil_le_create (ψ : 𝓢(ℝ, ℂ)) :
    ‖toL2CLM (annihilCLM ψ)‖ ^ 2 ≤ ‖toL2CLM (createCLM ψ)‖ ^ 2 := by
  rw [norm_sq_createCLM_toL2, norm_sq_annihilCLM_toL2]
  linarith [sq_nonneg ‖toL2CLM ψ‖]

/-- Estimate `estact` (`RWA_22_12_31_arXiv7.tex:602`):
`‖S₂₁(t) U₂(t) Φ‖ ≤ (λ |sin(t ω)| / ω) ‖(N + 2)^{1/2} Φ‖` for `λ, ω > 0`. -/
theorem norm_S21Core_coreU2Flow_le (lam ω Δ t : ℝ) (hlam : 0 ≤ lam) (hω : 0 < ω)
    (Φ : SpinBosonCore) :
    ‖coreToHilbert (S21Core lam ω t (coreU2Flow lam Δ t Φ))‖ ≤
      (lam * |Real.sin (t * ω)| / ω) *
        ‖numberAddTwoSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ := by
  set u := coreU2Flow lam Δ t Φ
  have h1 : ‖coreToHilbert (S21Core lam ω t u)‖ ≤
      (lam * |Real.sin (t * ω)| / ω) *
        ‖numberAddOneSqrtOp ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneSqrtOp_domain u⟩‖ := by
    have hsq : ‖coreToHilbert (S21Core lam ω t u)‖ ^ 2 ≤
        ((lam * |Real.sin (t * ω)| / ω) *
          ‖numberAddOneSqrtOp
            ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneSqrtOp_domain u⟩‖) ^ 2 := by
      rw [norm_sq_S21Core, mul_pow, norm_sq_numberAddOneSqrtOp_eq_components u,
        show (lam * |Real.sin (t * ω)| / ω) ^ 2 = (lam * Real.sin (t * ω) / ω) ^ 2 by
          simp only [div_pow, mul_pow, sq_abs]]
      exact mul_le_mul_of_nonneg_left (add_le_add (norm_sq_annihil_le_create _) le_rfl)
        (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_numberAddOneSqrtOp_U2_le lam Δ t Φ)
    (by positivity))

/-- Lower bound (`RWA_22_12_31_arXiv7.tex:698`): for `λ ≥ 0`, `ω > 0`, `0 ≤ sin(t ω)`,
`(λ / ω) sin(t ω) ‖(N - 1)_+^{1/2} Φ‖ ≤ ‖S₂₁(t) U₂(t) Φ‖`. -/
theorem norm_S21Core_coreU2Flow_ge (lam ω Δ t : ℝ) (hlam : 0 ≤ lam) (hω : 0 < ω)
    (hsin : 0 ≤ Real.sin (t * ω)) (Φ : SpinBosonCore) :
    (lam / ω) * Real.sin (t * ω) *
        ‖numberSubOnePosSqrtOp
          ⟨coreToHilbert Φ, coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ⟩‖ ≤
      ‖coreToHilbert (S21Core lam ω t (coreU2Flow lam Δ t Φ))‖ := by
  set u := coreU2Flow lam Δ t Φ
  have h1 : (lam / ω) * Real.sin (t * ω) *
        ‖numberSqrtOp ⟨coreToHilbert u, coreToHilbert_mem_numberSqrtOp_domain u⟩‖ ≤
      ‖coreToHilbert (S21Core lam ω t u)‖ := by
    have hsq : ((lam / ω) * Real.sin (t * ω) *
          ‖numberSqrtOp ⟨coreToHilbert u, coreToHilbert_mem_numberSqrtOp_domain u⟩‖) ^ 2 ≤
        ‖coreToHilbert (S21Core lam ω t u)‖ ^ 2 := by
      rw [norm_sq_S21Core, mul_pow, norm_sq_numberSqrtOp_eq_components u,
        show ((lam / ω) * Real.sin (t * ω)) ^ 2 = (lam * Real.sin (t * ω) / ω) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_sq_annihil_le_create _))
        (sq_nonneg _)
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  exact (mul_le_mul_of_nonneg_left (norm_numberSubOnePosSqrtOp_le_numberSqrtOp_U2 lam Δ t Φ)
    (by positivity)).trans h1

/-- Explicit commutator expansion `X(t) = S₂₁(t) H₂ - H₁(t) S₂₁(t)` on `SpinBosonCore`
(`RWA_22_12_31_arXiv7.tex:609–620`, Eq. `eq:Xt`). -/
theorem XCore_eq (lam ω Ω s : ℝ) :
    let Δ := Ω - ω
    let E := Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ))
    let Em := Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ)))
    XCore lam ω Ω s =
      (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) •
        ((Δ : ℂ) • (-(E • coreTensorOp sigmaPlus createCLM) +
            Em • coreTensorOp sigmaMinus annihilCLM) +
          (lam : ℂ) • (coreTensorOp projPlus
              (E • createCLM.comp createCLM - Em • annihilCLM.comp annihilCLM - E • numberCLM) +
            coreTensorOp projMinus
              (-(E • createCLM.comp createCLM) + Em • annihilCLM.comp annihilCLM -
                Em • annihilCLM.comp createCLM))) := by
  intro Δ E Em
  have h2E : Complex.exp (2 * Complex.I * (s : ℂ) * (ω : ℂ)) = E * E := by
    dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring
  have h2Em : Complex.exp (-(2 * Complex.I * (s : ℂ) * (ω : ℂ))) = Em * Em := by
    dsimp only [Em]; rw [← Complex.exp_add]; congr 1; ring
  have hEmE : Em * E = 1 := by
    dsimp only [E, Em]; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hEEm : E * Em = 1 := by
    dsimp only [E, Em]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  apply TensorProduct.ext'; intro v ψ
  rw [euclidean_fin2_decomp v, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul']
  simp only [map_add, map_smul]
  refine congrArg₂ (· + ·) (congrArg (v 0 • ·) ?_) (congrArg (v 1 • ·) ?_)
  · simp only [XCore_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.neg_apply, H2Core_tmul, H1Core_tmul, S21Core_tmul,
      coreTensorOp_tmul, sigmaZ_e₁, sigmaZ_e₂, sigmaPlus_e₁, sigmaPlus_e₂, sigmaMinus_e₁,
      sigmaMinus_e₂, projPlus_e₁, projMinus_e₁, TensorProduct.zero_tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.tmul_neg, map_add, map_smul, smul_add, smul_sub, smul_neg,
      smul_smul, smul_zero, neg_zero, zero_add, add_zero, sub_zero, sub_apply, add_apply,
      neg_apply, smul_apply, ContinuousLinearMap.comp_apply, numberCLM_def]
    rw [show Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) = E from rfl,
      show Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ))) = Em from rfl,
      show Ω - ω = Δ from rfl, h2E]
    have hcE : (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * Em * ((lam : ℂ) * (E * E)) =
        (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * (lam : ℂ) * E := by
      calc (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * Em * ((lam : ℂ) * (E * E))
          = (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * (lam : ℂ) * ((Em * E) * E) := by ring
        _ = (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * (lam : ℂ) * E := by rw [hEmE, one_mul]
    rw [hcE]
    push_cast
    module
  · simp only [XCore_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.neg_apply, H2Core_tmul, H1Core_tmul, S21Core_tmul,
      coreTensorOp_tmul, sigmaZ_e₁, sigmaZ_e₂, sigmaPlus_e₁, sigmaPlus_e₂, sigmaMinus_e₁,
      sigmaMinus_e₂, projPlus_e₂, projMinus_e₂, TensorProduct.zero_tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.tmul_neg, map_add, map_smul, map_neg, smul_add, smul_sub, smul_neg,
      smul_smul, smul_zero, zero_add, add_zero, sub_zero, sub_apply, add_apply,
      neg_apply, smul_apply, ContinuousLinearMap.comp_apply]
    rw [show Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) = E from rfl,
      show Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ))) = Em from rfl,
      show Ω - ω = Δ from rfl, h2Em]
    have hcEm : (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * E * ((lam : ℂ) * (Em * Em)) =
        (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * (lam : ℂ) * Em := by
      calc (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * E * ((lam : ℂ) * (Em * Em))
          = (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * (lam : ℂ) * ((E * Em) * Em) := by ring
        _ = (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) * (lam : ℂ) * Em := by rw [hEEm, one_mul]
    rw [hcEm]
    push_cast
    module

private theorem norm_sq_toL2_eq_tsum (φ : 𝓢(ℝ, ℂ)) :
    ‖toL2CLM φ‖ ^ 2 = ∑' n : ℕ, ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM φ⟫_ℂ‖ ^ 2 :=
  (TauCeti.tsum_norm_sq_inner_hermiteFunctionLp (toL2CLM φ)).symm

private theorem norm_sq_ladder_quad_le (ψ : 𝓢(ℝ, ℂ)) :
    let S := ∑' n : ℕ, (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
      ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2
    ‖toL2CLM (createCLM (createCLM ψ))‖ ^ 2 ≤ S ∧
    ‖toL2CLM (annihilCLM (annihilCLM ψ))‖ ^ 2 ≤ S ∧
    ‖toL2CLM (numberCLM ψ)‖ ^ 2 ≤ S ∧
    ‖toL2CLM (annihilCLM (createCLM ψ))‖ ^ 2 ≤ S := by
  intro S
  have hS_sum : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
      ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2) := by
    have hdom : Summable (fun n : ℕ ↦ (2 * ‖toL2CLM ψ‖) *
        (((n : ℝ) + 1) ^ 2 * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖)) :=
      (summable_nat_pow_mul_norm_inner_toL2CLM ψ 2).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    have hcs : ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤ ‖toL2CLM ψ‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (TauCeti.hermiteFunctionLp ℂ n) (toL2CLM ψ)
      have hnorm : ‖TauCeti.hermiteFunctionLp ℂ n‖ = 1 := by
        have horth := (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 n
        rwa [TauCeti.coe_hermiteHilbertBasis] at horth
      rwa [hnorm, one_mul] at h
    have hpoly : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
            ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2
        ≤ (2 * ((n : ℝ) + 1) ^ 2) *
            (‖toL2CLM ψ‖ * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖) := by
          rw [sq]
          exact mul_le_mul hpoly (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
            (by positivity) (by positivity)
      _ = 2 * ‖toL2CLM ψ‖ *
            (((n : ℝ) + 1) ^ 2 * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_sq_createCLM_toL2_eq_tsum]
    have hterm : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) *
          ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM (createCLM ψ)⟫_ℂ‖ ^ 2 =
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
          ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2 := by
      intro n
      rw [inner_hermiteFunctionLp_toL2CLM_createCLM, Nat.add_sub_cancel, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hsum1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM (createCLM ψ)⟫_ℂ‖ ^ 2) :=
      hS_sum.congr fun n ↦ (hterm n).symm
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (createCLM ψ)⟫_ℂ‖ ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) + 1) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (createCLM ψ)⟫_ℂ‖ ^ 2) 1).mp hsum1
    rw [hsum.tsum_eq_zero_add]
    have h0 : ((0 : ℕ) + 1 : ℝ) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ 0, toL2CLM (createCLM ψ)⟫_ℂ‖ ^ 2 = 0 := by
      rw [inner_hermiteFunctionLp_toL2CLM_createCLM]; simp
    rw [h0, zero_add]
    exact le_of_eq (tsum_congr hterm)
  · rw [norm_sq_annihilCLM_toL2_eq_tsum]
    have hS2_sum := (summable_nat_add_iff 1).mpr ((summable_nat_add_iff 1).mpr hS_sum)
    have hle_term : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) *
          ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM (annihilCLM ψ)⟫_ℂ‖ ^ 2) ≤
        ((((n + 1 + 1 : ℕ) : ℝ) + 1) * (((n + 1 + 1 : ℕ) : ℝ) + 2)) *
          ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1 + 1), toL2CLM ψ⟫_ℂ‖ ^ 2 := by
      intro n
      rw [inner_hermiteFunctionLp_toL2CLM_annihilCLM, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity),
        show (((n + 1 : ℕ) : ℝ) + 1) = ((n + 1 + 1 : ℕ) : ℝ) by push_cast; ring]
      have hle : ((n + 1 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) ≤
          ((((n + 1 + 1 : ℕ) : ℝ) + 1) * (((n + 1 + 1 : ℕ) : ℝ) + 2)) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hsum1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM (annihilCLM ψ)⟫_ℂ‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term hS2_sum
    have hsum : Summable (fun n : ℕ ↦ (n : ℝ) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (annihilCLM ψ)⟫_ℂ‖ ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (annihilCLM ψ)⟫_ℂ‖ ^ 2) 1).mp hsum1
    rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
    have hS1 := hS_sum.tsum_eq_zero_add
    have hS2 := ((summable_nat_add_iff 1).mpr hS_sum).tsum_eq_zero_add
    dsimp only [S]
    rw [hS1, hS2]
    have htail := hsum1.tsum_le_tsum hle_term hS2_sum
    have hnonneg0 : 0 ≤ (((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 2) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ 0, toL2CLM ψ⟫_ℂ‖ ^ 2 := by positivity
    have hnonneg1 : 0 ≤ (((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2) *
        ‖⟪TauCeti.hermiteFunctionLp ℂ 1, toL2CLM ψ⟫_ℂ‖ ^ 2 := by positivity
    linarith
  · rw [norm_sq_toL2_eq_tsum]
    have hsum : Summable (fun n : ℕ ↦
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (numberCLM ψ)⟫_ℂ‖ ^ 2) :=
      TauCeti.summable_norm_sq_inner_hermiteFunctionLp (toL2CLM (numberCLM ψ))
    refine hsum.tsum_le_tsum (fun n ↦ ?_) hS_sum
    rw [inner_hermiteFunctionLp_toL2CLM_numberCLM, norm_mul, Complex.norm_natCast, mul_pow]
    have hle : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [norm_sq_toL2_eq_tsum]
    have hsum : Summable (fun n : ℕ ↦
        ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (annihilCLM (createCLM ψ))⟫_ℂ‖ ^ 2) :=
      TauCeti.summable_norm_sq_inner_hermiteFunctionLp (toL2CLM (annihilCLM (createCLM ψ)))
    refine hsum.tsum_le_tsum (fun n ↦ ?_) hS_sum
    have hstep : ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (annihilCLM (createCLM ψ))⟫_ℂ =
        (((n : ℝ) + 1 : ℝ) : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
      rw [annihilCLM_createCLM_sub_eq_add ψ, map_add, inner_add_right,
        inner_hermiteFunctionLp_toL2CLM_numberCLM]
      push_cast; ring
    rw [hstep, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
where
  annihilCLM_createCLM_sub_eq_add (ψ : 𝓢(ℝ, ℂ)) :
      annihilCLM (createCLM ψ) = numberCLM ψ + ψ := by
    rw [numberCLM_def, ContinuousLinearMap.comp_apply]
    exact eq_add_of_sub_eq' (annihilCLM_createCLM_sub ψ)

/-- Pointwise bound on `X(s) U₂(s) Φ` (covers both `boundXt`, `RWA_22_12_31_arXiv7.tex:645`, and
the sharpened `|sin(s ω)|` factor used at `RWA_22_12_31_arXiv7.tex:703`). -/
theorem norm_XCore_coreU2Flow_le (lam ω Ω s : ℝ) (hlam : 0 ≤ lam) (hω : 0 < ω)
    (Φ : SpinBosonCore) :
    ‖coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))‖ ≤
      (lam * |Real.sin (s * ω)| / ω) *
        (|Ω - ω| * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          3 * lam * ‖numberAddTwoThreeSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖) := by
  set u := coreU2Flow lam (Ω - ω) s Φ
  set Δ := Ω - ω
  set E := Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ))
  set Em := Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ)))
  have hE_norm : ‖E‖ = 1 := by
    dsimp only [E]
    rw [show Complex.I * (s : ℂ) * (ω : ℂ) = Complex.I * ((s * ω : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hEm_norm : ‖Em‖ = 1 := by
    dsimp only [Em]
    rw [show -(Complex.I * (s : ℂ) * (ω : ℂ)) = Complex.I * ((-(s * ω) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  set ψ₁ := (coreProdEquiv u).1
  set ψ₂ := (coreProdEquiv u).2
  set T₁ : SpinBosonH :=
    (-(E • (e₁ ⊗ₜ[ℂ] toL2CLM (createCLM ψ₂)))) + Em • (e₂ ⊗ₜ[ℂ] toL2CLM (annihilCLM ψ₁))
  set T₂ : SpinBosonH :=
    e₁ ⊗ₜ[ℂ] (E • toL2CLM (createCLM (createCLM ψ₁)) -
        Em • toL2CLM (annihilCLM (annihilCLM ψ₁)) - E • toL2CLM (numberCLM ψ₁)) +
    e₂ ⊗ₜ[ℂ] (-(E • toL2CLM (createCLM (createCLM ψ₂))) +
        Em • toL2CLM (annihilCLM (annihilCLM ψ₂)) - Em • toL2CLM (annihilCLM (createCLM ψ₂)))
  have hXeq : coreToHilbert (XCore lam ω Ω s u) =
      (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) • ((Δ : ℂ) • T₁ + (lam : ℂ) • T₂) := by
    rw [XCore_eq lam ω Ω s]
    conv_lhs => rw [spinBosonCore_decomp u]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add, map_smul,
      map_neg, coreTensorOp_tmul, sigmaPlus_e₁, sigmaPlus_e₂, sigmaMinus_e₁, sigmaMinus_e₂,
      projPlus_e₁, projPlus_e₂, projMinus_e₁, projMinus_e₂, TensorProduct.zero_tmul,
      sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub,
      coreToHilbert_tmul, smul_zero, zero_add, add_zero, neg_zero]
    dsimp only [T₁, T₂, E, Em, Δ, ψ₁, ψ₂]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul]
    module
  have hT1_bd : ‖T₁‖ ≤
      ‖numberAddOneSqrtOp ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneSqrtOp_domain u⟩‖ := by
    have hsq : ‖T₁‖ ^ 2 ≤
        ‖numberAddOneSqrtOp
          ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneSqrtOp_domain u⟩‖ ^ 2 := by
      have hT1_rw : T₁ = e₁ ⊗ₜ[ℂ] (-(E • toL2CLM (createCLM ψ₂))) +
          e₂ ⊗ₜ[ℂ] (Em • toL2CLM (annihilCLM ψ₁)) := by
        dsimp only [T₁]; rw [TensorProduct.tmul_neg, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul]
      rw [hT1_rw, norm_sq_e1_add_e2_tmul, norm_neg, norm_smul, norm_smul, hE_norm, hEm_norm,
        one_mul, one_mul, norm_sq_numberAddOneSqrtOp_eq_components u, add_comm]
      exact add_le_add (norm_sq_annihil_le_create ψ₁) le_rfl
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT2_bd : ‖T₂‖ ≤ 3 *
      ‖numberAddOneTwoSqrtOp
        ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneTwoSqrtOp_domain u⟩‖ := by
    let S (ψ : 𝓢(ℝ, ℂ)) : ℝ := ∑' n : ℕ, (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
      ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2
    have hS_nonneg (ψ : 𝓢(ℝ, ℂ)) : 0 ≤ S ψ := tsum_nonneg fun _ ↦ by positivity
    have hcomp1 : ‖E • toL2CLM (createCLM (createCLM ψ₁)) -
        Em • toL2CLM (annihilCLM (annihilCLM ψ₁)) - E • toL2CLM (numberCLM ψ₁)‖ ≤
        3 * Real.sqrt (S ψ₁) := by
      obtain ⟨h1, h2, h3, -⟩ := norm_sq_ladder_quad_le ψ₁
      have hn1 : ‖toL2CLM (createCLM (createCLM ψ₁))‖ ≤ Real.sqrt (S ψ₁) :=
        Real.le_sqrt_of_sq_le h1
      have hn2 : ‖toL2CLM (annihilCLM (annihilCLM ψ₁))‖ ≤ Real.sqrt (S ψ₁) :=
        Real.le_sqrt_of_sq_le h2
      have hn3 : ‖toL2CLM (numberCLM ψ₁)‖ ≤ Real.sqrt (S ψ₁) := Real.le_sqrt_of_sq_le h3
      calc ‖E • toL2CLM (createCLM (createCLM ψ₁)) -
              Em • toL2CLM (annihilCLM (annihilCLM ψ₁)) - E • toL2CLM (numberCLM ψ₁)‖
          ≤ ‖E • toL2CLM (createCLM (createCLM ψ₁)) -
              Em • toL2CLM (annihilCLM (annihilCLM ψ₁))‖ + ‖E • toL2CLM (numberCLM ψ₁)‖ :=
            norm_sub_le _ _
        _ ≤ ‖E • toL2CLM (createCLM (createCLM ψ₁))‖ +
              ‖Em • toL2CLM (annihilCLM (annihilCLM ψ₁))‖ + ‖E • toL2CLM (numberCLM ψ₁)‖ := by
            gcongr; exact norm_sub_le _ _
        _ = ‖toL2CLM (createCLM (createCLM ψ₁))‖ +
              ‖toL2CLM (annihilCLM (annihilCLM ψ₁))‖ + ‖toL2CLM (numberCLM ψ₁)‖ := by
            rw [norm_smul, norm_smul, norm_smul, hE_norm, hEm_norm, one_mul, one_mul, one_mul]
        _ ≤ 3 * Real.sqrt (S ψ₁) := by linarith
    have hcomp2 : ‖-(E • toL2CLM (createCLM (createCLM ψ₂))) +
        Em • toL2CLM (annihilCLM (annihilCLM ψ₂)) - Em • toL2CLM (annihilCLM (createCLM ψ₂))‖ ≤
        3 * Real.sqrt (S ψ₂) := by
      obtain ⟨h1, h2, -, h4⟩ := norm_sq_ladder_quad_le ψ₂
      have hn1 : ‖toL2CLM (createCLM (createCLM ψ₂))‖ ≤ Real.sqrt (S ψ₂) :=
        Real.le_sqrt_of_sq_le h1
      have hn2 : ‖toL2CLM (annihilCLM (annihilCLM ψ₂))‖ ≤ Real.sqrt (S ψ₂) :=
        Real.le_sqrt_of_sq_le h2
      have hn4 : ‖toL2CLM (annihilCLM (createCLM ψ₂))‖ ≤ Real.sqrt (S ψ₂) :=
        Real.le_sqrt_of_sq_le h4
      calc ‖-(E • toL2CLM (createCLM (createCLM ψ₂))) +
              Em • toL2CLM (annihilCLM (annihilCLM ψ₂)) -
              Em • toL2CLM (annihilCLM (createCLM ψ₂))‖
          ≤ ‖-(E • toL2CLM (createCLM (createCLM ψ₂))) +
              Em • toL2CLM (annihilCLM (annihilCLM ψ₂))‖ +
              ‖Em • toL2CLM (annihilCLM (createCLM ψ₂))‖ := norm_sub_le _ _
        _ ≤ ‖-(E • toL2CLM (createCLM (createCLM ψ₂)))‖ +
              ‖Em • toL2CLM (annihilCLM (annihilCLM ψ₂))‖ +
              ‖Em • toL2CLM (annihilCLM (createCLM ψ₂))‖ := by gcongr; exact norm_add_le _ _
        _ = ‖toL2CLM (createCLM (createCLM ψ₂))‖ +
              ‖toL2CLM (annihilCLM (annihilCLM ψ₂))‖ +
              ‖toL2CLM (annihilCLM (createCLM ψ₂))‖ := by
            rw [norm_neg, norm_smul, norm_smul, norm_smul, hE_norm, hEm_norm, one_mul, one_mul,
              one_mul]
        _ ≤ 3 * Real.sqrt (S ψ₂) := by linarith
    have hS_sum_eq :
        ‖numberAddOneTwoSqrtOp
          ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneTwoSqrtOp_domain u⟩‖ ^ 2 =
        S ψ₁ + S ψ₂ := by
      have hmem : coreToHilbert u ∈ (diagSpinBosonOp fun p : Fin 2 × ℕ ↦
          Real.sqrt (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))).domain := by
        rw [← numberAddOneTwoSqrtOp_def]
        exact coreToHilbert_mem_numberAddOneTwoSqrtOp_domain u
      rw [norm_linearPMap_of_eq numberAddOneTwoSqrtOp_def _ hmem,
        norm_sq_diagSpinBosonOp_split hmem]
      congr 1
      · congr 1; ext n
        rw [Real.sq_sqrt (by positivity), fockHilbertBasis_repr_coreToHilbert_zero u n]
      · congr 1; ext n
        rw [Real.sq_sqrt (by positivity), fockHilbertBasis_repr_coreToHilbert_one u n]
    have hsq : ‖T₂‖ ^ 2 ≤ (3 * ‖numberAddOneTwoSqrtOp
        ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneTwoSqrtOp_domain u⟩‖) ^ 2 := by
      rw [mul_pow, hS_sum_eq]
      dsimp only [T₂]
      rw [norm_sq_e1_add_e2_tmul]
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hcomp1 2
      have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hcomp2 2
      rw [mul_pow, Real.sq_sqrt (hS_nonneg ψ₁)] at hsq1
      rw [mul_pow, Real.sq_sqrt (hS_nonneg ψ₂)] at hsq2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hXeq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hlam, abs_of_pos hω]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖(Δ : ℂ) • T₁ + (lam : ℂ) • T₂‖
      ≤ ‖(Δ : ℂ) • T₁‖ + ‖(lam : ℂ) • T₂‖ := norm_add_le _ _
    _ = |Δ| * ‖T₁‖ + lam * ‖T₂‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hlam]
    _ ≤ |Δ| * ‖numberAddOneSqrtOp
            ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneSqrtOp_domain u⟩‖ +
          lam * (3 * ‖numberAddOneTwoSqrtOp
            ⟨coreToHilbert u, coreToHilbert_mem_numberAddOneTwoSqrtOp_domain u⟩‖) := by
        gcongr
    _ ≤ |Δ| * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          3 * lam * ‖numberAddTwoThreeSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖ := by
        have hA := norm_numberAddOneSqrtOp_U2_le lam Δ s Φ
        have hB := norm_numberAddOneTwoSqrtOp_U2_le lam Δ s Φ
        nlinarith [abs_nonneg Δ]

/-! ### 4. Section 2.1 Upper Bound and Strong Convergence (`upperbound`, `approxim`, `eq:main`) -/

/-- Theorem `upperbound` (`RWA_22_12_31_arXiv7.tex:544–550`): for `λ > 0`, `ω > 0`, `Ω ∈ ℝ`,
`Φ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`, and `t ∈ ℝ`,
`‖(U₂(t) - U₁(t)) Φ‖ ≤ (λ / ω) [‖(N + 2)^{1/2} Φ‖ +
  |t| (|Ω - ω| ‖(N + 2)^{1/2} Φ‖ + 3 λ ‖((N + 2)(N + 3))^{1/2} Φ‖)]`. -/
theorem upper_bound (lam ω Ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (Φ : SpinBosonCore) (t : ℝ) :
    ‖(U2 lam (Ω - ω) t - U1 lam ω Ω t) (coreToHilbert Φ)‖ ≤
      (lam / ω) *
        (‖numberAddTwoSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          |t| * (|Ω - ω| * ‖numberAddTwoSqrtOp
              ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
            3 * lam * ‖numberAddTwoThreeSqrtOp
              ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖)) := by
  set B : ℝ := |Ω - ω| * ‖numberAddTwoSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
    3 * lam * ‖numberAddTwoThreeSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖
  have hB : 0 ≤ B := by positivity
  rw [U2_sub_U1_eq_intparts lam ω Ω hω.ne' Φ t]
  have htri := norm_add_le
    (-(Complex.I) • coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ)))
    (∫ s in (0 : ℝ)..t, U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
      (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ)))))
  have hS : ‖-(Complex.I) • coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ))‖ ≤
      (lam / ω) * ‖numberAddTwoSqrtOp
        ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc ‖coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ))‖
        ≤ (lam * |Real.sin (t * ω)| / ω) * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ :=
          norm_S21Core_coreU2Flow_le lam ω (Ω - ω) t hlam.le hω Φ
      _ ≤ (lam / ω) * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ := by
          have hsin : lam * |Real.sin (t * ω)| / ω ≤ lam / ω :=
            div_le_div_of_nonneg_right
              (mul_le_of_le_one_right hlam.le (Real.abs_sin_le_one _)) hω.le
          exact mul_le_mul_of_nonneg_right hsin (norm_nonneg _)
  have hInt : ‖∫ s in (0 : ℝ)..t, U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
        (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))))‖ ≤
      ((lam / ω) * B) * |t| := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (lam / ω) * B)
      (f := fun s : ℝ ↦ U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
        (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ)))))
      (a := 0) (b := t) fun s _ ↦ by
        rw [norm_U1, U1_adjoint, ContinuousLinearMap.comp_apply, norm_evolH, norm_evolH0]
        calc ‖coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))‖
            ≤ (lam * |Real.sin (s * ω)| / ω) * B :=
              norm_XCore_coreU2Flow_le lam ω Ω s hlam.le hω Φ
          _ ≤ (lam / ω) * B := by
              have hsin : lam * |Real.sin (s * ω)| / ω ≤ lam / ω := by
                have := Real.abs_sin_le_one (s * ω)
                have h1 : lam * |Real.sin (s * ω)| ≤ lam * 1 :=
                  mul_le_mul_of_nonneg_left this hlam.le
                simpa only [mul_one] using div_le_div_of_nonneg_right h1 hω.le
              exact mul_le_mul_of_nonneg_right hsin hB
    simpa only [sub_zero] using hbd
  calc ‖-(Complex.I) • coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ)) +
          ∫ s in (0 : ℝ)..t, U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
            (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))))‖
      ≤ (lam / ω) * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          ((lam / ω) * B) * |t| := htri.trans (add_le_add hS hInt)
    _ = (lam / ω) * (‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ + |t| * B) := by ring

/-- Equivalent form of Theorem `upperbound` directly for `e^{-i t H_RWA} - e^{-i t H}`. -/
theorem upper_bound_evol (lam ω Ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (Φ : SpinBosonCore) (t : ℝ) :
    ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (coreToHilbert Φ)‖ ≤
      (lam / ω) *
        (‖numberAddTwoSqrtOp ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          |t| * (|Ω - ω| * ‖numberAddTwoSqrtOp
              ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
            3 * lam * ‖numberAddTwoThreeSqrtOp
              ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖)) := by
  rw [sub_apply, norm_evolHRWA_sub_evolH]
  exact upper_bound lam ω Ω hlam hω Φ t

/-- Theorem `approxim` (`RWA_22_12_31_arXiv7.tex:551–555`, Eq. `eq:main`): for fixed coupling
`λ > 0`, fixed detuning `Δ = Ω - ω`, every state `Ψ ∈ ℂ² ⊗ L²(ℝ; ℂ)`, and every compact time set
`K ⊆ ℝ`, `(e^{-i t H_RWA} - e^{-i t H}) Ψ → 0` uniformly for `t ∈ K` as `ω → +∞`. -/
theorem rwa_tendstoUniformlyOn_freq (lam Δ : ℝ) (hlam : 0 < lam) (Ψ : SpinBosonH)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (ω : ℝ) (t : ℝ) ↦ (evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) Ψ)
      (fun _ ↦ (0 : SpinBosonH)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨_, ⟨Φ, rfl⟩, hΦ⟩ :=
    Metric.mem_closure_iff.mp (denseRange_coreToHilbert.closure_range ▸ Set.mem_univ Ψ)
      (ε / 4) (by linarith)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := ‖numberAddTwoSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖
  set B : ℝ := |Δ| * A + 3 * lam * ‖numberAddTwoThreeSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := by positivity
  set R0 : ℝ := max R 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  set M : ℝ := lam * (A + R0 * B)
  have hM : 0 ≤ M := by positivity
  refine Filter.eventually_atTop.mpr ⟨max 1 (2 * M / ε + 1), fun ω hω t ht ↦ ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hω)
  have hω_big : 2 * M / ε < ω := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hω)
  have htR : |t| ≤ R0 := by
    have ht1 : dist t 0 ≤ R := Metric.mem_closedBall.mp (hR ht)
    rw [Real.dist_eq, sub_zero] at ht1
    exact ht1.trans (le_max_left _ _)
  rw [dist_zero_left]
  have hsplit : (evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) Ψ =
      (evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) (Ψ - coreToHilbert Φ) +
      (evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) (coreToHilbert Φ) := by
    rw [map_sub, sub_add_cancel]
  have htail : ‖(evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) (Ψ - coreToHilbert Φ)‖ <
      ε / 2 := by
    rw [sub_apply]
    calc ‖evolHRWA lam ω (ω + Δ) t (Ψ - coreToHilbert Φ) -
            evolH lam ω (ω + Δ) t (Ψ - coreToHilbert Φ)‖
        ≤ ‖evolHRWA lam ω (ω + Δ) t (Ψ - coreToHilbert Φ)‖ +
            ‖evolH lam ω (ω + Δ) t (Ψ - coreToHilbert Φ)‖ := norm_sub_le _ _
      _ = ‖Ψ - coreToHilbert Φ‖ + ‖Ψ - coreToHilbert Φ‖ := by rw [norm_evolHRWA, norm_evolH]
      _ < ε / 4 + ε / 4 := add_lt_add (by rwa [dist_eq_norm] at hΦ) (by rwa [dist_eq_norm] at hΦ)
      _ = ε / 2 := by ring
  have hcore : ‖(evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) (coreToHilbert Φ)‖ < ε / 2 := by
    have hub := upper_bound_evol lam ω (ω + Δ) hlam hω_pos Φ t
    rw [add_sub_cancel_left] at hub
    have hle : (lam / ω) * (A + |t| * B) ≤ M / ω := by
      have h1 : A + |t| * B ≤ A + R0 * B := by gcongr
      calc (lam / ω) * (A + |t| * B) ≤ (lam / ω) * (A + R0 * B) := by gcongr
        _ = M / ω := by dsimp only [M]; ring
    have hlt : M / ω < ε / 2 := by
      rw [div_lt_iff₀ hω_pos]
      have h1 := (div_lt_iff₀ hε).mp hω_big
      linarith
    exact (hub.trans hle).trans_lt hlt
  calc ‖(evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) Ψ‖
      ≤ ‖(evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) (Ψ - coreToHilbert Φ)‖ +
          ‖(evolHRWA lam ω (ω + Δ) t - evolH lam ω (ω + Δ) t) (coreToHilbert Φ)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add htail hcore
    _ = ε := add_halves ε

/-- Weak-coupling form of Eq. `eq:main` (`RWA_22_12_31_arXiv7.tex:313`): for fixed `ω > 0`, `Ω ∈ ℝ`,
every state `Ψ ∈ ℂ² ⊗ L²(ℝ; ℂ)`, and every compact time set `K ⊆ ℝ`,
`(e^{-i t H_RWA} - e^{-i t H}) Ψ → 0` uniformly for `t ∈ K` as `λ → 0⁺`. -/
theorem rwa_tendstoUniformlyOn_coupling (ω Ω : ℝ) (hω : 0 < ω) (Ψ : SpinBosonH)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (lam : ℝ) (t : ℝ) ↦ (evolHRWA lam ω Ω t - evolH lam ω Ω t) Ψ)
      (fun _ ↦ (0 : SpinBosonH)) (𝓝[>] (0 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨_, ⟨Φ, rfl⟩, hΦ⟩ :=
    Metric.mem_closure_iff.mp (denseRange_coreToHilbert.closure_range ▸ Set.mem_univ Ψ)
      (ε / 4) (by linarith)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := ‖numberAddTwoSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖
  set C2 : ℝ := ‖numberAddTwoThreeSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖
  have hA : 0 ≤ A := norm_nonneg _
  have hC2 : 0 ≤ C2 := norm_nonneg _
  set R0 : ℝ := max R 0
  set B1 : ℝ := A + R0 * (|Ω - ω| * A + 3 * C2)
  have hB1 : 0 ≤ B1 := by positivity
  set δ : ℝ := min 1 (ε * ω / (2 * (B1 + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun lam hlam_dist hlam_pos t ht ↦ ?_⟩
  rw [Set.mem_Ioi] at hlam_pos
  have hlam_lt : lam < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hlam_dist
    exact hlam_dist
  have hlam_le1 : lam ≤ 1 := (hlam_lt.trans_le (min_le_left _ _)).le
  have htR : |t| ≤ R0 := by
    have ht1 : dist t 0 ≤ R := Metric.mem_closedBall.mp (hR ht)
    rw [Real.dist_eq, sub_zero] at ht1
    exact ht1.trans (le_max_left _ _)
  rw [dist_zero_left]
  have hsplit : (evolHRWA lam ω Ω t - evolH lam ω Ω t) Ψ =
      (evolHRWA lam ω Ω t - evolH lam ω Ω t) (Ψ - coreToHilbert Φ) +
      (evolHRWA lam ω Ω t - evolH lam ω Ω t) (coreToHilbert Φ) := by
    rw [map_sub, sub_add_cancel]
  have htail : ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (Ψ - coreToHilbert Φ)‖ < ε / 2 := by
    rw [sub_apply]
    calc ‖evolHRWA lam ω Ω t (Ψ - coreToHilbert Φ) -
            evolH lam ω Ω t (Ψ - coreToHilbert Φ)‖
        ≤ ‖evolHRWA lam ω Ω t (Ψ - coreToHilbert Φ)‖ +
            ‖evolH lam ω Ω t (Ψ - coreToHilbert Φ)‖ := norm_sub_le _ _
      _ = ‖Ψ - coreToHilbert Φ‖ + ‖Ψ - coreToHilbert Φ‖ := by rw [norm_evolHRWA, norm_evolH]
      _ < ε / 4 + ε / 4 := add_lt_add (by rwa [dist_eq_norm] at hΦ) (by rwa [dist_eq_norm] at hΦ)
      _ = ε / 2 := by ring
  have hcore : ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (coreToHilbert Φ)‖ < ε / 2 := by
    have hub := upper_bound_evol lam ω Ω hlam_pos hω Φ t
    have hle : (lam / ω) * (A + |t| * (|Ω - ω| * A + 3 * lam * C2)) ≤ (lam / ω) * (B1 + 1) := by
      have h1 : |Ω - ω| * A + 3 * lam * C2 ≤ |Ω - ω| * A + 3 * C2 := by
        have : 3 * lam * C2 ≤ 3 * 1 * C2 := by gcongr
        linarith
      have h2 : A + |t| * (|Ω - ω| * A + 3 * lam * C2) ≤ B1 + 1 := by
        have h3 : |t| * (|Ω - ω| * A + 3 * lam * C2) ≤ R0 * (|Ω - ω| * A + 3 * C2) :=
          mul_le_mul htR h1 (by positivity) (le_max_right _ _)
        dsimp only [B1]; linarith
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hlt : (lam / ω) * (B1 + 1) < ε / 2 := by
      have h2 : lam < ε * ω / (2 * (B1 + 1)) := hlam_lt.trans_le (min_le_right _ _)
      have h3 : lam * (2 * (B1 + 1)) < ε * ω := (lt_div_iff₀ (by positivity)).mp h2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hω]
      linarith
    exact (hub.trans hle).trans_lt hlt
  calc ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) Ψ‖
      ≤ ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (Ψ - coreToHilbert Φ)‖ +
          ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (coreToHilbert Φ)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add htail hcore
    _ = ε := add_halves ε

/-! ### 5. Section 2.2 Lower Bound Theorem -/

private theorem integral_sin_mul_omega (ω t : ℝ) (hω : ω ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.sin (s * ω) = (1 - Real.cos (t * ω)) / ω := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ -(Real.cos (x * ω) / ω)) (Real.sin (s * ω)) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) ω s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const ω
    have hcos := (Real.hasDerivAt_cos (s * ω)).comp s hlin
    have hdiv : HasDerivAt (fun x : ℝ ↦ -(Real.cos (x * ω) / ω))
        (-(-Real.sin (s * ω) * ω / ω)) s :=
      (hcos.div_const ω).neg
    exact hdiv.congr_deriv (by field_simp [hω])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 t)
  rw [hftc, zero_mul, Real.cos_zero]
  ring

/-- Section 2.2 Lower Bound Theorem (`RWA_22_12_31_arXiv7.tex:666–674`): for `λ > 0`, `ω > 0`,
`Ω ∈ ℝ`, `Φ ∈ ℂ² ⊗ 𝓢(ℝ, ℂ)`, and `0 ≤ t ≤ π / ω`,
`‖(U₂(t) - U₁(t)) Φ‖ ≥ (λ / ω) sin(t ω) ‖(N - 1)_+^{1/2} Φ‖ -
  (λ / ω²)(1 - cos(t ω)) (|Ω - ω| ‖(N + 2)^{1/2} Φ‖ + 3 λ ‖((N + 2)(N + 3))^{1/2} Φ‖)`. -/
theorem lower_bound (lam ω Ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (Φ : SpinBosonCore)
    {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / ω) :
    (lam / ω) * Real.sin (t * ω) *
        ‖numberSubOnePosSqrtOp
          ⟨coreToHilbert Φ, coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ⟩‖ -
      (lam / ω ^ 2) * (1 - Real.cos (t * ω)) *
        (|Ω - ω| * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          3 * lam * ‖numberAddTwoThreeSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖) ≤
      ‖(U2 lam (Ω - ω) t - U1 lam ω Ω t) (coreToHilbert Φ)‖ := by
  set B : ℝ := |Ω - ω| * ‖numberAddTwoSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
    3 * lam * ‖numberAddTwoThreeSqrtOp
      ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖
  have hB : 0 ≤ B := by positivity
  rw [U2_sub_U1_eq_intparts lam ω Ω hω.ne' Φ t]
  set v₁ : SpinBosonH :=
    -(Complex.I) • coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t Φ))
  set v₂ : SpinBosonH := ∫ s in (0 : ℝ)..t, U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
    (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))))
  have hrev : ‖v₁‖ - ‖v₂‖ ≤ ‖v₁ + v₂‖ := by
    have := norm_sub_le (v₁ + v₂) v₂
    rw [add_sub_cancel_right] at this
    linarith
  have htω0 : 0 ≤ t * ω := mul_nonneg ht0 hω.le
  have htωpi : t * ω ≤ Real.pi := (le_div_iff₀ hω).mp htpi
  have hsin_t : 0 ≤ Real.sin (t * ω) := Real.sin_nonneg_of_nonneg_of_le_pi htω0 htωpi
  have hv1 : (lam / ω) * Real.sin (t * ω) *
        ‖numberSubOnePosSqrtOp
          ⟨coreToHilbert Φ, coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ⟩‖ ≤ ‖v₁‖ := by
    dsimp only [v₁]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact norm_S21Core_coreU2Flow_ge lam ω (Ω - ω) t hlam.le hω hsin_t Φ
  have hv2 : ‖v₂‖ ≤ (lam / ω ^ 2) * (1 - Real.cos (t * ω)) * B := by
    have hcontX : Continuous (fun s : ℝ ↦
        ‖U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
          (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))))‖) := by
      have heq : (fun s : ℝ ↦
            ‖U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
              (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))))‖) =
          fun s : ℝ ↦ ‖coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))‖ := by
        ext s; rw [norm_U1, U1_adjoint, ContinuousLinearMap.comp_apply, norm_evolH, norm_evolH0]
      rw [heq]
      exact continuous_norm.comp (continuous_coreToHilbert_XCore_coreU2Flow lam ω Ω Φ)
    have hcontSin : Continuous (fun s : ℝ ↦ ((lam / ω) * B) * Real.sin (s * ω)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
    calc ‖v₂‖
        ≤ ∫ s in (0 : ℝ)..t, ‖U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
            (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s Φ))))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ s in (0 : ℝ)..t, ((lam / ω) * B) * Real.sin (s * ω) := by
          refine intervalIntegral.integral_mono_on ht0 (hcontX.intervalIntegrable 0 t)
            (hcontSin.intervalIntegrable 0 t) fun s hs ↦ ?_
          rw [norm_U1, U1_adjoint, ContinuousLinearMap.comp_apply, norm_evolH, norm_evolH0]
          have hs_sin : 0 ≤ Real.sin (s * ω) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs.1 hω.le)
              ((mul_le_mul_of_nonneg_right hs.2 hω.le).trans htωpi)
          have hbd := norm_XCore_coreU2Flow_le lam ω Ω s hlam.le hω Φ
          rw [abs_of_nonneg hs_sin] at hbd
          exact hbd.trans_eq (by ring)
      _ = ((lam / ω) * B) * ∫ s in (0 : ℝ)..t, Real.sin (s * ω) :=
          intervalIntegral.integral_const_mul _ _
      _ = ((lam / ω) * B) * ((1 - Real.cos (t * ω)) / ω) := by
          rw [integral_sin_mul_omega ω t hω.ne']
      _ = (lam / ω ^ 2) * (1 - Real.cos (t * ω)) * B := by ring
  linarith

/-- Equivalent form of the Section 2.2 Lower Bound Theorem for `e^{-i t H_RWA} - e^{-i t H}`. -/
theorem lower_bound_evol (lam ω Ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (Φ : SpinBosonCore)
    {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / ω) :
    (lam / ω) * Real.sin (t * ω) *
        ‖numberSubOnePosSqrtOp
          ⟨coreToHilbert Φ, coreToHilbert_mem_numberSubOnePosSqrtOp_domain Φ⟩‖ -
      (lam / ω ^ 2) * (1 - Real.cos (t * ω)) *
        (|Ω - ω| * ‖numberAddTwoSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoSqrtOp_domain Φ⟩‖ +
          3 * lam * ‖numberAddTwoThreeSqrtOp
            ⟨coreToHilbert Φ, coreToHilbert_mem_numberAddTwoThreeSqrtOp_domain Φ⟩‖) ≤
      ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (coreToHilbert Φ)‖ := by
  rw [sub_apply, norm_evolHRWA_sub_evolH]
  exact lower_bound lam ω Ω hlam hω Φ ht0 htpi

end Papers.arxiv_2301_02269
