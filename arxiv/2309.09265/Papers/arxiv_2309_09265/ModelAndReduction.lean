module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván León, Riccardo Muolo, Shigefumi Hata,
   Hiroya Nakao, "Higher-order interactions induce anomalous transitions to synchrony",
   arXiv:2309.09265 (v2), https://arxiv.org/abs/2309.09265, DOI:
   https://doi.org/10.1063/5.0176748. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09265.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Fin

/-!
# Phase Oscillator Model, Order-Parameter Form, and Stuart–Landau Phase Reduction

Formalizes Section II (Eqs. (1)–(2)) and Appendix A (Eqs. (A1)–(A8)) of León, Muolo, Hata, and
Nakao (`arXiv:2309.09265v2`), establishing permutation and phase-shift symmetries, the
co-rotating time-rescaling equivalence, the Kuramoto order-parameter representation, limiting
pairwise and pure three-body reductions, and the exact phase reduction of globally coupled
Stuart–Landau oscillators.

## Main declarations

- `kuramotoMeanField_comp_perm`, `kuramotoOrderParam_comp_perm`: permutation invariance of the
  Kuramoto mean field $Z = N^{-1}\sum_{k=1}^N e^{i\theta_k}$ and order parameter $R = |Z|$.
- `twoThreeBodyRHS_comp_perm`, `rescaledTwoThreeBodyRHS_comp_perm`: $S_N$ permutation
  equivariance of the unrescaled (Eq. (1)) and rescaled phase oscillator vector fields.
- `twoThreeBodyRHS_add_const`, `rescaledTwoThreeBodyRHS_add_const`, `orderParamPhaseRHS_add_const`:
  uniform phase-shift invariance $\theta_j \mapsto \theta_j + \chi$ (with $\psi \mapsto \psi + \chi$
  in Eq. (2)).
- `hasDerivAt_rescaled_iff_twoThreeBody`: equivalence between solutions of Eq. (1) ($K_1 \neq 0$)
  and co-rotating, time-rescaled trajectories
  $\tilde{\theta}_j(s) = \theta_j(s / K_1) - (\omega / K_1) s$ with coupling ratio $K = K_2 / K_1$.
- `rescaledTwoThreeBodyRHS_eq_orderParamPhaseRHS`, `exists_kuramotoMeanField_polar`,
  `rescaledTwoThreeBodyRHS_eq_orderParamPhaseRHS_canonical`: equivalence between the sum form and
  the order-parameter form Eq. (2), including when $R = 0$.
- `rescaledTwoThreeBodyRHS_zero`, `orderParamPhaseRHS_zero`, `twoThreeBodyRHS_zero_K1`:
  limiting Kuramoto–Sakaguchi ($K = 0$) and pure three-body ($K_1 = 0$) reductions.
- `stuartLandauThreeBodyTerm_swap`, `stuartLandauThreeBodyTerm_rot`,
  `stuartLandauThreeBodyTerm_sync`, `stuartLandauRHS_rot`, `stuartLandauRHS_unit_sync`:
  pairwise exchange symmetry, $U(1)$ rotational equivariance, and synchronous vanishing of the
  Stuart–Landau three-body interaction in Eq. (A1).
- `stuartLandauPhaseResponse_dot_uncoupled`, `stuartLandauPhaseResponse_dot_twoBody`,
  `stuartLandauPhaseResponse_dot_threeBody`: exact inner products of the Stuart–Landau phase
  response $\mathbf{Z}(\theta_j)$ with the uncoupled, pairwise, and three-body coupling vectors
  on the unit limit cycle in Eq. (A3).
- `stuartLandau_phaseReduction_exact`, `stuartLandau_phaseReduction_phaseAverage`: derivation of
  Eq. (1) with effective parameters $(\alpha, \beta, K_1, K_2, \omega)$ from Eqs. (A3)–(A8), both
  instantaneously and under `Dynamics.phaseAverage` over the carrier phase.
-/

public section

namespace Papers.arxiv_2309_09265

/-! ### Permutation and Phase-Shift Symmetries (Section II) -/

/-- The Kuramoto mean field $N^{-1}\sum_{k=1}^N e^{i\theta_k}$ is invariant under relabeling the
oscillators by any permutation $\sigma \in S_N$. -/
theorem kuramotoMeanField_comp_perm (N : ℕ) (θ : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Dynamics.kuramotoMeanField N (θ ∘ σ) = Dynamics.kuramotoMeanField N θ := by
  simp only [Dynamics.kuramotoMeanField_def, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ (fun j : Fin N ↦ Complex.exp (Complex.I * (θ j : ℂ)))

/-- The Kuramoto order parameter $R = |N^{-1}\sum_{k=1}^N e^{i\theta_k}|$ is invariant under any
permutation $\sigma \in S_N$. -/
theorem kuramotoOrderParam_comp_perm (N : ℕ) (θ : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Dynamics.kuramotoOrderParam N (θ ∘ σ) = Dynamics.kuramotoOrderParam N θ := by
  simp only [Dynamics.kuramotoOrderParam_def, kuramotoMeanField_comp_perm]

/-- $S_N$ permutation equivariance of the unrescaled two- and three-body phase vector field
(Eq. (1)). -/
theorem twoThreeBodyRHS_comp_perm (ω K₁ K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    twoThreeBodyRHS ω K₁ K₂ α β (θ ∘ σ) j = twoThreeBodyRHS ω K₁ K₂ α β θ (σ j) := by
  simp only [twoThreeBodyRHS_def, Function.comp_apply]
  have h₁ :
      (∑ k : Fin N, Real.sin (θ (σ k) - θ (σ j) + α)) =
        ∑ k : Fin N, Real.sin (θ k - θ (σ j) + α) :=
    Equiv.sum_comp σ (fun k : Fin N ↦ Real.sin (θ k - θ (σ j) + α))
  have h₂ :
      (∑ k : Fin N, ∑ l : Fin N, Real.sin (θ (σ k) + θ (σ l) - 2 * θ (σ j) + β)) =
        ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ (σ j) + β) := by
    have h_inner (k : Fin N) :
        (∑ l : Fin N, Real.sin (θ (σ k) + θ (σ l) - 2 * θ (σ j) + β)) =
          ∑ l : Fin N, Real.sin (θ (σ k) + θ l - 2 * θ (σ j) + β) :=
      Equiv.sum_comp σ (fun l : Fin N ↦ Real.sin (θ (σ k) + θ l - 2 * θ (σ j) + β))
    simp_rw [h_inner]
    exact Equiv.sum_comp σ (fun k : Fin N ↦ ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ (σ j) + β))
  rw [h₁, h₂]

/-- $S_N$ permutation equivariance of the rescaled two- and three-body phase vector field. -/
theorem rescaledTwoThreeBodyRHS_comp_perm (K α β : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β (θ ∘ σ) j = rescaledTwoThreeBodyRHS K α β θ (σ j) := by
  simp only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_comp_perm]

/-- Uniform phase-shift invariance $\theta_k \mapsto \theta_k + \chi$ of Eq. (1). -/
theorem twoThreeBodyRHS_add_const (ω K₁ K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (χ : ℝ) (j : Fin N) :
    twoThreeBodyRHS ω K₁ K₂ α β (fun k ↦ θ k + χ) j = twoThreeBodyRHS ω K₁ K₂ α β θ j := by
  simp only [twoThreeBodyRHS_def]
  have h₁ (k : Fin N) : θ k + χ - (θ j + χ) + α = θ k - θ j + α := by ring
  have h₂ (k l : Fin N) :
      θ k + χ + (θ l + χ) - 2 * (θ j + χ) + β = θ k + θ l - 2 * θ j + β := by ring
  simp_rw [h₁, h₂]

/-- Uniform phase-shift invariance $\theta_k \mapsto \theta_k + \chi$ of the rescaled phase
vector field. -/
theorem rescaledTwoThreeBodyRHS_add_const (K α β : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (χ : ℝ) (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β (fun k ↦ θ k + χ) j = rescaledTwoThreeBodyRHS K α β θ j := by
  simp only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_add_const]

/-- Uniform phase-shift invariance $(\psi, \theta_j) \mapsto (\psi + \chi, \theta_j + \chi)$ of
the order-parameter vector field Eq. (2). -/
theorem orderParamPhaseRHS_add_const (K α β R ψ θj χ : ℝ) :
    orderParamPhaseRHS K α β R (ψ + χ) (θj + χ) = orderParamPhaseRHS K α β R ψ θj := by
  simp only [orderParamPhaseRHS_def]
  have h₁ : ψ + χ - (θj + χ) + α = ψ - θj + α := by ring
  have h₂ : 2 * (ψ + χ) - 2 * (θj + χ) + β = 2 * ψ - 2 * θj + β := by ring
  rw [h₁, h₂]

/-! ### Co-Rotating Frame and Time-Rescaling Equivalence (Section II) -/

private theorem twoThreeBodyRHS_eq_add_mul_rescaled {K₁ : ℝ} (hK₁ : K₁ ≠ 0)
    (ω K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    twoThreeBodyRHS ω K₁ K₂ α β θ j =
      ω + K₁ * rescaledTwoThreeBodyRHS (K₂ / K₁) α β θ j := by
  simp only [twoThreeBodyRHS_def, rescaledTwoThreeBodyRHS_def, zero_add]
  have h₁ : K₁ * (1 / (N : ℝ)) = K₁ / (N : ℝ) := by ring
  have h₂ : K₁ * ((K₂ / K₁) / ((N : ℝ) ^ 2)) = K₂ / ((N : ℝ) ^ 2) := by
    rw [div_div, ← mul_div_assoc, mul_div_mul_left K₂ ((N : ℝ) ^ 2) hK₁]
  rw [mul_add, ← mul_assoc, h₁, ← mul_assoc, h₂, add_assoc]

/-- For $K_1 \neq 0$, transforming into the co-rotating frame and rescaling time $t \mapsto K_1 t$
via $\tilde{\theta}_j(s) = \theta_j(s / K_1) - (\omega / K_1) s$ converts Eq. (1) into the
rescaled dynamics with coupling ratio $K = K_2 / K_1$. -/
theorem hasDerivAt_rescaled_iff_twoThreeBody {K₁ : ℝ} (hK₁ : K₁ ≠ 0)
    (ω K₂ α β : ℝ) {N : ℕ} (θ : ℝ → Fin N → ℝ) (j : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ θ s j) (twoThreeBodyRHS ω K₁ K₂ α β (θ t) j) t ↔
      let θTilde : ℝ → Fin N → ℝ := fun s k ↦ θ (s / K₁) k - (ω / K₁) * s
      HasDerivAt (fun u ↦ θTilde u j)
        (rescaledTwoThreeBodyRHS (K₂ / K₁) α β (θTilde (K₁ * t)) j) (K₁ * t) := by
  dsimp only
  set θTilde : ℝ → Fin N → ℝ := fun s k ↦ θ (s / K₁) k - (ω / K₁) * s
  have h_shift :
      rescaledTwoThreeBodyRHS (K₂ / K₁) α β (θTilde (K₁ * t)) j =
        rescaledTwoThreeBodyRHS (K₂ / K₁) α β (θ t) j := by
    have h_eq : θTilde (K₁ * t) = fun k ↦ θ t k + (-(ω * t)) := by
      ext k
      simp only [θTilde, mul_div_cancel_left₀ t hK₁]
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ (ω * t) hK₁]
      ring
    rw [h_eq, rescaledTwoThreeBodyRHS_add_const]
  constructor
  · intro hθ
    have hθ_at :
        HasDerivAt (fun s ↦ θ s j) (twoThreeBodyRHS ω K₁ K₂ α β (θ t) j) ((K₁ * t) / K₁) := by
      rwa [mul_div_cancel_left₀ t hK₁]
    have h_div : HasDerivAt (fun u ↦ u / K₁) (1 / K₁) (K₁ * t) :=
      (hasDerivAt_id (K₁ * t)).div_const K₁
    have h_lin : HasDerivAt (fun u ↦ (ω / K₁) * u) (ω / K₁) (K₁ * t) := by
      simpa using (hasDerivAt_id (K₁ * t)).const_mul (ω / K₁)
    have h_sub := ((hθ_at.comp (K₁ * t) h_div).sub h_lin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h_sub.congr_deriv ?_
    rw [h_shift, twoThreeBodyRHS_eq_add_mul_rescaled hK₁]
    ring_nf
    rw [mul_inv_cancel₀ hK₁, one_mul]
  · intro hθTilde
    have h_mul : HasDerivAt (fun s ↦ K₁ * s) K₁ t := by
      simpa using (hasDerivAt_id t).const_mul K₁
    have h_lin : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h_ev :
        (fun s ↦ θ s j) =ᶠ[nhds t]
          (((fun u ↦ θTilde u j) ∘ fun s ↦ K₁ * s) + fun s ↦ ω * s) :=
      Filter.Eventually.of_forall fun s ↦ by
        simp only [Function.comp_apply, Pi.add_apply, θTilde, mul_div_cancel_left₀ s hK₁]
        rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ (ω * s) hK₁]
        ring
    have h_add := ((hθTilde.comp t h_mul).add h_lin).congr_of_eventuallyEq h_ev
    refine h_add.congr_deriv ?_
    rw [h_shift, twoThreeBodyRHS_eq_add_mul_rescaled hK₁, mul_comm K₁, add_comm ω]

/-! ### Order-Parameter Form and Limiting Models (Section II, Eq. (2)) -/

private theorem kuramotoMeanField_pairwise_im (α : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    (Dynamics.kuramotoMeanField N θ *
      Complex.exp (Complex.I * ((α - θ j : ℝ) : ℂ))).im =
    (1 / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) := by
  rw [Dynamics.kuramotoMeanField_def, mul_assoc, Finset.sum_mul, ← Complex.ofReal_inv, one_div]
  simp_rw [← Complex.exp_add]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h_arg :
      Complex.I * (θ k : ℂ) + Complex.I * ((α - θ j : ℝ) : ℂ) =
        ((θ k - θ j + α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h_arg, Complex.exp_ofReal_mul_I_im]

private theorem kuramotoMeanField_threeBody_im (β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    ((Dynamics.kuramotoMeanField N θ) ^ 2 *
      Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ))).im =
    (1 / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) := by
  rw [Dynamics.kuramotoMeanField_def, sq]
  have h_inv : (((N : ℝ)⁻¹ : ℂ) * ((N : ℝ)⁻¹ : ℂ)) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have h_prod :
      (((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))) *
        (((N : ℝ)⁻¹ : ℂ) * ∑ l : Fin N, Complex.exp (Complex.I * (θ l : ℂ))) *
        Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ)) =
      ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        ∑ k : Fin N, ∑ l : Fin N,
          Complex.exp (((θ k + θ l - 2 * θ j + β : ℝ) : ℂ) * Complex.I) := by
    calc
      (((N : ℝ)⁻¹ : ℂ) * ∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))) *
          (((N : ℝ)⁻¹ : ℂ) * ∑ l : Fin N, Complex.exp (Complex.I * (θ l : ℂ))) *
          Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ))
        = (((N : ℝ)⁻¹ : ℂ) * ((N : ℝ)⁻¹ : ℂ)) *
            (((∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))) *
              (∑ l : Fin N, Complex.exp (Complex.I * (θ l : ℂ)))) *
              Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ))) := by ring
      _ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ k : Fin N, ∑ l : Fin N,
              Complex.exp (Complex.I * (θ k : ℂ)) * Complex.exp (Complex.I * (θ l : ℂ)) *
                Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ)) := by
          rw [h_inv, Finset.sum_mul_sum, Finset.sum_mul]
          refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [Finset.sum_mul]
      _ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ k : Fin N, ∑ l : Fin N,
              Complex.exp (((θ k + θ l - 2 * θ j + β : ℝ) : ℂ) * Complex.I) := by
          refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
  rw [h_prod, one_div]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum, Complex.exp_ofReal_mul_I_im]

/-- Whenever the Kuramoto mean field admits a polar representation $Z = R e^{i\psi}$ (including
when $R = 0$), the rescaled sum vector field equals the order-parameter form Eq. (2). -/
theorem rescaledTwoThreeBodyRHS_eq_orderParamPhaseRHS (K α β R ψ : ℝ) {N : ℕ}
    (θ : Fin N → ℝ)
    (hZ : Dynamics.kuramotoMeanField N θ = (R : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))
    (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β θ j = orderParamPhaseRHS K α β R ψ (θ j) := by
  have h₁ : (1 / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) = R * Real.sin (ψ - θ j + α) := by
    rw [← kuramotoMeanField_pairwise_im, hZ, mul_assoc, ← Complex.exp_add]
    have h_arg :
        Complex.I * (ψ : ℂ) + Complex.I * ((α - θ j : ℝ) : ℂ) =
          ((ψ - θ j + α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h_arg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have h₂ :
      (1 / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) =
        R ^ 2 * Real.sin (2 * ψ - 2 * θ j + β) := by
    rw [← kuramotoMeanField_threeBody_im, hZ, sq]
    have h_prod :
        ((R : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
          ((R : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
          Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ)) =
        ((R ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * ψ - 2 * θ j + β : ℝ) : ℂ) * Complex.I) := by
      calc
        ((R : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) *
            Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ))
          = ((R : ℂ) * (R : ℂ)) *
              (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) *
                Complex.exp (Complex.I * ((β - 2 * θ j : ℝ) : ℂ))) := by ring
        _ = ((R ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * ψ - 2 * θ j + β : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          · push_cast
            ring
          · congr 1
            push_cast
            ring
    rw [h_prod]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  simp only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def, orderParamPhaseRHS_def, zero_add]
  rw [h₁, div_eq_mul_one_div K ((N : ℝ) ^ 2), mul_assoc K, h₂, ← mul_assoc]

/-- Every phase configuration $\theta \in \mathbb{R}^N$ admits an order-parameter phase $\psi$
such that $Z = R e^{i\psi}$ with $R = |Z|$. -/
theorem exists_kuramotoMeanField_polar (N : ℕ) (θ : Fin N → ℝ) :
    ∃ ψ : ℝ, Dynamics.kuramotoMeanField N θ =
      (Dynamics.kuramotoOrderParam N θ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) := by
  refine ⟨Complex.arg (Dynamics.kuramotoMeanField N θ), ?_⟩
  rw [Dynamics.kuramotoOrderParam_def, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I (Dynamics.kuramotoMeanField N θ)).symm

/-- Canonical order-parameter identity using $R = |Z|$ and $\psi = \arg Z$. -/
theorem rescaledTwoThreeBodyRHS_eq_orderParamPhaseRHS_canonical (K α β : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β θ j =
      orderParamPhaseRHS K α β (Dynamics.kuramotoOrderParam N θ)
        (Complex.arg (Dynamics.kuramotoMeanField N θ)) (θ j) := by
  refine rescaledTwoThreeBodyRHS_eq_orderParamPhaseRHS K α β _ _ θ ?_ j
  rw [Dynamics.kuramotoOrderParam_def, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I (Dynamics.kuramotoMeanField N θ)).symm

/-- At $K = 0$, the rescaled model reduces to the identical Kuramoto–Sakaguchi model. -/
theorem rescaledTwoThreeBodyRHS_zero (α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    rescaledTwoThreeBodyRHS 0 α β θ j =
      (1 / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) := by
  simp [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def]

/-- At $K = 0$, Eq. (2) reduces to the order-parameter Kuramoto–Sakaguchi vector field. -/
theorem orderParamPhaseRHS_zero (α β R ψ θj : ℝ) :
    orderParamPhaseRHS 0 α β R ψ θj = R * Real.sin (ψ - θj + α) := by
  simp [orderParamPhaseRHS_def]

/-- At $K_1 = 0$, Eq. (1) reduces to the pure three-body phase oscillator model. -/
theorem twoThreeBodyRHS_zero_K1 (ω K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    twoThreeBodyRHS ω 0 K₂ α β θ j =
      ω + (K₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) := by
  simp [twoThreeBodyRHS_def]

/-! ### Stuart–Landau Ensemble Symmetries and Phase Reduction (Appendix A, Eqs. (A1)–(A8)) -/

/-- Exchange symmetry $W_k \leftrightarrow W_\ell$ of the Stuart–Landau three-body kernel in
Eq. (A1). -/
theorem stuartLandauThreeBodyTerm_swap (Wk Wl Wj : ℂ) :
    stuartLandauThreeBodyTerm Wk Wl Wj = stuartLandauThreeBodyTerm Wl Wk Wj := by
  simp only [stuartLandauThreeBodyTerm_def, mul_comm Wk Wl]

private theorem normSq_exp_I_mul (χ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (χ : ℂ))) = 1 := by
  rw [mul_comm Complex.I, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ← sq, ← sq, Real.cos_sq_add_sin_sq]

private theorem normSq_mul_exp_I (W : ℂ) (χ : ℝ) :
    Complex.normSq (W * Complex.exp (Complex.I * (χ : ℂ))) = Complex.normSq W := by
  rw [map_mul, normSq_exp_I_mul, mul_one]

private theorem exp_I_mul_star_exp_I (χ : ℝ) :
    Complex.exp (Complex.I * (χ : ℂ)) * star (Complex.exp (Complex.I * (χ : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  have h_zero : Complex.I * (χ : ℂ) + -Complex.I * (χ : ℂ) = 0 := by ring
  rw [h_zero, Complex.exp_zero]

/-- $U(1)$ rotational equivariance of the Stuart–Landau three-body kernel under
$W_m \mapsto W_m e^{i\chi}$. -/
theorem stuartLandauThreeBodyTerm_rot (Wk Wl Wj : ℂ) (χ : ℝ) :
    stuartLandauThreeBodyTerm
      (Wk * Complex.exp (Complex.I * (χ : ℂ)))
      (Wl * Complex.exp (Complex.I * (χ : ℂ)))
      (Wj * Complex.exp (Complex.I * (χ : ℂ))) =
    stuartLandauThreeBodyTerm Wk Wl Wj * Complex.exp (Complex.I * (χ : ℂ)) := by
  simp only [stuartLandauThreeBodyTerm_def, star_mul, normSq_mul_exp_I]
  set e : ℂ := Complex.exp (Complex.I * (χ : ℂ))
  calc
    Wk * e * (Wl * e) * (star e * star Wj) - ((Complex.normSq Wj : ℝ) : ℂ) * (Wj * e)
      = Wk * Wl * star Wj * e * (e * star e) - ((Complex.normSq Wj : ℝ) : ℂ) * Wj * e := by ring
    _ = (Wk * Wl * star Wj - ((Complex.normSq Wj : ℝ) : ℂ) * Wj) * e := by
      rw [exp_I_mul_star_exp_I, mul_one]
      ring

/-- Global $U(1)$ rotational equivariance of the full coupled Stuart–Landau vector field
Eq. (A1). -/
theorem stuartLandauRHS_rot (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) {N : ℕ}
    (W : Fin N → ℂ) (χ : ℝ) (j : Fin N) :
    stuartLandauRHS ωTilde c₁ c₂ c₃ κ₁ κ₂
      (fun k ↦ W k * Complex.exp (Complex.I * (χ : ℂ))) j =
    stuartLandauRHS ωTilde c₁ c₂ c₃ κ₁ κ₂ W j * Complex.exp (Complex.I * (χ : ℂ)) := by
  simp only [stuartLandauRHS_def, normSq_mul_exp_I, stuartLandauThreeBodyTerm_rot]
  have h₁ :
      (∑ k : Fin N,
        (W k * Complex.exp (Complex.I * (χ : ℂ)) - W j * Complex.exp (Complex.I * (χ : ℂ)))) =
      (∑ k : Fin N, (W k - W j)) * Complex.exp (Complex.I * (χ : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h₂ :
      (∑ k : Fin N, ∑ l : Fin N,
        stuartLandauThreeBodyTerm (W k) (W l) (W j) * Complex.exp (Complex.I * (χ : ℂ))) =
      (∑ k : Fin N, ∑ l : Fin N, stuartLandauThreeBodyTerm (W k) (W l) (W j)) *
        Complex.exp (Complex.I * (χ : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h₁, h₂]
  ring

/-- Vanishing of the Stuart–Landau three-body kernel when all three oscillators synchronize
($W_k = W_\ell = W_j = W$). -/
theorem stuartLandauThreeBodyTerm_sync (W : ℂ) :
    stuartLandauThreeBodyTerm W W W = 0 := by
  simp only [stuartLandauThreeBodyTerm_def]
  have h_norm : W * star W = ((Complex.normSq W : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  calc
    W * W * star W - ((Complex.normSq W : ℝ) : ℂ) * W
      = W * (W * star W) - ((Complex.normSq W : ℝ) : ℂ) * W := by ring
    _ = 0 := by
      rw [h_norm]
      ring

/-- On the synchronized unit limit cycle $W_k = e^{i\theta}$ for all $k$, both coupling sums in
Eq. (A1) vanish and the vector field reduces to $i(\tilde{\omega} - c_2) e^{i\theta}$. -/
theorem stuartLandauRHS_unit_sync (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) {N : ℕ}
    (θ : ℝ) (j : Fin N) :
    stuartLandauRHS ωTilde c₁ c₂ c₃ κ₁ κ₂
      (fun _ ↦ Complex.exp (Complex.I * (θ : ℂ))) j =
    Complex.I * ((ωTilde - c₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  simp only [stuartLandauRHS_def, sub_self, Finset.sum_const_zero, mul_zero, add_zero,
    stuartLandauThreeBodyTerm_sync, normSq_exp_I_mul]
  push_cast
  ring

/-- Inner product of the phase response $\mathbf{Z}(\theta)$ with the uncoupled Stuart–Landau
vector field on the unit circle equals the natural frequency $\tilde{\omega} - c_2$ in Eq. (A3). -/
theorem stuartLandauPhaseResponse_dot_uncoupled (ωTilde c₂ θ : ℝ) :
    let z := Complex.I * ((ωTilde - c₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    (stuartLandauPhaseResponse c₂ θ).1 * z.re +
      (stuartLandauPhaseResponse c₂ θ).2 * z.im = ωTilde - c₂ := by
  dsimp only
  rw [mul_comm Complex.I (θ : ℂ)]
  simp only [stuartLandauPhaseResponse_def, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, neg_zero,
    zero_add, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h_pyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination (ωTilde - c₂) * h_pyth

private theorem stuartLandauPhaseResponse_dot_complex (c₂ θ : ℝ) (z : ℂ) :
    (stuartLandauPhaseResponse c₂ θ).1 * z.re +
      (stuartLandauPhaseResponse c₂ θ).2 * z.im =
    ((1 - Complex.I * (c₂ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) * z).im := by
  have h_exp : Complex.exp (-Complex.I * (θ : ℂ)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [h_exp]
  simp only [stuartLandauPhaseResponse_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  ring

private theorem coupling_phaseResponse_im (c c₂ φ : ℝ) :
    (((1 + c * c₂ : ℝ) + Complex.I * (c - c₂ : ℝ)) *
      (Complex.exp (Complex.I * (φ : ℂ)) - 1)).im =
    Real.sqrt ((1 + c ^ 2) * (1 + c₂ ^ 2)) *
      Real.sin (φ + Complex.arg ((1 + c * c₂ : ℝ) + Complex.I * (c - c₂ : ℝ))) - (c - c₂) := by
  set w : ℂ := (1 + c * c₂ : ℝ) + Complex.I * (c - c₂ : ℝ)
  have hw_re : w.re = 1 + c * c₂ := by simp [w]
  have hw_im : w.im = c - c₂ := by simp [w]
  have hw_ne : w ≠ 0 := by
    intro hw
    have h1 : 1 + c * c₂ = 0 := hw_re ▸ congrArg Complex.re hw
    have h2 : c - c₂ = 0 := hw_im ▸ congrArg Complex.im hw
    nlinarith [sq_nonneg c, sq_nonneg c₂]
  have hw_norm : ‖w‖ = Real.sqrt ((1 + c ^ 2) * (1 + c₂ ^ 2)) := by
    rw [Complex.norm_def]
    congr 1
    rw [Complex.normSq_apply, hw_re, hw_im]
    ring
  have h_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  have hw_cos : ‖w‖ * Real.cos (Complex.arg w) = w.re := by
    rw [Complex.cos_arg hw_ne, mul_div_cancel₀ _ h_norm_ne]
  have hw_sin : ‖w‖ * Real.sin (Complex.arg w) = w.im := by
    rw [Complex.sin_arg w, mul_div_cancel₀ _ h_norm_ne]
  rw [mul_comm Complex.I (φ : ℂ)]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  calc
    w.re * (Real.sin φ - 0) + w.im * (Real.cos φ - 1)
      = (‖w‖ * Real.cos (Complex.arg w)) * Real.sin φ +
          (‖w‖ * Real.sin (Complex.arg w)) * Real.cos φ - w.im := by
        rw [hw_cos, hw_sin]
        ring
    _ = ‖w‖ * (Real.sin φ * Real.cos (Complex.arg w) +
          Real.cos φ * Real.sin (Complex.arg w)) - (c - c₂) := by
        rw [hw_im]
        ring
    _ = Real.sqrt ((1 + c ^ 2) * (1 + c₂ ^ 2)) * Real.sin (φ + Complex.arg w) - (c - c₂) := by
        rw [← Real.sin_add φ (Complex.arg w), hw_norm]

/-- Exact evaluation of the two-body phase coupling
$\mathbf{Z}(\theta_j) \cdot \mathbf{p}_1(\theta_k, \theta_j)$ in Eq. (A3) in terms of the effective
phase lag $\alpha$ from Eq. (A4). -/
theorem stuartLandauPhaseResponse_dot_twoBody (c₁ c₂ θk θj : ℝ) :
    (stuartLandauPhaseResponse c₂ θj).1 * (stuartLandauTwoBodyCoupling c₁ θk θj).1 +
      (stuartLandauPhaseResponse c₂ θj).2 * (stuartLandauTwoBodyCoupling c₁ θk θj).2 =
    Real.sqrt ((1 + c₁ ^ 2) * (1 + c₂ ^ 2)) *
      Real.sin (θk - θj + stuartLandauReducedAlpha c₁ c₂) - (c₁ - c₂) := by
  simp only [stuartLandauTwoBodyCoupling_def, stuartLandauReducedAlpha_def]
  rw [stuartLandauPhaseResponse_dot_complex]
  have h_prod :
      (1 - Complex.I * (c₂ : ℂ)) * Complex.exp (-Complex.I * (θj : ℂ)) *
        ((1 + Complex.I * (c₁ : ℂ)) *
          (Complex.exp (Complex.I * (θk : ℂ)) - Complex.exp (Complex.I * (θj : ℂ)))) =
      ((1 + c₁ * c₂ : ℝ) + Complex.I * (c₁ - c₂ : ℝ)) *
        (Complex.exp (Complex.I * ((θk - θj : ℝ) : ℂ)) - 1) := by
    have h₁ :
        (1 - Complex.I * (c₂ : ℂ)) * (1 + Complex.I * (c₁ : ℂ)) =
          (1 + c₁ * c₂ : ℝ) + Complex.I * (c₁ - c₂ : ℝ) := by
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(c₁ : ℂ) * (c₂ : ℂ) * hI
    have h₂ :
        Complex.exp (-Complex.I * (θj : ℂ)) *
          (Complex.exp (Complex.I * (θk : ℂ)) - Complex.exp (Complex.I * (θj : ℂ))) =
        Complex.exp (Complex.I * ((θk - θj : ℝ) : ℂ)) - 1 := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : -Complex.I * (θj : ℂ) + Complex.I * (θk : ℂ) =
          Complex.I * ((θk - θj : ℝ) : ℂ) := by
        push_cast
        ring
      have hb : -Complex.I * (θj : ℂ) + Complex.I * (θj : ℂ) = 0 := by ring
      rw [ha, hb, Complex.exp_zero]
    calc
      (1 - Complex.I * (c₂ : ℂ)) * Complex.exp (-Complex.I * (θj : ℂ)) *
          ((1 + Complex.I * (c₁ : ℂ)) *
            (Complex.exp (Complex.I * (θk : ℂ)) - Complex.exp (Complex.I * (θj : ℂ))))
        = ((1 - Complex.I * (c₂ : ℂ)) * (1 + Complex.I * (c₁ : ℂ))) *
            (Complex.exp (-Complex.I * (θj : ℂ)) *
              (Complex.exp (Complex.I * (θk : ℂ)) - Complex.exp (Complex.I * (θj : ℂ)))) := by ring
      _ = ((1 + c₁ * c₂ : ℝ) + Complex.I * (c₁ - c₂ : ℝ)) *
            (Complex.exp (Complex.I * ((θk - θj : ℝ) : ℂ)) - 1) := by rw [h₁, h₂]
  rw [h_prod, coupling_phaseResponse_im]

/-- Exact evaluation of the three-body phase coupling
$\mathbf{Z}(\theta_j) \cdot \mathbf{p}_2(\theta_k, \theta_\ell, \theta_j)$ in Eq. (A3) in terms of
the effective phase lag $\beta$ from Eq. (A5). -/
theorem stuartLandauPhaseResponse_dot_threeBody (c₃ c₂ θk θl θj : ℝ) :
    (stuartLandauPhaseResponse c₂ θj).1 * (stuartLandauThreeBodyCoupling c₃ θk θl θj).1 +
      (stuartLandauPhaseResponse c₂ θj).2 * (stuartLandauThreeBodyCoupling c₃ θk θl θj).2 =
    Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) *
      Real.sin (θk + θl - 2 * θj + stuartLandauReducedBeta c₃ c₂) - (c₃ - c₂) := by
  simp only [stuartLandauThreeBodyCoupling_def, stuartLandauReducedBeta_def,
    stuartLandauThreeBodyTerm_def, normSq_exp_I_mul]
  rw [stuartLandauPhaseResponse_dot_complex]
  have h_prod :
      (1 - Complex.I * (c₂ : ℂ)) * Complex.exp (-Complex.I * (θj : ℂ)) *
        ((1 + Complex.I * (c₃ : ℂ)) *
          (Complex.exp (Complex.I * (θk : ℂ)) * Complex.exp (Complex.I * (θl : ℂ)) *
            star (Complex.exp (Complex.I * (θj : ℂ))) -
            ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θj : ℂ)))) =
      ((1 + c₃ * c₂ : ℝ) + Complex.I * (c₃ - c₂ : ℝ)) *
        (Complex.exp (Complex.I * ((θk + θl - 2 * θj : ℝ) : ℂ)) - 1) := by
    have h₁ :
        (1 - Complex.I * (c₂ : ℂ)) * (1 + Complex.I * (c₃ : ℂ)) =
          (1 + c₃ * c₂ : ℝ) + Complex.I * (c₃ - c₂ : ℝ) := by
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(c₃ : ℂ) * (c₂ : ℂ) * hI
    have h_star :
        star (Complex.exp (Complex.I * (θj : ℂ))) = Complex.exp (-Complex.I * (θj : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h₂ :
        Complex.exp (-Complex.I * (θj : ℂ)) *
          (Complex.exp (Complex.I * (θk : ℂ)) * Complex.exp (Complex.I * (θl : ℂ)) *
            star (Complex.exp (Complex.I * (θj : ℂ))) -
            ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θj : ℂ))) =
        Complex.exp (Complex.I * ((θk + θl - 2 * θj : ℝ) : ℂ)) - 1 := by
      rw [h_star, Complex.ofReal_one, one_mul, mul_sub]
      simp_rw [← Complex.exp_add]
      have ha :
          -Complex.I * (θj : ℂ) + (Complex.I * (θk : ℂ) + Complex.I * (θl : ℂ) +
            -Complex.I * (θj : ℂ)) =
          Complex.I * ((θk + θl - 2 * θj : ℝ) : ℂ) := by
        push_cast
        ring
      have hb : -Complex.I * (θj : ℂ) + Complex.I * (θj : ℂ) = 0 := by ring
      rw [ha, hb, Complex.exp_zero]
    calc
      (1 - Complex.I * (c₂ : ℂ)) * Complex.exp (-Complex.I * (θj : ℂ)) *
          ((1 + Complex.I * (c₃ : ℂ)) *
            (Complex.exp (Complex.I * (θk : ℂ)) * Complex.exp (Complex.I * (θl : ℂ)) *
              star (Complex.exp (Complex.I * (θj : ℂ))) -
              ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θj : ℂ))))
        = ((1 - Complex.I * (c₂ : ℂ)) * (1 + Complex.I * (c₃ : ℂ))) *
            (Complex.exp (-Complex.I * (θj : ℂ)) *
              (Complex.exp (Complex.I * (θk : ℂ)) * Complex.exp (Complex.I * (θl : ℂ)) *
                star (Complex.exp (Complex.I * (θj : ℂ))) -
                ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θj : ℂ)))) := by ring
      _ = ((1 + c₃ * c₂ : ℝ) + Complex.I * (c₃ - c₂ : ℝ)) *
            (Complex.exp (Complex.I * ((θk + θl - 2 * θj : ℝ) : ℂ)) - 1) := by rw [h₁, h₂]
  rw [h_prod, coupling_phaseResponse_im]

/-- Exact phase-reduction identity (Appendix A, Eq. (A3) $\implies$ Eq. (1)): evaluating the
phase-reduced Stuart–Landau equation with effective parameters $(\alpha, \beta, K_1, K_2, \omega)$
from Eqs. (A4)–(A8) yields `twoThreeBodyRHS`. -/
theorem stuartLandau_phaseReduction_exact (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) :
    (ωTilde - c₂) +
      (κ₁ / (N : ℝ)) * ∑ k : Fin N,
        ((stuartLandauPhaseResponse c₂ (θ j)).1 *
          (stuartLandauTwoBodyCoupling c₁ (θ k) (θ j)).1 +
        (stuartLandauPhaseResponse c₂ (θ j)).2 *
          (stuartLandauTwoBodyCoupling c₁ (θ k) (θ j)).2) +
      (κ₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
        ((stuartLandauPhaseResponse c₂ (θ j)).1 *
          (stuartLandauThreeBodyCoupling c₃ (θ k) (θ l) (θ j)).1 +
        (stuartLandauPhaseResponse c₂ (θ j)).2 *
          (stuartLandauThreeBodyCoupling c₃ (θ k) (θ l) (θ j)).2) =
    twoThreeBodyRHS
      (stuartLandauReducedOmega ωTilde c₁ c₂ c₃ κ₁ κ₂)
      (stuartLandauReducedK1 κ₁ c₁ c₂)
      (stuartLandauReducedK2 κ₂ c₃ c₂)
      (stuartLandauReducedAlpha c₁ c₂)
      (stuartLandauReducedBeta c₃ c₂) θ j := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos j))
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  simp_rw [stuartLandauPhaseResponse_dot_twoBody, stuartLandauPhaseResponse_dot_threeBody]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h_sum3 :
      (∑ k : Fin N, ∑ l : Fin N,
        (Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) *
          Real.sin (θ k + θ l - 2 * θ j + stuartLandauReducedBeta c₃ c₂) - (c₃ - c₂))) =
      Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) *
        (∑ k : Fin N, ∑ l : Fin N,
          Real.sin (θ k + θ l - 2 * θ j + stuartLandauReducedBeta c₃ c₂)) -
        ((N : ℝ) ^ 2) * (c₃ - c₂) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h_sum3]
  simp only [twoThreeBodyRHS_def, stuartLandauReducedOmega_def, stuartLandauReducedK1_def,
    stuartLandauReducedK2_def]
  have h₁ : (κ₁ / (N : ℝ)) * ((N : ℝ) * (c₁ - c₂)) = κ₁ * (c₁ - c₂) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hN]
  have h₂ : (κ₂ / ((N : ℝ) ^ 2)) * (((N : ℝ) ^ 2) * (c₃ - c₂)) = κ₂ * (c₃ - c₂) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hN2]
  calc
    ωTilde - c₂ +
        (κ₁ / (N : ℝ)) *
          (Real.sqrt ((1 + c₁ ^ 2) * (1 + c₂ ^ 2)) *
            ∑ k : Fin N, Real.sin (θ k - θ j + stuartLandauReducedAlpha c₁ c₂) -
            (N : ℝ) * (c₁ - c₂)) +
        (κ₂ / ((N : ℝ) ^ 2)) *
          (Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) *
            ∑ k : Fin N, ∑ l : Fin N,
              Real.sin (θ k + θ l - 2 * θ j + stuartLandauReducedBeta c₃ c₂) -
            (N : ℝ) ^ 2 * (c₃ - c₂))
      = ωTilde - c₂ - (κ₁ / (N : ℝ)) * ((N : ℝ) * (c₁ - c₂)) -
          (κ₂ / ((N : ℝ) ^ 2)) * (((N : ℝ) ^ 2) * (c₃ - c₂)) +
          (κ₁ * Real.sqrt ((1 + c₁ ^ 2) * (1 + c₂ ^ 2)) / (N : ℝ)) *
            ∑ k : Fin N, Real.sin (θ k - θ j + stuartLandauReducedAlpha c₁ c₂) +
          (κ₂ * Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) / (N : ℝ) ^ 2) *
            ∑ k : Fin N, ∑ l : Fin N,
              Real.sin (θ k + θ l - 2 * θ j + stuartLandauReducedBeta c₃ c₂) := by ring
    _ = ωTilde - c₂ - κ₁ * (c₁ - c₂) - κ₂ * (c₃ - c₂) +
          (κ₁ * Real.sqrt ((1 + c₁ ^ 2) * (1 + c₂ ^ 2)) / (N : ℝ)) *
            ∑ k : Fin N, Real.sin (θ k - θ j + stuartLandauReducedAlpha c₁ c₂) +
          (κ₂ * Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) / (N : ℝ) ^ 2) *
            ∑ k : Fin N, ∑ l : Fin N,
              Real.sin (θ k + θ l - 2 * θ j + stuartLandauReducedBeta c₃ c₂) := by
        rw [h₁, h₂]

/-- Averaging Eq. (A3) over the fast carrier phase $\chi \in [0, 2\pi)$ leaves the reduced
vector field unchanged because Eq. (A1) is $U(1)$-rotationally symmetric. -/
theorem stuartLandau_phaseReduction_phaseAverage (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) :
    Dynamics.phaseAverage (fun χ ↦
      (ωTilde - c₂) +
        (κ₁ / (N : ℝ)) * ∑ k : Fin N,
          ((stuartLandauPhaseResponse c₂ (χ + θ j)).1 *
            (stuartLandauTwoBodyCoupling c₁ (χ + θ k) (χ + θ j)).1 +
          (stuartLandauPhaseResponse c₂ (χ + θ j)).2 *
            (stuartLandauTwoBodyCoupling c₁ (χ + θ k) (χ + θ j)).2) +
        (κ₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
          ((stuartLandauPhaseResponse c₂ (χ + θ j)).1 *
            (stuartLandauThreeBodyCoupling c₃ (χ + θ k) (χ + θ l) (χ + θ j)).1 +
          (stuartLandauPhaseResponse c₂ (χ + θ j)).2 *
            (stuartLandauThreeBodyCoupling c₃ (χ + θ k) (χ + θ l) (χ + θ j)).2)) =
    twoThreeBodyRHS
      (stuartLandauReducedOmega ωTilde c₁ c₂ c₃ κ₁ κ₂)
      (stuartLandauReducedK1 κ₁ c₁ c₂)
      (stuartLandauReducedK2 κ₂ c₃ c₂)
      (stuartLandauReducedAlpha c₁ c₂)
      (stuartLandauReducedBeta c₃ c₂) θ j := by
  have h_const :
      (fun χ : ℝ ↦
        (ωTilde - c₂) +
          (κ₁ / (N : ℝ)) * ∑ k : Fin N,
            ((stuartLandauPhaseResponse c₂ (χ + θ j)).1 *
              (stuartLandauTwoBodyCoupling c₁ (χ + θ k) (χ + θ j)).1 +
            (stuartLandauPhaseResponse c₂ (χ + θ j)).2 *
              (stuartLandauTwoBodyCoupling c₁ (χ + θ k) (χ + θ j)).2) +
          (κ₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N,
            ((stuartLandauPhaseResponse c₂ (χ + θ j)).1 *
              (stuartLandauThreeBodyCoupling c₃ (χ + θ k) (χ + θ l) (χ + θ j)).1 +
            (stuartLandauPhaseResponse c₂ (χ + θ j)).2 *
              (stuartLandauThreeBodyCoupling c₃ (χ + θ k) (χ + θ l) (χ + θ j)).2)) =
      fun _ ↦
        twoThreeBodyRHS
          (stuartLandauReducedOmega ωTilde c₁ c₂ c₃ κ₁ κ₂)
          (stuartLandauReducedK1 κ₁ c₁ c₂)
          (stuartLandauReducedK2 κ₂ c₃ c₂)
          (stuartLandauReducedAlpha c₁ c₂)
          (stuartLandauReducedBeta c₃ c₂) θ j := by
    ext χ
    have h_shift : (fun m : Fin N ↦ χ + θ m) = fun m : Fin N ↦ θ m + χ := by
      ext m
      ring
    rw [stuartLandau_phaseReduction_exact ωTilde c₁ c₂ c₃ κ₁ κ₂ (fun m ↦ χ + θ m) j,
      h_shift, twoThreeBodyRHS_add_const]
  rw [h_const, Dynamics.phaseAverage_const]

end Papers.arxiv_2309_09265
