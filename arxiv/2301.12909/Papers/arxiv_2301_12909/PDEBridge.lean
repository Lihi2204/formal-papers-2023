module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.Basic
public import Papers.arxiv_2301_12909.TransferMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PDE-to-Transfer-Matrix Bridge and Non-Vacuity Witnesses

Connects the space-time fractional diffusion PDE formulations (`IsCaputoDiffusionSolution1D`,
`IsCaputoDiffusionSolution2D`, `IsDNWRIterate1D`) in `Papers.arxiv_2301_12909.Basic` to the
Laplace-transformed subdomain BVP solutions and transfer matrix (`SplitParams.uHatMid`,
`SplitParams.uHatLeft`, `SplitParams.uHatRight`, `SplitParams.wHatNext`, `SplitParams.ρHat`,
`SplitParams.ρHatOpt`) in `SubdomainSystem` and `TransferMatrix`:

1. **Homogeneous 1D error reduction** (`Model_Problem_and_Algorithms.tex:12,61`,
   `Proof_DNWR.tex:3-35`): `CaputoTimeRegular`, `caputoTimeDeriv_sub`,
   `IsCaputoTransmissionSolution1D`, `isDNWRIterate1D_error_of_transmission_solution`,
   `isDNWRIterate1D_error_of_solution`, and `isDNWRIterate1D_error_of_diffusion_solution`, proving
   that subtracting an inhomogeneous 1D DNWR iterate (with per-interface relaxation `θ`) from a
   transmission or piecewise-smooth global solution yields a homogeneous `IsDNWRIterate1D` step
   under subdomain-within `DifferentiableWithinAt` regularity and one-sided `derivWithin`
   conormal flux matching.
2. **1D subdomain BVP uniqueness and Laplace transfer-matrix bridge**
   (`Proof_DNWR.tex:3-66,160-163`): `eq_zero_of_reaction_diffusion_bvp`,
   `eq_zero_of_reaction_diffusion_bvp_complex`, `SplitParams.laplace_subdomain_bvp_unique`,
   `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHat`, and
   `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHatOpt`, proving subdomain-$C^1$ / interior-$C^2$
   uniqueness of the Laplace-transformed subdomain BVPs and deriving
   $\hat{\mathbf{w}}^{(k)}(s) = \hat{\rho}(s^\nu, \theta)\,\hat{\mathbf{w}}^{(k-1)}(s)$ and
   its optimal-relaxation specialization $\hat{\rho}_{\mathrm{opt}}(s^\nu)$ directly from
   homogeneous `IsDNWRIterate1D`.
3. **2D Fourier sine eigenmode PDE bridge** (`Proof_DNWR2D.tex:2-6`):
   `isCaputoDiffusionSolution2D_sine_mode_iff` reducing homogeneous `IsCaputoDiffusionSolution2D`
   on $(a, b) \times (0, \pi) \times (0, T)$ for separable modes $U(x, t) \sin((n + 1) y)$ to the
   1D shifted fractional reaction-diffusion equation.
4. **Concrete non-vacuity witnesses**: `caputoDiffusionSolution2D_witness`,
   `dnwrIterate1D_three_subdomain_witness`, and `dnwrIterate1D_heterogeneous_error_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped Matrix Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. Linearity of `caputoTimeDeriv` and Homogeneous 1D Error Reduction -/

/-- Pointwise regularity condition ensuring linearity of `caputoTimeDeriv ν` at `t`. -/
def CaputoTimeRegular (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  if 2 * ν < 1 then
    (∀ τ, DifferentiableAt ℝ f τ) ∧
      MeasureTheory.RiemannLiouvilleIntegrable (1 - 2 * ν) 0 (deriv f) t
  else if 2 * ν = 1 then
    DifferentiableAt ℝ f t
  else if 2 * ν < 2 then
    (∀ τ, DifferentiableAt ℝ f τ) ∧ (∀ τ, DifferentiableAt ℝ (deriv f) τ) ∧
      MeasureTheory.RiemannLiouvilleIntegrable (2 - 2 * ν) 0 (iteratedDeriv 2 f) t
  else
    (∀ τ, DifferentiableAt ℝ f τ) ∧ DifferentiableAt ℝ (deriv f) t

/-- Unfolding identity for `CaputoTimeRegular`. -/
theorem caputoTimeRegular_def :
    CaputoTimeRegular = fun (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) ↦
      if 2 * ν < 1 then
        (∀ τ, DifferentiableAt ℝ f τ) ∧
          MeasureTheory.RiemannLiouvilleIntegrable (1 - 2 * ν) 0 (deriv f) t
      else if 2 * ν = 1 then
        DifferentiableAt ℝ f t
      else if 2 * ν < 2 then
        (∀ τ, DifferentiableAt ℝ f τ) ∧ (∀ τ, DifferentiableAt ℝ (deriv f) τ) ∧
          MeasureTheory.RiemannLiouvilleIntegrable (2 - 2 * ν) 0 (iteratedDeriv 2 f) t
      else
        (∀ τ, DifferentiableAt ℝ f τ) ∧ DifferentiableAt ℝ (deriv f) t := by
  delta CaputoTimeRegular; rfl

/-- Subtractivity of `caputoTimeDeriv ν` under `CaputoTimeRegular`. -/
theorem caputoTimeDeriv_sub {ν t : ℝ} {f g : ℝ → ℝ}
    (hf : CaputoTimeRegular ν f t) (hg : CaputoTimeRegular ν g t) :
    caputoTimeDeriv ν (fun τ ↦ f τ - g τ) t = caputoTimeDeriv ν f t - caputoTimeDeriv ν g t := by
  rw [CaputoTimeRegular] at hf hg; rw [caputoTimeDeriv_def, caputoTimeDeriv_def,
    caputoTimeDeriv_def]
  by_cases h1 : 2 * ν < 1
  · rw [ite_eq_left h1] at hf hg ⊢
    rw [ite_eq_left h1, ite_eq_left h1, MeasureTheory.caputoDerivOrder_def,
      MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_one,
      iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one,
      show deriv (fun τ ↦ f τ - g τ) =
        deriv f - deriv g from funext fun τ ↦ deriv_sub (hf.1 τ) (hg.1 τ)]
    exact MeasureTheory.riemannLiouvilleIntegral_sub hf.2 hg.2
  · rw [ite_eq_right h1] at hf hg ⊢; rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 2 * ν = 1
    · rw [ite_eq_left h2] at hf hg ⊢
      rw [ite_eq_left h2, ite_eq_left h2, iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one]
      exact deriv_sub hf hg
    · rw [ite_eq_right h2] at hf hg ⊢; rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : 2 * ν < 2
      · rw [ite_eq_left h3] at hf hg ⊢
        rw [ite_eq_left h3, ite_eq_left h3, MeasureTheory.caputoDerivOrder_def,
          MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
        have hd1 : deriv (fun τ ↦ f τ - g τ) = fun τ ↦ deriv f τ - deriv g τ :=
          funext fun τ ↦ deriv_sub (hf.1 τ) (hg.1 τ)
        have hd2 : iteratedDeriv 2 (fun τ ↦ f τ - g τ) =
            iteratedDeriv 2 f - iteratedDeriv 2 g := by
          ext τ
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
            Pi.sub_apply, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
            iteratedDeriv_one]
          exact deriv_sub (hf.2.1 τ) (hg.2.1 τ)
        rw [hd2]; exact MeasureTheory.riemannLiouvilleIntegral_sub hf.2.2 hg.2.2
      · rw [ite_eq_right h3] at hf hg ⊢; rw [ite_eq_right h3, ite_eq_right h3]
        have hd1 : deriv (fun τ ↦ f τ - g τ) = fun τ ↦ deriv f τ - deriv g τ :=
          funext fun τ ↦ deriv_sub (hf.1 τ) (hg.1 τ)
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
          iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        exact deriv_sub hf.2 hg.2

/-- Transmission formulation of the heterogeneous 1D Caputo fractional diffusion problem on
$N \ge 1$ subdomains with partition $x_0 < \dots < x_N$ and subdomain diffusivities $\kappa_i$:
interior PDE on each $(x_i, x_{i+1}) \times (0, T)$, outer Dirichlet BCs at $x_0, x_N$, initial
value on $(x_0, x_N)$, and continuity plus one-sided conormal flux matching across every interior
interface $x_{j+1}$. -/
def IsCaputoTransmissionSolution1D {N : ℕ} (hN : 0 < N) (ν T : ℝ)
    (x : Fin (N + 1) → ℝ) (κ : Fin N → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (g₀ g₁ u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) → ∀ t ∈ Ioo 0 T,
    caputoTimeDeriv ν (fun τ ↦ u ξ τ) t =
      deriv (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) ξ + f ξ t) ∧
  (∀ t ∈ Ioo 0 T, u (x ⟨0, Nat.lt_succ_of_lt hN⟩) t = g₀ t ∧
    u (x ⟨N, Nat.lt_succ_self N⟩) t = g₁ t) ∧
  (∀ ξ ∈ Ioo (x 0) (x ⟨N, Nat.lt_succ_self N⟩), u ξ 0 = u₀ ξ) ∧
  (∀ (j : Fin (N - 1)) (t : ℝ), t ∈ Ioo 0 T →
    ContinuousAt (fun z ↦ u z t) (x ⟨j.1 + 1, by omega⟩) ∧
    κ ⟨j.1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t *
      derivWithin (fun z ↦ u z t)
        (Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) =
    κ ⟨j.1 + 1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t *
      derivWithin (fun z ↦ u z t)
        (Icc (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)) (x ⟨j.1 + 1, by omega⟩))

/-- Unfolding characterization of `IsCaputoTransmissionSolution1D`. -/
theorem isCaputoTransmissionSolution1D_iff {N : ℕ} (hN : 0 < N) (ν T : ℝ)
    (x : Fin (N + 1) → ℝ) (κ : Fin N → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (g₀ g₁ u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsCaputoTransmissionSolution1D hN ν T x κ f g₀ g₁ u₀ u ↔
      (∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) → ∀ t ∈ Ioo 0 T,
        caputoTimeDeriv ν (fun τ ↦ u ξ τ) t =
          deriv (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) ξ + f ξ t) ∧
      (∀ t ∈ Ioo 0 T, u (x ⟨0, Nat.lt_succ_of_lt hN⟩) t = g₀ t ∧
        u (x ⟨N, Nat.lt_succ_self N⟩) t = g₁ t) ∧
      (∀ ξ ∈ Ioo (x 0) (x ⟨N, Nat.lt_succ_self N⟩), u ξ 0 = u₀ ξ) ∧
      (∀ (j : Fin (N - 1)) (t : ℝ), t ∈ Ioo 0 T →
        ContinuousAt (fun z ↦ u z t) (x ⟨j.1 + 1, by omega⟩) ∧
        κ ⟨j.1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t *
          derivWithin (fun z ↦ u z t)
            (Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) =
        κ ⟨j.1 + 1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t *
          derivWithin (fun z ↦ u z t)
            (Icc (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)) (x ⟨j.1 + 1, by omega⟩)) := by
  rw [IsCaputoTransmissionSolution1D]

/-- **Homogeneous 1D DNWR error reduction from a transmission solution**
(`Model_Problem_and_Algorithms.tex:12,61`, `Proof_DNWR.tex:3-35`): subtracting an iterate
`(ψ, ψ_next, u_k)` of `IsDNWRIterate1D` from a global transmission solution `u` of
`IsCaputoTransmissionSolution1D` yields a homogeneous `IsDNWRIterate1D` step for `e = u - u_k`
and `w = u|_{x_j} - ψ`. -/
theorem isDNWRIterate1D_error_of_transmission_solution {N : ℕ} (hN : 0 < N) {ν T : ℝ}
    {θ : Fin (N - 1) → ℝ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {κ : Fin N → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {g₀ g₁ u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {ψ ψ_next : Fin (N - 1) → ℝ → ℝ} {u_k : Fin N → ℝ → ℝ → ℝ}
    (hu : IsCaputoTransmissionSolution1D hN ν T x κ f g₀ g₁ u₀ u)
    (hiter : IsDNWRIterate1D hN ν T θ x κ f g₀ g₁ u₀ ψ ψ_next u_k)
    (hu_time : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo 0 T, CaputoTimeRegular ν (fun τ ↦ u ξ τ) t ∧
        CaputoTimeRegular ν (fun τ ↦ u_k i ξ τ) t)
    (hu_space : ∀ (i : Fin N) (t : ℝ), t ∈ Ioo 0 T →
      (∀ z ∈ Icc (x i.castSucc) (x i.succ),
        DifferentiableWithinAt ℝ (fun w ↦ u w t) (Icc (x i.castSucc) (x i.succ)) z ∧
        DifferentiableWithinAt ℝ (fun w ↦ u_k i w t) (Icc (x i.castSucc) (x i.succ)) z) ∧
      ∀ ξ ∈ Ioo (x i.castSucc) (x i.succ),
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) ξ ∧
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ u_k i w t) z) ξ) :
    IsDNWRIterate1D hN ν T θ x κ 0 0 0 0
      (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ j t)
      (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ_next j t)
      (fun i ξ t ↦ u ξ t - u_k i ξ t) := by
  have hsub_Ioo : ∀ (i : Fin N) {ξ : ℝ}, ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ξ ∈ Ioo (x 0) (x ⟨N, Nat.lt_succ_self N⟩) := fun i _ hξ ↦
    ⟨(hx.monotone (Fin.zero_le i.castSucc)).trans_lt hξ.1,
      hξ.2.trans_le (hx.monotone (show i.succ ≤ ⟨N, Nat.lt_succ_self N⟩ from
        Nat.succ_le_of_lt i.isLt))⟩
  have hsub_dw : ∀ (r : Fin N) (t : ℝ), t ∈ Ioo 0 T → ∀ y ∈ Icc (x r.castSucc) (x r.succ),
      derivWithin (fun z ↦ u z t - u_k r z t) (Icc (x r.castSucc) (x r.succ)) y =
        derivWithin (fun z ↦ u z t) (Icc (x r.castSucc) (x r.succ)) y -
          derivWithin (fun z ↦ u_k r z t) (Icc (x r.castSucc) (x r.succ)) y :=
    fun r t ht y hy ↦ derivWithin_sub ((hu_space r t ht).1 y hy).1 ((hu_space r t ht).1 y hy).2
  have hsub_d : ∀ (r : Fin N) (t : ℝ), t ∈ Ioo 0 T → ∀ y ∈ Ioo (x r.castSucc) (x r.succ),
      deriv (fun z ↦ u z t - u_k r z t) y = deriv (fun z ↦ u z t) y - deriv (fun z ↦ u_k r z t) y :=
    fun r t ht y hy ↦ deriv_sub
      (((hu_space r t ht).1 y ⟨hy.1.le, hy.2.le⟩).1.differentiableAt (Icc_mem_nhds hy.1 hy.2))
      (((hu_space r t ht).1 y ⟨hy.1.le, hy.2.le⟩).2.differentiableAt (Icc_mem_nhds hy.1 hy.2))
  have hflux_rw : ∀ {a b : Fin N} {p1 p2 : Fin (N + 1)} {q t : ℝ},
      a.1 = b.1 → p1.1 = b.1 → p2.1 = b.1 + 1 →
      κ a q t * derivWithin (fun z ↦ u z t) (Icc (x p1) (x p2)) q =
        κ b q t * derivWithin (fun z ↦ u z t) (Icc (x b.castSucc) (x b.succ)) q := by
    intro a b p1 p2 q t ha hp1 hp2
    have h1 : a = b := Fin.ext ha
    have h2 : p1 = b.castSucc := Fin.ext hp1
    have h3 : p2 = b.succ := Fin.ext hp2
    rw [h1, h2, h3]
  refine ⟨fun i ξ hξ t ht ↦ ?_, fun i ξ hξ ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_, fun j t ht ↦ ?_⟩
  · have hloc : (fun z ↦ κ i z t * deriv (fun w ↦ u w t - u_k i w t) z) =ᶠ[𝓝 ξ]
        (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) -
          (fun z ↦ κ i z t * deriv (fun w ↦ u_k i w t) z) := by
      filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with z hz
      dsimp only [Pi.sub_apply]; rw [hsub_d i t ht z hz, mul_sub]
    dsimp only
    rw [caputoTimeDeriv_sub (hu_time i ξ hξ t ht).1 (hu_time i ξ hξ t ht).2,
      hu.1 i ξ hξ t ht, hiter.1 i ξ hξ t ht, hloc.deriv_eq,
      deriv_sub ((hu_space i t ht).2 ξ hξ).1 ((hu_space i t ht).2 ξ hξ).2]
    simp only [Pi.zero_apply]; ring
  · simp only [Pi.zero_apply, hu.2.2.1 ξ (hsub_Ioo i hξ), hiter.2.1 i ξ hξ, sub_self]
  · obtain ⟨hbc_u0, hbc_u1⟩ := hu.2.1 t ht; obtain ⟨hbc_k0, hbc_k1⟩ := hiter.2.2.1 t ht
    exact ⟨by dsimp only [Pi.zero_apply]; rw [show u (x 0) t = g₀ t from hbc_u0, hbc_k0, sub_self],
      by dsimp only [Pi.zero_apply]; rw [hbc_u1, hbc_k1, sub_self]⟩
  · obtain ⟨hL, hM, hR⟩ := hiter.2.2.2.1 i t ht
    refine ⟨fun hi ↦ ⟨fun hi0 ↦ ?_, fun hi1 ↦ ?_⟩,
      fun hi ↦ ⟨fun hi0 ↦ ?_, fun hi1 ↦ ?_⟩,
      fun hi ↦ ⟨fun hi0 ↦ ?_, fun hi1 ↦ ?_⟩⟩
    · dsimp only
      rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (N + 1)) = i.castSucc from by ext; dsimp; omega,
        (hL hi).1 hi0]
    · have hfl := (hu.2.2.2 ⟨i.1, by omega⟩ t ht).2
      have hmem1 : x i.succ ∈ Icc (x i.castSucc) (x i.succ) :=
        ⟨(hx (Fin.castSucc_lt_succ (i := i))).le, le_rfl⟩
      have hmem2 : x i.succ ∈
          Icc (x (⟨i.1 + 1, hi1⟩ : Fin N).castSucc) (x (⟨i.1 + 1, hi1⟩ : Fin N).succ) :=
        ⟨le_rfl, (hx (show i.succ < (⟨i.1 + 1, hi1⟩ : Fin N).succ from
          Fin.castSucc_lt_succ (i := ⟨i.1 + 1, hi1⟩))).le⟩
      dsimp only
      rw [hsub_dw i t ht _ hmem1, hsub_dw ⟨i.1 + 1, hi1⟩ t ht _ hmem2,
        mul_sub, mul_sub, (hL hi).2 hi1]
      rw [show (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) = i.succ from rfl] at hfl
      conv_lhs at hfl => rw [hflux_rw (b := i) rfl rfl rfl]
      conv_rhs at hfl => rw [hflux_rw (b := ⟨i.1 + 1, hi1⟩) rfl rfl rfl]
      rw [hfl]
    · dsimp only
      rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (N + 1)) = i.castSucc from by ext; dsimp; omega,
        (hM hi).1 hi0]
    · dsimp only; rw [show (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) = i.succ from rfl, (hM hi).2 hi1]
    · let iprev : Fin N := ⟨i.1 - 1, lt_trans (Nat.pred_lt hi0.ne') i.isLt⟩
      have hfl := (hu.2.2.2 ⟨i.1 - 1, by omega⟩ t ht).2.symm
      have hmem1 : x i.castSucc ∈ Icc (x i.castSucc) (x i.succ) :=
        ⟨le_rfl, (hx (Fin.castSucc_lt_succ (i := i))).le⟩
      have hmem2 : x i.castSucc ∈ Icc (x iprev.castSucc) (x iprev.succ) := by
        have hx1 : iprev.succ = i.castSucc := by ext; dsimp [iprev]; omega
        exact ⟨(hx (hx1 ▸ Fin.castSucc_lt_succ (i := iprev))).le, hx1 ▸ le_rfl⟩
      dsimp only
      rw [hsub_dw i t ht _ hmem1, hsub_dw iprev t ht _ hmem2, mul_sub, mul_sub, (hR hi).1 hi0]
      rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (N + 1)) = i.castSucc from by ext; dsimp; omega]
        at hfl
      conv_lhs at hfl => rw [hflux_rw (b := i) (by simp; omega) (by simp) (by simp; omega)]
      conv_rhs at hfl =>
        rw [hflux_rw (b := iprev) (by simp [iprev]) (by simp [iprev]) (by dsimp [iprev]; omega)]
      rw [hfl]
    · dsimp only; rw [show (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) = i.succ from rfl, (hR hi).2 hi1]
  · have hupd := hiter.2.2.2.2 j t ht
    dsimp only at hupd ⊢
    split_ifs at hupd ⊢ <;> · rw [hupd]; ring

private lemma continuousAt_of_differentiableWithinAt_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hfL : DifferentiableWithinAt ℝ f (Icc a b) b)
    (hfR : DifferentiableWithinAt ℝ f (Icc b c) b) : ContinuousAt f b :=
  (hfL.continuousWithinAt.union hfR.continuousWithinAt).continuousAt
    (mem_of_superset (Ioo_mem_nhds hab hbc) fun z hz ↦
      (le_or_gt z b).elim (fun h ↦ Or.inl ⟨hz.1.le, h⟩) (fun h ↦ Or.inr ⟨h.le, hz.2.le⟩))

private lemma isCaputoTransmissionSolution1D_of_piecewise {N : ℕ} (hN : 0 < N) {ν T : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {κ : Fin N → ℝ → ℝ → ℝ} {κ_glob f : ℝ → ℝ → ℝ} {g₀ g₁ u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) → ∀ t ∈ Ioo 0 T,
      caputoTimeDeriv ν (fun τ ↦ u ξ τ) t =
        deriv (fun z ↦ κ_glob z t * deriv (fun w ↦ u w t) z) ξ + f ξ t)
    (hu_bc : ∀ t ∈ Ioo 0 T, u (x 0) t = g₀ t ∧ u (x ⟨N, Nat.lt_succ_self N⟩) t = g₁ t)
    (hu_init : ∀ ξ ∈ Ioo (x 0) (x ⟨N, Nat.lt_succ_self N⟩), u ξ 0 = u₀ ξ)
    (hκ_eq : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo 0 T, κ i ξ t = κ_glob ξ t)
    (hu_flux : ∀ (j : Fin (N - 1)) (t : ℝ), t ∈ Ioo 0 T →
      κ ⟨j.1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ u z t)
          (Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) =
      κ ⟨j.1 + 1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ u z t)
          (Icc (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)) (x ⟨j.1 + 1, by omega⟩))
    (hu_reg : ∀ (i : Fin N) (t : ℝ), t ∈ Ioo 0 T → ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      DifferentiableWithinAt ℝ (fun w ↦ u w t) (Icc (x i.castSucc) (x i.succ)) z) :
    IsCaputoTransmissionSolution1D hN ν T x κ f g₀ g₁ u₀ u := by
  refine ⟨fun i ξ hξ t ht ↦ ?_, hu_bc, hu_init, fun j t ht ↦ ⟨?_, hu_flux j t ht⟩⟩
  · have hloc : (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) =ᶠ[𝓝 ξ]
        fun z ↦ κ_glob z t * deriv (fun w ↦ u w t) z := by
      filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with z hz; rw [hκ_eq i z hz t ht]
    rw [hu_pde i ξ hξ t ht, hloc.deriv_eq]
  · have h12 : (⟨j.1, by omega⟩ : Fin (N + 1)) < ⟨j.1 + 1, by omega⟩ := by simp [Fin.lt_def]
    have h23 : (⟨j.1 + 1, by omega⟩ : Fin (N + 1)) < ⟨j.1 + 2, by omega⟩ := by simp [Fin.lt_def]
    exact continuousAt_of_differentiableWithinAt_Icc (hx h12) (hx h23)
      (hu_reg ⟨j.1, by omega⟩ t ht _ ⟨(hx h12).le, le_rfl⟩)
      (hu_reg ⟨j.1 + 1, by omega⟩ t ht _ ⟨le_rfl, (hx h23).le⟩)

/-- **Homogeneous 1D DNWR error reduction** (`Model_Problem_and_Algorithms.tex:12,61`,
`Proof_DNWR.tex:3-35`): subtracting an iterate `(ψ, ψ_next, u_k)` of `IsDNWRIterate1D` from a
global piecewise-smooth solution `u` (with subdomain-matching diffusivity `κ_glob` on open
interiors `(x_i, x_{i+1})` and one-sided conormal flux continuity across artificial interfaces)
yields a homogeneous `IsDNWRIterate1D` step for `e = u - u_k` and `w = u|_{x_j} - ψ`. -/
theorem isDNWRIterate1D_error_of_solution {N : ℕ} (hN : 0 < N) {ν T : ℝ} {θ : Fin (N - 1) → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {κ : Fin N → ℝ → ℝ → ℝ} {κ_glob f : ℝ → ℝ → ℝ} {g₀ g₁ u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {ψ ψ_next : Fin (N - 1) → ℝ → ℝ} {u_k : Fin N → ℝ → ℝ → ℝ}
    (hu_pde : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) → ∀ t ∈ Ioo 0 T,
      caputoTimeDeriv ν (fun τ ↦ u ξ τ) t =
        deriv (fun z ↦ κ_glob z t * deriv (fun w ↦ u w t) z) ξ + f ξ t)
    (hu_bc : ∀ t ∈ Ioo 0 T, u (x 0) t = g₀ t ∧ u (x ⟨N, Nat.lt_succ_self N⟩) t = g₁ t)
    (hu_init : ∀ ξ ∈ Ioo (x 0) (x ⟨N, Nat.lt_succ_self N⟩), u ξ 0 = u₀ ξ)
    (hiter : IsDNWRIterate1D hN ν T θ x κ f g₀ g₁ u₀ ψ ψ_next u_k)
    (hκ_eq : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo 0 T, κ i ξ t = κ_glob ξ t)
    (hu_flux : ∀ (j : Fin (N - 1)) (t : ℝ), t ∈ Ioo 0 T →
      κ ⟨j.1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ u z t)
          (Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) =
      κ ⟨j.1 + 1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ u z t)
          (Icc (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)) (x ⟨j.1 + 1, by omega⟩))
    (hu_time : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo 0 T, CaputoTimeRegular ν (fun τ ↦ u ξ τ) t ∧
        CaputoTimeRegular ν (fun τ ↦ u_k i ξ τ) t)
    (hu_space : ∀ (i : Fin N) (t : ℝ), t ∈ Ioo 0 T →
      (∀ z ∈ Icc (x i.castSucc) (x i.succ),
        DifferentiableWithinAt ℝ (fun w ↦ u w t) (Icc (x i.castSucc) (x i.succ)) z ∧
        DifferentiableWithinAt ℝ (fun w ↦ u_k i w t) (Icc (x i.castSucc) (x i.succ)) z) ∧
      ∀ ξ ∈ Ioo (x i.castSucc) (x i.succ),
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) ξ ∧
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ u_k i w t) z) ξ) :
    IsDNWRIterate1D hN ν T θ x κ 0 0 0 0
      (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ j t)
      (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ_next j t)
      (fun i ξ t ↦ u ξ t - u_k i ξ t) :=
  isDNWRIterate1D_error_of_transmission_solution hN hx
    (isCaputoTransmissionSolution1D_of_piecewise hN hx hu_pde hu_bc hu_init hκ_eq hu_flux
      fun i t ht z hz ↦ ((hu_space i t ht).1 z hz).1)
    hiter hu_time hu_space

/-- **Homogeneous 1D DNWR error reduction from `IsCaputoDiffusionSolution1D`**: specialization
of `isDNWRIterate1D_error_of_solution` for a global solution `u` of
`IsCaputoDiffusionSolution1D`. -/
theorem isDNWRIterate1D_error_of_diffusion_solution {N : ℕ} (hN : 0 < N) {ν T : ℝ}
    {θ : Fin (N - 1) → ℝ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {κ : Fin N → ℝ → ℝ → ℝ} {κ_glob f : ℝ → ℝ → ℝ} {g₀ g₁ u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {ψ ψ_next : Fin (N - 1) → ℝ → ℝ} {u_k : Fin N → ℝ → ℝ → ℝ}
    (hu : IsCaputoDiffusionSolution1D ν T (x 0) (x ⟨N, Nat.lt_succ_self N⟩) κ_glob f g₀ g₁ u₀ u)
    (hiter : IsDNWRIterate1D hN ν T θ x κ f g₀ g₁ u₀ ψ ψ_next u_k)
    (hκ_eq : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo 0 T, κ i ξ t = κ_glob ξ t)
    (hu_flux : ∀ (j : Fin (N - 1)) (t : ℝ), t ∈ Ioo 0 T →
      κ ⟨j.1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ u z t)
          (Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) =
      κ ⟨j.1 + 1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ u z t)
          (Icc (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)) (x ⟨j.1 + 1, by omega⟩))
    (hu_time : ∀ (i : Fin N) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo 0 T, CaputoTimeRegular ν (fun τ ↦ u ξ τ) t ∧
        CaputoTimeRegular ν (fun τ ↦ u_k i ξ τ) t)
    (hu_space : ∀ (i : Fin N) (t : ℝ), t ∈ Ioo 0 T →
      (∀ z ∈ Icc (x i.castSucc) (x i.succ),
        DifferentiableWithinAt ℝ (fun w ↦ u w t) (Icc (x i.castSucc) (x i.succ)) z ∧
        DifferentiableWithinAt ℝ (fun w ↦ u_k i w t) (Icc (x i.castSucc) (x i.succ)) z) ∧
      ∀ ξ ∈ Ioo (x i.castSucc) (x i.succ),
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ u w t) z) ξ ∧
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ u_k i w t) z) ξ) :
    IsDNWRIterate1D hN ν T θ x κ 0 0 0 0
      (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ j t)
      (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ_next j t)
      (fun i ξ t ↦ u ξ t - u_k i ξ t) :=
  isDNWRIterate1D_error_of_solution hN hx
    (fun i _ hξ t ht ↦ hu.1 _ ⟨(hx.monotone (Fin.zero_le i.castSucc)).trans_lt hξ.1,
      hξ.2.trans_le (hx.monotone (show i.succ ≤ ⟨N, Nat.lt_succ_self N⟩ from
        Nat.succ_le_of_lt i.isLt))⟩ t ht)
    hu.2.1 hu.2.2 hiter hκ_eq hu_flux hu_time hu_space

/-! ### 2. 1D Reaction-Diffusion BVP Uniqueness and Laplace Transfer-Matrix Bridge -/

/-- **1D reaction-diffusion BVP uniqueness** on `[a, b]` (`a < b`, `κ > 0`, `μ > 0`): any function
`g : ℝ → ℝ` differentiable within `[a, b]` with continuous `derivWithin g (Icc a b)` on `[a, b]`
satisfying `κ * deriv (derivWithin g (Icc a b)) x = μ * g x` on `(a, b)` and homogeneous
Dirichlet-or-Neumann boundary conditions at both endpoints vanishes identically (together with
`derivWithin g (Icc a b)`) on `[a, b]`. -/
theorem eq_zero_of_reaction_diffusion_bvp {a b κ μ : ℝ} (hab : a < b) (hκ : 0 < κ) (hμ : 0 < μ)
    {g : ℝ → ℝ} (hg1 : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ g (Icc a b) x)
    (hgp_cont : ContinuousOn (derivWithin g (Icc a b)) (Icc a b))
    (hg2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (derivWithin g (Icc a b)) x)
    (hode : ∀ x ∈ Ioo a b, κ * deriv (derivWithin g (Icc a b)) x = μ * g x)
    (ha : g a = 0 ∨ derivWithin g (Icc a b) a = 0)
    (hb : g b = 0 ∨ derivWithin g (Icc a b) b = 0) :
    ∀ x ∈ Icc a b, g x = 0 ∧ derivWithin g (Icc a b) x = 0 := by
  let E : ℝ → ℝ := fun x ↦ g x * derivWithin g (Icc a b) x
  have hE_cont : ContinuousOn E (Icc a b) :=
    ContinuousOn.mul (fun x hx ↦ (hg1 x hx).continuousWithinAt) hgp_cont
  have hE_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt E ((derivWithin g (Icc a b) x) ^ 2 + (μ / κ) * (g x) ^ 2) x := fun x hx ↦ by
    have h1 := ((hg1 x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).mul (hg2 x hx).hasDerivAt
    have hd2 : deriv (derivWithin g (Icc a b)) x = (μ / κ) * g x := by
      have h := hode x hx; field_simp [hκ.ne']; linarith
    exact h1.congr_deriv (by rw [hd2]; ring)
  have hE_mono : MonotoneOn E (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b) hE_cont
    (fun x hx ↦ by
      rw [interior_Icc] at hx; exact (hE_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hE_deriv x hx).deriv]; positivity)
  have hEa : E a = 0 := by rcases ha with h | h <;> simp [E, h]
  have hEb : E b = 0 := by rcases hb with h | h <;> simp [E, h]
  have hE_zero : ∀ x ∈ Icc a b, E x = 0 := fun x hx ↦
    le_antisymm ((hE_mono hx ⟨hab.le, le_rfl⟩ hx.2).trans_eq hEb)
      (hEa.symm.trans_le (hE_mono ⟨le_rfl, hab.le⟩ hx hx.1))
  have hg_Ioo : ∀ x ∈ Ioo a b, g x = 0 := fun x hx ↦ by
    have hd0 : HasDerivAt E 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hE_zero y ⟨hy.1.le, hy.2.le⟩)
    have hsum : (derivWithin g (Icc a b) x) ^ 2 + (μ / κ) * (g x) ^ 2 = 0 :=
      (hE_deriv x hx).unique hd0
    have hmu_pos : 0 < μ / κ := div_pos hμ hκ
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (derivWithin g (Icc a b) x), sq_nonneg (g x)])
  have hg_all : ∀ x ∈ Icc a b, g x = 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with hxa | hax
    · rw [← hxa]
      exact tendsto_nhds_unique
        ((hg1 a ⟨le_rfl, hab.le⟩).continuousWithinAt.mono_left
          (nhdsWithin_Ioo_eq_nhdsGT hab ▸ nhdsWithin_mono a Ioo_subset_Icc_self))
        ((tendsto_const_nhds (x := (0 : ℝ))).congr'
          (mem_of_superset (Ioo_mem_nhdsGT hab) fun y hy ↦ (hg_Ioo y hy).symm))
    · rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · rw [hxb]
        exact tendsto_nhds_unique
          ((hg1 b ⟨hab.le, le_rfl⟩).continuousWithinAt.mono_left
            (nhdsWithin_Ioo_eq_nhdsLT hab ▸ nhdsWithin_mono b Ioo_subset_Icc_self))
          ((tendsto_const_nhds (x := (0 : ℝ))).congr'
            (mem_of_superset (Ioo_mem_nhdsLT hab) fun y hy ↦ (hg_Ioo y hy).symm))
      · exact hg_Ioo x ⟨hax, hxb⟩
  intro x hx
  have heq_clm := (uniqueDiffOn_Icc hab x hx).eq (hg1 x hx).hasDerivWithinAt.hasFDerivWithinAt
    ((hasDerivWithinAt_const x (Icc a b) (0 : ℝ)).congr (fun y hy ↦ hg_all y hy)
      (hg_all x hx)).hasFDerivWithinAt
  exact ⟨hg_all x hx, by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq_clm⟩

/-- Complex-valued lifting of `eq_zero_of_reaction_diffusion_bvp` for real `κ > 0` and `μ > 0`. -/
theorem eq_zero_of_reaction_diffusion_bvp_complex {a b κ μ : ℝ} (hab : a < b)
    (hκ : 0 < κ) (hμ : 0 < μ) {g : ℝ → ℂ}
    (hg1 : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ g (Icc a b) x)
    (hgp_cont : ContinuousOn (derivWithin g (Icc a b)) (Icc a b))
    (hg2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (derivWithin g (Icc a b)) x)
    (hode : ∀ x ∈ Ioo a b, (κ : ℂ) * deriv (derivWithin g (Icc a b)) x = (μ : ℂ) * g x)
    (ha : g a = 0 ∨ derivWithin g (Icc a b) a = 0)
    (hb : g b = 0 ∨ derivWithin g (Icc a b) b = 0) :
    ∀ x ∈ Icc a b, g x = 0 ∧ derivWithin g (Icc a b) x = 0 := by
  have hcomp : ∀ L : ℂ →L[ℝ] ℝ, ∀ x ∈ Icc a b,
      L (g x) = 0 ∧ L (derivWithin g (Icc a b) x) = 0 := fun L ↦ by
    have hd1 : ∀ x ∈ Icc a b,
        HasDerivWithinAt (fun y ↦ L (g y)) (L (derivWithin g (Icc a b) x)) (Icc a b) x :=
      fun x hx ↦ L.hasFDerivAt.comp_hasDerivWithinAt x (hg1 x hx).hasDerivWithinAt
    have hd1_eq : ∀ x ∈ Icc a b,
        derivWithin (fun y ↦ L (g y)) (Icc a b) x = L (derivWithin g (Icc a b) x) :=
      fun x hx ↦ (hd1 x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
    have hd2 : ∀ x ∈ Ioo a b, HasDerivAt (derivWithin (fun y ↦ L (g y)) (Icc a b))
        (L (deriv (derivWithin g (Icc a b)) x)) x := fun x hx ↦ by
      have hloc : derivWithin (fun y ↦ L (g y)) (Icc a b) =ᶠ[𝓝 x]
          fun y ↦ L (derivWithin g (Icc a b) y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hd1_eq y ⟨hy.1.le, hy.2.le⟩
      exact (L.hasFDerivAt.comp_hasDerivAt x (hg2 x hx).hasDerivAt).congr_of_eventuallyEq hloc
    have hode' : ∀ x ∈ Ioo a b, κ * deriv (derivWithin (fun y ↦ L (g y)) (Icc a b)) x =
        μ * L (g x) := fun x hx ↦ by
      have h := congrArg L (hode x hx)
      have hmul_c : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z := fun r z ↦ by
        rw [← Complex.real_smul, L.map_smul, smul_eq_mul]
      rw [hmul_c, hmul_c] at h; rwa [(hd2 x hx).deriv]
    have hres := eq_zero_of_reaction_diffusion_bvp hab hκ hμ
      (fun x hx ↦ (hd1 x hx).differentiableWithinAt)
      ((L.continuous.comp_continuousOn hgp_cont).congr fun x hx ↦ hd1_eq x hx)
      (fun x hx ↦ (hd2 x hx).differentiableAt) hode'
      (by rw [hd1_eq a ⟨le_rfl, hab.le⟩]; exact ha.imp (by simp [·]) (by simp [·]))
      (by rw [hd1_eq b ⟨hab.le, le_rfl⟩]; exact hb.imp (by simp [·]) (by simp [·]))
    intro x hx; obtain ⟨h0, h0'⟩ := hres x hx; rw [hd1_eq x hx] at h0'; exact ⟨h0, h0'⟩
  intro x hx
  obtain ⟨hr0, hr1⟩ := hcomp Complex.reCLM x hx; obtain ⟨hi0, hi1⟩ := hcomp Complex.imCLM x hx
  exact ⟨Complex.ext hr0 hi0, Complex.ext hr1 hi1⟩

namespace SplitParams

private lemma val_subMid_eq (mL mR : ℕ) : (subMid mL mR).1 = mL := rfl
private lemma leftX_eq {mL mR : ℕ} (p : SplitParams mL mR) (j : Fin (mL + 1 + mR)) :
    p.leftX j = p.x ⟨j.1, by omega⟩ := rfl
private lemma rightX_eq {mL mR : ℕ} (p : SplitParams mL mR) (j : Fin (mL + 1 + mR)) :
    p.rightX j = p.x ⟨j.1 + 1, by omega⟩ := rfl
private lemma leftX_lt_rightX {mL mR : ℕ} (p : SplitParams mL mR) (j : Fin (mL + 1 + mR)) :
    p.leftX j < p.rightX j := by linarith [p.rightX_sub_leftX j, p.ha_pos j]

private lemma wHatNext_eq {mL mR : ℕ} (p : SplitParams mL mR) (z : ℂ)
    (θ wPrev : Fin (mL + mR) → ℂ) (i : Fin (mL + mR)) :
    p.wHatNext z θ wPrev i =
      if hi : i.1 < mL then
        θ i * p.uHatLeft z wPrev (p.zHatL z wPrev) ⟨i.1, hi⟩ (p.rightX ⟨i.1, by omega⟩) +
          (1 - θ i) * wPrev i
      else
        θ i * p.uHatRight z wPrev (p.zHatR z wPrev) ⟨i.1 - mL, by omega⟩
            (p.leftX ⟨i.1 + 1, by omega⟩) + (1 - θ i) * wPrev i := rfl

/-- **Uniqueness of the Laplace-transformed 1D subdomain BVP system** (`Proof_DNWR.tex:3-35`):
for any real frequency `z_re > 0` (`z = (z_re : ℂ)`), any family `uHat` of subdomain-$C^1$,
interior-$C^2$ functions satisfying `(κ_j d²/dx² - z²) uHat j = 0`, the Dirichlet BCs,
and the one-sided conormal flux matching conditions agrees on every `[leftX j, rightX j]` with
`uHatLeft`, `uHatMid`, and `uHatRight`. -/
theorem laplace_subdomain_bvp_unique {mL mR : ℕ} (p : SplitParams mL mR)
    {z_re : ℝ} (hz_re : 0 < z_re) (wPrev : Fin (mL + mR) → ℂ)
    (uHat : Fin (mL + 1 + mR) → ℝ → ℂ)
    (hdiff1 : ∀ j, ∀ x ∈ Icc (p.leftX j) (p.rightX j),
      DifferentiableWithinAt ℝ (uHat j) (Icc (p.leftX j) (p.rightX j)) x)
    (hd_cont : ∀ j, ContinuousOn
      (derivWithin (uHat j) (Icc (p.leftX j) (p.rightX j))) (Icc (p.leftX j) (p.rightX j)))
    (hdiff2 : ∀ j, ∀ x ∈ Ioo (p.leftX j) (p.rightX j),
      DifferentiableAt ℝ (derivWithin (uHat j) (Icc (p.leftX j) (p.rightX j))) x)
    (hode : ∀ j, ∀ x ∈ Ioo (p.leftX j) (p.rightX j),
      (p.κ j : ℂ) * deriv (derivWithin (uHat j) (Icc (p.leftX j) (p.rightX j))) x =
        ((z_re : ℂ) ^ 2) * uHat j x)
    (hmid_bc : uHat (subMid mL mR) (p.leftX (subMid mL mR)) =
        wPrev ⟨mL - 1, by have := p.hmL; omega⟩ ∧
      uHat (subMid mL mR) (p.rightX (subMid mL mR)) = wPrev ⟨mL, by have := p.hmR; omega⟩)
    (hleft_bc : ∀ μ : Fin mL, uHat ⟨μ.1, by omega⟩ (p.leftX ⟨μ.1, by omega⟩) =
      if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩)
    (hleft_flux : ∀ μ : Fin mL,
      (p.κ ⟨μ.1, by omega⟩ : ℂ) * derivWithin (uHat ⟨μ.1, by omega⟩)
          (Icc (p.leftX ⟨μ.1, by omega⟩) (p.rightX ⟨μ.1, by omega⟩))
          (p.rightX ⟨μ.1, by omega⟩) =
        (p.κ ⟨μ.1 + 1, by omega⟩ : ℂ) * derivWithin (uHat ⟨μ.1 + 1, by omega⟩)
          (Icc (p.leftX ⟨μ.1 + 1, by omega⟩) (p.rightX ⟨μ.1 + 1, by omega⟩))
          (p.leftX ⟨μ.1 + 1, by omega⟩))
    (hright_bc : ∀ r : Fin mR, uHat ⟨mL + 1 + r.1, by omega⟩ (p.rightX ⟨mL + 1 + r.1, by omega⟩) =
      if hr : r.1 + 1 < mR then wPrev ⟨mL + r.1 + 1, by omega⟩ else 0)
    (hright_flux : ∀ r : Fin mR,
      (p.κ ⟨mL + 1 + r.1, by omega⟩ : ℂ) * derivWithin (uHat ⟨mL + 1 + r.1, by omega⟩)
          (Icc (p.leftX ⟨mL + 1 + r.1, by omega⟩) (p.rightX ⟨mL + 1 + r.1, by omega⟩))
          (p.leftX ⟨mL + 1 + r.1, by omega⟩) =
      (p.κ ⟨mL + r.1, by omega⟩ : ℂ) * derivWithin (uHat ⟨mL + r.1, by omega⟩)
          (Icc (p.leftX ⟨mL + r.1, by omega⟩) (p.rightX ⟨mL + r.1, by omega⟩))
          (p.rightX ⟨mL + r.1, by omega⟩)) :
    let z : ℂ := (z_re : ℂ)
    (∀ x ∈ Icc (p.leftX (subMid mL mR)) (p.rightX (subMid mL mR)),
      uHat (subMid mL mR) x = p.uHatMid z wPrev x) ∧
    (∀ (μ : Fin mL), ∀ x ∈ Icc (p.leftX ⟨μ.1, by omega⟩) (p.rightX ⟨μ.1, by omega⟩),
      uHat ⟨μ.1, by omega⟩ x = p.uHatLeft z wPrev (p.zHatL z wPrev) μ x) ∧
    (∀ (r : Fin mR), ∀ x ∈ Icc (p.leftX ⟨mL + 1 + r.1, by omega⟩) (p.rightX ⟨mL + 1 +
      r.1, by omega⟩),
      uHat ⟨mL + 1 + r.1, by omega⟩ x = p.uHatRight z wPrev (p.zHatR z wPrev) r x) := by
  let z : ℂ := (z_re : ℂ)
  have hz_pos : 0 < z.re := by simpa [z] using hz_re
  have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr hz_re.ne'
  have hσ_ne : ∀ j, p.σ j z ≠ 0 := fun _ ↦ p.σ_ne_zero_of_re_pos hz_pos
  have hγ_ne : ∀ j, p.γ j z ≠ 0 := fun _ ↦ p.γ_ne_zero_of_re_pos hz_pos
  have hz2 : z ^ 2 = ((z_re ^ 2 : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
  have huniq_sub : ∀ (j : Fin (mL + 1 + mR)) (v v' : ℝ → ℂ),
      (∀ x, HasDerivAt v (v' x) x) → (∀ x, HasDerivAt v' ((z ^ 2 / (p.κ j : ℂ)) * v x) x) →
      (uHat j (p.leftX j) = v (p.leftX j) ∨
        derivWithin (uHat j) (Icc (p.leftX j) (p.rightX j)) (p.leftX j) = deriv v (p.leftX j)) →
      (uHat j (p.rightX j) = v (p.rightX j) ∨
        derivWithin (uHat j) (Icc (p.leftX j) (p.rightX j)) (p.rightX j) =
          deriv v (p.rightX j)) →
      ∀ x ∈ Icc (p.leftX j) (p.rightX j),
        uHat j x = v x ∧ derivWithin (uHat j) (Icc (p.leftX j) (p.rightX j)) x = deriv v x := by
    intro j v v' hv1 hv2 ha hb
    let S : Set ℝ := Icc (p.leftX j) (p.rightX j)
    have hS_diff : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (p.leftX_lt_rightX j)
    have hdv_eq : deriv v = v' := funext fun x ↦ (hv1 x).deriv
    have hdv_within : ∀ x ∈ S, derivWithin v S x = deriv v x := fun x hx ↦
      ((hv1 x).hasDerivWithinAt.derivWithin (hS_diff x hx)).trans (hv1 x).deriv.symm
    let g : ℝ → ℂ := fun x ↦ uHat j x - v x
    have hg1 : ∀ x ∈ S, DifferentiableWithinAt ℝ g S x :=
      fun x hx ↦ (hdiff1 j x hx).sub (hv1 x).differentiableAt.differentiableWithinAt
    have hgd_eq : ∀ x ∈ S, derivWithin g S x = derivWithin (uHat j) S x - deriv v x := fun x hx ↦ by
      rw [show g = uHat j - v from rfl,
        derivWithin_sub (hdiff1 j x hx) (hv1 x).differentiableAt.differentiableWithinAt,
        hdv_within x hx]
    have hg2 : ∀ x ∈ Ioo (p.leftX j) (p.rightX j), HasDerivAt (derivWithin g S)
        (deriv (derivWithin (uHat j) S) x - (z ^ 2 / (p.κ j : ℂ)) * v x) x := fun x hx ↦ by
      have hloc : derivWithin g S =ᶠ[𝓝 x] fun y ↦ derivWithin (uHat j) S y - v' y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [hgd_eq y ⟨hy.1.le, hy.2.le⟩, hdv_eq]
      exact ((hdiff2 j x hx).hasDerivAt.sub (hv2 x)).congr_of_eventuallyEq hloc
    have hode_g : ∀ x ∈ Ioo (p.leftX j) (p.rightX j),
        (p.κ j : ℂ) * deriv (derivWithin g S) x = ((z_re ^ 2 : ℝ) : ℂ) * g x := fun x hx ↦ by
      rw [(hg2 x hx).deriv, mul_sub, hode j x hx]
      have hv_ode : (p.κ j : ℂ) * ((z ^ 2 / (p.κ j : ℂ)) * v x) = z ^ 2 * v x := by
        field_simp [p.κ_ne_zero j]
      rw [hv_ode, ← hz2]; dsimp [g]; ring
    have hres := eq_zero_of_reaction_diffusion_bvp_complex (p.leftX_lt_rightX j) (p.hκ_pos j)
      (sq_pos_of_pos hz_re) hg1
      (((hd_cont j).sub (by rw [hdv_eq]; exact fun x _ ↦
        (hv2 x).continuousAt.continuousWithinAt)).congr fun x hx ↦ hgd_eq x hx)
      (fun x hx ↦ (hg2 x hx).differentiableAt) hode_g
      (by rw [hgd_eq _ ⟨le_rfl,
        (p.leftX_lt_rightX j).le⟩]; exact ha.imp sub_eq_zero.mpr sub_eq_zero.mpr)
      (by rw [hgd_eq _ ⟨(p.leftX_lt_rightX j).le,
        le_rfl⟩]; exact hb.imp sub_eq_zero.mpr sub_eq_zero.mpr)
    intro x hx; obtain ⟨h0, h1⟩ := hres x hx; rw [hgd_eq x hx] at h1
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  have hmid : ∀ x ∈ Icc (p.leftX (subMid mL mR)) (p.rightX (subMid mL mR)),
      uHat (subMid mL mR) x = p.uHatMid z wPrev x ∧
        derivWithin (uHat (subMid mL mR))
          (Icc (p.leftX (subMid mL mR)) (p.rightX (subMid mL mR))) x =
          deriv (p.uHatMid z wPrev) x := by
    obtain ⟨hv1, hv2⟩ := p.hasDerivAt_uHatMid z wPrev
    exact huniq_sub (subMid mL mR) _ _ hv1 hv2
      (Or.inl (hmid_bc.1.trans (p.uHatMid_left_bc (hσ_ne _) wPrev).symm))
      (Or.inl (hmid_bc.2.trans (p.uHatMid_right_bc (hσ_ne _) wPrev).symm))
  have hleft_ind : ∀ d : ℕ, (hd : d < mL) → let μ : Fin mL := ⟨mL - 1 - d, by omega⟩
      ∀ x ∈ Icc (p.leftX ⟨μ.1, by omega⟩) (p.rightX ⟨μ.1, by omega⟩),
        uHat ⟨μ.1, by omega⟩ x = p.uHatLeft z wPrev (p.zHatL z wPrev) μ x ∧
        derivWithin (uHat ⟨μ.1, by omega⟩)
          (Icc (p.leftX ⟨μ.1, by omega⟩) (p.rightX ⟨μ.1, by omega⟩)) x =
          deriv (p.uHatLeft z wPrev (p.zHatL z wPrev) μ) x := by
    intro d; induction d with
    | zero =>
      intro hd; let μ : Fin mL := ⟨mL - 1 - 0, by omega⟩
      obtain ⟨hv1, hv2⟩ := p.hasDerivAt_uHatLeft z wPrev (p.zHatL z wPrev) μ
      refine huniq_sub ⟨μ.1, by omega⟩ _ _ hv1 hv2
        (Or.inl ((hleft_bc μ).trans (p.uHatLeft_left_bc (hγ_ne _) wPrev _).symm)) (Or.inr ?_)
      have hfl := hleft_flux μ
      have hfl_v := p.left_flux_matching hz_ne hγ_ne wPrev μ
      rw [dite_eq_right (by dsimp [μ]; omega : ¬(μ.1 + 1 < mL))] at hfl_v
      have hm_idx : (⟨μ.1 + 1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
        ext; rw [val_subMid_eq]; dsimp [μ]; omega
      rw [hm_idx] at hfl hfl_v
      rw [(hmid _ ⟨le_rfl, (p.leftX_lt_rightX _).le⟩).2] at hfl
      exact mul_left_cancel₀ (p.κ_ne_zero _) (hfl.trans hfl_v.symm)
    | succ d ih =>
      intro hd; let μ : Fin mL := ⟨mL - 1 - (d + 1), by omega⟩
      have hd' : d < mL := Nat.lt_of_succ_lt hd
      have hμ_lt : μ.1 + 1 < mL := by dsimp [μ]; omega
      obtain ⟨hv1, hv2⟩ := p.hasDerivAt_uHatLeft z wPrev (p.zHatL z wPrev) μ
      refine huniq_sub ⟨μ.1, by omega⟩ _ _ hv1 hv2
        (Or.inl ((hleft_bc μ).trans (p.uHatLeft_left_bc (hγ_ne _) wPrev _).symm)) (Or.inr ?_)
      have hfl := hleft_flux μ
      have hfl_v := p.left_flux_matching hz_ne hγ_ne wPrev μ
      rw [dite_eq_left hμ_lt] at hfl_v
      have hd_next := (ih hd' (p.leftX ⟨(⟨mL - 1 - d, by omega⟩ : Fin mL).1, by omega⟩)
        ⟨le_rfl, (p.leftX_lt_rightX _).le⟩).2
      have hidx_eq : (⟨(⟨mL - 1 - d, by omega⟩ : Fin mL).1, by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨μ.1 + 1, by omega⟩ := by ext; dsimp [μ]; omega
      rw [hidx_eq, ← (show (⟨μ.1 + 1, hμ_lt⟩ : Fin mL) = ⟨mL - 1 - d, by omega⟩ from by
        ext; dsimp [μ]; omega)] at hd_next
      rw [hd_next] at hfl
      exact mul_left_cancel₀ (p.κ_ne_zero _) (hfl.trans hfl_v.symm)
  have hright_ind : ∀ r_val : ℕ, (hr : r_val < mR) → let r : Fin mR := ⟨r_val, hr⟩
      ∀ x ∈ Icc (p.leftX ⟨mL + 1 + r.1, by omega⟩) (p.rightX ⟨mL + 1 + r.1, by omega⟩),
        uHat ⟨mL + 1 + r.1, by omega⟩ x = p.uHatRight z wPrev (p.zHatR z wPrev) r x ∧
        derivWithin (uHat ⟨mL + 1 + r.1, by omega⟩)
          (Icc (p.leftX ⟨mL + 1 + r.1, by omega⟩) (p.rightX ⟨mL + 1 + r.1, by omega⟩)) x =
          deriv (p.uHatRight z wPrev (p.zHatR z wPrev) r) x := by
    intro r_val; induction r_val with
    | zero =>
      intro hr; let r : Fin mR := ⟨0, hr⟩
      obtain ⟨hv1, hv2⟩ := p.hasDerivAt_uHatRight z wPrev (p.zHatR z wPrev) r
      refine huniq_sub ⟨mL + 1 + r.1, by omega⟩ _ _ hv1 hv2 (Or.inr ?_)
        (Or.inl ((hright_bc r).trans (p.uHatRight_right_bc (hγ_ne _) wPrev _).symm))
      have hfl := hright_flux r
      have hfl_v := p.right_flux_matching hz_ne hγ_ne wPrev r
      rw [ite_eq_left (rfl : r.1 = 0)] at hfl_v
      rw [show (⟨mL + r.1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR from rfl,
        (hmid (p.rightX (subMid mL mR)) ⟨(p.leftX_lt_rightX _).le, le_rfl⟩).2] at hfl
      exact mul_left_cancel₀ (p.κ_ne_zero _) (hfl.trans hfl_v.symm)
    | succ r_val ih =>
      intro hr; let r : Fin mR := ⟨r_val + 1, hr⟩
      have hr' : r_val < mR := Nat.lt_of_succ_lt hr
      obtain ⟨hv1, hv2⟩ := p.hasDerivAt_uHatRight z wPrev (p.zHatR z wPrev) r
      refine huniq_sub ⟨mL + 1 + r.1, by omega⟩ _ _ hv1 hv2 (Or.inr ?_)
        (Or.inl ((hright_bc r).trans (p.uHatRight_right_bc (hγ_ne _) wPrev _).symm))
      have hfl := hright_flux r
      have hfl_v := p.right_flux_matching hz_ne hγ_ne wPrev r
      rw [ite_eq_right (Nat.succ_ne_zero r_val)] at hfl_v
      have hd_prev := (ih hr' (p.rightX ⟨mL + 1 + r_val, by omega⟩)
        ⟨(p.leftX_lt_rightX _).le, le_rfl⟩).2
      rw [show (⟨mL + 1 + r_val, by omega⟩ : Fin (mL + 1 + mR)) = ⟨mL + r.1, by omega⟩ from by
        ext; dsimp [r]; omega] at hd_prev
      rw [hd_prev, ← (show (⟨r.1 - 1, by omega⟩ : Fin mR) = ⟨r_val, hr'⟩ from rfl)] at hfl
      exact mul_left_cancel₀ (p.κ_ne_zero _) (hfl.trans hfl_v.symm)
  refine ⟨fun x hx ↦ (hmid x hx).1, fun μ x hx ↦ ?_, fun r x hx ↦ (hright_ind r.1 r.isLt x hx).1⟩
  have hidx_μ : (⟨(⟨mL - 1 - (mL - 1 - μ.1), by omega⟩ : Fin mL).1, by omega⟩ :
      Fin (mL + 1 + mR)) = ⟨μ.1, by omega⟩ := by ext; dsimp; omega
  have hres := (hleft_ind (mL - 1 - μ.1) (by omega) x (by rwa [hidx_μ])).1
  rwa [hidx_μ, show (⟨mL - 1 - (mL - 1 - μ.1), by omega⟩ : Fin mL) = μ from by
    ext; dsimp; omega] at hres

/-- **1D Laplace-to-Transfer-Matrix Bridge** (`Proof_DNWR.tex:3-53,160-163`): if `(w, w_next, e)`
satisfies homogeneous `IsDNWRIterate1D` on `p.x` (with `(mL + mR) / 2 = mL` and per-interface
relaxation `θ`) on `(0, ∞)` and its Laplace transforms at `s > 0` commute with spatial
differentiation on each closed subdomain `[leftX r, rightX r]`, then
`realLaplace (w_next i) s = ((p.ρHat (s ^ ν) θ).mulVec (realLaplace (w ·) s)) i`. -/
theorem isDNWRIterate1D_laplace_mulVec_ρHat {mL mR : ℕ} (p : SplitParams mL mR)
    (hmid_eq : (mL + mR) / 2 = mL) {ν s : ℝ} {θ : Fin (mL + 1 + mR - 1) → ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hs : 0 < s)
    {w w_next : Fin (mL + 1 + mR - 1) → ℝ → ℝ} {e : Fin (mL + 1 + mR) → ℝ → ℝ → ℝ}
    (hiter : ∀ T > 0, IsDNWRIterate1D (by have := p.hmL; omega) ν T θ
      (fun k ↦ p.x ⟨k.1, by omega⟩) (fun r _ _ ↦ p.κ r) 0 0 0 0 w w_next e)
    (htime_reg : ∀ r ξ, ξ ∈ Ioo (p.leftX r) (p.rightX r) →
      (∀ k < (if 2 * ν ≤ 1 then 1 else 2), ∀ t > 0,
        DifferentiableAt ℝ (iteratedDeriv k (fun τ ↦ e r ξ τ)) t) ∧
      (∀ k < (if 2 * ν ≤ 1 then 1 else 2),
        Tendsto (iteratedDeriv k (fun τ ↦ e r ξ τ)) (𝓝[>] 0) (𝓝 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-s * t) *
        iteratedDeriv (if 2 * ν ≤ 1 then 1 else 2) (fun τ ↦ e r ξ τ) t) (Ioi 0) volume)
    (hspace_reg : ∀ r,
      (∀ ξ ∈ Icc (p.leftX r) (p.rightX r),
        DifferentiableWithinAt ℝ (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r)) ξ ∧
        realLaplace (fun t ↦ derivWithin (fun y ↦ e r y t)
          (Icc (p.leftX r) (p.rightX r)) ξ) s =
          derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
            (Icc (p.leftX r) (p.rightX r)) ξ) ∧
      ContinuousOn (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
        (Icc (p.leftX r) (p.rightX r))) (Icc (p.leftX r) (p.rightX r)) ∧
      (∀ ξ ∈ Ioo (p.leftX r) (p.rightX r),
        DifferentiableAt ℝ (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r))) ξ ∧
        (∀ t > 0, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ e r z t) y) ξ) ∧
        realLaplace (fun t ↦ deriv (fun z ↦ deriv (fun y ↦ e r y t) z) ξ) s =
          deriv (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
            (Icc (p.leftX r) (p.rightX r))) ξ))
    (hw_int : ∀ j, IntegrableOn (fun t ↦ Real.exp (-s * t) * w j t) (Ioi 0) volume ∧
      ∀ r, IntegrableOn (fun t ↦ Real.exp (-s * t) * e r (p.leftX r) t) (Ioi 0) volume ∧
        IntegrableOn (fun t ↦ Real.exp (-s * t) * e r (p.rightX r) t) (Ioi 0) volume) :
    let z : ℂ := ((s ^ ν : ℝ) : ℂ)
    let wPrev : Fin (mL + mR) → ℂ := fun j ↦ (realLaplace (w ⟨j.1, by omega⟩) s : ℂ)
    let wNext : Fin (mL + mR) → ℂ := fun i ↦ (realLaplace (w_next ⟨i.1, by omega⟩) s : ℂ)
    wNext = (p.ρHat z (fun k ↦ (θ ⟨k.1, by omega⟩ : ℂ))).mulVec wPrev := by
  let z_re : ℝ := s ^ ν
  have hz_re : 0 < z_re := Real.rpow_pos_of_pos hs ν
  let z : ℂ := (z_re : ℂ)
  let wPrev : Fin (mL + mR) → ℂ := fun j ↦ (realLaplace (w ⟨j.1, by omega⟩) s : ℂ)
  let uHat : Fin (mL + 1 + mR) → ℝ → ℂ :=
    fun r ξ ↦ ((realLaplace (fun τ ↦ e r ξ τ) s : ℝ) : ℂ)
  have hmidN : (mL + 1 + mR - 1) / 2 = mL := by
    rw [show mL + 1 + mR - 1 = mL + mR by omega]; exact hmid_eq
  have hpt_eq : ∀ f g : ℝ → ℝ, (∀ t > 0, f t = g t) → realLaplace f s = realLaplace g s :=
    fun f g hfg ↦ setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hfg t ht]
  have hderiv_uHat : ∀ r, ∀ ξ ∈ Icc (p.leftX r) (p.rightX r),
      DifferentiableWithinAt ℝ (uHat r) (Icc (p.leftX r) (p.rightX r)) ξ ∧
      derivWithin (uHat r) (Icc (p.leftX r) (p.rightX r)) ξ =
        ((derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r)) ξ : ℝ) : ℂ) := fun r ξ hξ ↦ by
    have hd := ((hspace_reg r).1 ξ hξ).1.hasDerivWithinAt.ofReal_comp
    exact ⟨hd.differentiableWithinAt, hd.derivWithin (uniqueDiffOn_Icc (p.leftX_lt_rightX r) ξ hξ)⟩
  have hd_cont : ∀ r, ContinuousOn
      (derivWithin (uHat r) (Icc (p.leftX r) (p.rightX r))) (Icc (p.leftX r) (p.rightX r)) :=
    fun r ↦ (Complex.continuous_ofReal.comp_continuousOn (hspace_reg r).2.1).congr fun ξ hξ ↦
      (hderiv_uHat r ξ hξ).2
  have hd2_uHat : ∀ r, ∀ ξ ∈ Ioo (p.leftX r) (p.rightX r),
      HasDerivAt (derivWithin (uHat r) (Icc (p.leftX r) (p.rightX r)))
        (((deriv (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r))) ξ : ℝ) : ℂ)) ξ := fun r ξ hξ ↦ by
    have hloc : derivWithin (uHat r) (Icc (p.leftX r) (p.rightX r)) =ᶠ[𝓝 ξ]
        fun y ↦ ((derivWithin (fun q ↦ realLaplace (fun τ ↦ e r q τ) s)
          (Icc (p.leftX r) (p.rightX r)) y : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with y hy
      exact (hderiv_uHat r y ⟨hy.1.le, hy.2.le⟩).2
    exact (((hspace_reg r).2.2 ξ hξ).1.hasDerivAt.ofReal_comp).congr_of_eventuallyEq hloc
  have hcmul : ∀ (c : ℝ) (g : ℝ → ℝ),
      realLaplace (fun t ↦ c * g t) s = c * realLaplace g s := fun c g ↦ by
    rw [realLaplace_def, realLaplace_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hode : ∀ r, ∀ ξ ∈ Ioo (p.leftX r) (p.rightX r),
      (p.κ r : ℂ) * deriv (derivWithin (uHat r) (Icc (p.leftX r) (p.rightX r))) ξ =
        (z ^ 2) * uHat r ξ := fun r ξ hξ ↦ by
    rw [(hd2_uHat r ξ hξ).deriv]
    obtain ⟨ht1, ht2, ht3⟩ := htime_reg r ξ hξ
    have hpde_pt : ∀ t > 0, caputoTimeDeriv ν (fun τ ↦ e r ξ τ) t =
        p.κ r * deriv (fun z ↦ deriv (fun w ↦ e r w t) z) ξ := fun t ht ↦ by
      have h := (hiter (t + 1) (by linarith)).1 r ξ hξ t ⟨ht, by linarith⟩
      simp only [Pi.zero_apply, add_zero] at h
      rwa [deriv_const_mul (p.κ r) (((hspace_reg r).2.2 ξ hξ).2.1 t ht)] at h
    have hlap_eq : s ^ (2 * ν) * realLaplace (fun τ ↦ e r ξ τ) s =
        p.κ r * deriv (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r))) ξ := by
      rw [← realLaplace_caputoTimeDeriv hν₁ hs ht1 ht2 ht3, hpt_eq _ _ hpde_pt, hcmul,
        ((hspace_reg r).2.2 ξ hξ).2.2]
    have hz_sq : z ^ 2 = ((s ^ (2 * ν) : ℝ) : ℂ) := by
      dsimp [z, z_re]
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast (s ^ ν) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hs.le, mul_comm]
    rw [hz_sq]; dsimp [uHat]; exact_mod_cast hlap_eq.symm
  have hflux_sub_eq : ∀ {i j : Fin (mL + 1 + mR)} {p1 p2 : Fin (mL + mR + 2)} {q t : ℝ},
      i.1 = j.1 → p1.1 = j.1 → p2.1 = j.1 + 1 →
      p.κ i * derivWithin (fun y ↦ e i y t) (Icc (p.x p1) (p.x p2)) q =
        p.κ j * derivWithin (fun y ↦ e j y t) (Icc (p.leftX j) (p.rightX j)) q := by
    intro i j p1 p2 q t hi hp1 hp2
    have hlt : j.1 < mL + mR + 1 := Nat.lt_of_lt_of_eq j.isLt (add_right_comm mL 1 mR)
    have h1 : i = j := Fin.ext hi
    have h2 : p1 = ⟨j.1, Nat.lt_succ_of_lt hlt⟩ := Fin.ext hp1
    have h3 : p2 = ⟨j.1 + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext hp2
    rw [h1, h2, h3]; rfl
  have hlin_lap : ∀ (c₁ c₂ : ℝ) (g₁ g₂ : ℝ → ℝ),
      IntegrableOn (fun t ↦ Real.exp (-s * t) * g₁ t) (Ioi 0) volume →
      IntegrableOn (fun t ↦ Real.exp (-s * t) * g₂ t) (Ioi 0) volume →
      realLaplace (fun t ↦ c₁ * g₁ t + c₂ * g₂ t) s =
        c₁ * realLaplace g₁ s + c₂ * realLaplace g₂ s := fun c₁ c₂ g₁ g₂ h1 h2 ↦ by
    rw [realLaplace_def, realLaplace_def, realLaplace_def, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (h1.const_mul c₁) (h2.const_mul c₂)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hbvp := p.laplace_subdomain_bvp_unique hz_re wPrev uHat
    (fun r ξ hξ ↦ (hderiv_uHat r ξ hξ).1) hd_cont
    (fun r ξ hξ ↦ (hd2_uHat r ξ hξ).differentiableAt) hode
    ⟨by dsimp [uHat, wPrev]; congr 1; refine hpt_eq _ _ fun t ht ↦
        (((hiter (t + 1) (by linarith)).2.2.2.1 (subMid mL mR) t ⟨ht, by linarith⟩).2.1
          hmidN.symm).1 p.hmL,
     by dsimp [uHat, wPrev]; congr 1; refine hpt_eq _ _ fun t ht ↦
        (((hiter (t + 1) (by linarith)).2.2.2.1 (subMid mL mR) t ⟨ht, by linarith⟩).2.1
          hmidN.symm).2 (by have := p.hmR; rw [val_subMid_eq]; omega)⟩
    (fun μ ↦ by
      by_cases h0 : μ.1 = 0
      · rw [dite_eq_left h0]; dsimp [uHat]
        rw [hpt_eq _ (fun _ ↦ 0) fun t ht ↦ by
          have hb := (hiter (t + 1) (by linarith)).2.2.1 t ⟨ht, by linarith⟩
          rw [show (⟨μ.1, by omega⟩ : Fin (mL + 1 + mR)) = ⟨0, by have := p.hmL; omega⟩ from
            Fin.ext h0]; exact hb.1]
        simp [realLaplace_def]
      · rw [dite_eq_right h0]; dsimp [uHat, wPrev]; congr 1; refine hpt_eq _ _ fun t ht ↦ ?_
        have hlt : (⟨μ.1, by omega⟩ : Fin (mL + 1 + mR)).1 < (mL + 1 + mR - 1) / 2 := by
          rw [hmidN]; exact μ.isLt
        exact (((hiter (t + 1) (by linarith)).2.2.2.1 ⟨μ.1, by omega⟩ t ⟨ht, by linarith⟩).1
          hlt).1 (Nat.pos_of_ne_zero h0))
    (fun μ ↦ by
      rw [(hderiv_uHat ⟨μ.1, by omega⟩ _ ⟨(p.leftX_lt_rightX _).le, le_rfl⟩).2,
        (hderiv_uHat ⟨μ.1 + 1, by omega⟩ _ ⟨le_rfl, (p.leftX_lt_rightX _).le⟩).2,
        ← ((hspace_reg ⟨μ.1, by omega⟩).1 _ ⟨(p.leftX_lt_rightX _).le, le_rfl⟩).2,
        ← ((hspace_reg ⟨μ.1 + 1, by omega⟩).1 _ ⟨le_rfl, (p.leftX_lt_rightX _).le⟩).2]
      have hfl_real : p.κ ⟨μ.1, by omega⟩ *
          realLaplace (fun t ↦ derivWithin (fun y ↦ e ⟨μ.1, by omega⟩ y t)
            (Icc (p.leftX ⟨μ.1, by omega⟩) (p.rightX ⟨μ.1, by omega⟩))
            (p.rightX ⟨μ.1, by omega⟩)) s =
          p.κ ⟨μ.1 + 1, by omega⟩ *
            realLaplace (fun t ↦ derivWithin (fun y ↦ e ⟨μ.1 + 1, by omega⟩ y t)
              (Icc (p.leftX ⟨μ.1 + 1, by omega⟩) (p.rightX ⟨μ.1 + 1, by omega⟩))
              (p.leftX ⟨μ.1 + 1, by omega⟩)) s := by
        rw [← hcmul, ← hcmul]; refine hpt_eq _ _ fun t ht ↦ ?_
        have hlt : (⟨μ.1, by omega⟩ : Fin (mL + 1 + mR)).1 < (mL + 1 + mR - 1) / 2 := by
          rw [hmidN]; exact μ.isLt
        have hf := (((hiter (t + 1) (by linarith)).2.2.2.1 ⟨μ.1, by omega⟩ t ⟨ht, by linarith⟩).1
          hlt).2 (by have := p.hmR; dsimp; omega)
        dsimp only at hf
        rw [hflux_sub_eq (j := ⟨μ.1, by omega⟩) rfl rfl rfl,
          hflux_sub_eq (j := ⟨μ.1 + 1, by omega⟩) rfl rfl rfl] at hf
        rw [show (⟨(⟨μ.1, by omega⟩ : Fin (mL + 1 + mR)).succ.1, by omega⟩ :
            Fin (mL + mR + 2)) = ⟨μ.1 + 1, by omega⟩ from rfl] at hf
        rw [p.rightX_eq, p.leftX_eq]; exact hf
      exact_mod_cast hfl_real)
    (fun r ↦ by
      by_cases hr : r.1 + 1 < mR
      · rw [dite_eq_left hr]; dsimp [uHat, wPrev]; congr 1; refine hpt_eq _ _ fun t ht ↦ ?_
        have hgt : (mL + 1 + mR - 1) / 2 < (⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR)).1 := by
          rw [hmidN]; dsimp; omega
        have hm := (((hiter (t + 1) (by linarith)).2.2.2.1 ⟨mL + 1 + r.1, by omega⟩ t
          ⟨ht, by linarith⟩).2.2 hgt).2 (by dsimp; omega)
        rw [p.rightX_eq]; dsimp only [Fin.succ] at hm ⊢
        rwa [show (⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR - 1)) =
          ⟨mL + r.1 + 1, by omega⟩ from by ext; dsimp; omega] at hm
      · rw [dite_eq_right hr]; dsimp [uHat]
        rw [hpt_eq _ (fun _ ↦ 0) fun t ht ↦ by
          have hb := (hiter (t + 1) (by linarith)).2.2.1 t ⟨ht, by linarith⟩
          rw [show p.rightX ⟨mL + 1 + r.1, by omega⟩ = p.x ⟨mL + mR + 1, by omega⟩ from by
              rw [p.rightX_eq]; congr 1; ext; dsimp; omega,
            show (⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR)) =
              ⟨mL + 1 + mR - 1, by have := p.hmL; omega⟩ from by ext; dsimp; omega]
          simpa [show mL + 1 + mR = mL + mR + 1 by omega] using hb.2]
        simp [realLaplace_def])
    (fun r ↦ by
      rw [(hderiv_uHat ⟨mL + 1 + r.1, by omega⟩ _ ⟨le_rfl, (p.leftX_lt_rightX _).le⟩).2,
        (hderiv_uHat ⟨mL + r.1, by omega⟩ _ ⟨(p.leftX_lt_rightX _).le, le_rfl⟩).2,
        ← ((hspace_reg ⟨mL + 1 + r.1, by omega⟩).1 _ ⟨le_rfl, (p.leftX_lt_rightX _).le⟩).2,
        ← ((hspace_reg ⟨mL + r.1, by omega⟩).1 _ ⟨(p.leftX_lt_rightX _).le, le_rfl⟩).2]
      have hfl_real : p.κ ⟨mL + 1 + r.1, by omega⟩ *
          realLaplace (fun t ↦ derivWithin (fun y ↦ e ⟨mL + 1 + r.1, by omega⟩ y t)
            (Icc (p.leftX ⟨mL + 1 + r.1, by omega⟩) (p.rightX ⟨mL + 1 + r.1, by omega⟩))
            (p.leftX ⟨mL + 1 + r.1, by omega⟩)) s =
          p.κ ⟨mL + r.1, by omega⟩ *
            realLaplace (fun t ↦ derivWithin (fun y ↦ e ⟨mL + r.1, by omega⟩ y t)
              (Icc (p.leftX ⟨mL + r.1, by omega⟩) (p.rightX ⟨mL + r.1, by omega⟩))
              (p.rightX ⟨mL + r.1, by omega⟩)) s := by
        rw [← hcmul, ← hcmul]; refine hpt_eq _ _ fun t ht ↦ ?_
        have hgt : (mL + 1 + mR - 1) / 2 < (⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR)).1 := by
          rw [hmidN]; dsimp; omega
        have hf := (((hiter (t + 1) (by linarith)).2.2.2.1 ⟨mL + 1 + r.1, by omega⟩ t
          ⟨ht, by linarith⟩).2.2 hgt).1 (by dsimp; omega)
        dsimp only at hf
        rw [hflux_sub_eq (j := ⟨mL + 1 + r.1, by omega⟩) rfl rfl rfl,
          hflux_sub_eq (j := ⟨mL + r.1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)] at hf
        have hxL : (⟨(⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR)).castSucc.1, by omega⟩ :
            Fin (mL + mR + 2)) = ⟨mL + 1 + r.1, by omega⟩ := rfl
        have hxR : (⟨(⟨mL + 1 + r.1, by omega⟩ : Fin (mL + 1 + mR)).castSucc.1, by omega⟩ :
            Fin (mL + mR + 2)) = ⟨mL + r.1 + 1, by omega⟩ := by ext; dsimp; omega
        rw [p.leftX_eq, p.rightX_eq]; conv_rhs at hf => rw [hxR]
        rw [hxL] at hf; exact hf
      exact_mod_cast hfl_real)
  have hz_pos : 0 < z.re := by simpa [z] using hz_re
  have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr hz_re.ne'
  have hσ_ne : ∀ j, p.σ j z ≠ 0 := fun _ ↦ p.σ_ne_zero_of_re_pos hz_pos
  have hγ_ne : ∀ j, p.γ j z ≠ 0 := fun _ ↦ p.γ_ne_zero_of_re_pos hz_pos
  dsimp only
  rw [← p.wHatNext_eq_mulVec_ρHat hz_ne hσ_ne hγ_ne (fun k ↦ (θ ⟨k.1, by omega⟩ : ℂ)) wPrev]
  ext i
  by_cases hi : i.1 < mL
  · rw [p.wHatNext_eq, dite_eq_left hi, ← hbvp.2.1 ⟨i.1, hi⟩ _ ⟨(p.leftX_lt_rightX _).le, le_rfl⟩]
    dsimp [uHat, wPrev]
    have hlap_upd : realLaplace (w_next ⟨i.1, by omega⟩) s =
        θ ⟨i.1, by omega⟩ * realLaplace (fun t ↦ e ⟨i.1, by omega⟩ (p.rightX ⟨i.1, by omega⟩) t) s +
          (1 - θ ⟨i.1, by omega⟩) * realLaplace (w ⟨i.1, by omega⟩) s := by
      rw [← hlin_lap _ _ _ _ ((hw_int ⟨i.1, by omega⟩).2 ⟨i.1, by omega⟩).2
        (hw_int ⟨i.1, by omega⟩).1]
      refine hpt_eq _ _ fun t ht ↦ ?_
      have hupd := (hiter (t + 1) (by linarith)).2.2.2.2 ⟨i.1, by omega⟩ t ⟨ht, by linarith⟩
      dsimp only at hupd
      rw [ite_eq_left (by rw [hmidN]; exact hi : i.1 < (mL + 1 + mR - 1) / 2)] at hupd
      rw [p.rightX_eq]; dsimp only; rw [hupd]
    exact_mod_cast hlap_upd
  · have hidx : (⟨mL + 1 + (i.1 - mL), by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨i.1 + 1, by omega⟩ := by ext; dsimp; omega
    have hu_eq := hbvp.2.2 ⟨i.1 - mL, by omega⟩ (p.leftX ⟨mL + 1 + (i.1 - mL), by omega⟩)
      ⟨le_rfl, (p.leftX_lt_rightX _).le⟩
    rw [hidx] at hu_eq
    rw [p.wHatNext_eq, dite_eq_right hi, ← hu_eq]; dsimp [uHat, wPrev]
    have hlap_upd : realLaplace (w_next ⟨i.1, by omega⟩) s =
        θ ⟨i.1, by omega⟩ *
            realLaplace (fun t ↦ e ⟨i.1 + 1, by omega⟩ (p.leftX ⟨i.1 + 1, by omega⟩) t) s +
          (1 - θ ⟨i.1, by omega⟩) * realLaplace (w ⟨i.1, by omega⟩) s := by
      rw [← hlin_lap _ _ _ _ ((hw_int ⟨i.1, by omega⟩).2 ⟨i.1 + 1, by omega⟩).1
        (hw_int ⟨i.1, by omega⟩).1]
      refine hpt_eq _ _ fun t ht ↦ ?_
      have hupd := (hiter (t + 1) (by linarith)).2.2.2.2 ⟨i.1, by omega⟩ t ⟨ht, by linarith⟩
      dsimp only at hupd
      rw [ite_eq_right (by rw [hmidN]; exact hi : ¬(i.1 < (mL + 1 + mR - 1) / 2))] at hupd
      rw [p.leftX_eq]; dsimp only; rw [hupd]
    exact_mod_cast hlap_upd

/-- **Optimal-relaxation 1D Laplace-to-Transfer-Matrix Bridge** (`Proof_DNWR.tex:54-66`):
specialization of `SplitParams.isDNWRIterate1D_laplace_mulVec_ρHat` at `θ = p.θStar`, yielding
`wNext = (p.ρHatOpt (s ^ ν)).mulVec wPrev`. -/
theorem isDNWRIterate1D_laplace_mulVec_ρHatOpt {mL mR : ℕ} (p : SplitParams mL mR)
    (hmid_eq : (mL + mR) / 2 = mL) {ν s : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hs : 0 < s)
    {w w_next : Fin (mL + 1 + mR - 1) → ℝ → ℝ} {e : Fin (mL + 1 + mR) → ℝ → ℝ → ℝ}
    (hiter : ∀ T > 0, IsDNWRIterate1D (by have := p.hmL; omega) ν T
      (fun k ↦ p.θStar ⟨k.1, by omega⟩) (fun k ↦ p.x ⟨k.1, by omega⟩)
      (fun r _ _ ↦ p.κ r) 0 0 0 0 w w_next e)
    (htime_reg : ∀ r ξ, ξ ∈ Ioo (p.leftX r) (p.rightX r) →
      (∀ k < (if 2 * ν ≤ 1 then 1 else 2), ∀ t > 0,
        DifferentiableAt ℝ (iteratedDeriv k (fun τ ↦ e r ξ τ)) t) ∧
      (∀ k < (if 2 * ν ≤ 1 then 1 else 2),
        Tendsto (iteratedDeriv k (fun τ ↦ e r ξ τ)) (𝓝[>] 0) (𝓝 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-s * t) *
        iteratedDeriv (if 2 * ν ≤ 1 then 1 else 2) (fun τ ↦ e r ξ τ) t) (Ioi 0) volume)
    (hspace_reg : ∀ r,
      (∀ ξ ∈ Icc (p.leftX r) (p.rightX r),
        DifferentiableWithinAt ℝ (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r)) ξ ∧
        realLaplace (fun t ↦ derivWithin (fun y ↦ e r y t)
          (Icc (p.leftX r) (p.rightX r)) ξ) s =
          derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
            (Icc (p.leftX r) (p.rightX r)) ξ) ∧
      ContinuousOn (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
        (Icc (p.leftX r) (p.rightX r))) (Icc (p.leftX r) (p.rightX r)) ∧
      (∀ ξ ∈ Ioo (p.leftX r) (p.rightX r),
        DifferentiableAt ℝ (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
          (Icc (p.leftX r) (p.rightX r))) ξ ∧
        (∀ t > 0, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ e r z t) y) ξ) ∧
        realLaplace (fun t ↦ deriv (fun z ↦ deriv (fun y ↦ e r y t) z) ξ) s =
          deriv (derivWithin (fun y ↦ realLaplace (fun τ ↦ e r y τ) s)
            (Icc (p.leftX r) (p.rightX r))) ξ))
    (hw_int : ∀ j, IntegrableOn (fun t ↦ Real.exp (-s * t) * w j t) (Ioi 0) volume ∧
      ∀ r, IntegrableOn (fun t ↦ Real.exp (-s * t) * e r (p.leftX r) t) (Ioi 0) volume ∧
        IntegrableOn (fun t ↦ Real.exp (-s * t) * e r (p.rightX r) t) (Ioi 0) volume) :
    let z : ℂ := ((s ^ ν : ℝ) : ℂ)
    let wPrev : Fin (mL + mR) → ℂ := fun j ↦ (realLaplace (w ⟨j.1, by omega⟩) s : ℂ)
    let wNext : Fin (mL + mR) → ℂ := fun i ↦ (realLaplace (w_next ⟨i.1, by omega⟩) s : ℂ)
    wNext = (p.ρHatOpt z).mulVec wPrev := by
  have h := p.isDNWRIterate1D_laplace_mulVec_ρHat hmid_eq hν₀ hν₁ hs hiter
    htime_reg hspace_reg hw_int
  dsimp only at h ⊢; rwa [SplitParams.ρHatOpt_def]

end SplitParams

/-! ### 3. 2D Fourier Sine Eigenmode PDE Reduction (`Proof_DNWR2D.tex:2-6`) -/

private lemma deriv_const_mul_real (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ ↦ c * f τ) t = c * deriv f t := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hdf : DifferentiableAt ℝ f t
    · exact deriv_const_mul c hdf
    · have hnd : ¬DifferentiableAt ℝ (fun τ ↦ c * f τ) t := fun hcf ↦
        hdf ((hcf.const_mul c⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]))
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdf, mul_zero]

/-- **2D Fourier sine eigenmode PDE reduction** (`Proof_DNWR2D.tex:2-6`): for a separable mode
`u(x, y, t) = U(x, t) * sin ((n + 1) * y)` on `(a, b) × (0, π) × (0, T)` with homogeneous boundary
and initial conditions (`U(a, t) = U(b, t) = 0`, `U(x, 0) = 0`) and constant diffusion `κ`,
`IsCaputoDiffusionSolution2D` holds if and only if `U` satisfies the shifted 1D fractional
reaction-diffusion equation
`caputoTimeDeriv ν (U x) t = κ * deriv (deriv (U · t)) x - κ * (n + 1)^2 * U x t`. -/
theorem isCaputoDiffusionSolution2D_sine_mode_iff {ν T a b κ : ℝ} (n : ℕ) {U : ℝ → ℝ → ℝ}
    (hU_x1 : ∀ x t, DifferentiableAt ℝ (fun z ↦ U z t) x)
    (hU_x2 : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun ξ ↦ deriv (fun z ↦ U z t) ξ) x)
    (hU_bc : ∀ t ∈ Ioo 0 T, U a t = 0 ∧ U b t = 0) (hU_init : ∀ x ∈ Ioo a b, U x 0 = 0) :
    IsCaputoDiffusionSolution2D ν T a b 0 π (fun _ _ _ ↦ κ) 0 0 0
      (fun x y t ↦ U x t * Real.sin (((n + 1 : ℕ) : ℝ) * y)) ↔
    ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      caputoTimeDeriv ν (fun τ ↦ U x τ) t =
        κ * deriv (fun ξ ↦ deriv (fun z ↦ U z t) ξ) x - κ * (((n + 1 : ℕ) : ℝ) ^ 2) * U x t := by
  let ω : ℝ := ((n + 1 : ℕ) : ℝ)
  have hω_pos : 0 < ω := by positivity
  have hcap_pull : ∀ x y t, caputoTimeDeriv ν (fun τ ↦ U x τ * Real.sin (ω * y)) t =
      Real.sin (ω * y) * caputoTimeDeriv ν (fun τ ↦ U x τ) t := fun x y t ↦ by
    have hsmul : (fun τ ↦ U x τ * Real.sin (ω * y)) = Real.sin (ω * y) • fun τ ↦ U x τ :=
      funext fun _ ↦ mul_comm _ _
    have hmul : (fun τ ↦ U x τ * Real.sin (ω * y)) = fun τ ↦ Real.sin (ω * y) * U x τ :=
      funext fun _ ↦ mul_comm _ _
    rw [caputoTimeDeriv_def, caputoTimeDeriv_def]
    split_ifs
    · rw [hsmul, MeasureTheory.caputoDerivOrder_const_smul, smul_eq_mul]
    · rw [hmul, iteratedDeriv_one, iteratedDeriv_one, deriv_const_mul_real]
    · rw [hsmul, MeasureTheory.caputoDerivOrder_const_smul, smul_eq_mul]
    · rw [hmul, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun τ ↦ Real.sin (ω * y) * U x τ) =
          fun τ ↦ Real.sin (ω * y) * deriv (fun s ↦ U x s) τ from
          funext fun τ ↦ deriv_const_mul_real (Real.sin (ω * y)) (fun s ↦ U x s) τ,
        deriv_const_mul_real]
  have hx_term : ∀ x ∈ Ioo a b, ∀ y : ℝ, ∀ t ∈ Ioo 0 T,
      deriv (fun ξ ↦ κ * deriv (fun z ↦ U z t * Real.sin (ω * y)) ξ) x =
        Real.sin (ω * y) * (κ * deriv (fun ξ ↦ deriv (fun z ↦ U z t) ξ) x) := fun x hx y t ht ↦ by
    have hd1 : (fun ξ ↦ κ * deriv (fun z ↦ U z t * Real.sin (ω * y)) ξ) =
        fun ξ ↦ (κ * Real.sin (ω * y)) * deriv (fun z ↦ U z t) ξ := by
      ext ξ; rw [deriv_mul_const (hU_x1 ξ t)]; ring
    rw [hd1, deriv_const_mul _ (hU_x2 x hx t ht)]; ring
  have hy_term : ∀ x y t : ℝ,
      deriv (fun η ↦ κ * deriv (fun w ↦ U x t * Real.sin (ω * w)) η) y =
        Real.sin (ω * y) * (-(κ * ω ^ 2 * U x t)) := fun x y t ↦ by
    have hd1 : ∀ η, HasDerivAt (fun w ↦ U x t * Real.sin (ω * w))
        (U x t * ω * Real.cos (ω * η)) η := fun η ↦
      (((Real.hasDerivAt_sin (ω * η)).comp η
        (((hasDerivAt_id η).const_mul ω).congr_deriv (mul_one ω))).const_mul (U x t)).congr_deriv
        (by ring)
    have hfun : (fun η ↦ κ * deriv (fun w ↦ U x t * Real.sin (ω * w)) η) =
        fun η ↦ (κ * (U x t * ω)) * Real.cos (ω * η) := by
      ext η; rw [(hd1 η).deriv]; ring
    have hd2 : HasDerivAt (fun η ↦ (κ * (U x t * ω)) * Real.cos (ω * η))
        (Real.sin (ω * y) * (-(κ * ω ^ 2 * U x t))) y :=
      (((Real.hasDerivAt_cos (ω * y)).comp y
        (((hasDerivAt_id y).const_mul ω).congr_deriv (mul_one ω))).const_mul
        (κ * (U x t * ω))).congr_deriv (by ring)
    rw [hfun, hd2.deriv]
  constructor
  · intro hsol x hx t ht
    let y₀ : ℝ := π / (2 * ω)
    have hy₀ : y₀ ∈ Ioo 0 π := ⟨by positivity, div_lt_self Real.pi_pos (by
      dsimp [ω]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hsin_y₀ : Real.sin (ω * y₀) = 1 := by
      rw [show ω * y₀ = π / 2 by dsimp [y₀]; field_simp [hω_pos.ne'], Real.sin_pi_div_two]
    have hpde := hsol.1 x hx y₀ hy₀ t ht
    rw [hcap_pull, hx_term x hx y₀ t ht, hy_term, hsin_y₀] at hpde
    simp only [Pi.zero_apply, add_zero, one_mul] at hpde; linarith
  · intro hode
    refine ⟨fun x hx y _ t ht ↦ ?_, fun y _ t ht ↦ ?_, fun x _ t _ ↦ ?_, fun x hx y _ ↦ ?_⟩
    · rw [hcap_pull, hx_term x hx y t ht, hy_term, hode x hx t ht]
      simp only [Pi.zero_apply, add_zero]; ring
    · simp [(hU_bc t ht).1, (hU_bc t ht).2]
    · dsimp only [ω, Pi.zero_apply]
      rw [mul_zero, Real.sin_zero, mul_zero, Real.sin_nat_mul_pi (n + 1), mul_zero]
      exact ⟨rfl, rfl⟩
    · simp [hU_init x hx]

/-! ### 4. Concrete Non-Vacuity Witnesses (`IsCaputoDiffusionSolution2D` & `IsDNWRIterate1D`) -/

/-- Non-vacuity witness for `IsCaputoDiffusionSolution2D` on `(0, π)^2 × (0, 1)` at `ν = 1 / 2`:
`u(x, y, t) = t * sin x * sin y` solves `\eqref{model_problem}` with
`u(π / 2, π / 2, 1 / 2) = 1 / 2 > 0`. -/
theorem caputoDiffusionSolution2D_witness :
    ∃ (f u : ℝ → ℝ → ℝ → ℝ), u (π / 2) (π / 2) (1 / 2) = 1 / 2 ∧
      IsCaputoDiffusionSolution2D (1 / 2) 1 0 π 0 π (fun _ _ _ ↦ 1) f 0 0 u := by
  let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ t * Real.sin x * Real.sin y
  let f : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ (1 + 2 * t) * Real.sin x * Real.sin y
  refine ⟨f, u, by simp [u, Real.sin_pi_div_two],
    ⟨fun x _ y _ t _ ↦ ?_, fun y _ t _ ↦ by simp [u, Real.sin_pi],
      fun x _ t _ ↦ by simp [u, Real.sin_pi], fun x _ y _ ↦ by simp [u]⟩⟩
  have hcap : caputoTimeDeriv (1 / 2) (fun τ ↦ u x y τ) t = Real.sin x * Real.sin y := by
    rw [caputoTimeDeriv_half]
    have hdd := ((hasDerivAt_id t).mul_const (Real.sin x * Real.sin y)).deriv
    simp [u, mul_assoc] at hdd ⊢
  have hdx : deriv (fun ξ ↦ 1 * deriv (fun z ↦ u z y t) ξ) x = -t * Real.sin x * Real.sin y := by
    have hfn : (fun ξ ↦ 1 * deriv (fun z ↦ u z y t) ξ) = fun ξ ↦ (t * Real.sin y) * Real.cos ξ := by
      ext ξ; rw [one_mul, show (fun z ↦ u z y t) = fun z ↦ (t * Real.sin y) * Real.sin z from
        funext fun _ ↦ by dsimp [u]; ring, ((Real.hasDerivAt_sin ξ).const_mul _).deriv]
    rw [hfn, ((Real.hasDerivAt_cos x).const_mul (t * Real.sin y)).deriv]; ring
  have hdy : deriv (fun η ↦ 1 * deriv (fun w ↦ u x w t) η) y = -t * Real.sin x * Real.sin y := by
    have hfn : (fun η ↦ 1 * deriv (fun w ↦ u x w t) η) = fun η ↦ (t * Real.sin x) * Real.cos η := by
      ext η; rw [one_mul, ((Real.hasDerivAt_sin η).const_mul _).deriv]
    rw [hfn, ((Real.hasDerivAt_cos y).const_mul (t * Real.sin x)).deriv]; ring
  rw [hcap, hdx, hdy]; dsimp [f]; ring

/-- Concrete 3-subdomain (`N = 3`) non-vacuity witness for `IsDNWRIterate1D` on `x = ![0, 1, 2, 3]`
with `ν = 1 / 2`, `θ = ![1 / 2, 1 / 2]`, and nontrivial subdomain and interface iterates. -/
theorem dnwrIterate1D_three_subdomain_witness :
    ∃ (f : ℝ → ℝ → ℝ) (ψ ψ_next : Fin 2 → ℝ → ℝ) (u : Fin 3 → ℝ → ℝ → ℝ),
      ψ_next 0 (1 / 2) = 3 / 4 ∧ ψ_next 1 (1 / 2) = 3 / 4 ∧ u 1 (3 / 2) (1 / 2) = 9 / 8 ∧
      IsDNWRIterate1D (by decide : 0 < 3) (1 / 2) 1 (![1 / 2, 1 / 2]) (![0, 1, 2, 3])
        (fun _ _ _ ↦ 1) f 0 0 0 ψ ψ_next u := by
  let f : ℝ → ℝ → ℝ := fun ξ t ↦
    if ξ < 1 then ξ else if ξ < 2 then ξ * (3 - ξ) + 2 * t else 3 - ξ
  let ψ : Fin 2 → ℝ → ℝ := fun _ t ↦ 2 * t
  let ψ_next : Fin 2 → ℝ → ℝ := fun _ t ↦ (3 / 2) * t
  let u : Fin 3 → ℝ → ℝ → ℝ :=
    ![fun ξ t ↦ ξ * t, fun ξ t ↦ ξ * (3 - ξ) * t, fun ξ t ↦ (3 - ξ) * t]
  have hd0_at : ∀ ξ t, HasDerivAt (fun w ↦ u 0 w t) t ξ := fun ξ t ↦ by
    simpa [u] using (hasDerivAt_id ξ).mul_const t
  have hd1_at : ∀ ξ t, HasDerivAt (fun w ↦ u 1 w t) ((3 - 2 * ξ) * t) ξ := fun ξ t ↦ by
    have h := (((hasDerivAt_id ξ).const_mul 3).sub (hasDerivAt_pow 2 ξ)).mul_const t
    rw [show (fun w ↦ u 1 w t) = fun w ↦ (3 * w - w ^ 2) * t from funext fun w ↦ by
      dsimp [u]; ring]
    exact h.congr_deriv (by ring)
  have hd2_at : ∀ ξ t, HasDerivAt (fun w ↦ u 2 w t) (-t) ξ := fun ξ t ↦
    (((hasDerivAt_const ξ (3 : ℝ)).sub (hasDerivAt_id ξ)).mul_const t).congr_deriv (by ring)
  refine ⟨f, ψ, ψ_next, u, by norm_num [ψ_next], by norm_num [ψ_next], by norm_num [u],
    ⟨fun i ξ hξ t _ ↦ ?_, fun i ξ _ ↦ by fin_cases i <;> simp [u], fun t _ ↦ by simp [u],
      fun i t _ ↦ ?_, fun j t _ ↦ by fin_cases j <;> · dsimp [ψ_next, ψ, u]; norm_num; ring⟩⟩
  · fin_cases i
    · have hξ0 : ξ ∈ Ioo (0 : ℝ) 1 := by simpa using hξ
      have hsp : deriv (fun z ↦ 1 * deriv (fun w ↦ u 0 w t) z) ξ = 0 := by
        simp_rw [one_mul, fun z ↦ (hd0_at z t).deriv]; exact deriv_const ξ t
      change caputoTimeDeriv (1 / 2) (fun τ ↦ u 0 ξ τ) t =
        deriv (fun z ↦ 1 * deriv (fun w ↦ u 0 w t) z) ξ + f ξ t
      rw [caputoTimeDeriv_half, show deriv (fun τ ↦ u 0 ξ τ) t = ξ by simp [u], hsp]
      simp [f, hξ0.2]
    · have hξ1 : ξ ∈ Ioo (1 : ℝ) 2 := by simpa using hξ
      have hsp : deriv (fun z ↦ 1 * deriv (fun w ↦ u 1 w t) z) ξ = -2 * t := by
        simp_rw [one_mul, fun z ↦ (hd1_at z t).deriv]
        exact ((((hasDerivAt_const ξ (3 : ℝ)).sub
          ((hasDerivAt_id ξ).const_mul 2)).mul_const t).congr_deriv (by simp)).deriv
      change caputoTimeDeriv (1 / 2) (fun τ ↦ u 1 ξ τ) t =
        deriv (fun z ↦ 1 * deriv (fun w ↦ u 1 w t) z) ξ + f ξ t
      rw [caputoTimeDeriv_half, show deriv (fun τ ↦ u 1 ξ τ) t = ξ * (3 - ξ) by simp [u, mul_assoc],
        hsp]
      dsimp [f]; rw [ite_eq_right (not_lt.mpr hξ1.1.le), ite_eq_left hξ1.2]; ring
    · have hξ2 : ξ ∈ Ioo (2 : ℝ) 3 := by simpa using hξ
      have hsp : deriv (fun z ↦ 1 * deriv (fun w ↦ u 2 w t) z) ξ = 0 := by
        simp_rw [one_mul, fun z ↦ (hd2_at z t).deriv]; exact deriv_const ξ (-t)
      change caputoTimeDeriv (1 / 2) (fun τ ↦ u 2 ξ τ) t =
        deriv (fun z ↦ 1 * deriv (fun w ↦ u 2 w t) z) ξ + f ξ t
      rw [caputoTimeDeriv_half, show deriv (fun τ ↦ u 2 ξ τ) t = 3 - ξ by simp [u], hsp]
      dsimp [f]
      rw [ite_eq_right (by linarith [hξ2.1] : ¬ξ < 1), ite_eq_right (not_lt.mpr hξ2.1.le)]; ring
  · fin_cases i
    · refine ⟨fun _ ↦ ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ ?_⟩,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      change 1 * derivWithin (fun w ↦ u 0 w t) (Icc 0 1) 1 =
        1 * derivWithin (fun w ↦ u 1 w t) (Icc 1 2) 1
      rw [(hd0_at 1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1
          ⟨zero_le_one, le_rfl⟩), (hd1_at 1 t).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc one_lt_two 1 ⟨le_rfl, one_le_two⟩)]; ring
    · refine ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨fun _ ↦ by dsimp [u, ψ]; ring, fun _ ↦ by dsimp [u, ψ]; ring⟩,
        fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨fun _ ↦ ?_, fun h1 ↦ absurd h1 (by decide)⟩⟩
      change 1 * derivWithin (fun w ↦ u 2 w t) (Icc 2 3) 2 =
        1 * derivWithin (fun w ↦ u 1 w t) (Icc 1 2) 2
      rw [(hd2_at 2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) 2
          ⟨le_rfl, by norm_num⟩), (hd1_at 2 t).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc one_lt_two 2 ⟨one_le_two, le_rfl⟩)]; ring

private lemma iteratedDeriv_two_mul_const (c : ℝ) : iteratedDeriv 2 (fun τ : ℝ ↦ c * τ) = 0 := by
  ext τ; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦ c * s) = fun _ ↦ c from funext fun s ↦ by simp, deriv_const]; rfl

private lemma caputoTimeDeriv_three_fourths_mul (c t : ℝ) :
    caputoTimeDeriv (3 / 4) (fun τ ↦ c * τ) t = 0 := by
  rw [caputoTimeDeriv_of_half_lt_lt_one (by norm_num) (by norm_num),
    MeasureTheory.caputoDerivOrder_def, iteratedDeriv_two_mul_const,
    MeasureTheory.riemannLiouvilleIntegral_zero]

private lemma caputoTimeRegular_three_fourths_mul (c t : ℝ) :
    CaputoTimeRegular (3 / 4) (fun τ ↦ c * τ) t := by
  rw [CaputoTimeRegular, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left (by norm_num)]
  refine ⟨fun τ ↦ ((hasDerivAt_id τ).const_mul c).differentiableAt,
    fun τ ↦ by rw [show deriv (fun s : ℝ ↦ c * s) = fun _ ↦ c from funext fun s ↦ by simp]; exact
      differentiableAt_const c,
    by rw [iteratedDeriv_two_mul_const]; exact MeasureTheory.riemannLiouvilleIntegrable_zero _ 0 t⟩

private def hetPhi0 (ξ : ℝ) : ℝ := ξ ^ 2 + 4 * ξ
private def hetPhi1 (ξ : ℝ) : ℝ := 5 + (3 / 2) * (ξ - 1) + (1 / 4) * (ξ - 1) ^ 2
private def hetPhi2 (ξ : ℝ) : ℝ := 27 / 4 + (8 / 9) * (ξ - 2) + (1 / 9) * (ξ - 2) ^ 2
private def hetPhi (ξ : ℝ) : ℝ :=
  if ξ < 1 then hetPhi0 ξ else if ξ < 2 then hetPhi1 ξ else hetPhi2 ξ
private def hetU (ξ t : ℝ) : ℝ := hetPhi ξ * t
private def hetUk : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun ξ t ↦ (hetPhi0 ξ - 36 * ξ) * t,
    fun ξ t ↦ (hetPhi1 ξ - (9 * ξ - 8)) * t,
    fun ξ t ↦ (hetPhi2 ξ - (4 * ξ - 12)) * t]

private lemma hetPhi0_d (ξ : ℝ) : HasDerivAt hetPhi0 (2 * ξ + 4) ξ :=
  ((hasDerivAt_pow 2 ξ).add ((hasDerivAt_id ξ).const_mul 4)).congr_deriv (by ring)

private lemma hetPhi1_d (ξ : ℝ) : HasDerivAt hetPhi1 (3 / 2 + (1 / 2) * (ξ - 1)) ξ :=
  (((hasDerivAt_const ξ (5 : ℝ)).add (((hasDerivAt_id ξ).sub_const 1).const_mul (3 / 2))).add
    ((((hasDerivAt_id ξ).sub_const 1).pow 2).const_mul (1 / 4))).congr_deriv
      (by simp only [id_eq]; ring)

private lemma hetPhi2_d (ξ : ℝ) : HasDerivAt hetPhi2 (8 / 9 + (2 / 9) * (ξ - 2)) ξ :=
  (((hasDerivAt_const ξ (27 / 4 : ℝ)).add (((hasDerivAt_id ξ).sub_const 2).const_mul (8 / 9))).add
    ((((hasDerivAt_id ξ).sub_const 2).pow 2).const_mul (1 / 9))).congr_deriv
      (by simp only [id_eq]; ring)

private lemma hetPhi_Icc0 {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) : hetPhi ξ = hetPhi0 ξ := by
  by_cases h1 : ξ < 1; · simp [hetPhi, h1]
  · obtain rfl : ξ = 1 := le_antisymm hξ.2 (not_lt.mp h1)
    dsimp [hetPhi, hetPhi0, hetPhi1]; norm_num

private lemma hetPhi_Icc1 {ξ : ℝ} (hξ : ξ ∈ Icc (1 : ℝ) 2) : hetPhi ξ = hetPhi1 ξ := by
  have h1 : ¬(ξ < 1) := not_lt.mpr hξ.1
  by_cases h2 : ξ < 2; · simp [hetPhi, h1, h2]
  · obtain rfl : ξ = 2 := le_antisymm hξ.2 (not_lt.mp h2)
    dsimp [hetPhi, hetPhi1, hetPhi2]; norm_num

private lemma hetPhi_Icc2 {ξ : ℝ} (hξ : ξ ∈ Icc (2 : ℝ) 3) : hetPhi ξ = hetPhi2 ξ := by
  simp [hetPhi, show ¬(ξ < 1) by linarith [hξ.1], not_lt.mpr hξ.1]

private lemma hetU_hd0 {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivWithinAt (fun w ↦ hetU w t) ((2 * z + 4) * t) (Icc 0 1) z :=
  (((hetPhi0_d z).mul_const t).hasDerivWithinAt).congr
    (fun _ hw ↦ by dsimp [hetU]; rw [hetPhi_Icc0 hw]) (by dsimp [hetU]; rw [hetPhi_Icc0 hz])

private lemma hetU_hd1 {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) (t : ℝ) :
    HasDerivWithinAt (fun w ↦ hetU w t) ((3 / 2 + (1 / 2) * (z - 1)) * t) (Icc 1 2) z :=
  (((hetPhi1_d z).mul_const t).hasDerivWithinAt).congr
    (fun _ hw ↦ by dsimp [hetU]; rw [hetPhi_Icc1 hw]) (by dsimp [hetU]; rw [hetPhi_Icc1 hz])

private lemma hetU_hd2 {z : ℝ} (hz : z ∈ Icc (2 : ℝ) 3) (t : ℝ) :
    HasDerivWithinAt (fun w ↦ hetU w t) ((8 / 9 + (2 / 9) * (z - 2)) * t) (Icc 2 3) z :=
  (((hetPhi2_d z).mul_const t).hasDerivWithinAt).congr
    (fun _ hw ↦ by dsimp [hetU]; rw [hetPhi_Icc2 hw]) (by dsimp [hetU]; rw [hetPhi_Icc2 hz])

private lemma hetUk_d0 (z t : ℝ) : HasDerivAt (fun w ↦ hetUk 0 w t) ((2 * z - 32) * t) z :=
  (((hetPhi0_d z).sub ((hasDerivAt_id z).const_mul 36)).mul_const t).congr_deriv (by ring)

private lemma hetUk_d1 (z t : ℝ) :
    HasDerivAt (fun w ↦ hetUk 1 w t) ((3 / 2 + (1 / 2) * (z - 1) - 9) * t) z :=
  (((hetPhi1_d z).sub (((hasDerivAt_id z).const_mul 9).sub_const 8)).mul_const t).congr_deriv
    (by ring)

private lemma hetUk_d2 (z t : ℝ) :
    HasDerivAt (fun w ↦ hetUk 2 w t) ((8 / 9 + (2 / 9) * (z - 2) - 4) * t) z :=
  (((hetPhi2_d z).sub (((hasDerivAt_id z).const_mul 4).sub_const 12)).mul_const t).congr_deriv
    (by ring)

private lemma hetU_flux_loc (i : Fin 3) {ξ t : ℝ}
    (hξ : ξ ∈ Ioo ((![0, 1, 2, 3] : Fin 4 → ℝ) i.castSucc)
      ((![0, 1, 2, 3] : Fin 4 → ℝ) i.succ)) :
    (fun z ↦ (![fun _ _ ↦ 1, fun _ _ ↦ 4, fun _ _ ↦ 9] : Fin 3 → ℝ → ℝ → ℝ) i z t *
      deriv (fun w ↦ hetU w t) z) =ᶠ[𝓝 ξ] fun z ↦ (2 * z + 4) * t := by
  fin_cases i
  · filter_upwards [Ioo_mem_nhds (by simpa using hξ : ξ ∈ Ioo (0 : ℝ) 1).1
      (by simpa using hξ : ξ ∈ Ioo (0 : ℝ) 1).2] with z hz
    rw [(hetU_hd0 ⟨hz.1.le, hz.2.le⟩ t).hasDerivAt (Icc_mem_nhds hz.1 hz.2) |>.deriv]; dsimp; ring
  · filter_upwards [Ioo_mem_nhds (by simpa using hξ : ξ ∈ Ioo (1 : ℝ) 2).1
      (by simpa using hξ : ξ ∈ Ioo (1 : ℝ) 2).2] with z hz
    rw [(hetU_hd1 ⟨hz.1.le, hz.2.le⟩ t).hasDerivAt (Icc_mem_nhds hz.1 hz.2) |>.deriv]; dsimp; ring
  · filter_upwards [Ioo_mem_nhds (by simpa using hξ : ξ ∈ Ioo (2 : ℝ) 3).1
      (by simpa using hξ : ξ ∈ Ioo (2 : ℝ) 3).2] with z hz
    rw [(hetU_hd2 ⟨hz.1.le, hz.2.le⟩ t).hasDerivAt (Icc_mem_nhds hz.1 hz.2) |>.deriv]; dsimp; ring

private lemma hetUk_flux_fn (i : Fin 3) (t : ℝ) :
    (fun z ↦ (![fun _ _ ↦ 1, fun _ _ ↦ 4, fun _ _ ↦ 9] : Fin 3 → ℝ → ℝ → ℝ) i z t *
      deriv (fun w ↦ hetUk i w t) z) = fun z ↦ (2 * z + -32) * t := by
  ext z; fin_cases i
  · change 1 * deriv (fun w ↦ hetUk 0 w t) z = _; rw [(hetUk_d0 z t).deriv]; ring
  · change 4 * deriv (fun w ↦ hetUk 1 w t) z = _; rw [(hetUk_d1 z t).deriv]; ring
  · change 9 * deriv (fun w ↦ hetUk 2 w t) z = _; rw [(hetUk_d2 z t).deriv]; ring

private lemma het_lin_d (a b t ξ : ℝ) : HasDerivAt (fun z : ℝ ↦ (a * z + b) * t) (a * t) ξ :=
  ((((hasDerivAt_id ξ).const_mul a).add_const b).mul_const t).congr_deriv (by ring)

/-- Concrete 3-subdomain (`N = 3`) heterogeneous non-vacuity witness on `x = ![0, 1, 2, 3]` with
jump-discontinuous diffusivities `κ = ![1, 4, 9]`, optimal relaxation `θ = ![1 / 3, 3 / 5]`,
`ν = 3 / 4`, curved kinked global solution `u(ξ, t) = φ(ξ) * t` (`f = -2 * t`) having nonzero
continuous fluxes `6t` at `x = 1` and `8t` at `x = 2`, and nontrivial error `(e, w, w_next)`
satisfying `IsCaputoTransmissionSolution1D`, `IsDNWRIterate1D`, and all hypotheses of
`isDNWRIterate1D_error_of_solution`. -/
theorem dnwrIterate1D_heterogeneous_error_witness :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let κ : Fin 3 → ℝ → ℝ → ℝ := ![fun _ _ ↦ 1, fun _ _ ↦ 4, fun _ _ ↦ 9]
    let κ_glob : ℝ → ℝ → ℝ := fun ξ _ ↦ if ξ < 1 then 1 else if ξ < 2 then 4 else 9
    let θ : Fin 2 → ℝ := ![1 / 3, 3 / 5]
    let f : ℝ → ℝ → ℝ := fun _ t ↦ -2 * t
    ∃ (g₀ g₁ u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ψ ψ_next : Fin 2 → ℝ → ℝ) (u_k : Fin 3 → ℝ → ℝ → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1,
        1 * derivWithin (fun z ↦ u z t) (Icc 0 1) 1 = 6 * t ∧
        4 * derivWithin (fun z ↦ u z t) (Icc 1 2) 1 = 6 * t ∧
        derivWithin (fun z ↦ u z t) (Icc 0 1) 1 ≠ derivWithin (fun z ↦ u z t) (Icc 1 2) 1 ∧
        4 * derivWithin (fun z ↦ u z t) (Icc 1 2) 2 = 8 * t ∧
        9 * derivWithin (fun z ↦ u z t) (Icc 2 3) 2 = 8 * t ∧
        derivWithin (fun z ↦ u z t) (Icc 1 2) 2 ≠ derivWithin (fun z ↦ u z t) (Icc 2 3) 2) ∧
      (u (x 1) (1 / 2) - ψ 0 (1 / 2) ≠ 0 ∧ u (x 1) (1 / 2) - ψ_next 0 (1 / 2) ≠ 0 ∧
        u (x 2) (1 / 2) - ψ 1 (1 / 2) ≠ 0 ∧ u (x 2) (1 / 2) - ψ_next 1 (1 / 2) ≠ 0 ∧
        u (1 / 2) (1 / 2) - u_k 0 (1 / 2) (1 / 2) ≠ 0) ∧
      IsCaputoTransmissionSolution1D (by decide : 0 < 3) (3 / 4) 1 x κ f g₀ g₁ u₀ u ∧
      IsDNWRIterate1D (by decide : 0 < 3) (3 / 4) 1 θ x κ f g₀ g₁ u₀ ψ ψ_next u_k ∧
      (∀ (i : Fin 3) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) → ∀ t ∈ Ioo (0 : ℝ) 1,
        caputoTimeDeriv (3 / 4) (fun τ ↦ u ξ τ) t =
          deriv (fun z ↦ κ_glob z t * deriv (fun w ↦ u w t) z) ξ + f ξ t ∧
        κ i ξ t = κ_glob ξ t) ∧
      IsDNWRIterate1D (by decide : 0 < 3) (3 / 4) 1 θ x κ 0 0 0 0
        (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ j t)
        (fun j t ↦ u (x ⟨j.1 + 1, by omega⟩) t - ψ_next j t)
        (fun i ξ t ↦ u ξ t - u_k i ξ t) := by
  dsimp only
  let x : Fin 4 → ℝ := ![0, 1, 2, 3]
  let κ : Fin 3 → ℝ → ℝ → ℝ := ![fun _ _ ↦ 1, fun _ _ ↦ 4, fun _ _ ↦ 9]
  let κ_glob : ℝ → ℝ → ℝ := fun ξ _ ↦ if ξ < 1 then 1 else if ξ < 2 then 4 else 9
  let θ : Fin 2 → ℝ := ![1 / 3, 3 / 5]; let f : ℝ → ℝ → ℝ := fun _ t ↦ -2 * t
  let g₀ : ℝ → ℝ := 0; let g₁ : ℝ → ℝ := fun t ↦ (31 / 4) * t; let u₀ : ℝ → ℝ := 0
  let ψ : Fin 2 → ℝ → ℝ := ![fun t ↦ 4 * t, fun t ↦ -(13 / 4) * t]
  let ψ_next : Fin 2 → ℝ → ℝ := ![fun t ↦ -(23 / 3) * t, fun t ↦ (103 / 20) * t]
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx1 : x 1 = 1 := by norm_num [x]
  have hx2 : x 2 = 2 := by norm_num [x]
  have hx3 : x ⟨3, Nat.lt_succ_self 3⟩ = 3 := by norm_num [x]
  have hx_mono : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp [x]; norm_num)
  have hκ_eq : ∀ (i : Fin 3) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo (0 : ℝ) 1, κ i ξ t = κ_glob ξ t := fun i ξ hξ t _ ↦ by
    fin_cases i
    · dsimp [κ, κ_glob]; rw [ite_eq_left (by simpa [x] using hξ : ξ ∈ Ioo (0 : ℝ) 1).2]
    · have h12 : ξ ∈ Ioo (1 : ℝ) 2 := by simpa [x] using hξ
      dsimp [κ, κ_glob]; rw [ite_eq_right (not_lt.mpr h12.1.le), ite_eq_left h12.2]
    · have h23 : ξ ∈ Ioo (2 : ℝ) 3 := by simpa [x] using hξ
      dsimp [κ, κ_glob]
      rw [ite_eq_right (by linarith [h23.1] : ¬ξ < 1), ite_eq_right (not_lt.mpr h23.1.le)]
  have hu_pde : ∀ (i : Fin 3) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) → ∀ t ∈ Ioo (0 : ℝ) 1,
      caputoTimeDeriv (3 / 4) (fun τ ↦ hetU ξ τ) t =
        deriv (fun z ↦ κ_glob z t * deriv (fun w ↦ hetU w t) z) ξ + f ξ t := fun i ξ hξ t ht ↦ by
    have hloc : (fun z ↦ κ_glob z t * deriv (fun w ↦ hetU w t) z) =ᶠ[𝓝 ξ]
        fun z ↦ (2 * z + 4) * t := by
      filter_upwards [eventually_nhds_iff.mpr ⟨_, fun z hz ↦ hκ_eq i z hz t ht, isOpen_Ioo, hξ⟩,
        hetU_flux_loc i hξ] with z h1 h2; rw [← h1]; exact h2
    change caputoTimeDeriv (3 / 4) (fun τ ↦ hetPhi ξ * τ) t = _
    rw [caputoTimeDeriv_three_fourths_mul, hloc.deriv_eq, (het_lin_d 2 4 t ξ).deriv]; dsimp [f]
    ring
  have hu_bc : ∀ t ∈ Ioo (0 : ℝ) 1,
      hetU (x 0) t = g₀ t ∧ hetU (x ⟨3, Nat.lt_succ_self 3⟩) t = g₁ t := fun t _ ↦
    ⟨by simp [hetU, hx0, hetPhi, hetPhi0, g₀],
      by rw [hx3]; dsimp [hetU, hetPhi, hetPhi2, g₁]; norm_num⟩
  have hu_init : ∀ ξ ∈ Ioo (x 0) (x ⟨3, Nat.lt_succ_self 3⟩), hetU ξ 0 = u₀ ξ := fun _ _ ↦ by
    simp [hetU, u₀]
  have hu_flux : ∀ (j : Fin (3 - 1)) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      κ ⟨j.1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ hetU z t)
          (Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) =
      κ ⟨j.1 + 1, by omega⟩ (x ⟨j.1 + 1, by omega⟩) t * derivWithin (fun z ↦ hetU z t)
          (Icc (x ⟨j.1 + 1, by omega⟩) (x ⟨j.1 + 2, by omega⟩)) (x ⟨j.1 + 1, by omega⟩) := by
    intro j t _; fin_cases j
    · change 1 * derivWithin (fun z ↦ hetU z t) (Icc 0 1) 1 =
        4 * derivWithin (fun z ↦ hetU z t) (Icc 1 2) 1
      rw [(hetU_hd0 ⟨zero_le_one, le_rfl⟩ t).derivWithin (uniqueDiffOn_Icc zero_lt_one 1
          ⟨zero_le_one, le_rfl⟩), (hetU_hd1 ⟨le_rfl, one_le_two⟩ t).derivWithin
          (uniqueDiffOn_Icc one_lt_two 1 ⟨le_rfl, one_le_two⟩)]; ring
    · change 4 * derivWithin (fun z ↦ hetU z t) (Icc 1 2) 2 =
        9 * derivWithin (fun z ↦ hetU z t) (Icc 2 3) 2
      rw [(hetU_hd1 ⟨one_le_two, le_rfl⟩ t).derivWithin (uniqueDiffOn_Icc one_lt_two 2
          ⟨one_le_two, le_rfl⟩), (hetU_hd2 ⟨le_rfl, by norm_num⟩ t).derivWithin
          (uniqueDiffOn_Icc (by norm_num) 2 ⟨le_rfl, by norm_num⟩)]; ring
  have hiter : IsDNWRIterate1D (by decide : 0 < 3) (3 / 4) 1 θ x κ f g₀ g₁ u₀
      ψ ψ_next hetUk := by
    refine ⟨fun i ξ _ t _ ↦ ?_, fun i ξ _ ↦ ?_, fun t _ ↦ ?_, fun i t _ ↦ ?_, fun j t _ ↦ ?_⟩
    · have hcap : caputoTimeDeriv (3 / 4) (fun τ ↦ hetUk i ξ τ) t = 0 := by
        fin_cases i <;> exact caputoTimeDeriv_three_fourths_mul _ t
      rw [hcap, hetUk_flux_fn i t, (het_lin_d 2 (-32) t ξ).deriv]; dsimp [f]; ring
    · fin_cases i <;> simp [hetUk, u₀]
    · exact ⟨by simp [hetUk, hx0, hetPhi0, g₀], by rw [hx3]; dsimp [hetUk, hetPhi2, g₁]; norm_num⟩
    · fin_cases i
      · refine ⟨fun _ ↦ ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ ?_⟩,
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        change 1 * derivWithin (fun w ↦ hetUk 0 w t) (Icc 0 1) 1 =
          4 * derivWithin (fun w ↦ hetUk 1 w t) (Icc 1 2) 1
        rw [(hetUk_d0 1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1
            ⟨zero_le_one, le_rfl⟩), (hetUk_d1 1 t).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc one_lt_two 1 ⟨le_rfl, one_le_two⟩)]; ring
      · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩,
          fun h ↦ absurd h (by decide)⟩
        · change hetUk 1 (x 1) t = ψ 0 t; rw [hx1]; dsimp [hetUk, hetPhi1, ψ]; norm_num
        · change hetUk 1 (x 2) t = ψ 1 t; rw [hx2]; dsimp [hetUk, hetPhi1, ψ]; norm_num
      · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨fun _ ↦ ?_, fun h1 ↦ absurd h1 (by decide)⟩⟩
        change 9 * derivWithin (fun w ↦ hetUk 2 w t) (Icc 2 3) 2 =
          4 * derivWithin (fun w ↦ hetUk 1 w t) (Icc 1 2) 2
        rw [(hetUk_d2 2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) 2
            ⟨le_rfl, by norm_num⟩), (hetUk_d1 2 t).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc one_lt_two 2 ⟨one_le_two, le_rfl⟩)]; ring
    · fin_cases j <;> · dsimp [ψ_next, ψ, hetUk, θ, x, hetPhi0, hetPhi2]; norm_num; ring
  have hu_time : ∀ (i : Fin 3) (ξ : ℝ), ξ ∈ Ioo (x i.castSucc) (x i.succ) →
      ∀ t ∈ Ioo (0 : ℝ) 1, CaputoTimeRegular (3 / 4) (fun τ ↦ hetU ξ τ) t ∧
        CaputoTimeRegular (3 / 4) (fun τ ↦ hetUk i ξ τ) t := fun i ξ _ t _ ↦
    ⟨caputoTimeRegular_three_fourths_mul _ t, by
      fin_cases i <;> exact caputoTimeRegular_three_fourths_mul _ t⟩
  have hu_space : ∀ (i : Fin 3) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      (∀ z ∈ Icc (x i.castSucc) (x i.succ),
        DifferentiableWithinAt ℝ (fun w ↦ hetU w t) (Icc (x i.castSucc) (x i.succ)) z ∧
        DifferentiableWithinAt ℝ (fun w ↦ hetUk i w t) (Icc (x i.castSucc) (x i.succ)) z) ∧
      ∀ ξ ∈ Ioo (x i.castSucc) (x i.succ),
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ hetU w t) z) ξ ∧
        DifferentiableAt ℝ (fun z ↦ κ i z t * deriv (fun w ↦ hetUk i w t) z) ξ := fun i t _ ↦ by
    refine ⟨fun z hz ↦ ?_, fun ξ hξ ↦ ⟨?_, ?_⟩⟩
    · fin_cases i
      · exact ⟨(hetU_hd0 hz t).differentiableWithinAt,
          (hetUk_d0 z t).differentiableAt.differentiableWithinAt⟩
      · exact ⟨(hetU_hd1 hz t).differentiableWithinAt,
          (hetUk_d1 z t).differentiableAt.differentiableWithinAt⟩
      · exact ⟨(hetU_hd2 hz t).differentiableWithinAt,
          (hetUk_d2 z t).differentiableAt.differentiableWithinAt⟩
    · exact (het_lin_d 2 4 t ξ).differentiableAt.congr_of_eventuallyEq (hetU_flux_loc i hξ)
    · rw [hetUk_flux_fn i t]; exact (het_lin_d 2 (-32) t ξ).differentiableAt
  have hu1 : hetU ((![0, 1, 2, 3] : Fin 4 → ℝ) 1) (1 / 2) = 5 / 2 := by
    rw [show (![0, 1, 2, 3] : Fin 4 → ℝ) 1 = 1 from by norm_num,
      show hetU 1 (1 / 2) = hetPhi 1 * (1 / 2) from rfl, hetPhi_Icc0 ⟨zero_le_one, le_rfl⟩]
    dsimp [hetPhi0]; norm_num
  have hu2 : hetU ((![0, 1, 2, 3] : Fin 4 → ℝ) 2) (1 / 2) = 27 / 8 := by
    rw [show (![0, 1, 2, 3] : Fin 4 → ℝ) 2 = 2 from by norm_num,
      show hetU 2 (1 / 2) = hetPhi 2 * (1 / 2) from rfl, hetPhi_Icc1 ⟨one_le_two, le_rfl⟩]
    dsimp [hetPhi1]; norm_num
  refine ⟨g₀, g₁, u₀, hetU, ψ, ψ_next, hetUk, fun t ht ↦ ?_,
    ⟨by rw [hu1]; dsimp [ψ]; norm_num, by rw [hu1]; dsimp [ψ_next]; norm_num,
      by rw [hu2]; dsimp [ψ]; norm_num, by rw [hu2]; dsimp [ψ_next]; norm_num,
      by dsimp [hetUk]; rw [show hetU (1 / 2) (1 / 2) = hetPhi (1 / 2) * (1 / 2) from rfl,
        hetPhi_Icc0 ⟨by norm_num, by norm_num⟩]; dsimp [hetPhi0]; norm_num⟩,
    isCaputoTransmissionSolution1D_of_piecewise (by decide : 0 < 3) hx_mono hu_pde hu_bc hu_init
      hκ_eq hu_flux (fun i t ht z hz ↦ ((hu_space i t ht).1 z hz).1),
    hiter, fun i ξ hξ t ht ↦ ⟨hu_pde i ξ hξ t ht, hκ_eq i ξ hξ t ht⟩,
    isDNWRIterate1D_error_of_solution (by decide : 0 < 3) hx_mono hu_pde hu_bc hu_init hiter hκ_eq
      hu_flux hu_time hu_space⟩
  have ht0 : t ≠ 0 := ht.1.ne'
  have d0 := (hetU_hd0 ⟨zero_le_one, le_rfl⟩ t).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have d1L := (hetU_hd1 ⟨le_rfl, one_le_two⟩ t).derivWithin
    (uniqueDiffOn_Icc one_lt_two 1 ⟨le_rfl, one_le_two⟩)
  have d1R := (hetU_hd1 ⟨one_le_two, le_rfl⟩ t).derivWithin
    (uniqueDiffOn_Icc one_lt_two 2 ⟨one_le_two, le_rfl⟩)
  have d2 := (hetU_hd2 ⟨le_rfl, by norm_num⟩ t).derivWithin
    (uniqueDiffOn_Icc (by norm_num) 2 ⟨le_rfl, by norm_num⟩)
  exact ⟨by rw [d0]; ring, by rw [d1L]; ring, fun h ↦ ht0 (by rw [d0, d1L] at h; linarith),
    by rw [d1R]; ring, by rw [d2]; ring, fun h ↦ ht0 (by rw [d1R, d2] at h; linarith)⟩

end Papers.arxiv_2301_12909

end
