module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03452.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Local Singularity Analysis, Euler Linearization, and Painlevé Expansion

Local complex-plane analysis of `u_t = u_{zz} + u^2` around `z = i * σ(t)` (`ζ = z - i * σ(t)`).

## Main declarations
* `Papers.arxiv_2308_03452.IsMovingFrameNLHSolOn`, `isMovingFrameNLHSolOn_iff_isComplexNLHSolOn`:
  moving-frame NLH `v_t - i * σ'(t) * v_ζ = v_{ζζ} + v^2` and equivalence with `IsComplexNLHSolOn`.
* `Papers.arxiv_2308_03452.eulerLinearization_ode_iff_general_sol`,
  `eulerLinearization_coeffs_unique`: `V'' - (12 / ζ^2) * V = 0` solution `A * ζ^(-3) + B * ζ^4`.
* `Papers.arxiv_2308_03452.painleveA`..`painleveD`, `painleveExpansionTrunc`,
  `painleveExpansionTrunc_pde_residual`, `painleveExpansionTrunc_pde_residual_isBigO`: Painlevé
  expansion with residual `O(ζ^3 * (log ζ)^2)` on `slitPlane`.
* `Papers.arxiv_2308_03452.painleveCTex`, `painleveDTex`, `painleveExpansionTex`,
  `erratum1_eq_expansion_tex_nonzero_residual`: `O(ζ)`/`O(ζ^2)` discrepancy from `σ''` typos.

## Source correspondence & errata
Corresponds to `main_Nonlinearity.tex` (`arXiv:2308.03452`),
Section 3 (`sec:local`, lines 482–555: `eq:local`, Euler linearization, `eq:expansion`).
* **Erratum 1 (`eq:expansion`, lines 551, 553)**: `c(t)` prints `+(i/60) * σ''` instead of
  `+(i/60) * σ'''` and `d(t)` prints `+(16/875) * σ' * σ''` instead of `+(16/875) * σ' * σ'''`,
  leaving a `(i/10) * (σ'' - σ''') * ζ` residual (at `t = 0` for `σ(t) = t + t^3 / 6`, `B = 0`,
  `res / ζ → -i / 10` in `slitPlane`). Replacing both with `σ'''` yields `O(ζ^3 * (log ζ)^2)`.
-/

@[expose] public section

noncomputable section

open Real Complex Set Filter
open scoped Topology

namespace Papers.arxiv_2308_03452

/-! ### 1. Moving-Frame NLH Equation -/

/-- A moving-frame complexified NLH solution `v ζ t` satisfying
`v_t - I * σ'(t) * v_ζ = v_{ζζ} + v^2` on `Ω × S ⊆ ℂ × ℝ`. -/
def IsMovingFrameNLHSolOn (v : ℂ → ℝ → ℂ) (σ : ℝ → ℝ) (Ω : Set ℂ) (S : Set ℝ) : Prop :=
  ∀ ζ ∈ Ω, ∀ t ∈ S,
    DifferentiableAt ℂ (fun w ↦ v w t) ζ ∧
    DifferentiableAt ℂ (fun w ↦ deriv (fun η ↦ v η t) w) ζ ∧
    DifferentiableAt ℝ (v ζ) t ∧
    deriv (v ζ) t - I * ((deriv σ t : ℝ) : ℂ) * deriv (fun η ↦ v η t) ζ =
      deriv (deriv (fun η ↦ v η t)) ζ + (v ζ t) ^ 2

/-- Definitional unfolding of `IsMovingFrameNLHSolOn`. -/
theorem isMovingFrameNLHSolOn_def (v : ℂ → ℝ → ℂ) (σ : ℝ → ℝ) (Ω : Set ℂ) (S : Set ℝ) :
    IsMovingFrameNLHSolOn v σ Ω S ↔ ∀ ζ ∈ Ω, ∀ t ∈ S,
      DifferentiableAt ℂ (fun w ↦ v w t) ζ ∧
      DifferentiableAt ℂ (fun w ↦ deriv (fun η ↦ v η t) w) ζ ∧ DifferentiableAt ℝ (v ζ) t ∧
      deriv (v ζ) t - I * ((deriv σ t : ℝ) : ℂ) * deriv (fun η ↦ v η t) ζ =
        deriv (deriv (fun η ↦ v η t)) ζ + (v ζ t) ^ 2 := Iff.rfl

private lemma differentiableAt_const_add_iff (f : ℂ → ℂ) (c ζ : ℂ) :
    DifferentiableAt ℂ (fun w ↦ f (c + w)) ζ ↔ DifferentiableAt ℂ f (c + ζ) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    (hf.hasDerivAt.comp ζ ((hasDerivAt_id' ζ).const_add c)).differentiableAt⟩
  have hc := hf.hasDerivAt.comp_of_eq (c + ζ) ((hasDerivAt_id' _).sub_const c) (by ring)
  exact (hc.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [add_sub_cancel])).differentiableAt

private lemma deriv_const_add_eq (f : ℂ → ℂ) (c ζ : ℂ) :
    deriv (fun w ↦ f (c + w)) ζ = deriv f (c + ζ) := by
  by_cases h : DifferentiableAt ℂ f (c + ζ)
  · simpa [Function.comp_def, mul_one] using
      (h.hasDerivAt.comp ζ ((hasDerivAt_id' ζ).const_add c)).deriv
  · have h' : ¬ DifferentiableAt ℂ (fun w ↦ f (c + w)) ζ :=
      fun hd ↦ h ((differentiableAt_const_add_iff f c ζ).mp hd)
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h']

/-- First spatial derivative invariance under the moving-frame shift `z = I * σ t + ζ`. -/
theorem deriv_movingFrame_eq (u : ℂ → ℝ → ℂ) (σ : ℝ → ℝ) (t : ℝ) (ζ : ℂ) :
    deriv (fun η ↦ u (I * (σ t : ℂ) + η) t) ζ = deriv (fun w ↦ u w t) (I * (σ t : ℂ) + ζ) :=
  deriv_const_add_eq (fun w ↦ u w t) (I * (σ t : ℂ)) ζ

/-- Second spatial derivative invariance under the moving-frame shift `z = I * σ t + ζ`. -/
theorem deriv_deriv_movingFrame_eq (u : ℂ → ℝ → ℂ) (σ : ℝ → ℝ) (t : ℝ) (ζ : ℂ) :
    deriv (deriv (fun η ↦ u (I * (σ t : ℂ) + η) t)) ζ =
      deriv (deriv (fun w ↦ u w t)) (I * (σ t : ℂ) + ζ) := by
  rw [show deriv (fun η ↦ u (I * (σ t : ℂ) + η) t) =
      fun η ↦ deriv (fun w ↦ u w t) (I * (σ t : ℂ) + η) from
    funext fun η ↦ deriv_movingFrame_eq u σ t η]
  exact deriv_const_add_eq (deriv (fun w ↦ u w t)) (I * (σ t : ℂ)) ζ

private lemma hasDerivAt_time_movingFrame {u : ℂ → ℝ → ℂ} {σ : ℝ → ℝ} {t : ℝ} {ζ : ℂ}
    (hσ : DifferentiableAt ℝ σ t)
    (hjoint : DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ u p.2 p.1) (t, I * (σ t : ℂ) + ζ))
    (hd_space : DifferentiableAt ℂ (fun w ↦ u w t) (I * (σ t : ℂ) + ζ)) :
    HasDerivAt (fun s ↦ u (I * (σ s : ℂ) + ζ) s)
      (deriv (u (I * (σ t : ℂ) + ζ)) t +
        I * ((deriv σ t : ℝ) : ℂ) * deriv (fun w ↦ u w t) (I * (σ t : ℂ) + ζ)) t := by
  set F : ℝ × ℂ → ℂ := fun p ↦ u p.2 p.1
  set z : ℂ := I * (σ t : ℂ) + ζ
  set L : ℝ × ℂ →L[ℝ] ℂ := fderiv ℝ F (t, z)
  have hF : HasFDerivAt F L (t, z) := hjoint.hasFDerivAt
  have hFt : HasDerivAt (u z) (L (1, 0)) t := by
    simpa [F, Function.comp_def] using
      hF.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  have hdir : ∀ ξ : ℂ, L (0, ξ) = ξ * deriv (fun w ↦ u w t) z := fun ξ ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ z + s • ξ) ξ 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const ξ)
    have hL := hF.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk hc) (by simp)
    have hC : HasDerivAt (fun s : ℝ ↦ u (z + s • ξ) t) (ξ * deriv (fun w ↦ u w t) z) 0 := by
      simpa [Function.comp_def, smul_eq_mul] using hd_space.hasDerivAt.scomp_of_eq 0 hc (by simp)
    exact hL.unique hC
  have hcomp := hF.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk ((hσ.hasDerivAt.ofReal_comp.const_mul I).add_const ζ))
  have hLsplit : L (1, I * ((deriv σ t : ℝ) : ℂ)) =
      L (1, 0) + L (0, I * ((deriv σ t : ℝ) : ℂ)) := by rw [← map_add]; congr 1; ext <;> simp
  rw [hLsplit, ← hFt.deriv, hdir (I * ((deriv σ t : ℝ) : ℂ))] at hcomp
  exact hcomp

/-- Equivalence between the moving-frame NLH `v_t - i * σ'(t) * v_ζ = v_{ζζ} + v^2` for
`v(ζ, t) = u(i * σ(t) + ζ, t)` and the complexified NLH `u_t = u_{zz} + u^2` on the shifted
spatial slices `(i * σ(t) + ·) '' Ω`. -/
theorem isMovingFrameNLHSolOn_iff_isComplexNLHSolOn
    {u : ℂ → ℝ → ℂ} {σ : ℝ → ℝ} {Ω : Set ℂ} {S : Set ℝ}
    (hσ : ∀ t ∈ S, DifferentiableAt ℝ σ t)
    (hjoint : ∀ ζ ∈ Ω, ∀ t ∈ S,
      DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ u p.2 p.1) (t, I * (σ t : ℂ) + ζ)) :
    IsMovingFrameNLHSolOn (fun ζ t ↦ u (I * (σ t : ℂ) + ζ) t) σ Ω S ↔
      ∀ t ∈ S, IsComplexNLHSolOn u ((fun ζ ↦ I * (σ t : ℂ) + ζ) '' Ω) {t} := by
  rw [isMovingFrameNLHSolOn_def]; simp only [isComplexNLHSolOn_def, mem_image, mem_singleton_iff]
  have hfun : ∀ t : ℝ, deriv (fun η ↦ u (I * (σ t : ℂ) + η) t) =
      fun η ↦ deriv (fun w ↦ u w t) (I * (σ t : ℂ) + η) :=
    fun t ↦ funext fun η ↦ deriv_movingFrame_eq u σ t η
  constructor
  · rintro hv t ht _ ⟨ζ, hζ, rfl⟩ s hs; subst s
    obtain ⟨hd1, hd2, _, hpde⟩ := hv ζ hζ t ht
    have hd1' := (differentiableAt_const_add_iff (fun w ↦ u w t) (I * (σ t : ℂ)) ζ).mp hd1
    rw [hfun t] at hd2
    have hdt' : DifferentiableAt ℝ (u (I * (σ t : ℂ) + ζ)) t := by
      simpa [Function.comp_def] using ((hjoint ζ hζ t ht).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (I * (σ t : ℂ) + ζ)))).differentiableAt
    have htm := hasDerivAt_time_movingFrame (hσ t ht) (hjoint ζ hζ t ht) hd1'
    refine ⟨hd1',
      (differentiableAt_const_add_iff (deriv (fun w ↦ u w t)) (I * (σ t : ℂ)) ζ).mp hd2,
      hdt', ?_⟩
    rw [htm.deriv, deriv_movingFrame_eq, deriv_deriv_movingFrame_eq] at hpde
    linear_combination hpde
  · intro hu ζ hζ t ht
    obtain ⟨hd1', hd2', _, hpde⟩ := hu t ht _ ⟨ζ, hζ, rfl⟩ t rfl
    have htm := hasDerivAt_time_movingFrame (hσ t ht) (hjoint ζ hζ t ht) hd1'
    refine ⟨(differentiableAt_const_add_iff (fun w ↦ u w t) (I * (σ t : ℂ)) ζ).mpr hd1',
      by rw [hfun t]; exact (differentiableAt_const_add_iff (deriv (fun w ↦ u w t))
        (I * (σ t : ℂ)) ζ).mpr hd2',
      htm.differentiableAt, ?_⟩
    rw [htm.deriv, deriv_movingFrame_eq, deriv_deriv_movingFrame_eq]; linear_combination hpde

/-- Corollary of `isMovingFrameNLHSolOn_iff_isComplexNLHSolOn` when `u` solves the complex NLH on
a fixed domain `Ω₀` containing the moving shifted slices. -/
theorem isMovingFrameNLHSolOn_of_isComplexNLHSolOn
    {u : ℂ → ℝ → ℂ} {σ : ℝ → ℝ} {Ω Ω₀ : Set ℂ} {S : Set ℝ}
    (hσ : ∀ t ∈ S, DifferentiableAt ℝ σ t)
    (hjoint : ∀ ζ ∈ Ω, ∀ t ∈ S,
      DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ u p.2 p.1) (t, I * (σ t : ℂ) + ζ))
    (hsub : ∀ ζ ∈ Ω, ∀ t ∈ S, I * (σ t : ℂ) + ζ ∈ Ω₀) (hu : IsComplexNLHSolOn u Ω₀ S) :
    IsMovingFrameNLHSolOn (fun ζ t ↦ u (I * (σ t : ℂ) + ζ) t) σ Ω S := by
  refine (isMovingFrameNLHSolOn_iff_isComplexNLHSolOn hσ hjoint).mpr fun t ht _ hmem s hs ↦ ?_
  rcases hmem with ⟨ζ, hζ, rfl⟩; rw [mem_singleton_iff.mp hs]
  exact hu (I * (σ t : ℂ) + ζ) (hsub ζ hζ t ht) t ht

/-! ### 2. Euler Linearization -/

/-- General solution to the Euler linearization `V''(ζ) - (12 / ζ^2) * V(ζ) = 0` on an open
preconnected subset `U ⊆ ℂ \ {0}`: `V` satisfies the ODE on `U` iff `V(ζ) = A * ζ^(-3) + B * ζ^4`
on `U` for some constants `A, B : ℂ`. -/
theorem eulerLinearization_ode_iff_general_sol
    {U : Set ℂ} (hU : IsOpen U) (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∉ U) {V : ℂ → ℂ}
    (hV : ∀ ζ ∈ U, DifferentiableAt ℂ V ζ ∧ DifferentiableAt ℂ (deriv V) ζ) :
    (∀ ζ ∈ U, deriv (deriv V) ζ - (12 / ζ ^ 2) * V ζ = 0) ↔
      ∃ A B : ℂ, ∀ ζ ∈ U, V ζ = A * ζ ^ (-3 : ℤ) + B * ζ ^ 4 := by
  constructor
  · intro hode
    let g : ℂ → ℂ := fun ζ ↦ ζ ^ (-4 : ℤ) * (ζ * deriv V ζ + 3 * V ζ)
    have hg_deriv : ∀ ζ ∈ U, HasDerivAt g 0 ζ := fun ζ hζU ↦ by
      have hζ : ζ ≠ 0 := fun hz ↦ h0 (hz ▸ hζU)
      obtain ⟨hd1, hd2⟩ := hV ζ hζU
      have hW : HasDerivAt (fun w ↦ w * deriv V w + 3 * V w)
          (ζ * deriv (deriv V) ζ + 4 * deriv V ζ) ζ :=
        (((hasDerivAt_id' ζ).fun_mul hd2.hasDerivAt).fun_add
          (hd1.hasDerivAt.const_mul 3)).congr_deriv (by ring)
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (-4 : ℤ)) (-4 * ζ ^ (-5 : ℤ)) ζ := by
        convert hasDerivAt_zpow (-4) ζ (Or.inl hζ) using 2 <;> norm_num
      refine (hpow.fun_mul hW).congr_deriv ?_
      rw [sub_eq_zero.mp (hode ζ hζU)]; simp only [zpow_neg, zpow_ofNat]; field_simp [hζ]; ring
    obtain ⟨C₁, hC₁⟩ := hU.exists_is_const_of_deriv_eq_zero hU_conn
      (fun ζ hζU ↦ (hg_deriv ζ hζU).differentiableAt.differentiableWithinAt)
      (fun ζ hζU ↦ (hg_deriv ζ hζU).deriv)
    let B : ℂ := C₁ / 7
    let h : ℂ → ℂ := fun ζ ↦ ζ ^ 3 * (V ζ - B * ζ ^ 4)
    have hh_deriv : ∀ ζ ∈ U, HasDerivAt h 0 ζ := fun ζ hζU ↦ by
      have hζ : ζ ≠ 0 := fun hz ↦ h0 (hz ▸ hζU)
      have hsub : HasDerivAt (fun w ↦ V w - B * w ^ 4) (deriv V ζ - B * (4 * ζ ^ 3)) ζ :=
        (hV ζ hζU).1.hasDerivAt.fun_sub (((hasDerivAt_pow 4 ζ).const_mul B).congr_deriv (by ring))
      refine ((hasDerivAt_pow 3 ζ).fun_mul hsub).congr_deriv ?_
      have hW_eq : ζ * deriv V ζ + 3 * V ζ = 7 * B * ζ ^ 4 := by
        have hg_mul := congrArg (ζ ^ 4 * ·) (hC₁ ζ hζU)
        dsimp [g] at hg_mul
        rw [← mul_assoc, show ζ ^ 4 * ζ ^ (-4 : ℤ) = 1 by
          rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 4 hζ)], one_mul] at hg_mul
        dsimp [B]; linear_combination hg_mul
      norm_num; linear_combination ζ ^ 2 * hW_eq
    obtain ⟨A, hA⟩ := hU.exists_is_const_of_deriv_eq_zero hU_conn
      (fun ζ hζU ↦ (hh_deriv ζ hζU).differentiableAt.differentiableWithinAt)
      (fun ζ hζU ↦ (hh_deriv ζ hζU).deriv)
    refine ⟨A, B, fun ζ hζU ↦ ?_⟩
    have hζ : ζ ≠ 0 := fun hz ↦ h0 (hz ▸ hζU)
    have hdiv := congrArg ((ζ ^ 3)⁻¹ * ·) (hA ζ hζU)
    dsimp [h] at hdiv; rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hζ), one_mul] at hdiv
    rw [zpow_neg, zpow_ofNat]; linear_combination hdiv
  · rintro ⟨A, B, hAB⟩ ζ hζU
    have hζ : ζ ≠ 0 := fun hz ↦ h0 (hz ▸ hζU)
    let f : ℂ → ℂ := fun w ↦ A * w ^ (-3 : ℤ) + B * w ^ 4
    let f' : ℂ → ℂ := fun w ↦ A * (-3 * w ^ (-4 : ℤ)) + B * (4 * w ^ 3)
    have hf_deriv : ∀ w ∈ U, HasDerivAt f (f' w) w := fun w hwU ↦ by
      have hw : w ≠ 0 := fun hz ↦ h0 (hz ▸ hwU)
      have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (-3 : ℤ)) (-3 * w ^ (-4 : ℤ)) w := by
        convert hasDerivAt_zpow (-3) w (Or.inl hw) using 2 <;> norm_num
      exact (h1.const_mul A).fun_add
        (((hasDerivAt_pow 4 w).congr_deriv (by norm_num)).const_mul B)
    have hev_dV : deriv V =ᶠ[𝓝 ζ] f' :=
      Filter.eventually_of_mem (hU.mem_nhds hζU) fun w hwU ↦ by
        rw [Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (hU.mem_nhds hwU) fun x hx ↦ hAB x hx), (hf_deriv w hwU).deriv]
    have hf'_deriv : HasDerivAt f' (A * (12 * ζ ^ (-5 : ℤ)) + B * (12 * ζ ^ 2)) ζ := by
      have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (-4 : ℤ)) (-4 * ζ ^ (-5 : ℤ)) ζ := by
        convert hasDerivAt_zpow (-4) ζ (Or.inl hζ) using 2 <;> norm_num
      have h2 : HasDerivAt (fun x : ℂ ↦ x ^ 3) (3 * ζ ^ 2) ζ :=
        (hasDerivAt_pow 3 ζ).congr_deriv (by norm_num)
      exact (((h1.const_mul (-3 : ℂ)).const_mul A).fun_add
        ((h2.const_mul 4).const_mul B)).congr_deriv (by ring)
    rw [(hf'_deriv.congr_of_eventuallyEq hev_dV).deriv, hAB ζ hζU]
    simp only [zpow_neg, zpow_ofNat]; field_simp [hζ]; ring

/-- Uniqueness of `(A, B)` in `A * ζ^(-3) + B * ζ^4` from evaluation at any two nonzero points
with `ζ₁^7 ≠ ζ₂^7`. -/
theorem eulerLinearization_coeffs_unique_of_pow_ne {A₁ B₁ A₂ B₂ ζ₁ ζ₂ : ℂ}
    (hζ₁ : ζ₁ ≠ 0) (hζ₂ : ζ₂ ≠ 0) (hpow : ζ₁ ^ 7 ≠ ζ₂ ^ 7)
    (heq₁ : A₁ * ζ₁ ^ (-3 : ℤ) + B₁ * ζ₁ ^ 4 = A₂ * ζ₁ ^ (-3 : ℤ) + B₂ * ζ₁ ^ 4)
    (heq₂ : A₁ * ζ₂ ^ (-3 : ℤ) + B₁ * ζ₂ ^ 4 = A₂ * ζ₂ ^ (-3 : ℤ) + B₂ * ζ₂ ^ 4) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hmul : ∀ {ζ : ℂ}, ζ ≠ 0 →
      A₁ * ζ ^ (-3 : ℤ) + B₁ * ζ ^ 4 = A₂ * ζ ^ (-3 : ℤ) + B₂ * ζ ^ 4 →
      (A₁ - A₂) + (B₁ - B₂) * ζ ^ 7 = 0 := fun {ζ} hζ heq ↦ by
    have h1 := congrArg (ζ ^ 3 * ·) heq
    rw [zpow_neg, zpow_ofNat] at h1; field_simp [hζ] at h1; linear_combination h1
  have h1 := hmul hζ₁ heq₁; have h2 := hmul hζ₂ heq₂
  have hprod : (B₁ - B₂) * (ζ₁ ^ 7 - ζ₂ ^ 7) = 0 := by linear_combination h1 - h2
  have hB : B₁ = B₂ := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hpow))
  exact ⟨by linear_combination h1 - ζ₁ ^ 7 * congrArg (· - B₂) hB, hB⟩

/-- Uniqueness of `(A, B)` in `A * ζ^(-3) + B * ζ^4` on any nonempty open set `U ⊆ ℂ \ {0}`. -/
theorem eulerLinearization_coeffs_unique {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (h0 : (0 : ℂ) ∉ U) {A₁ B₁ A₂ B₂ : ℂ}
    (heq : ∀ ζ ∈ U, A₁ * ζ ^ (-3 : ℤ) + B₁ * ζ ^ 4 = A₂ * ζ ^ (-3 : ℤ) + B₂ * ζ ^ 4) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  obtain ⟨ζ₁, hζ₁U⟩ := hne
  have hζ₁ : ζ₁ ≠ 0 := fun hz ↦ h0 (hz ▸ hζ₁U)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU ζ₁ hζ₁U
  have hnorm₁ : 0 < ‖ζ₁‖ := norm_pos_iff.mpr hζ₁
  let δ : ℝ := min (1 / 2) (r / (2 * ‖ζ₁‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  let ζ₂ : ℂ := ((1 + δ : ℝ) : ℂ) * ζ₁
  have hζ₂U : ζ₂ ∈ U := hr_ball <| by
    rw [Metric.mem_ball, dist_eq_norm,
      show ζ₂ - ζ₁ = (δ : ℂ) * ζ₁ by dsimp [ζ₂]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖ζ₁‖ ≤ (r / (2 * ‖ζ₁‖)) * ‖ζ₁‖ := by gcongr; exact min_le_right _ _
      _ = r / 2 := by field_simp [hnorm₁.ne']
      _ < r := by linarith
  have hpow : ζ₁ ^ 7 ≠ ζ₂ ^ 7 := fun hp ↦ by
    have hnp := congrArg norm hp; rw [norm_pow, norm_pow] at hnp
    have hnorm₂ : ‖ζ₂‖ = (1 + δ) * ‖ζ₁‖ := by
      dsimp [ζ₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [show ‖ζ₁‖ ^ 7 < ‖ζ₂‖ ^ 7 by
      rw [hnorm₂]; exact pow_lt_pow_left₀ (by nlinarith) hnorm₁.le (by decide)]
  exact eulerLinearization_coeffs_unique_of_pow_ne hζ₁ (fun hz ↦ h0 (hz ▸ hζ₂U)) hpow
    (heq ζ₁ hζ₁U) (heq ζ₂ hζ₂U)

/-! ### 3. Painlevé Logarithmic-Laurent Expansion and Erratum 1 -/

/-- Coefficient `a(t) = -(i/250) * σ₁^3 - (i/10) * σ₂` of `ζ^1` in the Painlevé expansion. -/
def painleveA (σ₁ σ₂ : ℝ) : ℂ := -(I / 250) * (σ₁ : ℂ) ^ 3 - (I / 10) * (σ₂ : ℂ)

/-- Coefficient `b(t) = σ₁ * (7 * σ₁^3 + 190 * σ₂) / 5000` of `ζ^2` in the Painlevé expansion. -/
def painleveB (σ₁ σ₂ : ℝ) : ℂ := (σ₁ : ℂ) * (7 * (σ₁ : ℂ) ^ 3 + 190 * (σ₂ : ℂ)) / 5000

/-- Corrected coefficient `c(t)` of `ζ^3` in the Painlevé expansion (using `σ'''`). -/
def painleveC (σ₁ σ₂ σ₃ : ℝ) : ℂ :=
  (79 * I / 75000) * (σ₁ : ℂ) ^ 5 + (229 * I / 7500) * (σ₁ : ℂ) ^ 2 * (σ₂ : ℂ) + (I / 60) * (σ₃ : ℂ)

/-- Corrected coefficient `d(t)` of `ζ^4 * log ζ` in the Painlevé expansion (using `σ'''`). -/
def painleveD (σ₁ σ₂ σ₃ : ℝ) : ℂ :=
  (18 / 21875 : ℂ) * (σ₁ : ℂ) ^ 6 + (108 / 4375 : ℂ) * (σ₁ : ℂ) ^ 3 * (σ₂ : ℂ) +
    (16 / 875 : ℂ) * (σ₁ : ℂ) * (σ₃ : ℂ) + (6 / 875 : ℂ) * (σ₂ : ℂ) ^ 2

/-- Printed coefficient `c(t)` from the source manuscript (with `σ''` in the last term). -/
def painleveCTex (σ₁ σ₂ : ℝ) : ℂ :=
  (79 * I / 75000) * (σ₁ : ℂ) ^ 5 + (229 * I / 7500) * (σ₁ : ℂ) ^ 2 * (σ₂ : ℂ) + (I / 60) * (σ₂ : ℂ)

/-- Printed coefficient `d(t)` from the source manuscript (with `σ''` in the third term). -/
def painleveDTex (σ₁ σ₂ : ℝ) : ℂ :=
  (18 / 21875 : ℂ) * (σ₁ : ℂ) ^ 6 + (108 / 4375 : ℂ) * (σ₁ : ℂ) ^ 3 * (σ₂ : ℂ) +
    (16 / 875 : ℂ) * (σ₁ : ℂ) * (σ₂ : ℂ) + (6 / 875 : ℂ) * (σ₂ : ℂ) ^ 2

/-- Corrected truncated Painlevé logarithmic-Laurent expansion through `ζ^4`. -/
def painleveExpansionTrunc (σ₁ σ₂ σ₃ : ℝ → ℝ) (B : ℝ → ℂ) (ζ : ℂ) (t : ℝ) : ℂ :=
  -6 / ζ ^ 2 + 6 * I * (σ₁ t : ℂ) / (5 * ζ) - (σ₁ t : ℂ) ^ 2 / 50 +
    painleveA (σ₁ t) (σ₂ t) * ζ + painleveB (σ₁ t) (σ₂ t) * ζ ^ 2 +
    painleveC (σ₁ t) (σ₂ t) (σ₃ t) * ζ ^ 3 +
    painleveD (σ₁ t) (σ₂ t) (σ₃ t) * ζ ^ 4 * Complex.log ζ + B t * ζ ^ 4

/-- Definitional unfolding of `painleveExpansionTrunc`. -/
theorem painleveExpansionTrunc_def (σ₁ σ₂ σ₃ : ℝ → ℝ) (B : ℝ → ℂ) (ζ : ℂ) (t : ℝ) :
    painleveExpansionTrunc σ₁ σ₂ σ₃ B ζ t = -6 / ζ ^ 2 + 6 * I * (σ₁ t : ℂ) / (5 * ζ) -
      (σ₁ t : ℂ) ^ 2 / 50 + painleveA (σ₁ t) (σ₂ t) * ζ + painleveB (σ₁ t) (σ₂ t) * ζ ^ 2 +
      painleveC (σ₁ t) (σ₂ t) (σ₃ t) * ζ ^ 3 +
      painleveD (σ₁ t) (σ₂ t) (σ₃ t) * ζ ^ 4 * Complex.log ζ + B t * ζ ^ 4 := rfl

/-- Truncated Painlevé expansion using the printed coefficients
`painleveCTex` and `painleveDTex`. -/
def painleveExpansionTex (σ₁ σ₂ : ℝ → ℝ) (B : ℝ → ℂ) (ζ : ℂ) (t : ℝ) : ℂ :=
  -6 / ζ ^ 2 + 6 * I * (σ₁ t : ℂ) / (5 * ζ) - (σ₁ t : ℂ) ^ 2 / 50 +
    painleveA (σ₁ t) (σ₂ t) * ζ + painleveB (σ₁ t) (σ₂ t) * ζ ^ 2 +
    painleveCTex (σ₁ t) (σ₂ t) * ζ ^ 3 +
    painleveDTex (σ₁ t) (σ₂ t) * ζ ^ 4 * Complex.log ζ + B t * ζ ^ 4

/-- Definitional unfolding of `painleveExpansionTex`. -/
theorem painleveExpansionTex_def (σ₁ σ₂ : ℝ → ℝ) (B : ℝ → ℂ) (ζ : ℂ) (t : ℝ) :
    painleveExpansionTex σ₁ σ₂ B ζ t = -6 / ζ ^ 2 + 6 * I * (σ₁ t : ℂ) / (5 * ζ) -
      (σ₁ t : ℂ) ^ 2 / 50 + painleveA (σ₁ t) (σ₂ t) * ζ + painleveB (σ₁ t) (σ₂ t) * ζ ^ 2 +
      painleveCTex (σ₁ t) (σ₂ t) * ζ ^ 3 +
      painleveDTex (σ₁ t) (σ₂ t) * ζ ^ 4 * Complex.log ζ + B t * ζ ^ 4 := rfl

/-- Pointwise moving-frame NLH PDE residual `u_t - I * σ₁(t) * u_ζ - u_{ζζ} - u^2`. -/
def movingFrameResidual (u : ℂ → ℝ → ℂ) (σ₁ : ℝ → ℝ) (ζ : ℂ) (t : ℝ) : ℂ :=
  deriv (u ζ) t - I * (σ₁ t : ℂ) * deriv (fun η ↦ u η t) ζ -
    deriv (deriv (fun η ↦ u η t)) ζ - (u ζ t) ^ 2

/-- Definitional unfolding of `movingFrameResidual`. -/
theorem movingFrameResidual_def (u : ℂ → ℝ → ℂ) (σ₁ : ℝ → ℝ) (ζ : ℂ) (t : ℝ) :
    movingFrameResidual u σ₁ ζ t = deriv (u ζ) t - I * (σ₁ t : ℂ) * deriv (fun η ↦ u η t) ζ -
      deriv (deriv (fun η ↦ u η t)) ζ - (u ζ t) ^ 2 := rfl

/-- Compatibility between `movingFrameResidual` and `IsMovingFrameNLHSolOn` when
`HasDerivAt σ (σ₁ t) t`. -/
theorem movingFrameResidual_eq_of_hasDerivAt {u : ℂ → ℝ → ℂ} {σ σ₁ : ℝ → ℝ} {ζ : ℂ} {t : ℝ}
    (hσ : HasDerivAt σ (σ₁ t) t) :
    movingFrameResidual u σ₁ ζ t =
      (deriv (u ζ) t - I * ((deriv σ t : ℝ) : ℂ) * deriv (fun η ↦ u η t) ζ) -
        (deriv (deriv (fun η ↦ u η t)) ζ + (u ζ t) ^ 2) := by
  rw [movingFrameResidual_def, hσ.deriv]; ring

/-- Residual coefficients at orders `ζ^(-1)`, `ζ^0`, `ζ^1`, and `ζ^2`. -/
def painleveCoeffResiduals (s₁ s₂ : ℝ) (a b c d a' b' : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (6 * I * (s₂ : ℂ) / 5 + 12 * a + 6 * I * (s₁ : ℂ) ^ 3 / 125,
   -((s₁ : ℂ) * (s₂ : ℂ) / 25) + 10 * b - (17 * I / 5) * (s₁ : ℂ) * a - (s₁ : ℂ) ^ 4 / 2500,
   a' + 6 * c - (22 * I / 5) * (s₁ : ℂ) * b + (s₁ : ℂ) ^ 2 / 25 * a,
   b' - 7 * d - (27 * I / 5) * (s₁ : ℂ) * c + (s₁ : ℂ) ^ 2 / 25 * b - a ^ 2)

/-- Time derivative of `painleveA` in terms of `(s₁, s₂, s₃)`. -/
def painleveADeriv (s₁ s₂ s₃ : ℝ) : ℂ :=
  -(3 * I / 250) * (s₁ : ℂ) ^ 2 * (s₂ : ℂ) - (I / 10) * (s₃ : ℂ)

/-- Time derivative of `painleveB` in terms of `(s₁, s₂, s₃)`. -/
def painleveBDeriv (s₁ s₂ s₃ : ℝ) : ℂ :=
  ((s₂ : ℂ) * (7 * (s₁ : ℂ) ^ 3 + 190 * (s₂ : ℂ)) +
    (s₁ : ℂ) * (21 * (s₁ : ℂ) ^ 2 * (s₂ : ℂ) + 190 * (s₃ : ℂ))) / 5000

/-- Time derivative of `painleveC` in terms of `(s₁, s₂, s₃, s₃')`. -/
def painleveCDeriv (s₁ s₂ s₃ s₃' : ℝ) : ℂ :=
  (79 * I / 15000) * (s₁ : ℂ) ^ 4 * (s₂ : ℂ) +
    (229 * I / 7500) * (2 * (s₁ : ℂ) * (s₂ : ℂ) ^ 2 + (s₁ : ℂ) ^ 2 * (s₃ : ℂ)) +
    (I / 60) * (s₃' : ℂ)

/-- Time derivative of `painleveD` in terms of `(s₁, s₂, s₃, s₃')`. -/
def painleveDDeriv (s₁ s₂ s₃ s₃' : ℝ) : ℂ :=
  (108 / 21875 : ℂ) * (s₁ : ℂ) ^ 5 * (s₂ : ℂ) +
    (108 / 4375 : ℂ) * (3 * (s₁ : ℂ) ^ 2 * (s₂ : ℂ) ^ 2 + (s₁ : ℂ) ^ 3 * (s₃ : ℂ)) +
    (16 / 875 : ℂ) * ((s₂ : ℂ) * (s₃ : ℂ) + (s₁ : ℂ) * (s₃' : ℂ)) +
    (12 / 875 : ℂ) * (s₂ : ℂ) * (s₃ : ℂ)

/-- Time derivative of `painleveDTex` in terms of `(s₁, s₂, s₃)`. -/
def painleveDDerivTex (s₁ s₂ s₃ : ℝ) : ℂ :=
  (108 / 21875 : ℂ) * (s₁ : ℂ) ^ 5 * (s₂ : ℂ) +
    (108 / 4375 : ℂ) * (3 * (s₁ : ℂ) ^ 2 * (s₂ : ℂ) ^ 2 + (s₁ : ℂ) ^ 3 * (s₃ : ℂ)) +
    (16 / 875 : ℂ) * ((s₂ : ℂ) ^ 2 + (s₁ : ℂ) * (s₃ : ℂ)) + (12 / 875 : ℂ) * (s₂ : ℂ) * (s₃ : ℂ)

/-- All four lower-order residual coefficients (`ζ^(-1)`, `ζ^0`, `ζ^1`, `ζ^2`) vanish identically
for the corrected coefficients `painleveA`–`painleveD`. -/
theorem painleveCoeffResiduals_eq_zero (s₁ s₂ s₃ : ℝ) :
    painleveCoeffResiduals s₁ s₂ (painleveA s₁ s₂) (painleveB s₁ s₂)
      (painleveC s₁ s₂ s₃) (painleveD s₁ s₂ s₃)
      (painleveADeriv s₁ s₂ s₃) (painleveBDeriv s₁ s₂ s₃) = (0, 0, 0, 0) := by
  simp only [painleveCoeffResiduals, painleveA, painleveB, painleveC, painleveD,
    painleveADeriv, painleveBDeriv, Prod.mk.injEq]
  refine ⟨by ring, ?_, by ring, ?_⟩ <;> (ring_nf; simp only [Complex.I_sq]; ring)

/-- For the source manuscript's printed coefficients `painleveCTex` and `painleveDTex`, the `ζ^1`
and `ζ^2` residual coefficients equal `(i/10) * (s₂ - s₃)` and `-(19/500) * s₁ * (s₂ - s₃)`. -/
theorem painleveCoeffResiduals_tex (s₁ s₂ s₃ : ℝ) :
    painleveCoeffResiduals s₁ s₂ (painleveA s₁ s₂) (painleveB s₁ s₂)
      (painleveCTex s₁ s₂) (painleveDTex s₁ s₂)
      (painleveADeriv s₁ s₂ s₃) (painleveBDeriv s₁ s₂ s₃) =
      (0, 0, (I / 10) * ((s₂ : ℂ) - (s₃ : ℂ)),
        -(19 / 500 : ℂ) * (s₁ : ℂ) * ((s₂ : ℂ) - (s₃ : ℂ))) := by
  have hc := painleveCoeffResiduals_eq_zero s₁ s₂ s₃
  simp only [painleveCoeffResiduals, Prod.mk.injEq] at hc ⊢
  have hcd : painleveCTex s₁ s₂ - painleveC s₁ s₂ s₃ = (I / 60) * ((s₂ : ℂ) - (s₃ : ℂ)) := by
    simp [painleveCTex, painleveC]; ring
  have hdd : painleveDTex s₁ s₂ - painleveD s₁ s₂ s₃ =
      (16 / 875 : ℂ) * (s₁ : ℂ) * ((s₂ : ℂ) - (s₃ : ℂ)) := by simp [painleveDTex, painleveD]; ring
  refine ⟨hc.1, hc.2.1, by linear_combination hc.2.2.1 + 6 * hcd, ?_⟩
  linear_combination hc.2.2.2 - 7 * hdd - (27 * I / 5) * (s₁ : ℂ) * hcd -
    (9 / 100 : ℂ) * (s₁ : ℂ) * ((s₂ : ℂ) - (s₃ : ℂ)) * Complex.I_sq

/-- Explicit `ζ^3` remainder factor in the PDE residual for a general truncated expansion. -/
def generalTruncRemainder (s₁ : ℝ) (a b c d B c' d' B' ζ : ℂ) : ℂ :=
  let W := d * Complex.log ζ + B
  c' + (d' * Complex.log ζ + B') * ζ - I * (s₁ : ℂ) * (d * (4 * Complex.log ζ + 1) + 4 * B) -
    (12 * I * (s₁ : ℂ) / 5) * W + ((s₁ : ℂ) ^ 2 / 25) * (c + W * ζ) -
    (2 * a * b + (2 * a * c + b ^ 2) * ζ + 2 * b * c * ζ ^ 2 + c ^ 2 * ζ ^ 3 +
      2 * (a + b * ζ + c * ζ ^ 2) * W * ζ ^ 2 + W ^ 2 * ζ ^ 5)

/-- Explicit `ζ^3` remainder factor for `painleveExpansionTrunc`. -/
def painleveTruncRemainder (s₁ s₂ s₃ s₃' : ℝ) (B B' ζ : ℂ) : ℂ :=
  generalTruncRemainder s₁ (painleveA s₁ s₂) (painleveB s₁ s₂)
    (painleveC s₁ s₂ s₃) (painleveD s₁ s₂ s₃) B
    (painleveCDeriv s₁ s₂ s₃ s₃') (painleveDDeriv s₁ s₂ s₃ s₃') B' ζ

/-- Explicit `ζ^3` remainder factor for `painleveExpansionTex`. -/
def painleveTexRemainder (s₁ s₂ s₃ : ℝ) (B B' ζ : ℂ) : ℂ :=
  generalTruncRemainder s₁ (painleveA s₁ s₂) (painleveB s₁ s₂)
    (painleveCTex s₁ s₂) (painleveDTex s₁ s₂) B
    (painleveCDeriv s₁ s₂ s₃ s₃) (painleveDDerivTex s₁ s₂ s₃) B' ζ

private def localSeries (s₁ : ℝ) (a b c d B ζ : ℂ) : ℂ :=
  -6 / ζ ^ 2 + 6 * I * (s₁ : ℂ) / (5 * ζ) - (s₁ : ℂ) ^ 2 / 50 +
    a * ζ + b * ζ ^ 2 + c * ζ ^ 3 + d * ζ ^ 4 * Complex.log ζ + B * ζ ^ 4

private lemma hasDerivAt_localSeries {s₁ : ℝ} {a b c d B ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    HasDerivAt (localSeries s₁ a b c d B)
      (12 / ζ ^ 3 - 6 * I * (s₁ : ℂ) / (5 * ζ ^ 2) + a + 2 * b * ζ + 3 * c * ζ ^ 2 +
        d * (4 * ζ ^ 3 * Complex.log ζ + ζ ^ 3) + 4 * B * ζ ^ 3) ζ := by
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have h2 := ((hasDerivAt_const ζ (-6)).fun_div (hasDerivAt_pow 2 ζ) (pow_ne_zero 2 hζ0))
  have h1 := ((hasDerivAt_const ζ (6 * I * (s₁ : ℂ))).fun_div ((hasDerivAt_id' ζ).const_mul 5)
    (mul_ne_zero (by norm_num) hζ0))
  have hl := (((hasDerivAt_pow 4 ζ).const_mul d).fun_mul (Complex.hasDerivAt_log hζ))
  have hs := ((((((h2.fun_add h1).fun_sub (hasDerivAt_const ζ ((s₁ : ℂ) ^ 2 / 50))).fun_add
    ((hasDerivAt_id' ζ).const_mul a)).fun_add ((hasDerivAt_pow 2 ζ).const_mul b)).fun_add
      ((hasDerivAt_pow 3 ζ).const_mul c)).fun_add hl).fun_add ((hasDerivAt_pow 4 ζ).const_mul B)
  exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp [localSeries])).congr_deriv
    (by field_simp [hζ0]; ring)

private lemma hasDerivAt_deriv_localSeries {s₁ : ℝ} {a b c d B ζ : ℂ}
    (hζ : ζ ∈ Complex.slitPlane) :
    HasDerivAt (deriv (localSeries s₁ a b c d B))
      (-36 / ζ ^ 4 + 12 * I * (s₁ : ℂ) / (5 * ζ ^ 3) + 2 * b + 6 * c * ζ +
        d * (12 * ζ ^ 2 * Complex.log ζ + 7 * ζ ^ 2) + 12 * B * ζ ^ 2) ζ := by
  have hev : deriv (localSeries s₁ a b c d B) =ᶠ[𝓝 ζ] fun w ↦
      12 / w ^ 3 - 6 * I * (s₁ : ℂ) / (5 * w ^ 2) + a + 2 * b * w + 3 * c * w ^ 2 +
        d * (4 * w ^ 3 * Complex.log w + w ^ 3) + 4 * B * w ^ 3 :=
    Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hζ) fun w hw ↦
      (hasDerivAt_localSeries hw).deriv
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have h3 := ((hasDerivAt_const ζ (12 : ℂ)).fun_div (hasDerivAt_pow 3 ζ) (pow_ne_zero 3 hζ0))
  have h2 := ((hasDerivAt_const ζ (6 * I * (s₁ : ℂ))).fun_div ((hasDerivAt_pow 2 ζ).const_mul 5)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ0)))
  have hl := ((((hasDerivAt_pow 3 ζ).const_mul 4).fun_mul (Complex.hasDerivAt_log hζ)).fun_add
    (hasDerivAt_pow 3 ζ)).const_mul d
  have hall := ((((((h3.fun_sub h2).fun_add (hasDerivAt_const ζ a)).fun_add
    ((hasDerivAt_id' ζ).const_mul (2 * b))).fun_add
      ((hasDerivAt_pow 2 ζ).const_mul (3 * c))).fun_add hl).fun_add
        ((hasDerivAt_pow 3 ζ).const_mul (4 * B)))
  exact (hall.congr_of_eventuallyEq hev).congr_deriv (by field_simp [hζ0]; ring)

private lemma movingFrameResidual_localSeries {σ₁ : ℝ → ℝ} {a b c d B : ℝ → ℂ}
    {t : ℝ} {σ₂ : ℝ} {a' b' c' d' B' ζ : ℂ} (hσ₁ : HasDerivAt σ₁ σ₂ t)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t)
    (hd : HasDerivAt d d' t) (hB : HasDerivAt B B' t) (hζ : ζ ∈ Complex.slitPlane) :
    movingFrameResidual (fun w s ↦ localSeries (σ₁ s) (a s) (b s) (c s) (d s) (B s) w) σ₁ ζ t =
      (painleveCoeffResiduals (σ₁ t) σ₂ (a t) (b t) (c t) (d t) a' b').1 / ζ +
        (painleveCoeffResiduals (σ₁ t) σ₂ (a t) (b t) (c t) (d t) a' b').2.1 +
        (painleveCoeffResiduals (σ₁ t) σ₂ (a t) (b t) (c t) (d t) a' b').2.2.1 * ζ +
        (painleveCoeffResiduals (σ₁ t) σ₂ (a t) (b t) (c t) (d t) a' b').2.2.2 * ζ ^ 2 +
        ζ ^ 3 * generalTruncRemainder (σ₁ t) (a t) (b t) (c t) (d t) (B t) c' d' B' ζ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 6 * I * (σ₁ s : ℂ) / (5 * ζ))
      (6 * I * (σ₂ : ℂ) / (5 * ζ)) t := by
    simpa [div_eq_mul_inv, mul_assoc] using (hσ₁.ofReal_comp.const_mul (6 * I)).div_const (5 * ζ)
  have h2 := (hσ₁.ofReal_comp.fun_pow 2).div_const 50
  have hsum := (((((((hasDerivAt_const t (-6 / ζ ^ 2)).fun_add h1).fun_sub h2).fun_add
    (ha.mul_const ζ)).fun_add (hb.mul_const (ζ ^ 2))).fun_add (hc.mul_const (ζ ^ 3))).fun_add
      ((hd.mul_const (ζ ^ 4)).mul_const (Complex.log ζ))).fun_add (hB.mul_const (ζ ^ 4))
  have ht : HasDerivAt (fun s ↦ localSeries (σ₁ s) (a s) (b s) (c s) (d s) (B s) ζ)
      (6 * I * (σ₂ : ℂ) / (5 * ζ) - (σ₁ t : ℂ) * (σ₂ : ℂ) / 25 +
        a' * ζ + b' * ζ ^ 2 + c' * ζ ^ 3 + d' * ζ ^ 4 * Complex.log ζ + B' * ζ ^ 4) t :=
    (hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp [localSeries])).congr_deriv (by ring)
  rw [movingFrameResidual_def, ht.deriv, (hasDerivAt_localSeries hζ).deriv,
    (hasDerivAt_deriv_localSeries hζ).deriv]
  dsimp only [localSeries, painleveCoeffResiduals, generalTruncRemainder]
  field_simp [Complex.slitPlane_ne_zero hζ]; ring_nf; simp only [Complex.I_sq]; ring

private lemma hasDerivAt_painleveA {σ₁ σ₂ σ₃ : ℝ → ℝ} {t : ℝ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t) :
    HasDerivAt (fun s ↦ painleveA (σ₁ s) (σ₂ s)) (painleveADeriv (σ₁ t) (σ₂ t) (σ₃ t)) t :=
  (((hσ₁.ofReal_comp.fun_pow 3).const_mul (-(I / 250))).fun_sub
    (hσ₂.ofReal_comp.const_mul (I / 10))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [painleveA]) |>.congr_deriv
    (by dsimp [painleveADeriv]; ring)

private lemma hasDerivAt_painleveB {σ₁ σ₂ σ₃ : ℝ → ℝ} {t : ℝ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t) :
    HasDerivAt (fun s ↦ painleveB (σ₁ s) (σ₂ s)) (painleveBDeriv (σ₁ t) (σ₂ t) (σ₃ t)) t :=
  ((hσ₁.ofReal_comp.fun_mul (((hσ₁.ofReal_comp.fun_pow 3).const_mul 7).fun_add
    (hσ₂.ofReal_comp.const_mul 190))).div_const 5000).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [painleveB]) |>.congr_deriv
    (by dsimp [painleveBDeriv]; ring)

private lemma hasDerivAt_painleveC {σ₁ σ₂ σ₃ : ℝ → ℝ} {t : ℝ} {σ₃' : ℝ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t) (hσ₃ : HasDerivAt σ₃ σ₃' t) :
    HasDerivAt (fun s ↦ painleveC (σ₁ s) (σ₂ s) (σ₃ s))
      (painleveCDeriv (σ₁ t) (σ₂ t) (σ₃ t) σ₃') t :=
  ((((hσ₁.ofReal_comp.fun_pow 5).const_mul (79 * I / 75000)).fun_add
    (((hσ₁.ofReal_comp.fun_pow 2).fun_mul hσ₂.ofReal_comp).const_mul (229 * I / 7500))).fun_add
    (hσ₃.ofReal_comp.const_mul (I / 60))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [painleveC]; ring) |>.congr_deriv
    (by dsimp [painleveCDeriv]; ring)

private lemma hasDerivAt_painleveD {σ₁ σ₂ σ₃ : ℝ → ℝ} {t : ℝ} {σ₃' : ℝ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t) (hσ₃ : HasDerivAt σ₃ σ₃' t) :
    HasDerivAt (fun s ↦ painleveD (σ₁ s) (σ₂ s) (σ₃ s))
      (painleveDDeriv (σ₁ t) (σ₂ t) (σ₃ t) σ₃') t :=
  ((((((hσ₁.ofReal_comp.fun_pow 6).const_mul (18 / 21875 : ℂ)).fun_add
    (((hσ₁.ofReal_comp.fun_pow 3).fun_mul hσ₂.ofReal_comp).const_mul (108 / 4375 : ℂ))).fun_add
    ((hσ₁.ofReal_comp.fun_mul hσ₃.ofReal_comp).const_mul (16 / 875 : ℂ))).fun_add
    ((hσ₂.ofReal_comp.fun_pow 2).const_mul (6 / 875 : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [painleveD]; ring)).congr_deriv
    (by dsimp [painleveDDeriv]; ring)

/-- Exact moving-frame PDE residual for `painleveExpansionTrunc`: all terms of orders `ζ^(-4)`
through `ζ^2` and `ζ^2 * log ζ` cancel identically, leaving an explicit `ζ^3` factor. -/
theorem painleveExpansionTrunc_pde_residual
    {σ₁ σ₂ σ₃ : ℝ → ℝ} {B : ℝ → ℂ} {t : ℝ} {σ₃' : ℝ} {B' : ℂ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t)
    (hσ₃ : HasDerivAt σ₃ σ₃' t) (hB : HasDerivAt B B' t) {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    movingFrameResidual (painleveExpansionTrunc σ₁ σ₂ σ₃ B) σ₁ ζ t =
      ζ ^ 3 * painleveTruncRemainder (σ₁ t) (σ₂ t) (σ₃ t) σ₃' (B t) B' ζ := by
  have hres := movingFrameResidual_localSeries hσ₁ (hasDerivAt_painleveA hσ₁ hσ₂)
    (hasDerivAt_painleveB hσ₁ hσ₂) (hasDerivAt_painleveC hσ₁ hσ₂ hσ₃)
    (hasDerivAt_painleveD hσ₁ hσ₂ hσ₃) hB hζ
  have hcoeff := painleveCoeffResiduals_eq_zero (σ₁ t) (σ₂ t) (σ₃ t)
  change movingFrameResidual (fun w s ↦ localSeries (σ₁ s) (painleveA (σ₁ s) (σ₂ s))
    (painleveB (σ₁ s) (σ₂ s)) (painleveC (σ₁ s) (σ₂ s) (σ₃ s))
    (painleveD (σ₁ s) (σ₂ s) (σ₃ s)) (B s) w) σ₁ ζ t = _
  rw [hres, hcoeff, painleveTruncRemainder]; dsimp only; ring

private lemma nhdsWithin_slitPlane_neBot : (𝓝[Complex.slitPlane] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  exact fun ε hε ↦ ⟨((ε / 2 : ℝ) : ℂ), Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)),
    by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]; linarith⟩

private lemma tendsto_norm_nhdsWithin_slitPlane :
    Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝[Complex.slitPlane] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_norm.continuousWithinAt (x := (0 : ℂ))
        (s := Complex.slitPlane)).tendsto,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hζ ↦
        norm_pos_iff.mpr (Complex.slitPlane_ne_zero hζ)⟩

private lemma eventually_one_le_norm_log :
    ∀ᶠ ζ : ℂ in 𝓝[Complex.slitPlane] 0, (1 : ℝ) ≤ ‖Complex.log ζ‖ := by
  filter_upwards [(Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsWithin_slitPlane).eventually
    (eventually_le_atBot (-1))] with ζ hζ
  have hle : Real.log ‖ζ‖ ≤ -1 := hζ
  exact (show (1 : ℝ) ≤ |Real.log ‖ζ‖| by rw [abs_of_nonpos (by linarith)]; linarith).trans <|
    by simpa [Complex.log_re] using Complex.abs_re_le_norm (Complex.log ζ)

private lemma tendsto_mul_log_nhdsWithin_slitPlane :
    Tendsto (fun ζ : ℂ ↦ ζ * Complex.log ζ) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
  have hlog_norm : Tendsto (fun ζ : ℂ ↦ |Real.log ‖ζ‖| * ‖ζ‖) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
    have ht := ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp
      tendsto_norm_nhdsWithin_slitPlane).abs
    rw [abs_zero] at ht
    refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ζ hζ ↦ ?_)
    simp [Function.comp_apply, Real.rpow_one, abs_mul,
      abs_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hζ))]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun ζ ↦ ?_)
    (by simpa using hlog_norm.add ((continuous_norm.continuousWithinAt (x := (0 : ℂ))
      (s := Complex.slitPlane)).tendsto.const_mul π))
  have hlog : ‖Complex.log ζ‖ ≤ |Real.log ‖ζ‖| + π :=
    (Complex.norm_le_abs_re_add_abs_im _).trans <| by
      rw [Complex.log_re, Complex.log_im]; gcongr; exact Complex.abs_arg_le_pi _
  rw [norm_mul]; nlinarith [norm_nonneg ζ]

private lemma isBigO_generalTruncRemainder (s₁ : ℝ) (a b c d B c' d' B' : ℂ) :
    generalTruncRemainder s₁ a b c d B c' d' B' =O[𝓝[Complex.slitPlane] 0]
      (fun ζ ↦ (Complex.log ζ) ^ 2) := by
  let F := 𝓝[Complex.slitPlane] (0 : ℂ)
  have h1_log : (fun _ : ℂ ↦ (1 : ℂ)) =O[F] Complex.log := Asymptotics.IsBigO.of_bound 1 <| by
    filter_upwards [eventually_one_le_norm_log] with ζ hζ; simpa using hζ
  have hlog_sq : Complex.log =O[F] fun ζ ↦ (Complex.log ζ) ^ 2 :=
    Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [eventually_one_le_norm_log] with ζ hζ
      simpa [norm_pow] using le_self_pow₀ hζ (by decide)
  have h1_sq := h1_log.trans hlog_sq
  have hc1 : ∀ κ : ℂ, (fun _ : ℂ ↦ κ) =O[F] fun _ ↦ (1 : ℂ) := fun κ ↦ by
    simpa using (Asymptotics.isBigO_refl (fun _ : ℂ ↦ (1 : ℂ)) F).const_mul_left κ
  have hc_sq : ∀ κ : ℂ, (fun _ : ℂ ↦ κ) =O[F] fun ζ ↦ (Complex.log ζ) ^ 2 :=
    fun κ ↦ (hc1 κ).trans h1_sq
  have hz : ∀ n : ℕ, (fun ζ : ℂ ↦ ζ ^ n) =O[F] fun _ ↦ (1 : ℂ) := fun n ↦
    Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ζ hζ
      simpa [norm_pow] using pow_le_one₀ (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ).le
  have hz_sq : ∀ κ : ℂ, ∀ n : ℕ, (fun ζ : ℂ ↦ κ * ζ ^ n) =O[F] fun ζ ↦ (Complex.log ζ) ^ 2 :=
    fun κ n ↦ ((hz n).const_mul_left κ).trans h1_sq
  have hW : (fun ζ ↦ d * Complex.log ζ + B) =O[F] Complex.log :=
    ((Asymptotics.isBigO_refl _ F).const_mul_left d).add (by simpa using (hc1 B).trans h1_log)
  have hterm1 := (hc_sq c').add
    (by simpa using ((hlog_sq.const_mul_left d').add (hc_sq B')).mul (hz 1))
  have hterm2 := ((((hlog_sq.const_mul_left 4).add h1_sq).const_mul_left d).add
    (hc_sq (4 * B))).const_mul_left (I * (s₁ : ℂ))
  have hterm4 := ((hc_sq c).add
    (by simpa using (hW.trans hlog_sq).mul (hz 1))).const_mul_left ((s₁ : ℂ) ^ 2 / 25)
  have hpoly : (fun ζ : ℂ ↦ a + b * ζ + c * ζ ^ 2) =O[F] fun _ ↦ (1 : ℂ) := by
    simpa using ((hc1 a).add ((hz 1).const_mul_left b)).add ((hz 2).const_mul_left c)
  have hcross : (fun ζ ↦ 2 * (a + b * ζ + c * ζ ^ 2) * (d * Complex.log ζ + B) * ζ ^ 2) =O[F]
      fun ζ ↦ (Complex.log ζ) ^ 2 := by
    simpa [mul_assoc] using ((hpoly.const_mul_left 2).mul (hW.trans hlog_sq)).mul (hz 2)
  have hterm5 := ((((((hc_sq (2 * a * b)).add
    (by simpa using (hc_sq (2 * a * c + b ^ 2)).mul (hz 1))).add
    (hz_sq (2 * b * c) 2)).add (hz_sq (c ^ 2) 3)).add hcross).add
    (by simpa using (hW.pow 2).mul (hz 5)))
  exact (((hterm1.sub hterm2).sub ((hW.trans hlog_sq).const_mul_left
    (12 * I * (s₁ : ℂ) / 5))).add hterm4).sub hterm5

/-- Asymptotic PDE residual bound `=O[𝓝[slitPlane] 0] (fun ζ ↦ ζ ^ 3 * (Complex.log ζ) ^ 2)` for
the corrected truncated Painlevé expansion `painleveExpansionTrunc`. -/
theorem painleveExpansionTrunc_pde_residual_isBigO
    {σ₁ σ₂ σ₃ : ℝ → ℝ} {B : ℝ → ℂ} {t : ℝ} {σ₃' : ℝ} {B' : ℂ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t)
    (hσ₃ : HasDerivAt σ₃ σ₃' t) (hB : HasDerivAt B B' t) :
    (fun ζ ↦ movingFrameResidual (painleveExpansionTrunc σ₁ σ₂ σ₃ B) σ₁ ζ t)
      =O[𝓝[Complex.slitPlane] 0] (fun ζ ↦ ζ ^ 3 * (Complex.log ζ) ^ 2) := by
  have hev : (fun ζ ↦ movingFrameResidual (painleveExpansionTrunc σ₁ σ₂ σ₃ B) σ₁ ζ t) =ᶠ[
      𝓝[Complex.slitPlane] 0]
      fun ζ ↦ ζ ^ 3 * painleveTruncRemainder (σ₁ t) (σ₂ t) (σ₃ t) σ₃' (B t) B' ζ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ζ hζ ↦
      painleveExpansionTrunc_pde_residual hσ₁ hσ₂ hσ₃ hB hζ
  exact Asymptotics.IsBigO.congr' ((Asymptotics.isBigO_refl (fun ζ : ℂ ↦ ζ ^ 3) _).mul
    (isBigO_generalTruncRemainder (σ₁ t) _ _ _ _ _ _ _ _)) hev.symm EventuallyEq.rfl

/-- Exact moving-frame PDE residual of the printed expansion `painleveExpansionTex`, exhibiting the
spurious `ζ^1` and `ζ^2` discrepancy proportional to `σ₂(t) - σ₃(t)`. -/
theorem painleveExpansionTex_pde_residual
    {σ₁ σ₂ σ₃ : ℝ → ℝ} {B : ℝ → ℂ} {t : ℝ} {B' : ℂ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t)
    (hB : HasDerivAt B B' t) {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    movingFrameResidual (painleveExpansionTex σ₁ σ₂ B) σ₁ ζ t =
      (I / 10) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)) * ζ -
        (19 / 500 : ℂ) * (σ₁ t : ℂ) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)) * ζ ^ 2 +
        ζ ^ 3 * painleveTexRemainder (σ₁ t) (σ₂ t) (σ₃ t) (B t) B' ζ := by
  have hc : HasDerivAt (fun s ↦ painleveCTex (σ₁ s) (σ₂ s))
      (painleveCDeriv (σ₁ t) (σ₂ t) (σ₃ t) (σ₃ t)) t :=
    ((((hσ₁.ofReal_comp.fun_pow 5).const_mul (79 * I / 75000)).fun_add
      (((hσ₁.ofReal_comp.fun_pow 2).fun_mul hσ₂.ofReal_comp).const_mul (229 * I / 7500))).fun_add
      (hσ₂.ofReal_comp.const_mul (I / 60))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp [painleveCTex]; ring) |>.congr_deriv
      (by dsimp [painleveCDeriv]; ring)
  have hd : HasDerivAt (fun s ↦ painleveDTex (σ₁ s) (σ₂ s))
      (painleveDDerivTex (σ₁ t) (σ₂ t) (σ₃ t)) t :=
    ((((((hσ₁.ofReal_comp.fun_pow 6).const_mul (18 / 21875 : ℂ)).fun_add
      (((hσ₁.ofReal_comp.fun_pow 3).fun_mul hσ₂.ofReal_comp).const_mul (108 / 4375 : ℂ))).fun_add
      ((hσ₁.ofReal_comp.fun_mul hσ₂.ofReal_comp).const_mul (16 / 875 : ℂ))).fun_add
      ((hσ₂.ofReal_comp.fun_pow 2).const_mul (6 / 875 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp [painleveDTex]; ring)).congr_deriv
      (by dsimp [painleveDDerivTex]; ring)
  have hres := movingFrameResidual_localSeries hσ₁ (hasDerivAt_painleveA hσ₁ hσ₂)
    (hasDerivAt_painleveB hσ₁ hσ₂) hc hd hB hζ
  have hcoeff := painleveCoeffResiduals_tex (σ₁ t) (σ₂ t) (σ₃ t)
  change movingFrameResidual (fun w s ↦ localSeries (σ₁ s) (painleveA (σ₁ s) (σ₂ s))
    (painleveB (σ₁ s) (σ₂ s)) (painleveCTex (σ₁ s) (σ₂ s))
    (painleveDTex (σ₁ s) (σ₂ s)) (B s) w) σ₁ ζ t = _
  rw [hres, hcoeff, painleveTexRemainder]; dsimp only; ring

/-- Exact PDE residual discrepancy between the printed `painleveExpansionTex` and the corrected
`painleveExpansionTrunc` for general `(σ₁, σ₂, σ₃, B)`. -/
theorem painleveExpansionTex_sub_trunc_residual
    {σ₁ σ₂ σ₃ : ℝ → ℝ} {B : ℝ → ℂ} {t : ℝ} {σ₃' : ℝ} {B' : ℂ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t)
    (hσ₃ : HasDerivAt σ₃ σ₃' t) (hB : HasDerivAt B B' t) {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    movingFrameResidual (painleveExpansionTex σ₁ σ₂ B) σ₁ ζ t -
      movingFrameResidual (painleveExpansionTrunc σ₁ σ₂ σ₃ B) σ₁ ζ t =
      (I / 10) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)) * ζ -
        (19 / 500 : ℂ) * (σ₁ t : ℂ) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)) * ζ ^ 2 +
        ζ ^ 3 * (painleveTexRemainder (σ₁ t) (σ₂ t) (σ₃ t) (B t) B' ζ -
          painleveTruncRemainder (σ₁ t) (σ₂ t) (σ₃ t) σ₃' (B t) B' ζ) := by
  rw [painleveExpansionTex_pde_residual hσ₁ hσ₂ hB hζ,
    painleveExpansionTrunc_pde_residual hσ₁ hσ₂ hσ₃ hB hζ]; ring

/-- Leading `O(ζ)` asymptotic of `movingFrameResidual (painleveExpansionTex σ₁ σ₂ B) σ₁ ζ t / ζ`
as `ζ → 0` in `slitPlane`: the limit equals `(i/10) * (σ₂(t) - σ₃(t))`. -/
theorem painleveExpansionTex_div_zeta_tendsto
    {σ₁ σ₂ σ₃ : ℝ → ℝ} {B : ℝ → ℂ} {t : ℝ} {B' : ℂ}
    (hσ₁ : HasDerivAt σ₁ (σ₂ t) t) (hσ₂ : HasDerivAt σ₂ (σ₃ t) t) (hB : HasDerivAt B B' t) :
    Tendsto (fun ζ ↦ movingFrameResidual (painleveExpansionTex σ₁ σ₂ B) σ₁ ζ t / ζ)
      (𝓝[Complex.slitPlane] 0) (𝓝 ((I / 10) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)))) := by
  have hev : (fun ζ ↦ movingFrameResidual (painleveExpansionTex σ₁ σ₂ B) σ₁ ζ t / ζ) =ᶠ[
      𝓝[Complex.slitPlane] 0]
      fun ζ ↦ (I / 10) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)) -
        (19 / 500 : ℂ) * (σ₁ t : ℂ) * ((σ₂ t : ℂ) - (σ₃ t : ℂ)) * ζ +
        ζ ^ 2 * painleveTexRemainder (σ₁ t) (σ₂ t) (σ₃ t) (B t) B' ζ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ζ hζ ↦ by
      dsimp only; rw [painleveExpansionTex_pde_residual hσ₁ hσ₂ hB hζ]
      field_simp [Complex.slitPlane_ne_zero hζ]
  have hrem_bigO : (fun ζ ↦ ζ ^ 2 * painleveTexRemainder (σ₁ t) (σ₂ t) (σ₃ t) (B t) B' ζ) =O[
      𝓝[Complex.slitPlane] 0] fun ζ ↦ ζ ^ 2 * (Complex.log ζ) ^ 2 :=
    (Asymptotics.isBigO_refl (fun ζ : ℂ ↦ ζ ^ 2) _).mul
      (isBigO_generalTruncRemainder (σ₁ t) _ _ _ _ _ _ _ _)
  have hrem := hrem_bigO.trans_tendsto <| by
    have ht := tendsto_mul_log_nhdsWithin_slitPlane.pow 2
    rw [zero_pow (by decide)] at ht; exact ht.congr fun ζ ↦ by ring
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds.sub
    ((continuousWithinAt_id : Tendsto _ _ _).const_mul _)).add hrem

/-- **Erratum 1**: For the smooth singularity trajectory `σ(t) = t + t^3 / 6` (with
`σ₁ = 1 + t^2 / 2`, `σ₂ = t`, `σ₃ = 1`) and `B(t) = 0`, at `t = 0` the printed expansion
`painleveExpansionTex` has moving-frame PDE residual satisfying `res / ζ → -i / 10` as `ζ → 0`
in `slitPlane`, so the residual is not `o(ζ)` (and in particular not `O(ζ^3 * (log ζ)^2)`). -/
theorem erratum1_eq_expansion_tex_nonzero_residual :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / 6) (1 + t ^ 2 / 2) t ∧
      HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) t t ∧
      HasDerivAt (fun s : ℝ ↦ s) 1 t ∧ HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t) ∧
    Tendsto (fun ζ ↦ movingFrameResidual
      (painleveExpansionTex (fun s ↦ 1 + s ^ 2 / 2) (fun s ↦ s) (fun _ ↦ 0))
      (fun s ↦ 1 + s ^ 2 / 2) ζ 0 / ζ) (𝓝[Complex.slitPlane] 0) (𝓝 (-(I / 10))) ∧
    ¬ (fun ζ ↦ movingFrameResidual
      (painleveExpansionTex (fun s ↦ 1 + s ^ 2 / 2) (fun s ↦ s) (fun _ ↦ 0))
      (fun s ↦ 1 + s ^ 2 / 2) ζ 0) =o[𝓝[Complex.slitPlane] 0] (fun ζ ↦ ζ) := by
  have hσ_all : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / 6) (1 + t ^ 2 / 2) t ∧
      HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) t t ∧
      HasDerivAt (fun s : ℝ ↦ s) 1 t ∧ HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := fun t ↦
    ⟨((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring),
      ((hasDerivAt_const t 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring),
      hasDerivAt_id' t, hasDerivAt_const t 1⟩
  have htend := painleveExpansionTex_div_zeta_tendsto
    (σ₁ := fun s ↦ 1 + s ^ 2 / 2) (σ₂ := fun s ↦ s) (σ₃ := fun _ ↦ 1)
    (B := fun _ ↦ 0) (t := 0) (B' := 0) (hσ_all 0).2.1 (hσ_all 0).2.2.1 (hasDerivAt_const 0 0)
  rw [show (I / 10) * (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ)) = -(I / 10) by push_cast; ring] at htend
  refine ⟨hσ_all, htend, fun ho ↦ ?_⟩
  have _instNeBot : (𝓝[Complex.slitPlane] (0 : ℂ)).NeBot := nhdsWithin_slitPlane_neBot
  have him := congrArg Complex.im (tendsto_nhds_unique htend ho.tendsto_div_nhds_zero)
  norm_num at him

end Papers.arxiv_2308_03452
