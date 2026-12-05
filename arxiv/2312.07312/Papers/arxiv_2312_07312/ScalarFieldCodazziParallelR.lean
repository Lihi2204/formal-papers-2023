module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Papers.arxiv_2312_07312.VacuumParallel
public import Papers.arxiv_2312_07312.ScalarFieldParallel

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Codazzi Effective Tensor with Parallel Ricci Tensor (`sec:codazzi-S-parallel-R`)

Formalization of Section 3.2.3a (`sec:codazzi-S-parallel-R`, `aff_inflation.tex:567-623`) of
*Inflationary scenarios in an effective polynomial affine model of gravity* (`arXiv:2312.07312v1`),
under standard Lean axioms.

## Source correspondence

- `aff_inflation.tex`:
  - Background (`:571-588`): `κ = 0`, `h = h₀`, `g = g₀ exp(2 h₀ t)`, Ricci nondegeneracy,
    reduced ODE `C V(φ) φ' + 3 h₀ V'(φ) = 0`, quotient form, and `φ' = 0` branch.
  - Power-law (`:592-601`, `eq:phi-solution-power-law-c1`): `V(x) = α xⁿ` (`n ≥ 1`), finite-time
    vanishing at `T`.
  - Quintessence (`:603-611`, `eq:phi-solution-quintessence-c1`): `V(x) = α exp(-β x)`, global
    4D proper Codazzi witness on `ℝ × ℝ³`.
  - Starobinsky (`:613-622`, `eq:phi-solution-starobinsky-c1`): `V(x) = α (1 - exp(-β x))²`,
    `starobinskyPhi`, `C^∞` smoothness of `Real.lambertW`, and 4D proper Codazzi witness.

## Formalization Notes

- `aff_inflation.tex:581, 585` (`eq:codazzi-S-parallel-R-phi`) prints
  `C V(φ) φ² + 3 h₀ V'(φ) φ' = 0` and `φ' + (C / (3 h₀)) (V(φ) / V'(φ)) φ² = 0` instead of
  `C V(φ) φ' + 3 h₀ V'(φ) = 0` and `φ' + (3 h₀ / C) (V'(φ) / V(φ)) = 0`. Disproved via
  `V(x) = exp(-x)`, `C = 3`, `h₀ = 1`, `g₀ = 1`, `φ(t) = t` at `t = 0` and `t = 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07312

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

/-! ### 1. Background Reduction, Ricci Nondegeneracy, and Quotient ODE -/

section BackgroundReduction

private lemma hasDerivAt_const_kappa_zero_g (g₀ h₀ t : ℝ) :
    HasDerivAt (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ))
      (2 * g₀ * h₀ * Real.exp (2 * h₀ * t)) t :=
  (((by simpa using (hasDerivAt_id' t).const_mul (2 * h₀) :
    HasDerivAt (fun τ : ℝ ↦ 2 * h₀ * τ) (2 * h₀) t).exp.const_mul g₀).congr_deriv (by ring))

private lemma deriv_const_kappa_zero_g (g₀ h₀ : ℝ) :
    deriv (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) = fun τ ↦ 2 * g₀ * h₀ * Real.exp (2 * h₀ * τ) :=
  funext fun τ ↦ (hasDerivAt_const_kappa_zero_g g₀ h₀ τ).deriv

private lemma deriv2_const_kappa_zero_g (g₀ h₀ t : ℝ) :
    deriv (deriv (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ))) t =
      4 * g₀ * h₀ ^ 2 * Real.exp (2 * h₀ * t) := by
  rw [deriv_const_kappa_zero_g]
  exact (((by simpa using (hasDerivAt_id' t).const_mul (2 * h₀) :
    HasDerivAt (fun τ : ℝ ↦ 2 * h₀ * τ) (2 * h₀) t).exp.const_mul
    (2 * g₀ * h₀)).congr_deriv (by ring)).deriv

/-- Repaired scalar-field ODE for Codazzi `S` with parallel constant-`h₀`, `κ = 0` Ricci
tensor: `C * V(φ(t)) * φ'(t) + 3 * h₀ * V'(φ(t)) = 0`. -/
def codazziParallelRScalarODE (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) : Prop :=
  C * V (φ t) * deriv φ t + 3 * h₀ * deriv V (φ t) = 0

theorem codazziParallelRScalarODE_def (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziParallelRScalarODE C h₀ V φ t ↔
      C * V (φ t) * deriv φ t + 3 * h₀ * deriv V (φ t) = 0 := Iff.rfl

@[simp, grind =]
theorem codazziParallelRScalarODE_iff (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziParallelRScalarODE C h₀ V φ t ↔
      C * V (φ t) * deriv φ t + 3 * h₀ * deriv V (φ t) = 0 := Iff.rfl

/-- Smooth covariant derivative instance for `cosmologicalConn 0` on the `h = h₀`,
`g = g₀ exp(2 h₀ t)` background over `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
theorem contMDiffCovariantDerivative_const_kappa_zero (g₀ h₀ : ℝ) :
    ContMDiffCovariantDerivative
      (cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S := EuclideanSpace ℝ (Fin 3)) 0
        (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀)) ∞ :=
  contMDiffCovariantDerivative_cosmologicalConn contDiff_const
    (contDiff_const.mul (contDiff_const.mul contDiff_id).exp) contDiff_const

private lemma euclidean3_riemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
  IsContMDiffRiemannianBundle.of_le le_top

/-- Background Ricci component identities and parallel-Ricci verification for `κ = 0`,
`h(t) = h₀`, and `g(t) = g₀ * exp(2 * h₀ * t)`. -/
theorem const_kappa_zero_ricci_components (g₀ h₀ t : ℝ) :
    let g : ℝ → ℝ := fun τ ↦ g₀ * Real.exp (2 * h₀ * τ);
    let h : ℝ → ℝ := fun _ ↦ h₀;
    -3 * (deriv h t + h t ^ 2) = -3 * h₀ ^ 2 ∧
      deriv g t + g t * h t + 2 * 0 = 3 * g₀ * h₀ * Real.exp (2 * h₀ * t) ∧
      parallelRicciODEs 0 g h t := by
  intro g h
  refine ⟨by simp [h], ?_, parallelRicciODEs_const_kappa_zero g₀ h₀ t⟩
  rw [show deriv g t = 2 * g₀ * h₀ * Real.exp (2 * h₀ * t) from
    congrFun (deriv_const_kappa_zero_g g₀ h₀) t]
  dsimp only [g, h]; ring

/-- Explicit global Ricci tensor and parallel-Ricci theorem on `ℝ × EuclideanSpace ℝ (Fin 3)`
for `κ = 0`, `h(t) = h₀`, and `g(t) = g₀ * exp(2 * h₀ * t)`. -/
theorem const_kappa_zero_ricci_euclidean3 (g₀ h₀ : ℝ) :
    let g : ℝ → ℝ := fun τ ↦ g₀ * Real.exp (2 * h₀ * τ);
    let h : ℝ → ℝ := fun _ ↦ h₀;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_const_kappa_zero g₀ h₀;
    (∀ (p : ℝ × EuclideanSpace ℝ (Fin 3))
        (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p),
      conn.ricciTensor p u v = (-3 * h₀ ^ 2) *
          (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
            tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
        (3 * g₀ * h₀ * Real.exp (2 * h₀ * p.1)) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2) ∧
    IsParallelBilin conn (fun p ↦ (conn.ricciTensor p).toContinuousBilinearMap) := by
  intro g h conn _
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  have hh : ContDiff ℝ ∞ h := contDiff_const
  let _ := euclidean3_riemannianBundle
  refine ⟨fun p u v ↦ ?_, (isParallelBilin_cosmologicalConn_ricci_iff hg hh (κ := 0)
    euclidean3_finrank euclidean3_ricciTensor).mpr (parallelRicciODEs_const_kappa_zero g₀ h₀)⟩
  obtain ⟨hc1, hc2, _⟩ := const_kappa_zero_ricci_components g₀ h₀ p.1
  rw [cosmologicalConn_ricciTensor_euclidean3 hg hh p u v, hc1,
    show deriv g p.1 + g p.1 * h p.1 = 3 * g₀ * h₀ * Real.exp (2 * h₀ * p.1) by linarith [hc2]]

/-- When `g₀ ≠ 0` and `h₀ ≠ 0`, the parallel `κ = 0` Ricci tensor on
`ℝ × EuclideanSpace ℝ (Fin 3)` is everywhere nondegenerate. -/
theorem const_kappa_zero_ricci_euclidean3_nondegenerate {g₀ h₀ : ℝ}
    (hg₀ : g₀ ≠ 0) (hh₀ : h₀ ≠ 0) :
    let g : ℝ → ℝ := fun τ ↦ g₀ * Real.exp (2 * h₀ * τ);
    let h : ℝ → ℝ := fun _ ↦ h₀;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_const_kappa_zero g₀ h₀;
    ∀ p : ℝ × EuclideanSpace ℝ (Fin 3),
      (conn.ricciTensor p).Nondegenerate ∧
      ∀ u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p,
        (∀ v, conn.ricciTensor p u v = 0) → u = 0 := by
  intro g h conn _ p
  have hRic_eq := (const_kappa_zero_ricci_euclidean3 g₀ h₀).1 p
  have hleft : ∀ u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p,
      (∀ v, conn.ricciTensor p u v = 0) → u = 0 := fun u hu ↦ by
    have hu1 := hu ((tangentSpaceProdEquiv p).symm ((tangentSpaceProdEquiv p u).1, 0))
    have hu2 := hu ((tangentSpaceProdEquiv p).symm (0, (tangentSpaceProdEquiv p u).2))
    rw [hRic_eq] at hu1 hu2
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, add_zero,
      map_zero, zero_add] at hu1 hu2
    refine (tangentSpaceProdEquiv p).injective (by
      rw [map_zero]
      exact Prod.ext ((tangentSpaceCastModel 𝓘(ℝ) p.1).injective (by
        rw [Prod.fst_zero, map_zero]
        exact mul_self_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh₀)) hu1)))
        (inner_self_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg₀) hh₀)
            (Real.exp_ne_zero _)) hu2)))
  refine ⟨⟨hleft, fun u hu ↦ hleft u fun v ↦ ?_⟩, hleft⟩
  have hsym := hu v; rw [hRic_eq] at hsym ⊢
  rwa [mul_comm (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1), real_inner_comm]

/-- Factored form of `codazziSODE` on the `κ = 0`, `h = h₀`, `g = g₀ exp(2 h₀ t)`
background. -/
theorem codazziSODE_parallel_R_const_iff (C g₀ h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t ↔
      g₀ * Real.exp (2 * h₀ * t) * deriv φ t *
        (C * V (φ t) * deriv φ t + 3 * h₀ * deriv V (φ t)) = 0 := by
  rw [codazziSODE_iff, deriv_const, deriv2_const_kappa_zero_g, deriv_const_kappa_zero_g]; ring_nf

/-- Nontrivial reduction (`g₀ ≠ 0`, `φ'(t) ≠ 0`) to `codazziParallelRScalarODE`. -/
theorem codazziSODE_parallel_R_const_nontrivial_iff {C g₀ h₀ : ℝ} {V φ : ℝ → ℝ} {t : ℝ}
    (hg₀ : g₀ ≠ 0) (hdφ : deriv φ t ≠ 0) :
    codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t ↔
      codazziParallelRScalarODE C h₀ V φ t := by
  rw [codazziSODE_parallel_R_const_iff, codazziParallelRScalarODE_iff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero (mul_ne_zero hg₀ (Real.exp_ne_zero _)) hdφ),
    fun h ↦ Or.inr h⟩

/-- Quotient form of `codazziParallelRScalarODE` when `C ≠ 0` and `V(φ(t)) ≠ 0`. -/
theorem codazziParallelRScalarODE_quotient_iff {C h₀ : ℝ} {V φ : ℝ → ℝ} {t : ℝ}
    (hC : C ≠ 0) (hV : V (φ t) ≠ 0) :
    codazziParallelRScalarODE C h₀ V φ t ↔
      deriv φ t + (3 * h₀ / C) * (deriv V (φ t) / V (φ t)) = 0 := by
  rw [codazziParallelRScalarODE_iff]
  have hid : C * V (φ t) * (deriv φ t + (3 * h₀ / C) * (deriv V (φ t) / V (φ t))) =
      C * V (φ t) * deriv φ t + 3 * h₀ * deriv V (φ t) := by field_simp [hC, hV]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by rw [hid, h])).resolve_left (mul_ne_zero hC hV),
    fun h ↦ by rw [← hid, h, mul_zero]⟩

/-- Combined nontrivial quotient equivalence for `codazziSODE` on the `κ = 0` parallel-Ricci
background. -/
theorem codazziSODE_parallel_R_const_quotient_iff {C g₀ h₀ : ℝ} {V φ : ℝ → ℝ} {t : ℝ}
    (hg₀ : g₀ ≠ 0) (hdφ : deriv φ t ≠ 0) (hC : C ≠ 0) (hV : V (φ t) ≠ 0) :
    codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t ↔
      deriv φ t + (3 * h₀ / C) * (deriv V (φ t) / V (φ t)) = 0 :=
  (codazziSODE_parallel_R_const_nontrivial_iff hg₀ hdφ).trans
    (codazziParallelRScalarODE_quotient_iff hC hV)

/-- Trivial branch (`φ'(t) = 0`): `codazziSODE` holds identically on the `κ = 0`
parallel-Ricci background. -/
theorem codazziSODE_parallel_R_const_trivial (C g₀ h₀ : ℝ) (V φ : ℝ → ℝ) {t : ℝ}
    (hdφ : deriv φ t = 0) :
    codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t := by
  rw [codazziSODE_parallel_R_const_iff, hdφ]; ring

private lemma codazziParallelR_beta_deriv_sub {C g₀ h₀ : ℝ} {V φ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hV : DifferentiableAt ℝ V (φ t)) (hV_ne : V (φ t) ≠ 0)
    (hode : codazziParallelRScalarODE C h₀ V φ t) :
    let g : ℝ → ℝ := fun τ ↦ g₀ * Real.exp (2 * h₀ * τ);
    let h : ℝ → ℝ := fun _ ↦ h₀;
    HasDerivAt (scalarFieldBeta V φ g h 0) (2 * h₀ * scalarFieldBeta V φ g h 0 t +
      C * g₀ * Real.exp (2 * h₀ * t) * deriv φ t ^ 2 / V (φ t)) t := by
  intro g h
  have hnum_eq : (fun τ ↦ deriv g τ + g τ * h τ + 2 * 0) =
      fun τ ↦ 3 * g₀ * h₀ * Real.exp (2 * h₀ * τ) := funext fun τ ↦ by
    rw [deriv_const_kappa_zero_g]; dsimp only [g, h]; ring
  have hnum : HasDerivAt (fun τ ↦ deriv g τ + g τ * h τ + 2 * 0)
      (6 * g₀ * h₀ ^ 2 * Real.exp (2 * h₀ * t)) t := by
    rw [hnum_eq]
    exact (((by simpa using (hasDerivAt_id' t).const_mul (2 * h₀) :
      HasDerivAt (fun τ : ℝ ↦ 2 * h₀ * τ) (2 * h₀) t).exp.const_mul
      (3 * g₀ * h₀)).congr_deriv (by ring))
  rw [scalarFieldBeta_def]
  refine (hnum.fun_div (hV.hasDerivAt.comp t hφ.hasDerivAt :
    HasDerivAt (fun τ ↦ V (φ τ)) (deriv V (φ t) * deriv φ t) t) hV_ne).congr_deriv ?_
  dsimp only [Function.comp_apply]; rw [congrFun hnum_eq t]
  rw [show 6 * g₀ * h₀ ^ 2 * Real.exp (2 * h₀ * t) * V (φ t) -
      3 * g₀ * h₀ * Real.exp (2 * h₀ * t) * (deriv V (φ t) * deriv φ t) =
      6 * g₀ * h₀ ^ 2 * Real.exp (2 * h₀ * t) * V (φ t) -
      g₀ * Real.exp (2 * h₀ * t) * (3 * h₀ * deriv V (φ t)) * deriv φ t by ring,
    show 3 * h₀ * deriv V (φ t) = -(C * V (φ t) * deriv φ t) by
      linarith [(codazziParallelRScalarODE_iff C h₀ V φ t).mp hode]]
  field_simp [hV_ne]; ring

private lemma exists_euclidean3_nonzero_tangent (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ e₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y, inner ℝ e₂ e₂ ≠ 0 := by
  have hpos : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).toLinearEquiv.finrank_eq,
      euclidean3_finrank]; norm_num
  have _ : Nontrivial (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
    (Module.finrank_pos_iff (R := ℝ) (M := TangentSpace _ y)).mp hpos
  obtain ⟨e₂, he₂⟩ := exists_ne (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
  exact ⟨e₂, inner_self_ne_zero.mpr he₂⟩

private lemma derivBilinearTensor_scalarFieldBilin_ne_zero_of_codazziParallelR
    {C g₀ h₀ : ℝ} {V φ : ℝ → ℝ} {t : ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : ContDiff ℝ ∞ φ) (hV_ne : ∀ τ, V (φ τ) ≠ 0)
    (hC : C ≠ 0) (hg₀ : g₀ ≠ 0) (hdφ : deriv φ t ≠ 0)
    (hode : codazziParallelRScalarODE C h₀ V φ t) (y : EuclideanSpace ℝ (Fin 3)) :
    let g : ℝ → ℝ := fun τ ↦ g₀ * Real.exp (2 * h₀ * τ);
    let h : ℝ → ℝ := fun _ ↦ h₀;
    (cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S := EuclideanSpace ℝ (Fin 3)) 0 g h).derivBilinearTensor
      (scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) C V φ g h 0) (t, y) ≠ 0 := by
  intro g h hzero
  have hα := contDiff_scalarFieldAlpha (C := C) (h := h) hV hφ contDiff_const hV_ne
  have hβ := contDiff_scalarFieldBeta (κ := 0) (g := g) (h := h) hV hφ
    (contDiff_const.mul (contDiff_const.mul contDiff_id).exp) contDiff_const hV_ne
  obtain ⟨e₂, he₂⟩ := exists_euclidean3_nonzero_tangent y
  let e₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (t, y) :=
    (tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0)
  let s₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (t, y) :=
    (tangentSpaceProdEquiv (t, y)).symm (0, e₂)
  have hval := congrArg (fun T ↦ T s₀ s₀ e₀) hzero
  rw [scalarFieldBilin_def,
    derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ (t, y) s₀ s₀ e₀] at hval
  simp only [e₀, s₀, ContinuousLinearEquiv.apply_symm_apply, map_zero, inner_zero_right,
    mul_zero, add_zero, zero_add, sub_zero, one_mul, mul_one, zero_apply] at hval
  have hd_zero := eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ hval
  rw [(codazziParallelR_beta_deriv_sub (g₀ := g₀) (hφ.contDiffAt.differentiableAt (by simp))
    (hV.contDiffAt.differentiableAt (by simp)) (hV_ne t) hode).deriv] at hd_zero
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC hg₀) (Real.exp_ne_zero _))
    (pow_ne_zero 2 hdφ)) (hV_ne t) (by linear_combination hd_zero)

end BackgroundReduction

/-! ### 2. Case 1 Errata Disproofs (`eq:codazzi-S-parallel-R-phi`) -/

section PrintedErrata

/-- Literal printed equation at `aff_inflation.tex:581`:
`C * V(φ(t)) * φ(t)² + 3 * h₀ * V'(φ(t)) * φ'(t) = 0`. -/
def codazziParallelRPrintedEq1 (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) : Prop :=
  C * V (φ t) * φ t ^ 2 + 3 * h₀ * deriv V (φ t) * deriv φ t = 0

theorem codazziParallelRPrintedEq1_def (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziParallelRPrintedEq1 C h₀ V φ t ↔
      C * V (φ t) * φ t ^ 2 + 3 * h₀ * deriv V (φ t) * deriv φ t = 0 := Iff.rfl

@[simp, grind =]
theorem codazziParallelRPrintedEq1_iff (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziParallelRPrintedEq1 C h₀ V φ t ↔
      C * V (φ t) * φ t ^ 2 + 3 * h₀ * deriv V (φ t) * deriv φ t = 0 := Iff.rfl

/-- Literal printed equation `eq:codazzi-S-parallel-R-phi` (`aff_inflation.tex:585`):
`φ'(t) + (C / (3 * h₀)) * (V(φ(t)) / V'(φ(t))) * φ(t)² = 0`. -/
def codazziParallelRPrintedEq2 (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv φ t + (C / (3 * h₀)) * (V (φ t) / deriv V (φ t)) * φ t ^ 2 = 0

theorem codazziParallelRPrintedEq2_def (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziParallelRPrintedEq2 C h₀ V φ t ↔
      deriv φ t + (C / (3 * h₀)) * (V (φ t) / deriv V (φ t)) * φ t ^ 2 = 0 := Iff.rfl

@[simp, grind =]
theorem codazziParallelRPrintedEq2_iff (C h₀ : ℝ) (V φ : ℝ → ℝ) (t : ℝ) :
    codazziParallelRPrintedEq2 C h₀ V φ t ↔
      deriv φ t + (C / (3 * h₀)) * (V (φ t) / deriv V (φ t)) * φ t ^ 2 = 0 := Iff.rfl

private lemma deriv_neg_exp (x : ℝ) : deriv (fun y : ℝ ↦ Real.exp (-y)) x = -Real.exp (-x) :=
  ((hasDerivAt_neg x).exp.congr_deriv (by ring)).deriv

/-- **Erratum residuals at `t = 0` for `aff_inflation.tex:581, 585`**:
for `V(x) = exp(-x)`, `C = 3`, `h₀ = 1`, `φ(t) = t`, the printed LHSs evaluate to `-3` and `1`.
-/
theorem codazziParallelR_printed_eqs_residuals_at_zero :
    let V : ℝ → ℝ := fun x ↦ Real.exp (-x); let φ : ℝ → ℝ := fun t ↦ t;
    (3 * V (φ 0) * φ 0 ^ 2 + 3 * 1 * deriv V (φ 0) * deriv φ 0 = -3) ∧
      (deriv φ 0 + (3 / (3 * 1)) * (V (φ 0) / deriv V (φ 0)) * φ 0 ^ 2 = 1) := by
  intro V φ
  rw [show deriv V (φ 0) = -Real.exp (-0) from deriv_neg_exp (φ 0),
    show deriv φ 0 = 1 from (hasDerivAt_id' 0).deriv]
  simp only [φ, V, neg_zero, Real.exp_zero]; norm_num

/-- **Erratum disproof for `aff_inflation.tex:581, 585` (`eq:codazzi-S-parallel-R-phi`)**:
with `V(x) = exp(-x)`, `C = 3`, `h₀ = 1`, `g₀ = 1`, `φ(t) = t`, all field equations,
parallel Ricci, Codazzi `S` on `ℝ × ℝ³`, and `codazziParallelRScalarODE` hold globally, while
both printed equations fail at both `t = 0` and `t = 2` (`φ(2) = 2 ≠ 0`). -/
theorem not_codazziParallelR_printed_eqs :
    let V : ℝ → ℝ := fun x ↦ Real.exp (-x); let φ : ℝ → ℝ := fun t ↦ t;
    let g : ℝ → ℝ := fun τ ↦ 1 * Real.exp (2 * 1 * τ); let h : ℝ → ℝ := fun _ ↦ 1;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_const_kappa_zero 1 1;
    (∀ t, parallelRicciODEs 0 g h t) ∧ (∀ t, codazziSODE 3 0 V φ g h t) ∧
    IsParallelBilin conn (fun p ↦ (conn.ricciTensor p).toContinuousBilinearMap) ∧
    IsCodazziBilin conn (scalarFieldBilin 3 V φ g h 0) ∧
    (∀ t, codazziParallelRScalarODE 3 1 V φ t) ∧
    ¬ codazziParallelRPrintedEq1 3 1 V φ 0 ∧ ¬ codazziParallelRPrintedEq2 3 1 V φ 0 ∧
    φ 2 ≠ 0 ∧
    ¬ codazziParallelRPrintedEq1 3 1 V φ 2 ∧ ¬ codazziParallelRPrintedEq2 3 1 V φ 2 := by
  intro V φ g h conn _
  have hdV (x : ℝ) : deriv V x = -Real.exp (-x) := deriv_neg_exp x
  have hdφ (t : ℝ) : deriv φ t = 1 := (hasDerivAt_id' t).deriv
  have hode : ∀ t, codazziParallelRScalarODE 3 1 V φ t := fun t ↦ by
    rw [codazziParallelRScalarODE_iff, hdV, hdφ]; dsimp only [V, φ]; ring
  have hcod : ∀ t, codazziSODE 3 0 V φ g h t := fun t ↦
    (codazziSODE_parallel_R_const_nontrivial_iff one_ne_zero
      (by rw [hdφ t]; exact one_ne_zero)).mpr (hode t)
  let _ := euclidean3_riemannianBundle
  refine ⟨parallelRicciODEs_const_kappa_zero 1 1, hcod, (const_kappa_zero_ricci_euclidean3 1 1).2,
    (isCodazziBilin_scalarFieldBilin_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) (by rw [euclidean3_finrank]; norm_num)
      contDiff_id.neg.exp contDiff_id
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp) contDiff_const
      (fun t ↦ Real.exp_ne_zero _)).2 hcod, hode,
    fun h1 ↦ by rw [codazziParallelRPrintedEq1_iff] at h1; linarith
      [codazziParallelR_printed_eqs_residuals_at_zero.1],
    fun h2 ↦ by rw [codazziParallelRPrintedEq2_iff] at h2; linarith
      [codazziParallelR_printed_eqs_residuals_at_zero.2],
    by norm_num [φ], ?_, ?_⟩
  · rw [codazziParallelRPrintedEq1_iff, hdV, hdφ]; dsimp only [V, φ]
    rw [show 3 * Real.exp (-2) * (2 : ℝ) ^ 2 + 3 * 1 * (-Real.exp (-2)) * 1 =
      9 * Real.exp (-2) by ring]
    exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  · rw [codazziParallelRPrintedEq2_iff, hdV, hdφ]; dsimp only [V, φ]
    rw [show Real.exp (-2) / (-Real.exp (-2)) = -1 by field_simp [Real.exp_ne_zero (-2)]]; norm_num

end PrintedErrata

/-! ### 3. Power-Law Potential (`eq:phi-solution-power-law-c1`) -/

section PowerLawPotential

/-- Derivative of the power-law scalar solution `φ(t) = s * √(2 φ₀ - 6 n h₀ t / C)` wherever
the radicand is positive. -/
theorem hasDerivAt_powerLawPhi {C φ₀ h₀ s t : ℝ} {n : ℕ}
    (hC : C ≠ 0) (hs : s = 1 ∨ s = -1) (hrad : 0 < 2 * φ₀ - 6 * (n : ℝ) * h₀ * t / C) :
    let rad : ℝ → ℝ := fun τ ↦ 2 * φ₀ - 6 * (n : ℝ) * h₀ * τ / C;
    let φ : ℝ → ℝ := fun τ ↦ s * Real.sqrt (rad τ);
    HasDerivAt φ (-(3 * (n : ℝ) * h₀ / (C * φ t))) t := by
  intro rad φ
  have hrad_d : HasDerivAt rad (-(6 * (n : ℝ) * h₀ / C)) t :=
    ((by simpa using (hasDerivAt_id' t).const_mul (6 * (n : ℝ) * h₀ / C) :
      HasDerivAt (fun τ ↦ 6 * (n : ℝ) * h₀ / C * τ) (6 * (n : ℝ) * h₀ / C) t).const_sub
      (2 * φ₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by dsimp [rad]; ring)
  refine ((hrad_d.sqrt hrad.ne').const_mul s).congr_deriv ?_
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  dsimp only [φ]
  rw [show s * (-(6 * (n : ℝ) * h₀ / C) / (2 * Real.sqrt (rad t))) =
      -(3 * (n : ℝ) * h₀ * s ^ 2 / (C * (s * Real.sqrt (rad t)))) by
    field_simp [hC, hs_ne, (Real.sqrt_pos.mpr hrad).ne']; ring, hs2, mul_one]

/-- **Power-law potential solution (`eq:phi-solution-power-law-c1`)**:
for `V(x) = α xⁿ` (`n ≥ 1`, `α ≠ 0`) and `C ≠ 0`, `φ(t) = s √(2 φ₀ - 6 n h₀ t / C)` solves
the power-law ODE `φ' + 3 n h₀ / (C φ) = 0`, `codazziParallelRScalarODE`, and `codazziSODE`
wherever `0 < 2 φ₀ - 6 n h₀ t / C`. -/
theorem powerLaw_codazziParallelR_sol {α C φ₀ h₀ g₀ s t : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hα : α ≠ 0) (hC : C ≠ 0) (hs : s = 1 ∨ s = -1)
    (hrad : 0 < 2 * φ₀ - 6 * (n : ℝ) * h₀ * t / C) :
    let V : ℝ → ℝ := fun x ↦ α * x ^ n;
    let φ : ℝ → ℝ := fun τ ↦ s * Real.sqrt (2 * φ₀ - 6 * (n : ℝ) * h₀ * τ / C);
    HasDerivAt φ (-(3 * (n : ℝ) * h₀ / (C * φ t))) t ∧
      deriv φ t + 3 * (n : ℝ) * h₀ / (C * φ t) = 0 ∧
      V (φ t) ≠ 0 ∧ codazziParallelRScalarODE C h₀ V φ t ∧
      codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t := by
  intro V φ
  have hd : HasDerivAt φ (-(3 * (n : ℝ) * h₀ / (C * φ t))) t :=
    hasDerivAt_powerLawPhi (C := C) (φ₀ := φ₀) (h₀ := h₀) hC hs hrad
  have hφ_ne : φ t ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
    (Real.sqrt_pos.mpr hrad).ne'
  have hode : codazziParallelRScalarODE C h₀ V φ t := by
    rw [codazziParallelRScalarODE_iff, hd.deriv,
      show deriv V (φ t) = α * ((n : ℝ) * φ t ^ (n - 1)) from
        ((hasDerivAt_pow n (φ t)).const_mul α).deriv]
    dsimp only [V]
    rw [show φ t ^ n = φ t ^ (n - 1) * φ t by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]]
    field_simp [hC, hφ_ne]; ring
  refine ⟨hd, by rw [hd.deriv]; ring, mul_ne_zero hα (pow_ne_zero n hφ_ne), hode, ?_⟩
  rw [codazziSODE_parallel_R_const_iff, (codazziParallelRScalarODE_iff _ _ _ _ _).mp hode]; ring

/-- **Finite-time vanishing (`aff_inflation.tex:601`)**:
for `φ₀ > 0`, `C > 0`, `n ≥ 1`, `h₀ > 0`, `φ(t) = s √(2 φ₀ - 6 n h₀ t / C)` remains nonzero
on `(-∞, T)` where `T = C φ₀ / (3 n h₀) > 0`, vanishes at `T`, and tends to `0` as
`t → T⁻`. -/
theorem powerLaw_finite_time_vanishing {φ₀ C h₀ s : ℝ} {n : ℕ}
    (hφ₀ : 0 < φ₀) (hC : 0 < C) (hn : 1 ≤ n) (hh₀ : 0 < h₀) (hs : s = 1 ∨ s = -1) :
    let rad : ℝ → ℝ := fun τ ↦ 2 * φ₀ - 6 * (n : ℝ) * h₀ * τ / C;
    let φ : ℝ → ℝ := fun τ ↦ s * Real.sqrt (rad τ);
    let T : ℝ := C * φ₀ / (3 * (n : ℝ) * h₀);
    0 < T ∧ (∀ t < T, 0 < rad t ∧ φ t ≠ 0) ∧ φ T = 0 ∧ Filter.Tendsto φ (𝓝[<] T) (𝓝 0) := by
  intro rad φ T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hφ_T : φ T = 0 := by
    simp [φ, show rad T = 0 by dsimp [rad, T]; field_simp [hC.ne', hn_pos.ne', hh₀.ne']; ring]
  have hcont : Continuous φ := continuous_const.mul
    (continuous_const.sub ((continuous_const.mul continuous_id).div_const C)).sqrt
  refine ⟨div_pos (mul_pos hC hφ₀) (mul_pos (mul_pos (by norm_num) hn_pos) hh₀),
    fun t ht ↦ ?_, hφ_T, ?_⟩
  · have hrad_t : 0 < rad t := by
      rw [show rad t = 6 * (n : ℝ) * h₀ / C * (T - t) by
        dsimp only [rad, T]; field_simp [hC.ne', hn_pos.ne', hh₀.ne']; ring]
      exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num) hn_pos) hh₀) hC) (sub_pos.mpr ht)
    exact ⟨hrad_t, mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
      (Real.sqrt_pos.mpr hrad_t).ne'⟩
  · simpa only [hφ_T] using (hcont.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds

end PowerLawPotential

/-! ### 4. Quintessence Potential (`eq:phi-solution-quintessence-c1`) -/

section QuintessencePotential

/-- **Quintessence solution (`eq:phi-solution-quintessence-c1`)**:
for `V(x) = α exp(-β x)` and `C ≠ 0`, `φ(t) = φ₀ + (3 β h₀ / C) t` is globally smooth and
solves `φ' - 3 β h₀ / C = 0`, `codazziParallelRScalarODE`, and `codazziSODE`. -/
theorem quintessence_codazziParallelR_sol {α β C φ₀ h₀ g₀ : ℝ} (hC : C ≠ 0) :
    let V : ℝ → ℝ := fun x ↦ α * Real.exp (-β * x);
    let φ : ℝ → ℝ := fun t ↦ φ₀ + (3 * β * h₀ / C) * t;
    ContDiff ℝ ∞ φ ∧
      ∀ t, deriv φ t - 3 * β * h₀ / C = 0 ∧
        codazziParallelRScalarODE C h₀ V φ t ∧
        codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t := by
  intro V φ
  refine ⟨contDiff_const.add (contDiff_const.mul contDiff_id), fun t ↦ ?_⟩
  have hdφ : deriv φ t = 3 * β * h₀ / C :=
    ((((hasDerivAt_id' t).const_mul (3 * β * h₀ / C)).const_add φ₀).congr_deriv
      (by ring)).deriv
  have hode : codazziParallelRScalarODE C h₀ V φ t := by
    rw [codazziParallelRScalarODE_iff, hdφ,
      show deriv V (φ t) = α * (-β * Real.exp (-β * φ t)) from
        (((by simpa using (hasDerivAt_id' (φ t)).const_mul (-β) :
          HasDerivAt (fun x : ℝ ↦ -β * x) (-β) (φ t)).exp.const_mul α).congr_deriv
          (by ring)).deriv]
    dsimp only [V]; field_simp [hC]; ring
  exact ⟨by rw [hdφ]; ring, hode, by
    rw [codazziSODE_parallel_R_const_iff, (codazziParallelRScalarODE_iff _ _ _ _ _).mp hode]; ring⟩

/-- **Global 4D quintessence manifold theorem on `ℝ × EuclideanSpace ℝ (Fin 3)`**:
for `α ≠ 0` and `C ≠ 0`, `ricciTensor` is parallel and `scalarFieldBilin` is Codazzi
everywhere. Moreover, when `β ≠ 0`, `g₀ ≠ 0`, `h₀ ≠ 0`, `scalarFieldBilin` is nonzero and
non-parallel (`β_S'(0) - 2 h₀ β_S(0) ≠ 0`, valid even when `C = -3 β²` makes `α_S = 0`). -/
theorem quintessence_codazziParallelR_4d {α β C φ₀ h₀ g₀ : ℝ} (hα : α ≠ 0) (hC : C ≠ 0) :
    let V : ℝ → ℝ := fun x ↦ α * Real.exp (-β * x);
    let φ : ℝ → ℝ := fun t ↦ φ₀ + (3 * β * h₀ / C) * t;
    let g : ℝ → ℝ := fun τ ↦ g₀ * Real.exp (2 * h₀ * τ); let h : ℝ → ℝ := fun _ ↦ h₀;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_const_kappa_zero g₀ h₀;
    IsParallelBilin conn (fun p ↦ (conn.ricciTensor p).toContinuousBilinearMap) ∧
    IsCodazziBilin conn (scalarFieldBilin C V φ g h 0) ∧
    (β ≠ 0 → g₀ ≠ 0 → h₀ ≠ 0 →
      scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (S := EuclideanSpace ℝ (Fin 3)) C V φ g h 0 ≠ 0 ∧
      ¬ IsParallelBilin conn (scalarFieldBilin C V φ g h 0)) := by
  intro V φ g h conn _
  obtain ⟨hφ_cd, hsol⟩ := quintessence_codazziParallelR_sol (α := α) (β := β)
    (φ₀ := φ₀) (h₀ := h₀) (g₀ := g₀) hC
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  have hV_ne : ∀ t, V (φ t) ≠ 0 := fun t ↦ mul_ne_zero hα (Real.exp_ne_zero _)
  have hdim1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [euclidean3_finrank]; norm_num
  let _ := euclidean3_riemannianBundle
  refine ⟨(const_kappa_zero_ricci_euclidean3 g₀ h₀).2,
    (isCodazziBilin_scalarFieldBilin_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) hdim1 hV_cd hφ_cd
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp) contDiff_const hV_ne).2
      (fun t ↦ (hsol t).2.2),
    fun hβ hg₀ hh₀ ↦ ⟨fun hzero ↦ ?_, fun hpar ↦ ?_⟩⟩
  · have hric2 := (const_kappa_zero_ricci_components g₀ h₀ 0).2.1
    rw [((vanishingSODEs_iff C 0 φ g h 0).mp ((scalarFieldBilin_eq_zero_iff_vanishingSODEs
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3)) hdim1 hV_ne).1
      hzero 0)).2] at hric2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg₀) hh₀)
      (Real.exp_ne_zero _) hric2.symm
  · exact derivBilinearTensor_scalarFieldBilin_ne_zero_of_codazziParallelR hV_cd hφ_cd hV_ne
      hC hg₀ (by rw [eq_of_sub_eq_zero (hsol 0).1]; exact
        div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) hh₀) hC)
      (hsol 0).2.1 (0 : EuclideanSpace ℝ (Fin 3))
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).mp hpar _)

/-- Concrete numeric 4D quintessence witness (`α = 1, β = 1, C = 3, h₀ = 1, g₀ = 1, φ₀ = 0`):
`ricciTensor` is parallel and `scalarFieldBilin` is a proper nonzero Codazzi tensor. -/
theorem quintessence_codazziParallelR_witness :
    let V : ℝ → ℝ := fun x ↦ 1 * Real.exp (-1 * x);
    let φ : ℝ → ℝ := fun t ↦ 0 + (3 * 1 * 1 / 3) * t;
    let g : ℝ → ℝ := fun τ ↦ 1 * Real.exp (2 * 1 * τ); let h : ℝ → ℝ := fun _ ↦ 1;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_const_kappa_zero 1 1;
    IsParallelBilin conn (fun p ↦ (conn.ricciTensor p).toContinuousBilinearMap) ∧
    IsCodazziBilin conn (scalarFieldBilin 3 V φ g h 0) ∧
    scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 3 V φ g h 0 ≠ 0 ∧
    ¬ IsParallelBilin conn (scalarFieldBilin 3 V φ g h 0) := by
  have hmain := quintessence_codazziParallelR_4d (α := 1) (β := 1) (C := 3)
    (φ₀ := 0) (h₀ := 1) (g₀ := 1) one_ne_zero (by norm_num)
  exact ⟨hmain.1, hmain.2.1, hmain.2.2 one_ne_zero one_ne_zero one_ne_zero⟩

end QuintessencePotential

/-! ### 5. Starobinsky Potential (`eq:phi-solution-starobinsky-c1`) -/

section StarobinskyPotential

/-- Exact Lambert `W₀` solution for the Starobinsky potential
(`eq:phi-solution-starobinsky-c1`, `aff_inflation.tex:619`):
`φ(t) = -C₁ - (1 / β) * W₀(-exp(β * (6 β h₀ / C * t - C₁))) + (6 β h₀ / C) * t`. -/
def starobinskyPhi (C h₀ β C₁ t : ℝ) : ℝ :=
  -C₁ - (1 / β) * Real.lambertW (-Real.exp (β * (6 * β * h₀ / C * t - C₁))) +
    6 * β * h₀ / C * t

theorem starobinskyPhi_def :
    starobinskyPhi = fun C h₀ β C₁ t ↦
      -C₁ - (1 / β) * Real.lambertW (-Real.exp (β * (6 * β * h₀ / C * t - C₁))) +
        6 * β * h₀ / C * t := by rfl

@[simp, grind =]
theorem starobinskyPhi_apply (C h₀ β C₁ t : ℝ) :
    starobinskyPhi C h₀ β C₁ t =
      -C₁ - (1 / β) * Real.lambertW (-Real.exp (β * (6 * β * h₀ / C * t - C₁))) +
        6 * β * h₀ / C * t := by rfl

/-- Domain bounds and exponential identity for `starobinskyPhi`: when `β ≠ 0` and
`u = β * (6 β h₀ / C * t - C₁) < -1`, `-exp(u) ∈ (-exp(-1), 0)` and
`exp(β * starobinskyPhi C h₀ β C₁ t) = -W₀(-exp(u)) ∈ (0, 1)`. -/
theorem starobinskyPhi_exp_mem_Ioo {C h₀ β C₁ t : ℝ} (hβ : β ≠ 0)
    (hu : β * (6 * β * h₀ / C * t - C₁) < -1) :
    let z := -Real.exp (β * (6 * β * h₀ / C * t - C₁));
    -Real.exp (-1) < z ∧ z < 0 ∧
      Real.exp (β * starobinskyPhi C h₀ β C₁ t) = -Real.lambertW z ∧
      Real.exp (β * starobinskyPhi C h₀ β C₁ t) ∈ Set.Ioo 0 1 ∧
      1 + Real.lambertW z ≠ 0 := by
  intro z
  have hz_lt : z < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hz_gt : -Real.exp (-1) < z := neg_lt_neg (Real.exp_lt_exp.mpr hu)
  have hW_gt : -1 < Real.lambertW z := Real.lambertW_neg_one_lt hz_gt
  have hW_lt : Real.lambertW z < 0 := by
    by_contra hge; push Not at hge; linarith [(Real.lambertW_nonneg_iff hz_gt.le).mp hge]
  have hmul : Real.lambertW z * Real.exp (Real.lambertW z) = z := Real.lambertW_mul_exp hz_gt.le
  have hexp_eq : Real.exp (β * starobinskyPhi C h₀ β C₁ t) = -Real.lambertW z := by
    rw [show β * starobinskyPhi C h₀ β C₁ t =
        β * (6 * β * h₀ / C * t - C₁) - Real.lambertW z by
          rw [starobinskyPhi_apply]; dsimp only [z]; field_simp [hβ]; ring, Real.exp_sub,
      show Real.exp (β * (6 * β * h₀ / C * t - C₁)) =
        (-Real.lambertW z) * Real.exp (Real.lambertW z) by
          have : z = -Real.exp (β * (6 * β * h₀ / C * t - C₁)) := rfl; linarith,
      mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  refine ⟨hz_gt, hz_lt, hexp_eq,
    by rw [hexp_eq]; exact ⟨neg_pos.mpr hW_lt, by linarith⟩, by linarith⟩

/-- Nonvanishing of the Starobinsky potential along `starobinskyPhi` when `α ≠ 0, β ≠ 0` and
`β * (6 β h₀ / C * t - C₁) < -1`. -/
theorem starobinskyPotential_ne_zero {α C h₀ β C₁ t : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hu : β * (6 * β * h₀ / C * t - C₁) < -1) :
    α * (1 - Real.exp (-β * starobinskyPhi C h₀ β C₁ t)) ^ 2 ≠ 0 := by
  obtain ⟨_, _, _, hmem, _⟩ := starobinskyPhi_exp_mem_Ioo (C := C) (h₀ := h₀) (C₁ := C₁) hβ hu
  rw [show -β * starobinskyPhi C h₀ β C₁ t = -(β * starobinskyPhi C h₀ β C₁ t) by ring,
    Real.exp_neg] at *
  exact mul_ne_zero hα (pow_ne_zero 2 (sub_ne_zero.mpr (one_lt_inv_iff₀.mpr hmem).ne))

/-- Derivative of `starobinskyPhi`:
`HasDerivAt (starobinskyPhi C h₀ β C₁) (-(6 β h₀ / (C * (exp(β φ(t)) - 1)))) t`. -/
theorem hasDerivAt_starobinskyPhi {C h₀ β C₁ t : ℝ} (hβ : β ≠ 0) (hC : C ≠ 0)
    (hu : β * (6 * β * h₀ / C * t - C₁) < -1) :
    HasDerivAt (starobinskyPhi C h₀ β C₁)
      (-(6 * β * h₀ / (C * (Real.exp (β * starobinskyPhi C h₀ β C₁ t) - 1)))) t := by
  let u : ℝ → ℝ := fun τ ↦ β * (6 * β * h₀ / C * τ - C₁)
  let z : ℝ → ℝ := fun τ ↦ -Real.exp (u τ)
  obtain ⟨hz_gt, hz_lt, hexp_eq, _, h1W⟩ :=
    starobinskyPhi_exp_mem_Ioo (C := C) (h₀ := h₀) (C₁ := C₁) hβ hu
  have hz_ne : z t ≠ 0 := hz_lt.ne
  have h1W' : 1 + Real.lambertW (z t) ≠ 0 := h1W
  have hm : HasDerivAt (fun τ ↦ 6 * β * h₀ / C * τ) (6 * β * h₀ / C) t := by
    simpa using (hasDerivAt_id' t).const_mul (6 * β * h₀ / C)
  have hu_d : HasDerivAt u (6 * β ^ 2 * h₀ / C) t :=
    ((hm.sub_const C₁).const_mul β).congr_deriv (by ring)
  have hz_d : HasDerivAt z (z t * (6 * β ^ 2 * h₀ / C)) t :=
    ((hu_d.exp).neg).congr_deriv (by dsimp only [z]; ring)
  have hW_d : HasDerivAt Real.lambertW
      (Real.lambertW (z t) / (z t * (1 + Real.lambertW (z t)))) (z t) :=
    Real.hasDerivAt_lambertW_of_ne_zero hz_gt hz_lt.ne
  have hWz_d : HasDerivAt (fun τ ↦ Real.lambertW (z τ))
      (Real.lambertW (z t) / (1 + Real.lambertW (z t)) * (6 * β ^ 2 * h₀ / C)) t :=
    (hW_d.comp t hz_d).congr_deriv (by field_simp [hz_ne, h1W'])
  have hφ_d : HasDerivAt (fun τ ↦ (-C₁ + 6 * β * h₀ / C * τ) - (1 / β) * Real.lambertW (z τ))
      (6 * β * h₀ / C - (1 / β) *
        (Real.lambertW (z t) / (1 + Real.lambertW (z t)) * (6 * β ^ 2 * h₀ / C))) t :=
    (hm.const_add (-C₁)).sub (hWz_d.const_mul (1 / β))
  rw [show (fun τ ↦ (-C₁ + 6 * β * h₀ / C * τ) - (1 / β) * Real.lambertW (z τ)) =
      starobinskyPhi C h₀ β C₁ from funext fun τ ↦ by
        rw [starobinskyPhi_apply]; dsimp only [z, u]; ring] at hφ_d
  refine hφ_d.congr_deriv ?_
  rw [show Real.exp (β * starobinskyPhi C h₀ β C₁ t) - 1 = -(1 + Real.lambertW (z t)) by
    rw [hexp_eq]; ring]
  field_simp [hβ, hC, h1W']; ring

/-- **Starobinsky potential solution (`eq:phi-solution-starobinsky-c1`)**:
for `V(x) = α (1 - exp(-β x))²`, `α ≠ 0, β ≠ 0, C ≠ 0`, and `β (6 β h₀ / C * t - C₁) < -1`,
`starobinskyPhi` solves `C (exp(β φ) - 1) φ' + 6 β h₀ = 0`, `codazziParallelRScalarODE`, and
`codazziSODE`. -/
theorem starobinsky_codazziParallelR_sol {α C h₀ g₀ β C₁ t : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hC : C ≠ 0) (hu : β * (6 * β * h₀ / C * t - C₁) < -1) :
    let V : ℝ → ℝ := fun x ↦ α * (1 - Real.exp (-β * x)) ^ 2;
    let φ : ℝ → ℝ := starobinskyPhi C h₀ β C₁;
    V (φ t) ≠ 0 ∧ C * (Real.exp (β * φ t) - 1) * deriv φ t + 6 * β * h₀ = 0 ∧
      codazziParallelRScalarODE C h₀ V φ t ∧
      codazziSODE C 0 V φ (fun τ ↦ g₀ * Real.exp (2 * h₀ * τ)) (fun _ ↦ h₀) t := by
  intro V φ
  have hdφ := hasDerivAt_starobinskyPhi (C := C) (h₀ := h₀) (C₁ := C₁) hβ hC hu
  obtain ⟨_, _, _, hmem, _⟩ := starobinskyPhi_exp_mem_Ioo (C := C) (h₀ := h₀) (C₁ := C₁) hβ hu
  have hexp_sub_ne : Real.exp (β * starobinskyPhi C h₀ β C₁ t) - 1 ≠ 0 := sub_ne_zero.mpr hmem.2.ne
  have hdV : deriv V (φ t) =
      α * (2 * (1 - Real.exp (-β * φ t)) * (β * Real.exp (-β * φ t))) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-β * x)) (β * Real.exp (-β * φ t)) (φ t) :=
      ((by simpa using (hasDerivAt_id' (φ t)).const_mul (-β) :
        HasDerivAt (fun x : ℝ ↦ -β * x) (-β) (φ t)).exp.const_sub 1).congr_deriv (by ring)
    exact (((h1.pow 2).const_mul α).congr_deriv (by ring)).deriv
  have hode : codazziParallelRScalarODE C h₀ V φ t := by
    rw [codazziParallelRScalarODE_iff, hdφ.deriv, hdV]; dsimp only [V, φ]
    rw [show Real.exp (-β * starobinskyPhi C h₀ β C₁ t) =
        (Real.exp (β * starobinskyPhi C h₀ β C₁ t))⁻¹ by
          rw [show -β * starobinskyPhi C h₀ β C₁ t = -(β * starobinskyPhi C h₀ β C₁ t) by ring,
            Real.exp_neg]]
    field_simp [hC, hexp_sub_ne, Real.exp_ne_zero _]; ring
  refine ⟨starobinskyPotential_ne_zero hα hβ hu, by
    dsimp only [φ]; rw [hdφ.deriv]; field_simp [hC, hexp_sub_ne]; ring, hode, ?_⟩
  rw [codazziSODE_parallel_R_const_iff, (codazziParallelRScalarODE_iff _ _ _ _ _).mp hode]; ring

/-- **Smoothness of the principal Lambert `W` branch**:
`Real.lambertW` is `C^∞` on `(-exp(-1), ∞)` (proved by induction on `n : ℕ`). -/
theorem contDiffOn_lambertW : ContDiffOn ℝ ∞ Real.lambertW (Set.Ioi (-Real.exp (-1))) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (Real.continuousOn_lambertW.mono Set.Ioi_subset_Ici_self)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨Real.differentiableOn_lambertW, fun h ↦ absurd h (by simp), ?_⟩
    exact ((Real.contDiff_exp.comp_contDiffOn ih.neg).div (contDiffOn_const.add ih)
      fun x hx ↦ by linarith [Real.lambertW_neg_one_lt hx]).congr fun x hx ↦ Real.deriv_lambertW hx

/-- Local `C^∞` smoothness of `starobinskyPhi` wherever `β * (6 β h₀ / C * t - C₁) < -1`. -/
theorem contDiffAt_starobinskyPhi {C h₀ β C₁ t : ℝ}
    (hu : β * (6 * β * h₀ / C * t - C₁) < -1) :
    ContDiffAt ℝ ∞ (starobinskyPhi C h₀ β C₁) t := by
  have hcomp : ContDiffAt ℝ ∞
      (fun τ ↦ Real.lambertW (-Real.exp (β * (6 * β * h₀ / C * τ - C₁)))) t :=
    (contDiffOn_lambertW.contDiffAt
      (isOpen_Ioi.mem_nhds (neg_lt_neg (Real.exp_lt_exp.mpr hu)))).comp t
      ((Real.contDiff_exp.comp (contDiff_const.mul
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).neg.contDiffAt)
  have hfull : ContDiffAt ℝ ∞ (fun τ ↦
      -C₁ - (1 / β) * Real.lambertW (-Real.exp (β * (6 * β * h₀ / C * τ - C₁))) +
        6 * β * h₀ / C * τ) t :=
    (contDiffAt_const.sub (contDiffAt_const.mul hcomp)).add (contDiffAt_const.mul contDiffAt_id)
  simpa only [starobinskyPhi_def] using hfull

/-- **Concrete 4D Starobinsky smooth-neighborhood witness on `ℝ × EuclideanSpace ℝ (Fin 3)`**:
extending `starobinskyPhi 6 1 1 2` (`α = β = h₀ = g₀ = 1, C = 6, C₁ = 2`) smoothly outside
`𝓝 0` via `ContDiffBump (0 : ℝ)` gives globally smooth `φ`, nonvanishing `V ∘ φ`, parallel
`ricciTensor`, and Codazzi `scalarFieldBilin` on `|p.1| < 1/4` failing parallelism at `(0, y)`. -/
theorem starobinsky_codazziParallelR_4d_witness :
    let V : ℝ → ℝ := fun x ↦ 1 * (1 - Real.exp (-1 * x)) ^ 2;
    let g : ℝ → ℝ := fun τ ↦ 1 * Real.exp (2 * 1 * τ); let h : ℝ → ℝ := fun _ ↦ 1;
    let conn := cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 g h;
    let _ := contMDiffCovariantDerivative_const_kappa_zero 1 1;
    ∃ (φ : ℝ → ℝ) (_hφ : ContDiff ℝ ∞ φ),
      (∀ t, V (φ t) ≠ 0) ∧ (φ =ᶠ[𝓝 0] starobinskyPhi 6 1 1 2) ∧
      (∀ t : ℝ, |t| < 1 / 4 → φ t = starobinskyPhi 6 1 1 2 t ∧ codazziSODE 6 0 V φ g h t) ∧
      IsParallelBilin conn (fun p ↦ (conn.ricciTensor p).toContinuousBilinearMap) ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin 3), |p.1| < 1 / 4 →
        scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 6 V φ g h 0 p =
          scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            6 V (starobinskyPhi 6 1 1 2) g h 0 p) ∧
      (∀ (p : ℝ × EuclideanSpace ℝ (Fin 3)), |p.1| < 1 / 4 → ∀ u v w,
        conn.derivBilinearTensor (scalarFieldBilin 6 V φ g h 0) p v w u =
          conn.derivBilinearTensor (scalarFieldBilin 6 V φ g h 0) p v u w) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        scalarFieldBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 6 V φ g h 0 ((0 : ℝ), y) ≠ 0 ∧
        conn.derivBilinearTensor (scalarFieldBilin 6 V φ g h 0) ((0 : ℝ), y) ≠ 0) ∧
      ¬ IsParallelBilin conn (scalarFieldBilin 6 V φ g h 0) := by
  intro V g h conn _
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun t ↦ starobinskyPhi 6 1 1 2 (b t * t)
  have hb_lt (t : ℝ) : b t * t < 1 := by
    by_cases ht : |t| < 1 / 2
    · linarith [le_abs_self (b t * t),
        (by rw [abs_mul, abs_of_nonneg b.nonneg] : |b t * t| = b t * |t|),
        mul_le_mul (b.le_one (x := t)) ht.le (abs_nonneg t) zero_le_one]
    · rw [b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_not_gt ht), zero_mul]
      norm_num
  have hu_lt (t : ℝ) : (1 : ℝ) * (6 * 1 * 1 / 6 * (b t * t) - 2) < -1 := by
    norm_num; linarith [hb_lt t]
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr fun t ↦
    (contDiffAt_starobinskyPhi (hu_lt t)).comp (f := fun τ : ℝ ↦ b τ * τ) t
      ((b.contDiff.mul contDiff_id).contDiffAt (x := t))
  have hV_cd : ContDiff ℝ ∞ V :=
    contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul contDiff_id).exp).pow 2)
  have hV_ne : ∀ t, V (φ t) ≠ 0 := fun t ↦
    starobinskyPotential_ne_zero one_ne_zero one_ne_zero (hu_lt t)
  have hφ_eq (t : ℝ) (ht : |t| < 1 / 4) : φ t = starobinskyPhi 6 1 1 2 t := by
    simp [φ, b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht.le)]
  have hφ_ev : φ =ᶠ[𝓝 0] starobinskyPhi 6 1 1 2 :=
    b.eventuallyEq_one.mono fun t ht ↦ by simp [φ, ht]
  have hφ_nhds (t : ℝ) (ht : |t| < 1 / 4) : φ =ᶠ[𝓝 t] starobinskyPhi 6 1 1 2 :=
    (isOpen_lt continuous_abs continuous_const).eventually_mem ht |>.mono hφ_eq
  have hode_p (t : ℝ) (ht : |t| < 1 / 4) : codazziParallelRScalarODE 6 1 V φ t := by
    have hstar := (starobinsky_codazziParallelR_sol (α := 1) (C := 6) (h₀ := 1) (g₀ := 1)
      (β := 1) (C₁ := 2) one_ne_zero one_ne_zero (by norm_num)
      (by norm_num; linarith [(abs_lt.mp ht).2] :
        (1 : ℝ) * (6 * 1 * 1 / 6 * t - 2) < -1)).2.2.1
    rw [codazziParallelRScalarODE_iff] at hstar ⊢
    rwa [hφ_eq t ht, (hφ_nhds t ht).deriv_eq]
  have hdφ0 : deriv φ 0 ≠ 0 := by
    have hu0 : (1 : ℝ) * (6 * 1 * 1 / 6 * 0 - 2) < -1 := by norm_num
    rw [hφ_ev.deriv_eq, (hasDerivAt_starobinskyPhi (C := 6) (h₀ := 1) (β := 1) (C₁ := 2)
      one_ne_zero (by norm_num) hu0).deriv]
    obtain ⟨_, _, _, hmem, _⟩ := starobinskyPhi_exp_mem_Ioo (C := 6) (h₀ := 1) (C₁ := 2)
      one_ne_zero hu0
    exact neg_ne_zero.mpr (div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hmem.2.ne)))
  have hα_cd := contDiff_scalarFieldAlpha (C := 6) (h := h) hV_cd hφ_cd contDiff_const hV_ne
  have hβ_cd := contDiff_scalarFieldBeta (κ := 0) (g := g) (h := h)
    hV_cd hφ_cd hg contDiff_const hV_ne
  refine ⟨φ, hφ_cd, hV_ne, hφ_ev, fun t ht ↦ ⟨hφ_eq t ht, by
    rw [codazziSODE_parallel_R_const_iff,
      (codazziParallelRScalarODE_iff _ _ _ _ _).mp (hode_p t ht)]; ring⟩,
    (const_kappa_zero_ricci_euclidean3 1 1).2, fun p hp ↦ ?_, fun p hp u v w ↦ ?_,
    fun y ↦ ⟨?_, ?_⟩, ?_⟩
  · ext u v
    simp only [scalarFieldBilin_apply, scalarFieldAlpha_apply, scalarFieldBeta_apply,
      hφ_eq p.1 hp, (hφ_nhds p.1 hp).deriv_eq]
  · have hdβ := (codazziParallelR_beta_deriv_sub (g₀ := 1)
      (hφ_cd.contDiffAt.differentiableAt (by simp))
      (hV_cd.contDiffAt.differentiableAt (by simp)) (hV_ne p.1) (hode_p p.1 hp)).deriv
    have hdβ_eq : deriv (scalarFieldBeta V φ g h 0) p.1 -
        h p.1 * scalarFieldBeta V φ g h 0 p.1 + g p.1 * scalarFieldAlpha 6 V φ h p.1 = 0 := by
      rw [hdβ, scalarFieldBeta_apply, scalarFieldAlpha_apply, deriv_const_kappa_zero_g,
        deriv_const]
      dsimp only [g, h]; field_simp [hV_ne p.1]; ring
    rw [scalarFieldBilin_def,
      derivBilinearTensor_cosmologicalConn_isoHomogBilin hα_cd hβ_cd p v w u,
      derivBilinearTensor_cosmologicalConn_isoHomogBilin hα_cd hβ_cd p v u w,
      real_inner_comm (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2]
    linear_combination
      (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 -
      tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p w).1 *
        inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p u).2) * hdβ_eq
  · obtain ⟨e₂, he₂⟩ := exists_euclidean3_nonzero_tangent y
    intro hzero
    have hval := congrArg (fun B ↦ B ((tangentSpaceProdEquiv ((0 : ℝ), y)).symm (0, e₂))
      ((tangentSpaceProdEquiv ((0 : ℝ), y)).symm (0, e₂))) hzero
    simp only [scalarFieldBilin_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      mul_zero, zero_add, zero_apply] at hval
    rcases div_eq_zero_iff.mp (by rw [← scalarFieldBeta_apply]; exact
        eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ hval) with hβ0 | hV0
    · rw [deriv_const_kappa_zero_g] at hβ0; simp [g, h] at hβ0; norm_num at hβ0
    · exact hV_ne 0 hV0
  · exact derivBilinearTensor_scalarFieldBilin_ne_zero_of_codazziParallelR
      hV_cd hφ_cd hV_ne (by norm_num) one_ne_zero hdφ0 (hode_p 0 (by norm_num)) y
  · intro hpar
    exact derivBilinearTensor_scalarFieldBilin_ne_zero_of_codazziParallelR
      hV_cd hφ_cd hV_ne (by norm_num) one_ne_zero hdφ0 (hode_p 0 (by norm_num))
      (0 : EuclideanSpace ℝ (Fin 3))
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).mp hpar _)

end StarobinskyPotential

end Papers.arxiv_2312_07312

end

end
