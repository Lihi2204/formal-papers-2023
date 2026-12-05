module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Germ.Basic
public import Papers.arxiv_2311_13506.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Diffusive Coordinate Shift, Simple Bifurcation Correspondence, and Agreeing Branch Coalescence

Formalization of the general merging-cell equilibrium obstruction, the diffusive origin-shift
reduction, Jacobian determinant/invertibility lemmas for feedforward coalescence networks (FFCNs),
the simple-component bifurcation correspondence, and coalescence of agreeing component branches,
proved under standard Lean axioms.

## Main declarations

- `admissibleSystem_coalesce_merging_eq_neg_g`: at any pair of component equilibria agreeing on
  `x_c`, the coalesced admissible system vanishes outside the merging cell and equals `-g(x_c, λ)`
  at the merging cell.
- `exists_diffusive_origin_shift`: coordinate shift along the full-synchrony curve `g(z(λ), λ) = 0`
  when `g₀ ≠ 0`, making the origin an equilibrium for small `λ` while preserving `IsDiffusive` and
  first spatial derivatives at `0`.
- `det_diffusiveJacobian_of_isFFCN`, `isUnit_dropFirstSubmatrix_iff_of_isFFCN`,
  `ne_zero_of_isUnit_diffusiveJacobian`: determinant factorization and unit characterizations for
  diffusive FFCN Jacobians.
- `BifurcationGerm`, `bifurcationBranch_germ_bijective_left_of_isUnit_right`,
  `bifurcationBranch_germ_bijective_right_of_isUnit_left`: bijections between local bifurcation
  branch germs of `F^{N₁ ∘ N₂}` and those of the bifurcating component network when the bifurcation
  condition holds for only one component.
- `isEquilibriumBranch_coalesce_of_agree`, `isBifurcationBranch_coalesce_of_agree`: coalescence of
  component branches agreeing on `b_c` in a diffusive FFCN.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`):
- Merging-cell obstruction (Section 2, L698–704): `admissibleSystem_coalesce_merging_eq_neg_g`.
- Diffusive origin shift (Section 2, Remark L729–733): `exists_diffusive_origin_shift`.
- Single-component bifurcation correspondence (`\label{Prop:bif_cond_one}`, Section 3.2,
  L1531–1555): `bifurcationBranch_coalesce_extension_of_isUnit_right`,
  `equilibriumBranch_coalesce_eventuallyEq_of_left_of_isUnit_right`,
  `bifurcationBranch_left_of_coalesce_of_isUnit_right`,
  `bifurcationBranch_germ_bijective_left_of_isUnit_right`,
  `equilibriumBranch_left_eventually_zero_of_isUnit_left`,
  `equilibriumBranch_right_first_eventually_zero_of_isUnit_left`,
  `bifurcationBranch_coalesce_of_right_of_isUnit_left`,
  `bifurcationBranch_right_of_coalesce_of_isUnit_left`,
  `bifurcationBranch_germ_bijective_right_of_isUnit_left`.
- Coalescence of agreeing branches in FFCNs (Section 3.2, L1558–1566):
  `isEquilibriumBranch_coalesce_of_agree`, `isBifurcationBranch_coalesce_of_agree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set
open scoped Topology ContDiff

/-! ### 1. Merging-Cell Equilibrium Obstruction and Diffusive Coordinate Shift -/

section DiffusiveShift

/-- For any coalescence network `N₁ ∘ N₂`, if `(x₁, x_c)` is an equilibrium of `F^{N₁}` at `λ`
and `(x_c, x₂)` is an equilibrium of `F^{N₂}` at `λ` agreeing on the merging coordinate `x_c`,
then `F^{N₁ ∘ N₂}(x₁, x_c, x₂, λ)` vanishes on all non-merging cells and equals `-g(x_c, λ)` at
the merging cell, so it vanishes iff `g(x_c, λ) = 0`. -/
theorem admissibleSystem_coalesce_merging_eq_neg_g {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ)
    {x₁ : Fin m₁ → ℝ} {xc : ℝ} {x₂ : Fin m₂ → ℝ} {lam : ℝ}
    (h₁ : admissibleSystem W₁ g h (Fin.snoc (α := fun _ ↦ ℝ) x₁ xc, lam) = 0)
    (h₂ : admissibleSystem W₂ g h (Fin.cons (α := fun _ ↦ ℝ) xc x₂, lam) = 0) :
    admissibleSystem (coalesceMatrix W₁ W₂) g h (joinVec x₁ xc x₂, lam) =
      joinVec 0 (-g (xc, lam)) 0 ∧
    admissibleSystem (coalesceMatrix W₁ W₂) g h (joinVec x₁ xc x₂, lam)
      (Fin.castAdd m₂ (Fin.last m₁)) = -g (xc, lam) ∧
    (admissibleSystem (coalesceMatrix W₁ W₂) g h (joinVec x₁ xc x₂, lam) = 0 ↔
      g (xc, lam) = 0) := by
  have heq : admissibleSystem (coalesceMatrix W₁ W₂) g h (joinVec x₁ xc x₂, lam) =
      joinVec 0 (-g (xc, lam)) 0 := by
    rw [admissibleSystem_coalesce, h₁, h₂]
    simp only [Pi.zero_apply, add_zero, zero_sub]
    rfl
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, joinVec_castAdd, Fin.snoc_last]
  · rw [heq, joinVec_eq_zero_iff]
    simp

private lemma clm_isInvertible_of_apply_one_ne_zero (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible :=
  ⟨Units.mk0 (L 1) hL • ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring (by simp)⟩

private lemma implicit_g_firstCoord {k : WithTop ℕ∞} (hk : 1 ≤ k) {g : ℝ × ℝ → ℝ}
    (hg0 : g (0, 0) = 0) (hg : ContDiffAt ℝ k g (0, 0))
    (hgx : fderiv ℝ g (0, 0) (1, 0) ≠ 0) :
    ∃ z : ℝ → ℝ, ContDiffAt ℝ k z 0 ∧ z 0 = 0 ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), g (z lam, lam) = 0) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), g (p.2, p.1) = 0 ↔ z p.1 = p.2 := by
  let G : ℝ × ℝ → ℝ := fun p ↦ g (p.2, p.1)
  have hk0 : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  have hG : ContDiffAt ℝ k G (0, 0) := hg.comp (0, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hGx : (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 ≠ 0 := by
    have hGd : HasFDerivAt G ((fderiv ℝ g (0, 0)).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))) (0, 0) :=
      (hg.differentiableAt hk0).hasFDerivAt.comp ((0 : ℝ), (0 : ℝ))
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk hasFDerivAt_fst)
    simpa [hGd.fderiv] using hgx
  have hinv := clm_isInvertible_of_apply_one_ne_zero _ hGx
  refine ⟨hG.implicitFunction hk0 hinv, hG.contDiffAt_implicitFunction hk0 hinv,
    hG.implicitFunction_apply_self hk0 hinv, ?_, ?_⟩
  · filter_upwards [hG.eventually_apply_implicitFunction hk0 hinv] with lam hlam
    simpa [G, hg0] using hlam
  · filter_upwards [hG.eventually_apply_eq_iff_implicitFunction hk0 hinv] with p hp
    simpa [G, hg0] using hp

/-- When `g (0, 0) = 0`, `∂_x g(0, 0) ≠ 0`, and `h` is diffusive, shifting coordinates along the
synchronous curve `z(λ)` satisfying `g(z(λ), λ) = 0` makes the origin an equilibrium for all small
`λ` while preserving `IsDiffusive` and the spatial first derivatives at the origin. -/
theorem exists_diffusive_origin_shift {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg0 : g (0, 0) = 0) (hg : ContDiffAt ℝ k g (0, 0))
    (hgx : fderiv ℝ g (0, 0) (1, 0) ≠ 0) (hh : IsDiffusive h) :
    ∃ z : ℝ → ℝ, ContDiffAt ℝ k z 0 ∧ z 0 = 0 ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), g (z lam, lam) = 0) ∧
      IsDiffusive (fun p : ℝ × ℝ × ℝ ↦ h (p.1 + z p.2.2, p.2.1 + z p.2.2, p.2.2)) ∧
      ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ g (p.1 + z p.2, p.2)) (0, 0) ∧
      (ContDiffAt ℝ k h (0, 0, 0) →
        ContDiffAt ℝ k
          (fun p : ℝ × ℝ × ℝ ↦ h (p.1 + z p.2.2, p.2.1 + z p.2.2, p.2.2)) (0, 0, 0) ∧
        fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ h (p.1 + z p.2.2, p.2.1 + z p.2.2, p.2.2))
          (0, 0, 0) (1, 0, 0) = fderiv ℝ h (0, 0, 0) (1, 0, 0)) ∧
      fderiv ℝ (fun p : ℝ × ℝ ↦ g (p.1 + z p.2, p.2)) (0, 0) (1, 0) =
        fderiv ℝ g (0, 0) (1, 0) ∧
      (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ),
        (∀ᶠ lam in 𝓝 (0 : ℝ),
          admissibleSystem W (fun p : ℝ × ℝ ↦ g (p.1 + z p.2, p.2))
            (fun p : ℝ × ℝ × ℝ ↦ h (p.1 + z p.2.2, p.2.1 + z p.2.2, p.2.2))
            (0, lam) = 0) ∧
        ∀ (x : Fin n → ℝ) (lam : ℝ),
          admissibleSystem W (fun p : ℝ × ℝ ↦ g (p.1 + z p.2, p.2))
            (fun p : ℝ × ℝ × ℝ ↦ h (p.1 + z p.2.2, p.2.1 + z p.2.2, p.2.2)) (x, lam) =
            admissibleSystem W g h (fun i ↦ x i + z lam, lam)) := by
  have hk0 : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  obtain ⟨z, hz_cd, hz0, hzg, -⟩ := implicit_g_firstCoord hk hg0 hg hgx
  let gS : ℝ × ℝ → ℝ := fun p ↦ g (p.1 + z p.2, p.2)
  let hS : ℝ × ℝ × ℝ → ℝ := fun p ↦ h (p.1 + z p.2.2, p.2.1 + z p.2.2, p.2.2)
  have hgS_cd : ContDiffAt ℝ k gS (0, 0) :=
    (by simpa [hz0] using hg : ContDiffAt ℝ k g ((0 : ℝ) + z 0, (0 : ℝ))).comp (0, 0)
      ((contDiffAt_fst.add (hz_cd.comp (0, 0) contDiffAt_snd)).prodMk contDiffAt_snd)
  refine ⟨z, hz_cd, hz0, hzg, fun u lam ↦ hh (u + z lam) lam, hgS_cd, ?_, ?_, ?_⟩
  · intro hh_cd
    have hhS_cd : ContDiffAt ℝ k hS (0, 0, 0) :=
      (by simpa [hz0] using hh_cd :
        ContDiffAt ℝ k h ((0 : ℝ) + z 0, (0 : ℝ) + z 0, (0 : ℝ))).comp (0, 0, 0)
          ((contDiffAt_fst.add (hz_cd.comp (0, 0, 0)
            (contDiffAt_snd.comp _ contDiffAt_snd))).prodMk
            (((contDiffAt_fst.comp _ contDiffAt_snd).add
              (hz_cd.comp (0, 0, 0) (contDiffAt_snd.comp _ contDiffAt_snd))).prodMk
              (contDiffAt_snd.comp _ contDiffAt_snd)))
    refine ⟨hhS_cd, ?_⟩
    have hp : HasFDerivAt (fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk
        ((hasFDerivAt_const 0 (0 : ℝ)).prodMk (hasFDerivAt_const 0 (0 : ℝ)))
    have hd1 := (hhS_cd.differentiableAt hk0).hasFDerivAt.comp
      (f := fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ))) (0 : ℝ) hp
    rw [show (hS ∘ fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ))) = h ∘ fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ))
      from funext fun x ↦ by simp [hS, hz0]] at hd1
    have h1 := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1)
      (hd1.unique ((hh_cd.differentiableAt hk0).hasFDerivAt.comp
        (f := fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ))) (0 : ℝ) hp))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at h1
    exact h1
  · have hp : HasFDerivAt (fun x : ℝ ↦ (x, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const 0 (0 : ℝ))
    have hd1 := (hgS_cd.differentiableAt hk0).hasFDerivAt.comp
      (f := fun x : ℝ ↦ (x, (0 : ℝ))) (0 : ℝ) hp
    rw [show (gS ∘ fun x : ℝ ↦ (x, (0 : ℝ))) = g ∘ fun x : ℝ ↦ (x, (0 : ℝ))
      from funext fun x ↦ by simp [gS, hz0]] at hd1
    have h1 := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1)
      (hd1.unique ((hg.differentiableAt hk0).hasFDerivAt.comp
        (f := fun x : ℝ ↦ (x, (0 : ℝ))) (0 : ℝ) hp))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at h1
    exact h1
  · intro n W
    refine ⟨?_, fun x lam ↦ by ext i; simp [admissibleSystem_apply]⟩
    filter_upwards [hzg] with lam hlam
    ext i; simp [admissibleSystem_apply, hlam, hh (z lam) lam]

end DiffusiveShift

/-! ### 2. Determinant & Invertibility Helpers for FFCN Jacobians -/

section DeterminantHelpers

/-- For an FFCN component `W₂`, the determinant of the diffusive Jacobian `g₀ • I + h₁ • L_{N₂}`
factors as `g₀` times the determinant of its principal `(m₂ × m₂)` submatrix obtained by removing
the first row and column. -/
theorem det_diffusiveJacobian_of_isFFCN {m₂ : ℕ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂) (g₀ h₁ : ℝ) :
    (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian).det =
      g₀ * (dropFirstSubmatrix (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        h₁ • W₂.outLaplacian)).det := by
  let A := g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian
  have hrow := isFFCN_iff_firstRow_outLaplacian_eq_zero.mp hff
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
  have h0 : A 0 0 = g₀ := by
    change g₀ * (1 : Matrix _ _ ℝ) 0 0 + h₁ * W₂.outLaplacian 0 0 = g₀
    rw [hrow 0, Matrix.one_apply_eq]; ring
  have hrest : ∀ j : Fin m₂, A 0 j.succ = 0 := fun j ↦ by
    change g₀ * (1 : Matrix _ _ ℝ) 0 j.succ + h₁ * W₂.outLaplacian 0 j.succ = 0
    rw [hrow j.succ, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]; ring
  have hsub : A.submatrix Fin.succ (0 : Fin (m₂ + 1)).succAbove = dropFirstSubmatrix A := by
    ext i j; simp [dropFirstSubmatrix_apply]
  rw [hsub, h0]
  simp only [Fin.val_zero, pow_zero, one_mul, hrest, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero]; rfl

private lemma isUnit_iff_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit A ↔ A.det ≠ 0 :=
  A.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero

/-- The continuous linear endomorphism on `Fin n → ℝ` induced by a real `n × n` matrix `A` is
invertible as a continuous linear map if and only if `A` is a unit matrix. -/
theorem isInvertible_toContinuousLinearMap_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.toLin'.toContinuousLinearMap.IsInvertible ↔ IsUnit A := by
  constructor
  · rintro ⟨e, he⟩
    have hf : (A.toLin' : (Fin n → ℝ) → (Fin n → ℝ)) = e :=
      funext fun x ↦ congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L x) he.symm
    exact (Matrix.isUnit_toLin'_iff).mp ((Module.End.isUnit_iff A.toLin').mpr (hf ▸ e.bijective))
  · rintro ⟨u, hu⟩
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toLinearMap := A.toLin', invFun := (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ).toLin'
        left_inv := fun x ↦ by
          change (↑u⁻¹ : Matrix _ _ ℝ) *ᵥ (A *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, ← hu, u.inv_mul, Matrix.one_mulVec]
        right_inv := fun x ↦ by
          change A *ᵥ ((↑u⁻¹ : Matrix _ _ ℝ) *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, ← hu, u.mul_inv, Matrix.one_mulVec] }
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- For an FFCN component `W₂`, the diffusive Jacobian `g₀ • I + h₁ • L_{N₂}` is invertible iff
`g₀ ≠ 0` and its principal submatrix `dropFirstSubmatrix (g₀ • I + h₁ • L_{N₂})` is invertible. -/
theorem isUnit_dropFirstSubmatrix_iff_of_isFFCN {m₂ : ℕ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂) (g₀ h₁ : ℝ) :
    IsUnit (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian) ↔
      g₀ ≠ 0 ∧ IsUnit (dropFirstSubmatrix
        (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian)) := by
  rw [isUnit_iff_det_ne_zero, isUnit_iff_det_ne_zero, det_diffusiveJacobian_of_isFFCN hff g₀ h₁,
    mul_ne_zero_iff]

/-- On any nonempty network `Fin (m + 1)`, invertibility of the diffusive Jacobian
`g₀ • I + h₁ • L_W` forces `g₀ ≠ 0` since the all-ones vector lies in `ker L_W`. -/
theorem ne_zero_of_isUnit_diffusiveJacobian {m : ℕ}
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {g₀ h₁ : ℝ}
    (hU : IsUnit (g₀ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + h₁ • W.outLaplacian)) :
    g₀ ≠ 0 := by
  intro hg0; subst hg0; obtain ⟨u, hu⟩ := hU
  have h1 : (↑u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hu, zero_smul, zero_add, Matrix.smul_mulVec, Matrix.outLaplacian_mulVec_const, smul_zero]
  have h0 : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) = 0 := by
    calc (fun _ : Fin (m + 1) ↦ (1 : ℝ))
      _ = ((↑u⁻¹ * ↑u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *ᵥ (fun _ ↦ (1 : ℝ)) := by simp
      _ = ↑u⁻¹ *ᵥ ((↑u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (fun _ ↦ (1 : ℝ))) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  exact one_ne_zero (congrFun h0 0)

end DeterminantHelpers

/-! ### 3. Simple Bifurcation Correspondence and Agreeing Branch Coalescence -/

section PropBifCondOne

/-- Equivalence classes (`Filter.Germ`) of `IsBifurcationBranch`es of `F` at `λ = 0` restricted
to domains `D` having the same local filter `𝓝[D] 0 = 𝓝[D₀] 0`. -/
@[expose]
def BifurcationGerm {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ) (D₀ : Set ℝ) : Type :=
  {γ : Filter.Germ (𝓝[D₀] 0) (Fin n → ℝ) //
    ∃ D b, 𝓝[D] 0 = 𝓝[D₀] 0 ∧ IsBifurcationBranch F D b ∧ γ = (b : Filter.Germ (𝓝[D₀] 0) _)}

lemma bifurcationGerm_def {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ) (D₀ : Set ℝ) :
    BifurcationGerm F D₀ =
      {γ : Filter.Germ (𝓝[D₀] 0) (Fin n → ℝ) //
        ∃ D b, 𝓝[D] 0 = 𝓝[D₀] 0 ∧ IsBifurcationBranch F D b ∧
          γ = (b : Filter.Germ (𝓝[D₀] 0) _)} := rfl

lemma mem_bifurcationGerm_iff {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ) (D₀ : Set ℝ)
    (γ : Filter.Germ (𝓝[D₀] 0) (Fin n → ℝ)) :
    (∃ D b, 𝓝[D] 0 = 𝓝[D₀] 0 ∧ IsBifurcationBranch F D b ∧ γ = (b : Filter.Germ (𝓝[D₀] 0) _)) ↔
      Nonempty {x : BifurcationGerm F D₀ // x.1 = γ} :=
  ⟨fun h ↦ ⟨⟨⟨γ, h⟩, rfl⟩⟩, fun ⟨⟨⟨_, h⟩, rfl⟩⟩ ↦ h⟩

private lemma branch_tendsto_zero {n : ℕ} {F : (Fin n → ℝ) × ℝ → Fin n → ℝ}
    {D : Set ℝ} {b : ℝ → Fin n → ℝ} (hb : IsEquilibriumBranch F D b) :
    Tendsto b (𝓝[D] 0) (𝓝 0) := by
  simpa [hb.2.1] using (hb.2.2.1 0 hb.1.zero_mem).tendsto

private lemma exists_Ioo_forall_of_nhdsWithin {D : Set ℝ} {P : ℝ → Prop}
    (hP : ∀ᶠ lam in 𝓝[D] (0 : ℝ), P lam) :
    ∃ δ > (0 : ℝ), ∀ lam ∈ D ∩ Set.Ioo (-δ) δ, P lam := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP
  obtain ⟨δ, hδ, h⟩ := hP
  exact ⟨δ, hδ, fun lam ⟨hD, hIoo⟩ ↦ h (by simpa [Real.dist_eq, abs_lt] using hIoo) hD⟩

private lemma continuousOn_joinVec {m₁ m₂ : ℕ} {D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ}
    {bc : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ} (h₁ : ContinuousOn b₁ D) (hc : ContinuousOn bc D)
    (h₂ : ContinuousOn b₂ D) :
    ContinuousOn (fun lam ↦ joinVec (b₁ lam) (bc lam) (b₂ lam)) D :=
  continuousOn_pi.mpr fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · refine Fin.lastCases (hc.congr fun _ _ ↦ by simp [finSumFinEquiv_apply_left]) (fun p ↦ ?_) i
      exact ((continuous_apply p).comp_continuousOn h₁).congr
        fun _ _ ↦ by simp [finSumFinEquiv_apply_left]
    · exact ((continuous_apply j).comp_continuousOn h₂).congr
        fun _ _ ↦ by simp [finSumFinEquiv_apply_right]

private lemma tailSystem_implicit_right {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hUsub : IsUnit (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian))) :
    ∃ ψ : ℝ × ℝ → Fin m₂ → ℝ,
      ψ (0, 0) = 0 ∧ ContDiffAt ℝ 1 ψ (0, 0) ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), ψ (0, lam) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), tailSystem W₂ g h (p.1, ψ p, p.2) = 0) ∧
      (∀ᶠ q : (ℝ × ℝ) × (Fin m₂ → ℝ) in 𝓝 ((0, 0), 0),
        tailSystem W₂ g h (q.1.1, q.2, q.1.2) = 0 ↔ ψ q.1 = q.2) := by
  let Φ : (ℝ × ℝ) × (Fin m₂ → ℝ) → Fin m₂ → ℝ := fun q ↦ tailSystem W₂ g h (q.1.1, q.2, q.1.2)
  have hΦ0 : Φ ((0, 0), 0) = 0 := tailSystem_zero_right W₂ hdiff hg0.self_of_nhds
  have hΦ_cd : ContDiffAt ℝ 1 Φ ((0, 0), 0) :=
    (contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)).comp ((0, 0), 0)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk
        (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)))
  have hinv :
      (fderiv ℝ Φ ((0, 0), 0) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin m₂ → ℝ)).IsInvertible := by
    have hts := fderiv_tailSystem_x2 W₂ (hg.differentiableAt one_ne_zero)
      (hh.differentiableAt one_ne_zero)
      (eq_neg_of_add_eq_zero_right (isDiffusive_deriv_add_eq_zero hdiff
        (hh.differentiableAt one_ne_zero)))
    have hslice := (hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : Fin m₂ → ℝ)
      (hasFDerivAt_prodMk_right (0, 0) 0)
    rw [← hslice.fderiv]
    change (fderiv ℝ (fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0)) 0).IsInvertible
    rw [hts]
    exact (isInvertible_toContinuousLinearMap_iff _).mpr hUsub
  let ψ := hΦ_cd.implicitFunction one_ne_zero hinv
  have hev_iff : ∀ᶠ q : (ℝ × ℝ) × (Fin m₂ → ℝ) in 𝓝 ((0, 0), 0),
      tailSystem W₂ g h (q.1.1, q.2, q.1.2) = 0 ↔ ψ q.1 = q.2 := by
    filter_upwards [hΦ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv] with q hq
    simpa [Φ, hΦ0] using hq
  refine ⟨ψ, hΦ_cd.implicitFunction_apply_self one_ne_zero hinv,
    hΦ_cd.contDiffAt_implicitFunction one_ne_zero hinv, ?_, ?_, hev_iff⟩
  · have htend : Tendsto (fun lam : ℝ ↦ (((0 : ℝ), lam), (0 : Fin m₂ → ℝ)))
        (𝓝 0) (𝓝 (((0, 0), 0))) :=
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const).tendsto
    filter_upwards [htend.eventually hev_iff, hg0] with lam hq hlam
    exact hq.mp (tailSystem_zero_right W₂ hdiff hlam)
  · filter_upwards [hΦ_cd.eventually_apply_implicitFunction one_ne_zero hinv] with p hp
    simpa [Φ, hΦ0] using hp

private lemma coalesce_tail_eq_of_implicit {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h) {ψ : ℝ × ℝ → Fin m₂ → ℝ}
    (hev_iff : ∀ᶠ q : (ℝ × ℝ) × (Fin m₂ → ℝ) in 𝓝 ((0, 0), 0),
      tailSystem W₂ g h (q.1.1, q.2, q.1.2) = 0 ↔ ψ q.1 = q.2)
    {D₀ : Set ℝ} {c : ℝ → Fin (m₁ + 1 + m₂) → ℝ}
    (hc : IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D₀ c) :
    ∀ᶠ lam in 𝓝[D₀] (0 : ℝ),
      c lam ∘ Fin.natAdd (m₁ + 1) = ψ (c lam (Fin.castAdd m₂ (Fin.last m₁)), lam) := by
  have hc0 := branch_tendsto_zero hc
  have htend : Tendsto (fun lam : ℝ ↦
      ((c lam (Fin.castAdd m₂ (Fin.last m₁)), lam), c lam ∘ Fin.natAdd (m₁ + 1)))
      (𝓝[D₀] 0) (𝓝 (((0, 0), 0))) :=
    ((((continuous_apply _).tendsto 0).comp hc0).prodMk_nhds nhdsWithin_le_nhds).prodMk_nhds
      (((continuous_pi fun _ ↦ continuous_apply _).tendsto 0).comp hc0)
  filter_upwards [htend.eventually hev_iff, self_mem_nhdsWithin] with lam hiff hlam
  have hzero := hc.2.2.2 lam hlam
  rw [eq_joinVec (c lam), admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff] at hzero
  exact (hiff.mp hzero.2).symm

private lemma eqBranch_left_of_coalesce {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D : Set ℝ} {b : ℝ → Fin (m₁ + 1 + m₂) → ℝ}
    (hb : IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D b) :
    IsEquilibriumBranch (admissibleSystem W₁ g h) D (fun lam ↦ b lam ∘ Fin.castAdd m₂) := by
  refine ⟨hb.1, by ext i; simp [hb.2.1],
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m₂ i)).comp_continuousOn hb.2.2.1,
    fun lam hlam ↦ ?_⟩
  have hzero := hb.2.2.2 lam hlam
  rw [eq_joinVec (b lam), admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff] at hzero
  have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (Fin.init (b lam ∘ Fin.castAdd m₂))
      (b lam (Fin.castAdd m₂ (Fin.last m₁))) = b lam ∘ Fin.castAdd m₂ := by
    ext i; exact Fin.lastCases (by simp) (fun p ↦ by simp [Fin.init_def]) i
  rw [hsnoc] at hzero
  exact hzero.1

/-- When the diffusive Jacobian of the FFCN component `N₂` at the origin is invertible, every
bifurcation branch `(b₁, b_c)` of `F^{N₁}` on `D₁` extends to a bifurcation branch
`(b₁, b_c, b₂)` of `F^{N₁ ∘ N₂}` on `D₁ ∩ (-δ, δ)` for some `δ > 0`. -/
theorem bifurcationBranch_coalesce_extension_of_isUnit_right {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₂ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian))
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsBifurcationBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam))) :
    ∃ δ > (0 : ℝ), ∃ b₂ : ℝ → Fin m₂ → ℝ,
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D₁ ∩ Set.Ioo (-δ) δ) (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)) := by
  obtain ⟨ψ, hψ0, hψ_cd, -, hev_eq, -⟩ := tailSystem_implicit_right W₂ hdiff hg hh hg0
    ((isUnit_dropFirstSubmatrix_iff_of_isFFCN hff _ _).mp hU₂).2
  have hbc_0 : b_c 0 = 0 := by simpa using congrFun hb₁.1.2.1 (Fin.last m₁)
  have hb₁_0 : b₁ 0 = 0 := by ext i; simpa using congrFun hb₁.1.2.1 i.castSucc
  have hb₁_cont : ContinuousOn b₁ D₁ := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i.castSucc).comp_continuousOn hb₁.1.2.2.1).congr fun _ _ ↦ by simp
  have hbc_cont : ContinuousOn b_c D₁ :=
    ((continuous_apply (Fin.last m₁)).comp_continuousOn hb₁.1.2.2.1).congr fun _ _ ↦ by simp
  have htend : Tendsto (fun lam : ℝ ↦ (b_c lam, lam)) (𝓝[D₁] 0) (𝓝 (0, 0)) := by
    simpa [hbc_0] using ((hbc_cont 0 hb₁.1.1.zero_mem).prodMk continuousWithinAt_id).tendsto
  obtain ⟨δ, hδ, hgood⟩ := exists_Ioo_forall_of_nhdsWithin
    (htend.eventually (hev_eq.and ((hψ_cd.eventually (by simp)).mono fun _ hp ↦ hp.continuousAt)))
  refine ⟨δ, hδ, fun lam ↦ ψ (b_c lam, lam),
    ⟨⟨hb₁.1.1.inter_Ioo hδ, by simp [hb₁_0, hbc_0, hψ0], ?_, ?_⟩, ?_⟩⟩
  · refine continuousOn_joinVec (hb₁_cont.mono Set.inter_subset_left)
      (hbc_cont.mono Set.inter_subset_left) fun lam hlam ↦
        ContinuousAt.comp_continuousWithinAt (f := fun x ↦ (b_c x, x)) (hgood lam hlam).2
          ((hbc_cont.mono Set.inter_subset_left lam hlam).prodMk continuousWithinAt_id)
  · intro lam hlam
    rw [admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff]
    exact ⟨hb₁.1.2.2.2 lam hlam.1, (hgood lam hlam).1⟩
  · rw [IsBranchDomain.nhdsWithin_inter_Ioo D₁ hδ]
    refine hb₁.2.mono fun lam hne h0 ↦ hne ?_
    obtain ⟨h1, hc, -⟩ := joinVec_eq_zero_iff.mp h0
    ext i; exact Fin.lastCases (by simp [hc]) (fun p ↦ by simp [h1]) i

/-- When the diffusive Jacobian of the FFCN component `N₂` at the origin is invertible, any two
equilibrium branches of `F^{N₁ ∘ N₂}` whose `N₁` coordinates agree eventually on `𝓝[D ∩ D'] 0`
agree identically on `𝓝[D ∩ D'] 0`. -/
theorem equilibriumBranch_coalesce_eventuallyEq_of_left_of_isUnit_right {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₂ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian))
    {D D' : Set ℝ} {b b' : ℝ → Fin (m₁ + 1 + m₂) → ℝ}
    (hb : IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D b)
    (hb' : IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D' b')
    (hleft : ∀ᶠ lam in 𝓝[D ∩ D'] (0 : ℝ),
      (fun lam ↦ b lam ∘ Fin.castAdd m₂) lam = (fun lam ↦ b' lam ∘ Fin.castAdd m₂) lam) :
    b =ᶠ[𝓝[D ∩ D'] 0] b' := by
  obtain ⟨ψ, -, -, -, -, hev_iff⟩ := tailSystem_implicit_right W₂ hdiff hg hh hg0
    ((isUnit_dropFirstSubmatrix_iff_of_isFFCN hff _ _).mp hU₂).2
  filter_upwards [hleft,
    (coalesce_tail_eq_of_implicit W₁ hff hdiff hev_iff hb).filter_mono
      (nhdsWithin_mono 0 Set.inter_subset_left),
    (coalesce_tail_eq_of_implicit W₁ hff hdiff hev_iff hb').filter_mono
      (nhdsWithin_mono 0 Set.inter_subset_right)] with lam hL hb_lam hb'_lam
  have hbc_eq : b lam (Fin.castAdd m₂ (Fin.last m₁)) = b' lam (Fin.castAdd m₂ (Fin.last m₁)) :=
    congrFun hL (Fin.last m₁)
  have hb1_eq : Fin.init (b lam ∘ Fin.castAdd m₂) = Fin.init (b' lam ∘ Fin.castAdd m₂) := by
    ext i; exact congrFun hL i.castSucc
  rw [eq_joinVec (b lam), eq_joinVec (b' lam), hb1_eq, hbc_eq, hb_lam, hb'_lam, hbc_eq]

/-- When the diffusive Jacobian of the FFCN component `N₂` at the origin is invertible, every
bifurcation branch of `F^{N₁ ∘ N₂}` on `D` restricts on the first `m₁ + 1` coordinates to a
bifurcation branch of `F^{N₁}` on `D`. -/
theorem bifurcationBranch_left_of_coalesce_of_isUnit_right {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₂ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian))
    {D : Set ℝ} {b : ℝ → Fin (m₁ + 1 + m₂) → ℝ}
    (hb : IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D b) :
    IsBifurcationBranch (admissibleSystem W₁ g h) D (fun lam ↦ b lam ∘ Fin.castAdd m₂) := by
  refine ⟨eqBranch_left_of_coalesce W₁ hff hdiff hb.1, ?_⟩
  by_contra htriv; rw [Filter.not_frequently] at htriv
  obtain ⟨ψ, -, -, hψ0, -, hev_iff⟩ := tailSystem_implicit_right W₂ hdiff hg hh hg0
    ((isUnit_dropFirstSubmatrix_iff_of_isFFCN hff _ _).mp hU₂).2
  refine hb.2 ?_
  filter_upwards [htriv.mono fun _ h ↦ not_ne_iff.mp h,
    coalesce_tail_eq_of_implicit W₁ hff hdiff hev_iff hb.1,
    hψ0.filter_mono nhdsWithin_le_nhds] with lam hL hT hψlam hne
  have hc0 : b lam (Fin.castAdd m₂ (Fin.last m₁)) = 0 := congrFun hL (Fin.last m₁)
  have hb1 : Fin.init (b lam ∘ Fin.castAdd m₂) = 0 := by ext i; exact congrFun hL i.castSucc
  exact hne (by rw [eq_joinVec (b lam), hb1, hc0, hT, hc0, hψlam, joinVec_zero])

/-- When the diffusive Jacobian of the FFCN component `N₂` at the origin is invertible,
restriction to the first `m₁ + 1` coordinates induces a bijection between `𝓝[D₀] 0`-germs of
bifurcation branches of `F^{N₁ ∘ N₂}` and those of `F^{N₁}`. -/
theorem bifurcationBranch_germ_bijective_left_of_isUnit_right {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₂ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)) (D₀ : Set ℝ) :
    Function.Bijective (fun γ :
        BifurcationGerm (admissibleSystem (coalesceMatrix W₁ W₂) g h) D₀ ↦
      (⟨Filter.Germ.map (fun x : Fin (m₁ + 1 + m₂) → ℝ ↦ x ∘ Fin.castAdd m₂) γ.1, by
        obtain ⟨D, b, hD, hb, hγ⟩ := γ.2; rw [hγ]
        exact ⟨D, fun lam ↦ b lam ∘ Fin.castAdd m₂, hD,
          bifurcationBranch_left_of_coalesce_of_isUnit_right W₁ hff hdiff hg hh hg0 hU₂ hb,
          rfl⟩⟩ : BifurcationGerm (admissibleSystem W₁ g h) D₀)) := by
  constructor
  · rintro ⟨γ₁, D₁, b₁, hD₁, hb₁, hγ₁⟩ ⟨γ₂, D₂, b₂, hD₂, hb₂, hγ₂⟩ heq
    have hmap := congrArg Subtype.val heq; dsimp only at hmap
    rw [hγ₁, hγ₂, Filter.Germ.map_coe, Filter.Germ.map_coe, Filter.Germ.coe_eq] at hmap
    have hDD : 𝓝[D₁ ∩ D₂] (0 : ℝ) = 𝓝[D₀] 0 := by rw [nhdsWithin_inter, hD₁, hD₂, inf_idem]
    have hbb := equilibriumBranch_coalesce_eventuallyEq_of_left_of_isUnit_right W₁ hff hdiff hg hh
      hg0 hU₂ hb₁.1 hb₂.1 (by rwa [hDD])
    rw [hDD] at hbb
    apply Subtype.ext; change γ₁ = γ₂; rw [hγ₁, hγ₂, Filter.Germ.coe_eq]; exact hbb
  · rintro ⟨γ₁, D₁, b, hD₁, hb, hγ₁⟩
    let b₁ : ℝ → Fin m₁ → ℝ := fun lam ↦ Fin.init (b lam)
    let b_c : ℝ → ℝ := fun lam ↦ b lam (Fin.last m₁)
    have hsnoc : (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)) = b := by
      ext lam i; exact Fin.lastCases (by simp [b_c]) (fun p ↦ by simp [b₁, Fin.init_def]) i
    obtain ⟨δ, hδ, b₂, hcoal⟩ := bifurcationBranch_coalesce_extension_of_isUnit_right
      W₁ hff hdiff hg hh hg0 hU₂ (hsnoc.symm ▸ hb)
    let bN : ℝ → Fin (m₁ + 1 + m₂) → ℝ := fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)
    refine ⟨⟨(bN : Filter.Germ (𝓝[D₀] 0) _),
      ⟨D₁ ∩ Set.Ioo (-δ) δ, bN, by rw [IsBranchDomain.nhdsWithin_inter_Ioo D₁ hδ, hD₁],
        hcoal, rfl⟩⟩, Subtype.ext ?_⟩
    dsimp only; rw [hγ₁, Filter.Germ.map_coe, Filter.Germ.coe_eq]
    exact Filter.Eventually.of_forall fun lam ↦ by
      ext i; exact Fin.lastCases (by simp [bN, b_c]) (fun p ↦ by simp [bN, b₁, Fin.init_def]) i

/-- When the diffusive Jacobian of `N₁` at the origin is invertible and `g (0, λ) = 0` near `0`,
every equilibrium branch of `F^{N₁}` on `D` vanishes on `𝓝[D] 0`. -/
theorem equilibriumBranch_left_eventually_zero_of_isUnit_left {m₁ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₁ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₁.outLaplacian))
    {D : Set ℝ} {b : ℝ → Fin (m₁ + 1) → ℝ}
    (hb : IsEquilibriumBranch (admissibleSystem W₁ g h) D b) :
    b =ᶠ[𝓝[D] 0] 0 := by
  let Φ : ℝ × (Fin (m₁ + 1) → ℝ) → Fin (m₁ + 1) → ℝ := fun q ↦ admissibleSystem W₁ g h (q.2, q.1)
  have hΦ0 : Φ (0, 0) = 0 := by ext i; simp [Φ, admissibleSystem_apply, hg0.self_of_nhds, hdiff 0 0]
  have hΦ_cd : ContDiffAt ℝ 1 Φ (0, 0) :=
    (contDiffAt_admissibleSystem W₁ (fun _ ↦ hg) (fun _ _ ↦ hh)).comp (0, 0)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hinv :
      (fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin (m₁ + 1) → ℝ)).IsInvertible := by
    have hadm := jacobianAtOrigin_of_diffusive W₁ (hg.differentiableAt one_ne_zero)
      (hh.differentiableAt one_ne_zero)
      (eq_neg_of_add_eq_zero_right (isDiffusive_deriv_add_eq_zero hdiff
        (hh.differentiableAt one_ne_zero)))
    have hslice := (hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : Fin (m₁ + 1) → ℝ)
      (hasFDerivAt_prodMk_right 0 0)
    rw [← hslice.fderiv]
    change (fderiv ℝ (fun x ↦ admissibleSystem W₁ g h (x, 0)) 0).IsInvertible
    rw [hadm]
    exact (isInvertible_toContinuousLinearMap_iff _).mpr hU₁
  let ψ := hΦ_cd.implicitFunction one_ne_zero hinv
  have hev_iff := hΦ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  have hψ_zero : ∀ᶠ lam in 𝓝 (0 : ℝ), ψ lam = 0 := by
    have htend : Tendsto (fun lam : ℝ ↦ (lam, (0 : Fin (m₁ + 1) → ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [htend.eventually hev_iff, hg0] with lam hiff hlam
    exact hiff.mp (by rw [hΦ0]; ext i; simp [Φ, admissibleSystem_apply, hlam, hdiff 0 lam])
  have htend : Tendsto (fun lam : ℝ ↦ (lam, b lam)) (𝓝[D] 0) (𝓝 (0, 0)) :=
    continuousWithinAt_id.tendsto.prodMk_nhds (branch_tendsto_zero hb)
  filter_upwards [htend.eventually hev_iff, self_mem_nhdsWithin,
    hψ_zero.filter_mono nhdsWithin_le_nhds] with lam hiff hlam hψlam
  exact (hiff.mp (by rw [hΦ0]; exact hb.2.2.2 lam hlam)).symm.trans hψlam

/-- When the diffusive Jacobian of `N₁` at the origin is invertible, `∂_x g(0, 0) ≠ 0` and every
equilibrium branch of the FFCN component `F^{N₂}` has vanishing coalescence coordinate on
`𝓝[D] 0`. -/
theorem equilibriumBranch_right_first_eventually_zero_of_isUnit_left {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₁ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₁.outLaplacian))
    {D : Set ℝ} {b₂full : ℝ → Fin (m₂ + 1) → ℝ}
    (hb₂ : IsEquilibriumBranch (admissibleSystem W₂ g h) D b₂full) :
    (fun lam ↦ b₂full lam 0) =ᶠ[𝓝[D] 0] 0 := by
  obtain ⟨ψc, -, -, -, hev_iff⟩ :=
    implicit_g_firstCoord le_rfl hg0.self_of_nhds hg (ne_zero_of_isUnit_diffusiveJacobian W₁ hU₁)
  have hψc0 : ∀ᶠ lam in 𝓝 (0 : ℝ), ψc lam = 0 := by
    have ht : Tendsto (fun lam : ℝ ↦ (lam, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [ht.eventually hev_iff, hg0] with lam hl h0 using hl.mp h0
  have htend : Tendsto (fun lam : ℝ ↦ (lam, b₂full lam 0)) (𝓝[D] 0) (𝓝 (0, 0)) :=
    continuousWithinAt_id.tendsto.prodMk_nhds
      (((continuous_apply (0 : Fin (m₂ + 1))).tendsto 0).comp (branch_tendsto_zero hb₂))
  filter_upwards [htend.eventually hev_iff, self_mem_nhdsWithin,
    hψc0.filter_mono nhdsWithin_le_nhds] with lam hiff hlam hψlam
  have hcoord := congrFun (hb₂.2.2.2 lam hlam) 0
  simp only [admissibleSystem_apply, Fin.sum_univ_succ, hdiff (b₂full lam 0) lam,
    mul_zero] at hcoord
  rw [Finset.sum_eq_zero fun j _ ↦ by simp [hff j], add_zero, add_zero] at hcoord
  exact (hiff.mp hcoord).symm.trans hψlam

/-- When the diffusive Jacobian of `N₁` at the origin is invertible, every bifurcation branch of
the FFCN component `F^{N₂}` has vanishing coalescence coordinate near `0` and extends by zero on
`N₁` to a bifurcation branch of `F^{N₁ ∘ N₂}`. -/
theorem bifurcationBranch_coalesce_of_right_of_isUnit_left {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₁ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₁.outLaplacian))
    {D : Set ℝ} {b₂full : ℝ → Fin (m₂ + 1) → ℝ}
    (hb₂ : IsBifurcationBranch (admissibleSystem W₂ g h) D b₂full) :
    ∃ δ > (0 : ℝ), (fun lam ↦ b₂full lam 0) =ᶠ[𝓝[D] 0] 0 ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D ∩ Set.Ioo (-δ) δ) (fun lam ↦ joinVec 0 0 (Fin.tail (b₂full lam))) := by
  have hc0 := equilibriumBranch_right_first_eventually_zero_of_isUnit_left W₁ hff hdiff hg hg0
    hU₁ hb₂.1
  obtain ⟨δ, hδ, hgood⟩ := exists_Ioo_forall_of_nhdsWithin
    (hc0.and (hg0.filter_mono nhdsWithin_le_nhds))
  refine ⟨δ, hδ, hc0, ⟨⟨hb₂.1.1.inter_Ioo hδ, ?_, ?_, ?_⟩, ?_⟩⟩
  · have htail0 : Fin.tail (b₂full 0) = 0 := by ext j; exact congrFun hb₂.1.2.1 j.succ
    simp [htail0]
  · exact continuousOn_joinVec continuousOn_const continuousOn_const
      (continuousOn_pi.mpr fun j ↦ ((continuous_apply j.succ).comp_continuousOn
        (hb₂.1.2.2.1.mono Set.inter_subset_left)).congr fun _ _ ↦ rfl)
  · intro lam hlam
    rw [admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff]
    have hs : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m₁ → ℝ) 0 = 0 := by
      ext i; cases i using Fin.lastCases <;> simp
    refine ⟨by rw [hs]; ext i; simp [admissibleSystem_apply, (hgood lam hlam).2, hdiff 0 lam], ?_⟩
    ext j
    have hb_cons : Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.tail (b₂full lam)) = b₂full lam := by
      ext i; exact Fin.cases (hgood lam hlam).1.symm (fun _ ↦ rfl) i
    rw [tailSystem_def]; dsimp only; rw [hb_cons]
    exact congrFun (hb₂.1.2.2.2 lam hlam.1) j.succ
  · rw [IsBranchDomain.nhdsWithin_inter_Ioo D hδ]
    refine (hb₂.2.and_eventually hc0).mono fun lam ⟨hne, h0⟩ hjoin ↦ hne ?_
    obtain ⟨-, -, htail⟩ := joinVec_eq_zero_iff.mp hjoin
    ext i; exact Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- When the diffusive Jacobian of `N₁` at the origin is invertible, every bifurcation branch of
`F^{N₁ ∘ N₂}` vanishes on its `N₁` coordinates near `0` and restricts to a bifurcation branch of
the FFCN component `F^{N₂}` with vanishing coalescence coordinate. -/
theorem bifurcationBranch_right_of_coalesce_of_isUnit_left {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₁ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₁.outLaplacian))
    {D : Set ℝ} {b : ℝ → Fin (m₁ + 1 + m₂) → ℝ}
    (hb : IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D b) :
    ∃ δ > (0 : ℝ), (fun lam ↦ b lam ∘ Fin.castAdd m₂) =ᶠ[𝓝[D] 0] 0 ∧
      IsBifurcationBranch (admissibleSystem W₂ g h) (D ∩ Set.Ioo (-δ) δ)
        (fun lam ↦ Fin.cons 0 (b lam ∘ Fin.natAdd (m₁ + 1))) := by
  have hleft0 := equilibriumBranch_left_eventually_zero_of_isUnit_left W₁ hdiff hg hh hg0 hU₁
    (eqBranch_left_of_coalesce W₁ hff hdiff hb.1)
  obtain ⟨δ, hδ, hgood⟩ := exists_Ioo_forall_of_nhdsWithin
    (hleft0.and (hg0.filter_mono nhdsWithin_le_nhds))
  refine ⟨δ, hδ, hleft0, ⟨⟨hb.1.1.inter_Ioo hδ, ?_, ?_, ?_⟩, ?_⟩⟩
  · ext i; exact Fin.cases rfl (fun j ↦ by simp [hb.1.2.1]) i
  · exact continuousOn_pi.mpr fun i ↦ Fin.cases continuousOn_const (fun j ↦
      ((continuous_apply (Fin.natAdd (m₁ + 1) j)).comp_continuousOn
        (hb.1.2.2.1.mono Set.inter_subset_left)).congr fun _ _ ↦ by simp) i
  · intro lam hlam
    have hzero := hb.1.2.2.2 lam hlam.1
    rw [eq_joinVec (b lam), admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff] at hzero
    have hc_zero : b lam (Fin.castAdd m₂ (Fin.last m₁)) = 0 :=
      congrFun (hgood lam hlam).1 (Fin.last m₁)
    rw [hc_zero] at hzero
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [admissibleSystem_apply, Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ,
        hdiff 0 lam, mul_zero, (hgood lam hlam).2, Pi.zero_apply]
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [hff k], add_zero, add_zero]
    · simpa [admissibleSystem_apply, tailSystem_apply, Fin.sum_univ_succ, add_assoc] using
        congrFun hzero.2 j
  · rw [IsBranchDomain.nhdsWithin_inter_Ioo D hδ]
    refine (hb.2.and_eventually hleft0).mono fun lam ⟨hne, h0⟩ hcons ↦ hne ?_
    have h2 : b lam ∘ Fin.natAdd (m₁ + 1) = 0 := by ext j; simpa using congrFun hcons j.succ
    have hc : b lam (Fin.castAdd m₂ (Fin.last m₁)) = 0 := congrFun h0 (Fin.last m₁)
    have h1 : Fin.init (b lam ∘ Fin.castAdd m₂) = 0 := by ext i; exact congrFun h0 i.castSucc
    rw [eq_joinVec (b lam), h1, hc, h2, joinVec_zero]

/-- When the diffusive Jacobian of `N₁` at the origin is invertible, restriction and
zero-extension induce a bijection between `𝓝[D₀] 0`-germs of bifurcation branches of
`F^{N₁ ∘ N₂}` and those of the FFCN component `F^{N₂}`. -/
theorem bifurcationBranch_germ_bijective_right_of_isUnit_left {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 1 g (0, 0)) (hh : ContDiffAt ℝ 1 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hU₁ : IsUnit (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) +
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₁.outLaplacian)) (D₀ : Set ℝ) :
    Function.Bijective (fun γ :
        BifurcationGerm (admissibleSystem (coalesceMatrix W₁ W₂) g h) D₀ ↦
      (⟨Filter.Germ.map (fun x : Fin (m₁ + 1 + m₂) → ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) 0 (x ∘ Fin.natAdd (m₁ + 1))) γ.1, by
        obtain ⟨D, b, hD, hb, hγ⟩ := γ.2; rw [hγ]
        obtain ⟨δ, hδ, -, hb₂⟩ :=
          bifurcationBranch_right_of_coalesce_of_isUnit_left W₁ hff hdiff hg hh hg0 hU₁ hb
        exact ⟨D ∩ Set.Ioo (-δ) δ, _, by rw [IsBranchDomain.nhdsWithin_inter_Ioo D hδ, hD],
          hb₂, rfl⟩⟩ : BifurcationGerm (admissibleSystem W₂ g h) D₀)) := by
  constructor
  · rintro ⟨γ₁, D₁, b₁, hD₁, hb₁, hγ₁⟩ ⟨γ₂, D₂, b₂, hD₂, hb₂, hγ₂⟩ heq
    have hmap := congrArg Subtype.val heq; dsimp only at hmap
    rw [hγ₁, hγ₂, Filter.Germ.map_coe, Filter.Germ.map_coe, Filter.Germ.coe_eq] at hmap
    obtain ⟨-, -, hL₁, -⟩ :=
      bifurcationBranch_right_of_coalesce_of_isUnit_left W₁ hff hdiff hg hh hg0 hU₁ hb₁
    obtain ⟨-, -, hL₂, -⟩ :=
      bifurcationBranch_right_of_coalesce_of_isUnit_left W₁ hff hdiff hg hh hg0 hU₁ hb₂
    rw [hD₁] at hL₁; rw [hD₂] at hL₂
    apply Subtype.ext; change γ₁ = γ₂; rw [hγ₁, hγ₂, Filter.Germ.coe_eq]
    filter_upwards [hmap, hL₁, hL₂] with lam hm hl₁ hl₂
    have h1 : Fin.init (b₁ lam ∘ Fin.castAdd m₂) = Fin.init (b₂ lam ∘ Fin.castAdd m₂) := by
      ext i; exact (congrFun hl₁ i.castSucc).trans (congrFun hl₂ i.castSucc).symm
    have hc : b₁ lam (Fin.castAdd m₂ (Fin.last m₁)) = b₂ lam (Fin.castAdd m₂ (Fin.last m₁)) :=
      (congrFun hl₁ (Fin.last m₁)).trans (congrFun hl₂ (Fin.last m₁)).symm
    have h2 : b₁ lam ∘ Fin.natAdd (m₁ + 1) = b₂ lam ∘ Fin.natAdd (m₁ + 1) := by
      ext j; simpa using congrFun hm j.succ
    rw [eq_joinVec (b₁ lam), eq_joinVec (b₂ lam), h1, hc, h2]
  · rintro ⟨γ₂, D₂, b₂full, hD₂, hb₂, hγ₂⟩
    obtain ⟨δ, hδ, hc0, hcoal⟩ :=
      bifurcationBranch_coalesce_of_right_of_isUnit_left W₁ hff hdiff hg hg0 hU₁ hb₂
    let bN : ℝ → Fin (m₁ + 1 + m₂) → ℝ := fun lam ↦ joinVec 0 0 (Fin.tail (b₂full lam))
    refine ⟨⟨(bN : Filter.Germ (𝓝[D₀] 0) _),
      ⟨D₂ ∩ Set.Ioo (-δ) δ, bN, by rw [IsBranchDomain.nhdsWithin_inter_Ioo D₂ hδ, hD₂],
        hcoal, rfl⟩⟩, Subtype.ext ?_⟩
    dsimp only; rw [hγ₂, Filter.Germ.map_coe, Filter.Germ.coe_eq, ← hD₂]
    filter_upwards [hc0] with lam h0
    ext i; exact Fin.cases h0.symm (fun j ↦ by simp [bN, Fin.tail]) i

/-- For a feedforward coalescence network `N₁ ∘ N₂` with a diffusive coupling `h`, if `(b₁, b_c)`
is an equilibrium branch of `F^{N₁}` on `D` and `(b_c, b₂)` is an equilibrium branch of `F^{N₂}`
on `D` agreeing on the merging coordinate `b_c`, then `(b₁, b_c, b₂)` is an equilibrium branch of
`F^{N₁ ∘ N₂}` on `D`. -/
theorem isEquilibriumBranch_coalesce_of_agree {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ}
    (hb₁ : IsEquilibriumBranch (admissibleSystem W₁ g h) D
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hb₂ : IsEquilibriumBranch (admissibleSystem W₂ g h) D
      (fun lam ↦ Fin.cons (α := fun _ ↦ ℝ) (b_c lam) (b₂ lam))) :
    IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D
      (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)) := by
  have hb₁_0 : b₁ 0 = 0 := by ext i; simpa using congrFun hb₁.2.1 i.castSucc
  have hbc_0 : b_c 0 = 0 := by simpa using congrFun hb₁.2.1 (Fin.last m₁)
  have hb₂_0 : b₂ 0 = 0 := by ext j; simpa using congrFun hb₂.2.1 j.succ
  have hb₁_cont : ContinuousOn b₁ D := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i.castSucc).comp_continuousOn hb₁.2.2.1).congr fun _ _ ↦ by simp
  have hbc_cont : ContinuousOn b_c D :=
    ((continuous_apply (Fin.last m₁)).comp_continuousOn hb₁.2.2.1).congr fun _ _ ↦ by simp
  have hb₂_cont : ContinuousOn b₂ D := continuousOn_pi.mpr fun j ↦
    ((continuous_apply j.succ).comp_continuousOn hb₂.2.2.1).congr fun _ _ ↦ by simp
  refine ⟨hb₁.1, by simp [hb₁_0, hbc_0, hb₂_0],
    continuousOn_joinVec hb₁_cont hbc_cont hb₂_cont, fun lam hlam ↦ ?_⟩
  have hg_bc : g (b_c lam, lam) = 0 := by
    have hc := congrFun (hb₂.2.2.2 lam hlam) 0
    simp only [admissibleSystem_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hdiff (b_c lam) lam, mul_zero, Pi.zero_apply] at hc
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [hff j], add_zero, add_zero] at hc
    exact hc
  exact (admissibleSystem_coalesce_merging_eq_neg_g W₁ W₂ g h
    (hb₁.2.2.2 lam hlam) (hb₂.2.2.2 lam hlam)).2.2.mpr hg_bc

/-- For a feedforward coalescence network `N₁ ∘ N₂` with a diffusive coupling `h`, if `(b₁, b_c)`
and `(b_c, b₂)` are equilibrium branches of `F^{N₁}` and `F^{N₂}` on `D` agreeing on `b_c`, and
at least one of them is a bifurcation branch on `D`, then `(b₁, b_c, b₂)` is a bifurcation branch
of `F^{N₁ ∘ N₂}` on `D`. -/
theorem isBifurcationBranch_coalesce_of_agree {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ}
    (hb₁ : IsEquilibriumBranch (admissibleSystem W₁ g h) D
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hb₂ : IsEquilibriumBranch (admissibleSystem W₂ g h) D
      (fun lam ↦ Fin.cons (α := fun _ ↦ ℝ) (b_c lam) (b₂ lam)))
    (hbif : IsBifurcationBranch (admissibleSystem W₁ g h) D
        (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)) ∨
      IsBifurcationBranch (admissibleSystem W₂ g h) D
        (fun lam ↦ Fin.cons (α := fun _ ↦ ℝ) (b_c lam) (b₂ lam))) :
    IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) D
      (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂ lam)) := by
  refine ⟨isEquilibriumBranch_coalesce_of_agree W₁ hff hdiff hb₁ hb₂, ?_⟩
  rcases hbif with h₁ | h₂
  · refine h₁.2.mono fun lam hne h0 ↦ hne ?_
    obtain ⟨hv₁, hvc, -⟩ := joinVec_eq_zero_iff.mp h0
    ext i; exact Fin.lastCases (by simp [hvc]) (fun p ↦ by simp [hv₁]) i
  · refine h₂.2.mono fun lam hne h0 ↦ hne ?_
    obtain ⟨-, hvc, hv₂⟩ := joinVec_eq_zero_iff.mp h0
    ext i; exact Fin.cases (by simp [hvc]) (fun j ↦ by simp [hv₂]) i

end PropBifCondOne

end Papers.arxiv_2311_13506
