module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_12966.ExteriorDefs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Schouten–Nijenhuis Bracket and Coboundary Lie Bialgebras

This module formalizes the Schouten–Nijenhuis bracket on bivectors, the dual Jacobiator,
the coboundary Lie bialgebra criterion, and triangular / quasi-triangular Lie bialgebras from
Section 3 of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie
Groups* (`arXiv:2310.12966v2`).

## Main definitions

* `Papers.arxiv_2310_12966.dualJacobiator`: the Jacobiator of the transpose bracket `ξ^t` on
  `Module.Dual R L`.
* `Papers.arxiv_2310_12966.schoutenBracket`: the Schouten–Nijenhuis bracket
  `[·, ·] : ⋀[R]^2 L →ₗ ⋀[R]^2 L →ₗ ⋀[R]^3 L`.
* `Papers.arxiv_2310_12966.IsTriangularBialgebra`,
  `Papers.arxiv_2310_12966.IsQuasiTriangularBialgebra`: triangular and quasi-triangular
  coboundary Lie bialgebra structures.

## Main results

* `Papers.arxiv_2310_12966.schoutenBracket_symm`: symmetry of the Schouten–Nijenhuis bracket
  on bivectors.
* `Papers.arxiv_2310_12966.dualJacobiator_adCoboundary`: exact identity expressing the dual
  Jacobiator of `ad r` in terms of `ad_x [r, r]`.
* `Papers.arxiv_2310_12966.isLieBialgebra_adCoboundary_iff_mem_invariantWedge3`: `(L, ad r)`
  is a Lie bialgebra if and only if `[r, r] ∈ (⋀^3 L)^L`.
* `Papers.arxiv_2310_12966.isLieBialgebra_adCoboundary_of_cybe`,
  `Papers.arxiv_2310_12966.isLieBialgebra_of_isQuasiTriangular`,
  `Papers.arxiv_2310_12966.isQuasiTriangular_of_isTriangular`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 3.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### Dual Jacobiator, Schouten–Nijenhuis Bracket, and Triangular Lie Bialgebras -/

section SchoutenAndTriangular

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Jacobiator `J(α, β, γ) = [α, [β, γ]_*]_* + [β, [γ, α]_*]_* + [γ, [α, β]_*]_*`
of the transpose bracket `ξ^t` on `Module.Dual R L`. -/
noncomputable def dualJacobiator (ξ : L →ₗ[R] ⋀[R]^2 L) (α β γ : Module.Dual R L) :
    Module.Dual R L :=
  dualBracketOfCocycle ξ α (dualBracketOfCocycle ξ β γ) +
  dualBracketOfCocycle ξ β (dualBracketOfCocycle ξ γ α) +
  dualBracketOfCocycle ξ γ (dualBracketOfCocycle ξ α β)

/-- Unfolding lemma for `dualJacobiator`. -/
theorem dualJacobiator_def (ξ : L →ₗ[R] ⋀[R]^2 L) (α β γ : Module.Dual R L) :
    dualJacobiator ξ α β γ =
      dualBracketOfCocycle ξ α (dualBracketOfCocycle ξ β γ) +
      dualBracketOfCocycle ξ β (dualBracketOfCocycle ξ γ α) +
      dualBracketOfCocycle ξ γ (dualBracketOfCocycle ξ α β) := by
  unfold dualJacobiator
  rfl

/-- `ξ^t` satisfies the Jacobi identity on `Module.Dual R L` if and only if `dualJacobiator ξ`
vanishes identically. -/
theorem isDualLieBracket_iff_dualJacobiator_eq_zero (ξ : L →ₗ[R] ⋀[R]^2 L) :
    IsDualLieBracket ξ ↔ ∀ α β γ : Module.Dual R L, dualJacobiator ξ α β γ = 0 := by
  rw [isDualLieBracket_iff]
  rfl

private lemma wedge3_neg_left (x y z : L) :
    wedge3 (R := R) (-x) y z = -wedge3 (R := R) x y z := by
  have h := wedge3_smul_left (-1 : R) x y z
  rw [neg_one_smul] at h
  exact h

private noncomputable def schoutenLeft (x₁ x₂ : L) : ⋀[R]^2 L →ₗ[R] ⋀[R]^3 L :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦
        wedge3 (R := R) ⁅x₁, v 0⁆ x₂ (v 1) -
        wedge3 (R := R) ⁅x₁, v 1⁆ x₂ (v 0) -
        wedge3 (R := R) ⁅x₂, v 0⁆ x₁ (v 1) +
        wedge3 (R := R) ⁅x₂, v 1⁆ x₁ (v 0)
      map_update_add' := fun v i a b ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;>
          first | omega | (simp [wedge3_add_left, wedge3_add_right]; abel)
      map_update_smul' := fun v i c a ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;>
          first | omega | (simp [wedge3_smul_left, wedge3_smul_right]; module)
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;>
          first | omega | (dsimp at hv ⊢; rw [hv]; abel) }

@[simp] private lemma schoutenLeft_wedge2 (x₁ x₂ y₁ y₂ : L) :
    schoutenLeft (R := R) x₁ x₂ (wedge2 (R := R) y₁ y₂) =
      wedge3 (R := R) ⁅x₁, y₁⁆ x₂ y₂ -
      wedge3 (R := R) ⁅x₁, y₂⁆ x₂ y₁ -
      wedge3 (R := R) ⁅x₂, y₁⁆ x₁ y₂ +
      wedge3 (R := R) ⁅x₂, y₂⁆ x₁ y₁ := by
  simp [schoutenLeft, wedge2_def]

/-- The Schouten–Nijenhuis bracket `[X, Y] ∈ ⋀[R]^3 L` of two bivectors `X, Y ∈ ⋀[R]^2 L`. -/
noncomputable def schoutenBracket : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L →ₗ[R] ⋀[R]^3 L :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun u ↦ schoutenLeft (R := R) (u 0) (u 1)
      map_update_add' := fun u i a b ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;>
          first | omega |
          (apply linearMap_wedge2_ext; intro y₁ y₂
           simp [wedge3_add_left, wedge3_add_mid]; abel)
      map_update_smul' := fun u i c a ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;>
          first | omega |
          (apply linearMap_wedge2_ext; intro y₁ y₂
           simp [wedge3_smul_left, wedge3_smul_mid]; module)
      map_eq_zero_of_eq' := fun u i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;>
          first | omega |
          (dsimp at hv ⊢; apply linearMap_wedge2_ext; intro y₁ y₂; simp [hv]) }

@[simp] theorem schoutenBracket_wedge2_wedge2 (x₁ x₂ y₁ y₂ : L) :
    schoutenBracket (R := R) (wedge2 (R := R) x₁ x₂) (wedge2 (R := R) y₁ y₂) =
      wedge3 (R := R) ⁅x₁, y₁⁆ x₂ y₂ -
      wedge3 (R := R) ⁅x₁, y₂⁆ x₂ y₁ -
      wedge3 (R := R) ⁅x₂, y₁⁆ x₁ y₂ +
      wedge3 (R := R) ⁅x₂, y₂⁆ x₁ y₁ := by
  rw [schoutenBracket, wedge2_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact schoutenLeft_wedge2 x₁ x₂ y₁ y₂

theorem schoutenBracket_symm (X Y : ⋀[R]^2 L) :
    schoutenBracket (R := R) X Y = schoutenBracket (R := R) Y X := by
  have hlin : (schoutenBracket (R := R)).flip Y = schoutenBracket (R := R) Y := by
    apply linearMap_wedge2_ext; intro x₁ x₂
    rw [LinearMap.flip_apply]
    have hlin2 : schoutenBracket (R := R) (wedge2 (R := R) x₁ x₂) =
        (schoutenBracket (R := R)).flip (wedge2 (R := R) x₁ x₂) := by
      apply linearMap_wedge2_ext; intro y₁ y₂
      rw [LinearMap.flip_apply, schoutenBracket_wedge2_wedge2, schoutenBracket_wedge2_wedge2]
      rw [← lie_skew x₁ y₁, ← lie_skew x₁ y₂, ← lie_skew x₂ y₁, ← lie_skew x₂ y₂]
      simp only [wedge3_neg_left, wedge3_swap_right (R := R) _ x₂ y₂,
        wedge3_swap_right (R := R) _ x₂ y₁, wedge3_swap_right (R := R) _ x₁ y₂,
        wedge3_swap_right (R := R) _ x₁ y₁]
      abel
    exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] ⋀[R]^3 L ↦ f Y) hlin2
  exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] ⋀[R]^3 L ↦ f X) hlin

private lemma adWedge3_schouten_cross (x x₁ x₂ y₁ y₂ : L) :
    adWedge3 (R := R) x
      (schoutenBracket (R := R) (wedge2 (R := R) x₁ x₂) (wedge2 (R := R) y₁ y₂)) =
      (wedge3 (R := R) ⁅x, ⁅x₁, y₁⁆⁆ x₂ y₂ + wedge3 (R := R) ⁅x₁, y₁⁆ ⁅x, x₂⁆ y₂ +
        wedge3 (R := R) ⁅x₁, y₁⁆ x₂ ⁅x, y₂⁆) -
        (wedge3 (R := R) ⁅x, ⁅x₁, y₂⁆⁆ x₂ y₁ + wedge3 (R := R) ⁅x₁, y₂⁆ ⁅x, x₂⁆ y₁ +
         wedge3 (R := R) ⁅x₁, y₂⁆ x₂ ⁅x, y₁⁆) -
        (wedge3 (R := R) ⁅x, ⁅x₂, y₁⁆⁆ x₁ y₂ + wedge3 (R := R) ⁅x₂, y₁⁆ ⁅x, x₁⁆ y₂ +
         wedge3 (R := R) ⁅x₂, y₁⁆ x₁ ⁅x, y₂⁆) +
        (wedge3 (R := R) ⁅x, ⁅x₂, y₂⁆⁆ x₁ y₁ + wedge3 (R := R) ⁅x₂, y₂⁆ ⁅x, x₁⁆ y₁ +
         wedge3 (R := R) ⁅x₂, y₂⁆ x₁ ⁅x, y₁⁆) := by
  rw [schoutenBracket_wedge2_wedge2, map_add, map_sub, map_sub,
    adWedge3_wedge3, adWedge3_wedge3, adWedge3_wedge3, adWedge3_wedge3]

end SchoutenAndTriangular

section CoboundaryBialgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma dualBracket_adWedge2_wedge2
    (α β γ : Module.Dual ℝ L) (x x₁ x₂ y₁ y₂ : L) :
    dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) α
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) β γ) x =
      (α ⁅x, x₁⁆ * (β ⁅x₂, y₁⁆ * γ y₂ - β y₂ * γ ⁅x₂, y₁⁆ +
        β y₁ * γ ⁅x₂, y₂⁆ - β ⁅x₂, y₂⁆ * γ y₁) -
       α x₂ * (β ⁅⁅x, x₁⁆, y₁⁆ * γ y₂ - β y₂ * γ ⁅⁅x, x₁⁆, y₁⁆ +
        β y₁ * γ ⁅⁅x, x₁⁆, y₂⁆ - β ⁅⁅x, x₁⁆, y₂⁆ * γ y₁)) +
      (α x₁ * (β ⁅⁅x, x₂⁆, y₁⁆ * γ y₂ - β y₂ * γ ⁅⁅x, x₂⁆, y₁⁆ +
        β y₁ * γ ⁅⁅x, x₂⁆, y₂⁆ - β ⁅⁅x, x₂⁆, y₂⁆ * γ y₁) -
       α ⁅x, x₂⁆ * (β ⁅x₁, y₁⁆ * γ y₂ - β y₂ * γ ⁅x₁, y₁⁆ +
        β y₁ * γ ⁅x₁, y₂⁆ - β ⁅x₁, y₂⁆ * γ y₁)) := by
  simp only [dualBracketOfCocycle_apply, adCoboundary_apply, adWedge2_wedge2,
    map_add, pairWedge2_wedge2]
  ring

private lemma dualJacobiator_adCoboundary_cross
    (α β γ : Module.Dual ℝ L) (x x₁ x₂ y₁ y₂ : L) :
    (1 / 2 : ℝ) * (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) α
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) β γ) x +
    dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) β
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) γ α) x +
    dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) γ
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) α β) x +
    dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) α
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) β γ) x +
    dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) β
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) γ α) x +
    dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) y₁ y₂)) γ
      (dualBracketOfCocycle (adCoboundary (R := ℝ) (wedge2 (R := ℝ) x₁ x₂)) α β) x) -
    (1 / 2 : ℝ) * pairWedge3 α β γ (adWedge3 (R := ℝ) x
      (schoutenBracket (R := ℝ) (wedge2 (R := ℝ) x₁ x₂) (wedge2 (R := ℝ) y₁ y₂))) = 0 := by
  rw [dualBracket_adWedge2_wedge2 α β γ x x₁ x₂ y₁ y₂,
    dualBracket_adWedge2_wedge2 β γ α x x₁ x₂ y₁ y₂,
    dualBracket_adWedge2_wedge2 γ α β x x₁ x₂ y₁ y₂,
    dualBracket_adWedge2_wedge2 α β γ x y₁ y₂ x₁ x₂,
    dualBracket_adWedge2_wedge2 β γ α x y₁ y₂ x₁ x₂,
    dualBracket_adWedge2_wedge2 γ α β x y₁ y₂ x₁ x₂,
    adWedge3_schouten_cross]
  simp only [map_add, map_sub, pairWedge3_wedge3]
  have hj1 : ⁅x, ⁅x₁, y₁⁆⁆ = ⁅⁅x, x₁⁆, y₁⁆ + ⁅x₁, ⁅x, y₁⁆⁆ := leibniz_lie x x₁ y₁
  have hj2 : ⁅x, ⁅x₁, y₂⁆⁆ = ⁅⁅x, x₁⁆, y₂⁆ + ⁅x₁, ⁅x, y₂⁆⁆ := leibniz_lie x x₁ y₂
  have hj3 : ⁅x, ⁅x₂, y₁⁆⁆ = ⁅⁅x, x₂⁆, y₁⁆ + ⁅x₂, ⁅x, y₁⁆⁆ := leibniz_lie x x₂ y₁
  have hj4 : ⁅x, ⁅x₂, y₂⁆⁆ = ⁅⁅x, x₂⁆, y₂⁆ + ⁅x₂, ⁅x, y₂⁆⁆ := leibniz_lie x x₂ y₂
  have ha1 := congrArg α hj1; have hb1 := congrArg β hj1; have hc1 := congrArg γ hj1
  have ha2 := congrArg α hj2; have hb2 := congrArg β hj2; have hc2 := congrArg γ hj2
  have ha3 := congrArg α hj3; have hb3 := congrArg β hj3; have hc3 := congrArg γ hj3
  have ha4 := congrArg α hj4; have hb4 := congrArg β hj4; have hc4 := congrArg γ hj4
  simp only [map_add] at ha1 hb1 hc1 ha2 hb2 hc2 ha3 hb3 hc3 ha4 hb4 hc4
  rw [ha1, hb1, hc1, ha2, hb2, hc2, ha3, hb3, hc3, ha4, hb4, hc4]
  have hneg : ∀ (f : Module.Dual ℝ L) (a b : L), f ⁅a, b⁆ = -f ⁅b, a⁆ := fun f a b ↦ by
    have h := congrArg f (lie_skew a b)
    rw [map_neg] at h
    exact h.symm
  rw [hneg α x₁ ⁅x, y₁⁆, hneg β x₁ ⁅x, y₁⁆, hneg γ x₁ ⁅x, y₁⁆,
    hneg α x₁ ⁅x, y₂⁆, hneg β x₁ ⁅x, y₂⁆, hneg γ x₁ ⁅x, y₂⁆,
    hneg α x₂ ⁅x, y₁⁆, hneg β x₂ ⁅x, y₁⁆, hneg γ x₂ ⁅x, y₁⁆,
    hneg α x₂ ⁅x, y₂⁆, hneg β x₂ ⁅x, y₂⁆, hneg γ x₂ ⁅x, y₂⁆,
    hneg α y₁ x₁, hneg β y₁ x₁, hneg γ y₁ x₁,
    hneg α y₂ x₁, hneg β y₂ x₁, hneg γ y₂ x₁,
    hneg α y₁ x₂, hneg β y₁ x₂, hneg γ y₁ x₂,
    hneg α y₂ x₂, hneg β y₂ x₂, hneg γ y₂ x₂]
  ring

private lemma adCoboundary_add (a b : ⋀[ℝ]^2 L) :
    adCoboundary (R := ℝ) (a + b) = adCoboundary (R := ℝ) a + adCoboundary (R := ℝ) b := by
  ext y; simp [map_add]

private lemma adCoboundary_smul (c : ℝ) (a : ⋀[ℝ]^2 L) :
    adCoboundary (R := ℝ) (c • a) = c • adCoboundary (R := ℝ) a := by
  ext y; simp [map_smul]

private lemma dualBracketOfCocycle_add_left (ξ₁ ξ₂ : L →ₗ[ℝ] ⋀[ℝ]^2 L) (α β : Module.Dual ℝ L) :
    dualBracketOfCocycle (ξ₁ + ξ₂) α β =
      dualBracketOfCocycle ξ₁ α β + dualBracketOfCocycle ξ₂ α β := by
  ext y; simp [dualBracketOfCocycle_apply, map_add]

private lemma dualBracketOfCocycle_smul_left (c : ℝ) (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L)
    (α β : Module.Dual ℝ L) :
    dualBracketOfCocycle (c • ξ) α β = c • dualBracketOfCocycle ξ α β := by
  ext y; simp [dualBracketOfCocycle_apply, map_smul]

private noncomputable def dualJacobiBilin (α β γ : Module.Dual ℝ L) (x : L) :
    ⋀[ℝ]^2 L →ₗ[ℝ] ⋀[ℝ]^2 L →ₗ[ℝ] ℝ where
  toFun r₁ :=
    { toFun := fun r₂ ↦
        (1 / 2 : ℝ) * (dualBracketOfCocycle (adCoboundary (R := ℝ) r₁) α
          (dualBracketOfCocycle (adCoboundary (R := ℝ) r₂) β γ) x +
        dualBracketOfCocycle (adCoboundary (R := ℝ) r₁) β
          (dualBracketOfCocycle (adCoboundary (R := ℝ) r₂) γ α) x +
        dualBracketOfCocycle (adCoboundary (R := ℝ) r₁) γ
          (dualBracketOfCocycle (adCoboundary (R := ℝ) r₂) α β) x +
        dualBracketOfCocycle (adCoboundary (R := ℝ) r₂) α
          (dualBracketOfCocycle (adCoboundary (R := ℝ) r₁) β γ) x +
        dualBracketOfCocycle (adCoboundary (R := ℝ) r₂) β
          (dualBracketOfCocycle (adCoboundary (R := ℝ) r₁) γ α) x +
        dualBracketOfCocycle (adCoboundary (R := ℝ) r₂) γ
          (dualBracketOfCocycle (adCoboundary (R := ℝ) r₁) α β) x) -
        (1 / 2 : ℝ) * pairWedge3 α β γ
          (adWedge3 (R := ℝ) x (schoutenBracket (R := ℝ) r₁ r₂))
      map_add' := fun a b ↦ by
        simp only [adCoboundary_add, dualBracketOfCocycle_add_left, map_add, LinearMap.add_apply]
        ring
      map_smul' := fun c a ↦ by
        simp only [adCoboundary_smul, dualBracketOfCocycle_smul_left,
          map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' a b := by
    refine LinearMap.ext fun r₂ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      adCoboundary_add, dualBracketOfCocycle_add_left, map_add]
    ring
  map_smul' c a := by
    refine LinearMap.ext fun r₂ ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, RingHom.id_apply, adCoboundary_smul, dualBracketOfCocycle_smul_left, map_smul]
    ring

/-- Exact relation between the dual Jacobiator of `ad r` and `ad_x [r, r]`. -/
theorem dualJacobiator_adCoboundary (r : ⋀[ℝ]^2 L) (α β γ : Module.Dual ℝ L) (x : L) :
    dualJacobiator (adCoboundary (R := ℝ) r) α β γ x =
      (1 / 2 : ℝ) * pairWedge3 α β γ (adWedge3 (R := ℝ) x (schoutenBracket (R := ℝ) r r)) := by
  have h2 : dualJacobiBilin α β γ x = 0 := by
    apply linearMap_wedge2_ext; intro x₁ x₂
    apply linearMap_wedge2_ext; intro y₁ y₂
    exact dualJacobiator_adCoboundary_cross α β γ x x₁ x₂ y₁ y₂
  have hQ0 : dualJacobiBilin α β γ x r r = 0 := by
    rw [h2]; rfl
  dsimp only [dualJacobiBilin, LinearMap.coe_mk, AddHom.coe_mk] at hQ0
  rw [dualJacobiator_def]
  dsimp only [LinearMap.add_apply]
  linear_combination hQ0

/-- A bivector `r ∈ ⋀[ℝ]^2 V` vanishing against all dual pairs `pairWedge2 α β` is zero. -/
theorem eq_zero_of_forall_pairWedge2_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ⋀[ℝ]^2 V} (h : ∀ α β : Module.Dual ℝ V, pairWedge2 α β r = 0) : r = 0 := by
  classical
  obtain ⟨I, b⟩ := Module.Free.exists_basis ℝ V
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let B := b.exteriorPower 2
  apply B.repr.injective
  rw [map_zero]
  ext s
  rw [Finsupp.zero_apply, exteriorPower.basis_repr_apply ℝ 2 b r s]
  let α : Module.Dual ℝ V := b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 0)
  let β : Module.Dual ℝ V := b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 1)
  have heq : exteriorPower.ιMultiDual ℝ 2 b s = pairWedge2 α β := by
    apply linearMap_wedge2_ext; intro x y
    rw [wedge2_def, exteriorPower.ιMultiDual_apply_ιMulti, ← wedge2_def, pairWedge2_wedge2,
      Matrix.det_fin_two]
    simp only [α, β, Module.Basis.coord_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [heq]
  exact h α β

/-- A trivector `t ∈ ⋀[ℝ]^3 V` vanishing against all dual triples `pairWedge3 α β γ` is zero. -/
theorem eq_zero_of_forall_pairWedge3_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {t : ⋀[ℝ]^3 V} (h : ∀ α β γ : Module.Dual ℝ V, pairWedge3 α β γ t = 0) : t = 0 := by
  classical
  obtain ⟨I, b⟩ := Module.Free.exists_basis ℝ V
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let B := b.exteriorPower 3
  apply B.repr.injective
  rw [map_zero]
  ext s
  rw [Finsupp.zero_apply, exteriorPower.basis_repr_apply ℝ 3 b t s]
  let α : Module.Dual ℝ V := b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 0)
  let β : Module.Dual ℝ V := b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 1)
  let γ : Module.Dual ℝ V := b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 2)
  have heq : exteriorPower.ιMultiDual ℝ 3 b s = pairWedge3 α β γ := by
    apply linearMap_wedge3_ext; intro x y z
    rw [wedge3_def, exteriorPower.ιMultiDual_apply_ιMulti, ← wedge3_def, pairWedge3_wedge3,
      Matrix.det_fin_three]
    simp only [α, β, γ, Module.Basis.coord_apply, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [heq]
  exact h α β γ

/-- Exact (coboundary) Lie bialgebra criterion: for any real Lie algebra `L` and bivector
`r ∈ ⋀^2 L`, `(L, ad r)` is a Lie bialgebra if and only if `[r, r] ∈ (⋀^3 L)^L`. -/
theorem isLieBialgebra_adCoboundary_iff_mem_invariantWedge3 {r : ⋀[ℝ]^2 L} :
    IsLieBialgebra (adCoboundary (R := ℝ) r) ↔
      schoutenBracket (R := ℝ) r r ∈ invariantWedge3 ℝ L := by
  rw [isLieBialgebra_iff, isDualLieBracket_iff, mem_invariantWedge3_iff]
  refine ⟨fun hbi x ↦ eq_zero_of_forall_pairWedge3_eq_zero fun α β γ ↦ ?_, fun hr ↦ ?_⟩
  · have h0 := congrArg (fun f : Module.Dual ℝ L ↦ f x) (hbi.2 α β γ)
    change dualJacobiator (adCoboundary (R := ℝ) r) α β γ x = 0 at h0
    rw [dualJacobiator_adCoboundary] at h0
    linarith
  · refine ⟨isLieOneCocycleWedge2_adCoboundary r, fun α β γ ↦ ?_⟩
    ext x
    change dualJacobiator (adCoboundary (R := ℝ) r) α β γ x = 0
    rw [dualJacobiator_adCoboundary, hr x, map_zero, mul_zero]

/-- If `[r, r] = 0`, then `(L, ad r)` is a Lie bialgebra. -/
theorem isLieBialgebra_adCoboundary_of_cybe {r : ⋀[ℝ]^2 L}
    (hr : schoutenBracket (R := ℝ) r r = 0) :
    IsLieBialgebra (adCoboundary (R := ℝ) r) :=
  isLieBialgebra_adCoboundary_iff_mem_invariantWedge3.mpr (by rw [hr]; exact Submodule.zero_mem _)

/-- A Lie bialgebra structure `ξ` on `L` is *triangular* if `ξ = ad r` for some bivector `r`
satisfying the classical Yang–Baxter equation `[r, r] = 0`. -/
def IsTriangularBialgebra (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) : Prop :=
  ∃ r : ⋀[ℝ]^2 L, ξ = adCoboundary (R := ℝ) r ∧ schoutenBracket (R := ℝ) r r = 0

/-- A Lie bialgebra structure `ξ` on `L` is *quasi-triangular* if `ξ = ad r` for some bivector `r`
whose Schouten square `[r, r]` is `L`-invariant. -/
def IsQuasiTriangularBialgebra (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) : Prop :=
  ∃ r : ⋀[ℝ]^2 L, ξ = adCoboundary (R := ℝ) r ∧
    schoutenBracket (R := ℝ) r r ∈ invariantWedge3 ℝ L

theorem isTriangularBialgebra_def (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    IsTriangularBialgebra ξ ↔
      ∃ r : ⋀[ℝ]^2 L, ξ = adCoboundary (R := ℝ) r ∧ schoutenBracket (R := ℝ) r r = 0 := by
  rfl

theorem isQuasiTriangularBialgebra_def (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    IsQuasiTriangularBialgebra ξ ↔
      ∃ r : ⋀[ℝ]^2 L, ξ = adCoboundary (R := ℝ) r ∧
        schoutenBracket (R := ℝ) r r ∈ invariantWedge3 ℝ L := by
  rfl

/-- Every quasi-triangular coboundary map defines a Lie bialgebra structure. -/
theorem isLieBialgebra_of_isQuasiTriangular {ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L}
    (h : IsQuasiTriangularBialgebra ξ) : IsLieBialgebra ξ := by
  rcases h with ⟨r, rfl, hr⟩
  exact isLieBialgebra_adCoboundary_iff_mem_invariantWedge3.mpr hr

/-- Every triangular coboundary map is quasi-triangular. -/
theorem isQuasiTriangular_of_isTriangular {ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L}
    (h : IsTriangularBialgebra ξ) : IsQuasiTriangularBialgebra ξ := by
  rcases h with ⟨r, rfl, hr⟩
  exact ⟨r, rfl, by rw [hr]; exact Submodule.zero_mem _⟩

end CoboundaryBialgebra

end Papers.arxiv_2310_12966
