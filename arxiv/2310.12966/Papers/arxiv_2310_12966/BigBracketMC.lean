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

public import Papers.arxiv_2310_12966.BigBracket
public import Papers.arxiv_2310_12966.SchoutenBracket
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Big Bracket Encodings, Maurer–Cartan Characterization, and Coupling Expansion

This module formalizes the Big Bracket encodings of brackets, bivectors, trivectors, cobrackets,
and trivector-valued maps, together with Theorem 3.4 (`thm:MC`), Lemma 3.5 (`lem:coboundaryMC`),
and Proposition 5.1 (`prop:MC-expand`) of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras
and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.encodeBivector`, `encodeTrivector`, `encodeBracket`,
  `encodeLieBracket`, `encodeCocycle`, `encodeTrivectorMap`: canonical linear embeddings into
  `BigAlgebra V`.
* `Papers.arxiv_2310_12966.ceDiff`: Chevalley–Eilenberg differential `δ = {μ, ·}` on
  `BigAlgebra L`.
* `Papers.arxiv_2310_12966.bivectorCocycleBracket`: canonical trivector `{r, R} ∈ ⋀^3 V`.
* `Papers.arxiv_2310_12966.cobrackSquare`: canonical map `V →ₗ ⋀^3 V` representing `{R, R}`
  and pairing with `pairWedge3` as `2 * dualJacobiator R`.
* `Papers.arxiv_2310_12966.couplingTrivector`: coupling trivector `Ψ = [r, r] + 2 {r, R}`.

## Main results

* `Papers.arxiv_2310_12966.thm_MC`, `thm_MC_lieAlgebra`: **Theorem 3.4** (`thm:MC`).
* `Papers.arxiv_2310_12966.lem_coboundaryMC`: **Lemma 3.5** (`lem:coboundaryMC`).
* `Papers.arxiv_2310_12966.prop_MC_expand`: **Proposition 5.1** (`prop:MC-expand`).
* `Papers.arxiv_2310_12966.cobrackSquare_decomp`: explicit pointwise identity
  `cobrackSquare (adCoboundary r + R) x = cobrackSquare R x + adWedge3 x (couplingTrivector r R)`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Sections 3 and 5.1.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Exterior Operations, Dual Jacobiator, and Cobracket Square -/

section ExteriorBridges

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def liftWedge2 {N : Type*} [AddCommGroup N] [Module ℝ N]
    (f : V →ₗ[ℝ] V →ₗ[ℝ] N) (hself : ∀ x, f x x = 0) : ⋀[ℝ]^2 V →ₗ[ℝ] N :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ f (v 0) (v 1)
      map_update_add' := fun v i a b ↦ by
        fin_cases i <;> simp [map_add]
      map_update_smul' := fun v i c a ↦ by
        fin_cases i <;> simp [map_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · dsimp at hv ⊢; rw [hv]; exact hself _
        · dsimp at hv ⊢; rw [hv]; exact hself _
        · exact absurd rfl hij }

private lemma liftWedge2_wedge2 {N : Type*} [AddCommGroup N] [Module ℝ N]
    (f : V →ₗ[ℝ] V →ₗ[ℝ] N) (hself : ∀ x, f x x = 0) (x y : V) :
    liftWedge2 f hself (wedge2 (R := ℝ) x y) = f x y := by
  rw [liftWedge2, wedge2_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private noncomputable def liftWedge3 {N : Type*} [AddCommGroup N] [Module ℝ N]
    (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] N)
    (h01 : ∀ x z, f x x z = 0) (h12 : ∀ x y, f x y y = 0) (h02 : ∀ x y, f x y x = 0) :
    ⋀[ℝ]^3 V →ₗ[ℝ] N :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ f (v 0) (v 1) (v 2)
      map_update_add' := fun v i a b ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | simp [map_add]
      map_update_smul' := fun v i c a ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | simp [map_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · dsimp at hv ⊢; rw [hv]; exact h01 _ _
        · dsimp at hv ⊢; rw [hv]; exact h02 _ _
        · dsimp at hv ⊢; rw [hv]; exact h01 _ _
        · exact absurd rfl hij
        · dsimp at hv ⊢; rw [hv]; exact h12 _ _
        · dsimp at hv ⊢; rw [hv]; exact h02 _ _
        · dsimp at hv ⊢; rw [hv]; exact h12 _ _
        · exact absurd rfl hij }

private lemma liftWedge3_wedge3 {N : Type*} [AddCommGroup N] [Module ℝ N]
    (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] N)
    (h01 : ∀ x z, f x x z = 0) (h12 : ∀ x y, f x y y = 0) (h02 : ∀ x y, f x y x = 0)
    (x y z : V) : liftWedge3 f h01 h12 h02 (wedge3 (R := ℝ) x y z) = f x y z := by
  rw [liftWedge3, wedge3_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Adjoint-type derivation `x ↦ (u ∧ v ↦ μ x u ∧ v + u ∧ μ x v)` for a bilinear map `μ`. -/
noncomputable def adWedge2OfBilin (μ : V →ₗ[ℝ] V →ₗ[ℝ] V) (x : V) :
    ⋀[ℝ]^2 V →ₗ[ℝ] ⋀[ℝ]^2 V :=
  liftWedge2
    { toFun := fun u ↦
        { toFun := fun v ↦ wedge2 (R := ℝ) (μ x u) v + wedge2 (R := ℝ) u (μ x v)
          map_add' := fun v₁ v₂ ↦ by simp; abel
          map_smul' := fun c v ↦ by simp [smul_add] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp; abel
      map_smul' := fun c u ↦ by ext v; simp [smul_add] }
    (fun u ↦ by dsimp; rw [wedge2_swap (R := ℝ) u (μ x u), neg_add_cancel])

@[simp] theorem adWedge2OfBilin_wedge2 (μ : V →ₗ[ℝ] V →ₗ[ℝ] V) (x u v : V) :
    adWedge2OfBilin μ x (wedge2 (R := ℝ) u v) =
      wedge2 (R := ℝ) (μ x u) v + wedge2 (R := ℝ) u (μ x v) :=
  liftWedge2_wedge2 _ _ u v

/-- Exterior wedge `⋀^2 V × V → ⋀^3 V` sending `(a ∧ b, c) ↦ a ∧ b ∧ c`. -/
noncomputable def bivectorWedgeVec : ⋀[ℝ]^2 V →ₗ[ℝ] V →ₗ[ℝ] ⋀[ℝ]^3 V :=
  liftWedge2 (N := V →ₗ[ℝ] ⋀[ℝ]^3 V)
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ wedge3 (R := ℝ) a b c
              map_add' := fun c₁ c₂ ↦ wedge3_add_right a b c₁ c₂
              map_smul' := fun t c ↦ wedge3_smul_right t a b c }
          map_add' := fun b₁ b₂ ↦ by ext c; simp
          map_smul' := fun t b ↦ by ext c; simp }
      map_add' := fun a₁ a₂ ↦ by ext b c; simp
      map_smul' := fun t a ↦ by ext b c; simp }
    (fun a ↦ by ext c; simp)

@[simp] theorem bivectorWedgeVec_wedge2 (a b c : V) :
    bivectorWedgeVec (wedge2 (R := ℝ) a b) c = wedge3 (R := ℝ) a b c :=
  congrArg (fun f : V →ₗ[ℝ] ⋀[ℝ]^3 V ↦ f c) (liftWedge2_wedge2 _ _ a b)

/-- Canonical pairing of `bivectorWedgeVec ω u` against three covectors. -/
theorem pairWedge3_bivectorWedgeVec (α β γ : Module.Dual ℝ V) (ω : ⋀[ℝ]^2 V) (u : V) :
    pairWedge3 α β γ (bivectorWedgeVec ω u) =
      pairWedge2 α β ω * γ u + pairWedge2 β γ ω * α u + pairWedge2 γ α ω * β u := by
  have h : (pairWedge3 α β γ).comp ((bivectorWedgeVec (V := V)).flip u) =
      γ u • pairWedge2 α β + α u • pairWedge2 β γ + β u • pairWedge2 γ α := by
    apply linearMap_wedge2_ext; intro a b
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, bivectorWedgeVec_wedge2,
      pairWedge3_wedge3, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pairWedge2_wedge2]
    ring
  simpa [mul_comm] using congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] ℝ ↦ f ω) h

/-- Canonical trivector `{r, R} ∈ ⋀^3 V` pairing a bivector `r ∈ ⋀^2 V` with a linear map
`R : V →ₗ ⋀^2 V`, given on decomposable bivectors by `R y₂ ∧ y₁ - R y₁ ∧ y₂`. -/
noncomputable def bivectorCocycleBracket :
    ⋀[ℝ]^2 V →ₗ[ℝ] (V →ₗ[ℝ] ⋀[ℝ]^2 V) →ₗ[ℝ] ⋀[ℝ]^3 V :=
  liftWedge2 (N := (V →ₗ[ℝ] ⋀[ℝ]^2 V) →ₗ[ℝ] ⋀[ℝ]^3 V)
    { toFun := fun y₁ ↦
        { toFun := fun y₂ ↦
            { toFun := fun R ↦ bivectorWedgeVec (R y₂) y₁ - bivectorWedgeVec (R y₁) y₂
              map_add' := fun R₁ R₂ ↦ by simp only [LinearMap.add_apply, map_add]; abel
              map_smul' := fun c R ↦ by
                simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub] }
          map_add' := fun a b ↦ by
            refine LinearMap.ext fun R ↦ ?_
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]; abel
          map_smul' := fun c a ↦ by
            refine LinearMap.ext fun R ↦ ?_
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
              RingHom.id_apply, smul_sub] }
      map_add' := fun a b ↦ by
        refine LinearMap.ext fun y₂ ↦ LinearMap.ext fun R ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]; abel
      map_smul' := fun c a ↦ by
        refine LinearMap.ext fun y₂ ↦ LinearMap.ext fun R ↦ ?_
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          RingHom.id_apply, smul_sub] }
    (fun y ↦ by refine LinearMap.ext fun R ↦ ?_; exact sub_self _)

@[simp] theorem bivectorCocycleBracket_wedge2 (y₁ y₂ : V) (R : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    bivectorCocycleBracket (wedge2 (R := ℝ) y₁ y₂) R =
      bivectorWedgeVec (R y₂) y₁ - bivectorWedgeVec (R y₁) y₂ :=
  congrArg (fun f : (V →ₗ[ℝ] ⋀[ℝ]^2 V) →ₗ[ℝ] ⋀[ℝ]^3 V ↦ f R) (liftWedge2_wedge2 _ _ y₁ y₂)

/-- Transpose bracket `ξ^t : V* →ₗ V* →ₗ V*` on a real vector space `V`. -/
noncomputable def vecDualBracket (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V where
  toFun α :=
    { toFun := fun β ↦
        { toFun := fun x ↦ pairWedge2 α β (ξ x)
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun c x ↦ by simp [map_smul] }
      map_add' := fun β₁ β₂ ↦ by
        ext x
        have h : pairWedge2 α (β₁ + β₂) = pairWedge2 α β₁ + pairWedge2 α β₂ := by
          apply linearMap_wedge2_ext; intro u v; simp; ring
        exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] ℝ ↦ f (ξ x)) h
      map_smul' := fun c β ↦ by
        ext x
        have h : pairWedge2 α (c • β) = c • pairWedge2 α β := by
          apply linearMap_wedge2_ext; intro u v; simp; ring
        exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] ℝ ↦ f (ξ x)) h }
  map_add' α₁ α₂ := by
    ext β x
    have h : pairWedge2 (α₁ + α₂) β = pairWedge2 α₁ β + pairWedge2 α₂ β := by
      apply linearMap_wedge2_ext; intro u v; simp; ring
    exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] ℝ ↦ f (ξ x)) h
  map_smul' c α := by
    ext β x
    have h : pairWedge2 (c • α) β = c • pairWedge2 α β := by
      apply linearMap_wedge2_ext; intro u v; simp; ring
    exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] ℝ ↦ f (ξ x)) h

@[simp] theorem vecDualBracket_apply (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V)
    (α β : Module.Dual ℝ V) (x : V) :
    vecDualBracket ξ α β x = pairWedge2 α β (ξ x) := by rfl

/-- Canonical trivector-valued map `cobrackSquare R : V →ₗ ⋀^3 V` representing the Big Bracket
square `{R, R} ∈ C^1(V, ⋀^3 V)`, defined by `x ↦ 2 • {R x, R}`. -/
noncomputable def cobrackSquare (R : V →ₗ[ℝ] ⋀[ℝ]^2 V) : V →ₗ[ℝ] ⋀[ℝ]^3 V where
  toFun x := (2 : ℝ) • bivectorCocycleBracket (R x) R
  map_add' x y := by simp only [map_add, LinearMap.add_apply, smul_add]
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
    rw [smul_comm]

@[simp] theorem cobrackSquare_apply (R : V →ₗ[ℝ] ⋀[ℝ]^2 V) (x : V) :
    cobrackSquare R x = (2 : ℝ) • bivectorCocycleBracket (R x) R := by rfl

theorem pairWedge3_bivectorCocycleBracket (R : V →ₗ[ℝ] ⋀[ℝ]^2 V)
    (α β γ : Module.Dual ℝ V) (r : ⋀[ℝ]^2 V) :
    pairWedge3 α β γ (bivectorCocycleBracket r R) =
      pairWedge2 α (vecDualBracket R β γ) r +
      pairWedge2 β (vecDualBracket R γ α) r +
      pairWedge2 γ (vecDualBracket R α β) r := by
  have h : (pairWedge3 α β γ).comp ((bivectorCocycleBracket (V := V)).flip R) =
      pairWedge2 α (vecDualBracket R β γ) +
      pairWedge2 β (vecDualBracket R γ α) +
      pairWedge2 γ (vecDualBracket R α β) := by
    apply linearMap_wedge2_ext; intro u v
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, bivectorCocycleBracket_wedge2,
      map_sub, pairWedge3_bivectorWedgeVec, LinearMap.add_apply, pairWedge2_wedge2,
      vecDualBracket_apply]
    ring
  exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] ℝ ↦ f r) h

theorem pairWedge3_cobrackSquare_vec (R : V →ₗ[ℝ] ⋀[ℝ]^2 V)
    (α β γ : Module.Dual ℝ V) (x : V) :
    pairWedge3 α β γ (cobrackSquare R x) =
      2 * (vecDualBracket R α (vecDualBracket R β γ) x +
           vecDualBracket R β (vecDualBracket R γ α) x +
           vecDualBracket R γ (vecDualBracket R α β) x) := by
  rw [cobrackSquare_apply, map_smul, smul_eq_mul, pairWedge3_bivectorCocycleBracket]
  simp only [vecDualBracket_apply]

end ExteriorBridges

section LieExteriorBridges

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

variable (L) in
/-- The Lie bracket of `L` viewed as a bilinear map `L →ₗ[ℝ] L →ₗ[ℝ] L`. -/
def lieBracketMap : L →ₗ[ℝ] L →ₗ[ℝ] L where
  toFun x :=
    { toFun := fun y ↦ ⁅x, y⁆
      map_add' := fun y₁ y₂ ↦ lie_add x y₁ y₂
      map_smul' := fun c y ↦ lie_smul c x y }
  map_add' x₁ x₂ := by ext y; exact add_lie x₁ x₂ y
  map_smul' c x := by ext y; exact smul_lie c x y

@[simp] theorem lieBracketMap_apply (x y : L) : lieBracketMap L x y = ⁅x, y⁆ := by rfl

private lemma lieBracketMap_skew : ∀ x : L, lieBracketMap L x x = 0 := fun x ↦ lie_self x

theorem adWedge2OfBilin_lieBracket (x : L) :
    adWedge2OfBilin (lieBracketMap L) x = adWedge2 (R := ℝ) x := by
  apply linearMap_wedge2_ext; intro u v
  simp [adWedge2OfBilin_wedge2, adWedge2_wedge2]

/-- The Chevalley–Eilenberg coboundary map `x ↦ ad_x Θ` on trivectors `Θ ∈ ⋀^3 L`. -/
noncomputable def adCoboundaryWedge3 (Θ : ⋀[ℝ]^3 L) : L →ₗ[ℝ] ⋀[ℝ]^3 L where
  toFun x := adWedge3 (R := ℝ) x Θ
  map_add' x y := by
    have h : adWedge3 (R := ℝ) (x + y) = adWedge3 (R := ℝ) x + adWedge3 (R := ℝ) y := by
      apply linearMap_wedge3_ext; intro u v w; simp [add_lie]; abel
    exact congrArg (fun f : ⋀[ℝ]^3 L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f Θ) h
  map_smul' c x := by
    have h : adWedge3 (R := ℝ) (c • x) = c • adWedge3 (R := ℝ) x := by
      apply linearMap_wedge3_ext; intro u v w; simp [smul_lie, smul_add]
    exact congrArg (fun f : ⋀[ℝ]^3 L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f Θ) h

@[simp] theorem adCoboundaryWedge3_apply (Θ : ⋀[ℝ]^3 L) (x : L) :
    adCoboundaryWedge3 Θ x = adWedge3 (R := ℝ) x Θ := by rfl

theorem vecDualBracket_eq_dualBracketOfCocycle (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L)
    (α β : Module.Dual ℝ L) :
    vecDualBracket ξ α β = dualBracketOfCocycle ξ α β := by
  ext x; rw [vecDualBracket_apply, dualBracketOfCocycle_apply]

/-- Pairing `cobrackSquare R x` against `α ∧ β ∧ γ` equals `2 * dualJacobiator R α β γ x`. -/
theorem pairWedge3_cobrackSquare (R : L →ₗ[ℝ] ⋀[ℝ]^2 L)
    (α β γ : Module.Dual ℝ L) (x : L) :
    pairWedge3 α β γ (cobrackSquare R x) = 2 * dualJacobiator R α β γ x := by
  rw [pairWedge3_cobrackSquare_vec, dualJacobiator_def]
  simp only [vecDualBracket_eq_dualBracketOfCocycle, LinearMap.add_apply]

/-- `cobrackSquare R` vanishes if and only if `R^t` satisfies the dual Jacobi identity. -/
theorem cobrackSquare_eq_zero_iff (R : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    cobrackSquare R = 0 ↔ IsDualLieBracket R := by
  rw [isDualLieBracket_iff_dualJacobiator_eq_zero]
  refine ⟨fun h α β γ ↦ ?_, fun h ↦ ?_⟩
  · ext x
    rw [LinearMap.zero_apply]
    have hx := congrArg (fun f : L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ pairWedge3 α β γ (f x)) h
    rw [pairWedge3_cobrackSquare, LinearMap.zero_apply, map_zero] at hx
    linarith
  · refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.zero_apply]
    refine eq_zero_of_forall_pairWedge3_eq_zero fun α β γ ↦ ?_
    rw [pairWedge3_cobrackSquare, h α β γ, LinearMap.zero_apply, mul_zero]

/-- On coboundaries `ad r₂`, `bivectorCocycleBracket r₁ (ad r₂)` equals `[r₁, r₂]`. -/
theorem bivectorCocycleBracket_adCoboundary (r₁ r₂ : ⋀[ℝ]^2 L) :
    bivectorCocycleBracket r₁ (adCoboundary (R := ℝ) r₂) =
      schoutenBracket (R := ℝ) r₁ r₂ := by
  have h : (bivectorCocycleBracket (V := L)).flip (adCoboundary (R := ℝ) r₂) =
      (schoutenBracket (R := ℝ)).flip r₂ := by
    apply linearMap_wedge2_ext; intro y₁ y₂
    have h2 :
        (bivectorWedgeVec (V := L)).flip y₁ ∘ₗ adWedge2 (R := ℝ) y₂ -
        (bivectorWedgeVec (V := L)).flip y₂ ∘ₗ adWedge2 (R := ℝ) y₁ =
          schoutenBracket (R := ℝ) (wedge2 (R := ℝ) y₁ y₂) := by
      apply linearMap_wedge2_ext; intro x₁ x₂
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, LinearMap.flip_apply, adWedge2_wedge2, adWedge2_wedge2,
        map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        bivectorWedgeVec_wedge2, bivectorWedgeVec_wedge2,
        bivectorWedgeVec_wedge2, bivectorWedgeVec_wedge2, schoutenBracket_symm,
        schoutenBracket_wedge2_wedge2]
      have hneg : ∀ a b c : L, wedge3 (R := ℝ) (-a) b c = -wedge3 (R := ℝ) a b c := fun a b c ↦ by
        have h := wedge3_smul_left (-1 : ℝ) a b c
        rw [neg_one_smul ℝ a, neg_one_smul ℝ (wedge3 (R := ℝ) a b c)] at h
        exact h
      rw [wedge3_swap_left (R := ℝ) ⁅y₂, x₂⁆ x₁ y₁, wedge3_swap_left (R := ℝ) ⁅y₁, x₂⁆ x₁ y₂,
        ← lie_skew x₁ y₂, ← lie_skew x₂ y₂, ← lie_skew x₁ y₁, ← lie_skew x₂ y₁]
      simp only [hneg]
      abel
    have h2' := congrArg (fun f : ⋀[ℝ]^2 L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f r₂) h2
    simpa [LinearMap.flip_apply, bivectorCocycleBracket_wedge2, adCoboundary_apply,
      schoutenBracket_symm] using h2'
  simpa [schoutenBracket_symm] using congrArg (fun f : ⋀[ℝ]^2 L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f r₁) h

/-- The coupling trivector `Ψ := [r, r] + 2 {r, R} ∈ ⋀^3 L` (`eq:Psi-def`, Section 5.1). -/
noncomputable def couplingTrivector (r : ⋀[ℝ]^2 L) (R : L →ₗ[ℝ] ⋀[ℝ]^2 L) : ⋀[ℝ]^3 L :=
  schoutenBracket (R := ℝ) r r + (2 : ℝ) • bivectorCocycleBracket r R

theorem couplingTrivector_def (r : ⋀[ℝ]^2 L) (R : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    couplingTrivector r R =
      schoutenBracket (R := ℝ) r r + (2 : ℝ) • bivectorCocycleBracket r R := by rfl

end LieExteriorBridges

/-! ### 2. Canonical Encodings into `BigAlgebra V` -/

section Encodings

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma bigInr_mul_self (x : V) : bigInr x * bigInr x = 0 := by
  rw [bigInr_apply]; exact ExteriorAlgebra.ι_sq_zero _

private lemma bigInr_mul_swap (x y : V) : bigInr y * bigInr x = -(bigInr x * bigInr y) := by
  rw [bigInr_apply, bigInr_apply]
  exact eq_neg_of_add_eq_zero_right (ι_mul_add_mul_ι (0, x) (0, y))

private lemma bigInr_mem_bigBideg (x : V) : bigInr x ∈ bigBideg 0 1 := by
  have h := bigInr_mul_mem_bigBideg x (one_mem_bigBideg (V := V))
  rwa [mul_one] at h

/-- Canonical embedding `⋀^2 V →ₗ BigAlgebra V` sending `x ∧ y ↦ bigInr x * bigInr y`. -/
noncomputable def encodeBivector : ⋀[ℝ]^2 V →ₗ[ℝ] BigAlgebra V :=
  liftWedge2
    { toFun := fun x ↦
        { toFun := fun y ↦ bigInr x * bigInr y
          map_add' := fun y₁ y₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun c y ↦ by rw [map_smul, mul_smul_comm]; rfl }
      map_add' := fun x₁ x₂ ↦ by ext y; simp only [LinearMap.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, add_mul]
      map_smul' := fun c x ↦ by ext y; simp only [LinearMap.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, map_smul, smul_mul_assoc, RingHom.id_apply] }
    bigInr_mul_self

@[simp] theorem encodeBivector_wedge2 (x y : V) :
    encodeBivector (wedge2 (R := ℝ) x y) = bigInr x * bigInr y :=
  liftWedge2_wedge2 _ _ x y

theorem encodeBivector_mem_bigBideg (r : ⋀[ℝ]^2 V) : encodeBivector r ∈ bigBideg 0 2 := by
  have hproj : ((bigBideg (V := V) 0 2).mkQ.comp encodeBivector) = 0 := by
    apply linearMap_wedge2_ext; intro u v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero, encodeBivector_wedge2]
    exact bigInr_mul_mem_bigBideg u (bigInr_mem_bigBideg v)
  have hr := congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] _ ↦ f r) hproj
  simpa [Submodule.Quotient.mk_eq_zero] using hr

theorem encodeBivector_mem_bigHomog (r : ⋀[ℝ]^2 V) : encodeBivector r ∈ bigHomog 2 :=
  bigBideg_le_bigHomog 0 2 (encodeBivector_mem_bigBideg r)

theorem bigContract_dual_bigContract_dual_encodeBivector
    (α β : Module.Dual ℝ V) (r : ⋀[ℝ]^2 V) :
    bigContract (β, (0 : V)) (bigContract (α, (0 : V)) (encodeBivector r)) =
      algebraMap ℝ (BigAlgebra V) (pairWedge2 α β r) := by
  have h : (bigContract (β, (0 : V))).comp
      ((bigContract (α, (0 : V))).comp encodeBivector) =
      (Algebra.linearMap ℝ (BigAlgebra V)).comp (pairWedge2 α β) := by
    apply linearMap_wedge2_ext; intro x y
    simp only [LinearMap.comp_apply, encodeBivector_wedge2, bigContract_mul, bigContract_bigInr,
      bigSign_bigInr, pairWedge2_wedge2, Algebra.linearMap_apply]
    rw [map_add, bigContract_mul, bigContract_algebraMap, zero_mul, zero_add,
      bigContract_mul, map_neg, bigContract_bigInr, bigContract_algebraMap, mul_zero, add_zero,
      AlgHom.commutes, bigContract_bigInr, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, mul_one, smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1; ring
  exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] BigAlgebra V ↦ f r) h

/-- `encodeBivector` is injective. -/
theorem encodeBivector_injective : Function.Injective (encodeBivector (V := V)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  refine eq_zero_of_forall_pairWedge2_eq_zero fun α β ↦ ?_
  have h := congrArg (fun a ↦ bigScalar (bigContract (β, (0 : V)) (bigContract (α, (0 : V)) a))) hr
  rw [bigContract_dual_bigContract_dual_encodeBivector, bigScalar_algebraMap,
    map_zero, map_zero, map_zero] at h
  exact h

/-- Canonical embedding `⋀^3 V →ₗ BigAlgebra V` sending
`x ∧ y ∧ z ↦ bigInr x * bigInr y * bigInr z`. -/
noncomputable def encodeTrivector : ⋀[ℝ]^3 V →ₗ[ℝ] BigAlgebra V :=
  liftWedge3
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ bigInr x * bigInr y * bigInr z
              map_add' := fun z₁ z₂ ↦ by rw [map_add, mul_add]
              map_smul' := fun c z ↦ by rw [map_smul, mul_smul_comm]; rfl }
          map_add' := fun y₁ y₂ ↦ by
            ext z; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
              mul_add, add_mul]
          map_smul' := fun c y ↦ by
            ext z; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
              mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ by
        ext y z; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul]
      map_smul' := fun c x ↦ by
        ext y z; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          smul_mul_assoc, RingHom.id_apply] }
    (fun x z ↦ by dsimp; rw [bigInr_mul_self, zero_mul])
    (fun x y ↦ by dsimp; rw [mul_assoc, bigInr_mul_self, mul_zero])
    (fun x y ↦ by dsimp; rw [bigInr_mul_swap y x, neg_mul, mul_assoc, bigInr_mul_self, mul_zero,
      neg_zero])

@[simp] theorem encodeTrivector_wedge3 (x y z : V) :
    encodeTrivector (wedge3 (R := ℝ) x y z) = bigInr x * bigInr y * bigInr z :=
  liftWedge3_wedge3 _ _ _ _ x y z

theorem encodeTrivector_mem_bigBideg (t : ⋀[ℝ]^3 V) : encodeTrivector t ∈ bigBideg 0 3 := by
  have hproj : ((bigBideg (V := V) 0 3).mkQ.comp encodeTrivector) = 0 := by
    apply linearMap_wedge3_ext; intro x y z
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero, encodeTrivector_wedge3, mul_assoc]
    exact bigInr_mul_mem_bigBideg x (bigInr_mul_mem_bigBideg y (bigInr_mem_bigBideg z))
  have ht := congrArg (fun f : ⋀[ℝ]^3 V →ₗ[ℝ] _ ↦ f t) hproj
  simpa [Submodule.Quotient.mk_eq_zero] using ht

theorem encodeTrivector_mem_bigHomog (t : ⋀[ℝ]^3 V) : encodeTrivector t ∈ bigHomog 3 :=
  bigBideg_le_bigHomog 0 3 (encodeTrivector_mem_bigBideg t)

theorem encodeTrivector_bivectorWedgeVec (ω : ⋀[ℝ]^2 V) (v : V) :
    encodeTrivector (bivectorWedgeVec ω v) = encodeBivector ω * bigInr v := by
  have h : encodeTrivector.comp ((bivectorWedgeVec (V := V)).flip v) =
      (LinearMap.mulRight ℝ (bigInr v)).comp encodeBivector := by
    apply linearMap_wedge2_ext; intro x y
    simp
  exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] BigAlgebra V ↦ f ω) h

theorem bigContract_dual_triple_encodeTrivector
    (α β γ : Module.Dual ℝ V) (t : ⋀[ℝ]^3 V) :
    bigContract (γ, (0 : V)) (bigContract (β, (0 : V))
      (bigContract (α, (0 : V)) (encodeTrivector t))) =
      algebraMap ℝ (BigAlgebra V) (pairWedge3 α β γ t) := by
  have h : (bigContract (γ, (0 : V))).comp ((bigContract (β, (0 : V))).comp
      ((bigContract (α, (0 : V))).comp encodeTrivector)) =
      (Algebra.linearMap ℝ (BigAlgebra V)).comp (pairWedge3 α β γ) := by
    apply linearMap_wedge3_ext; intro x y z
    have hstep : bigContract (α, (0 : V)) (bigInr x * bigInr y * bigInr z) =
        α x • encodeBivector (wedge2 (R := ℝ) y z) -
        α y • encodeBivector (wedge2 (R := ℝ) x z) +
        α z • encodeBivector (wedge2 (R := ℝ) x y) := by
      rw [mul_assoc, bigContract_mul, bigContract_bigInr, bigSign_bigInr,
        bigContract_mul, bigContract_bigInr, bigSign_bigInr, bigContract_bigInr]
      simp only [encodeBivector_wedge2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, mul_add, neg_mul, mul_neg, neg_neg, smul_neg]
      abel
    simp only [LinearMap.comp_apply, encodeTrivector_wedge3, hstep, map_add, map_sub, map_smul,
      bigContract_dual_bigContract_dual_encodeBivector, pairWedge2_wedge2, pairWedge3_wedge3,
      Algebra.linearMap_apply]
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul, ← add_smul, ← sub_smul]
  exact congrArg (fun f : ⋀[ℝ]^3 V →ₗ[ℝ] BigAlgebra V ↦ f t) h

/-- `encodeTrivector` is injective. -/
theorem encodeTrivector_injective : Function.Injective (encodeTrivector (V := V)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine eq_zero_of_forall_pairWedge3_eq_zero fun α β γ ↦ ?_
  have h := congrArg (fun a ↦ bigScalar (bigContract (γ, (0 : V))
    (bigContract (β, (0 : V)) (bigContract (α, (0 : V)) a)))) ht
  rw [bigContract_dual_triple_encodeTrivector, bigScalar_algebraMap,
    map_zero, map_zero, map_zero, map_zero] at h
  exact h

section FiniteDimEncodings

variable [FiniteDimensional ℝ V]

/-- Canonical encoding of a bilinear bracket `μ : V →ₗ V →ₗ V` into `bigBideg 2 1 ⊆ BigAlgebra V`
using the convention `-(1/2) ∑ i j, e^i ∧ e^j ∧ μ(e_i, e_j)` so that `{{μ, x}, y} = μ(x, y)` and
`{μ, r} = ad r` hold with sign `+1`. -/
noncomputable def encodeBracket (μ : V →ₗ[ℝ] V →ₗ[ℝ] V) : BigAlgebra V :=
  let b := Module.finBasis ℝ V
  (-(1 / 2 : ℝ)) • ∑ i, ∑ j,
    bigInl (b.dualBasis i) * bigInl (b.dualBasis j) * bigInr (μ (b i) (b j))

theorem encodeBracket_mem_bigBideg (μ : V →ₗ[ℝ] V →ₗ[ℝ] V) :
    encodeBracket μ ∈ bigBideg 2 1 := by
  unfold encodeBracket
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
  rw [mul_assoc]
  exact bigInl_mul_mem_bigBideg _ (bigInl_mul_mem_bigBideg _ (bigInr_mem_bigBideg _))

theorem encodeBracket_mem_bigHomog (μ : V →ₗ[ℝ] V →ₗ[ℝ] V) :
    encodeBracket μ ∈ bigHomog 3 :=
  bigBideg_le_bigHomog 2 1 (encodeBracket_mem_bigBideg μ)

omit [FiniteDimensional ℝ V] in
private lemma skew_apply {μ : V →ₗ[ℝ] V →ₗ[ℝ] V} (hskew : ∀ x, μ x x = 0) (x y : V) :
    μ y x = -μ x y := by
  have h := hskew (x + y)
  simp only [map_add, LinearMap.add_apply, hskew x, hskew y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma sum_dualBasis_smul (x : V) :
    ∑ i, (Module.finBasis ℝ V).dualBasis i x • Module.finBasis ℝ V i = x := by
  simp [Module.Basis.coord_apply]

theorem bigContract_vec_encodeBracket {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) (x : V) :
    let b := Module.finBasis ℝ V
    bigContract ((0 : Module.Dual ℝ V), x) (encodeBracket μ) =
      -∑ j, bigInl (b.dualBasis j) * bigInr (μ x (b j)) := by
  dsimp only [encodeBracket]
  set b := Module.finBasis ℝ V
  rw [map_smul, map_sum]
  have hinner : ∀ i,
      bigContract ((0 : Module.Dual ℝ V), x)
        (∑ j, bigInl (b.dualBasis i) * bigInl (b.dualBasis j) * bigInr (μ (b i) (b j))) =
        ∑ j, (b.dualBasis i x • (bigInl (b.dualBasis j) * bigInr (μ (b i) (b j))) -
              b.dualBasis j x • (bigInl (b.dualBasis i) * bigInr (μ (b i) (b j)))) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, bigContract_mul, bigContract_bigInl, bigSign_bigInl,
      bigContract_mul, bigContract_bigInl, bigSign_bigInl, bigContract_bigInr]
    simp only [LinearMap.zero_apply, map_zero, mul_zero, add_zero, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, mul_smul_comm, one_mul, neg_mul, smul_neg, sub_eq_add_neg]
  simp_rw [hinner, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, b.dualBasis i x • (bigInl (b.dualBasis j) * bigInr (μ (b i) (b j))) =
      ∑ j, bigInl (b.dualBasis j) * bigInr (μ x (b j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx : ∑ i, b.dualBasis i x • b i = x := sum_dualBasis_smul x
    conv_rhs => rw [← hx]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.mul_sum,
      mul_smul_comm]
  have h2 : ∑ i, ∑ j, b.dualBasis j x • (bigInl (b.dualBasis i) * bigInr (μ (b i) (b j))) =
      -∑ i, bigInl (b.dualBasis i) * bigInr (μ x (b i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx : ∑ j, b.dualBasis j x • b j = x := sum_dualBasis_smul x
    have hsum : ∑ j, b.dualBasis j x • (bigInl (b.dualBasis i) * bigInr (μ (b i) (b j))) =
        bigInl (b.dualBasis i) * bigInr (μ (b i) x) := by
      conv_rhs => rw [← hx]
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [hsum, skew_apply hskew x (b i), map_neg, mul_neg]
  rw [h1, h2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  have hc : (-(1 / 2 : ℝ)) * (2 : ℝ) = -1 := by norm_num
  rw [hc, neg_one_smul]

/-- Double Big Bracket of `encodeBracket μ` against two vectors recovers `μ x y`. -/
theorem bigBracket_bigBracket_encodeBracket_bigInr_bigInr {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) (x y : V) :
    bigBracket (bigBracket (encodeBracket μ) (bigInr x)) (bigInr y) = bigInr (μ x y) := by
  have hdeg : bigBracket (encodeBracket μ) (bigInr x) ∈ bigHomog 2 :=
    bigBracket_mem_bigHomog (encodeBracket_mem_bigHomog μ) (bigInr_mem_bigHomog_one x)
  rw [bigBracket_bigInr_right, bigSign_of_mem_bigHomog hdeg, map_smul]
  have h2 : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  have h3 : ((-1 : ℝ) ^ 3) = -1 := by norm_num
  rw [h2, one_smul, bigBracket_bigInr_right, bigSign_of_mem_bigHomog (encodeBracket_mem_bigHomog μ),
    map_smul, h3, neg_one_smul, neg_neg, bigContract_vec_encodeBracket hskew x, map_neg, neg_neg,
    map_sum]
  set b := Module.finBasis ℝ V
  have hterm : ∀ j,
      bigContract ((0 : Module.Dual ℝ V), y) (bigInl (b.dualBasis j) * bigInr (μ x (b j))) =
        b.dualBasis j y • bigInr (μ x (b j)) := fun j ↦ by
    rw [bigContract_mul, bigContract_bigInl, bigContract_bigInr]
    simp [Algebra.algebraMap_eq_smul_one]
  simp_rw [hterm]
  have hy : ∑ j, b.dualBasis j y • b j = y := sum_dualBasis_smul y
  conv_rhs => rw [← hy]
  simp only [map_sum, map_smul]

/-- The degree-`2` derivation `{encodeBracket μ, bigInr x}` acts on bivectors as
`adWedge2OfBilin μ x`. -/
theorem bigBracket_bigBracket_encodeBracket_encodeBivector {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) (x : V) (r : ⋀[ℝ]^2 V) :
    bigBracket (bigBracket (encodeBracket μ) (bigInr x)) (encodeBivector r) =
      encodeBivector (adWedge2OfBilin μ x r) := by
  have hdeg : bigBracket (encodeBracket μ) (bigInr x) ∈ bigHomog 2 :=
    bigBracket_mem_bigHomog (encodeBracket_mem_bigHomog μ) (bigInr_mem_bigHomog_one x)
  have h : (bigBracket (bigBracket (encodeBracket μ) (bigInr x))).comp encodeBivector =
      encodeBivector.comp (adWedge2OfBilin μ x) := by
    apply linearMap_wedge2_ext; intro u v
    simp only [LinearMap.comp_apply, encodeBivector_wedge2, adWedge2OfBilin_wedge2, map_add]
    rw [bigBracket_mul_right hdeg (bigInr_mem_bigHomog_one u),
      bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew x u,
      bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew x v]
    have h2 : ((-1 : ℝ) ^ (2 * 1)) = 1 := by norm_num
    rw [h2, one_smul]
  exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] BigAlgebra V ↦ f r) h

/-- Canonical embedding `(V →ₗ ⋀^2 V) →ₗ BigAlgebra V` into `bigBideg 1 2 ⊆ BigAlgebra V`. -/
noncomputable def encodeCocycle : (V →ₗ[ℝ] ⋀[ℝ]^2 V) →ₗ[ℝ] BigAlgebra V :=
  let b := Module.finBasis ℝ V
  { toFun := fun ξ ↦ ∑ i, bigInl (b.dualBasis i) * encodeBivector (ξ (b i))
    map_add' := fun ξ₁ ξ₂ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c ξ ↦ by simp [map_smul, Finset.smul_sum] }

theorem encodeCocycle_mem_bigBideg (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    encodeCocycle ξ ∈ bigBideg 1 2 := by
  dsimp only [encodeCocycle, LinearMap.coe_mk, AddHom.coe_mk]
  exact Submodule.sum_mem _ fun i _ ↦
    bigInl_mul_mem_bigBideg _ (encodeBivector_mem_bigBideg _)

theorem encodeCocycle_mem_bigHomog (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    encodeCocycle ξ ∈ bigHomog 3 :=
  bigBideg_le_bigHomog 1 2 (encodeCocycle_mem_bigBideg ξ)

theorem bigContract_vec_encodeCocycle (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) (v : V) :
    bigContract ((0 : Module.Dual ℝ V), v) (encodeCocycle ξ) = encodeBivector (ξ v) := by
  dsimp only [encodeCocycle, LinearMap.coe_mk, AddHom.coe_mk]
  set b := Module.finBasis ℝ V
  rw [map_sum]
  have hterm : ∀ i,
      bigContract ((0 : Module.Dual ℝ V), v) (bigInl (b.dualBasis i) * encodeBivector (ξ (b i))) =
        b.dualBasis i v • encodeBivector (ξ (b i)) := fun i ↦ by
    rw [bigContract_mul, bigContract_bigInl,
      bigContract_vec_of_mem_bigBideg_zero (encodeBivector_mem_bigBideg _)]
    simp [Algebra.algebraMap_eq_smul_one]
  simp_rw [hterm]
  have hv : ∑ i, b.dualBasis i v • b i = v := sum_dualBasis_smul v
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul]

theorem bigBracket_encodeCocycle_bigInr (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) (v : V) :
    bigBracket (encodeCocycle ξ) (bigInr v) = encodeBivector (ξ v) := by
  rw [bigBracket_bigInr_right, bigSign_of_mem_bigHomog (encodeCocycle_mem_bigHomog ξ), map_smul]
  have h3 : ((-1 : ℝ) ^ 3) = -1 := by norm_num
  rw [h3, neg_one_smul, neg_neg]
  exact bigContract_vec_encodeCocycle ξ v

/-- `encodeCocycle` is injective. -/
theorem encodeCocycle_injective : Function.Injective (encodeCocycle (V := V)) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.zero_apply]
  refine encodeBivector_injective ?_
  rw [map_zero, ← bigBracket_encodeCocycle_bigInr ξ v, hξ, map_zero, LinearMap.zero_apply]

/-- Canonical embedding `(V →ₗ ⋀^3 V) →ₗ BigAlgebra V` into `bigBideg 1 3 ⊆ BigAlgebra V`. -/
noncomputable def encodeTrivectorMap : (V →ₗ[ℝ] ⋀[ℝ]^3 V) →ₗ[ℝ] BigAlgebra V :=
  let b := Module.finBasis ℝ V
  { toFun := fun Φ ↦ ∑ i, bigInl (b.dualBasis i) * encodeTrivector (Φ (b i))
    map_add' := fun Φ₁ Φ₂ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c Φ ↦ by simp [map_smul, Finset.smul_sum] }

theorem encodeTrivectorMap_mem_bigBideg (Φ : V →ₗ[ℝ] ⋀[ℝ]^3 V) :
    encodeTrivectorMap Φ ∈ bigBideg 1 3 := by
  dsimp only [encodeTrivectorMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact Submodule.sum_mem _ fun i _ ↦
    bigInl_mul_mem_bigBideg _ (encodeTrivector_mem_bigBideg _)

theorem encodeTrivectorMap_mem_bigHomog (Φ : V →ₗ[ℝ] ⋀[ℝ]^3 V) :
    encodeTrivectorMap Φ ∈ bigHomog 4 :=
  bigBideg_le_bigHomog 1 3 (encodeTrivectorMap_mem_bigBideg Φ)

theorem bigContract_vec_encodeTrivectorMap (Φ : V →ₗ[ℝ] ⋀[ℝ]^3 V) (v : V) :
    bigContract ((0 : Module.Dual ℝ V), v) (encodeTrivectorMap Φ) = encodeTrivector (Φ v) := by
  dsimp only [encodeTrivectorMap, LinearMap.coe_mk, AddHom.coe_mk]
  set b := Module.finBasis ℝ V
  rw [map_sum]
  have hterm : ∀ i,
      bigContract ((0 : Module.Dual ℝ V), v) (bigInl (b.dualBasis i) * encodeTrivector (Φ (b i))) =
        b.dualBasis i v • encodeTrivector (Φ (b i)) := fun i ↦ by
    rw [bigContract_mul, bigContract_bigInl,
      bigContract_vec_of_mem_bigBideg_zero (encodeTrivector_mem_bigBideg _)]
    simp [Algebra.algebraMap_eq_smul_one]
  simp_rw [hterm]
  have hv : ∑ i, b.dualBasis i v • b i = v := sum_dualBasis_smul v
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul]

theorem bigBracket_encodeTrivectorMap_bigInr (Φ : V →ₗ[ℝ] ⋀[ℝ]^3 V) (v : V) :
    bigBracket (encodeTrivectorMap Φ) (bigInr v) = -encodeTrivector (Φ v) := by
  rw [bigBracket_bigInr_right, bigSign_of_mem_bigHomog (encodeTrivectorMap_mem_bigHomog Φ),
    map_smul]
  have h4 : ((-1 : ℝ) ^ 4) = 1 := by norm_num
  rw [h4, one_smul, bigContract_vec_encodeTrivectorMap]

/-- `encodeTrivectorMap` is injective. -/
theorem encodeTrivectorMap_injective : Function.Injective (encodeTrivectorMap (V := V)) := by
  rw [injective_iff_map_eq_zero]
  intro Φ hΦ
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.zero_apply]
  refine encodeTrivector_injective ?_
  have hv := congrArg (fun a ↦ bigBracket a (bigInr v)) hΦ
  rw [bigBracket_encodeTrivectorMap_bigInr, map_zero, LinearMap.zero_apply, neg_eq_zero] at hv
  rw [hv, map_zero]

private lemma bigInr_injective : Function.Injective (bigInr (V := V)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ∀ α : Module.Dual ℝ V, α v = 0 := fun α ↦ by
    have h := congrArg (fun a ↦ bigScalar (bigContract (α, (0 : V)) a)) hv
    simpa using h
  rw [← sum_dualBasis_smul v]
  simp [h0]

end FiniteDimEncodings

end Encodings

/-! ### 3. Big Bracket Bridges and Theorem 3.4 (Maurer–Cartan Formulation) -/

section MaurerCartan

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma bigBracket_encodeBracket_self_triple {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) (x y z : V) :
    bigBracket (bigBracket (bigBracket (bigBracket (encodeBracket μ) (encodeBracket μ))
      (bigInr x)) (bigInr y)) (bigInr z) =
      (-2 : ℝ) • bigInr (μ x (μ y z) + μ y (μ z x) + μ z (μ x y)) := by
  set m := encodeBracket μ
  have hm : m ∈ bigHomog 3 := encodeBracket_mem_bigHomog μ
  have hmx : bigBracket m (bigInr x) ∈ bigHomog 2 :=
    bigBracket_mem_bigHomog hm (bigInr_mem_bigHomog_one x)
  have hmy : bigBracket m (bigInr y) ∈ bigHomog 2 :=
    bigBracket_mem_bigHomog hm (bigInr_mem_bigHomog_one y)
  have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
  have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
  have hp4 : ((-1 : ℝ) ^ (2 * 2)) = 1 := by norm_num
  have h1 : bigBracket (bigBracket m m) (bigInr x) =
      (2 : ℝ) • bigBracket m (bigBracket m (bigInr x)) := by
    have hj := bigBracket_jacobi hm hm (bigInr x)
    rw [hp9, neg_one_smul, ← sub_eq_add_neg] at hj
    have hsub := congrArg (· + bigBracket m (bigBracket m (bigInr x))) hj
    rw [sub_add_cancel] at hsub
    rw [← hsub, two_smul]
  have h2 : bigBracket (bigBracket m (bigBracket m (bigInr x))) (bigInr y) =
      bigBracket m (bigInr (μ x y)) -
        bigBracket (bigBracket m (bigInr x)) (bigBracket m (bigInr y)) := by
    have hj := bigBracket_jacobi hm hmx (bigInr y)
    rw [hp6, one_smul, bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew x y] at hj
    rw [hj, add_sub_cancel_right]
  have h3 : bigBracket (bigBracket (bigBracket m (bigInr x)) (bigBracket m (bigInr y)))
      (bigInr z) = bigInr (μ x (μ y z)) - bigInr (μ y (μ x z)) := by
    have hj := bigBracket_jacobi hmx hmy (bigInr z)
    rw [hp4, one_smul, bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew y z,
      bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew x (μ y z),
      bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew x z,
      bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew y (μ x z)] at hj
    rw [hj, add_sub_cancel_right]
  rw [h1, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h2, map_sub,
    LinearMap.sub_apply, bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew (μ x y) z, h3]
  have hsk1 : μ (μ x y) z = -μ z (μ x y) := skew_apply hskew z (μ x y)
  have hsk2 : μ x z = -μ z x := skew_apply hskew z x
  rw [hsk1, hsk2, map_neg, map_neg, map_neg, map_add, map_add]
  module

/-- `{μ, μ} = 0` in `BigAlgebra V` if and only if the skew-symmetric bracket `μ` satisfies the
Jacobi identity. -/
theorem bigBracket_encodeBracket_self_eq_zero_iff {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) :
    bigBracket (encodeBracket μ) (encodeBracket μ) = 0 ↔
      ∀ x y z : V, μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = 0 := by
  have h31 : bigBracket (encodeBracket μ) (encodeBracket μ) ∈ bigBideg 3 1 :=
    bigBracket_mem_bigBideg (encodeBracket_mem_bigBideg μ) (encodeBracket_mem_bigBideg μ)
  refine ⟨fun h0 x y z ↦ ?_, fun hjac ↦ ?_⟩
  · have ht := bigBracket_encodeBracket_self_triple hskew x y z
    rw [h0, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply] at ht
    have hz : bigInr (μ x (μ y z) + μ y (μ z x) + μ z (μ x y)) = bigInr (0 : V) := by
      rw [map_zero]
      exact (smul_eq_zero.mp ht.symm).resolve_left (by norm_num)
    exact bigInr_injective hz
  · refine eq_zero_of_bigBracket_bigInr_eq_zero h31 fun x ↦ ?_
    have h21 : bigBracket (bigBracket (encodeBracket μ) (encodeBracket μ)) (bigInr x) ∈
        bigBideg 2 1 :=
      bigBracket_mem_bigBideg h31 (bigInr_mem_bigBideg x)
    refine eq_zero_of_bigBracket_bigInr_eq_zero h21 fun y ↦ ?_
    have h11 : bigBracket (bigBracket (bigBracket (encodeBracket μ) (encodeBracket μ)) (bigInr x))
        (bigInr y) ∈ bigBideg 1 1 :=
      bigBracket_mem_bigBideg h21 (bigInr_mem_bigBideg y)
    refine eq_zero_of_bigBracket_bigInr_eq_zero h11 fun z ↦ ?_
    rw [bigBracket_encodeBracket_self_triple hskew x y z, hjac x y z, map_zero, smul_zero]

private lemma bigBracket_encodeBivector_bigInr (r : ⋀[ℝ]^2 V) (y : V) :
    bigBracket (encodeBivector r) (bigInr y) = 0 := by
  rw [bigBracket_bigInr_right, bigContract_vec_of_mem_bigBideg_zero
    (bigSign_mem_bigBideg (encodeBivector_mem_bigBideg r)), neg_zero]

private lemma bigBracket_encodeBracket_encodeCocycle_double {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) (x y : V) :
    bigBracket (bigBracket (bigBracket (encodeBracket μ) (encodeCocycle ξ))
      (bigInr x)) (bigInr y) =
      encodeBivector (ξ (μ x y) - adWedge2OfBilin μ x (ξ y) + adWedge2OfBilin μ y (ξ x)) := by
  set m := encodeBracket μ
  set s := encodeCocycle ξ
  have hm : m ∈ bigHomog 3 := encodeBracket_mem_bigHomog μ
  have hs : s ∈ bigHomog 3 := encodeCocycle_mem_bigHomog ξ
  have hmx : bigBracket m (bigInr x) ∈ bigHomog 2 :=
    bigBracket_mem_bigHomog hm (bigInr_mem_bigHomog_one x)
  have hmy : bigBracket m (bigInr y) ∈ bigHomog 2 :=
    bigBracket_mem_bigHomog hm (bigInr_mem_bigHomog_one y)
  have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
  have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
  have hp4 : ((-1 : ℝ) ^ (2 * 2)) = 1 := by norm_num
  have h1 : bigBracket (bigBracket m s) (bigInr x) =
      bigBracket m (encodeBivector (ξ x)) + bigBracket s (bigBracket m (bigInr x)) := by
    have hj := bigBracket_jacobi hm hs (bigInr x)
    rw [hp9, neg_one_smul, ← sub_eq_add_neg, bigBracket_encodeCocycle_bigInr] at hj
    rw [hj, sub_add_cancel]
  have h2 : bigBracket (bigBracket m (encodeBivector (ξ x))) (bigInr y) =
      encodeBivector (adWedge2OfBilin μ y (ξ x)) := by
    have hj := bigBracket_jacobi hm (encodeBivector_mem_bigHomog (ξ x)) (bigInr y)
    rw [hp6, one_smul, bigBracket_encodeBivector_bigInr, map_zero,
      bigBracket_anticomm (encodeBivector_mem_bigHomog (ξ x)) hmy, hp4, neg_smul, one_smul,
      ← sub_eq_add_neg, bigBracket_bigBracket_encodeBracket_encodeBivector hskew y (ξ x)] at hj
    exact eq_of_sub_eq_zero hj.symm
  have h3 : bigBracket (bigBracket s (bigBracket m (bigInr x))) (bigInr y) =
      encodeBivector (ξ (μ x y)) - encodeBivector (adWedge2OfBilin μ x (ξ y)) := by
    have hj := bigBracket_jacobi hs hmx (bigInr y)
    rw [hp6, one_smul, bigBracket_bigBracket_encodeBracket_bigInr_bigInr hskew x y,
      bigBracket_encodeCocycle_bigInr, bigBracket_encodeCocycle_bigInr,
      bigBracket_bigBracket_encodeBracket_encodeBivector hskew x (ξ y)] at hj
    rw [hj, add_sub_cancel_right]
  rw [h1, map_add, LinearMap.add_apply, h2, h3, map_add, map_sub]
  abel

/-- `{μ, ξ} = 0` in `BigAlgebra V` if and only if `ξ` satisfies the `1`-cocycle identity for `μ`. -/
theorem bigBracket_encodeBracket_encodeCocycle_eq_zero_iff {μ : V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hskew : ∀ x, μ x x = 0) (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    bigBracket (encodeBracket μ) (encodeCocycle ξ) = 0 ↔
      ∀ x y : V, ξ (μ x y) = adWedge2OfBilin μ x (ξ y) - adWedge2OfBilin μ y (ξ x) := by
  have h22 : bigBracket (encodeBracket μ) (encodeCocycle ξ) ∈ bigBideg 2 2 :=
    bigBracket_mem_bigBideg (encodeBracket_mem_bigBideg μ) (encodeCocycle_mem_bigBideg ξ)
  refine ⟨fun h0 x y ↦ ?_, fun hcoc ↦ ?_⟩
  · have hd := bigBracket_encodeBracket_encodeCocycle_double hskew ξ x y
    rw [h0, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at hd
    have hzero : ξ (μ x y) - adWedge2OfBilin μ x (ξ y) + adWedge2OfBilin μ y (ξ x) = 0 :=
      encodeBivector_injective (by rw [map_zero]; exact hd.symm)
    rw [add_eq_zero_iff_eq_neg, sub_eq_iff_eq_add] at hzero
    rw [hzero, sub_eq_add_neg, add_comm]
  · refine eq_zero_of_bigBracket_bigInr_eq_zero h22 fun x ↦ ?_
    have h12 : bigBracket (bigBracket (encodeBracket μ) (encodeCocycle ξ)) (bigInr x) ∈
        bigBideg 1 2 :=
      bigBracket_mem_bigBideg h22 (bigInr_mem_bigBideg x)
    refine eq_zero_of_bigBracket_bigInr_eq_zero h12 fun y ↦ ?_
    rw [bigBracket_encodeBracket_encodeCocycle_double hskew ξ x y, hcoc x y]
    have hzero : (adWedge2OfBilin μ x (ξ y) - adWedge2OfBilin μ y (ξ x)) -
        adWedge2OfBilin μ x (ξ y) + adWedge2OfBilin μ y (ξ x) = 0 := by abel
    rw [hzero, map_zero]

/-- Exact encoding of `{r, R}`: `encodeTrivector (bivectorCocycleBracket r R) = {r, R}`. -/
theorem encodeTrivector_bivectorCocycleBracket (r : ⋀[ℝ]^2 V) (R : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    encodeTrivector (bivectorCocycleBracket r R) =
      bigBracket (encodeBivector r) (encodeCocycle R) := by
  have hp3 : ((-1 : ℝ) ^ (1 * 3)) = -1 := by norm_num
  have hp2 : ((-1 : ℝ) ^ (1 * 2)) = 1 := by norm_num
  have h : encodeTrivector.comp ((bivectorCocycleBracket (V := V)).flip R) =
      (bigBracket.flip (encodeCocycle R)).comp encodeBivector := by
    apply linearMap_wedge2_ext; intro y₁ y₂
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, bivectorCocycleBracket_wedge2,
      map_sub, encodeTrivector_bivectorWedgeVec, encodeBivector_wedge2]
    rw [bigBracket_mul_left (bigInr_mem_bigHomog_one y₁) (bigInr_mem_bigHomog_one y₂)
      (encodeCocycle_mem_bigHomog R), hp3, neg_one_smul, ← sub_eq_add_neg,
      bigBracket_anticomm (bigInr_mem_bigHomog_one y₂) (encodeCocycle_mem_bigHomog R),
      bigBracket_anticomm (bigInr_mem_bigHomog_one y₁) (encodeCocycle_mem_bigHomog R)]
    simp only [hp3, neg_neg, one_smul, bigBracket_encodeCocycle_bigInr]
    rw [mul_comm_of_mem_bigHomog (bigInr_mem_bigHomog_one y₁) (encodeBivector_mem_bigHomog (R y₂)),
      hp2, one_smul]
  exact congrArg (fun f : ⋀[ℝ]^2 V →ₗ[ℝ] BigAlgebra V ↦ f r) h

/-- Exact encoding of `{R, R}`: `encodeTrivectorMap (cobrackSquare R) = {R, R}`. -/
theorem encodeTrivectorMap_cobrackSquare (R : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    encodeTrivectorMap (cobrackSquare R) =
      bigBracket (encodeCocycle R) (encodeCocycle R) := by
  have h13_lhs : encodeTrivectorMap (cobrackSquare R) ∈ bigBideg 1 3 :=
    encodeTrivectorMap_mem_bigBideg (cobrackSquare R)
  have h13_rhs : bigBracket (encodeCocycle R) (encodeCocycle R) ∈ bigBideg 1 3 :=
    bigBracket_mem_bigBideg (encodeCocycle_mem_bigBideg R) (encodeCocycle_mem_bigBideg R)
  have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
  have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
  refine sub_eq_zero.mp (eq_zero_of_bigBracket_bigInr_eq_zero
    (Submodule.sub_mem _ h13_lhs h13_rhs) fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, bigBracket_encodeTrivectorMap_bigInr]
  have hjac : bigBracket (bigBracket (encodeCocycle R) (encodeCocycle R)) (bigInr x) =
      (2 : ℝ) • bigBracket (encodeCocycle R) (encodeBivector (R x)) := by
    have hj := bigBracket_jacobi (encodeCocycle_mem_bigHomog R) (encodeCocycle_mem_bigHomog R)
      (bigInr x)
    rw [hp9, neg_one_smul, ← sub_eq_add_neg, bigBracket_encodeCocycle_bigInr] at hj
    have hadd := congrArg (· + bigBracket (encodeCocycle R) (encodeBivector (R x))) hj
    rw [sub_add_cancel] at hadd
    rw [← hadd, two_smul]
  rw [hjac, bigBracket_anticomm (encodeCocycle_mem_bigHomog R) (encodeBivector_mem_bigHomog (R x)),
    hp6, neg_smul, one_smul, ← encodeTrivector_bivectorCocycleBracket (R x) R,
    cobrackSquare_apply, map_smul, smul_neg, sub_neg_eq_add, neg_add_cancel]

/-- `{ξ, ξ} = 0` in `BigAlgebra V` if and only if `ξ^t` satisfies the Jacobi identity on `V*`. -/
theorem bigBracket_encodeCocycle_self_eq_zero_iff_vec (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    bigBracket (encodeCocycle ξ) (encodeCocycle ξ) = 0 ↔
      ∀ α β γ : Module.Dual ℝ V,
        vecDualBracket ξ α (vecDualBracket ξ β γ) +
        vecDualBracket ξ β (vecDualBracket ξ γ α) +
        vecDualBracket ξ γ (vecDualBracket ξ α β) = 0 := by
  rw [← encodeTrivectorMap_cobrackSquare, ← map_zero (encodeTrivectorMap (V := V)),
    encodeTrivectorMap_injective.eq_iff]
  refine ⟨fun h α β γ ↦ ?_, fun h ↦ ?_⟩
  · ext x
    have hx := congrArg (fun f : V →ₗ[ℝ] ⋀[ℝ]^3 V ↦ pairWedge3 α β γ (f x)) h
    rw [pairWedge3_cobrackSquare_vec, LinearMap.zero_apply, map_zero] at hx
    simp only [LinearMap.add_apply, LinearMap.zero_apply]
    linarith
  · refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.zero_apply]
    refine eq_zero_of_forall_pairWedge3_eq_zero fun α β γ ↦ ?_
    rw [pairWedge3_cobrackSquare_vec]
    have hx := congrArg (fun f : Module.Dual ℝ V ↦ f x) (h α β γ)
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx
    rw [hx, mul_zero]

/-- **Theorem 3.4** (`thm:MC`, Maurer–Cartan formulation): for a skew-symmetric bracket `μ` and a
cobracket `ξ` on a finite-dimensional real vector space `V`, `{μ + ξ, μ + ξ} = 0` if and only if
`μ` satisfies Jacobi, `ξ` is a `1`-cocycle for `μ`, and `ξ^t` satisfies the dual Jacobi identity. -/
theorem thm_MC {μ : V →ₗ[ℝ] V →ₗ[ℝ] V} (hskew : ∀ x, μ x x = 0) (ξ : V →ₗ[ℝ] ⋀[ℝ]^2 V) :
    bigBracket (encodeBracket μ + encodeCocycle ξ) (encodeBracket μ + encodeCocycle ξ) = 0 ↔
      (∀ x y z : V, μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = 0) ∧
      (∀ x y : V, ξ (μ x y) = adWedge2OfBilin μ x (ξ y) - adWedge2OfBilin μ y (ξ x)) ∧
      (∀ α β γ : Module.Dual ℝ V,
        vecDualBracket ξ α (vecDualBracket ξ β γ) +
        vecDualBracket ξ β (vecDualBracket ξ γ α) +
        vecDualBracket ξ γ (vecDualBracket ξ α β) = 0) := by
  have hsymm : bigBracket (encodeCocycle ξ) (encodeBracket μ) =
      bigBracket (encodeBracket μ) (encodeCocycle ξ) := by
    rw [bigBracket_anticomm (encodeCocycle_mem_bigHomog ξ) (encodeBracket_mem_bigHomog μ)]
    have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
    rw [hp9, neg_smul, neg_one_smul, neg_neg]
  have hexpand :
      bigBracket (encodeBracket μ + encodeCocycle ξ) (encodeBracket μ + encodeCocycle ξ) =
        bigBracket (encodeBracket μ) (encodeBracket μ) +
        (2 : ℝ) • bigBracket (encodeBracket μ) (encodeCocycle ξ) +
        bigBracket (encodeCocycle ξ) (encodeCocycle ξ) := by
    simp only [map_add, LinearMap.add_apply, hsymm]
    module
  rw [hexpand, ← bigBracket_encodeBracket_self_eq_zero_iff hskew,
    ← bigBracket_encodeBracket_encodeCocycle_eq_zero_iff hskew ξ,
    ← bigBracket_encodeCocycle_self_eq_zero_iff_vec ξ]
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3, smul_zero, add_zero, add_zero]⟩
  have hA : bigBracket (encodeBracket μ) (encodeBracket μ) ∈ bigBideg 3 1 :=
    bigBracket_mem_bigBideg (encodeBracket_mem_bigBideg μ) (encodeBracket_mem_bigBideg μ)
  have hB : (2 : ℝ) • bigBracket (encodeBracket μ) (encodeCocycle ξ) ∈ bigBideg 2 2 :=
    Submodule.smul_mem _ _
      (bigBracket_mem_bigBideg (encodeBracket_mem_bigBideg μ) (encodeCocycle_mem_bigBideg ξ))
  have hC : bigBracket (encodeCocycle ξ) (encodeCocycle ξ) ∈ bigBideg 1 3 :=
    bigBracket_mem_bigBideg (encodeCocycle_mem_bigBideg ξ) (encodeCocycle_mem_bigBideg ξ)
  rcases bigBideg_split_31_22_13 hA hB hC h0 with ⟨h1, h2, h3⟩
  exact ⟨h1, (smul_eq_zero.mp h2).resolve_left (by norm_num), h3⟩

end MaurerCartan

/-! ### 4. Lie Algebra Specialization, Lemma 3.5, and Proposition 5.1 -/

section LieAlgebraMC

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

variable (L) in
/-- Canonical encoding of the Lie bracket of `L` in `bigBideg 2 1 ⊆ BigAlgebra L`. -/
noncomputable def encodeLieBracket : BigAlgebra L :=
  encodeBracket (lieBracketMap L)

theorem encodeLieBracket_mem_bigBideg : encodeLieBracket L ∈ bigBideg 2 1 :=
  encodeBracket_mem_bigBideg (lieBracketMap L)

theorem encodeLieBracket_mem_bigHomog : encodeLieBracket L ∈ bigHomog 3 :=
  encodeBracket_mem_bigHomog (lieBracketMap L)

/-- The encoded Lie bracket satisfies the Maurer–Cartan equation `{μ, μ} = 0`. -/
theorem bigBracket_encodeLieBracket_self :
    bigBracket (encodeLieBracket L) (encodeLieBracket L) = 0 := by
  rw [encodeLieBracket, bigBracket_encodeBracket_self_eq_zero_iff lieBracketMap_skew]
  intro x y z
  exact lie_jacobi x y z

/-- The Chevalley–Eilenberg differential `δ := {μ, ·}` on `BigAlgebra L`. -/
noncomputable def ceDiff : BigAlgebra L →ₗ[ℝ] BigAlgebra L :=
  bigBracket (encodeLieBracket L)

@[simp] theorem ceDiff_apply (a : BigAlgebra L) :
    ceDiff a = bigBracket (encodeLieBracket L) a := by rfl

/-- `δ² = 0` on `BigAlgebra L`. -/
theorem ceDiff_ceDiff (a : BigAlgebra L) : ceDiff (ceDiff a) = 0 := by
  have hj := bigBracket_jacobi (encodeLieBracket_mem_bigHomog (L := L))
    (encodeLieBracket_mem_bigHomog (L := L)) a
  have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
  rw [hp9, neg_one_smul, bigBracket_encodeLieBracket_self, map_zero, LinearMap.zero_apply,
    zero_add] at hj
  have h2 : (2 : ℝ) • ceDiff (ceDiff a) = 0 := by
    rw [ceDiff_apply, ceDiff_apply, two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hj
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `{μ, ξ} = 0` if and only if `ξ` is a `1`-cocycle for `adWedge2`. -/
theorem bigBracket_encodeLieBracket_encodeCocycle_eq_zero_iff (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    bigBracket (encodeLieBracket L) (encodeCocycle ξ) = 0 ↔ IsLieOneCocycleWedge2 ξ := by
  rw [encodeLieBracket, bigBracket_encodeBracket_encodeCocycle_eq_zero_iff lieBracketMap_skew,
    isLieOneCocycleWedge2_def]
  simp only [lieBracketMap_apply, adWedge2OfBilin_lieBracket]

/-- `{ξ, ξ} = 0` if and only if `ξ^t` is a Lie bracket on `L*`. -/
theorem bigBracket_encodeCocycle_self_eq_zero_iff (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    bigBracket (encodeCocycle ξ) (encodeCocycle ξ) = 0 ↔ IsDualLieBracket ξ := by
  rw [← encodeTrivectorMap_cobrackSquare, ← map_zero (encodeTrivectorMap (V := L)),
    encodeTrivectorMap_injective.eq_iff, cobrackSquare_eq_zero_iff]

/-- **Theorem 3.4** (`thm:MC`) on a finite-dimensional real Lie algebra `L`:
`{μ + ξ, μ + ξ} = 0` if and only if `(L, ξ)` is a Lie bialgebra. -/
theorem thm_MC_lieAlgebra (ξ : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    bigBracket (encodeLieBracket L + encodeCocycle ξ)
      (encodeLieBracket L + encodeCocycle ξ) = 0 ↔ IsLieBialgebra ξ := by
  rw [encodeLieBracket, thm_MC lieBracketMap_skew ξ, isLieBialgebra_iff,
    isLieOneCocycleWedge2_def, isDualLieBracket_iff]
  simp only [lieBracketMap_apply, adWedge2OfBilin_lieBracket,
    vecDualBracket_eq_dualBracketOfCocycle]
  exact ⟨fun ⟨_, hcoc, hdual⟩ ↦ ⟨hcoc, hdual⟩, fun ⟨hcoc, hdual⟩ ↦ ⟨lie_jacobi, hcoc, hdual⟩⟩

/-- Two bivectors in `BigAlgebra L` have vanishing Big Bracket `{r₁, r₂} = 0`. -/
theorem bigBracket_encodeBivector_encodeBivector (r₁ r₂ : ⋀[ℝ]^2 L) :
    bigBracket (encodeBivector r₁) (encodeBivector r₂) = 0 := by
  rw [bigBracket_def]
  have h1 : ∀ v : L,
      bigContract ((0 : Module.Dual ℝ L), v) (bigSign (encodeBivector r₁)) = 0 := fun v ↦
    bigContract_vec_of_mem_bigBideg_zero (bigSign_mem_bigBideg (encodeBivector_mem_bigBideg r₁)) v
  have h2 : ∀ v : L,
      bigContract ((0 : Module.Dual ℝ L), v) (encodeBivector r₂) = 0 := fun v ↦
    bigContract_vec_of_mem_bigBideg_zero (encodeBivector_mem_bigBideg r₂) v
  simp [h1, h2]

/-- `{μ, r} = ad r` in `BigAlgebra L`. -/
theorem bigBracket_encodeLieBracket_encodeBivector (r : ⋀[ℝ]^2 L) :
    bigBracket (encodeLieBracket L) (encodeBivector r) =
      encodeCocycle (adCoboundary (R := ℝ) r) := by
  have h12_lhs : bigBracket (encodeLieBracket L) (encodeBivector r) ∈ bigBideg 1 2 :=
    bigBracket_mem_bigBideg (encodeLieBracket_mem_bigBideg (L := L)) (encodeBivector_mem_bigBideg r)
  have h12_rhs : encodeCocycle (adCoboundary (R := ℝ) r) ∈ bigBideg 1 2 :=
    encodeCocycle_mem_bigBideg _
  have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
  have hp4 : ((-1 : ℝ) ^ (2 * 2)) = 1 := by norm_num
  refine sub_eq_zero.mp (eq_zero_of_bigBracket_bigInr_eq_zero
    (Submodule.sub_mem _ h12_lhs h12_rhs) fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, bigBracket_encodeCocycle_bigInr, adCoboundary_apply]
  have hj := bigBracket_jacobi (encodeLieBracket_mem_bigHomog (L := L))
    (encodeBivector_mem_bigHomog r) (bigInr x)
  rw [hp6, one_smul, bigBracket_encodeBivector_bigInr, map_zero,
    bigBracket_anticomm (encodeBivector_mem_bigHomog r)
      (bigBracket_mem_bigHomog (encodeLieBracket_mem_bigHomog (L := L))
        (bigInr_mem_bigHomog_one x)),
    hp4, neg_smul, one_smul, ← sub_eq_add_neg, encodeLieBracket,
    bigBracket_bigBracket_encodeBracket_encodeBivector lieBracketMap_skew x r,
    adWedge2OfBilin_lieBracket] at hj
  exact hj.symm

theorem ceDiff_encodeBivector (r : ⋀[ℝ]^2 L) :
    ceDiff (encodeBivector r) = encodeCocycle (adCoboundary (R := ℝ) r) :=
  bigBracket_encodeLieBracket_encodeBivector r

/-- `δΘ = (x ↦ ad_x Θ)` for every trivector `Θ ∈ ⋀^3 L`. -/
theorem ceDiff_encodeTrivector (Θ : ⋀[ℝ]^3 L) :
    ceDiff (encodeTrivector Θ) = encodeTrivectorMap (adCoboundaryWedge3 Θ) := by
  have h13_lhs : ceDiff (encodeTrivector Θ) ∈ bigBideg 1 3 :=
    bigBracket_mem_bigBideg (encodeLieBracket_mem_bigBideg (L := L))
      (encodeTrivector_mem_bigBideg Θ)
  have h13_rhs : encodeTrivectorMap (adCoboundaryWedge3 Θ) ∈ bigBideg 1 3 :=
    encodeTrivectorMap_mem_bigBideg _
  have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
  have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
  refine sub_eq_zero.mp (eq_zero_of_bigBracket_bigInr_eq_zero
    (Submodule.sub_mem _ h13_lhs h13_rhs) fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, bigBracket_encodeTrivectorMap_bigInr, adCoboundaryWedge3_apply,
    ceDiff_apply]
  have htriv_inr : bigBracket (encodeTrivector Θ) (bigInr x) = 0 := by
    rw [bigBracket_bigInr_right, bigContract_vec_of_mem_bigBideg_zero
      (bigSign_mem_bigBideg (encodeTrivector_mem_bigBideg Θ)), neg_zero]
  have hj := bigBracket_jacobi (encodeLieBracket_mem_bigHomog (L := L))
    (encodeTrivector_mem_bigHomog Θ) (bigInr x)
  rw [hp9, neg_one_smul, htriv_inr, map_zero,
    bigBracket_anticomm (encodeTrivector_mem_bigHomog Θ)
      (bigBracket_mem_bigHomog (encodeLieBracket_mem_bigHomog (L := L))
        (bigInr_mem_bigHomog_one x)),
    hp6, neg_smul, one_smul, neg_neg] at hj
  have had3 :
      bigBracket (bigBracket (encodeLieBracket L) (bigInr x)) (encodeTrivector Θ) =
        encodeTrivector (adWedge3 (R := ℝ) x Θ) := by
    have hdeg : bigBracket (encodeLieBracket L) (bigInr x) ∈ bigHomog 2 :=
      bigBracket_mem_bigHomog (encodeLieBracket_mem_bigHomog (L := L)) (bigInr_mem_bigHomog_one x)
    have hp2 : ((-1 : ℝ) ^ (2 * 1)) = 1 := by norm_num
    have hlin : (bigBracket (bigBracket (encodeLieBracket L) (bigInr x))).comp encodeTrivector =
        encodeTrivector.comp (adWedge3 (R := ℝ) x) := by
      apply linearMap_wedge3_ext; intro u v w
      simp only [LinearMap.comp_apply, encodeTrivector_wedge3, adWedge3_wedge3, map_add]
      rw [mul_assoc, bigBracket_mul_right hdeg (bigInr_mem_bigHomog_one u),
        bigBracket_mul_right hdeg (bigInr_mem_bigHomog_one v), hp2, one_smul, one_smul,
        encodeLieBracket,
        bigBracket_bigBracket_encodeBracket_bigInr_bigInr lieBracketMap_skew x u,
        bigBracket_bigBracket_encodeBracket_bigInr_bigInr lieBracketMap_skew x v,
        bigBracket_bigBracket_encodeBracket_bigInr_bigInr lieBracketMap_skew x w]
      simp only [lieBracketMap_apply, mul_add, mul_assoc]
      abel
    exact congrArg (fun f : ⋀[ℝ]^3 L →ₗ[ℝ] BigAlgebra L ↦ f Θ) hlin
  rw [had3] at hj
  rw [sub_neg_eq_add]
  exact hj.symm

/-- Derived-bracket identity for the Schouten–Nijenhuis bracket: `{r₁, {μ, r₂}} = [r₁, r₂]`. -/
theorem bigBracket_encodeBivector_ceDiff_encodeBivector (r₁ r₂ : ⋀[ℝ]^2 L) :
    bigBracket (encodeBivector r₁) (bigBracket (encodeLieBracket L) (encodeBivector r₂)) =
      encodeTrivector (schoutenBracket (R := ℝ) r₁ r₂) := by
  rw [bigBracket_encodeLieBracket_encodeBivector, ← encodeTrivector_bivectorCocycleBracket,
    bivectorCocycleBracket_adCoboundary]

/-- **Lemma 3.5** (`lem:coboundaryMC`): under the sign convention `ad r = {μ, r}` and
`(δΘ)(x) = ad_x Θ` (matching Section 5 of `arXiv:2310.12966v2`), `{ad r, ad r} = δ[r, r]`. -/
theorem lem_coboundaryMC (r : ⋀[ℝ]^2 L) :
    bigBracket (encodeCocycle (adCoboundary (R := ℝ) r))
      (encodeCocycle (adCoboundary (R := ℝ) r)) =
      ceDiff (encodeTrivector (schoutenBracket (R := ℝ) r r)) := by
  rw [← bigBracket_encodeBivector_ceDiff_encodeBivector r r, ceDiff_apply]
  have hj := bigBracket_jacobi (encodeLieBracket_mem_bigHomog (L := L))
    (encodeBivector_mem_bigHomog r) (bigBracket (encodeLieBracket L) (encodeBivector r))
  have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
  have hdd : bigBracket (encodeLieBracket L) (bigBracket (encodeLieBracket L) (encodeBivector r)) =
      0 := ceDiff_ceDiff (encodeBivector r)
  rw [hp6, one_smul, hdd, map_zero, add_zero] at hj
  rw [← bigBracket_encodeLieBracket_encodeBivector]
  exact hj.symm

/-- Big Bracket representation of `couplingTrivector`: `Ψ = [r, r] + 2 {r, R}`. -/
theorem encodeTrivector_couplingTrivector (r : ⋀[ℝ]^2 L) (R : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    encodeTrivector (couplingTrivector r R) =
      encodeTrivector (schoutenBracket (R := ℝ) r r) +
        (2 : ℝ) • bigBracket (encodeBivector r) (encodeCocycle R) := by
  rw [couplingTrivector_def, map_add, map_smul, encodeTrivector_bivectorCocycleBracket]

theorem couplingTrivector_big (r : ⋀[ℝ]^2 L) (R : L →ₗ[ℝ] ⋀[ℝ]^2 L) :
    encodeTrivector (couplingTrivector r R) =
      bigBracket (encodeBivector r) (encodeCocycle (adCoboundary (R := ℝ) r)) +
        (2 : ℝ) • bigBracket (encodeBivector r) (encodeCocycle R) := by
  rw [encodeTrivector_couplingTrivector, ← bigBracket_encodeBivector_ceDiff_encodeBivector,
    bigBracket_encodeLieBracket_encodeBivector]

/-- **Proposition 5.1** (`prop:MC-expand`, `eq:MC-id`): for any `r ∈ ⋀^2 L` and `1`-cocycle
`R ∈ Z^1(L, ⋀^2 L)`, setting `ξ = ad r + R` yields `{ξ, ξ} = {R, R} + δΨ`. -/
theorem prop_MC_expand (r : ⋀[ℝ]^2 L) {R : L →ₗ[ℝ] ⋀[ℝ]^2 L}
    (hR : IsLieOneCocycleWedge2 R) :
    bigBracket (encodeCocycle (adCoboundary (R := ℝ) r + R))
      (encodeCocycle (adCoboundary (R := ℝ) r + R)) =
      bigBracket (encodeCocycle R) (encodeCocycle R) +
        ceDiff (encodeTrivector (couplingTrivector r R)) := by
  have hμR : bigBracket (encodeLieBracket L) (encodeCocycle R) = 0 :=
    (bigBracket_encodeLieBracket_encodeCocycle_eq_zero_iff R).mpr hR
  have hcross :
      bigBracket (encodeCocycle (adCoboundary (R := ℝ) r)) (encodeCocycle R) =
        ceDiff (bigBracket (encodeBivector r) (encodeCocycle R)) := by
    rw [← bigBracket_encodeLieBracket_encodeBivector, ceDiff_apply]
    have hj := bigBracket_jacobi (encodeLieBracket_mem_bigHomog (L := L))
      (encodeBivector_mem_bigHomog r) (encodeCocycle R)
    have hp6 : ((-1 : ℝ) ^ (3 * 2)) = 1 := by norm_num
    rw [hp6, one_smul, hμR, map_zero, add_zero] at hj
    exact hj.symm
  have hsymm :
      bigBracket (encodeCocycle R) (encodeCocycle (adCoboundary (R := ℝ) r)) =
        bigBracket (encodeCocycle (adCoboundary (R := ℝ) r)) (encodeCocycle R) := by
    rw [bigBracket_anticomm (encodeCocycle_mem_bigHomog R)
      (encodeCocycle_mem_bigHomog (adCoboundary (R := ℝ) r))]
    have hp9 : ((-1 : ℝ) ^ (3 * 3)) = -1 := by norm_num
    rw [hp9, neg_smul, neg_one_smul, neg_neg]
  simp only [map_add, LinearMap.add_apply, hsymm, lem_coboundaryMC, hcross,
    encodeTrivector_couplingTrivector, map_smul]
  module

/-- Consequence of Proposition 5.1 (`eq:coupled-MC`): for a `1`-cocycle `R`, `ξ = ad r + R`
defines a Lie bialgebra structure if and only if `{R, R} = -δΨ` in `BigAlgebra L`. -/
theorem isLieBialgebra_adCoboundary_add_iff (r : ⋀[ℝ]^2 L) {R : L →ₗ[ℝ] ⋀[ℝ]^2 L}
    (hR : IsLieOneCocycleWedge2 R) :
    IsLieBialgebra (adCoboundary (R := ℝ) r + R) ↔
      bigBracket (encodeCocycle R) (encodeCocycle R) =
        -ceDiff (encodeTrivector (couplingTrivector r R)) := by
  have hcoc : IsLieOneCocycleWedge2 (adCoboundary (R := ℝ) r + R) := by
    rw [isLieOneCocycleWedge2_def] at hR ⊢
    intro x y
    simp only [LinearMap.add_apply, map_add, adCoboundary_apply,
      adWedge2_bracket (R := ℝ) x y r, hR x y]
    abel
  rw [isLieBialgebra_iff, ← bigBracket_encodeCocycle_self_eq_zero_iff,
    prop_MC_expand r hR, add_eq_zero_iff_eq_neg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcoc, h⟩⟩

/-- Pointwise evaluation of Proposition 5.1 in `⋀^3 L`: for every `1`-cocycle `R` and `x ∈ L`,
`cobrackSquare (ad r + R) x = cobrackSquare R x + ad_x (couplingTrivector r R)`. -/
theorem cobrackSquare_decomp (r : ⋀[ℝ]^2 L) {R : L →ₗ[ℝ] ⋀[ℝ]^2 L}
    (hR : IsLieOneCocycleWedge2 R) (x : L) :
    cobrackSquare (adCoboundary (R := ℝ) r + R) x =
      cobrackSquare R x + adWedge3 (R := ℝ) x (couplingTrivector r R) := by
  have hmap : cobrackSquare (adCoboundary (R := ℝ) r + R) =
      cobrackSquare R + adCoboundaryWedge3 (couplingTrivector r R) := by
    apply encodeTrivectorMap_injective
    rw [map_add, encodeTrivectorMap_cobrackSquare, encodeTrivectorMap_cobrackSquare,
      ← ceDiff_encodeTrivector, prop_MC_expand r hR]
  exact congrArg (fun f : L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f x) hmap

/-- Pointwise Lie bialgebra criterion for `ξ = ad r + R`: `(L, ad r + R)` is a Lie bialgebra if
and only if `cobrackSquare R x = -ad_x (couplingTrivector r R)` for all `x ∈ L`. -/
theorem isLieBialgebra_adCoboundary_add_iff_cobrackSquare (r : ⋀[ℝ]^2 L)
    {R : L →ₗ[ℝ] ⋀[ℝ]^2 L} (hR : IsLieOneCocycleWedge2 R) :
    IsLieBialgebra (adCoboundary (R := ℝ) r + R) ↔
      ∀ x : L, cobrackSquare R x = -adWedge3 (R := ℝ) x (couplingTrivector r R) := by
  rw [isLieBialgebra_adCoboundary_add_iff r hR, ← encodeTrivectorMap_cobrackSquare,
    ceDiff_encodeTrivector, ← map_neg, encodeTrivectorMap_injective.eq_iff, LinearMap.ext_iff]
  simp only [LinearMap.neg_apply, adCoboundaryWedge3_apply]

end LieAlgebraMC

end Papers.arxiv_2310_12966
