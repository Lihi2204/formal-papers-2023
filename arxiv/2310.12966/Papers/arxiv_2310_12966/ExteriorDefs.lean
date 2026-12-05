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

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Definitions for Lie Bialgebras on Flat Lie Algebras

Pure-algebra core definitions for Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and
Their Poisson-Lie Groups* (`arXiv:2310.12966v2`): exterior bivectors and trivectors, canonical
dual pairings, adjoint actions `adWedge2`/`adWedge3`, `1`-cocycles, invariant multivectors,
Lie bialgebras, and `DualLieSpace`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Sections 2–3.
-/

public section

namespace Papers.arxiv_2310_12966



/-! ### 1. Exterior Bivectors, Trivectors, and Canonical Pairings -/

section ExteriorOps

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The elementary bivector `x ∧ y` in `⋀[R]^2 M`. -/
noncomputable def wedge2 (x y : M) : ⋀[R]^2 M :=
  exteriorPower.ιMulti R 2 ![x, y]

/-- The elementary trivector `x ∧ y ∧ z` in `⋀[R]^3 M`. -/
noncomputable def wedge3 (x y z : M) : ⋀[R]^3 M :=
  exteriorPower.ιMulti R 3 ![x, y, z]

theorem wedge2_def (x y : M) : wedge2 (R := R) x y = exteriorPower.ιMulti R 2 ![x, y] := by rfl

theorem wedge3_def (x y z : M) :
    wedge3 (R := R) x y z = exteriorPower.ιMulti R 3 ![x, y, z] := by rfl

@[simp] theorem wedge2_self (x : M) : wedge2 (R := R) x x = 0 :=
  (exteriorPower.ιMulti R 2).map_eq_zero_of_eq (i := 0) (j := 1) ![x, x] (by simp) (by decide)

theorem wedge2_swap (x y : M) : wedge2 (R := R) y x = -wedge2 (R := R) x y := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [wedge2_def, h, AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp [wedge2_def]

@[simp] theorem wedge2_add_left (x₁ x₂ y : M) :
    wedge2 (R := R) (x₁ + x₂) y = wedge2 (R := R) x₁ y + wedge2 (R := R) x₂ y := by
  have h1 : ![x₁ + x₂, y] = Function.update ![x₁, y] 0 (x₁ + x₂) := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x₂, y] = Function.update ![x₁, y] 0 x₂ := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x₁, y] = Function.update ![x₁, y] 0 x₁ := by
    ext i; fin_cases i <;> rfl
  rw [wedge2_def, h1, AlternatingMap.map_update_add, ← h2, ← h0]
  simp [wedge2_def]

@[simp] theorem wedge2_add_right (x y₁ y₂ : M) :
    wedge2 (R := R) x (y₁ + y₂) = wedge2 (R := R) x y₁ + wedge2 (R := R) x y₂ := by
  have h1 : ![x, y₁ + y₂] = Function.update ![x, y₁] 1 (y₁ + y₂) := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x, y₂] = Function.update ![x, y₁] 1 y₂ := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y₁] = Function.update ![x, y₁] 1 y₁ := by
    ext i; fin_cases i <;> rfl
  rw [wedge2_def, h1, AlternatingMap.map_update_add, ← h2, ← h0]
  simp [wedge2_def]

@[simp] theorem wedge2_smul_left (c : R) (x y : M) :
    wedge2 (R := R) (c • x) y = c • wedge2 (R := R) x y := by
  have h1 : ![c • x, y] = Function.update ![x, y] 0 (c • x) := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y] = Function.update ![x, y] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [wedge2_def, h1, AlternatingMap.map_update_smul, ← h0]
  simp [wedge2_def]

@[simp] theorem wedge2_smul_right (c : R) (x y : M) :
    wedge2 (R := R) x (c • y) = c • wedge2 (R := R) x y := by
  have h1 : ![x, c • y] = Function.update ![x, y] 1 (c • y) := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y] = Function.update ![x, y] 1 y := by
    ext i; fin_cases i <;> rfl
  rw [wedge2_def, h1, AlternatingMap.map_update_smul, ← h0]
  simp [wedge2_def]

@[simp] theorem wedge2_zero_left (y : M) : wedge2 (R := R) 0 y = 0 := by
  simpa using wedge2_smul_left (0 : R) (0 : M) y

@[simp] theorem wedge2_zero_right (x : M) : wedge2 (R := R) x 0 = 0 := by
  simpa using wedge2_smul_right (0 : R) x (0 : M)

@[simp] theorem wedge2_neg_left (x y : M) : wedge2 (R := R) (-x) y = -wedge2 (R := R) x y := by
  simpa using wedge2_smul_left (-1 : R) x y

@[simp] theorem wedge2_neg_right (x y : M) : wedge2 (R := R) x (-y) = -wedge2 (R := R) x y := by
  simpa using wedge2_smul_right (-1 : R) x y

@[simp] theorem wedge3_self_left (x y : M) : wedge3 (R := R) x x y = 0 :=
  (exteriorPower.ιMulti R 3).map_eq_zero_of_eq (i := 0) (j := 1) ![x, x, y] (by simp) (by decide)

@[simp] theorem wedge3_self_right (x y : M) : wedge3 (R := R) x y y = 0 :=
  (exteriorPower.ιMulti R 3).map_eq_zero_of_eq (i := 1) (j := 2) ![x, y, y] (by simp) (by decide)

@[simp] theorem wedge3_self_outer (x y : M) : wedge3 (R := R) x y x = 0 :=
  (exteriorPower.ιMulti R 3).map_eq_zero_of_eq (i := 0) (j := 2) ![x, y, x] (by simp) (by decide)

theorem wedge3_swap_left (x y z : M) : wedge3 (R := R) y x z = -wedge3 (R := R) x y z := by
  have h : ![y, x, z] = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h, AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp [wedge3_def]

theorem wedge3_swap_right (x y z : M) : wedge3 (R := R) x z y = -wedge3 (R := R) x y z := by
  have h : ![x, z, y] = ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h, AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide)]
  simp [wedge3_def]

@[simp] theorem wedge3_add_left (x₁ x₂ y z : M) :
    wedge3 (R := R) (x₁ + x₂) y z = wedge3 (R := R) x₁ y z + wedge3 (R := R) x₂ y z := by
  have h1 : ![x₁ + x₂, y, z] = Function.update ![x₁, y, z] 0 (x₁ + x₂) := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x₂, y, z] = Function.update ![x₁, y, z] 0 x₂ := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x₁, y, z] = Function.update ![x₁, y, z] 0 x₁ := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h1, AlternatingMap.map_update_add, ← h2, ← h0]
  simp [wedge3_def]

@[simp] theorem wedge3_add_mid (x y₁ y₂ z : M) :
    wedge3 (R := R) x (y₁ + y₂) z = wedge3 (R := R) x y₁ z + wedge3 (R := R) x y₂ z := by
  have h1 : ![x, y₁ + y₂, z] = Function.update ![x, y₁, z] 1 (y₁ + y₂) := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x, y₂, z] = Function.update ![x, y₁, z] 1 y₂ := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y₁, z] = Function.update ![x, y₁, z] 1 y₁ := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h1, AlternatingMap.map_update_add, ← h2, ← h0]
  simp [wedge3_def]

@[simp] theorem wedge3_add_right (x y z₁ z₂ : M) :
    wedge3 (R := R) x y (z₁ + z₂) = wedge3 (R := R) x y z₁ + wedge3 (R := R) x y z₂ := by
  have h1 : ![x, y, z₁ + z₂] = Function.update ![x, y, z₁] 2 (z₁ + z₂) := by
    ext i; fin_cases i <;> rfl
  have h2 : ![x, y, z₂] = Function.update ![x, y, z₁] 2 z₂ := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y, z₁] = Function.update ![x, y, z₁] 2 z₁ := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h1, AlternatingMap.map_update_add, ← h2, ← h0]
  simp [wedge3_def]

@[simp] theorem wedge3_smul_left (c : R) (x y z : M) :
    wedge3 (R := R) (c • x) y z = c • wedge3 (R := R) x y z := by
  have h1 : ![c • x, y, z] = Function.update ![x, y, z] 0 (c • x) := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y, z] = Function.update ![x, y, z] 0 x := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h1, AlternatingMap.map_update_smul, ← h0]
  simp [wedge3_def]

@[simp] theorem wedge3_smul_mid (c : R) (x y z : M) :
    wedge3 (R := R) x (c • y) z = c • wedge3 (R := R) x y z := by
  have h1 : ![x, c • y, z] = Function.update ![x, y, z] 1 (c • y) := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y, z] = Function.update ![x, y, z] 1 y := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h1, AlternatingMap.map_update_smul, ← h0]
  simp [wedge3_def]

@[simp] theorem wedge3_smul_right (c : R) (x y z : M) :
    wedge3 (R := R) x y (c • z) = c • wedge3 (R := R) x y z := by
  have h1 : ![x, y, c • z] = Function.update ![x, y, z] 2 (c • z) := by
    ext i; fin_cases i <;> rfl
  have h0 : ![x, y, z] = Function.update ![x, y, z] 2 z := by
    ext i; fin_cases i <;> rfl
  rw [wedge3_def, h1, AlternatingMap.map_update_smul, ← h0]
  simp [wedge3_def]

/-- Extensionality for linear maps out of `⋀[R]^2 M` via `wedge2`. -/
theorem linearMap_wedge2_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^2 M →ₗ[R] N} (h : ∀ x y : M, f (wedge2 (R := R) x y) = g (wedge2 (R := R) x y)) :
    f = g := by
  apply exteriorPower.linearMap_ext
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hv]
  exact h (v 0) (v 1)

/-- Extensionality for linear maps out of `⋀[R]^3 M` via `wedge3`. -/
theorem linearMap_wedge3_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^3 M →ₗ[R] N}
    (h : ∀ x y z : M, f (wedge3 (R := R) x y z) = g (wedge3 (R := R) x y z)) :
    f = g := by
  apply exteriorPower.linearMap_ext
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hv]
  exact h (v 0) (v 1) (v 2)

/-- Canonical pairing `(α ∧ β)(r)` on `⋀[R]^2 M` sending `x ∧ y ↦ α x * β y - α y * β x`. -/
noncomputable def pairWedge2 (α β : Module.Dual R M) : ⋀[R]^2 M →ₗ[R] R :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ α (v 0) * β (v 1) - α (v 1) * β (v 0)
      map_update_add' := fun v i x y ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | (simp; ring)
      map_update_smul' := fun v i c x ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | (simp; ring)
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;>
          first | omega | (dsimp at hv ⊢; rw [hv]; ring) }

@[simp] theorem pairWedge2_wedge2 (α β : Module.Dual R M) (x y : M) :
    pairWedge2 α β (wedge2 (R := R) x y) = α x * β y - α y * β x := by
  simp [pairWedge2, wedge2_def]

theorem pairWedge2_swap (α β : Module.Dual R M) (r : ⋀[R]^2 M) :
    pairWedge2 β α r = -pairWedge2 α β r := by
  have h : pairWedge2 β α = -pairWedge2 α β := by
    apply linearMap_wedge2_ext; intro x y; simp; ring
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

theorem pairWedge2_neg_right (α β : Module.Dual R M) (r : ⋀[R]^2 M) :
    pairWedge2 α (-β) r = -pairWedge2 α β r := by
  have h : pairWedge2 α (-β) = -pairWedge2 α β := by
    apply linearMap_wedge2_ext; intro x y; simp; ring
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

/-- Canonical pairing `(α ∧ β ∧ γ)(t)` on `⋀[R]^3 M` sending `x ∧ y ∧ z` to the `3 × 3`
determinant of `(α, β, γ)` evaluated on `(x, y, z)`. -/
noncomputable def pairWedge3 (α β γ : Module.Dual R M) : ⋀[R]^3 M →ₗ[R] R :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦
        α (v 0) * (β (v 1) * γ (v 2) - β (v 2) * γ (v 1)) -
        α (v 1) * (β (v 0) * γ (v 2) - β (v 2) * γ (v 0)) +
        α (v 2) * (β (v 0) * γ (v 1) - β (v 1) * γ (v 0))
      map_update_add' := fun v i x y ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | (simp; ring)
      map_update_smul' := fun v i c x ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | (simp; ring)
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;>
          first | omega | (dsimp at hv ⊢; rw [hv]; ring) }

@[simp] theorem pairWedge3_wedge3 (α β γ : Module.Dual R M) (x y z : M) :
    pairWedge3 α β γ (wedge3 (R := R) x y z) =
      α x * (β y * γ z - β z * γ y) -
      α y * (β x * γ z - β z * γ x) +
      α z * (β x * γ y - β y * γ x) := by
  simp [pairWedge3, wedge3_def]

end ExteriorOps

/-! ### 2. Adjoint Action on `⋀^2 g` and `⋀^3 g`, Cocycles, and Lie Bialgebras -/

section LieBialgebraDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The adjoint action `ad_x` of `x ∈ L` on bivectors `⋀[R]^2 L`, extending
`ad_x (y ∧ z) = [x, y] ∧ z + y ∧ [x, z]`. -/
noncomputable def adWedge2 (x : L) : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ wedge2 (R := R) ⁅x, v 0⁆ (v 1) + wedge2 (R := R) (v 0) ⁅x, v 1⁆
      map_update_add' := fun v i a b ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | (simp; abel)
      map_update_smul' := fun v i c a ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | simp [smul_add]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;> dsimp at hv ⊢
        · omega
        · rw [hv, wedge2_swap (R := R) (v 1) ⁅x, v 1⁆, neg_add_cancel]
        · rw [hv, wedge2_swap (R := R) (v 0) ⁅x, v 0⁆, neg_add_cancel]
        · omega }

@[simp] theorem adWedge2_wedge2 (x y z : L) :
    adWedge2 (R := R) x (wedge2 (R := R) y z) =
      wedge2 (R := R) ⁅x, y⁆ z + wedge2 (R := R) y ⁅x, z⁆ := by
  simp [adWedge2, wedge2_def]

/-- `adWedge2` is a Lie algebra representation: `ad_[x, y] = [ad_x, ad_y]`. -/
theorem adWedge2_bracket (x y : L) (r : ⋀[R]^2 L) :
    adWedge2 (R := R) ⁅x, y⁆ r =
      adWedge2 (R := R) x (adWedge2 (R := R) y r) -
        adWedge2 (R := R) y (adWedge2 (R := R) x r) := by
  have h : adWedge2 (R := R) ⁅x, y⁆ =
      adWedge2 (R := R) x ∘ₗ adWedge2 (R := R) y -
        adWedge2 (R := R) y ∘ₗ adWedge2 (R := R) x := by
    apply linearMap_wedge2_ext; intro u v
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [adWedge2_wedge2, map_add, lie_lie, sub_eq_add_neg,
      wedge2_add_left, wedge2_add_right, wedge2_neg_left, wedge2_neg_right]
    abel
  exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L ↦ f r) h

private lemma adWedge3_alt_left (x u w : L) :
    wedge3 (R := R) ⁅x, u⁆ u w + wedge3 (R := R) u ⁅x, u⁆ w + wedge3 (R := R) u u ⁅x, w⁆ = 0 := by
  rw [wedge3_swap_left (R := R) u ⁅x, u⁆ w, wedge3_self_left, add_zero, neg_add_cancel]

private lemma adWedge3_alt_mid (x u w : L) :
    wedge3 (R := R) ⁅x, u⁆ w u + wedge3 (R := R) u ⁅x, w⁆ u + wedge3 (R := R) u w ⁅x, u⁆ = 0 := by
  rw [wedge3_swap_right (R := R) u ⁅x, u⁆ w,
    wedge3_self_outer, add_zero,
    wedge3_swap_right (R := R) ⁅x, u⁆ u w,
    wedge3_swap_left (R := R) ⁅x, u⁆ u w,
    neg_neg, neg_add_cancel]

private lemma adWedge3_alt_right (x u v : L) :
    wedge3 (R := R) ⁅x, u⁆ v v + wedge3 (R := R) u ⁅x, v⁆ v + wedge3 (R := R) u v ⁅x, v⁆ = 0 := by
  rw [wedge3_swap_right (R := R) u v ⁅x, v⁆, wedge3_self_right, zero_add, neg_add_cancel]

/-- The adjoint action `ad_x` of `x ∈ L` on trivectors `⋀[R]^3 L`, extending
`ad_x (u ∧ v ∧ w) = [x, u] ∧ v ∧ w + u ∧ [x, v] ∧ w + u ∧ v ∧ [x, w]`. -/
noncomputable def adWedge3 (x : L) : ⋀[R]^3 L →ₗ[R] ⋀[R]^3 L :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦
        wedge3 (R := R) ⁅x, v 0⁆ (v 1) (v 2) +
        wedge3 (R := R) (v 0) ⁅x, v 1⁆ (v 2) +
        wedge3 (R := R) (v 0) (v 1) ⁅x, v 2⁆
      map_update_add' := fun v i a b ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;>
          first | omega | (simp [wedge3_add_left, wedge3_add_mid, wedge3_add_right]; abel)
      map_update_smul' := fun v i c a ↦ by
        rcases i with ⟨i, hi⟩
        interval_cases i <;> simp only [Function.update_apply] <;>
          split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | simp [smul_add]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        simp only [ne_eq, Fin.mk.injEq] at hij
        interval_cases i <;> interval_cases j <;> dsimp at hv ⊢
        · omega
        · rw [hv]; exact adWedge3_alt_left x (v 1) (v 2)
        · rw [hv]; exact adWedge3_alt_mid x (v 2) (v 1)
        · rw [hv]; exact adWedge3_alt_left x (v 0) (v 2)
        · omega
        · rw [hv]; exact adWedge3_alt_right x (v 0) (v 2)
        · rw [hv]; exact adWedge3_alt_mid x (v 0) (v 1)
        · rw [hv]; exact adWedge3_alt_right x (v 0) (v 1)
        · omega }

@[simp] theorem adWedge3_wedge3 (x u v w : L) :
    adWedge3 (R := R) x (wedge3 (R := R) u v w) =
      wedge3 (R := R) ⁅x, u⁆ v w +
      wedge3 (R := R) u ⁅x, v⁆ w +
      wedge3 (R := R) u v ⁅x, w⁆ := by
  simp [adWedge3, wedge3_def]

/-- `ξ : L →ₗ[R] ⋀[R]^2 L` is a `1`-cocycle with respect to the adjoint representation
`adWedge2` (`arXiv:2310.12966v2`, Section 3.1, `def:bialg`, `eq:cocycle`). -/
def IsLieOneCocycleWedge2 (ξ : L →ₗ[R] ⋀[R]^2 L) : Prop :=
  ∀ x y : L, ξ ⁅x, y⁆ = adWedge2 (R := R) x (ξ y) - adWedge2 (R := R) y (ξ x)

theorem isLieOneCocycleWedge2_def (ξ : L →ₗ[R] ⋀[R]^2 L) :
    IsLieOneCocycleWedge2 ξ ↔
      ∀ x y : L, ξ ⁅x, y⁆ = adWedge2 (R := R) x (ξ y) - adWedge2 (R := R) y (ξ x) := by
  rfl

/-- The `1`-coboundary `x ↦ ad_x r` associated to a bivector `r ∈ ⋀[R]^2 L`. -/
noncomputable def adCoboundary (r : ⋀[R]^2 L) : L →ₗ[R] ⋀[R]^2 L where
  toFun x := adWedge2 (R := R) x r
  map_add' x y := by
    have h : adWedge2 (R := R) (x + y) = adWedge2 (R := R) x + adWedge2 (R := R) y := by
      apply linearMap_wedge2_ext; intro u v; simp [add_lie]; abel
    exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L ↦ f r) h
  map_smul' c x := by
    have h : adWedge2 (R := R) (c • x) = c • adWedge2 (R := R) x := by
      apply linearMap_wedge2_ext; intro u v; simp [smul_lie, smul_add]
    exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] ⋀[R]^2 L ↦ f r) h

@[simp] theorem adCoboundary_apply (r : ⋀[R]^2 L) (x : L) :
    adCoboundary (R := R) r x = adWedge2 (R := R) x r := by rfl

/-- Every `adCoboundary r` is a `1`-cocycle on `L` with values in `⋀[R]^2 L`. -/
theorem isLieOneCocycleWedge2_adCoboundary (r : ⋀[R]^2 L) :
    IsLieOneCocycleWedge2 (adCoboundary (R := R) r) := by
  intro x y; exact adWedge2_bracket (R := R) x y r

variable (R L) in
/-- The subspace `(⋀^2 g)^g` of `ad`-invariant bivectors in `⋀[R]^2 L`. -/
noncomputable def invariantWedge2 : Submodule R (⋀[R]^2 L) where
  carrier := {r : ⋀[R]^2 L | ∀ x : L, adWedge2 (R := R) x r = 0}
  add_mem' {a b} ha hb x := by
    change adWedge2 (R := R) x (a + b) = 0
    rw [map_add, ha x, hb x, add_zero]
  zero_mem' x := by
    change adWedge2 (R := R) x 0 = 0
    rw [map_zero]
  smul_mem' c {a} ha x := by
    change adWedge2 (R := R) x (c • a) = 0
    rw [map_smul, ha x, smul_zero]

theorem mem_invariantWedge2_iff {r : ⋀[R]^2 L} :
    r ∈ invariantWedge2 R L ↔ ∀ x : L, adWedge2 (R := R) x r = 0 := by
  rfl

variable (R L) in
/-- The subspace `(⋀^3 g)^g` of `ad`-invariant trivectors in `⋀[R]^3 L`. -/
noncomputable def invariantWedge3 : Submodule R (⋀[R]^3 L) where
  carrier := {t : ⋀[R]^3 L | ∀ x : L, adWedge3 (R := R) x t = 0}
  add_mem' {a b} ha hb x := by
    change adWedge3 (R := R) x (a + b) = 0
    rw [map_add, ha x, hb x, add_zero]
  zero_mem' x := by
    change adWedge3 (R := R) x 0 = 0
    rw [map_zero]
  smul_mem' c {a} ha x := by
    change adWedge3 (R := R) x (c • a) = 0
    rw [map_smul, ha x, smul_zero]

theorem mem_invariantWedge3_iff {t : ⋀[R]^3 L} :
    t ∈ invariantWedge3 R L ↔ ∀ x : L, adWedge3 (R := R) x t = 0 := by
  rfl

/-- The transpose bracket `ξ^t : Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L`
defined by `⟨[α, β]_*, x⟩ = ⟨α ∧ β, ξ(x)⟩` (`arXiv:2310.12966v2`, Section 3.1, `def:bialg`,
`eq:dual-bracket`). -/
noncomputable def dualBracketOfCocycle (ξ : L →ₗ[R] ⋀[R]^2 L) :
    Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L where
  toFun α :=
    { toFun := fun β ↦
        { toFun := fun x ↦ pairWedge2 α β (ξ x)
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun c x ↦ by simp [map_smul] }
      map_add' := fun β₁ β₂ ↦ by
        ext x
        have h : pairWedge2 α (β₁ + β₂) = pairWedge2 α β₁ + pairWedge2 α β₂ := by
          apply linearMap_wedge2_ext; intro u v; simp; ring
        exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] R ↦ f (ξ x)) h
      map_smul' := fun c β ↦ by
        ext x
        have h : pairWedge2 α (c • β) = c • pairWedge2 α β := by
          apply linearMap_wedge2_ext; intro u v; simp; ring
        exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] R ↦ f (ξ x)) h }
  map_add' α₁ α₂ := by
    ext β x
    have h : pairWedge2 (α₁ + α₂) β = pairWedge2 α₁ β + pairWedge2 α₂ β := by
      apply linearMap_wedge2_ext; intro u v; simp; ring
    exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] R ↦ f (ξ x)) h
  map_smul' c α := by
    ext β x
    have h : pairWedge2 (c • α) β = c • pairWedge2 α β := by
      apply linearMap_wedge2_ext; intro u v; simp; ring
    exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] R ↦ f (ξ x)) h

@[simp] theorem dualBracketOfCocycle_apply (ξ : L →ₗ[R] ⋀[R]^2 L)
    (α β : Module.Dual R L) (x : L) :
    dualBracketOfCocycle ξ α β x = pairWedge2 α β (ξ x) := by rfl

theorem dualBracketOfCocycle_self (ξ : L →ₗ[R] ⋀[R]^2 L) (α : Module.Dual R L) :
    dualBracketOfCocycle ξ α α = 0 := by
  ext x
  have h : pairWedge2 α α = 0 := by
    apply linearMap_wedge2_ext; intro u v; simp; ring
  exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] R ↦ f (ξ x)) h

theorem dualBracketOfCocycle_swap (ξ : L →ₗ[R] ⋀[R]^2 L) (α β : Module.Dual R L) :
    dualBracketOfCocycle ξ β α = -dualBracketOfCocycle ξ α β := by
  ext x; exact pairWedge2_swap α β (ξ x)

/-- The transpose `ξ^t` induces a Lie bracket on `Module.Dual R L`, i.e., satisfies the Jacobi
identity (`arXiv:2310.12966v2`, Section 3.1, `def:bialg`). -/
def IsDualLieBracket (ξ : L →ₗ[R] ⋀[R]^2 L) : Prop :=
  ∀ α β γ : Module.Dual R L,
    dualBracketOfCocycle ξ α (dualBracketOfCocycle ξ β γ) +
    dualBracketOfCocycle ξ β (dualBracketOfCocycle ξ γ α) +
    dualBracketOfCocycle ξ γ (dualBracketOfCocycle ξ α β) = 0

/-- `(L, ξ)` is a *Lie bialgebra* when `ξ` is a `1`-cocycle with respect to `adWedge2` and its
transpose `ξ^t` induces a Lie bracket on `Module.Dual R L` (`arXiv:2310.12966v2`, Section 3.1,
`def:bialg`). -/
def IsLieBialgebra (ξ : L →ₗ[R] ⋀[R]^2 L) : Prop :=
  IsLieOneCocycleWedge2 ξ ∧ IsDualLieBracket ξ

theorem isDualLieBracket_iff (ξ : L →ₗ[R] ⋀[R]^2 L) :
    IsDualLieBracket ξ ↔
      ∀ α β γ : Module.Dual R L,
        dualBracketOfCocycle ξ α (dualBracketOfCocycle ξ β γ) +
        dualBracketOfCocycle ξ β (dualBracketOfCocycle ξ γ α) +
        dualBracketOfCocycle ξ γ (dualBracketOfCocycle ξ α β) = 0 := by
  rfl

theorem isLieBialgebra_iff (ξ : L →ₗ[R] ⋀[R]^2 L) :
    IsLieBialgebra ξ ↔ IsLieOneCocycleWedge2 ξ ∧ IsDualLieBracket ξ := by
  rfl

/-- Type synonym for `Module.Dual R L` endowed with the dual Lie bracket `ξ^t` when
`IsDualLieBracket ξ` holds (`arXiv:2310.12966v2`, Section 3.1, `def:bialg`). -/
@[ext]
structure DualLieSpace (ξ : L →ₗ[R] ⋀[R]^2 L) where
  /-- Underlying linear functional in `Module.Dual R L`. -/
  toDual : Module.Dual R L

/-- View a linear functional in `Module.Dual R L` as an element of `DualLieSpace ξ`. -/
def DualLieSpace.ofDual (ξ : L →ₗ[R] ⋀[R]^2 L) (α : Module.Dual R L) : DualLieSpace ξ :=
  ⟨α⟩

instance instAddCommGroupDualLieSpace (ξ : L →ₗ[R] ⋀[R]^2 L) :
    AddCommGroup (DualLieSpace ξ) where
  add α β := ⟨α.toDual + β.toDual⟩
  zero := ⟨0⟩
  neg α := ⟨-α.toDual⟩
  sub α β := ⟨α.toDual - β.toDual⟩
  nsmul n α := ⟨n • α.toDual⟩
  zsmul n α := ⟨n • α.toDual⟩
  add_assoc α β γ := DualLieSpace.ext (add_assoc α.toDual β.toDual γ.toDual)
  zero_add α := DualLieSpace.ext (zero_add α.toDual)
  add_zero α := DualLieSpace.ext (add_zero α.toDual)
  nsmul_zero α := DualLieSpace.ext (zero_nsmul α.toDual)
  nsmul_succ n α := DualLieSpace.ext (succ_nsmul α.toDual n)
  zsmul_zero' α := DualLieSpace.ext (zero_zsmul α.toDual)
  zsmul_succ' n α := DualLieSpace.ext (SubNegMonoid.zsmul_succ' n α.toDual)
  zsmul_neg' n α := DualLieSpace.ext (SubNegMonoid.zsmul_neg' n α.toDual)
  sub_eq_add_neg α β := DualLieSpace.ext (sub_eq_add_neg α.toDual β.toDual)
  neg_add_cancel α := DualLieSpace.ext (neg_add_cancel α.toDual)
  add_comm α β := DualLieSpace.ext (add_comm α.toDual β.toDual)

instance instModuleDualLieSpace (ξ : L →ₗ[R] ⋀[R]^2 L) :
    Module R (DualLieSpace ξ) where
  smul c α := ⟨c • α.toDual⟩
  one_smul α := DualLieSpace.ext (one_smul R α.toDual)
  mul_smul c₁ c₂ α := DualLieSpace.ext (mul_smul c₁ c₂ α.toDual)
  smul_zero c := DualLieSpace.ext (smul_zero c)
  smul_add c α β := DualLieSpace.ext (smul_add c α.toDual β.toDual)
  add_smul c₁ c₂ α := DualLieSpace.ext (add_smul c₁ c₂ α.toDual)
  zero_smul α := DualLieSpace.ext (zero_smul R α.toDual)

noncomputable instance instLieRingDualLieSpace (ξ : L →ₗ[R] ⋀[R]^2 L)
    [hξ : Fact (IsDualLieBracket ξ)] :
    LieRing (DualLieSpace ξ) where
  bracket α β := ⟨dualBracketOfCocycle ξ α.toDual β.toDual⟩
  add_lie α₁ α₂ β := by
    ext x
    change dualBracketOfCocycle ξ (α₁.toDual + α₂.toDual) β.toDual x =
      dualBracketOfCocycle ξ α₁.toDual β.toDual x + dualBracketOfCocycle ξ α₂.toDual β.toDual x
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
  lie_add α β₁ β₂ := by
    ext x
    change dualBracketOfCocycle ξ α.toDual (β₁.toDual + β₂.toDual) x =
      dualBracketOfCocycle ξ α.toDual β₁.toDual x + dualBracketOfCocycle ξ α.toDual β₂.toDual x
    rw [map_add, LinearMap.add_apply]
  lie_self α := by
    ext x
    change dualBracketOfCocycle ξ α.toDual α.toDual x = 0
    rw [dualBracketOfCocycle_self, LinearMap.zero_apply]
  leibniz_lie α β γ := by
    ext x
    change dualBracketOfCocycle ξ α.toDual (dualBracketOfCocycle ξ β.toDual γ.toDual) x =
      dualBracketOfCocycle ξ (dualBracketOfCocycle ξ α.toDual β.toDual) γ.toDual x +
        dualBracketOfCocycle ξ β.toDual (dualBracketOfCocycle ξ α.toDual γ.toDual) x
    simp only [dualBracketOfCocycle_apply]
    have hj := congrArg (fun f : Module.Dual R L ↦ f x) (hξ.out α.toDual β.toDual γ.toDual)
    simp only [LinearMap.add_apply, LinearMap.zero_apply, dualBracketOfCocycle_apply] at hj
    have h1 : pairWedge2 β.toDual (dualBracketOfCocycle ξ γ.toDual α.toDual) (ξ x) =
        -pairWedge2 β.toDual (dualBracketOfCocycle ξ α.toDual γ.toDual) (ξ x) := by
      rw [dualBracketOfCocycle_swap ξ α.toDual γ.toDual, pairWedge2_neg_right]
    have h2 : pairWedge2 γ.toDual (dualBracketOfCocycle ξ α.toDual β.toDual) (ξ x) =
        -pairWedge2 (dualBracketOfCocycle ξ α.toDual β.toDual) γ.toDual (ξ x) :=
      pairWedge2_swap (dualBracketOfCocycle ξ α.toDual β.toDual) γ.toDual (ξ x)
    rw [h1, h2] at hj
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add, zero_add] at hj
    exact hj

instance instLieAlgebraDualLieSpace (ξ : L →ₗ[R] ⋀[R]^2 L) [hξ : Fact (IsDualLieBracket ξ)] :
    LieAlgebra R (DualLieSpace ξ) where
  lie_smul c α β := DualLieSpace.ext (map_smul (dualBracketOfCocycle ξ α.toDual) c β.toDual)

end LieBialgebraDefs

end Papers.arxiv_2310_12966
