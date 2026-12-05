module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Papers.arxiv_2306_08449.NetMorphisms

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Tensor Product and Permutation Symmetry on $Z^1_c(\mathcal{A}_K)$

Formalization of Sections 3.4 and 3.5 (, Proposition `\ref{tens:3}`,
, Lemmas `\ref{sim:1}`–`\ref{sim:3}`, and Proposition `\ref{sim:5}`) of
*Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology*
(`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `CovariantCocycle.tensor`, `Intertwiner.tensor`, `Intertwiner.tensor_comp`,
  `Intertwiner.tensor_id`, `Intertwiner.tensor_star`, `unitCocycle_tensor`,
  `tensor_unitCocycle`
* `CovariantCocycle.crossOp`, `CovariantCocycle.crossRoberts`, `CovariantCocycle.evalRhoAt`,
  `CovariantCocycle.crossEqualPath`, `CovariantCocycle.crossPath`
* `CovariantCocycle.crossPath_eq_of_homotopic`, `CovariantCocycle.crossPath_eq_of_endpoints`,
  `CovariantCocycle.crossPath_eq_swap_of_perp_endpoints`, `CovariantCocycle.crossOp_covariant`,
  `CovariantCocycle.crossOp_covariant_adj`
* `braidOp`, `braidOp_eq_of_perp`, `braidOp_mem_alg`, `braiding`, `braidingIso`,
  `braiding_isUnitary`, `braiding_symmetry`, `braiding_naturality`
* `rhoAt_tensor_eq`, `tensor_assoc`, `tensorHom_assoc`,
  `instMonoidalCategoryCovariantCocycle`, `hexagon_forward`, `hexagon_reverse`,
  `instBraidedCategoryCovariantCocycle`, `instSymmetricCategoryCovariantCocycle`

## Source correspondence

* Section 3.4 (`tens:1`, `tens:2`, `Prop. tens:3`): `CovariantCocycle.tensor`,
  `Intertwiner.tensor`, `tensor_assoc`, and `instMonoidalCategoryCovariantCocycle`.
* Section 3.5 (`Lemma sim:1`–`Lemma sim:3`, `Prop. sim:5`): `crossOp`, `crossPath`,
  `crossPath_eq_of_homotopic`, `crossPath_eq_swap_of_perp_endpoints`, `crossOp_covariant`,
  `braiding`, and `instSymmetricCategoryCovariantCocycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open CategoryTheory
open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Tensor product of covariant 1-cocycles and intertwiners (§3.4) -/

section TensorStructure
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Tensor product `(X ⊗ Y)_b(g) := X_b(g) ρ^X,(∂₁ b)_{|b|}(Y_b(g))` (`eq. tens:1`) of two
covariant 1-cocycles `X` and `Y`. -/
noncomputable def CovariantCocycle.tensor (X Y : CovariantCocycle net) :
    CovariantCocycle net where
  op g b := X.op g b * X.rhoAt b.d1 b.supp (Y.op g b)
  op_mem_alg g b :=
    mul_mem (X.op_mem_alg g b) (X.rhoAt_mem_alg_of_le b.d1_le (Y.op_mem_alg g b))
  star_op_mul_op g b := by
    simp only [star_mul, mul_assoc]
    rw [← mul_assoc (star (X.op g b)), X.star_op_mul_op, one_mul,
      ← X.rhoAt_star, ← X.rhoAt_mul, Y.star_op_mul_op, X.rhoAt_one]
  op_mul_star_op g b := by
    simp only [star_mul, mul_assoc]
    rw [← mul_assoc (X.rhoAt b.d1 b.supp (Y.op g b)), ← X.rhoAt_star, ← X.rhoAt_mul,
      Y.op_mul_star_op, X.rhoAt_one, one_mul, X.op_mul_star_op]
  cocycle_eq c σ g := by
    have hg0 : Y.op σ (g • c.d0) ∈ net.alg (g • c.supp) :=
      net.isotony (CausalSymmetry.smul_mono g c.d0_le)
        (by simpa only [Simplex1.smul_supp] using Y.op_mem_alg σ (g • c.d0))
    have hshift := X.op_mul_rhoAt_autInv g c.d2 (a := c.supp) hg0
    simp only [← c.d1_d0, ← Simplex1.smul_d1] at hshift
    rw [← X.rhoAt_eq_of_le (o := c.d1.d1) c.d1_le (Y.op_mem_alg (σ * g) c.d1), c.d1_d1,
      X.cocycle_eq c σ g, Y.cocycle_eq c σ g, X.rhoAt_mul c.d2.d1 c.supp _ _,
      ObservableNet.autInv_mul_op, Simplex1.smul_supp,
      ← X.rhoAt_eq_of_le (o := (g • c.d0).d1) (CausalSymmetry.smul_mono g c.d0_le)
        (by simpa only [Simplex1.smul_supp] using Y.op_mem_alg σ (g • c.d0)),
      ← X.rhoAt_eq_of_le (o := c.d2.d1) c.d2_le (Y.op_mem_alg g c.d2)]
    calc (net.autInv g (X.op σ (g • c.d0)) * X.op g c.d2) *
          (X.rhoAt c.d2.d1 c.supp (net.autInv g (Y.op σ (g • c.d0))) *
            X.rhoAt c.d2.d1 c.supp (Y.op g c.d2))
        = net.autInv g (X.op σ (g • c.d0)) *
            (X.op g c.d2 * X.rhoAt c.d2.d1 c.supp (net.autInv g (Y.op σ (g • c.d0)))) *
              X.rhoAt c.d2.d1 c.supp (Y.op g c.d2) := by simp only [mul_assoc]
      _ = _ := by rw [hshift]; simp only [mul_assoc]

namespace CovariantCocycle
@[simp] theorem tensor_op (X Y : CovariantCocycle net) (g : P) (b : Simplex1 K) :
    (X.tensor Y).op g b = X.op g b * X.rhoAt b.d1 b.supp (Y.op g b) := rfl
@[simp] theorem tensor_roberts (X Y : CovariantCocycle net) (b : Simplex1 K) :
    (X.tensor Y).roberts b = X.roberts b * X.rhoAt b.d1 b.supp (Y.roberts b) := rfl
@[simp] theorem tensor_vertexOp (X Y : CovariantCocycle net) (o : K) (g : P) :
    (X.tensor Y).vertexOp o g = X.vertexOp o g * X.rhoAt o o (Y.vertexOp o g) := rfl
end CovariantCocycle

/-- Tensor product `(t ⊗ s)_a := t_a ρ^X,(a)_a(s_a)` (`eq. tens:2`) of intertwiners
`t ∈ (X, Y)` and `s ∈ (Z, L)`. -/
noncomputable def Intertwiner.tensor {X Y Z L : CovariantCocycle net}
    (t : Intertwiner X Y) (s : Intertwiner Z L) : Intertwiner (X.tensor Z) (Y.tensor L) where
  app a := t.app a * X.rhoAt a a (s.app a)
  mem_alg a := mul_mem (t.mem_alg a) (X.rhoAt_mem_alg_of_le le_rfl (s.mem_alg a))
  intertwine g b := by
    have hshift := X.op_mul_rhoAt_autInv g b (a := b.d0) (s.mem_alg (g • b.d0))
    have hrho0 := X.rhoAt_eq_of_le (o := b.d1) b.d0_le (net.autInv_mem_alg (s.mem_alg (g • b.d0)))
    have hrho1 := X.rhoAt_eq_of_le (o := b.d1) b.d1_le (s.mem_alg b.d1)
    change net.autInv g (t.app (g • b.d0) * X.rhoAt (g • b.d0) (g • b.d0) (s.app (g • b.d0))) *
        (X.op g b * X.rhoAt b.d1 b.supp (Z.op g b)) =
      (Y.op g b * Y.rhoAt b.d1 b.supp (L.op g b)) * (t.app b.d1 * X.rhoAt b.d1 b.d1 (s.app b.d1))
    calc net.autInv g (t.app (g • b.d0) * X.rhoAt (g • b.d0) (g • b.d0) (s.app (g • b.d0))) *
          (X.op g b * X.rhoAt b.d1 b.supp (Z.op g b))
        = net.autInv g (t.app (g • b.d0)) *
            (net.autInv g (X.rhoAt (g • b.d0) (g • b.d0) (s.app (g • b.d0))) * X.op g b) *
              X.rhoAt b.d1 b.supp (Z.op g b) := by
            rw [ObservableNet.autInv_mul_op]; simp only [mul_assoc]
      _ = (net.autInv g (t.app (g • b.d0)) * X.op g b) *
            (X.rhoAt b.d1 b.supp (net.autInv g (s.app (g • b.d0))) *
              X.rhoAt b.d1 b.supp (Z.op g b)) := by rw [← hshift, ← hrho0]; simp only [mul_assoc]
      _ = Y.op g b * (t.app b.d1 * X.rhoAt b.d1 b.supp (L.op g b)) *
            X.rhoAt b.d1 b.d1 (s.app b.d1) := by
            rw [t.intertwine g b, ← X.rhoAt_mul, s.intertwine g b, X.rhoAt_mul, hrho1]
            simp only [mul_assoc]
      _ = _ := by rw [t.app_mul_rhoAt b.d1 (L.op_mem_alg g b)]; simp only [mul_assoc]

namespace Intertwiner
variable {X Y Z L X' Z' : CovariantCocycle net}

@[simp] theorem tensor_app (t : Intertwiner X Y) (s : Intertwiner Z L) (a : K) :
    (t.tensor s).app a = t.app a * X.rhoAt a a (s.app a) := rfl
theorem tensor_app_symm (t : Intertwiner X Y) (s : Intertwiner Z L) (a : K) :
    (t.tensor s).app a = Y.rhoAt a a (s.app a) * t.app a :=
  t.app_mul_rhoAt a (s.mem_alg a)
theorem tensor_comp (t₂ : Intertwiner Y X') (t₁ : Intertwiner X Y)
    (s₂ : Intertwiner L Z') (s₁ : Intertwiner Z L) :
    (t₂.comp t₁).tensor (s₂.comp s₁) = (t₂.tensor s₂).comp (t₁.tensor s₁) := by
  refine Intertwiner.ext (funext fun a => ?_)
  simp only [tensor_app, comp_app, CovariantCocycle.rhoAt_mul, mul_assoc]
  rw [← mul_assoc (t₁.app a), t₁.app_mul_rhoAt a (s₂.mem_alg a), mul_assoc]
@[simp] theorem tensor_id (X Y : CovariantCocycle net) :
    (Intertwiner.id X).tensor (Intertwiner.id Y) = Intertwiner.id (X.tensor Y) :=
  Intertwiner.ext (funext fun a => by simp)
@[simp] theorem tensor_star (t : Intertwiner X Y) (s : Intertwiner Z L) :
    (t.tensor s).star = t.star.tensor s.star :=
  Intertwiner.ext (funext fun a => by
    simp only [star_app, tensor_app, star_mul, ← CovariantCocycle.rhoAt_star]
    exact (t.star.app_mul_rhoAt a (star_mem (s.mem_alg a))).symm)
@[simp] theorem tensor_zero_left (s : Intertwiner Z L) :
    (0 : Intertwiner X Y).tensor s = 0 := Intertwiner.ext (funext fun a => by simp)
@[simp] theorem tensor_zero_right (t : Intertwiner X Y) :
    t.tensor (0 : Intertwiner Z L) = 0 := Intertwiner.ext (funext fun a => by simp)
theorem tensor_add_left (t₁ t₂ : Intertwiner X Y) (s : Intertwiner Z L) :
    (t₁ + t₂).tensor s = t₁.tensor s + t₂.tensor s :=
  Intertwiner.ext (funext fun a => by simp [add_mul])
theorem tensor_add_right (t : Intertwiner X Y) (s₁ s₂ : Intertwiner Z L) :
    t.tensor (s₁ + s₂) = t.tensor s₁ + t.tensor s₂ :=
  Intertwiner.ext (funext fun a => by simp [mul_add])
@[simp] theorem tensor_smul_left (c : ℂ) (t : Intertwiner X Y) (s : Intertwiner Z L) :
    (c • t).tensor s = c • (t.tensor s) := Intertwiner.ext (funext fun a => by simp)
@[simp] theorem tensor_smul_right (c : ℂ) (t : Intertwiner X Y) (s : Intertwiner Z L) :
    t.tensor (c • s) = c • (t.tensor s) := Intertwiner.ext (funext fun a => by simp)
theorem norm_tensor_le (t : Intertwiner X Y) (s : Intertwiner Z L) :
    ‖t.tensor s‖ ≤ ‖t‖ * ‖s‖ := by
  let o : K := CausalPoset.nonempty.some
  rw [t.norm_def_at o, s.norm_def_at o, (t.tensor s).norm_def_at o, tensor_app]
  simpa only [CovariantCocycle.norm_rhoAt] using norm_mul_le (t.app o) (X.rhoAt o o (s.app o))
end Intertwiner

@[simp] theorem eqToHom_app {X Y : CovariantCocycle net} (h : X = Y) (a : K) :
    (eqToHom h : X ⟶ Y).app a = 1 := by subst h; rfl
@[simp] theorem unitCocycle_tensor (X : CovariantCocycle net) :
    (unitCocycle net).tensor X = X :=
  CovariantCocycle.ext (funext₂ fun g b => by simp [unitCocycle_rhoAt])
@[simp] theorem tensor_unitCocycle (X : CovariantCocycle net) :
    X.tensor (unitCocycle net) = X := CovariantCocycle.ext (funext₂ fun g b => by simp)
theorem id_unitCocycle_tensor_app {X Y : CovariantCocycle net} (t : Intertwiner X Y) (a : K) :
    ((Intertwiner.id (unitCocycle net)).tensor t).app a = t.app a := by simp [unitCocycle_rhoAt]
theorem tensor_id_unitCocycle_app {X Y : CovariantCocycle net} (t : Intertwiner X Y) (a : K) :
    (t.tensor (Intertwiner.id (unitCocycle net))).app a = t.app a := by simp
theorem id_unitCocycle_tensor {X Y : CovariantCocycle net} (t : Intertwiner X Y) :
    (Intertwiner.id (unitCocycle net)).tensor t ≫ eqToHom (unitCocycle_tensor Y) =
      eqToHom (unitCocycle_tensor X) ≫ t :=
  Intertwiner.ext (funext fun a => by simp [unitCocycle_rhoAt])
theorem tensor_id_unitCocycle {X Y : CovariantCocycle net} (t : Intertwiner X Y) :
    t.tensor (Intertwiner.id (unitCocycle net)) ≫ eqToHom (tensor_unitCocycle Y) =
      eqToHom (tensor_unitCocycle X) ≫ t :=
  Intertwiner.ext (funext fun a => by simp)

end TensorStructure

/-! ### Permutation cross-product `X × Y` and `Lemmas sim:1–sim:3` (§3.5) -/

private theorem unitary_swap_mul {E : Type*} [Ring E] [StarRing E] {A B C D : E}
    (hA : star A * A = 1) (hD : D * star D = 1) (h : A * B = C * D) :
    B * star D = star A * C := by
  calc B * star D = (star A * A) * B * star D := by rw [hA, one_mul]
    _ = star A * (A * B) * star D := by simp only [mul_assoc]
    _ = star A * C * (D * star D) := by rw [h]; simp only [mul_assoc]
    _ = star A * C := by rw [hD, mul_one]

namespace CovariantCocycle

section CrossProduct
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Cross-product operator `(X × Y)_{b₁, b₂}(g) := X_{b₁}(g) ρ^X,(∂₁ b₁)_{|b₂|}(Y_{b₂}(g))`
on a pair of 1-simplices `b₁, b₂`. -/
noncomputable def crossOp (X Y : CovariantCocycle net) (g : P) (b₁ b₂ : Simplex1 K) :
    H →L[ℂ] H := X.op g b₁ * X.rhoAt b₁.d1 b₂.supp (Y.op g b₂)

theorem crossOp_def (X Y : CovariantCocycle net) (g : P) (b₁ b₂ : Simplex1 K) :
    X.crossOp Y g b₁ b₂ = X.op g b₁ * X.rhoAt b₁.d1 b₂.supp (Y.op g b₂) := rfl

/-- Roberts specialization `(X × Y)_{b₁, b₂} := (X × Y)_{b₁, b₂}(1)`. -/
noncomputable def crossRoberts (X Y : CovariantCocycle net) (b₁ b₂ : Simplex1 K) :
    H →L[ℂ] H := X.crossOp Y 1 b₁ b₂

theorem crossRoberts_def (X Y : CovariantCocycle net) (b₁ b₂ : Simplex1 K) :
    X.crossRoberts Y b₁ b₂ = X.crossOp Y 1 b₁ b₂ := rfl
theorem crossRoberts_eq (X Y : CovariantCocycle net) (b₁ b₂ : Simplex1 K) :
    X.crossRoberts Y b₁ b₂ = X.roberts b₁ * X.rhoAt b₁.d1 b₂.supp (Y.roberts b₂) := rfl
@[simp] theorem crossOp_self (X Y : CovariantCocycle net) (g : P) (b : Simplex1 K) :
    X.crossOp Y g b b = (X.tensor Y).op g b := rfl
@[simp] theorem crossRoberts_self (X Y : CovariantCocycle net) (b : Simplex1 K) :
    X.crossRoberts Y b b = (X.tensor Y).roberts b := rfl
@[simp] theorem crossOp_mem_unitary (X Y : CovariantCocycle net) (g : P) (b₁ b₂ : Simplex1 K) :
    X.crossOp Y g b₁ b₂ ∈ unitary (H →L[ℂ] H) :=
  mul_mem (X.op_mem_unitary g b₁) (X.rhoAt_mem_unitary (Y.op_mem_unitary g b₂))
theorem star_crossOp_mul (X Y : CovariantCocycle net) (g : P) (b₁ b₂ : Simplex1 K) :
    star (X.crossOp Y g b₁ b₂) * X.crossOp Y g b₁ b₂ = 1 :=
  Unitary.coe_star_mul_self ⟨_, X.crossOp_mem_unitary Y g b₁ b₂⟩
theorem crossOp_mul_star (X Y : CovariantCocycle net) (g : P) (b₁ b₂ : Simplex1 K) :
    X.crossOp Y g b₁ b₂ * star (X.crossOp Y g b₁ b₂) = 1 :=
  Unitary.coe_mul_star_self ⟨_, X.crossOp_mem_unitary Y g b₁ b₂⟩
@[simp] theorem crossRoberts_mem_unitary (X Y : CovariantCocycle net) (b₁ b₂ : Simplex1 K) :
    X.crossRoberts Y b₁ b₂ ∈ unitary (H →L[ℂ] H) := X.crossOp_mem_unitary Y 1 b₁ b₂
theorem star_crossRoberts_mul (X Y : CovariantCocycle net) (b₁ b₂ : Simplex1 K) :
    star (X.crossRoberts Y b₁ b₂) * X.crossRoberts Y b₁ b₂ = 1 := X.star_crossOp_mul Y 1 b₁ b₂
theorem crossRoberts_mul_star (X Y : CovariantCocycle net) (b₁ b₂ : Simplex1 K) :
    X.crossRoberts Y b₁ b₂ * star (X.crossRoberts Y b₁ b₂) = 1 := X.crossOp_mul_star Y 1 b₁ b₂
theorem crossOp_degen_left (X Y : CovariantCocycle net) (g : P) {b₁ b₂ : Simplex1 K}
    (hb₁ : b₁.IsDegenerate) :
    X.crossOp Y g b₁ b₂ = X.vertexOp b₁.d0 g * X.rhoAt b₁.d1 b₂.supp (Y.op g b₂) := by
  rw [crossOp_def, X.op_eq_vertexOp_of_isDegenerate hb₁ g]
theorem crossOp_degen_right (X Y : CovariantCocycle net) (g : P) {b₁ b₂ : Simplex1 K}
    (hb₂ : b₂.IsDegenerate) :
    X.crossOp Y g b₁ b₂ = X.op g b₁ * X.rhoAt b₁.d1 b₂.d0 (Y.vertexOp b₂.d0 g) := by
  rw [crossOp_def, Y.op_eq_vertexOp_of_isDegenerate hb₂ g,
    X.rhoAt_eq_of_le b₂.d0_le (Y.vertexOp_mem_alg b₂.d0 g)]
@[simp] theorem crossRoberts_degen_left (X Y : CovariantCocycle net) {b₁ b₂ : Simplex1 K}
    (hb₁ : b₁.IsDegenerate) : X.crossRoberts Y b₁ b₂ = X.rhoAt b₁.d1 b₂.supp (Y.roberts b₂) := by
  rw [crossRoberts_eq, X.roberts_eq_one_of_isDegenerate hb₁, one_mul]
@[simp] theorem crossRoberts_degen_right (X Y : CovariantCocycle net) {b₁ b₂ : Simplex1 K}
    (hb₂ : b₂.IsDegenerate) : X.crossRoberts Y b₁ b₂ = X.roberts b₁ := by
  rw [crossRoberts_eq, Y.roberts_eq_one_of_isDegenerate hb₂, X.rhoAt_one, mul_one]
theorem crossOp_eq_swap_of_perp (X Y : CovariantCocycle net) (g : P) {b₁ b₂ : Simplex1 K}
    (hperp : CausalPoset.perp b₁.supp b₂.supp) : X.crossOp Y g b₁ b₂ = Y.crossOp X g b₂ b₁ := by
  rw [crossOp_def, crossOp_def,
    X.rhoAt_eq_self_of_perp (CausalPoset.perp_symm (CausalPoset.k2 hperp b₁.d1_le))
      (Y.op_mem_alg g b₂),
    Y.rhoAt_eq_self_of_perp (CausalPoset.perp_right_mono hperp b₂.d1_le) (X.op_mem_alg g b₁)]
  exact net.causality_comm hperp (X.op_mem_alg g b₁) (Y.op_mem_alg g b₂)
theorem crossRoberts_eq_swap_of_perp (X Y : CovariantCocycle net) {b₁ b₂ : Simplex1 K}
    (hperp : CausalPoset.perp b₁.supp b₂.supp) : X.crossRoberts Y b₁ b₂ = Y.crossRoberts X b₂ b₁ :=
  X.crossOp_eq_swap_of_perp Y 1 hperp

/-- Path transport of `Y.roberts` through `X.rhoAt a₁`: product of `X.rhoAt a₁ d.supp (Y.roberts d)`
along a simplicial path `q : a₂ → o₂`. -/
noncomputable def evalRhoAt (X Y : CovariantCocycle net) (a₁ : K) :
    {a₂ o₂ : K} → CausalPath K a₂ o₂ → (H →L[ℂ] H)
  | _, _, .single d => X.rhoAt a₁ d.supp (Y.roberts d)
  | _, _, .step d q => X.rhoAt a₁ d.supp (Y.roberts d) * evalRhoAt X Y a₁ q

@[simp] theorem evalRhoAt_single (X Y : CovariantCocycle net) (a₁ : K) (d : Simplex1 K) :
    X.evalRhoAt Y a₁ (.single d) = X.rhoAt a₁ d.supp (Y.roberts d) := rfl
@[simp] theorem evalRhoAt_step (X Y : CovariantCocycle net) (a₁ : K) {a₂ : K}
    (d : Simplex1 K) (q : CausalPath K a₂ d.d1) :
    X.evalRhoAt Y a₁ (.step d q) = X.rhoAt a₁ d.supp (Y.roberts d) * X.evalRhoAt Y a₁ q := rfl
@[simp] theorem evalRhoAt_cast (X Y : CovariantCocycle net) (a₁ : K) {a₂ a₂' o₂ o₂' : K}
    (ha : a₂ = a₂') (ho : o₂ = o₂') (q : CausalPath K a₂ o₂) :
    X.evalRhoAt Y a₁ (q.cast ha ho) = X.evalRhoAt Y a₁ q := by subst ha ho; rfl
@[simp] theorem evalRhoAt_comp (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ o₂' : K}
    (q₁ : CausalPath K o₂ o₂') (q₂ : CausalPath K a₂ o₂) :
    X.evalRhoAt Y a₁ (q₁.comp q₂) = X.evalRhoAt Y a₁ q₁ * X.evalRhoAt Y a₁ q₂ := by
  induction q₁ with
  | single _ => rfl
  | step d q₁ ih => rw [CausalPath.comp_step, evalRhoAt_step, evalRhoAt_step, ih, mul_assoc]
@[simp] theorem evalRhoAt_mem_unitary (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    (q : CausalPath K a₂ o₂) : X.evalRhoAt Y a₁ q ∈ unitary (H →L[ℂ] H) := by
  induction q with
  | single d => exact X.rhoAt_mem_unitary (Y.roberts_mem_unitary d)
  | step d _ ih => exact mul_mem (X.rhoAt_mem_unitary (Y.roberts_mem_unitary d)) ih
theorem star_evalRhoAt_mul (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    (q : CausalPath K a₂ o₂) : star (X.evalRhoAt Y a₁ q) * X.evalRhoAt Y a₁ q = 1 :=
  Unitary.coe_star_mul_self ⟨_, X.evalRhoAt_mem_unitary Y a₁ q⟩
theorem evalRhoAt_mul_star (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    (q : CausalPath K a₂ o₂) : X.evalRhoAt Y a₁ q * star (X.evalRhoAt Y a₁ q) = 1 :=
  Unitary.coe_mul_star_self ⟨_, X.evalRhoAt_mem_unitary Y a₁ q⟩
theorem evalRhoAt_mem_globalCStar (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    (q : CausalPath K a₂ o₂) : X.evalRhoAt Y a₁ q ∈ net.globalCStar := by
  induction q with
  | single d => exact X.rhoAt_mem_globalCStar a₁ (Y.roberts_mem_alg d)
  | step d _ ih => exact mul_mem (X.rhoAt_mem_globalCStar a₁ (Y.roberts_mem_alg d)) ih
@[simp] theorem evalRhoAt_pairPath (X Y : CovariantCocycle net) (a₁ : K) (c : Simplex2 K) :
    X.evalRhoAt Y a₁ c.pairPath = X.rhoAt a₁ c.d1.supp (Y.roberts c.d1) := by
  change X.evalRhoAt Y a₁ ((CausalPath.step c.d0
    ((CausalPath.single c.d2).cast rfl c.d1_d0.symm)).cast c.d1_d1.symm c.d0_d0) = _
  rw [evalRhoAt_cast, evalRhoAt_step, evalRhoAt_cast, evalRhoAt_single,
    ← X.rhoAt_eq_of_le (o := a₁) c.d0_le (Y.roberts_mem_alg c.d0),
    ← X.rhoAt_eq_of_le (o := a₁) c.d2_le (Y.roberts_mem_alg c.d2),
    ← X.rhoAt_mul, Y.roberts_cocycle c,
    X.rhoAt_eq_of_le (o := a₁) c.d1_le (Y.roberts_mem_alg c.d1)]
theorem evalRhoAt_eq_of_elemDeform (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    {q₁ q₂ : CausalPath K a₂ o₂} (h : CausalPath.ElemDeform q₁ q₂) :
    X.evalRhoAt Y a₁ q₁ = X.evalRhoAt Y a₁ q₂ := by
  induction h with
  | single_expand c => exact (X.evalRhoAt_pairPath Y a₁ c).symm
  | single_contract c => exact X.evalRhoAt_pairPath Y a₁ c
  | step_expand _ _ => rw [evalRhoAt_step, evalRhoAt_comp, evalRhoAt_pairPath]
  | step_contract _ _ => rw [evalRhoAt_comp, evalRhoAt_pairPath, evalRhoAt_step]
  | step_tail _ _ ih => rw [evalRhoAt_step, evalRhoAt_step, ih]
theorem evalRhoAt_eq_of_homotopic (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    {q₁ q₂ : CausalPath K a₂ o₂} (h : CausalPath.Homotopic q₁ q₂) :
    X.evalRhoAt Y a₁ q₁ = X.evalRhoAt Y a₁ q₂ :=
  Relation.EqvGen.rec (motive := fun x y _ => X.evalRhoAt Y a₁ x = X.evalRhoAt Y a₁ y)
    (fun _ _ h => X.evalRhoAt_eq_of_elemDeform Y a₁ h) (fun _ => rfl)
    (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ => Eq.trans)
    ((CausalPath.homotopic_def q₁ q₂).mp h)
theorem evalRhoAt_eq_of_endpoints (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    (q₁ q₂ : CausalPath K a₂ o₂) : X.evalRhoAt Y a₁ q₁ = X.evalRhoAt Y a₁ q₂ :=
  X.evalRhoAt_eq_of_homotopic Y a₁ (CausalPoset.k7 q₁ q₂)
@[simp] theorem evalRhoAt_loop_eq_one (X Y : CovariantCocycle net) (a₁ : K) {o₂ : K}
    (q : CausalPath K o₂ o₂) : X.evalRhoAt Y a₁ q = 1 := by
  rw [X.evalRhoAt_eq_of_endpoints Y a₁ q (.single (Simplex1.degen o₂)), evalRhoAt_single,
    Y.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen o₂), X.rhoAt_one]
@[simp] theorem evalRhoAt_rev (X Y : CovariantCocycle net) (a₁ : K) {a₂ o₂ : K}
    (q : CausalPath K a₂ o₂) : X.evalRhoAt Y a₁ q.rev = star (X.evalRhoAt Y a₁ q) := by
  have hloop : X.evalRhoAt Y a₁ q.rev * X.evalRhoAt Y a₁ q = 1 := by
    rw [← evalRhoAt_comp]; exact X.evalRhoAt_loop_eq_one Y a₁ _
  rw [← one_mul (star (X.evalRhoAt Y a₁ q)), ← hloop, mul_assoc, X.evalRhoAt_mul_star, mul_one]
theorem transporter_mul_evalRhoAt (X Y : CovariantCocycle net) (a₁ o₁ : K) {a₂ o₂ : K}
    (q : CausalPath K a₂ o₂) :
    X.transporter a₁ o₁ * X.evalRhoAt Y a₁ q = X.evalRhoAt Y o₁ q * X.transporter a₁ o₁ := by
  induction q with
  | single d => exact X.transporter_mul_rhoAt a₁ o₁ d.supp (Y.roberts d)
  | step d q ih =>
    rw [evalRhoAt_step, evalRhoAt_step, ← mul_assoc, X.transporter_mul_rhoAt a₁ o₁ d.supp _,
      mul_assoc, ih, ← mul_assoc]
theorem evalPath_mul_evalRhoAt (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.evalPath p * X.evalRhoAt Y a₁ q = X.evalRhoAt Y o₁ q * X.evalPath p := by
  rw [X.evalPath_eq_transporter p, X.transporter_mul_evalRhoAt Y a₁ o₁ q]

private theorem absurd_single_eq_step {a₂ : K} {b d : Simplex1 K}
    {q : CausalPath K a₂ d.d1}
    (h : (CausalPath.single b).length = (CausalPath.step d q).length) : False := by
  have := q.length_pos
  simp only [CausalPath.length_single, CausalPath.length_step] at h
  omega

/-- Cross-product `(X × Y)_{p, q}` along equal-length simplicial paths `p : a₁ → o₁` and
`q : a₂ → o₂`. -/
noncomputable def crossEqualPath (X Y : CovariantCocycle net) :
    {a₁ o₁ a₂ o₂ : K} → (p : CausalPath K a₁ o₁) → (q : CausalPath K a₂ o₂) →
      p.length = q.length → (H →L[ℂ] H)
  | _, _, _, _, .single b, .single d, _ => X.crossRoberts Y b d
  | _, _, _, _, .step b p, .step d q, h =>
    X.crossRoberts Y b d * crossEqualPath X Y p q (Nat.succ.inj h)
  | _, _, _, _, .single _, .step _ q, h =>
    False.elim (by
      have := q.length_pos; simp only [CausalPath.length_single, CausalPath.length_step] at h
      omega)
  | _, _, _, _, .step _ p, .single _, h =>
    False.elim (by
      have := p.length_pos; simp only [CausalPath.length_single, CausalPath.length_step] at h
      omega)

@[simp] theorem crossEqualPath_single (X Y : CovariantCocycle net) (b d : Simplex1 K) :
    X.crossEqualPath Y (.single b) (.single d) rfl = X.crossRoberts Y b d := rfl
@[simp] theorem crossEqualPath_step (X Y : CovariantCocycle net) {a₁ a₂ : K}
    (b d : Simplex1 K) (p : CausalPath K a₁ b.d1) (q : CausalPath K a₂ d.d1)
    (h : (CausalPath.step b p).length = (CausalPath.step d q).length) :
    X.crossEqualPath Y (.step b p) (.step d q) h =
      X.crossRoberts Y b d * X.crossEqualPath Y p q (Nat.succ.inj h) := rfl

/-- Key decomposition of `crossEqualPath` into `X.evalPath p * X.evalRhoAt Y a₁ q`. -/
theorem crossEqualPath_eq_evalPath_mul_evalRhoAt (X Y : CovariantCocycle net) :
    ∀ {a₁ o₁ a₂ o₂ : K} (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂)
      (h : p.length = q.length),
      X.crossEqualPath Y p q h = X.evalPath p * X.evalRhoAt Y a₁ q
  | _, _, _, _, .single _, .single _, _ => rfl
  | _, _, _, _, .step b p, .step d q, h => by
    rw [crossEqualPath_step, crossEqualPath_eq_evalPath_mul_evalRhoAt X Y p q (Nat.succ.inj h),
      crossRoberts_eq, evalPath_step, evalRhoAt_step, mul_assoc (X.roberts b),
      ← mul_assoc (X.rhoAt b.d1 d.supp _), ← X.evalPath_mul_rhoAt p d.supp (Y.roberts d)]
    simp only [mul_assoc]
  | _, _, _, _, .single _, .step _ q, h =>
    False.elim (absurd_single_eq_step (K := K) (q := q) h)
  | _, _, _, _, .step _ p, .single _, h =>
    False.elim (absurd_single_eq_step (K := K) (q := p) h.symm)

/-- Cross-product `(X × Y)_{p, q}` for arbitrary-length paths `p : a₁ → o₁` and `q : a₂ → o₂`,
defined by padding the shorter path with degenerate simplices on the right. -/
noncomputable def crossPath (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) : H →L[ℂ] H :=
  X.crossEqualPath Y (p.padRight (q.length - p.length))
    (q.padRight (p.length - q.length)) (by simp only [CausalPath.length_padRight]; omega)

theorem crossPath_def (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q = X.crossEqualPath Y (p.padRight (q.length - p.length))
      (q.padRight (p.length - q.length)) (by simp only [CausalPath.length_padRight]; omega) := rfl

/-- Fundamental decomposition `(X × Y)_{p, q} = X_p · evalRhoAt(X, Y, a₁, q)`. -/
theorem crossPath_eq_evalPath_mul_evalRhoAt (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q = X.evalPath p * X.evalRhoAt Y a₁ q := by
  rw [crossPath_def, crossEqualPath_eq_evalPath_mul_evalRhoAt,
    X.evalPath_eq_of_homotopic (CausalPath.Homotopic.padRight_homotopic _ p),
    X.evalRhoAt_eq_of_homotopic Y a₁ (CausalPath.Homotopic.padRight_homotopic _ q)]

theorem crossPath_eq_crossEqualPath (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) (h : p.length = q.length) :
    X.crossPath Y p q = X.crossEqualPath Y p q h := by
  rw [crossPath_eq_evalPath_mul_evalRhoAt, crossEqualPath_eq_evalPath_mul_evalRhoAt]
@[simp] theorem crossPath_single (X Y : CovariantCocycle net) (b d : Simplex1 K) :
    X.crossPath Y (.single b) (.single d) = X.crossRoberts Y b d :=
  X.crossPath_eq_crossEqualPath Y (.single b) (.single d) rfl
@[simp] theorem crossPath_mem_unitary (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q ∈ unitary (H →L[ℂ] H) := by
  rw [crossPath_eq_evalPath_mul_evalRhoAt]
  exact mul_mem (X.evalPath_mem_unitary p) (X.evalRhoAt_mem_unitary Y a₁ q)
theorem star_crossPath_mul (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    star (X.crossPath Y p q) * X.crossPath Y p q = 1 :=
  Unitary.coe_star_mul_self ⟨_, X.crossPath_mem_unitary Y p q⟩
theorem crossPath_mul_star (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q * star (X.crossPath Y p q) = 1 :=
  Unitary.coe_mul_star_self ⟨_, X.crossPath_mem_unitary Y p q⟩
theorem crossPath_mem_globalCStar (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q ∈ net.globalCStar := by
  rw [crossPath_eq_evalPath_mul_evalRhoAt]
  exact mul_mem (X.evalPath_mem_globalCStar p) (X.evalRhoAt_mem_globalCStar Y a₁ q)
theorem crossPath_mem_globalVN (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q ∈ net.globalVN :=
  net.mem_globalVN_of_mem_globalCStar (X.crossPath_mem_globalCStar Y p q)

/-- **Lemma (`sim:1`)**: `(X × Y)_{p, q}` is invariant under path homotopy. -/
theorem crossPath_eq_of_homotopic (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    {p p' : CausalPath K a₁ o₁} {q q' : CausalPath K a₂ o₂}
    (hp : CausalPath.Homotopic p p') (hq : CausalPath.Homotopic q q') :
    X.crossPath Y p q = X.crossPath Y p' q' := by
  rw [crossPath_eq_evalPath_mul_evalRhoAt, crossPath_eq_evalPath_mul_evalRhoAt,
    X.evalPath_eq_of_homotopic hp, X.evalRhoAt_eq_of_homotopic Y a₁ hq]

/-- Endpoint invariance of `(X × Y)_{p, q}` from simple connectedness (**K7**). -/
theorem crossPath_eq_of_endpoints (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p p' : CausalPath K a₁ o₁) (q q' : CausalPath K a₂ o₂) :
    X.crossPath Y p q = X.crossPath Y p' q' :=
  X.crossPath_eq_of_homotopic Y (CausalPoset.k7 p p') (CausalPoset.k7 q q')

theorem crossEqualPath_eq_of_homotopic (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    {p p' : CausalPath K a₁ o₁} {q q' : CausalPath K a₂ o₂}
    (hp : CausalPath.Homotopic p p') (hq : CausalPath.Homotopic q q')
    (h : p.length = q.length) (h' : p'.length = q'.length) :
    X.crossEqualPath Y p q h = X.crossEqualPath Y p' q' h' := by
  rw [← X.crossPath_eq_crossEqualPath Y p q h, ← X.crossPath_eq_crossEqualPath Y p' q' h',
    X.crossPath_eq_of_homotopic Y hp hq]

@[simp] theorem crossPath_comp (X Y : CovariantCocycle net) {a₁ m₁ o₁ a₂ m₂ o₂ : K}
    (p₂ : CausalPath K m₁ o₁) (p₁ : CausalPath K a₁ m₁)
    (q₂ : CausalPath K m₂ o₂) (q₁ : CausalPath K a₂ m₂) :
    X.crossPath Y (p₂.comp p₁) (q₂.comp q₁) = X.crossPath Y p₂ q₂ * X.crossPath Y p₁ q₁ := by
  simp only [crossPath_eq_evalPath_mul_evalRhoAt, evalPath_comp, evalRhoAt_comp, mul_assoc]
  rw [← mul_assoc (X.evalPath p₁), X.evalPath_mul_evalRhoAt Y p₁ q₂, mul_assoc]
theorem crossPath_self (X Y : CovariantCocycle net) {a o : K} (p : CausalPath K a o) :
    X.crossPath Y p p = (X.tensor Y).evalPath p := by
  induction p with
  | single b => rw [crossPath_single, crossRoberts_self, evalPath_single]
  | step b p ih =>
    rw [← CausalPath.comp_single, X.crossPath_comp Y (.single b) p (.single b) p,
      crossPath_single, crossRoberts_self, ih, evalPath_comp, evalPath_single]
@[simp] theorem crossPath_degen_left (X Y : CovariantCocycle net) {a₁ a₂ o₂ : K}
    (p : CausalPath K a₁ a₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q = X.evalRhoAt Y a₁ q := by
  rw [crossPath_eq_evalPath_mul_evalRhoAt, X.evalPath_loop_eq_one p, one_mul]
@[simp] theorem crossPath_degen_right (X Y : CovariantCocycle net) {a₁ o₁ a₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ a₂) :
    X.crossPath Y p q = X.evalPath p := by
  rw [crossPath_eq_evalPath_mul_evalRhoAt, X.evalRhoAt_loop_eq_one Y a₁ q, mul_one]
@[simp] theorem crossPath_rev (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p.rev q.rev = star (X.crossPath Y p q) := by
  have hloop : X.crossPath Y p.rev q.rev * X.crossPath Y p q = 1 := by
    rw [← X.crossPath_comp Y p.rev p q.rev q, X.crossPath_degen_left]
    exact X.evalRhoAt_loop_eq_one Y a₁ _
  rw [← one_mul (star (X.crossPath Y p q)), ← hloop, mul_assoc, X.crossPath_mul_star, mul_one]

theorem crossEqualPath_eq_swap_of_disjointPaths (X Y : CovariantCocycle net)
    {a₁ o₁ a₂ o₂ : K} {p : CausalPath K a₁ o₁} {q : CausalPath K a₂ o₂}
    (hpq : DisjointPaths CausalPoset.perp p q) :
    X.crossEqualPath Y p q hpq.length_eq = Y.crossEqualPath X q p hpq.length_eq.symm := by
  induction hpq with
  | single h => exact X.crossRoberts_eq_swap_of_perp Y h
  | step h _ ih =>
    rw [crossEqualPath_step, crossEqualPath_step, X.crossRoberts_eq_swap_of_perp Y h, ih]

/-- **Lemma (`sim:2`)**: if `∂₁ p ⊥ ∂₁ q` and `∂₀ p ⊥ ∂₀ q`, then
`(X × Y)_{p, q} = (Y × X)_{q, p}`. -/
theorem crossPath_eq_swap_of_perp_endpoints (X Y : CovariantCocycle net) {a₁ o₁ a₂ o₂ : K}
    (ha : CausalPoset.perp a₁ a₂) (ho : CausalPoset.perp o₁ o₂)
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    X.crossPath Y p q = Y.crossPath X q p := by
  obtain ⟨p', q', hpq'⟩ := CausalPoset.exists_disjoint_paths_of_perp_endpoints ha ho
  rw [X.crossPath_eq_of_endpoints Y p p' q q',
    X.crossPath_eq_crossEqualPath Y p' q' hpq'.length_eq,
    X.crossEqualPath_eq_swap_of_disjointPaths Y hpq',
    ← Y.crossPath_eq_crossEqualPath X q' p' hpq'.length_eq.symm,
    Y.crossPath_eq_of_endpoints X q' q p' p]

theorem op_eq_vertexOp_mul_roberts (X : CovariantCocycle net) (g : P) (b : Simplex1 K) :
    X.op g b = X.vertexOp b.d0 g * X.roberts b := by
  have h := X.cocycle_eq (Simplex2.mkDegenLeft b) g 1
  simpa only [mul_one, one_smul, ObservableNet.autInv_one, ← vertexOp_def, ← roberts_def] using h

/-- **Lemma (`sim:3`)**: covariance identity for `X × Y` when `∂₀ b = ∂₁ b₁` and
`∂₀ b̃ = ∂₁ b₂`. -/
theorem crossOp_covariant (X Y : CovariantCocycle net) (g : P)
    {b btilde b₁ b₂ : Simplex1 K} (hb₁ : b.d0 = b₁.d1) (hb₂ : btilde.d0 = b₂.d1) :
    net.autInv g (X.crossRoberts Y (g • b₁) (g • b₂)) * X.crossOp Y g b btilde =
      X.crossOp Y g b₁ b₂ * X.crossRoberts Y b btilde := by
  have hautY : net.autInv g (Y.roberts (g • b₂)) =
      Y.op g b₂ * star (Y.vertexOp b₂.d1 g) := by
    have h := congrArg (fun z => z * star (Y.vertexOp b₂.d1 g))
      (Y.op_eq_autInv_roberts_mul_vertexOp g b₂)
    simpa only [mul_assoc, Y.vertexOp_mul_star, mul_one] using h.symm
  have hshift1 := X.op_mul_rhoAt_autInv g b (a := b₂.supp)
    (by simpa only [Simplex1.smul_supp] using Y.roberts_mem_alg (g • b₂))
  rw [hb₁] at hshift1
  have hshift2 : X.roberts b * X.rhoAt b.d1 b₂.supp (Y.op g b₂) =
      X.rhoAt b₁.d1 b₂.supp (Y.op g b₂) * X.roberts b := by
    rw [← hb₁, ← X.transporter_single b, X.transporter_mul_rhoAt b.d1 b.d0 b₂.supp (Y.op g b₂)]
  have hX1 : net.autInv g (X.roberts (g • b₁)) * X.op g b = X.op g b₁ * X.roberts b := by
    rw [X.op_eq_vertexOp_mul_roberts g b, hb₁, ← mul_assoc,
      ← X.op_eq_autInv_roberts_mul_vertexOp g b₁]
  have hY1 : X.rhoAt b.d1 b₂.supp (net.autInv g (Y.roberts (g • b₂))) *
      X.rhoAt b.d1 btilde.supp (Y.op g btilde) =
        X.rhoAt b.d1 b₂.supp (Y.op g b₂) * X.rhoAt b.d1 btilde.supp (Y.roberts btilde) := by
    rw [hautY, Y.op_eq_vertexOp_mul_roberts g btilde, X.rhoAt_mul, X.rhoAt_mul,
      X.rhoAt_eq_of_le b₂.d1_le (star_mem (Y.vertexOp_mem_alg b₂.d1 g)),
      X.rhoAt_eq_of_le btilde.d0_le (Y.vertexOp_mem_alg btilde.d0 g), hb₂,
      mul_assoc (X.rhoAt b.d1 b₂.supp _), ← mul_assoc (X.rhoAt b.d1 b₂.d1 _),
      ← X.rhoAt_mul, Y.star_vertexOp_mul, X.rhoAt_one, one_mul]
  calc net.autInv g (X.crossRoberts Y (g • b₁) (g • b₂)) * X.crossOp Y g b btilde
      = net.autInv g (X.roberts (g • b₁)) *
          (net.autInv g (X.rhoAt (g • b₁.d1) (g • b₂.supp) (Y.roberts (g • b₂))) * X.op g b) *
            X.rhoAt b.d1 btilde.supp (Y.op g btilde) := by
          rw [crossRoberts_eq, Simplex1.smul_d1, Simplex1.smul_supp, ObservableNet.autInv_mul_op,
            crossOp_def]; simp only [mul_assoc]
    _ = (net.autInv g (X.roberts (g • b₁)) * X.op g b) *
          (X.rhoAt b.d1 b₂.supp (net.autInv g (Y.roberts (g • b₂))) *
            X.rhoAt b.d1 btilde.supp (Y.op g btilde)) := by rw [← hshift1]; simp only [mul_assoc]
    _ = X.op g b₁ * (X.roberts b * X.rhoAt b.d1 b₂.supp (Y.op g b₂)) *
          X.rhoAt b.d1 btilde.supp (Y.roberts btilde) := by rw [hX1, hY1]; simp only [mul_assoc]
    _ = _ := by rw [hshift2, crossOp_def, crossRoberts_eq]; simp only [mul_assoc]

/-- Adjoint covariance identity (`eq. sim:3a`) for `X × Y`. -/
theorem crossOp_covariant_adj (X Y : CovariantCocycle net) (g : P)
    {b btilde b₁ b₂ : Simplex1 K} (hb₁ : b.d0 = b₁.d1) (hb₂ : btilde.d0 = b₂.d1) :
    X.crossOp Y g b btilde * star (X.crossRoberts Y b btilde) =
      net.autInv g (star (X.crossRoberts Y (g • b₁) (g • b₂))) * X.crossOp Y g b₁ b₂ := by
  rw [ObservableNet.autInv_star]
  exact unitary_swap_mul
    (by rw [← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op,
            X.star_crossRoberts_mul, ObservableNet.autInv_one_op])
    (X.crossRoberts_mul_star Y b btilde) (X.crossOp_covariant Y g hb₁ hb₂)

private theorem crossOp_degen_step_left (X Y : CovariantCocycle net) (g : P)
    (b₁ : Simplex1 K) (o : K) :
    net.autInv g (X.roberts (g • b₁)) *
        X.crossOp Y g (Simplex1.degen b₁.d1) (Simplex1.degen o) =
      X.crossOp Y g (Simplex1.degen b₁.d0) (Simplex1.degen o) * X.roberts b₁ := by
  have h1 := X.crossOp_covariant Y g (b := Simplex1.degen b₁.d1) (btilde := Simplex1.degen o)
    (b₁ := b₁) (b₂ := Simplex1.degen o) rfl rfl
  have h2 := X.crossOp_covariant Y g (b := b₁) (btilde := Simplex1.degen o)
    (b₁ := Simplex1.degen b₁.d0) (b₂ := Simplex1.degen o) rfl rfl
  simp only [Simplex1.smul_degen, X.crossRoberts_degen_right Y (Simplex1.isDegenerate_degen _),
    X.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen _),
    ObservableNet.autInv_one_op, one_mul, mul_one] at h1 h2
  exact h1.trans h2

private theorem crossOp_degen_step_right (X Y : CovariantCocycle net) (g : P)
    (o : K) (b₂ : Simplex1 K) :
    net.autInv g (X.rhoAt (g • o) (g • b₂.supp) (Y.roberts (g • b₂))) *
        X.crossOp Y g (Simplex1.degen o) (Simplex1.degen b₂.d1) =
      X.crossOp Y g (Simplex1.degen o) (Simplex1.degen b₂.d0) *
        X.rhoAt o b₂.supp (Y.roberts b₂) := by
  have h1 := X.crossOp_covariant Y g (b := Simplex1.degen o) (btilde := Simplex1.degen b₂.d1)
    (b₁ := Simplex1.degen o) (b₂ := b₂) rfl rfl
  have h2 := X.crossOp_covariant Y g (b := Simplex1.degen o) (btilde := b₂)
    (b₁ := Simplex1.degen o) (b₂ := Simplex1.degen b₂.d0) rfl rfl
  simp only [Simplex1.smul_degen, X.crossRoberts_degen_left Y (Simplex1.isDegenerate_degen _),
    Y.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen _), X.rhoAt_one,
    Simplex1.smul_supp, ObservableNet.autInv_one_op, one_mul, mul_one] at h1 h2
  exact h1.trans h2

private theorem crossOp_covariant_left (X Y : CovariantCocycle net) (g : P) :
    ∀ {a₁ c₁ : K} (p : CausalPath K a₁ c₁) (b btilde : Simplex1 K) (hb : b.d0 = a₁),
      net.autInv g (X.crossPath Y (p.smul g) (.single (Simplex1.degen (g • btilde.d0)))) *
        X.crossOp Y g b btilde =
        X.crossOp Y g (Simplex1.degen c₁) (Simplex1.degen btilde.d0) *
          X.crossPath Y (p.comp ((CausalPath.single b).cast rfl hb)) (.single btilde)
  | _, _, .single b₁, b, btilde, hb => by
    have h1 := X.crossOp_covariant Y g (b := b) (btilde := btilde) (b₁ := b₁)
      (b₂ := Simplex1.degen btilde.d0) hb rfl
    have h2 := X.crossOp_covariant Y g (b := b₁) (btilde := Simplex1.degen btilde.d0)
      (b₁ := Simplex1.degen b₁.d0) (b₂ := Simplex1.degen btilde.d0) rfl rfl
    simp only [Simplex1.smul_degen, X.crossRoberts_degen_right Y (Simplex1.isDegenerate_degen _),
      X.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen _),
      ObservableNet.autInv_one_op, one_mul] at h1 h2
    rw [CausalPath.smul_single, X.crossPath_degen_right, evalPath_single, h1, h2, mul_assoc,
      CausalPath.comp_single, crossPath_eq_evalPath_mul_evalRhoAt, evalPath_step, evalPath_cast,
      evalPath_single, evalRhoAt_single, crossRoberts_eq, mul_assoc]
  | _, _, .step b₁ p', b, btilde, hb => by
    rw [CausalPath.smul_step, X.crossPath_degen_right, X.evalPath_step,
      ← X.crossPath_degen_right Y (p'.smul g) (.single (Simplex1.degen (g • btilde.d0))),
      ObservableNet.autInv_mul_op, mul_assoc, crossOp_covariant_left X Y g p' b btilde hb,
      ← mul_assoc, X.crossOp_degen_step_left Y g b₁ btilde.d0, mul_assoc, CausalPath.comp_step,
      crossPath_eq_evalPath_mul_evalRhoAt, crossPath_eq_evalPath_mul_evalRhoAt,
      evalPath_step, mul_assoc]

private theorem crossOp_covariant_right (X Y : CovariantCocycle net) (g : P) :
    ∀ {a₂ c₂ : K} (q : CausalPath K a₂ c₂) (b btilde : Simplex1 K) (hbt : btilde.d0 = a₂),
      net.autInv g (X.crossPath Y (.single (Simplex1.degen (g • b.d0))) (q.smul g)) *
        X.crossOp Y g b btilde =
        X.crossOp Y g (Simplex1.degen b.d0) (Simplex1.degen c₂) *
          X.crossPath Y (.single b) (q.comp ((CausalPath.single btilde).cast rfl hbt))
  | _, _, .single b₂, b, btilde, hbt => by
    have h1 := X.crossOp_covariant Y g (b := b) (btilde := btilde)
      (b₁ := Simplex1.degen b.d0) (b₂ := b₂) rfl hbt
    have h2 := X.crossOp_covariant Y g (b := Simplex1.degen b.d0) (btilde := b₂)
      (b₁ := Simplex1.degen b.d0) (b₂ := Simplex1.degen b₂.d0) rfl rfl
    simp only [Simplex1.smul_degen, X.crossRoberts_degen_left Y (Simplex1.isDegenerate_degen _),
      Y.roberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen _), X.rhoAt_one,
      Simplex1.smul_supp, ObservableNet.autInv_one_op, one_mul] at h1 h2
    rw [CausalPath.smul_single, X.crossPath_degen_left, evalRhoAt_single, Simplex1.smul_supp,
      h1, h2, mul_assoc, crossRoberts_eq, ← mul_assoc _ (X.roberts b),
      ← evalPath_single X b, ← X.evalPath_mul_rhoAt (.single b) b₂.supp (Y.roberts b₂),
      CausalPath.comp_single, crossPath_eq_evalPath_mul_evalRhoAt, evalRhoAt_step,
      evalRhoAt_cast, evalRhoAt_single, mul_assoc]
  | _, _, .step b₂ q', b, btilde, hbt => by
    rw [CausalPath.smul_step, X.crossPath_degen_left, evalRhoAt_step, Simplex1.smul_supp,
      ← X.crossPath_degen_left Y (.single (Simplex1.degen (g • b.d0))) (q'.smul g),
      ObservableNet.autInv_mul_op, mul_assoc, crossOp_covariant_right X Y g q' b btilde hbt,
      ← mul_assoc, X.crossOp_degen_step_right Y g b.d0 b₂, mul_assoc,
      crossPath_eq_evalPath_mul_evalRhoAt, ← mul_assoc (X.rhoAt b.d0 b₂.supp _),
      ← X.evalPath_mul_rhoAt (.single b) b₂.supp (Y.roberts b₂), mul_assoc,
      CausalPath.comp_step, crossPath_eq_evalPath_mul_evalRhoAt, evalRhoAt_step]

/-- Path form of **Lemma (`sim:3`)** for arbitrary paths `p : ∂₀ b → c₁` and
`q : ∂₀ b̃ → c₂`. -/
theorem crossOp_covariant_path (X Y : CovariantCocycle net) (g : P) (b btilde : Simplex1 K)
    {c₁ c₂ : K} (p : CausalPath K b.d0 c₁) (q : CausalPath K btilde.d0 c₂) :
    net.autInv g (X.crossPath Y (p.smul g) (q.smul g)) * X.crossOp Y g b btilde =
      X.crossOp Y g (Simplex1.degen c₁) (Simplex1.degen c₂) *
        X.crossPath Y (p.comp (.single b)) (q.comp (.single btilde)) := by
  have hsplit : X.crossPath Y (p.smul g) (q.smul g) =
      X.crossPath Y (.single (Simplex1.degen (g • c₁))) (q.smul g) *
        X.crossPath Y (p.smul g) (.single (Simplex1.degen (g • btilde.d0))) := by
    rw [← X.crossPath_comp]; exact X.crossPath_eq_of_endpoints Y _ _ _ _
  have hjoin : X.crossPath Y (.single (Simplex1.degen c₁))
      (q.comp ((CausalPath.single (Simplex1.degen btilde.d0)).cast rfl rfl)) *
        X.crossPath Y (p.comp ((CausalPath.single b).cast rfl rfl)) (.single btilde) =
      X.crossPath Y (p.comp (.single b)) (q.comp (.single btilde)) := by
    rw [← X.crossPath_comp]; exact X.crossPath_eq_of_endpoints Y _ _ _ _
  rw [hsplit, ObservableNet.autInv_mul_op, mul_assoc, X.crossOp_covariant_left Y g p b btilde rfl,
    ← mul_assoc, X.crossOp_covariant_right Y g q (Simplex1.degen c₁) (Simplex1.degen btilde.d0) rfl,
    mul_assoc, hjoin]

/-- Adjoint path form of **Lemma (`sim:3`)** (`eq. sim:3a` for paths). -/
theorem crossOp_covariant_path_adj (X Y : CovariantCocycle net) (g : P) (b btilde : Simplex1 K)
    {c₁ c₂ : K} (p : CausalPath K b.d0 c₁) (q : CausalPath K btilde.d0 c₂) :
    net.autInv g (star (X.crossPath Y (p.smul g) (q.smul g))) *
        X.crossOp Y g (Simplex1.degen c₁) (Simplex1.degen c₂) =
      X.crossOp Y g b btilde *
        star (X.crossPath Y (p.comp (.single b)) (q.comp (.single btilde))) := by
  rw [ObservableNet.autInv_star]
  exact (unitary_swap_mul
    (by rw [← ObservableNet.autInv_star, ← ObservableNet.autInv_mul_op,
            X.star_crossPath_mul, ObservableNet.autInv_one_op])
    (X.crossPath_mul_star Y (p.comp (.single b)) (q.comp (.single btilde)))
    (X.crossOp_covariant_path Y g b btilde p q)).symm

end CrossProduct
end CovariantCocycle

/-! ### Permutation symmetry `ε(X, Y)` (`Prop. sim:5`) -/

section Braiding
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Component `ε(X, Y)_a := (Y × X)^*_{q, p} (X × Y)_{p, q}` (`eq. sim:4`) of the permutation
symmetry at `a ∈ K`, evaluated on the canonical path pair `p = σ₀(a)` (`a → a`) and
`q : a → a~` (`a ⊥ a~`). -/
noncomputable def braidOp (X Y : CovariantCocycle net) (a : K) : H →L[ℂ] H :=
  let p : CausalPath K a a := CausalPath.single (Simplex1.degen a)
  let q : CausalPath K a (perpWitness a) := (CausalPoset.k6_total a (perpWitness a)).some
  star (Y.crossPath X q p) * X.crossPath Y p q

theorem braidOp_def (X Y : CovariantCocycle net) (a : K) :
    braidOp X Y a = star (Y.crossPath X (CausalPoset.k6_total a (perpWitness a)).some
      (CausalPath.single (Simplex1.degen a))) *
        X.crossPath Y (CausalPath.single (Simplex1.degen a))
          (CausalPoset.k6_total a (perpWitness a)).some := rfl

/-- Path independence of `ε(X, Y)_a`: any pair `p : a → c₁`, `q : a → c₂` with `c₁ ⊥ c₂`
computes `braidOp X Y a`. -/
theorem braidOp_eq_of_perp (X Y : CovariantCocycle net) {a c₁ c₂ : K}
    (hc : CausalPoset.perp c₁ c₂) (p : CausalPath K a c₁) (q : CausalPath K a c₂) :
    braidOp X Y a = star (Y.crossPath X q p) * X.crossPath Y p q := by
  let p₀ : CausalPath K a a := CausalPath.single (Simplex1.degen a)
  let q₀ : CausalPath K a (perpWitness a) := (CausalPoset.k6_total a (perpWitness a)).some
  have hXY : X.crossPath Y p₀ q₀ =
      X.crossPath Y (p₀.comp p.rev) (q₀.comp q.rev) * X.crossPath Y p q := by
    rw [← X.crossPath_comp, X.crossPath_eq_of_endpoints Y p₀ _ q₀ _]
  have hYX : Y.crossPath X q₀ p₀ =
      Y.crossPath X (q₀.comp q.rev) (p₀.comp p.rev) * Y.crossPath X q p := by
    rw [← Y.crossPath_comp, Y.crossPath_eq_of_endpoints X q₀ _ p₀ _]
  rw [braidOp_def, hYX, hXY,
    X.crossPath_eq_swap_of_perp_endpoints Y hc (perpWitness_perp a)
      (p₀.comp p.rev) (q₀.comp q.rev),
    star_mul, mul_assoc (star (Y.crossPath X q p)),
    ← mul_assoc (star (Y.crossPath X (q₀.comp q.rev) (p₀.comp p.rev))),
    Y.star_crossPath_mul, one_mul]

@[simp] theorem braidOp_mem_unitary (X Y : CovariantCocycle net) (a : K) :
    braidOp X Y a ∈ unitary (H →L[ℂ] H) :=
  mul_mem (Unitary.star_mem (CovariantCocycle.crossPath_mem_unitary _ _ _ _))
    (CovariantCocycle.crossPath_mem_unitary _ _ _ _)
theorem star_braidOp_mul (X Y : CovariantCocycle net) (a : K) :
    star (braidOp X Y a) * braidOp X Y a = 1 :=
  Unitary.coe_star_mul_self ⟨_, braidOp_mem_unitary X Y a⟩
theorem braidOp_mul_star (X Y : CovariantCocycle net) (a : K) :
    braidOp X Y a * star (braidOp X Y a) = 1 :=
  Unitary.coe_mul_star_self ⟨_, braidOp_mem_unitary X Y a⟩
theorem braidOp_mem_globalVN (X Y : CovariantCocycle net) (a : K) :
    braidOp X Y a ∈ net.globalVN :=
  mul_mem (star_mem (CovariantCocycle.crossPath_mem_globalVN _ _ _ _))
    (CovariantCocycle.crossPath_mem_globalVN _ _ _ _)

private theorem commute_rhoAt_of_perp {X : CovariantCocycle net} {a s d : K}
    (had : CausalPoset.perp a d) (hsd : CausalPoset.perp s d)
    {B A : H →L[ℂ] H} (hB : B ∈ net.alg s) (hA : A ∈ net.alg d) :
    X.rhoAt a s B * A = A * X.rhoAt a s B := by
  obtain ⟨u, hus, hud⟩ := (CausalPoset.k4 s d).1 hsd
  rw [X.rhoAt_eq_of_perp hus hB, ← X.rhoAt_eq_self_of_perp (CausalPoset.perp_symm had) hA,
    X.rhoAt_eq_of_perp hud hA]
  calc (X.transporter u a * B * star (X.transporter u a)) *
        (X.transporter u a * A * star (X.transporter u a))
      = X.transporter u a * (B * (star (X.transporter u a) * X.transporter u a) * A) *
          star (X.transporter u a) := by simp only [mul_assoc]
    _ = X.transporter u a * (A * (star (X.transporter u a) * X.transporter u a) * B) *
          star (X.transporter u a) := by
        simp only [X.star_transporter_mul, mul_one, net.causality_comm hsd hB hA]
    _ = _ := by simp only [mul_assoc]

private theorem commute_evalRhoAt_of_inSet_perp {X Y : CovariantCocycle net} {a d a₂ o₂ : K}
    (had : CausalPoset.perp a d) {q : CausalPath K a₂ o₂}
    (hq : q.InSet { x | CausalPoset.perp x d }) {A : H →L[ℂ] H} (hA : A ∈ net.alg d) :
    X.evalRhoAt Y a q * A = A * X.evalRhoAt Y a q := by
  induction q with
  | single b => exact commute_rhoAt_of_perp had hq (Y.roberts_mem_alg b) hA
  | step b _ ih =>
    rw [CovariantCocycle.evalRhoAt_step, mul_assoc, ih hq.2, ← mul_assoc,
      commute_rhoAt_of_perp had hq.1 (Y.roberts_mem_alg b) hA, mul_assoc]

private theorem commute_star_of_unitary {W A : H →L[ℂ] H}
    (hW1 : star W * W = 1) (hW2 : W * star W = 1) (hWA : W * A = A * W) :
    star W * A = A * star W := by
  calc star W * A = star W * (A * (W * star W)) := by rw [hW2, mul_one]
    _ = (star W * W) * A * star W := by rw [← mul_assoc A W, ← hWA]; simp only [mul_assoc]
    _ = A * star W := by rw [hW1, one_mul]

/-- Local algebra membership `ε(X, Y)_a ∈ 𝒜(a)`, proved via **K4**, **K6 (complement)**, and
relative Haag duality. -/
theorem braidOp_mem_alg (X Y : CovariantCocycle net) (a : K) :
    braidOp X Y a ∈ net.alg a := by
  refine net.mem_alg_of_commute_perp (braidOp_mem_globalVN X Y a) fun d hd A hA => ?_
  have had : CausalPoset.perp a d := CausalPoset.perp_symm hd
  obtain ⟨c₂, hc₂a, hc₂d⟩ := (CausalPoset.k4 a d).1 had
  let p : CausalPath K a a := CausalPath.single (Simplex1.degen a)
  obtain ⟨q, hq⟩ := CausalPoset.k6_complement d a c₂ had hc₂d
  have hXY : X.crossPath Y p q * A = A * X.crossPath Y p q := by
    rw [X.crossPath_degen_left]; exact commute_evalRhoAt_of_inSet_perp had hq hA
  have hYXs : star (Y.crossPath X q p) * A = A * star (Y.crossPath X q p) :=
    commute_star_of_unitary (Y.star_crossPath_mul X q p) (Y.crossPath_mul_star X q p)
      (by rw [Y.crossPath_degen_right]; exact Y.commute_of_inSet_perp hq hA)
  rw [braidOp_eq_of_perp X Y (CausalPoset.perp_symm hc₂a) p q, mul_assoc, hXY, ← mul_assoc,
    hYXs, mul_assoc]

/-- **Proposition (`sim:5`)**: the operators `ε(X, Y)_a` define a unitary intertwiner
`ε(X, Y) ∈ (X ⊗ Y, Y ⊗ X)`. -/
noncomputable def braiding (X Y : CovariantCocycle net) :
    Intertwiner (X.tensor Y) (Y.tensor X) where
  app := braidOp X Y
  mem_alg := braidOp_mem_alg X Y
  intertwine g b := by
    have hc : CausalPoset.perp b.d0 (perpWitness b.d0) := perpWitness_perp b.d0
    let p : CausalPath K b.d0 b.d0 := CausalPath.single (Simplex1.degen b.d0)
    let q : CausalPath K b.d0 (perpWitness b.d0) :=
      (CausalPoset.k6_total b.d0 (perpWitness b.d0)).some
    change net.autInv g (braidOp X Y (g • b.d0)) * X.crossOp Y g b b =
      Y.crossOp X g b b * braidOp X Y b.d1
    rw [braidOp_eq_of_perp X Y (CausalSymmetry.smul_perp g hc) (p.smul g) (q.smul g),
      braidOp_eq_of_perp X Y hc (p.comp (.single b)) (q.comp (.single b)),
      ObservableNet.autInv_mul_op, mul_assoc, X.crossOp_covariant_path Y g b b p q,
      ← mul_assoc, X.crossOp_eq_swap_of_perp Y g hc, Y.crossOp_covariant_path_adj X g b b q p,
      mul_assoc]

@[simp] theorem braiding_app (X Y : CovariantCocycle net) (a : K) :
    (braiding X Y).app a = braidOp X Y a := rfl
theorem braiding_star (X Y : CovariantCocycle net) :
    (braiding X Y).star = braiding Y X := by
  refine Intertwiner.ext (funext fun a => ?_)
  let p : CausalPath K a a := CausalPath.single (Simplex1.degen a)
  let q : CausalPath K a (perpWitness a) := (CausalPoset.k6_total a (perpWitness a)).some
  rw [Intertwiner.star_app, braiding_app, braiding_app,
    braidOp_eq_of_perp X Y (perpWitness_perp a) p q,
    braidOp_eq_of_perp Y X (perp_perpWitness a) q p, star_mul, star_star]
@[simp] theorem braidOp_star (X Y : CovariantCocycle net) (a : K) :
    star (braidOp X Y a) = braidOp Y X a := by
  rw [← braiding_app X Y, ← Intertwiner.star_app, braiding_star, braiding_app]
theorem braiding_star_comp (X Y : CovariantCocycle net) :
    (braiding X Y).star.comp (braiding X Y) = Intertwiner.id (X.tensor Y) :=
  Intertwiner.ext (funext fun a => by
    rw [Intertwiner.comp_app, Intertwiner.star_app, braiding_app, star_braidOp_mul,
      Intertwiner.id_app])
theorem braiding_comp_star (X Y : CovariantCocycle net) :
    (braiding X Y).comp (braiding X Y).star = Intertwiner.id (Y.tensor X) :=
  Intertwiner.ext (funext fun a => by
    rw [Intertwiner.comp_app, Intertwiner.star_app, braiding_app, braidOp_mul_star,
      Intertwiner.id_app])
theorem braiding_isUnitary (X Y : CovariantCocycle net) :
    (covariantCocycleCStarCategory net).IsUnitary (braiding X Y) :=
  (isUnitary_intertwiner_iff (braiding X Y)).mpr
    ⟨braiding_star_comp X Y, braiding_comp_star X Y⟩
theorem braiding_symmetry (X Y : CovariantCocycle net) :
    (braiding Y X).comp (braiding X Y) = Intertwiner.id (X.tensor Y) := by
  rw [← braiding_star X Y]; exact braiding_star_comp X Y

/-- The permutation symmetry `ε(X, Y)` bundled as a categorical isomorphism
`X ⊗ Y ≅ Y ⊗ X` in `Z^1_c(\mathcal{A}_K)`. -/
noncomputable def braidingIso (X Y : CovariantCocycle net) : X.tensor Y ≅ Y.tensor X where
  hom := braiding X Y
  inv := braiding Y X
  hom_inv_id := braiding_symmetry X Y
  inv_hom_id := braiding_symmetry Y X

@[simp] theorem braidingIso_hom (X Y : CovariantCocycle net) :
    (braidingIso X Y).hom = braiding X Y := rfl
@[simp] theorem braidingIso_inv (X Y : CovariantCocycle net) :
    (braidingIso X Y).inv = braiding Y X := rfl

private theorem intertwine_evalRhoAt {X Y Z : CovariantCocycle net}
    (t : Intertwiner X Y) (a₁ : K) :
    ∀ {a₂ o₂ : K} (q : CausalPath K a₂ o₂),
      t.app a₁ * X.evalRhoAt Z a₁ q = Y.evalRhoAt Z a₁ q * t.app a₁
  | _, _, .single d => t.app_mul_rhoAt a₁ (Z.roberts_mem_alg d)
  | _, _, .step d q => by
    rw [CovariantCocycle.evalRhoAt_step, CovariantCocycle.evalRhoAt_step, ← mul_assoc,
      t.app_mul_rhoAt a₁ (Z.roberts_mem_alg d), mul_assoc, intertwine_evalRhoAt t a₁ q,
      ← mul_assoc]

private theorem rhoAt_app_mul_evalRhoAt {Y Z L : CovariantCocycle net}
    (s : Intertwiner Z L) (a₁ : K) :
    ∀ {a₂ o₂ : K} (q : CausalPath K a₂ o₂),
      Y.rhoAt a₁ o₂ (s.app o₂) * Y.evalRhoAt Z a₁ q =
        Y.evalRhoAt L a₁ q * Y.rhoAt a₁ a₂ (s.app a₂)
  | _, _, .single d => by
    rw [CovariantCocycle.evalRhoAt_single, CovariantCocycle.evalRhoAt_single,
      ← Y.rhoAt_eq_of_le (o := a₁) d.d0_le (s.mem_alg d.d0), ← Y.rhoAt_mul,
      s.intertwine_roberts d, Y.rhoAt_mul,
      Y.rhoAt_eq_of_le (o := a₁) d.d1_le (s.mem_alg d.d1)]
  | _, _, .step d q => by
    rw [CovariantCocycle.evalRhoAt_step, CovariantCocycle.evalRhoAt_step, ← mul_assoc,
      ← Y.rhoAt_eq_of_le (o := a₁) d.d0_le (s.mem_alg d.d0), ← Y.rhoAt_mul,
      s.intertwine_roberts d, Y.rhoAt_mul,
      Y.rhoAt_eq_of_le (o := a₁) d.d1_le (s.mem_alg d.d1), mul_assoc,
      rhoAt_app_mul_evalRhoAt s a₁ q, ← mul_assoc]

/-- Intertwining compatibility of `crossPath`: for any `t ∈ (X, Y)`, `s ∈ (Z, L)` and paths
`p : a₁ → o₁`, `q : a₂ → o₂`, `(t_{o₁} ρ^X,(o₁)_{o₂}(s_{o₂})) (X × Z)_{p, q} =
(Y × L)_{p, q} (ρ^Y,(a₁)_{a₂}(s_{a₂}) t_{a₁})`. -/
theorem Intertwiner.intertwine_crossPath {X Y Z L : CovariantCocycle net}
    (t : Intertwiner X Y) (s : Intertwiner Z L) {a₁ o₁ a₂ o₂ : K}
    (p : CausalPath K a₁ o₁) (q : CausalPath K a₂ o₂) :
    (t.app o₁ * X.rhoAt o₁ o₂ (s.app o₂)) * X.crossPath Z p q =
      Y.crossPath L p q * (Y.rhoAt a₁ a₂ (s.app a₂) * t.app a₁) := by
  rw [X.crossPath_eq_evalPath_mul_evalRhoAt Z p q, Y.crossPath_eq_evalPath_mul_evalRhoAt L p q]
  calc (t.app o₁ * X.rhoAt o₁ o₂ (s.app o₂)) * (X.evalPath p * X.evalRhoAt Z a₁ q)
      = t.app o₁ * (X.rhoAt o₁ o₂ (s.app o₂) * X.evalPath p) * X.evalRhoAt Z a₁ q := by
          simp only [mul_assoc]
    _ = (t.app o₁ * X.evalPath p) * X.rhoAt a₁ o₂ (s.app o₂) * X.evalRhoAt Z a₁ q := by
          rw [← X.evalPath_mul_rhoAt p o₂ (s.app o₂)]; simp only [mul_assoc]
    _ = Y.evalPath p * (t.app a₁ * X.rhoAt a₁ o₂ (s.app o₂)) * X.evalRhoAt Z a₁ q := by
          rw [t.intertwine_evalPath p]; simp only [mul_assoc]
    _ = Y.evalPath p * Y.rhoAt a₁ o₂ (s.app o₂) * (t.app a₁ * X.evalRhoAt Z a₁ q) := by
          rw [t.app_mul_rhoAt a₁ (s.mem_alg o₂)]; simp only [mul_assoc]
    _ = Y.evalPath p * (Y.rhoAt a₁ o₂ (s.app o₂) * Y.evalRhoAt Z a₁ q) * t.app a₁ := by
          rw [intertwine_evalRhoAt t a₁ q]; simp only [mul_assoc]
    _ = _ := by rw [rhoAt_app_mul_evalRhoAt s a₁ q]; simp only [mul_assoc]

/-- Naturality of the permutation symmetry `ε(Y, L) ∘ (t ⊗ s) = (s ⊗ t) ∘ ε(X, Z)`. -/
theorem braiding_naturality {X Y Z L : CovariantCocycle net}
    (t : Intertwiner X Y) (s : Intertwiner Z L) :
    (s.tensor t).comp (braiding X Z) = (braiding Y L).comp (t.tensor s) := by
  refine Intertwiner.ext (funext fun a => ?_)
  have hc : CausalPoset.perp a (perpWitness a) := perpWitness_perp a
  let p : CausalPath K a a := CausalPath.single (Simplex1.degen a)
  let q : CausalPath K a (perpWitness a) := (CausalPoset.k6_total a (perpWitness a)).some
  have h1 := t.intertwine_crossPath s p q
  rw [X.rhoAt_eq_self_of_perp (CausalPoset.perp_symm hc) (s.mem_alg (perpWitness a)),
    ← Intertwiner.tensor_app_symm t s a] at h1
  have h2 := s.intertwine_crossPath t q p
  rw [Z.rhoAt_eq_self_of_perp hc (t.mem_alg a), ← Intertwiner.tensor_app_symm s t a,
    ← net.causality_comm hc (t.mem_alg a) (s.mem_alg (perpWitness a))] at h2
  have h2' := (unitary_swap_mul (L.star_crossPath_mul Y q p) (Z.crossPath_mul_star X q p)
    h2.symm).symm
  rw [Intertwiner.comp_app, Intertwiner.comp_app, braiding_app, braiding_app,
    braidOp_eq_of_perp X Z hc p q, braidOp_eq_of_perp Y L hc p q, ← mul_assoc, ← h2',
    mul_assoc (star (L.crossPath Y q p)), h1, mul_assoc]

private theorem evalRhoAt_unitCocycle_right (X : CovariantCocycle net) (a₁ : K) :
    ∀ {a₂ o₂ : K} (p : CausalPath K a₂ o₂), X.evalRhoAt (unitCocycle net) a₁ p = 1
  | _, _, .single _ => by simp [unitCocycle_roberts]
  | _, _, .step _ p => by simp [unitCocycle_roberts, evalRhoAt_unitCocycle_right X a₁ p]

@[simp] theorem braidOp_unitCocycle_left (X : CovariantCocycle net) (a : K) :
    braidOp (unitCocycle net) X a = 1 := by
  let p : CausalPath K a (perpWitness a) := (CausalPoset.k6_total a (perpWitness a)).some
  rw [braidOp_eq_of_perp (unitCocycle net) X (perp_perpWitness a) p
      (CausalPath.single (Simplex1.degen a)),
    (unitCocycle net).crossPath_degen_right, unitCocycle_evalPath,
    X.crossPath_degen_left, evalRhoAt_unitCocycle_right, star_one, one_mul]
@[simp] theorem braidOp_unitCocycle_right (X : CovariantCocycle net) (a : K) :
    braidOp X (unitCocycle net) a = 1 := by
  rw [← braidOp_star (unitCocycle net) X a, braidOp_unitCocycle_left, star_one]
@[simp] theorem braiding_unitCocycle_left (X : CovariantCocycle net) :
    braiding (unitCocycle net) X =
      eqToHom ((unitCocycle_tensor X).trans (tensor_unitCocycle X).symm) :=
  Intertwiner.ext (funext fun a => by simp)
@[simp] theorem braiding_unitCocycle_right (X : CovariantCocycle net) :
    braiding X (unitCocycle net) =
      eqToHom ((tensor_unitCocycle X).trans (unitCocycle_tensor X).symm) :=
  Intertwiner.ext (funext fun a => by simp)

end Braiding

/-! ### Strict associativity, monoidal & symmetric structure -/

section MonoidalAndSymmetric
open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Evaluation of `evalRhoAt` along a path `q` in `c^⊥` equals conjugation of `Y.evalPath q` by
`X.transporter c o`. -/
theorem evalRhoAt_eq_conj_transporter_of_inSet_perp (X Y : CovariantCocycle net)
    {o c a₂ o₂ : K} {q : CausalPath K a₂ o₂} (hq : q.InSet { x | CausalPoset.perp c x }) :
    X.evalRhoAt Y o q = X.transporter c o * Y.evalPath q * star (X.transporter c o) := by
  induction q with
  | single d =>
    rw [CovariantCocycle.evalRhoAt_single, CovariantCocycle.evalPath_single]
    exact X.rhoAt_eq_of_perp hq (Y.roberts_mem_alg d)
  | step d q ih =>
    rw [CovariantCocycle.evalRhoAt_step, CovariantCocycle.evalPath_step, ih hq.2,
      X.rhoAt_eq_of_perp hq.1 (Y.roberts_mem_alg d)]
    calc (X.transporter c o * Y.roberts d * star (X.transporter c o)) *
          (X.transporter c o * Y.evalPath q * star (X.transporter c o))
        = X.transporter c o * (Y.roberts d * (star (X.transporter c o) * X.transporter c o) *
            Y.evalPath q) * star (X.transporter c o) := by simp only [mul_assoc]
      _ = _ := by rw [X.star_transporter_mul, mul_one]

private theorem rhoAt_tensor_eq_of_common_perp (Y Z : CovariantCocycle net)
    {a c c' s : K} (hcs : CausalPoset.perp c s) (hc's : CausalPoset.perp c' s)
    (r : CausalPath K c a) (hr : r.InSet { x | CausalPoset.perp c' x })
    {A : H →L[ℂ] H} (hA : A ∈ net.alg s) :
    (Y.tensor Z).rhoAt a s A =
      Y.transporter c' a * Z.rhoAt a s A * star (Y.transporter c' a) := by
  have hcomm : Y.transporter c' c * A = A * Y.transporter c' c := by
    obtain ⟨w, hw⟩ := CausalPoset.k6_complement s c' c hc's hcs
    rw [← Y.evalPath_eq_transporter w]; exact Y.commute_of_inSet_perp hw hA
  have hconjA : star (Y.transporter c' c) * A * Y.transporter c' c = A := by
    rw [mul_assoc, ← hcomm, ← mul_assoc, Y.star_transporter_mul, one_mul]
  have hYeval : (Y.tensor Z).evalPath r =
      Y.transporter c' a * Z.evalPath r * star (Y.transporter c' c) := by
    rw [← Y.crossPath_self Z r, Y.crossPath_eq_evalPath_mul_evalRhoAt Z r r,
      evalRhoAt_eq_conj_transporter_of_inSet_perp Y Z hr, Y.evalPath_eq_transporter r]
    simp only [mul_assoc]
    rw [← mul_assoc (Y.transporter c a), Y.transporter_comp c' c a]
  calc (Y.tensor Z).rhoAt a s A
      = (Y.tensor Z).evalPath r * A * star ((Y.tensor Z).evalPath r) :=
          (Y.tensor Z).rhoAt_eq_conj_evalPath hcs r hA
    _ = Y.transporter c' a * Z.evalPath r * (star (Y.transporter c' c) * A * Y.transporter c' c) *
          star (Z.evalPath r) * star (Y.transporter c' a) := by
          rw [hYeval]; simp only [star_mul, star_star, mul_assoc]
    _ = Y.transporter c' a * (Z.evalPath r * A * star (Z.evalPath r)) *
          star (Y.transporter c' a) := by rw [hconjA]; simp only [mul_assoc]
    _ = _ := by rw [← Z.rhoAt_eq_conj_evalPath hcs r hA]

private theorem rhoAt_tensor_eq_conj_of_perp (Y Z : CovariantCocycle net)
    {a c' s : K} (hc'a : CausalPoset.perp c' a) (hc's : CausalPoset.perp c' s)
    {A : H →L[ℂ] H} (hA : A ∈ net.alg s) :
    (Y.tensor Z).rhoAt a s A =
      Y.transporter c' a * Z.rhoAt a s A * star (Y.transporter c' a) := by
  obtain ⟨c, hcc', hcs⟩ := (CausalPoset.k4 c' s).1 hc's
  obtain ⟨r, hr⟩ := CausalPoset.k6_complement c' c a hcc' (CausalPoset.perp_symm hc'a)
  have hr' : r.InSet { x | CausalPoset.perp c' x } :=
    CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_symm hx) hr
  exact rhoAt_tensor_eq_of_common_perp Y Z hcs hc's r hr' hA

/-- Composition identity `ρ^(X ⊗ Y),(o)_a(A) = ρ^X,(o)_a(ρ^Y,(o)_a(A))` for `o ≤ a` and
`A ∈ 𝒜(a)`. -/
theorem rhoAt_tensor_eq (X Y : CovariantCocycle net)
    {o a : K} (ho : o ≤ a) {A : H →L[ℂ] H} (hA : A ∈ net.alg a) :
    (X.tensor Y).rhoAt o a A = X.rhoAt o a (Y.rhoAt o a A) := by
  have hc'a : CausalPoset.perp (perpWitness a) a := perp_perpWitness a
  have hc'o : CausalPoset.perp (perpWitness a) o := CausalPoset.perp_right_mono hc'a ho
  rw [rhoAt_tensor_eq_conj_of_perp X Y hc'o hc'a hA,
    ← X.rhoAt_eq_of_perp hc'a (Y.rhoAt_mem_alg_of_le ho hA)]

/-- Strict associativity `(X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)` of the tensor product on
`Z^1_c(\mathcal{A}_K)`. -/
theorem tensor_assoc (X Y Z : CovariantCocycle net) :
    (X.tensor Y).tensor Z = X.tensor (Y.tensor Z) := by
  refine CovariantCocycle.ext (funext₂ fun g b => ?_)
  simp only [CovariantCocycle.tensor_op, mul_assoc, X.rhoAt_mul]
  rw [rhoAt_tensor_eq X Y b.d1_le (Z.op_mem_alg g b)]

/-- Associativity of `Intertwiner.tensor` via `eqToHom (tensor_assoc ...)`. -/
theorem tensorHom_assoc {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : CovariantCocycle net}
    (t : Intertwiner X₁ X₂) (s : Intertwiner Y₁ Y₂) (u : Intertwiner Z₁ Z₂) :
    (t.tensor s).tensor u ≫ eqToHom (tensor_assoc X₂ Y₂ Z₂) =
      eqToHom (tensor_assoc X₁ Y₁ Z₁) ≫ t.tensor (s.tensor u) := by
  let a : K := CausalPoset.nonempty.some
  refine Intertwiner.ext_at a ?_
  simp only [category_comp_app, eqToHom_app, one_mul, mul_one, Intertwiner.tensor_app,
    mul_assoc, X₁.rhoAt_mul]
  rw [rhoAt_tensor_eq X₁ Y₁ le_rfl (u.mem_alg a)]

/-- Scoped `MonoidalCategoryStruct` on `CovariantCocycle net`. -/
noncomputable scoped instance instMonoidalCategoryStructCovariantCocycle :
    MonoidalCategoryStruct (CovariantCocycle net) where
  tensorObj X Y := X.tensor Y
  whiskerLeft X {_ _} f := (Intertwiner.id X).tensor f
  whiskerRight {_ _} f Y := f.tensor (Intertwiner.id Y)
  tensorHom f g := f.tensor g
  tensorUnit := unitCocycle net
  associator X Y Z := eqToIso (tensor_assoc X Y Z)
  leftUnitor X := eqToIso (unitCocycle_tensor X)
  rightUnitor X := eqToIso (tensor_unitCocycle X)

private theorem whiskerLeft_eqToHom_app (W : CovariantCocycle net)
    {X Y : CovariantCocycle net} (h : X = Y) (a : K) :
    (W ◁ eqToHom h).app a = 1 := by
  subst h; change ((Intertwiner.id W).tensor (Intertwiner.id X)).app a = 1; simp
private theorem whiskerRight_eqToHom_app {X Y : CovariantCocycle net}
    (h : X = Y) (Z : CovariantCocycle net) (a : K) :
    (eqToHom h ▷ Z).app a = 1 := by
  subst h; change ((Intertwiner.id X).tensor (Intertwiner.id Z)).app a = 1; simp
private theorem associator_hom_app (X Y Z : CovariantCocycle net)
    (a : K) : (α_ X Y Z).hom.app a = 1 := eqToHom_app (tensor_assoc X Y Z) a
private theorem associator_inv_app (X Y Z : CovariantCocycle net)
    (a : K) : (α_ X Y Z).inv.app a = 1 := eqToHom_app (tensor_assoc X Y Z).symm a

/-- Scoped strict `MonoidalCategory` instance on `CovariantCocycle net` (**Proposition `tens:3`**,
§3.4). -/
noncomputable scoped instance instMonoidalCategoryCovariantCocycle :
    MonoidalCategory (CovariantCocycle net) where
  tensorHom_def f g := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    change (f.tensor g).app a =
      ((Intertwiner.id _).tensor g).app a * (f.tensor (Intertwiner.id _)).app a
    simp only [Intertwiner.tensor_app, Intertwiner.id_app, CovariantCocycle.rhoAt_one,
      one_mul, mul_one]
    exact f.app_mul_rhoAt a (g.mem_alg a)
  id_tensorHom_id X₁ X₂ := Intertwiner.tensor_id X₁ X₂
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (Intertwiner.tensor_comp g₁ f₁ g₂ f₂).symm
  whiskerLeft_id X Y := Intertwiner.tensor_id X Y
  id_whiskerRight X Y := Intertwiner.tensor_id X Y
  associator_naturality f₁ f₂ f₃ := tensorHom_assoc f₁ f₂ f₃
  leftUnitor_naturality f := id_unitCocycle_tensor f
  rightUnitor_naturality f := tensor_id_unitCocycle f
  pentagon W X Y Z := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    rw [category_comp_app, category_comp_app, category_comp_app,
      associator_hom_app, associator_hom_app,
      show (W ◁ (α_ X Y Z).hom).app a = 1 from
        whiskerLeft_eqToHom_app W (tensor_assoc X Y Z) a,
      show ((α_ W X Y).hom ▷ Z).app a = 1 from
        whiskerRight_eqToHom_app (tensor_assoc W X Y) Z a,
      associator_hom_app, one_mul, one_mul]
  triangle X Y := by
    let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
    rw [category_comp_app, associator_hom_app,
      show (X ◁ (λ_ Y).hom).app a = 1 from
        whiskerLeft_eqToHom_app X (unitCocycle_tensor Y) a,
      show ((ρ_ X).hom ▷ Y).app a = 1 from
        whiskerRight_eqToHom_app (tensor_unitCocycle X) Y a,
      one_mul]

private theorem evalRhoAt_tensor_eq_of_inSet_perp (X Y Z : CovariantCocycle net)
    {a c' : K} (hc'a : CausalPoset.perp c' a) :
    ∀ {a₂ o₂ : K} (p : CausalPath K a₂ o₂),
      p.InSet { x | CausalPoset.perp c' x } →
      (Y.tensor Z).evalRhoAt X a p =
        Y.transporter c' a * Z.evalRhoAt X a p * star (Y.transporter c' a)
  | _, _, .single b, hpc' =>
    rhoAt_tensor_eq_conj_of_perp Y Z hc'a hpc' (X.roberts_mem_alg b)
  | _, _, .step b p, hpc' => by
    rw [CovariantCocycle.evalRhoAt_step, CovariantCocycle.evalRhoAt_step,
      rhoAt_tensor_eq_conj_of_perp Y Z hc'a hpc'.1 (X.roberts_mem_alg b),
      evalRhoAt_tensor_eq_of_inSet_perp X Y Z hc'a p hpc'.2]
    calc (Y.transporter c' a * Z.rhoAt a b.supp (X.roberts b) * star (Y.transporter c' a)) *
          (Y.transporter c' a * Z.evalRhoAt X a p * star (Y.transporter c' a))
        = Y.transporter c' a * (Z.rhoAt a b.supp (X.roberts b) *
            (star (Y.transporter c' a) * Y.transporter c' a) * Z.evalRhoAt X a p) *
              star (Y.transporter c' a) := by simp only [mul_assoc]
      _ = _ := by rw [Y.star_transporter_mul, mul_one]

private theorem braidOp_tensor_right_eq (X Y Z : CovariantCocycle net) (a : K) :
    braidOp X (Y.tensor Z) a = Y.rhoAt a a (braidOp X Z a) * braidOp X Y a := by
  have ho₁ : CausalPoset.perp (perpWitness a) a := perp_perpWitness a
  obtain ⟨c', hc'w, hc'a⟩ := (CausalPoset.k4 (perpWitness a) a).1 ho₁
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement c' a (perpWitness a)
    (CausalPoset.perp_symm hc'a) (CausalPoset.perp_symm hc'w)
  have hpc' : p.InSet { x | CausalPoset.perp c' x } :=
    CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_symm hx) hp
  have hbraid : ∀ B : CovariantCocycle net,
      braidOp X B a = star (B.evalRhoAt X a p) * X.evalPath p := fun B => by
    rw [braidOp_eq_of_perp X B ho₁ p (CausalPath.single (Simplex1.degen a)),
      B.crossPath_degen_left, X.crossPath_degen_right]
  rw [Y.rhoAt_eq_of_perp hc'a (braidOp_mem_alg X Z a),
    hbraid (Y.tensor Z), hbraid Z, hbraid Y,
    evalRhoAt_tensor_eq_of_inSet_perp X Y Z hc'a p hpc',
    evalRhoAt_eq_conj_transporter_of_inSet_perp Y X hpc']
  symm
  calc Y.transporter c' a * (star (Z.evalRhoAt X a p) * X.evalPath p) * star (Y.transporter c' a) *
        (star (Y.transporter c' a * X.evalPath p * star (Y.transporter c' a)) * X.evalPath p)
      = Y.transporter c' a * star (Z.evalRhoAt X a p) * X.evalPath p *
          (star (Y.transporter c' a) * Y.transporter c' a) *
            star (X.evalPath p) * star (Y.transporter c' a) * X.evalPath p := by
          simp only [star_mul, star_star, mul_assoc]
    _ = Y.transporter c' a * star (Z.evalRhoAt X a p) * (X.evalPath p * star (X.evalPath p)) *
          star (Y.transporter c' a) * X.evalPath p := by
          rw [Y.star_transporter_mul, mul_one]; simp only [mul_assoc]
    _ = _ := by rw [X.evalPath_mul_star, mul_one]; simp only [star_mul, star_star, mul_assoc]

private theorem whiskerLeft_braiding_app (Y X Z : CovariantCocycle net) (a : K) :
    (Y ◁ (braidingIso X Z).hom).app a = Y.rhoAt a a (braidOp X Z a) := by
  change ((Intertwiner.id Y).tensor (braiding X Z)).app a = _
  rw [Intertwiner.tensor_app, Intertwiner.id_app, one_mul, braiding_app]
private theorem whiskerRight_braiding_app (X Y Z : CovariantCocycle net) (a : K) :
    ((braidingIso X Y).hom ▷ Z).app a = braidOp X Y a := by
  change ((braiding X Y).tensor (Intertwiner.id Z)).app a = _
  rw [Intertwiner.tensor_app, Intertwiner.id_app, CovariantCocycle.rhoAt_one, mul_one,
    braiding_app]
private theorem braidingIso_hom_app (X Y : CovariantCocycle net) (a : K) :
    (braidingIso X Y).hom.app a = braidOp X Y a := rfl

/-- First hexagon identity for `braidingIso` in `CovariantCocycle net`. -/
theorem hexagon_forward (X Y Z : CovariantCocycle net) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braidingIso X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braidingIso X Z).hom := by
  let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
  rw [category_comp_app, category_comp_app, category_comp_app, category_comp_app,
    associator_hom_app, associator_hom_app, associator_hom_app,
    whiskerLeft_braiding_app, whiskerRight_braiding_app, braidingIso_hom_app]
  simp only [one_mul, mul_one]; exact braidOp_tensor_right_eq X Y Z a

/-- Second hexagon identity for `braidingIso`, derived from `hexagon_forward` via `star`. -/
theorem hexagon_reverse (X Y Z : CovariantCocycle net) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braidingIso Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidingIso X Z).hom ▷ Y := by
  let a : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at a ?_
  have h := congrArg (fun t => star (t.app a)) (hexagon_forward Z X Y)
  rw [category_comp_app, category_comp_app, category_comp_app, category_comp_app,
    associator_hom_app, associator_hom_app, associator_hom_app,
    whiskerLeft_braiding_app, whiskerRight_braiding_app, braidingIso_hom_app] at h
  simp only [one_mul, mul_one, star_mul, ← X.rhoAt_star, braidOp_star] at h
  rw [category_comp_app, category_comp_app, category_comp_app, category_comp_app,
    associator_inv_app, associator_inv_app, associator_inv_app,
    whiskerLeft_braiding_app, whiskerRight_braiding_app, braidingIso_hom_app]
  simpa only [one_mul, mul_one] using h

/-- Scoped `BraidedCategory` instance on `CovariantCocycle net`. -/
noncomputable scoped instance instBraidedCategoryCovariantCocycle :
    BraidedCategory (CovariantCocycle net) where
  braiding := braidingIso
  braiding_naturality_right X {_ _} f := (braiding_naturality (Intertwiner.id X) f).symm
  braiding_naturality_left {_ _} f Z := (braiding_naturality f (Intertwiner.id Z)).symm
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

/-- Scoped `SymmetricCategory` instance on `CovariantCocycle net` (**Proposition `sim:5`**,
§3.5). -/
noncomputable scoped instance instSymmetricCategoryCovariantCocycle :
    SymmetricCategory (CovariantCocycle net) where
  symmetry X Y := braiding_symmetry X Y

end MonoidalAndSymmetric
end Papers.arxiv_2306_08449
