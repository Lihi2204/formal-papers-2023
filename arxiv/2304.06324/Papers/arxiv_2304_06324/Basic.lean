module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Bridges
public import PaperLib.Algebra.NonAssociative.LieYamaguti.Cohomology
public import PaperLib.Algebra.NonAssociative.LieYamaguti.RelativeRotaBaxter
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Preliminaries and Relative Rota-Baxter Operators of Weight One on Lie-Yamaguti Algebras

This module formalizes Sections 2 and 3 of Jia Zhao, Senrong Xu, and Yu Qiao, *"Post
Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their deformations"*
(`arXiv:2304.06324v1`), on the canonical bundled carriers `LieYamaguti.Algebra`,
`LieYamaguti.Representation`, `LieYamaguti.Action`, `LieYamaguti.Subalgebra`, `LieYamaguti.Ideal`,
`LieYamaguti.IsRelativeRotaBaxterOp`, `LieYamaguti.IsNijenhuisOp`, `LieYamaguti.RBOHom`,
`LieYamaguti.RBOEquiv`, `LieYamaguti.FourDimNonLie`, and `LieYamaguti.Cochain`, under standard
Lean axioms. The repaired Nomizu affine-connection example (`main.tex` lines 445-453) and its
closed-manifold `S²` witness live in `Papers/arxiv-2304.06324/Nomizu.lean`.

## Main declarations

- **Lie-Yamaguti algebras & Lie-algebra bridge**: `ly1_cyclic`, `ly2_cyclic`, `ly3_derivation`,
  `ly4_fundamental`, `lieYamaguti_defining_identities`, `lieNestedYamaguti_bracket_apply`,
  `lieNestedYamaguti_triple_apply`, `lieNestedYamaguti_triple_eq_bracket`,
  `lieNestedYamaguti_satisfies_axioms`.
- **Representations, reductions, & cohomology**: `lieYamagutiRep_defining_identities`,
  `derivOp_bracket_cyclic_eq`, `derivOp_triple_add_eq`, `theta_triple_left_eq`,
  `adjoint_representation_formulas`, `semidirectRep_brackets`,
  `yamaguti_coboundary_one_fst`, `yamaguti_coboundary_one_snd`,
  `yamaguti_coboundary_succ_succ_fst`, `yamaguti_coboundary_succ_succ_snd`,
  `yamaguti_coboundary_sq_one`, `yamaguti_coboundary_sq_ge_two`,
  `mem_yamaguti_cocycles_iff`, `mem_yamaguti_coboundaries_iff`,
  `yamaguti_mkCohomology_eq_zero_iff`.
- **Center, derived ideal, actions, RBOs, Nijenhuis lifts, & 4D witness**: `center_mem_iff`,
  `derived_eq_sup_span`, `lieYamagutiAction_defining_conditions`,
  `lieYamagutiAction_derivOp_properties`, `isRelativeRotaBaxterOp_one_iff`,
  `rboHom_map_derivOp`, `semidirectLieYamaguti_brackets`, `isNijenhuisOp_characterization`,
  `disjoint_derived_of_le_complement`, `fourDim_derived_le_center`.

## Source correspondence

- `main.tex` lines 425-585 (`\label{LY}`-`\label{fundamental}`,
  `\label{defi:representation}`, `\label{RLYb}`-`\label{lef}`,
  `\label{cohomology1}`-`\label{cohomology4}`).
- `main.tex` lines 587-782 (`\label{*1}`-`\label{*3}`,
  `\label{homomorphism}`, `\label{v1}`-`\label{crosshomo3}`).

## Formalization notes

- Affine-connection brackets (`main.tex` lines 445-453) require `HasParallelTorsion` and
  `HasParallelCurvature` (formalized in `Papers/arxiv-2304.06324/Nomizu.lean`).
- Center/derived ideal (`main.tex` lines 591-593) use `∧` and `⊔`, and `D(x, y) u` (line 607) lands
  in `C(H)`. Nijenhuis lift (lines 710-747) uses `[[-Id, T], [0, 0]]` (`[[Id, T], [0, 0]]` when `H`
  is abelian); projections (lines 749-782) use `LY.derived.toSubmodule ≤ T_sub` and
  `span {e₁, e₃}`, `span {e₂, e₃}`. See `Papers/arxiv-2304.06324/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w

/-! ### 1. Lie-Yamaguti Algebras and Lie-Algebra Bridge -/

section PreliminariesAlgebra

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- First Lie-Yamaguti cyclic Jacobi-type identity connecting binary and ternary brackets. -/
theorem ly1_cyclic (LY : LieYamaguti.Algebra R G) (x y z : G) :
    LY.bracket (LY.bracket x y) z + LY.bracket (LY.bracket y z) x +
      LY.bracket (LY.bracket z x) y + LY.triple x y z + LY.triple y z x + LY.triple z x y = 0 := by
  simpa [add_assoc] using LY.jacobi_add_triple x y z

/-- Second Lie-Yamaguti cyclic ternary identity on nested binary brackets. -/
theorem ly2_cyclic (LY : LieYamaguti.Algebra R G) (x y z w : G) :
    LY.triple (LY.bracket x y) z w + LY.triple (LY.bracket y z) x w +
      LY.triple (LY.bracket z x) y w = 0 :=
  LY.triple_bracket_cycle x y z w

/-- Third Lie-Yamaguti identity expressing left ternary multiplication as a binary derivation. -/
theorem ly3_derivation (LY : LieYamaguti.Algebra R G) (x y z w : G) :
    LY.triple x y (LY.bracket z w) =
      LY.bracket (LY.triple x y z) w + LY.bracket z (LY.triple x y w) :=
  LY.triple_bracket_right x y z w

/-- Fourth (fundamental) Lie-Yamaguti derivation identity on nested ternary brackets. -/
theorem ly4_fundamental (LY : LieYamaguti.Algebra R G) (x y z w t : G) :
    LY.triple x y (LY.triple z w t) =
      LY.triple (LY.triple x y z) w t + LY.triple z (LY.triple x y w) t +
        LY.triple z w (LY.triple x y t) :=
  LY.triple_triple x y z w t

/-- Complete package of skew-symmetry and defining identities for a Lie-Yamaguti `R`-algebra. -/
theorem lieYamaguti_defining_identities (LY : LieYamaguti.Algebra R G) :
    (∀ x y : G, LY.bracket y x = -LY.bracket x y) ∧
    (∀ x y z : G, LY.triple y x z = -LY.triple x y z) ∧
    (∀ x y z : G, LY.bracket (LY.bracket x y) z + LY.bracket (LY.bracket y z) x +
      LY.bracket (LY.bracket z x) y + LY.triple x y z + LY.triple y z x + LY.triple z x y = 0) ∧
    (∀ x y z w : G, LY.triple (LY.bracket x y) z w + LY.triple (LY.bracket y z) x w +
      LY.triple (LY.bracket z x) y w = 0) ∧
    (∀ x y z w : G, LY.triple x y (LY.bracket z w) =
      LY.bracket (LY.triple x y z) w + LY.bracket z (LY.triple x y w)) ∧
    (∀ x y z w t : G, LY.triple x y (LY.triple z w t) =
      LY.triple (LY.triple x y z) w t + LY.triple z (LY.triple x y w) t +
        LY.triple z w (LY.triple x y t)) :=
  ⟨fun x y ↦ LY.bracket_skew y x, fun x y z ↦ LY.triple_skew_left y x z, ly1_cyclic LY,
    LY.triple_bracket_cycle, LY.triple_bracket_right, LY.triple_triple⟩

end PreliminariesAlgebra

section LieAlgebraExample

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Binary bracket formula on `LieYamaguti.Algebra.ofLieAlgebraNested R L`. -/
theorem lieNestedYamaguti_bracket_apply (x y : L) :
    (LieYamaguti.Algebra.ofLieAlgebraNested R L).bracket x y = ⁅x, y⁆ :=
  LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply x y

/-- Ternary bracket formula `{x, y, z} = ⁅⁅x, y⁆, z⁆` on `ofLieAlgebraNested R L`. -/
theorem lieNestedYamaguti_triple_apply (x y z : L) :
    (LieYamaguti.Algebra.ofLieAlgebraNested R L).triple x y z = ⁅⁅x, y⁆, z⁆ :=
  LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply x y z

/-- In `ofLieAlgebraNested R L`, the ternary bracket equals the iterated binary bracket. -/
theorem lieNestedYamaguti_triple_eq_bracket (x y z : L) :
    (LieYamaguti.Algebra.ofLieAlgebraNested R L).triple x y z =
      (LieYamaguti.Algebra.ofLieAlgebraNested R L).bracket
        ((LieYamaguti.Algebra.ofLieAlgebraNested R L).bracket x y) z := by
  simp

/-- Every Lie `R`-algebra `L` induces a Lie-Yamaguti `R`-algebra on `L` with
`[x, y] = ⁅x, y⁆` and `{x, y, z} = ⁅⁅x, y⁆, z⁆`. -/
theorem lieNestedYamaguti_satisfies_axioms :
    ∃ LY : LieYamaguti.Algebra R L,
      (∀ x y : L, LY.bracket x y = ⁅x, y⁆) ∧
      (∀ x y z : L, LY.triple x y z = ⁅⁅x, y⁆, z⁆) :=
  ⟨LieYamaguti.Algebra.ofLieAlgebraNested R L,
    fun x y ↦ LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply x y,
    fun x y z ↦ LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply x y z⟩

end LieAlgebraExample

/-! ### 2. Representations, Reductions to Lie Triple Systems and Lie Algebras, and Adjoint -/

section Representations

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V] {LY : LieYamaguti.Algebra R G}

/-- Complete package of defining equations (R1)-(R7) and skew-symmetry of `rep.derivOp`. -/
theorem lieYamagutiRep_defining_identities (rep : LieYamaguti.Representation LY V) :
    (∀ x y : G, rep.derivOp x y = rep.theta y x - rep.theta x y - rep.rho (LY.bracket x y) +
      (rep.rho x ∘ₗ rep.rho y - rep.rho y ∘ₗ rep.rho x)) ∧
    (∀ x y : G, rep.derivOp y x = -rep.derivOp x y) ∧
    (∀ x y z : G, rep.theta (LY.bracket x y) z - rep.theta x z ∘ₗ rep.rho y +
      rep.theta y z ∘ₗ rep.rho x = 0) ∧
    (∀ x y z : G, rep.theta x (LY.bracket y z) - rep.rho y ∘ₗ rep.theta x z +
      rep.rho z ∘ₗ rep.theta x y = 0) ∧
    (∀ x y z : G, rep.rho (LY.triple x y z) =
      rep.derivOp x y ∘ₗ rep.rho z - rep.rho z ∘ₗ rep.derivOp x y) ∧
    (∀ x y z w : G, rep.theta z w ∘ₗ rep.theta x y - rep.theta y w ∘ₗ rep.theta x z -
      rep.theta x (LY.triple y z w) + rep.derivOp y z ∘ₗ rep.theta x w = 0) ∧
    (∀ x y z w : G, rep.theta (LY.triple x y z) w + rep.theta z (LY.triple x y w) =
      rep.derivOp x y ∘ₗ rep.theta z w - rep.theta z w ∘ₗ rep.derivOp x y) := by
  refine ⟨rep.derivOp_eq, fun x y ↦ rep.derivOp_skew y x, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ (rep.r4 x y z).symm, fun x y z w ↦ ?_, fun x y z w ↦ (rep.r6 x y z w).symm⟩
  · rw [rep.r3]; abel
  · rw [rep.r5]; abel
  · rw [rep.r7]; abel

/-- Derived cyclic identity `D([x, y], z) + D([y, z], x) + D([z, x], y) = 0`. -/
theorem derivOp_bracket_cyclic_eq (rep : LieYamaguti.Representation LY V) (x y z : G) :
    rep.derivOp (LY.bracket x y) z + rep.derivOp (LY.bracket y z) x +
      rep.derivOp (LY.bracket z x) y = 0 := rep.r2 x y z

/-- Derived derivation identity `D({x, y, z}, w) + D(z, {x, y, w}) = [D(x, y), D(z, w)]`. -/
theorem derivOp_triple_add_eq (rep : LieYamaguti.Representation LY V) (x y z w : G) :
    rep.derivOp (LY.triple x y z) w + rep.derivOp z (LY.triple x y w) =
      rep.derivOp x y ∘ₗ rep.derivOp z w - rep.derivOp z w ∘ₗ rep.derivOp x y :=
  rep.derivOp_triple_add x y z w

/-- Derived left-ternary identity for `θ({x, y, z}, w)`. -/
theorem theta_triple_left_eq (rep : LieYamaguti.Representation LY V) (x y z w : G) :
    rep.theta (LY.triple x y z) w =
      rep.theta x w ∘ₗ rep.theta z y - rep.theta y w ∘ₗ rep.theta z x -
        rep.theta z w ∘ₗ rep.derivOp x y := rep.theta_triple_left x y z w

/-- Adjoint representation formulas: `ad_x(z) = [x, z]`, `R_{x,y}(z) = {z, x, y}`, and
`L_{x,y}(z) = D_{ad,R}(x, y)(z) = {x, y, z}`. -/
theorem adjoint_representation_formulas (LY : LieYamaguti.Algebra R G) :
    (∀ x z : G, (LieYamaguti.Representation.adjoint LY).rho x z = LY.bracket x z) ∧
    (∀ x y z : G, (LieYamaguti.Representation.adjoint LY).theta x y z = LY.triple z x y) ∧
    (∀ x y : G, (LieYamaguti.Representation.adjoint LY).derivOp x y =
      (LieYamaguti.Representation.adjoint LY).theta y x -
        (LieYamaguti.Representation.adjoint LY).theta x y -
        (LieYamaguti.Representation.adjoint LY).rho (LY.bracket x y) +
        ((LieYamaguti.Representation.adjoint LY).rho x ∘ₗ
            (LieYamaguti.Representation.adjoint LY).rho y -
          (LieYamaguti.Representation.adjoint LY).rho y ∘ₗ
            (LieYamaguti.Representation.adjoint LY).rho x)) ∧
    (∀ x y z : G, (LieYamaguti.Representation.adjoint LY).derivOp x y z = LY.triple x y z) :=
  ⟨fun x z ↦ LieYamaguti.Representation.adjoint_rho_apply LY x z,
    fun x y z ↦ LieYamaguti.Representation.adjoint_theta_apply LY x y z,
    (LieYamaguti.Representation.adjoint LY).derivOp_eq,
    fun x y z ↦ LieYamaguti.Representation.adjoint_derivOp_apply LY x y z⟩

/-- Semidirect-product Lie-Yamaguti algebra `G ⋉_{ρ,θ} V` associated to a representation `rep`. -/
theorem semidirectRep_brackets (rep : LieYamaguti.Representation LY V) :
    (∀ p q : G × V, rep.semidirect.bracket p q =
      (LY.bracket p.1 q.1, rep.rho p.1 q.2 - rep.rho q.1 p.2)) ∧
    (∀ p q r : G × V, rep.semidirect.triple p q r =
      (LY.triple p.1 q.1 r.1,
        rep.derivOp p.1 q.1 r.2 + rep.theta q.1 r.1 p.2 - rep.theta p.1 r.1 q.2)) :=
  ⟨rep.semidirect_bracket_apply, rep.semidirect_triple_apply⟩

end Representations

section RepresentationReductions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {T L G : Type v} {V : Type w} [CommRing R]
  [AddCommGroup T] [Module R T] [LieRing L] [LieAlgebra R L]
  [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]

/-- Yamaguti's representation predicate for a Lie triple system `(T, bracket)` on `V`. -/
def IsLTSRep (bracket : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    Prop :=
  (∀ x y z w : T, theta z w ∘ₗ theta x y - theta y w ∘ₗ theta x z - theta x (bracket y z w) +
    (theta z y - theta y z) ∘ₗ theta x w = 0) ∧
  (∀ x y z w : T, theta (bracket x y z) w + theta z (bracket x y w) =
    (theta y x - theta x y) ∘ₗ theta z w - theta z w ∘ₗ (theta y x - theta x y))
theorem isLTSRep_def (bracket : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsLTSRep bracket theta ↔
      (∀ x y z w : T, theta z w ∘ₗ theta x y - theta y w ∘ₗ theta x z - theta x (bracket y z w) +
        (theta z y - theta y z) ∘ₗ theta x w = 0) ∧
      (∀ x y z w : T, theta (bracket x y z) w + theta z (bracket x y w) =
        (theta y x - theta x y) ∘ₗ theta z w - theta z w ∘ₗ (theta y x - theta x y)) := by rfl
@[simp] theorem isLTSRep_iff (bracket : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (theta : T →ₗ[R] T →ₗ[R] Module.End R V) :
    IsLTSRep bracket theta ↔
      (∀ x y z w : T, theta z w ∘ₗ theta x y - theta y w ∘ₗ theta x z - theta x (bracket y z w) +
        (theta z y - theta y z) ∘ₗ theta x w = 0) ∧
      (∀ x y z w : T, theta (bracket x y z) w + theta z (bracket x y w) =
        (theta y x - theta x y) ∘ₗ theta z w - theta z w ∘ₗ (theta y x - theta x y)) := by rfl

/-- When `LY` has vanishing binary bracket and `ρ = 0`, representations `(V; 0, θ)` of `LY` are in
exact equivalence with Lie triple system representations `IsLTSRep LY.triple θ`. -/
theorem isLieYamagutiRep_zero_rho_iff_isLTSRep (LY : LieYamaguti.Algebra R G)
    (hbr : ∀ x y : G, LY.bracket x y = 0) (theta : G →ₗ[R] G →ₗ[R] Module.End R V) :
    (∃ rep : LieYamaguti.Representation LY V, rep.rho = 0 ∧ rep.theta = theta) ↔
      IsLTSRep LY.triple theta := by
  rw [isLTSRep_iff]; constructor
  · rintro ⟨rep, hrho, rfl⟩
    have hd : ∀ a b : G, rep.derivOp a b = rep.theta b a - rep.theta a b := fun a b ↦ by
      rw [rep.derivOp_eq, hrho]; simp
    refine ⟨fun x y z w ↦ ?_, fun x y z w ↦ ?_⟩
    · have h7 := rep.r7 x y z w; rw [hd] at h7; rw [h7]; abel
    · simpa [hd] using (rep.r6 x y z w).symm
  · rintro ⟨h1, h2⟩
    refine ⟨LieYamaguti.Representation.mkOfR3R7 (LY := LY) 0 theta
      (fun x y _ ↦ by simp [hbr x y]) (fun _ _ _ ↦ by simp) (fun _ y z ↦ by simp [hbr y z])
      (fun u v x y ↦ by simpa using (h2 u v x y).symm)
      (fun u x y z ↦ by
        have h := h1 u x y z
        simp only [LinearMap.zero_apply, sub_zero, LinearMap.zero_comp, add_zero] at h ⊢
        rw [← sub_eq_zero, ← neg_eq_zero, ← h]; abel),
      LieYamaguti.Representation.mkOfR3R7_rho ..,
      LieYamaguti.Representation.mkOfR3R7_theta ..⟩

/-- When `LY` has vanishing ternary bracket, representations `(V; ρ, θ)` satisfying `θ = 0` and
`D = 0` are in exact equivalence with Lie algebra representations
(`ρ [x, y] = ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x`). -/
theorem isLieYamagutiRep_zero_theta_derivOp_iff_lie (LY : LieYamaguti.Algebra R G)
    (htr : ∀ x y z : G, LY.triple x y z = 0) (rho : G →ₗ[R] Module.End R V) :
    (∃ rep : LieYamaguti.Representation LY V,
        rep.rho = rho ∧ rep.theta = 0 ∧ rep.derivOp = 0) ↔
      ∀ x y : G, rho (LY.bracket x y) = rho x ∘ₗ rho y - rho y ∘ₗ rho x := by
  constructor
  · rintro ⟨rep, rfl, htheta, hd⟩ x y
    have hxy := congrArg (fun F : G →ₗ[R] Module.End R V ↦ F y)
      (congrArg (fun F : G →ₗ[R] G →ₗ[R] Module.End R V ↦ F x) hd)
    simp only [LinearMap.zero_apply, rep.derivOp_eq, htheta, sub_self, zero_sub] at hxy
    exact eq_of_sub_eq_zero (neg_eq_zero.mp (by convert hxy using 1; abel))
  · intro hlie
    let rep : LieYamaguti.Representation LY V :=
      { rho := rho, theta := 0, derivOp := 0
        r1 := fun x y ↦ by simp [hlie x y]
        r2 := fun _ _ _ ↦ by simp, r3 := fun _ _ _ ↦ by simp
        r4 := fun x y z ↦ by simp [htr x y z]
        r5 := fun _ _ _ ↦ by simp, r6 := fun _ _ _ _ ↦ by simp, r7 := fun _ _ _ _ ↦ by simp }
    exact ⟨rep, rfl, rfl, rfl⟩

/-- On `LieYamaguti.Algebra.ofLieAlgebraNested R L`, every representation `(V; ρ, θ)` with
`θ = 0` and `D = 0` induces a Lie algebra homomorphism `L →ₗ⁅R⁆ Module.End R V`. -/
def lieNestedYamagutiRepToLieHom
    (rep : LieYamaguti.Representation (LieYamaguti.Algebra.ofLieAlgebraNested R L) V)
    (htheta : rep.theta = 0) (hd : rep.derivOp = 0) : L →ₗ⁅R⁆ Module.End R V where
  toLinearMap := rep.rho
  map_lie' {x y} := by
    have hxy := congrArg (fun F : L →ₗ[R] Module.End R V ↦ F y)
      (congrArg (fun F : L →ₗ[R] L →ₗ[R] Module.End R V ↦ F x) hd)
    simp only [LinearMap.zero_apply, rep.derivOp_eq, htheta, sub_self, zero_sub,
      LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply] at hxy
    have h' : rep.rho ⁅x, y⁆ = rep.rho x ∘ₗ rep.rho y - rep.rho y ∘ₗ rep.rho x :=
      eq_of_sub_eq_zero (neg_eq_zero.mp (by convert hxy using 1; abel))
    simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp] using h'

theorem lieNestedYamagutiRepToLieHom_def
    (rep : LieYamaguti.Representation (LieYamaguti.Algebra.ofLieAlgebraNested R L) V)
    (htheta : rep.theta = 0) (hd : rep.derivOp = 0) :
    (lieNestedYamagutiRepToLieHom rep htheta hd : L →ₗ[R] Module.End R V) = rep.rho := by rfl
@[simp] theorem lieNestedYamagutiRepToLieHom_apply
    (rep : LieYamaguti.Representation (LieYamaguti.Algebra.ofLieAlgebraNested R L) V)
    (htheta : rep.theta = 0) (hd : rep.derivOp = 0) (x : L) :
    lieNestedYamagutiRepToLieHom rep htheta hd x = rep.rho x := by rfl

private theorem lieHom_map_lie_eq_comm (φ : L →ₗ⁅R⁆ Module.End R V) (a b : L) :
    φ ⁅a, b⁆ = φ a ∘ₗ φ b - φ b ∘ₗ φ a := by
  rw [φ.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp]

/-- Canonical lift of any Lie algebra representation `φ : L →ₗ⁅R⁆ Module.End R V` to a
Lie-Yamaguti representation of `LieYamaguti.Algebra.ofLieAlgebraNested R L` on `V`, with
`ρ(x) = φ(x)` and `θ(x, y) = φ(y) ∘ₗ φ(x)`. -/
def lieHomToNestedYamagutiRep (φ : L →ₗ⁅R⁆ Module.End R V) :
    LieYamaguti.Representation (LieYamaguti.Algebra.ofLieAlgebraNested R L) V :=
  LieYamaguti.Representation.mkOfR3R7
    (LY := LieYamaguti.Algebra.ofLieAlgebraNested R L) φ.toLinearMap
    (LinearMap.mk₂ R (fun x y : L ↦ φ y ∘ₗ φ x)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
    (fun x y z ↦ by
      ext v; simp only [LinearMap.mk₂_apply, LieHom.coe_toLinearMap,
        LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply, lieHom_map_lie_eq_comm,
        LinearMap.sub_apply, LinearMap.comp_apply, map_sub])
    (fun x y z ↦ by
      ext v; simp only [LinearMap.mk₂_apply, LieHom.coe_toLinearMap,
        LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply,
        LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply, lieHom_map_lie_eq_comm,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add, map_sub]; abel)
    (fun x y z ↦ by
      ext v; simp only [LinearMap.mk₂_apply, LieHom.coe_toLinearMap,
        LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply, lieHom_map_lie_eq_comm,
        LinearMap.sub_apply, LinearMap.comp_apply])
    (fun u v x y ↦ by
      ext v'; simp only [LinearMap.mk₂_apply, LieHom.coe_toLinearMap,
        LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply,
        LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply, lieHom_map_lie_eq_comm,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub]; abel)
    (fun u x y z ↦ by
      ext v; simp only [LinearMap.mk₂_apply, LieHom.coe_toLinearMap,
        LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply,
        LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply, lieHom_map_lie_eq_comm,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]; abel)

theorem lieHomToNestedYamagutiRep_rho (φ : L →ₗ⁅R⁆ Module.End R V) :
    (lieHomToNestedYamagutiRep φ).rho = φ.toLinearMap :=
  LieYamaguti.Representation.mkOfR3R7_rho ..
@[simp] theorem lieHomToNestedYamagutiRep_rho_apply (φ : L →ₗ⁅R⁆ Module.End R V) (x : L) :
    (lieHomToNestedYamagutiRep φ).rho x = φ x :=
  LieYamaguti.Representation.mkOfR3R7_rho_apply ..
@[simp] theorem lieHomToNestedYamagutiRep_theta_apply (φ : L →ₗ⁅R⁆ Module.End R V) (x y : L) :
    (lieHomToNestedYamagutiRep φ).theta x y = φ y ∘ₗ φ x :=
  LieYamaguti.Representation.mkOfR3R7_theta_apply ..
@[simp] theorem lieHomToNestedYamagutiRep_derivOp_apply (φ : L →ₗ⁅R⁆ Module.End R V) (x y : L) :
    (lieHomToNestedYamagutiRep φ).derivOp x y = φ ⁅x, y⁆ := by
  ext v
  simp only [LieYamaguti.Representation.derivOp_apply, lieHomToNestedYamagutiRep_theta_apply,
    lieHomToNestedYamagutiRep_rho_apply, LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply,
    lieHom_map_lie_eq_comm, LinearMap.comp_apply, LinearMap.sub_apply]
  abel

end RepresentationReductions

/-! ### 4. Yamaguti Cochain Complex and Cohomology -/

section YamagutiCohomology

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V] {LY : LieYamaguti.Algebra R G}

/-- Degree-`1` Yamaguti coboundary component
`δ_I(f)(x ∧ y) = ρ(x)f(y) - ρ(y)f(x) - f([x, y])`. -/
theorem yamaguti_coboundary_one_fst (rep : LieYamaguti.Representation LY V)
    (f : LieYamaguti.Cochain R G V 1) (x y : G) :
    (LieYamaguti.Cochain.succSuccEquiv R G V 0 (rep.coboundary 1 f)).1
        ![LieYamaguti.wedgePair R x y] =
      rep.rho x (LieYamaguti.Cochain.oneEquiv R G V f y) -
        rep.rho y (LieYamaguti.Cochain.oneEquiv R G V f x) -
        LieYamaguti.Cochain.oneEquiv R G V f (LY.bracket x y) :=
  rep.coboundary_one_fst f x y

/-- Degree-`1` Yamaguti coboundary component
`δ_II(f)(x ∧ y, z) = D(x, y)f(z) + θ(y, z)f(x) - θ(x, z)f(y) - f({x, y, z})`. -/
theorem yamaguti_coboundary_one_snd (rep : LieYamaguti.Representation LY V)
    (f : LieYamaguti.Cochain R G V 1) (x y z : G) :
    (LieYamaguti.Cochain.succSuccEquiv R G V 0 (rep.coboundary 1 f)).2
        ![LieYamaguti.wedgePair R x y] z =
      rep.derivOp x y (LieYamaguti.Cochain.oneEquiv R G V f z) +
        rep.theta y z (LieYamaguti.Cochain.oneEquiv R G V f x) -
        rep.theta x z (LieYamaguti.Cochain.oneEquiv R G V f y) -
        LieYamaguti.Cochain.oneEquiv R G V f (LY.triple x y z) :=
  rep.coboundary_one_snd f x y z

/-- General higher-degree Yamaguti coboundary component `δ_I(f, g)` in degree `m + 2`. -/
theorem yamaguti_coboundary_succ_succ_fst (rep : LieYamaguti.Representation LY V) (m : ℕ)
    (fg : LieYamaguti.Cochain R G V (m + 2)) (X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge LY) :
    (LieYamaguti.Cochain.succSuccEquiv R G V (m + 1) (rep.coboundary (m + 2) fg)).1
        (fun i ↦ (X i).val) =
      (-1 : ℤ) ^ (m + 1) • rep.coboundaryIZero
        ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (fun i ↦ (Fin.init X i).val))
        (X (Fin.last (m + 1))) +
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val • rep.liftDerivOp (X i.castSucc)
        ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).1
          (fun k ↦ (i.castSucc.removeNth X k).val))) +
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
        (LieYamaguti.Cochain.succSuccEquiv R G V m fg).1 (fun k ↦
          (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ k).val) :=
  rep.coboundary_succ_succ_fst m fg X

/-- General higher-degree Yamaguti coboundary component `δ_II(f, g)` in degree `m + 2`. -/
theorem yamaguti_coboundary_succ_succ_snd (rep : LieYamaguti.Representation LY V) (m : ℕ)
    (fg : LieYamaguti.Cochain R G V (m + 2))
    (X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge LY) (z : G) :
    (LieYamaguti.Cochain.succSuccEquiv R G V (m + 1) (rep.coboundary (m + 2) fg)).2
        (fun i ↦ (X i).val) z =
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val • rep.homBimodule.lact (X i.castSucc)
        ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2
          (fun k ↦ (i.castSucc.removeNth X k).val)) z) +
      (-1 : ℤ) ^ (m + 2) • rep.homBimodule.ract
        ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (fun i ↦ (Fin.init X i).val))
        (X (Fin.last (m + 1))) z +
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
        (LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (fun k ↦
          (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ k).val) z :=
  rep.coboundary_succ_succ_snd m fg X z

private theorem mkPair_update_val (m : ℕ) (x y : Fin (m + 2) → G) (i j : Fin (m + 1)) :
    let X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge LY :=
      fun k ↦ LieYamaguti.LeftLeibnizWedge.mkPair LY (x k) (y k)
    let w : Fin (m + 2) → ⋀[R]^2 G := fun k ↦ LieYamaguti.wedgePair R (x k) (y k)
    (fun k ↦ (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ k).val) =
      Function.update (i.castSucc.removeNth w) j
        (LieYamaguti.wedgePair R (LY.triple (x i.castSucc) (y i.castSucc) (x j.succ)) (y j.succ) +
          LieYamaguti.wedgePair R (x j.succ)
            (LY.triple (x i.castSucc) (y i.castSucc) (y j.succ))) := by
  intro X w; ext k; by_cases hk : k = j
  · subst hk; simp [X, w]
  · simp [Function.update_of_ne hk, X, w, Fin.removeNth]

/-- Evaluation of `δ_I(f, g)` in degree `m + 2` on elementary exterior pairs `x_k ∧ y_k`. -/
theorem yamaguti_coboundary_succ_succ_fst_wedgePair (rep : LieYamaguti.Representation LY V) (m : ℕ)
    (fg : LieYamaguti.Cochain R G V (m + 2)) (x y : Fin (m + 2) → G) :
    let w : Fin (m + 2) → ⋀[R]^2 G := fun k ↦ LieYamaguti.wedgePair R (x k) (y k)
    (LieYamaguti.Cochain.succSuccEquiv R G V (m + 1) (rep.coboundary (m + 2) fg)).1 w =
      (-1 : ℤ) ^ (m + 1) •
        (rep.rho (x (Fin.last (m + 1)))
            ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (Fin.init w) (y (Fin.last (m + 1)))) -
          rep.rho (y (Fin.last (m + 1)))
            ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (Fin.init w) (x (Fin.last (m + 1)))) -
          (LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (Fin.init w)
            (LY.bracket (x (Fin.last (m + 1))) (y (Fin.last (m + 1))))) +
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val •
        rep.derivOp (x i.castSucc) (y i.castSucc)
          ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).1 (i.castSucc.removeNth w))) +
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
        (LieYamaguti.Cochain.succSuccEquiv R G V m fg).1
          (Function.update (i.castSucc.removeNth w) j
            (LieYamaguti.wedgePair R (LY.triple (x i.castSucc) (y i.castSucc) (x j.succ))
                (y j.succ) +
              LieYamaguti.wedgePair R (x j.succ)
                (LY.triple (x i.castSucc) (y i.castSucc) (y j.succ)))) := by
  intro w
  let X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge LY :=
    fun k ↦ LieYamaguti.LeftLeibnizWedge.mkPair LY (x k) (y k)
  have hXval : (fun k ↦ (X k).val) = w := funext fun k ↦ LieYamaguti.LeftLeibnizWedge.mkPair_val ..
  have hinit : (fun i ↦ (Fin.init X i).val) = Fin.init w :=
    funext fun _ ↦ LieYamaguti.LeftLeibnizWedge.mkPair_val ..
  have hrem : ∀ i : Fin (m + 1), (fun k ↦ (i.castSucc.removeNth X k).val) =
      i.castSucc.removeNth w := fun i ↦ funext fun k ↦ by
    simp [X, w, Fin.removeNth]
  conv_lhs => rw [← hXval]
  rw [rep.coboundary_succ_succ_fst m fg X]
  simp only [hinit, hrem]
  simp only [X, mkPair_update_val (LY := LY) m x y,
    LieYamaguti.Representation.coboundaryIZero_mkPair,
    LieYamaguti.Representation.liftDerivOp_mkPair]; rfl

/-- Evaluation of `δ_II(f, g)` in degree `m + 2` on elementary exterior pairs `x_k ∧ y_k`. -/
theorem yamaguti_coboundary_succ_succ_snd_wedgePair (rep : LieYamaguti.Representation LY V) (m : ℕ)
    (fg : LieYamaguti.Cochain R G V (m + 2)) (x y : Fin (m + 2) → G) (z : G) :
    let w : Fin (m + 2) → ⋀[R]^2 G := fun k ↦ LieYamaguti.wedgePair R (x k) (y k)
    (LieYamaguti.Cochain.succSuccEquiv R G V (m + 1) (rep.coboundary (m + 2) fg)).2 w z =
      (-1 : ℤ) ^ (m + 1) •
        (rep.theta (y (Fin.last (m + 1))) z
            ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (Fin.init w)
              (x (Fin.last (m + 1)))) -
          rep.theta (x (Fin.last (m + 1))) z
            ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (Fin.init w)
              (y (Fin.last (m + 1))))) +
      (∑ k : Fin (m + 2), (-1 : ℤ) ^ k.val • rep.derivOp (x k) (y k)
        ((LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (k.removeNth w) z)) +
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
        (LieYamaguti.Cochain.succSuccEquiv R G V m fg).2
          (Function.update (i.castSucc.removeNth w) j
            (LieYamaguti.wedgePair R (LY.triple (x i.castSucc) (y i.castSucc) (x j.succ))
                (y j.succ) +
              LieYamaguti.wedgePair R (x j.succ)
                (LY.triple (x i.castSucc) (y i.castSucc) (y j.succ)))) z) +
      ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k.val + 1) •
        (LieYamaguti.Cochain.succSuccEquiv R G V m fg).2 (k.removeNth w)
          (LY.triple (x k) (y k) z) := by
  intro w
  let X : Fin (m + 2) → LieYamaguti.LeftLeibnizWedge LY :=
    fun k ↦ LieYamaguti.LeftLeibnizWedge.mkPair LY (x k) (y k)
  have hXval : (fun k ↦ (X k).val) = w := funext fun _ ↦ LieYamaguti.LeftLeibnizWedge.mkPair_val ..
  have hinit : (fun i ↦ (Fin.init X i).val) = Fin.init w :=
    funext fun _ ↦ LieYamaguti.LeftLeibnizWedge.mkPair_val ..
  have hrem : ∀ i : Fin (m + 1), (fun k ↦ (i.castSucc.removeNth X k).val) =
      i.castSucc.removeNth w := fun i ↦ funext fun k ↦ by simp [X, w, Fin.removeNth]
  have hremove_last : (Fin.last (m + 1)).removeNth w = Fin.init w := by
    ext i; simp [Fin.removeNth, Fin.init]
  conv_lhs => rw [← hXval]
  rw [rep.coboundary_succ_succ_snd m fg X z,
    Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
  simp only [hinit, hrem, hremove_last]
  simp only [X, mkPair_update_val (LY := LY) m x y,
    LieYamaguti.Representation.homBimodule_lact_mkPair,
    LieYamaguti.Representation.homBimodule_ract_mkPair, Fin.val_castSucc, Fin.val_last]
  simp only [pow_succ, mul_neg_one, neg_zsmul, zsmul_add, zsmul_neg, sub_eq_add_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]; abel

/-- Yamaguti's square-zero identity `δ(δ f) = 0` on `1`-cochains. -/
theorem yamaguti_coboundary_sq_one (rep : LieYamaguti.Representation LY V)
    (f : LieYamaguti.Cochain R G V 1) :
    (LieYamaguti.Cochain.succSuccEquiv R G V 1 (rep.coboundary 2 (rep.coboundary 1 f))).1 = 0 ∧
      (LieYamaguti.Cochain.succSuccEquiv R G V 1 (rep.coboundary 2 (rep.coboundary 1 f))).2 = 0 :=
  by rw [rep.coboundary_coboundary_apply 1 f, map_zero]; exact ⟨rfl, rfl⟩

/-- Yamaguti's square-zero identity `δ(δ(f, g)) = 0` for all `p`-cochains with `p ≥ 2`. -/
theorem yamaguti_coboundary_sq_ge_two (rep : LieYamaguti.Representation LY V) (m : ℕ)
    (fg : LieYamaguti.Cochain R G V (m + 2)) :
    (LieYamaguti.Cochain.succSuccEquiv R G V (m + 2)
        (rep.coboundary (m + 3) (rep.coboundary (m + 2) fg))).1 = 0 ∧
      (LieYamaguti.Cochain.succSuccEquiv R G V (m + 2)
        (rep.coboundary (m + 3) (rep.coboundary (m + 2) fg))).2 = 0 := by
  rw [rep.coboundary_coboundary_apply (m + 2) fg, map_zero]; exact ⟨rfl, rfl⟩

/-- Characterization of `p`-cocycles `Z^p_{LieY}(G, V)`. -/
theorem mem_yamaguti_cocycles_iff (rep : LieYamaguti.Representation LY V) (p : ℕ)
    (c : LieYamaguti.Cochain R G V p) : c ∈ rep.cocycles p ↔ rep.coboundary p c = 0 :=
  rep.mem_cocycles_iff c

/-- Characterization of `(p + 1)`-coboundaries `B^{p+1}_{LieY}(G, V)` as images under `δ^p`. -/
theorem mem_yamaguti_coboundaries_iff (rep : LieYamaguti.Representation LY V) (p : ℕ)
    (c : LieYamaguti.Cochain R G V (p + 1)) :
    c ∈ rep.coboundaries (p + 1) ↔ ∃ hs : LieYamaguti.Cochain R G V p, rep.coboundary p hs = c := by
  rw [rep.coboundaries_succ]; exact LinearMap.mem_range

/-- Quotient characterization of the Yamaguti cohomology class in `H^p_{LieY}(G, V) = Z^p / B^p`. -/
theorem yamaguti_mkCohomology_eq_zero_iff (rep : LieYamaguti.Representation LY V) (p : ℕ)
    (z : rep.cocycles p) : rep.mkCohomology p z = 0 ↔ z.1 ∈ rep.coboundaries p :=
  rep.mkCohomology_eq_zero_iff p z

end YamagutiCohomology

/-! ### 5. Center, Derived Ideal, Actions, Relative Rota-Baxter Operators, and Nijenhuis Lifts -/

section ActionsAndRBO

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
  {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Repaired three-slot characterization of `C(G)` using conjunction on both ternary slots. -/
theorem center_mem_iff (LY : LieYamaguti.Algebra R G) (x : G) :
    x ∈ LY.center ↔
      (∀ y : G, LY.bracket x y = 0) ∧ (∀ y z : G, LY.triple x y z = 0) ∧
        (∀ y z : G, LY.triple y z x = 0) :=
  LY.mem_center_iff

/-- Repaired characterization of the derived ideal `G¹ = span [G, G] + span {G, G, G}`. -/
theorem derived_eq_sup_span (LY : LieYamaguti.Algebra R G) :
    LY.derived.toSubmodule =
      Submodule.span R (Set.range fun p : G × G ↦ LY.bracket p.1 p.2) ⊔
        Submodule.span R (Set.range fun p : G × G × G ↦ LY.triple p.1 p.2.1 p.2.2) :=
  LY.derived_toSubmodule

/-- Center-landing and bracket-annihilation conditions for an action `act` of `LYG` on `LYH`. -/
theorem lieYamagutiAction_defining_conditions (act : LieYamaguti.Action LYG LYH) :
    (∀ (x : G) (u : H), act.rho x u ∈ LYH.center) ∧
    (∀ (x y : G) (u : H), act.theta x y u ∈ LYH.center) ∧
    (∀ (x : G) (u v : H), act.rho x (LYH.bracket u v) = 0) ∧
    (∀ (x y : G) (u v : H), act.theta x y (LYH.bracket u v) = 0) ∧
    (∀ (x : G) (u v w : H), act.rho x (LYH.triple u v w) = 0) ∧
    (∀ (x y : G) (u v w : H), act.theta x y (LYH.triple u v w) = 0) :=
  ⟨act.rho_mem_center, act.theta_mem_center, act.rho_bracket_eq_zero, act.theta_bracket_eq_zero,
    act.rho_triple_eq_zero, act.theta_triple_eq_zero⟩

/-- Deduced properties of `D(x, y)` for an action: `D(x, y) u ∈ C(H)` and annihilates brackets. -/
theorem lieYamagutiAction_derivOp_properties (act : LieYamaguti.Action LYG LYH)
    (x y : G) (u v w : H) :
    act.derivOp x y u ∈ LYH.center ∧
      act.derivOp x y (LYH.bracket u v) = 0 ∧ act.derivOp x y (LYH.triple u v w) = 0 :=
  ⟨act.derivOp_mem_center x y u, act.derivOp_bracket_eq_zero x y u v,
    act.derivOp_triple_eq_zero x y u v w⟩

/-- Every bijective Lie-Yamaguti algebra homomorphism upgrades to a `LieYamaguti.Equiv`. -/
noncomputable def lieYamagutiEquivOfBijective (φ : LieYamaguti.Hom LYG LYH)
    (hφ : Function.Bijective φ) : LieYamaguti.Equiv LYG LYH :=
  { LinearEquiv.ofBijective φ.toLinearMap hφ with
    map_bracket' := φ.map_bracket, map_triple' := φ.map_triple }
theorem lieYamagutiEquivOfBijective_def (φ : LieYamaguti.Hom LYG LYH)
    (hφ : Function.Bijective φ) :
    (lieYamagutiEquivOfBijective φ hφ : G ≃ₗ[R] H) =
      LinearEquiv.ofBijective φ.toLinearMap hφ := by rfl
@[simp] theorem lieYamagutiEquivOfBijective_apply (φ : LieYamaguti.Hom LYG LYH)
    (hφ : Function.Bijective φ) (x : G) : lieYamagutiEquivOfBijective φ hφ x = φ x := by rfl

/-- A Lie-Yamaguti algebra homomorphism is an isomorphism if and only if it is bijective. -/
theorem exists_lieYamagutiEquiv_iff_bijective (φ : LieYamaguti.Hom LYG LYH) :
    (∃ e : LieYamaguti.Equiv LYG LYH, e.toHom = φ) ↔ Function.Bijective φ := by
  constructor
  · rintro ⟨e, rfl⟩; rw [e.coe_toHom]; exact (e : G ≃ₗ[R] H).bijective
  · intro hφ; exact ⟨lieYamagutiEquivOfBijective φ hφ, by
      ext x; rw [LieYamaguti.Equiv.toHom_apply, lieYamagutiEquivOfBijective_apply]⟩

/-- Exact weight-`1` characterization of a relative Rota-Baxter operator `T : H →ₗ[R] G`. -/
theorem isRelativeRotaBaxterOp_one_iff (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T ↔
      (∀ u v : H, LYG.bracket (T u) (T v) =
        T (act.rho (T u) v - act.rho (T v) u + LYH.bracket u v)) ∧
      (∀ u v w : H, LYG.triple (T u) (T v) (T w) =
        T (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u -
          act.theta (T u) (T w) v + LYH.triple u v w)) := by
  simp [LieYamaguti.isRelativeRotaBaxterOp_iff]

/-- Every homomorphism of relative Rota-Baxter operators with bijective components upgrades to
`LieYamaguti.RBOEquiv`. -/
noncomputable def rboEquivOfBijective {act : LieYamaguti.Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : LieYamaguti.RBOHom act T' T)
    (hG : Function.Bijective φ.psiG) (hH : Function.Bijective φ.psiH) :
    LieYamaguti.RBOEquiv act T' T :=
  LieYamaguti.RBOEquiv.ofBijective φ hG hH
theorem rboEquivOfBijective_def {act : LieYamaguti.Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : LieYamaguti.RBOHom act T' T)
    (hG : Function.Bijective φ.psiG) (hH : Function.Bijective φ.psiH) :
    rboEquivOfBijective φ hG hH = LieYamaguti.RBOEquiv.ofBijective φ hG hH := by rfl
@[simp] theorem rboEquivOfBijective_toRBOHom {act : LieYamaguti.Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : LieYamaguti.RBOHom act T' T)
    (hG : Function.Bijective φ.psiG) (hH : Function.Bijective φ.psiH) :
    (rboEquivOfBijective φ hG hH).toRBOHom = φ :=
  LieYamaguti.RBOEquiv.toRBOHom_ofBijective φ hG hH

/-- Characterization of relative Rota-Baxter operator isomorphisms via bijective components. -/
theorem exists_rboEquiv_iff_bijective {act : LieYamaguti.Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : LieYamaguti.RBOHom act T' T) :
    (∃ e : LieYamaguti.RBOEquiv act T' T, e.toRBOHom = φ) ↔
      Function.Bijective φ.psiG ∧ Function.Bijective φ.psiH := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [e.toRBOHom_psiG, e.toRBOHom_psiH, e.psiG.coe_toHom, e.psiH.coe_toHom]
    exact ⟨(e.psiG : G ≃ₗ[R] G).bijective, (e.psiH : H ≃ₗ[R] H).bijective⟩
  · rintro ⟨hG, hH⟩; exact ⟨rboEquivOfBijective φ hG hH, rboEquivOfBijective_toRBOHom φ hG hH⟩

/-- If `(ψ_G, ψ_H)` is a homomorphism from `T'` to `T`, then `ψ_H` intertwines `D(x, y)`. -/
theorem rboHom_map_derivOp {act : LieYamaguti.Action LYG LYH} {T' T : H →ₗ[R] G}
    (φ : LieYamaguti.RBOHom act T' T) (x y : G) (u : H) :
    φ.psiH (act.derivOp x y u) = act.derivOp (φ.psiG x) (φ.psiG y) (φ.psiH u) :=
  φ.map_derivOp x y u

/-- Semidirect Lie-Yamaguti algebra `G ⋉_{ρ,θ} H`: explicit binary and ternary bracket formulas. -/
theorem semidirectLieYamaguti_brackets (act : LieYamaguti.Action LYG LYH) :
    ∃ LY : LieYamaguti.Algebra R (G × H),
      (∀ (x y : G) (u v : H), LY.bracket (x, u) (y, v) =
        (LYG.bracket x y, act.rho x v - act.rho y u + LYH.bracket u v)) ∧
      (∀ (x y z : G) (u v w : H), LY.triple (x, u) (y, v) (z, w) =
        (LYG.triple x y z,
          act.derivOp x y w + act.theta y z u - act.theta x z v + LYH.triple u v w)) :=
  ⟨act.semidirect, fun x y u v ↦ act.semidirect_bracket_apply (x, u) (y, v),
    fun x y z u v w ↦ act.semidirect_triple_apply (x, u) (y, v) (z, w)⟩

/-- Graph characterization: `T : H →ₗ[R] G` is a weight-`1` relative Rota-Baxter operator iff
`Gr(T)` is a subalgebra of `act.semidirect`. -/
theorem isRelativeRotaBaxterOp_one_iff_graph_subalgebra (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T ↔
      ∃ S : LieYamaguti.Subalgebra act.semidirect,
        (S : Set (G × H)) = {p | ∃ u : H, p = (T u, u)} := by
  have hset : ((act.graphSubmodule T : Submodule R (G × H)) : Set (G × H)) =
      {p | ∃ u : H, p = (T u, u)} := by
    ext p; change p ∈ act.graphSubmodule T ↔ ∃ u : H, p = (T u, u)
    rw [act.mem_graphSubmodule]
    exact ⟨fun hp ↦ ⟨p.2, Prod.ext hp rfl⟩, fun ⟨u, hu⟩ ↦ by rw [hu]⟩
  rw [LieYamaguti.isRelativeRotaBaxterOp_one_iff_graphSubmodule]; constructor
  · rintro ⟨hbr, htr⟩
    exact ⟨{ toSubmodule := act.graphSubmodule T
             bracket_mem' := fun hp hq ↦ hbr _ hp _ hq
             triple_mem' := fun hp hq hr ↦ htr _ hp _ hq _ hr }, hset⟩
  · rintro ⟨S, hS⟩
    have hmem : ∀ p, p ∈ act.graphSubmodule T ↔ p ∈ S := fun p ↦ by
      change p ∈ (act.graphSubmodule T : Set _) ↔ p ∈ (S : Set _); rw [hset, hS]
    exact ⟨fun p hp q hq ↦ (hmem _).mpr (S.bracket_mem ((hmem p).mp hp) ((hmem q).mp hq)),
      fun p hp q hq r hr ↦
        (hmem _).mpr (S.triple_mem ((hmem p).mp hp) ((hmem q).mp hq) ((hmem r).mp hr))⟩

/-- Characterization of Nijenhuis operators `N` on a Lie-Yamaguti algebra `LY`. -/
theorem isNijenhuisOp_characterization (LY : LieYamaguti.Algebra R G) (N : Module.End R G) :
    LieYamaguti.IsNijenhuisOp LY N ↔
      (∀ x y : G, LY.bracket (N x) (N y) =
        N (LY.bracket (N x) y + LY.bracket x (N y) - N (LY.bracket x y))) ∧
      (∀ x y z : G, LY.triple (N x) (N y) (N z) =
        N (LY.triple (N x) (N y) z + LY.triple (N x) y (N z) + LY.triple x (N y) (N z) -
          N (LY.triple (N x) y z + LY.triple x (N y) z + LY.triple x y (N z)) +
          N (N (LY.triple x y z)))) :=
  LieYamaguti.isNijenhuisOp_iff LY N

/-- Repaired block-matrix endomorphism `[[-Id, T], [0, 0]]` on `G × H`. -/
def repairedNijenhuisLift (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    Module.End R (G × H) := act.nijenhuisLift 1 T
theorem repairedNijenhuisLift_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    repairedNijenhuisLift act T = act.nijenhuisLift 1 T := by rfl
@[simp] theorem repairedNijenhuisLift_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (p : G × H) : repairedNijenhuisLift act T p = (-p.1 + T p.2, 0) := by
  simp [repairedNijenhuisLift_def]

/-- `T : H →ₗ[R] G` is a weight-`1` relative Rota-Baxter operator iff `repairedNijenhuisLift act T`
is a Nijenhuis operator on `act.semidirect`. -/
theorem isRelativeRotaBaxterOp_one_iff_isNijenhuisOp_repairedLift
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T ↔
      LieYamaguti.IsNijenhuisOp act.semidirect (repairedNijenhuisLift act T) :=
  (LieYamaguti.isNijenhuisOp_nijenhuisLift_iff act 1 T).symm

/-- Positive block-matrix endomorphism `[[Id, T], [0, 0]]` on `G × H`. -/
def positiveNijenhuisLift (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    Module.End R (G × H) := act.positiveNijenhuisLift T
theorem positiveNijenhuisLift_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    positiveNijenhuisLift act T = act.positiveNijenhuisLift T := by rfl
@[simp] theorem positiveNijenhuisLift_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (p : G × H) : positiveNijenhuisLift act T p = (p.1 + T p.2, 0) := by
  simp [positiveNijenhuisLift_def]

/-- When `LYH` is abelian, `positiveNijenhuisLift` (`[[Id, T], [0, 0]]`) is also a Nijenhuis
operator if and only if `T` is a relative Rota-Baxter operator of weight `1`. -/
theorem isRelativeRotaBaxterOp_one_iff_isNijenhuisOp_positiveLift_of_isAbelian
    (act : LieYamaguti.Action LYG LYH) (hH : LYH.IsAbelian) (T : H →ₗ[R] G) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T ↔
      LieYamaguti.IsNijenhuisOp act.semidirect (positiveNijenhuisLift act T) :=
  (LieYamaguti.isNijenhuisOp_positiveNijenhuisLift_iff_of_isAbelian act hH 1 T).symm

end ActionsAndRBO

/-! ### 6. Adjoint Action Equivalence, Projection Criterion, and 4D Non-Lie Example -/

section ProjectionAndFourDimExample

variable {R : Type u} [CommRing R]

/-- The adjoint representation `(G; ad, R)` satisfies the action axioms on `LY` if and only if the
derived ideal lies in the center (`LY.derived ≤ LY.center`). -/
theorem adjoint_is_action_iff_derived_le_center {G : Type v} [AddCommGroup G] [Module R G]
    (LY : LieYamaguti.Algebra R G) :
    ((∀ x u : G, (LieYamaguti.Representation.adjoint LY).rho x u ∈ LY.center) ∧
      (∀ x y u : G, (LieYamaguti.Representation.adjoint LY).theta x y u ∈ LY.center) ∧
      (∀ x u v : G, (LieYamaguti.Representation.adjoint LY).rho x (LY.bracket u v) = 0) ∧
      (∀ x y u v : G, (LieYamaguti.Representation.adjoint LY).theta x y (LY.bracket u v) = 0) ∧
      (∀ x u v w : G, (LieYamaguti.Representation.adjoint LY).rho x (LY.triple u v w) = 0) ∧
      (∀ x y u v w : G, (LieYamaguti.Representation.adjoint LY).theta x y (LY.triple u v w) = 0)) ↔
      LY.derived ≤ LY.center := by
  constructor
  · rintro ⟨hrho, htheta, _, _, _, _⟩
    rw [LY.derived_le_iff]
    exact ⟨fun x y ↦ by simpa using hrho x y, fun x y z ↦ by simpa using htheta y z x⟩
  · intro h; let act := LieYamaguti.Action.adjointAction h
    have h1 := act.rho_mem_center; have h2 := act.theta_mem_center
    have h3 := act.rho_bracket_eq_zero; have h4 := act.theta_bracket_eq_zero
    have h5 := act.rho_triple_eq_zero; have h6 := act.theta_triple_eq_zero
    simp only [act, LieYamaguti.Action.adjointAction_rho_apply,
      LieYamaguti.Action.adjointAction_theta_apply] at h1 h2 h3 h4 h5 h6
    simpa only [LieYamaguti.Representation.adjoint_rho_apply,
      LieYamaguti.Representation.adjoint_theta_apply] using ⟨h1, h2, h3, h4, h5, h6⟩

/-- If `G = T_sub ⊕ S` and `LY.derived.toSubmodule ≤ T_sub`, then `LY.derived ∩ S = 0` holds
automatically. -/
theorem disjoint_derived_of_le_complement {G : Type v} [AddCommGroup G] [Module R G]
    {LY : LieYamaguti.Algebra R G} {S : LieYamaguti.Subalgebra LY} {T_sub : Submodule R G}
    (hCompl : IsCompl T_sub S.toSubmodule) (hder : LY.derived.toSubmodule ≤ T_sub) :
    LY.derived.toSubmodule ⊓ S.toSubmodule = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_right S.toSubmodule hder).trans hCompl.disjoint.le_bot)

/-- Repaired complementary projection criterion: if `LY.derived ≤ LY.center`, `S` is an abelian
subalgebra of `LY`, `T_sub` is a complementary submodule (`G = T_sub ⊕ S`), and
`LY.derived.toSubmodule ≤ T_sub`, then `S.toSubmodule.projection T_sub hCompl.symm` is a weight-`1`
relative Rota-Baxter operator on `LY` with respect to the adjoint action. -/
theorem isRelativeRotaBaxterOp_projection_of_isCompl {G : Type v} [AddCommGroup G] [Module R G]
    {LY : LieYamaguti.Algebra R G} {S : LieYamaguti.Subalgebra LY} {T_sub : Submodule R G}
    (hder_center : LY.derived ≤ LY.center) (hS : S.IsAbelian)
    (hCompl : IsCompl T_sub S.toSubmodule) (hder : LY.derived.toSubmodule ≤ T_sub) :
    LieYamaguti.IsRelativeRotaBaxterOp (LieYamaguti.Action.adjointAction hder_center) 1
      (S.toSubmodule.projection T_sub hCompl.symm) := by
  set P := S.toSubmodule.projection T_sub hCompl.symm
  have hP_ker : ∀ x : G, x ∈ LY.derived.toSubmodule → P x = 0 := fun x hx ↦
    Submodule.projection_apply_of_mem_right hCompl.symm (hder hx)
  have hP_mem : ∀ x : G, P x ∈ S := fun x ↦ Submodule.projection_apply_mem hCompl.symm x
  have hS' := S.isAbelian_iff.mp hS
  rw [isRelativeRotaBaxterOp_one_iff]; refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · rw [hS'.1 (P u) (hP_mem u) (P v) (hP_mem v), LieYamaguti.Action.adjointAction_rho_apply,
      LieYamaguti.Action.adjointAction_rho_apply]; symm
    exact hP_ker _ (Submodule.add_mem _ (Submodule.sub_mem _ (LY.bracket_mem_derived (P u) v)
      (LY.bracket_mem_derived (P v) u)) (LY.bracket_mem_derived u v))
  · rw [hS'.2 (P u) (hP_mem u) (P v) (hP_mem v) (P w) (hP_mem w),
      LieYamaguti.Action.adjointAction_derivOp_apply, LieYamaguti.Action.adjointAction_theta_apply,
      LieYamaguti.Action.adjointAction_theta_apply]; symm
    exact hP_ker _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (LY.triple_mem_derived (P u) (P v) w)
        (LY.triple_mem_derived u (P v) (P w)))
      (LY.triple_mem_derived v (P u) (P w))) (LY.triple_mem_derived u v w))

section FourDimWitness

open LieYamaguti (FourDimNonLie)
open LieYamaguti.FourDimNonLie (e₁ e₂ e₃ e₄)

variable (R)

/-- Nonzero basis brackets `[e₁, e₂] = 2 e₄` and `{e₁, e₂, e₁} = e₄` on `FourDimNonLie R`. -/
theorem fourDim_basis_brackets :
    (FourDimNonLie.algebra R).bracket (e₁ : FourDimNonLie R) e₂ = (2 : R) • e₄ ∧
    (FourDimNonLie.algebra R).triple (e₁ : FourDimNonLie R) e₂ e₁ = e₄ :=
  ⟨by ext <;> simp, by ext <;> simp⟩

/-- Over every commutative ring `R`, `span_R {e₃, e₄} ≤ (FourDimNonLie.algebra R).center`. -/
theorem fourDim_span_e3_e4_le_center :
    Submodule.span R ({(e₃ : FourDimNonLie R), e₄} : Set (FourDimNonLie R)) ≤
      (FourDimNonLie.algebra R).center.toSubmodule := by
  rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl
  · change e₃ ∈ (FourDimNonLie.algebra R).center; rw [(FourDimNonLie.algebra R).mem_center_iff]
    refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> (ext <;> simp)
  · change e₄ ∈ (FourDimNonLie.algebra R).center; rw [(FourDimNonLie.algebra R).mem_center_iff]
    refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> (ext <;> simp)

/-- When `2` is a non-zero-divisor in `R`, the center of `FourDimNonLie R` is `span_R {e₃, e₄}`. -/
theorem fourDim_center_eq_span_e3_e4 (h2 : ∀ r : R, 2 * r = 0 → r = 0) :
    (FourDimNonLie.algebra R).center.toSubmodule =
      Submodule.span R ({(e₃ : FourDimNonLie R), e₄} : Set (FourDimNonLie R)) := by
  apply le_antisymm _ (fourDim_span_e3_e4_le_center R); intro x hx
  rw [LieYamaguti.Ideal.mem_toSubmodule, FourDimNonLie.mem_center_iff h2] at hx
  have hx_eq : x = x.c₃ • (e₃ : FourDimNonLie R) + x.c₄ • e₄ := by ext <;> simp [hx.1, hx.2]
  rw [hx_eq]; exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Over every commutative ring `R`, the derived ideal of `FourDimNonLie R` equals `span_R {e₄}`. -/
theorem fourDim_derived_eq_span_e4 :
    (FourDimNonLie.algebra R).derived.toSubmodule =
      Submodule.span R ({(e₄ : FourDimNonLie R)} : Set (FourDimNonLie R)) := by
  apply le_antisymm
  · rw [(FourDimNonLie.algebra R).derived_toSubmodule, sup_le_iff, Submodule.span_le,
      Submodule.span_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨x, y⟩, rfl⟩; dsimp only
      have heq : (FourDimNonLie.algebra R).bracket x y =
          (2 * (x.c₁ * y.c₂ - x.c₂ * y.c₁)) • (e₄ : FourDimNonLie R) := by ext <;> simp
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rintro _ ⟨⟨x, y, z⟩, rfl⟩; dsimp only
      have heq : (FourDimNonLie.algebra R).triple x y z =
          ((x.c₁ * y.c₂ - x.c₂ * y.c₁) * z.c₁) • (e₄ : FourDimNonLie R) := by ext <;> simp
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LieYamaguti.Ideal.mem_toSubmodule,
      ← (fourDim_basis_brackets R).2]
    exact (FourDimNonLie.algebra R).triple_mem_derived e₁ e₂ e₁

/-- Over every commutative ring `R`,
`(FourDimNonLie.algebra R).derived ≤ (FourDimNonLie.algebra R).center`. -/
theorem fourDim_derived_le_center :
    (FourDimNonLie.algebra R).derived ≤ (FourDimNonLie.algebra R).center :=
  FourDimNonLie.derived_le_center

/-- Adjoint action `(ad, R)` of `FourDimNonLie R` on itself. -/
def fourDimSelfAction : LieYamaguti.Action (FourDimNonLie.algebra R) (FourDimNonLie.algebra R) :=
  LieYamaguti.Action.adjointAction (fourDim_derived_le_center R)
theorem fourDimSelfAction_def :
    fourDimSelfAction R = LieYamaguti.Action.adjointAction (fourDim_derived_le_center R) := by rfl
@[simp] theorem fourDimSelfAction_rho_apply (x y : FourDimNonLie R) :
    (fourDimSelfAction R).rho x y = (FourDimNonLie.algebra R).bracket x y :=
  LieYamaguti.Action.adjointAction_rho_apply (fourDim_derived_le_center R) x y
@[simp] theorem fourDimSelfAction_theta_apply (x y z : FourDimNonLie R) :
    (fourDimSelfAction R).theta x y z = (FourDimNonLie.algebra R).triple z x y :=
  LieYamaguti.Action.adjointAction_theta_apply (fourDim_derived_le_center R) x y z
@[simp] theorem fourDimSelfAction_derivOp_apply (x y z : FourDimNonLie R) :
    (fourDimSelfAction R).derivOp x y z = (FourDimNonLie.algebra R).triple x y z :=
  LieYamaguti.Action.adjointAction_derivOp_apply (fourDim_derived_le_center R) x y z

/-- Repaired abelian subalgebra `span_R {e₁, e₃}` (`c₂ = 0` and `c₄ = 0`) of `FourDimNonLie R`. -/
def fourDimE1E3Subalgebra : LieYamaguti.Subalgebra (FourDimNonLie.algebra R) where
  toSubmodule :=
    { carrier := {x : FourDimNonLie R | x.c₂ = 0 ∧ x.c₄ = 0}, zero_mem' := ⟨by simp, by simp⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  bracket_mem' hx hy := ⟨by simp, by simp [hx.1, hy.1]⟩
  triple_mem' hx hy _ := ⟨by simp, by simp [hx.1, hy.1]⟩
theorem fourDimE1E3Subalgebra_def (x : FourDimNonLie R) :
    x ∈ fourDimE1E3Subalgebra R ↔ x.c₂ = 0 ∧ x.c₄ = 0 := by
  rw [← LieYamaguti.Subalgebra.mem_toSubmodule]; rfl
@[simp] theorem mem_fourDimE1E3Subalgebra_iff (x : FourDimNonLie R) :
    x ∈ fourDimE1E3Subalgebra R ↔ x.c₂ = 0 ∧ x.c₄ = 0 := fourDimE1E3Subalgebra_def R x

/-- `fourDimE1E3Subalgebra R` is spanned by `{e₁, e₃}` and is abelian. -/
theorem fourDimE1E3Subalgebra_eq_span_and_isAbelian :
    (fourDimE1E3Subalgebra R).toSubmodule =
      Submodule.span R ({(e₁ : FourDimNonLie R), e₃} : Set (FourDimNonLie R)) ∧
    (fourDimE1E3Subalgebra R).IsAbelian := by
  refine ⟨le_antisymm ?_ ?_, (fourDimE1E3Subalgebra R).isAbelian_iff.mpr ⟨fun x hx y hy ↦ ?_,
    fun x hx y hy _ _ ↦ ?_⟩⟩
  · rintro x ⟨hc2, hc4⟩
    rw [show x = x.c₁ • (e₁ : FourDimNonLie R) + x.c₃ • e₃ by ext <;> simp [hc2, hc4]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rw [mem_fourDimE1E3Subalgebra_iff] at hx hy; ext <;> simp [hx.1, hy.1]
  · rw [mem_fourDimE1E3Subalgebra_iff] at hx hy; ext <;> simp [hx.1, hy.1]

/-- Complementary submodule `span_R {e₂, e₄}` (`c₁ = 0` and `c₃ = 0`) containing `derived`. -/
def fourDimE2E4Complement : Submodule R (FourDimNonLie R) where
  carrier := {x : FourDimNonLie R | x.c₁ = 0 ∧ x.c₃ = 0}; zero_mem' := ⟨by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
theorem fourDimE2E4Complement_def (x : FourDimNonLie R) :
    x ∈ fourDimE2E4Complement R ↔ x.c₁ = 0 ∧ x.c₃ = 0 := by rfl
@[simp] theorem mem_fourDimE2E4Complement_iff (x : FourDimNonLie R) :
    x ∈ fourDimE2E4Complement R ↔ x.c₁ = 0 ∧ x.c₃ = 0 := by rfl

/-- Direct sum `FourDimNonLie R = span {e₂, e₄} ⊕ span {e₁, e₃}` and `derived ≤ span {e₂, e₄}`. -/
theorem fourDim_isCompl_e2e4_e1e3 :
    IsCompl (fourDimE2E4Complement R) (fourDimE1E3Subalgebra R).toSubmodule ∧
      (FourDimNonLie.algebra R).derived.toSubmodule ≤ fourDimE2E4Complement R := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]; intro x hx hy
    rw [LieYamaguti.Subalgebra.mem_toSubmodule, mem_fourDimE1E3Subalgebra_iff] at hy
    ext <;> simp [hx.1, hx.2, hy.1, hy.2]
  · rw [codisjoint_iff_le_sup]; intro x _
    rw [show x = (⟨0, x.c₂, 0, x.c₄⟩ : FourDimNonLie R) + ⟨x.c₁, 0, x.c₃, 0⟩ by ext <;> simp]
    exact Submodule.add_mem_sup ⟨rfl, rfl⟩ ((mem_fourDimE1E3Subalgebra_iff R _).mpr ⟨rfl, rfl⟩)
  · rw [fourDim_derived_eq_span_e4, Submodule.span_singleton_le_iff_mem]; exact ⟨by simp, by simp⟩

/-- Weight-`1` relative Rota-Baxter projection `P(x) = (x.c₁, 0, x.c₃, 0)` on `FourDimNonLie R`. -/
noncomputable def fourDimProjectionRBO : FourDimNonLie R →ₗ[R] FourDimNonLie R :=
  (fourDimE1E3Subalgebra R).toSubmodule.projection (fourDimE2E4Complement R)
    (fourDim_isCompl_e2e4_e1e3 R).1.symm
theorem fourDimProjectionRBO_def :
    fourDimProjectionRBO R = (fourDimE1E3Subalgebra R).toSubmodule.projection
      (fourDimE2E4Complement R) (fourDim_isCompl_e2e4_e1e3 R).1.symm := by rfl
@[simp] theorem fourDimProjectionRBO_apply (x : FourDimNonLie R) :
    fourDimProjectionRBO R x = ⟨x.c₁, 0, x.c₃, 0⟩ := by
  conv_lhs => rw [show x = (⟨x.c₁, 0, x.c₃, 0⟩ : FourDimNonLie R) + ⟨0, x.c₂, 0, x.c₄⟩ by
    ext <;> simp]
  rw [map_add, fourDimProjectionRBO_def,
    Submodule.projection_apply_of_mem_left _ ((mem_fourDimE1E3Subalgebra_iff R _).mpr ⟨rfl, rfl⟩),
    Submodule.projection_apply_of_mem_right _ (show (⟨0, x.c₂, 0, x.c₄⟩ : FourDimNonLie R) ∈
      fourDimE2E4Complement R from ⟨rfl, rfl⟩), add_zero]

/-- Basis values `P(e₁) = e₁`, `P(e₂) = 0`, `P(e₃) = e₃`, `P(e₄) = 0` of `fourDimProjectionRBO`. -/
theorem fourDimProjectionRBO_basis :
    fourDimProjectionRBO R e₁ = e₁ ∧ fourDimProjectionRBO R e₂ = 0 ∧
    fourDimProjectionRBO R e₃ = e₃ ∧ fourDimProjectionRBO R e₄ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp)

/-- `fourDimProjectionRBO R` is a weight-`1` relative Rota-Baxter operator on `FourDimNonLie R`. -/
theorem fourDimProjectionRBO_isRelativeRotaBaxterOp :
    LieYamaguti.IsRelativeRotaBaxterOp (fourDimSelfAction R) 1 (fourDimProjectionRBO R) :=
  isRelativeRotaBaxterOp_projection_of_isCompl (fourDim_derived_le_center R)
    (fourDimE1E3Subalgebra_eq_span_and_isAbelian R).2
    (fourDim_isCompl_e2e4_e1e3 R).1 (fourDim_isCompl_e2e4_e1e3 R).2

/-- Non-vanishing of `fourDimProjectionRBO R` over any nontrivial commutative ring. -/
theorem fourDimProjectionRBO_ne_zero [Nontrivial R] : fourDimProjectionRBO R ≠ 0 := fun h ↦ by
  have he1 := congrArg (fun x : FourDimNonLie R ↦ x.c₁) (LinearMap.congr_fun h e₁); simp at he1

/-- Second repaired abelian subalgebra `span_R {e₂, e₃}` (`c₁ = 0` and `c₄ = 0`). -/
def fourDimE2E3Subalgebra : LieYamaguti.Subalgebra (FourDimNonLie.algebra R) where
  toSubmodule :=
    { carrier := {x : FourDimNonLie R | x.c₁ = 0 ∧ x.c₄ = 0}, zero_mem' := ⟨by simp, by simp⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  bracket_mem' hx hy := ⟨by simp, by simp [hx.1, hy.1]⟩
  triple_mem' hx hy _ := ⟨by simp, by simp [hx.1, hy.1]⟩
theorem fourDimE2E3Subalgebra_def (x : FourDimNonLie R) :
    x ∈ fourDimE2E3Subalgebra R ↔ x.c₁ = 0 ∧ x.c₄ = 0 := by
  rw [← LieYamaguti.Subalgebra.mem_toSubmodule]; rfl
@[simp] theorem mem_fourDimE2E3Subalgebra_iff (x : FourDimNonLie R) :
    x ∈ fourDimE2E3Subalgebra R ↔ x.c₁ = 0 ∧ x.c₄ = 0 := fourDimE2E3Subalgebra_def R x

/-- Complementary submodule `span_R {e₁, e₄}` (`c₂ = 0` and `c₃ = 0`) containing `derived`. -/
def fourDimE1E4Complement : Submodule R (FourDimNonLie R) where
  carrier := {x : FourDimNonLie R | x.c₂ = 0 ∧ x.c₃ = 0}; zero_mem' := ⟨by simp, by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
theorem fourDimE1E4Complement_def (x : FourDimNonLie R) :
    x ∈ fourDimE1E4Complement R ↔ x.c₂ = 0 ∧ x.c₃ = 0 := by rfl
@[simp] theorem mem_fourDimE1E4Complement_iff (x : FourDimNonLie R) :
    x ∈ fourDimE1E4Complement R ↔ x.c₂ = 0 ∧ x.c₃ = 0 := by rfl

/-- Decomposition `FourDimNonLie R = span {e₁, e₄} ⊕ span {e₂, e₃}` and abelianness. -/
theorem fourDim_isCompl_e1e4_e2e3 :
    (fourDimE2E3Subalgebra R).IsAbelian ∧
      IsCompl (fourDimE1E4Complement R) (fourDimE2E3Subalgebra R).toSubmodule ∧
      (FourDimNonLie.algebra R).derived.toSubmodule ≤ fourDimE1E4Complement R := by
  refine ⟨(fourDimE2E3Subalgebra R).isAbelian_iff.mpr ⟨fun x hx y hy ↦ ?_,
    fun x hx y hy _ _ ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_fourDimE2E3Subalgebra_iff] at hx hy; ext <;> simp [hx.1, hy.1]
  · rw [mem_fourDimE2E3Subalgebra_iff] at hx hy; ext <;> simp [hx.1, hy.1]
  · rw [Submodule.disjoint_def]; intro x hx hy
    rw [LieYamaguti.Subalgebra.mem_toSubmodule, mem_fourDimE2E3Subalgebra_iff] at hy
    ext <;> simp [hx.1, hx.2, hy.1, hy.2]
  · rw [codisjoint_iff_le_sup]; intro x _
    rw [show x = (⟨x.c₁, 0, 0, x.c₄⟩ : FourDimNonLie R) + ⟨0, x.c₂, x.c₃, 0⟩ by ext <;> simp]
    exact Submodule.add_mem_sup ⟨rfl, rfl⟩ ((mem_fourDimE2E3Subalgebra_iff R _).mpr ⟨rfl, rfl⟩)
  · rw [fourDim_derived_eq_span_e4, Submodule.span_singleton_le_iff_mem]; exact ⟨by simp, by simp⟩

/-- Second concrete weight-`1` projection `P'(x) = (0, x.c₂, x.c₃, 0)` on `FourDimNonLie R`. -/
noncomputable def fourDimAltProjectionRBO : FourDimNonLie R →ₗ[R] FourDimNonLie R :=
  (fourDimE2E3Subalgebra R).toSubmodule.projection (fourDimE1E4Complement R)
    (fourDim_isCompl_e1e4_e2e3 R).2.1.symm
theorem fourDimAltProjectionRBO_def :
    fourDimAltProjectionRBO R = (fourDimE2E3Subalgebra R).toSubmodule.projection
      (fourDimE1E4Complement R) (fourDim_isCompl_e1e4_e2e3 R).2.1.symm := by rfl
@[simp] theorem fourDimAltProjectionRBO_apply (x : FourDimNonLie R) :
    fourDimAltProjectionRBO R x = ⟨0, x.c₂, x.c₃, 0⟩ := by
  conv_lhs => rw [show x = (⟨0, x.c₂, x.c₃, 0⟩ : FourDimNonLie R) + ⟨x.c₁, 0, 0, x.c₄⟩ by
    ext <;> simp]
  rw [map_add, fourDimAltProjectionRBO_def,
    Submodule.projection_apply_of_mem_left _ ((mem_fourDimE2E3Subalgebra_iff R _).mpr ⟨rfl, rfl⟩),
    Submodule.projection_apply_of_mem_right _ (show (⟨x.c₁, 0, 0, x.c₄⟩ : FourDimNonLie R) ∈
      fourDimE1E4Complement R from ⟨rfl, rfl⟩), add_zero]

/-- `fourDimAltProjectionRBO R` is also a weight-`1` relative Rota-Baxter operator. -/
theorem fourDimAltProjectionRBO_isRelativeRotaBaxterOp :
    LieYamaguti.IsRelativeRotaBaxterOp (fourDimSelfAction R) 1 (fourDimAltProjectionRBO R) :=
  isRelativeRotaBaxterOp_projection_of_isCompl (fourDim_derived_le_center R)
    (fourDim_isCompl_e1e4_e2e3 R).1
    (fourDim_isCompl_e1e4_e2e3 R).2.1 (fourDim_isCompl_e1e4_e2e3 R).2.2

end FourDimWitness
end ProjectionAndFourDimExample
end Papers.arxiv_2304_06324
