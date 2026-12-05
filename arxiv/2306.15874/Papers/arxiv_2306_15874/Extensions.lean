module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-song Peng, Yi Zhang, "Extending
   structures of Rota-Baxter Lie algebras", arXiv:2306.15874, https://arxiv.org/abs/2306.15874.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15874.UnifiedProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

/-!
# Rota–Baxter Lie Subalgebra Extensions and the Unified-Product Theorem

This module formalizes the extension equivalence relations and unified-product isomorphism theorem
from Section 2 of Xiao-song Peng and Yi Zhang, *"Extending structures of Rota-Baxter Lie
algebras"* (`arXiv:2306.15874v1`). It defines unbundled Rota–Baxter Lie structures on an ambient
module $E$, the stabilization and co-stabilization predicates, the equivalence and cohomology
relations $\equiv$ and $\approx$ on extensions stabilizing a given Rota–Baxter Lie subalgebra
$(\mathfrak{g}, P_{\mathfrak{g}})$, their quotients
$\mathrm{Extd}(E, (\mathfrak{g}, P_{\mathfrak{g}}))$ and
$\mathrm{Extd}'(E, (\mathfrak{g}, P_{\mathfrak{g}}))$, and proves that every Rota–Baxter Lie
algebra structure on $E$ extending $(\mathfrak{g}, P_{\mathfrak{g}})$ over a field is isomorphic
to a unified product $\mathfrak{g} \natural V$ through a linear complement $V$ of $\mathfrak{g}$
in $E$.

## Main declarations

* `Papers.arxiv_2306_15874.LieAlgebraOps`, `Papers.arxiv_2306_15874.IsRotaBaxterLieOps`,
  `Papers.arxiv_2306_15874.RotaBaxterLieOn`, `Papers.arxiv_2306_15874.RotaBaxterLieOn.Space`,
  `Papers.arxiv_2306_15874.RotaBaxterLieOn.ofInstances`,
  `Papers.arxiv_2306_15874.RotaBaxterLieOn.ofInstancesEquiv`,
  `Papers.arxiv_2306_15874.IsSubalgebraExtension`,
  `Papers.arxiv_2306_15874.SubalgebraExtension`: unbundled and bundled weighted Rota–Baxter Lie
  algebra structures on an ambient module $E$ extending $(\mathfrak{g}, P_{\mathfrak{g}})$.
* `Papers.arxiv_2306_15874.complProj`, `Papers.arxiv_2306_15874.complRetract`,
  `Papers.arxiv_2306_15874.Stabilizes`, `Papers.arxiv_2306_15874.Costabilizes`,
  `Papers.arxiv_2306_15874.ExtensionEquiv`,
  `Papers.arxiv_2306_15874.ExtensionCohomologous`,
  `Papers.arxiv_2306_15874.equivalence_extensionEquiv`,
  `Papers.arxiv_2306_15874.equivalence_extensionCohomologous`,
  `Papers.arxiv_2306_15874.Extd`, `Papers.arxiv_2306_15874.ExtdPrime`,
  `Papers.arxiv_2306_15874.extdPrimeToExtd`,
  `Papers.arxiv_2306_15874.extdPrimeToExtd_surjective`: stabilization, co-stabilization,
  equivalence, and cohomology relations on Rota–Baxter Lie algebra extensions and the canonical
  quotient surjection.
* `Papers.arxiv_2306_15874.extendingMapsOfComplement`,
  `Papers.arxiv_2306_15874.extendingStructureOfComplement`,
  `Papers.arxiv_2306_15874.unifiedProductEquivOfComplement`,
  `Papers.arxiv_2306_15874.exists_extendingStructure_iso_of_extension`,
  `Papers.arxiv_2306_15874.exists_extendingStructure_iso_of_subalgebra`,
  `Papers.arxiv_2306_15874.exists_extendingStructure_iso_of_lieSubalgebra`,
  `Papers.arxiv_2306_15874.isComplLinearEquiv`,
  `Papers.arxiv_2306_15874.extensionOfIsCompl`,
  `Papers.arxiv_2306_15874.unifiedProductEquivExtensionOfIsCompl`,
  `Papers.arxiv_2306_15874.extendingStructureOfIsCompl`,
  `Papers.arxiv_2306_15874.extensionOfIsCompl_extendingStructureOfIsCompl`: constructive,
  fixed-complement, and existential forms of the unified-product isomorphism theorem for
  Rota–Baxter Lie subalgebras.
* `Papers.arxiv_2306_15874.affineLineTranslationSubalgebra`,
  `Papers.arxiv_2306_15874.affineLineDilationSubmodule`,
  `Papers.arxiv_2306_15874.affineLineIsCompl`,
  `Papers.arxiv_2306_15874.affineLineExtendingStructure`,
  `Papers.arxiv_2306_15874.affineLineUnifiedProduct_nonabelian`: concrete non-abelian
  2-dimensional Rota–Baxter Lie algebra extension witness on `TauCeti.LieAlgebra.AffineLine ℚ`.

## Source correspondence

* `main.tex` (Section 2):
  * Definition (`main.tex`, lines 296–305): `Stabilizes`, `Costabilizes`.
  * Definition 2.6 and following remark: `ExtensionEquiv`,
    `ExtensionCohomologous`, `equivalence_extensionEquiv`, `equivalence_extensionCohomologous`,
    `Extd`, `ExtdPrime`, `extdPrimeToExtd`, `extdPrimeToExtd_surjective`.
  * Theorem 2.11 and following remark: `extendingMapsOfComplement`,
    `extendingStructureOfComplement`, `unifiedProductEquivOfComplement`,
    `exists_extendingStructure_iso_of_extension`, `exists_extendingStructure_iso_of_subalgebra`,
    `exists_extendingStructure_iso_of_lieSubalgebra`, `extensionOfIsCompl`,
    `unifiedProductEquivExtensionOfIsCompl`, `extendingStructureOfIsCompl`,
    `extensionOfIsCompl_extendingStructureOfIsCompl`.
-/

@[expose] public section

namespace Papers.arxiv_2306_15874

/-! ### 1. Extension Equivalence, Cohomology, and Subalgebra Extensions -/

section SubalgebraExtensions

/-- Unbundled Lie algebra bracket and identities on a fixed $k$-module `E`. -/
@[ext]
structure LieAlgebraOps (k : Type*) [CommRing k] (E : Type*)
    [AddCommGroup E] [Module k E] where
  /-- Bilinear Lie bracket $[\cdot, \cdot] : E \to_k E \to_k E$. -/
  bracket : E →ₗ[k] E →ₗ[k] E
  /-- Alternating law $[x, x] = 0$. -/
  lie_self : ∀ x : E, bracket x x = 0
  /-- Jacobi / Leibniz identity $[x, [y, z]] = [[x, y], z] + [y, [x, z]]$. -/
  leibniz_lie : ∀ x y z : E,
    bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z)

namespace LieAlgebraOps

/-- Skew-symmetry $[x, y] = -[y, x]$ for an unbundled Lie bracket `L`. -/
theorem skew {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    (L : LieAlgebraOps k E) (x y : E) : L.bracket x y = -L.bracket y x := by
  have h := L.lie_self (x + y)
  simp only [map_add, LinearMap.add_apply, L.lie_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Package existing `[LieRing E] [LieAlgebra k E]` instances into `LieAlgebraOps k E`. -/
def ofInstances (k E : Type*) [CommRing k] [LieRing E] [LieAlgebra k E] :
    LieAlgebraOps k E where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun y z ↦ lie_add x y z
          map_smul' := fun c y ↦ lie_smul c x y }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ add_lie x y z
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ smul_lie c x z }
  lie_self := _root_.lie_self
  leibniz_lie := _root_.leibniz_lie

/-- Bracket evaluation of `LieAlgebraOps.ofInstances`. -/
@[simp, grind =]
theorem ofInstances_bracket (k E : Type*) [CommRing k] [LieRing E] [LieAlgebra k E] (x y : E) :
    (ofInstances k E).bracket x y = ⁅x, y⁆ := rfl

end LieAlgebraOps

/-- Predicate asserting that `P : E →ₗ[k] E` is a Rota–Baxter operator of weight $\lambda$ for
`L : LieAlgebraOps k E`. -/
def IsRotaBaxterLieOps {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    (lam : k) (L : LieAlgebraOps k E) (P : E →ₗ[k] E) : Prop :=
  ∀ x y : E,
    L.bracket (P x) (P y) = P (L.bracket (P x) y + L.bracket x (P y) + lam • L.bracket x y)

/-- Definitional unfolding of `IsRotaBaxterLieOps`. -/
theorem isRotaBaxterLieOps_def {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] (lam : k) (L : LieAlgebraOps k E) (P : E →ₗ[k] E) :
    IsRotaBaxterLieOps lam L P =
      (∀ x y : E,
        L.bracket (P x) (P y) = P (L.bracket (P x) y + L.bracket x (P y) + lam • L.bracket x y)) :=
  rfl

/-- Pointwise characterization of `IsRotaBaxterLieOps`. -/
@[simp, grind =]
theorem isRotaBaxterLieOps_iff {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] (lam : k) (L : LieAlgebraOps k E) (P : E →ₗ[k] E) :
    IsRotaBaxterLieOps lam L P ↔
      ∀ x y : E,
        L.bracket (P x) (P y) = P (L.bracket (P x) y + L.bracket x (P y) + lam • L.bracket x y) :=
  Iff.rfl

/-- A weighted Rota–Baxter Lie algebra structure of weight $\lambda$ on a $k$-module `E`. -/
@[ext]
structure RotaBaxterLieOn (k : Type*) [CommRing k] (lam : k) (E : Type*)
    [AddCommGroup E] [Module k E] where
  /-- Underlying Lie algebra bracket and axioms on `E`. -/
  ops : LieAlgebraOps k E
  /-- Rota–Baxter linear operator on `E`. -/
  op : E →ₗ[k] E
  /-- Proof that `op` satisfies the weighted Rota–Baxter Lie identity. -/
  isRB : IsRotaBaxterLieOps lam ops op

namespace RotaBaxterLieOn

/-- Carrier wrapper equipping `E` with the `LieRing`, `LieAlgebra`, and Rota–Baxter operator
instances determined by `S : RotaBaxterLieOn k lam E`. -/
structure Space {k : Type*} [CommRing k] {lam : k} {E : Type*}
    [AddCommGroup E] [Module k E] (S : RotaBaxterLieOn k lam E) where
  /-- Underlying element in `E`. -/
  toCarrier : E

namespace Space

variable {k : Type*} [CommRing k] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
  {S : RotaBaxterLieOn k lam E}

/-- Injectivity of `RotaBaxterLieOn.Space.toCarrier`. -/
theorem toCarrier_injective : Function.Injective (toCarrier : S.Space → E)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Extensionality for `RotaBaxterLieOn.Space S`. -/
@[ext]
theorem ext {u v : S.Space} (h : u.toCarrier = v.toCarrier) : u = v :=
  toCarrier_injective h

instance instAddCommGroup : AddCommGroup S.Space where
  zero := ⟨0⟩
  add u v := ⟨u.toCarrier + v.toCarrier⟩
  neg u := ⟨-u.toCarrier⟩
  sub u v := ⟨u.toCarrier - v.toCarrier⟩
  nsmul n u := ⟨n • u.toCarrier⟩
  zsmul z u := ⟨z • u.toCarrier⟩
  add_assoc u v w := toCarrier_injective (add_assoc u.toCarrier v.toCarrier w.toCarrier)
  zero_add u := toCarrier_injective (zero_add u.toCarrier)
  add_zero u := toCarrier_injective (add_zero u.toCarrier)
  neg_add_cancel u := toCarrier_injective (neg_add_cancel u.toCarrier)
  add_comm u v := toCarrier_injective (add_comm u.toCarrier v.toCarrier)
  nsmul_zero u := toCarrier_injective (zero_nsmul u.toCarrier)
  nsmul_succ n u := toCarrier_injective (succ_nsmul u.toCarrier n)
  zsmul_zero' u := toCarrier_injective (zero_zsmul u.toCarrier)
  zsmul_succ' n u := toCarrier_injective (SubNegMonoid.zsmul_succ' n u.toCarrier)
  zsmul_neg' n u := toCarrier_injective (SubNegMonoid.zsmul_neg' n u.toCarrier)
  sub_eq_add_neg u v := toCarrier_injective (sub_eq_add_neg u.toCarrier v.toCarrier)

@[simp, grind =] theorem zero_toCarrier : (0 : S.Space).toCarrier = 0 := rfl

@[simp, grind =]
theorem add_toCarrier (u v : S.Space) : (u + v).toCarrier = u.toCarrier + v.toCarrier := rfl

@[simp, grind =] theorem neg_toCarrier (u : S.Space) : (-u).toCarrier = -u.toCarrier := rfl

@[simp, grind =]
theorem sub_toCarrier (u v : S.Space) : (u - v).toCarrier = u.toCarrier - v.toCarrier := rfl

instance instModule : Module k S.Space where
  smul c u := ⟨c • u.toCarrier⟩
  one_smul u := toCarrier_injective (one_smul k u.toCarrier)
  mul_smul c d u := toCarrier_injective (mul_smul c d u.toCarrier)
  smul_zero c := toCarrier_injective (smul_zero c)
  smul_add c u v := toCarrier_injective (smul_add c u.toCarrier v.toCarrier)
  add_smul c d u := toCarrier_injective (add_smul c d u.toCarrier)
  zero_smul u := toCarrier_injective (zero_smul k u.toCarrier)

@[simp, grind =]
theorem smul_toCarrier (c : k) (u : S.Space) : (c • u).toCarrier = c • u.toCarrier := rfl

instance instBracket : Bracket S.Space S.Space where
  bracket u v := ⟨S.ops.bracket u.toCarrier v.toCarrier⟩

@[simp, grind =]
theorem bracket_toCarrier (u v : S.Space) :
    ⁅u, v⁆.toCarrier = S.ops.bracket u.toCarrier v.toCarrier := rfl

instance instLieRing : LieRing S.Space where
  toAddCommGroup := instAddCommGroup
  toBracket := instBracket
  add_lie u v w := toCarrier_injective (by
    change S.ops.bracket (u.toCarrier + v.toCarrier) w.toCarrier =
      S.ops.bracket u.toCarrier w.toCarrier + S.ops.bracket v.toCarrier w.toCarrier
    simp only [map_add, LinearMap.add_apply])
  lie_add u v w :=
    toCarrier_injective (map_add (S.ops.bracket u.toCarrier) v.toCarrier w.toCarrier)
  lie_self u := toCarrier_injective (S.ops.lie_self u.toCarrier)
  leibniz_lie u v w :=
    toCarrier_injective (S.ops.leibniz_lie u.toCarrier v.toCarrier w.toCarrier)

instance instLieAlgebra : LieAlgebra k S.Space where
  toModule := instModule
  lie_smul c u v :=
    toCarrier_injective (map_smul (S.ops.bracket u.toCarrier) c v.toCarrier)

/-- The Rota–Baxter linear operator on `S.Space` induced by `S.op`. -/
def op (S : RotaBaxterLieOn k lam E) : S.Space →ₗ[k] S.Space where
  toFun u := ⟨S.op u.toCarrier⟩
  map_add' u v := toCarrier_injective (S.op.map_add u.toCarrier v.toCarrier)
  map_smul' c u := toCarrier_injective (S.op.map_smul c u.toCarrier)

/-- Definitional unfolding of `RotaBaxterLieOn.Space.op`. -/
theorem op_def (S : RotaBaxterLieOn k lam E) :
    Space.op S =
      { toFun := fun u ↦ ⟨S.op u.toCarrier⟩
        map_add' := fun u v ↦ toCarrier_injective (S.op.map_add u.toCarrier v.toCarrier)
        map_smul' := fun c u ↦ toCarrier_injective (S.op.map_smul c u.toCarrier) } :=
  rfl

/-- Carrier projection of `RotaBaxterLieOn.Space.op S u`. -/
@[simp, grind =]
theorem op_toCarrier (S : RotaBaxterLieOn k lam E) (u : S.Space) :
    (Space.op S u).toCarrier = S.op u.toCarrier := rfl

/-- `RotaBaxterLieOn.Space.op S` is a Rota–Baxter Lie operator of weight $\lambda$. -/
theorem isRotaBaxterLieOperator (S : RotaBaxterLieOn k lam E) :
    LieAlgebra.IsRotaBaxterLieOperator lam (Space.op S) :=
  fun u v ↦ toCarrier_injective (S.isRB u.toCarrier v.toCarrier)

end Space

/-- Package existing `[LieRing E] [LieAlgebra k E]` and a Rota–Baxter operator `P` into a
`RotaBaxterLieOn k lam E`. -/
def ofInstances (k : Type*) [CommRing k] (lam : k) (E : Type*)
    [LieRing E] [LieAlgebra k E] {P : E →ₗ[k] E}
    (hP : LieAlgebra.IsRotaBaxterLieOperator lam P) : RotaBaxterLieOn k lam E where
  ops := LieAlgebraOps.ofInstances k E
  op := P
  isRB := hP.map_lie_map

/-- Canonical Rota–Baxter Lie algebra equivalence between `(E, P)` and
`((RotaBaxterLieOn.ofInstances k lam E hP).Space, Space.op _)`. -/
def ofInstancesEquiv (k : Type*) [CommRing k] (lam : k) (E : Type*)
    [LieRing E] [LieAlgebra k E] {P : E →ₗ[k] E}
    (hP : LieAlgebra.IsRotaBaxterLieOperator lam P) :
    LieAlgebra.RotaBaxterLieEquiv P (Space.op (ofInstances k lam E hP)) where
  toFun x := ⟨x⟩
  invFun u := u.toCarrier
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  map_rb' _ := rfl

end RotaBaxterLieOn

/-- Predicate asserting that `S : RotaBaxterLieOn k lam E` extends `(L_g, P_g)` along a $k$-linear
map `i_g : g →ₗ[k] E`. -/
def IsSubalgebraExtension {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    {E : Type*} [AddCommGroup E] [Module k E] (i_g : g →ₗ[k] E)
    (S : RotaBaxterLieOn k lam E) : Prop :=
  (∀ a b : g, S.ops.bracket (i_g a) (i_g b) = i_g (L_g.bracket a b)) ∧
  (∀ a : g, S.op (i_g a) = i_g (P_g a))

/-- Definitional unfolding of `IsSubalgebraExtension`. -/
theorem isSubalgebraExtension_def {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    {E : Type*} [AddCommGroup E] [Module k E] (i_g : g →ₗ[k] E)
    (S : RotaBaxterLieOn k lam E) :
    IsSubalgebraExtension L_g P_g i_g S =
      ((∀ a b : g, S.ops.bracket (i_g a) (i_g b) = i_g (L_g.bracket a b)) ∧
      (∀ a : g, S.op (i_g a) = i_g (P_g a))) :=
  rfl

/-- Componentwise characterization of `IsSubalgebraExtension`. -/
@[simp, grind =]
theorem isSubalgebraExtension_iff {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    {E : Type*} [AddCommGroup E] [Module k E] (i_g : g →ₗ[k] E)
    (S : RotaBaxterLieOn k lam E) :
    IsSubalgebraExtension L_g P_g i_g S ↔
      (∀ a b : g, S.ops.bracket (i_g a) (i_g b) = i_g (L_g.bracket a b)) ∧
      (∀ a : g, S.op (i_g a) = i_g (P_g a)) :=
  Iff.rfl

/-- Bundled Rota–Baxter Lie algebra structures of weight $\lambda$ on `E` extending `(L_g, P_g)`
along `i_g : g →ₗ[k] E`. -/
abbrev SubalgebraExtension {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] (lam : k) (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    {E : Type*} [AddCommGroup E] [Module k E] (i_g : g →ₗ[k] E) :=
  { S : RotaBaxterLieOn k lam E // IsSubalgebraExtension L_g P_g i_g S }

/-- Canonical projection $\pi : E \to_k V$ onto a complement `V` of `g` in `E`. -/
noncomputable def complProj {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} (hGV : IsCompl g V) : E →ₗ[k] V :=
  V.projectionOnto g hGV.symm

/-- `complProj hGV` vanishes on `g`. -/
@[simp, grind =]
theorem complProj_apply_left {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} (hGV : IsCompl g V) (a : g) : complProj hGV a = 0 :=
  V.projectionOnto_apply_right hGV.symm a

/-- `complProj hGV` is the identity on `V`. -/
@[simp, grind =]
theorem complProj_apply_right {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} (hGV : IsCompl g V) (y : V) : complProj hGV y = y :=
  V.projectionOnto_apply_left hGV.symm y

/-- Canonical retraction $p : E \to_k \mathfrak{g}$ onto `g` along a complement `V`. -/
noncomputable def complRetract {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} (hGV : IsCompl g V) : E →ₗ[k] g :=
  g.projectionOnto V hGV

/-- `complRetract hGV` is the identity on `g`. -/
@[simp, grind =]
theorem complRetract_apply_left {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} (hGV : IsCompl g V) (a : g) :
    complRetract hGV a = a :=
  g.projectionOnto_apply_left hGV a

/-- `complRetract hGV` vanishes on `V`. -/
@[simp, grind =]
theorem complRetract_apply_right {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} (hGV : IsCompl g V) (y : V) :
    complRetract hGV y = 0 :=
  g.projectionOnto_apply_right hGV y

/-- Decomposition `z = complRetract hGV z + complProj hGV z` for complementary submodules `g` and
`V` of `E`. -/
theorem complRetract_add_complProj {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} (hGV : IsCompl g V) (z : E) :
    (complRetract hGV z : E) + (complProj hGV z : E) = z := by
  have hz : z ∈ g ⊔ V := by
    rw [hGV.codisjoint.eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  let a' : g := ⟨a, ha⟩
  let y' : V := ⟨y, hy⟩
  have ha' : a = (a' : E) := rfl
  have hy' : y = (y' : E) := rfl
  rw [ha', hy', map_add, map_add, Submodule.coe_add, Submodule.coe_add,
    complRetract_apply_left hGV a', complRetract_apply_right hGV y',
    complProj_apply_left hGV a', complProj_apply_right hGV y']
  simp only [Submodule.coe_zero, add_zero, zero_add]

/-- A map `φ : E₁ → E₂` *stabilizes* `g` along inclusions `i₁ : g → E₁` and `i₂ : g → E₂` if
`φ (i₁ a) = i₂ a` for all `a : g`. -/
def Stabilizes {g E₁ E₂ : Type*} (i₁ : g → E₁) (i₂ : g → E₂) (φ : E₁ → E₂) : Prop :=
  ∀ a : g, φ (i₁ a) = i₂ a

/-- Definitional unfolding of `Stabilizes`. -/
theorem stabilizes_def {g E₁ E₂ : Type*} (i₁ : g → E₁) (i₂ : g → E₂) (φ : E₁ → E₂) :
    Stabilizes i₁ i₂ φ = ∀ a : g, φ (i₁ a) = i₂ a := rfl

/-- Pointwise characterization of `Stabilizes`. -/
@[simp, grind =]
theorem stabilizes_iff {g E₁ E₂ : Type*} (i₁ : g → E₁) (i₂ : g → E₂) (φ : E₁ → E₂) :
    Stabilizes i₁ i₂ φ ↔ ∀ a : g, φ (i₁ a) = i₂ a := Iff.rfl

/-- A map `φ : E₁ → E₂` *co-stabilizes* `V` along projections `π₁ : E₁ → V` and `π₂ : E₂ → V`
if `π₂ (φ x) = π₁ x` for all `x : E₁`. -/
def Costabilizes {E₁ E₂ V : Type*} (π₁ : E₁ → V) (π₂ : E₂ → V) (φ : E₁ → E₂) : Prop :=
  ∀ x : E₁, π₂ (φ x) = π₁ x

/-- Definitional unfolding of `Costabilizes`. -/
theorem costabilizes_def {E₁ E₂ V : Type*} (π₁ : E₁ → V) (π₂ : E₂ → V) (φ : E₁ → E₂) :
    Costabilizes π₁ π₂ φ = ∀ x : E₁, π₂ (φ x) = π₁ x := rfl

/-- Pointwise characterization of `Costabilizes`. -/
@[simp, grind =]
theorem costabilizes_iff {E₁ E₂ V : Type*} (π₁ : E₁ → V) (π₂ : E₂ → V) (φ : E₁ → E₂) :
    Costabilizes π₁ π₂ φ ↔ ∀ x : E₁, π₂ (φ x) = π₁ x := Iff.rfl

/-- Equivalence $\equiv$ of two Rota–Baxter Lie algebra extensions `S₁` and `S₂` on `E`
stabilizing `(L_g, P_g)` along `i_g`. -/
def ExtensionEquiv {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]
    {lam : k} {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g}
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S₁ S₂ : SubalgebraExtension lam L_g P_g i_g) : Prop :=
  ∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
      (RotaBaxterLieOn.Space.op S₂.1),
    ∀ a : g, (φ ⟨i_g a⟩).toCarrier = i_g a

/-- Definitional unfolding of `ExtensionEquiv`. -/
theorem extensionEquiv_def {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]
    {lam : k} {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g}
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S₁ S₂ : SubalgebraExtension lam L_g P_g i_g) :
    ExtensionEquiv S₁ S₂ =
      (∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
          (RotaBaxterLieOn.Space.op S₂.1),
        ∀ a : g, (φ ⟨i_g a⟩).toCarrier = i_g a) :=
  rfl

/-- Characterization of `ExtensionEquiv`. -/
@[simp, grind =]
theorem extensionEquiv_iff {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]
    {lam : k} {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g}
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S₁ S₂ : SubalgebraExtension lam L_g P_g i_g) :
    ExtensionEquiv S₁ S₂ ↔
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
          (RotaBaxterLieOn.Space.op S₂.1),
        ∀ a : g, (φ ⟨i_g a⟩).toCarrier = i_g a :=
  Iff.rfl

/-- `ExtensionEquiv` is an equivalence relation on `SubalgebraExtension lam L_g P_g i_g`. -/
theorem equivalence_extensionEquiv {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] (lam : k) (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    {E : Type*} [AddCommGroup E] [Module k E] (i_g : g →ₗ[k] E) :
    Equivalence (ExtensionEquiv : SubalgebraExtension lam L_g P_g i_g → _ → Prop) := by
  refine ⟨fun _ ↦ ⟨LieAlgebra.RotaBaxterLieEquiv.refl _, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rintro S₁ S₂ ⟨φ, hφ⟩
    refine ⟨φ.symm, fun a ↦ ?_⟩
    have h1 : (⟨i_g a⟩ : S₂.1.Space) = φ ⟨i_g a⟩ :=
      RotaBaxterLieOn.Space.toCarrier_injective (hφ a).symm
    rw [h1]
    exact congrArg RotaBaxterLieOn.Space.toCarrier (φ.symm_apply_apply ⟨i_g a⟩)
  · rintro S₁ S₂ S₃ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    refine ⟨φ₁.trans φ₂, fun a ↦ ?_⟩
    change (φ₂ (φ₁ ⟨i_g a⟩)).toCarrier = i_g a
    have h1 : φ₁ ⟨i_g a⟩ = (⟨i_g a⟩ : S₂.1.Space) :=
      RotaBaxterLieOn.Space.toCarrier_injective (h₁ a)
    rw [h1, h₂ a]

/-- Cohomology relation $\approx$ of two Rota–Baxter Lie algebra extensions on `E` stabilizing `g`
and co-stabilizing a complement `V`. -/
def ExtensionCohomologous {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} {lam : k} {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g}
    (hGV : IsCompl g V) (S₁ S₂ : SubalgebraExtension lam L_g P_g g.subtype) : Prop :=
  ∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
      (RotaBaxterLieOn.Space.op S₂.1),
    (∀ a : g, (φ ⟨a⟩).toCarrier = a) ∧
    (∀ x : E, complProj hGV (φ ⟨x⟩).toCarrier = complProj hGV x)

/-- Definitional unfolding of `ExtensionCohomologous`. -/
theorem extensionCohomologous_def {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} {lam : k}
    {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g} (hGV : IsCompl g V)
    (S₁ S₂ : SubalgebraExtension lam L_g P_g g.subtype) :
    ExtensionCohomologous hGV S₁ S₂ =
      (∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
          (RotaBaxterLieOn.Space.op S₂.1),
        (∀ a : g, (φ ⟨a⟩).toCarrier = a) ∧
        (∀ x : E, complProj hGV (φ ⟨x⟩).toCarrier = complProj hGV x)) :=
  rfl

/-- Characterization of `ExtensionCohomologous`. -/
@[simp, grind =]
theorem extensionCohomologous_iff {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} {lam : k}
    {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g} (hGV : IsCompl g V)
    (S₁ S₂ : SubalgebraExtension lam L_g P_g g.subtype) :
    ExtensionCohomologous hGV S₁ S₂ ↔
      ∃ φ : LieAlgebra.RotaBaxterLieEquiv (RotaBaxterLieOn.Space.op S₁.1)
          (RotaBaxterLieOn.Space.op S₂.1),
        (∀ a : g, (φ ⟨a⟩).toCarrier = a) ∧
        (∀ x : E, complProj hGV (φ ⟨x⟩).toCarrier = complProj hGV x) :=
  Iff.rfl

/-- `ExtensionCohomologous hGV` is an equivalence relation on
`SubalgebraExtension lam L_g P_g g.subtype`. -/
theorem equivalence_extensionCohomologous {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} (lam : k)
    (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g) (hGV : IsCompl g V) :
    Equivalence (ExtensionCohomologous hGV :
      SubalgebraExtension lam L_g P_g g.subtype → _ → Prop) := by
  refine ⟨fun _ ↦ ⟨LieAlgebra.RotaBaxterLieEquiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rintro S₁ S₂ ⟨φ, hstab, hcostab⟩
    refine ⟨φ.symm, fun a ↦ ?_, fun x ↦ ?_⟩
    · have h1 : (⟨a⟩ : S₂.1.Space) = φ ⟨a⟩ :=
        RotaBaxterLieOn.Space.toCarrier_injective (hstab a).symm
      rw [h1]
      exact congrArg RotaBaxterLieOn.Space.toCarrier (φ.symm_apply_apply ⟨a⟩)
    · let y := (φ.symm ⟨x⟩).toCarrier
      have hxy : (φ ⟨y⟩).toCarrier = x :=
        congrArg RotaBaxterLieOn.Space.toCarrier (φ.apply_symm_apply ⟨x⟩)
      have hy : (φ.symm ⟨x⟩).toCarrier = y := rfl
      rw [hy, ← hxy, hcostab y]
  · rintro S₁ S₂ S₃ ⟨φ₁, hs₁, hc₁⟩ ⟨φ₂, hs₂, hc₂⟩
    refine ⟨φ₁.trans φ₂, fun a ↦ ?_, fun x ↦ ?_⟩
    · change (φ₂ (φ₁ ⟨a⟩)).toCarrier = a
      have h1 : φ₁ ⟨a⟩ = (⟨a⟩ : S₂.1.Space) :=
        RotaBaxterLieOn.Space.toCarrier_injective (hs₁ a)
      rw [h1, hs₂ a]
    · change complProj hGV (φ₂ (φ₁ ⟨x⟩)).toCarrier = complProj hGV x
      have h1 : φ₁ ⟨x⟩ = ⟨(φ₁ ⟨x⟩).toCarrier⟩ := rfl
      rw [h1, hc₂, hc₁]

/-- Quotient $\mathrm{Extd}(E, (\mathfrak{g}, P_{\mathfrak{g}}))$ of Rota–Baxter Lie algebra
extensions on `E` modulo stabilizing equivalence $\equiv$. -/
def Extd {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]
    (lam : k) (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    {E : Type*} [AddCommGroup E] [Module k E] (i_g : g →ₗ[k] E) : Type _ :=
  Quotient (⟨ExtensionEquiv, equivalence_extensionEquiv lam L_g P_g i_g⟩ :
    Setoid (SubalgebraExtension lam L_g P_g i_g))

/-- Quotient $\mathrm{Extd}'(E, (\mathfrak{g}, P_{\mathfrak{g}}))$ of Rota–Baxter Lie algebra
extensions on `E` modulo cohomology $\approx$ relative to a complement `V`. -/
def ExtdPrime {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} (lam : k) (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    (hGV : IsCompl g V) : Type _ :=
  Quotient (⟨ExtensionCohomologous hGV, equivalence_extensionCohomologous lam L_g P_g hGV⟩ :
    Setoid (SubalgebraExtension lam L_g P_g g.subtype))

/-- Canonical surjection $\mathrm{Extd}'(E, (\mathfrak{g}, P_{\mathfrak{g}})) \to
\mathrm{Extd}(E, (\mathfrak{g}, P_{\mathfrak{g}}))$. -/
def extdPrimeToExtd {k : Type*} [CommRing k] {E : Type*} [AddCommGroup E] [Module k E]
    {g V : Submodule k E} (lam : k) (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g)
    (hGV : IsCompl g V) : ExtdPrime lam L_g P_g hGV → Extd lam L_g P_g g.subtype :=
  Quotient.map' id fun _ _ h ↦ h.imp fun _ hφ ↦ hφ.1

/-- The canonical projection `extdPrimeToExtd` is surjective. -/
theorem extdPrimeToExtd_surjective {k : Type*} [CommRing k] {E : Type*}
    [AddCommGroup E] [Module k E] {g V : Submodule k E} (lam : k)
    (L_g : LieAlgebraOps k g) (P_g : g →ₗ[k] g) (hGV : IsCompl g V) :
    Function.Surjective (extdPrimeToExtd lam L_g P_g hGV) :=
  fun q ↦ Quotient.inductionOn q fun S ↦ ⟨Quotient.mk _ S, rfl⟩

/-- Canonical linear projection $E \to_k \ker(p)$ associated to a retraction `p : E →ₗ[k] g`
satisfying `p ∘ i_g = id`. -/
def projCompl {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) :
    E →ₗ[k] LinearMap.ker p where
  toFun y := ⟨y - i_g (p y), by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hp, LinearMap.id_apply, sub_self]⟩
  map_add' y z := by
    ext
    simp only [Submodule.coe_add, map_add]
    abel
  map_smul' c y := by
    ext
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_sub]

/-- Underlying carrier element of `projCompl i_g p hp y`. -/
@[simp, grind =]
theorem projCompl_coe {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (y : E) :
    (projCompl i_g p hp y : E) = y - i_g (p y) := rfl

/-- `projCompl i_g p hp` vanishes on the image of `i_g`. -/
@[simp, grind =]
theorem projCompl_apply_left {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (a : g) :
    projCompl i_g p hp (i_g a) = 0 := by
  ext
  have hpa : p (i_g a) = a := LinearMap.congr_fun hp a
  rw [projCompl_coe, hpa, sub_self, Submodule.coe_zero]

/-- `projCompl i_g p hp` acts as the identity on `LinearMap.ker p`. -/
@[simp, grind =]
theorem projCompl_apply_ker {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id)
    (x : LinearMap.ker p) : projCompl i_g p hp x.1 = x := by
  ext
  simp only [projCompl_coe, LinearMap.mem_ker.mp x.2, map_zero, sub_zero]

/-- Extending datum induced on `LinearMap.ker p` by `S : RotaBaxterLieOn k lam E` and a linear
retraction `p : E →ₗ[k] g` with `p ∘ i_g = id`. -/
def extendingMapsOfComplement {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) :
    ExtendingMaps k g (LinearMap.ker p) where
  tril :=
    { toFun := fun x ↦
        { toFun := fun a ↦ projCompl i_g p hp (S.ops.bracket x.1 (i_g a))
          map_add' := fun a b ↦ by simp only [map_add]
          map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply] }
  trir :=
    { toFun := fun x ↦
        { toFun := fun a ↦ p (S.ops.bracket x.1 (i_g a))
          map_add' := fun a b ↦ by simp only [map_add]
          map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply] }
  f :=
    { toFun := fun x ↦
        { toFun := fun y ↦ p (S.ops.bracket x.1 y.1)
          map_add' := fun y z ↦ by simp only [Submodule.coe_add, map_add]
          map_smul' := fun c y ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply] }
  bracketV :=
    { toFun := fun x ↦
        { toFun := fun y ↦ projCompl i_g p hp (S.ops.bracket x.1 y.1)
          map_add' := fun y z ↦ by simp only [Submodule.coe_add, map_add]
          map_smul' := fun c y ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply] }
  P1 :=
    { toFun := fun x ↦ p (S.op x.1)
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]
      map_smul' := fun c x ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
  P2 :=
    { toFun := fun x ↦ projCompl i_g p hp (S.op x.1)
      map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]
      map_smul' := fun c x ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }

@[simp, grind =]
theorem extendingMapsOfComplement_tril {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (x : LinearMap.ker p) (a : g) :
    (extendingMapsOfComplement i_g S p hp).tril x a =
      projCompl i_g p hp (S.ops.bracket x.1 (i_g a)) := rfl

@[simp, grind =]
theorem extendingMapsOfComplement_trir {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (x : LinearMap.ker p) (a : g) :
    (extendingMapsOfComplement i_g S p hp).trir x a = p (S.ops.bracket x.1 (i_g a)) := rfl

@[simp, grind =]
theorem extendingMapsOfComplement_f {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (x y : LinearMap.ker p) :
    (extendingMapsOfComplement i_g S p hp).f x y = p (S.ops.bracket x.1 y.1) := rfl

@[simp, grind =]
theorem extendingMapsOfComplement_bracketV {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (x y : LinearMap.ker p) :
    (extendingMapsOfComplement i_g S p hp).bracketV x y =
      projCompl i_g p hp (S.ops.bracket x.1 y.1) := rfl

@[simp, grind =]
theorem extendingMapsOfComplement_P1 {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (x : LinearMap.ker p) :
    (extendingMapsOfComplement i_g S p hp).P1 x = p (S.op x.1) := rfl

@[simp, grind =]
theorem extendingMapsOfComplement_P2 {k : Type*} [CommRing k] {g : Type*}
    [AddCommGroup g] [Module k g] {lam : k} {E : Type*} [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (S : RotaBaxterLieOn k lam E)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (x : LinearMap.ker p) :
    (extendingMapsOfComplement i_g S p hp).P2 x = projCompl i_g p hp (S.op x.1) := rfl

/-- Canonical $k$-linear isomorphism `(g × LinearMap.ker p) ≃ₗ[k] E` induced by a linear
retraction `p : E →ₗ[k] g` with `p ∘ i_g = id`. -/
def coreLinearEquiv {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) :
    (g × LinearMap.ker p) ≃ₗ[k] E where
  toFun u := i_g u.1 + u.2.1
  invFun y := (p y, projCompl i_g p hp y)
  left_inv u := by
    ext
    · simp only [map_add, ← LinearMap.comp_apply, hp, LinearMap.id_apply,
        LinearMap.mem_ker.mp u.2.2, add_zero]
    · simp only [map_add, projCompl_apply_left, projCompl_apply_ker, zero_add]
  right_inv y := add_sub_cancel (i_g (p y)) y
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, map_smul,
      smul_add]

@[simp, grind =]
theorem coreLinearEquiv_apply {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id)
    (u : g × LinearMap.ker p) :
    coreLinearEquiv i_g p hp u = i_g u.1 + u.2.1 := rfl

@[simp, grind =]
theorem coreLinearEquiv_symm_apply {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    (i_g : g →ₗ[k] E) (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (y : E) :
    (coreLinearEquiv i_g p hp).symm y = (p y, projCompl i_g p hp y) := rfl

/-- Transport of the unified bracket under `coreLinearEquiv i_g p hp`. -/
theorem coreLinearEquiv_bracket {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g} {E : Type*}
    [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (u v : g × LinearMap.ker p) :
    coreLinearEquiv i_g p hp (unifiedCoreBracket (extendingMapsOfComplement i_g S.1 p hp) u v) =
      S.1.ops.bracket (coreLinearEquiv i_g p hp u) (coreLinearEquiv i_g p hp v) := by
  simp only [coreLinearEquiv_apply, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
    extendingMapsOfComplement_trir, extendingMapsOfComplement_f,
    extendingMapsOfComplement_bracketV, extendingMapsOfComplement_tril,
    Submodule.coe_add, Submodule.coe_sub, projCompl_coe, map_add, map_sub,
    LinearMap.add_apply, S.2.1 u.1 v.1,
    LieAlgebraOps.ofInstances_bracket, S.1.ops.skew (i_g u.1) v.2.1]
  abel

/-- Transport of the unified Rota–Baxter operator under `coreLinearEquiv i_g p hp`. -/
theorem coreLinearEquiv_op {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g} {E : Type*}
    [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (u : g × LinearMap.ker p) :
    coreLinearEquiv i_g p hp
        (unifiedCoreOp P_g (extendingMapsOfComplement i_g S.1 p hp) u) =
      S.1.op (coreLinearEquiv i_g p hp u) := by
  simp only [coreLinearEquiv_apply, unifiedCoreOp_fst, unifiedCoreOp_snd,
    extendingMapsOfComplement_P1, extendingMapsOfComplement_P2, projCompl_coe,
    map_add, S.2.2 u.1]
  abel

/-- Constructive extending structure on `LinearMap.ker p` associated to a Rota–Baxter Lie
subalgebra extension `S` and a linear retraction `p : E →ₗ[k] g` with `p ∘ i_g = id`. -/
def extendingStructureOfComplement {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) :
    ExtendingStructure lam P_g (LinearMap.ker p) := by
  refine ⟨extendingMapsOfComplement i_g S.1 p hp,
    (isUnifiedProduct_iff_isExtendingStructure hP_g _).1 ⟨?_, ?_, ?_⟩⟩
  · intro u
    apply (coreLinearEquiv i_g p hp).injective
    rw [map_zero, coreLinearEquiv_bracket, S.1.ops.lie_self]
  · intro u v w
    apply (coreLinearEquiv i_g p hp).injective
    simp only [map_add, coreLinearEquiv_bracket]
    exact S.1.ops.leibniz_lie _ _ _
  · intro u v
    apply (coreLinearEquiv i_g p hp).injective
    rw [coreLinearEquiv_bracket, coreLinearEquiv_op, coreLinearEquiv_op, coreLinearEquiv_op]
    simp only [map_add, map_smul, coreLinearEquiv_bracket, coreLinearEquiv_op]
    exact (S.1.isRB _ _).trans (by simp only [map_add, map_smul])

/-- Underlying extending datum of `extendingStructureOfComplement`. -/
@[simp, grind =]
theorem extendingStructureOfComplement_val {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) :
    (extendingStructureOfComplement hP_g S p hp).1 =
      extendingMapsOfComplement i_g S.1 p hp := rfl

/-- Canonical Rota–Baxter Lie algebra isomorphism between the unified product
`UnifiedProduct (extendingStructureOfComplement hP_g S p hp)` and `S.1.Space`. -/
def unifiedProductEquivOfComplement {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) :
    LieAlgebra.RotaBaxterLieEquiv
      (unifiedOp (extendingStructureOfComplement hP_g S p hp))
      (RotaBaxterLieOn.Space.op S.1) where
  toFun u := ⟨coreLinearEquiv i_g p hp (u.fst, u.snd)⟩
  invFun w :=
    let y := (coreLinearEquiv i_g p hp).symm w.toCarrier
    ⟨y.1, y.2⟩
  left_inv u := by
    have h := (coreLinearEquiv i_g p hp).symm_apply_apply (u.fst, u.snd)
    refine UnifiedProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  right_inv w :=
    RotaBaxterLieOn.Space.toCarrier_injective
      ((coreLinearEquiv i_g p hp).apply_symm_apply w.toCarrier)
  map_add' u v :=
    RotaBaxterLieOn.Space.toCarrier_injective
      ((coreLinearEquiv i_g p hp).map_add (u.fst, u.snd) (v.fst, v.snd))
  map_smul' c u :=
    RotaBaxterLieOn.Space.toCarrier_injective
      ((coreLinearEquiv i_g p hp).map_smul c (u.fst, u.snd))
  map_lie' {u v} :=
    RotaBaxterLieOn.Space.toCarrier_injective
      (coreLinearEquiv_bracket S p hp (u.fst, u.snd) (v.fst, v.snd))
  map_rb' u :=
    RotaBaxterLieOn.Space.toCarrier_injective
      (coreLinearEquiv_op S p hp (u.fst, u.snd))

/-- Underlying carrier element of `unifiedProductEquivOfComplement`. -/
@[simp, grind =]
theorem unifiedProductEquivOfComplement_toCarrier {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id)
    (u : UnifiedProduct (extendingStructureOfComplement hP_g S p hp)) :
    (unifiedProductEquivOfComplement hP_g S p hp u).toCarrier = i_g u.fst + u.snd.1 := rfl

/-- `unifiedProductEquivOfComplement` stabilizes `g` along `i_g`. -/
theorem unifiedProductEquivOfComplement_stabilizes {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g)
    (p : E →ₗ[k] g) (hp : p.comp i_g = LinearMap.id) (a : g) :
    (unifiedProductEquivOfComplement hP_g S p hp
      (inlRotaBaxterHom (extendingStructureOfComplement hP_g S p hp) a)).toCarrier = i_g a := by
  simp

/-- Every Rota–Baxter Lie algebra extension `S` of $(\mathfrak{g}, P_{\mathfrak{g}})$ along an
injective $k$-linear map $i_{\mathfrak{g}} : \mathfrak{g} \hookrightarrow E$ over a field $k$ is
isomorphic to a unified product through a complement subspace `V : Submodule k E`, stabilizing
$\mathfrak{g}$. -/
theorem exists_extendingStructure_iso_of_extension {k : Type*} [Field k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E] {i_g : g →ₗ[k] E}
    (hi : Function.Injective i_g)
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    ∃ (V : Submodule k E) (Ω : ExtendingStructure lam P_g V)
      (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (RotaBaxterLieOn.Space.op S.1)),
      ∀ a : g, (φ (inlRotaBaxterHom Ω a)).toCarrier = i_g a := by
  obtain ⟨p, hp⟩ := i_g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨LinearMap.ker p, extendingStructureOfComplement hP_g S p hp,
    unifiedProductEquivOfComplement hP_g S p hp,
    unifiedProductEquivOfComplement_stabilizes hP_g S p hp⟩

/-- Every Rota–Baxter Lie algebra structure on a $k$-vector space `E` containing a Rota–Baxter
Lie subalgebra $(\mathfrak{g}, L_{\mathfrak{g}}, P_{\mathfrak{g}})$ over a field $k$ is
isomorphic to a unified product $\mathfrak{g} \natural V$ through a complement subspace $V$ of
$\mathfrak{g}$ in $E$, stabilizing $\mathfrak{g}$ and co-stabilizing $V$. -/
theorem exists_extendingStructure_iso_of_subalgebra {k : Type*} [Field k] {E : Type*}
    [AddCommGroup E] [Module k E] (g : Submodule k E) {lam : k}
    {L_g : LieAlgebraOps k g} {P_g : g →ₗ[k] g} (hP_g : IsRotaBaxterLieOps lam L_g P_g)
    (S : SubalgebraExtension lam L_g P_g g.subtype) :
    let R_g : RotaBaxterLieOn k lam g := ⟨L_g, P_g, hP_g⟩
    ∃ (V : Submodule k E) (Ω : ExtendingStructure lam (RotaBaxterLieOn.Space.op R_g) V)
      (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) (RotaBaxterLieOn.Space.op S.1)),
      IsCompl g V ∧
      (∀ a : g, (φ (inlRotaBaxterHom Ω ⟨a⟩)).toCarrier = a) ∧
      (∀ (hGV : IsCompl g V) (u : UnifiedProduct Ω),
        complProj hGV (φ u).toCarrier = u.snd) := by
  intro R_g
  let i_g : R_g.Space →ₗ[k] E :=
    { toFun := fun a ↦ a.toCarrier
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective i_g :=
    Subtype.val_injective.comp RotaBaxterLieOn.Space.toCarrier_injective
  obtain ⟨p₀, hp₀⟩ := i_g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p : E →ₗ[k] g :=
    { toFun := fun y ↦ (p₀ y).toCarrier
      map_add' := fun x y ↦ congrArg RotaBaxterLieOn.Space.toCarrier (p₀.map_add x y)
      map_smul' := fun c x ↦ congrArg RotaBaxterLieOn.Space.toCarrier (p₀.map_smul c x) }
  have hp : p.comp g.subtype = LinearMap.id :=
    LinearMap.ext fun a ↦ congrArg RotaBaxterLieOn.Space.toCarrier (LinearMap.congr_fun hp₀ ⟨a⟩)
  have hker : LinearMap.ker p₀ = LinearMap.ker p := by
    ext y
    simp only [LinearMap.mem_ker, p, LinearMap.coe_mk, AddHom.coe_mk,
      ← RotaBaxterLieOn.Space.zero_toCarrier (S := R_g),
      RotaBaxterLieOn.Space.toCarrier_injective.eq_iff]
  let S' : SubalgebraExtension lam (LieAlgebraOps.ofInstances k R_g.Space)
      (RotaBaxterLieOn.Space.op R_g) i_g :=
    ⟨S.1, fun a b ↦ S.2.1 a.toCarrier b.toCarrier, fun a ↦ S.2.2 a.toCarrier⟩
  let Ω := extendingStructureOfComplement (RotaBaxterLieOn.Space.isRotaBaxterLieOperator R_g)
    S' p₀ hp₀
  let φ := unifiedProductEquivOfComplement (RotaBaxterLieOn.Space.isRotaBaxterLieOperator R_g)
    S' p₀ hp₀
  refine ⟨LinearMap.ker p₀, Ω, φ,
    hker ▸ LinearMap.isCompl_of_proj (LinearMap.congr_fun hp),
    fun a ↦ unifiedProductEquivOfComplement_stabilizes
      (RotaBaxterLieOn.Space.isRotaBaxterLieOperator R_g) S' p₀ hp₀ ⟨a⟩,
    fun hGV u ↦ ?_⟩
  rw [unifiedProductEquivOfComplement_toCarrier]
  change complProj hGV ((u.fst.toCarrier : E) + (u.snd : E)) = u.snd
  rw [map_add, complProj_apply_left, complProj_apply_right, zero_add]

/-- Direct `LieSubalgebra` formulation of the unified-product isomorphism theorem: over a field `k`,
any Rota–Baxter Lie algebra `(E, P_E)` containing a Rota–Baxter closed Lie subalgebra `K ≤ E` is
isomorphic to a unified product `K ♮ V` through a complementary subspace `V` of `K` in `E`,
stabilizing `K` and co-stabilizing `V`. -/
theorem exists_extendingStructure_iso_of_lieSubalgebra {k : Type*} [Field k] {E : Type*}
    [LieRing E] [LieAlgebra k E] {lam : k} {P_E : E →ₗ[k] E}
    (hP_E : LieAlgebra.IsRotaBaxterLieOperator lam P_E)
    (K : LieSubalgebra k E) (hK : K.IsRotaBaxterClosed P_E) :
    ∃ (V : Submodule k E) (hKV : IsCompl K.toSubmodule V)
      (Ω : ExtendingStructure lam (K.rotaBaxterOp P_E hK) V)
      (φ : LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω) P_E),
      Stabilizes (inlRotaBaxterHom Ω) K.incl φ ∧
      Costabilizes (sndLinearMap Ω) (complProj hKV) φ := by
  have hi : Function.Injective K.toSubmodule.subtype := Subtype.val_injective
  obtain ⟨p, hp⟩ := K.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let S₀ : SubalgebraExtension lam (LieAlgebraOps.ofInstances k K) (K.rotaBaxterOp P_E hK)
      K.toSubmodule.subtype :=
    ⟨RotaBaxterLieOn.ofInstances k lam E hP_E, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hK_rb : LieAlgebra.IsRotaBaxterLieOperator lam (K.rotaBaxterOp P_E hK) :=
    LieSubalgebra.isRotaBaxterLieOperator_rotaBaxterOp hP_E K hK
  let Ω := extendingStructureOfComplement hK_rb S₀ p hp
  let φ := (unifiedProductEquivOfComplement hK_rb S₀ p hp).trans
    (RotaBaxterLieOn.ofInstancesEquiv k lam E hP_E).symm
  have hKV : IsCompl K.toSubmodule (LinearMap.ker p) :=
    LinearMap.isCompl_of_proj (LinearMap.congr_fun hp)
  refine ⟨LinearMap.ker p, hKV, Ω, φ, fun a ↦ ?_, fun u ↦ ?_⟩
  · change ((RotaBaxterLieOn.ofInstancesEquiv k lam E hP_E).symm
        (unifiedProductEquivOfComplement hK_rb S₀ p hp (inlRotaBaxterHom Ω a))) = (a : E)
    exact unifiedProductEquivOfComplement_stabilizes hK_rb S₀ p hp a
  · change complProj hKV ((unifiedProductEquivOfComplement hK_rb S₀ p hp u).toCarrier) = u.snd
    rw [unifiedProductEquivOfComplement_toCarrier]
    change complProj hKV ((u.fst : E) + (u.snd : E)) = u.snd
    rw [map_add, complProj_apply_left, complProj_apply_right, zero_add]

/-- Retraction `E →ₗ[k] g` along `hGV : IsCompl (LinearMap.range i_g) V` for an injective linear
map `i_g : g →ₗ[k] E`. -/
noncomputable def injComplRetract {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) : E →ₗ[k] g :=
  (LinearEquiv.ofInjective i_g hi).symm.toLinearMap.comp (complRetract hGV)

@[simp, grind =]
theorem injComplRetract_apply_left {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) (a : g) :
    injComplRetract hi hGV (i_g a) = a := by
  change (LinearEquiv.ofInjective i_g hi).symm
    (complRetract hGV (LinearMap.rangeRestrict i_g a : E)) = a
  rw [complRetract_apply_left]
  exact (LinearEquiv.ofInjective i_g hi).symm_apply_apply a

@[simp, grind =]
theorem injComplRetract_apply_right {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) (y : V) :
    injComplRetract hi hGV (y : E) = 0 := by
  change (LinearEquiv.ofInjective i_g hi).symm (complRetract hGV (y : E)) = 0
  rw [complRetract_apply_right, map_zero]

theorem i_g_injComplRetract {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) (z : E) :
    i_g (injComplRetract hi hGV z) = (complRetract hGV z : E) := by
  change ((LinearEquiv.ofInjective i_g hi)
    ((LinearEquiv.ofInjective i_g hi).symm (complRetract hGV z)) : E) =
      (complRetract hGV z : E)
  rw [LinearEquiv.apply_symm_apply]

theorem injComplRetract_add_complProj {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) (z : E) :
    i_g (injComplRetract hi hGV z) + (complProj hGV z : E) = z := by
  rw [i_g_injComplRetract hi hGV z, complRetract_add_complProj hGV z]

/-- Canonical $k$-linear isomorphism `(g × V) ≃ₗ[k] E` induced by an injective linear map
`i_g : g →ₗ[k] E` and complement `hGV : IsCompl (LinearMap.range i_g) V`. -/
noncomputable def isComplLinearEquiv {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) :
    (g × V) ≃ₗ[k] E where
  toFun u := i_g u.1 + (u.2 : E)
  invFun z := (injComplRetract hi hGV z, complProj hGV z)
  left_inv u := by
    ext
    · simp only [map_add, injComplRetract_apply_left, injComplRetract_apply_right, add_zero]
    · change (complProj hGV ((LinearMap.rangeRestrict i_g u.1 : E) + (u.2 : E)) : E) = (u.2 : E)
      rw [map_add, complProj_apply_left, complProj_apply_right, zero_add]
  right_inv z := injComplRetract_add_complProj hi hGV z
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, RingHom.id_apply,
      smul_add]

@[simp, grind =]
theorem isComplLinearEquiv_apply {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) (u : g × V) :
    isComplLinearEquiv hi hGV u = i_g u.1 + (u.2 : E) := rfl

@[simp, grind =]
theorem isComplLinearEquiv_symm_apply {k : Type*} [CommRing k] {g E : Type*}
    [AddCommGroup g] [Module k g] [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V) (z : E) :
    (isComplLinearEquiv hi hGV).symm z = (injComplRetract hi hGV z, complProj hGV z) := rfl

/-- Transport an extending structure `Ω` on a fixed complement `V`
(`hGV : IsCompl (LinearMap.range i_g) V`) to a `SubalgebraExtension` on `E`. -/
noncomputable def extensionOfIsCompl {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)
    (Ω : ExtendingStructure lam P_g V) :
    SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g := by
  let e := isComplLinearEquiv hi hGV
  have hup := (isUnifiedProduct_iff_isExtendingStructure hP_g Ω.1).2 Ω.2
  let br : E →ₗ[k] E →ₗ[k] E :=
    { toFun := fun x ↦
        { toFun := fun y ↦ e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm y))
          map_add' := fun y z ↦ by
            rw [map_add, ← e.map_add]
            exact congrArg e (Prod.ext (by simp [lie_add]; abel) (by simp; abel))
          map_smul' := fun c y ↦ by
            rw [map_smul, RingHom.id_apply, ← e.map_smul]
            exact congrArg e (Prod.ext (by simp [lie_smul, smul_add, smul_sub])
              (by simp [smul_add, smul_sub])) }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        change e (unifiedCoreBracket Ω.1 (e.symm (x + y)) (e.symm z)) =
          e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm z)) +
            e (unifiedCoreBracket Ω.1 (e.symm y) (e.symm z))
        rw [map_add, ← e.map_add]
        exact congrArg e (Prod.ext (by simp [add_lie]; abel) (by simp; abel))
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
        change e (unifiedCoreBracket Ω.1 (e.symm (c • x)) (e.symm z)) =
          c • e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm z))
        rw [map_smul, ← e.map_smul]
        exact congrArg e (Prod.ext (by simp [smul_lie, smul_add, smul_sub])
          (by simp [smul_add, smul_sub])) }
  let opE : E →ₗ[k] E := e.toLinearMap.comp ((unifiedCoreOp P_g Ω.1).comp e.symm.toLinearMap)
  refine ⟨⟨⟨br, fun x ↦ ?_, fun x y z ↦ ?_⟩, opE, fun x y ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩⟩
  · change e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm x)) = 0
    rw [hup.1 (e.symm x), map_zero]
  · change e (unifiedCoreBracket Ω.1 (e.symm x)
        (e.symm (e (unifiedCoreBracket Ω.1 (e.symm y) (e.symm z))))) =
      e (unifiedCoreBracket Ω.1 (e.symm (e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm y))))
        (e.symm z)) +
      e (unifiedCoreBracket Ω.1 (e.symm y)
        (e.symm (e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm z)))))
    simp only [e.symm_apply_apply, ← e.map_add]
    exact congrArg e (hup.2.1 (e.symm x) (e.symm y) (e.symm z))
  · change e (unifiedCoreBracket Ω.1 (e.symm (e (unifiedCoreOp P_g Ω.1 (e.symm x))))
        (e.symm (e (unifiedCoreOp P_g Ω.1 (e.symm y))))) =
      e (unifiedCoreOp P_g Ω.1 (e.symm
        (e (unifiedCoreBracket Ω.1 (e.symm (e (unifiedCoreOp P_g Ω.1 (e.symm x)))) (e.symm y)) +
         e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm (e (unifiedCoreOp P_g Ω.1 (e.symm y))))) +
         lam • e (unifiedCoreBracket Ω.1 (e.symm x) (e.symm y)))))
    simp only [e.symm_apply_apply, ← e.map_smul, ← e.map_add]
    exact congrArg e (hup.2.2 (e.symm x) (e.symm y))
  · change e (unifiedCoreBracket Ω.1 (e.symm (i_g a)) (e.symm (i_g b))) = i_g ⁅a, b⁆
    have hs (c : g) : e.symm (i_g c) = (c, 0) :=
      e.symm_apply_eq.mpr (by change i_g c = isComplLinearEquiv hi hGV (c, 0); simp)
    rw [hs a, hs b]
    change isComplLinearEquiv hi hGV (unifiedCoreBracket Ω.1 (a, 0) (b, 0)) = i_g ⁅a, b⁆
    simp
  · change e (unifiedCoreOp P_g Ω.1 (e.symm (i_g a))) = i_g (P_g a)
    have hs : e.symm (i_g a) = (a, 0) :=
      e.symm_apply_eq.mpr (by change i_g a = isComplLinearEquiv hi hGV (a, 0); simp)
    rw [hs]
    change isComplLinearEquiv hi hGV (unifiedCoreOp P_g Ω.1 (a, 0)) = i_g (P_g a)
    simp

/-- Canonical Rota–Baxter Lie algebra isomorphism `(UnifiedProduct Ω, unifiedOp Ω) ≃
(extensionOfIsCompl hP_g hi hGV Ω)` stabilizing `g` and co-stabilizing `V`. -/
noncomputable def unifiedProductEquivExtensionOfIsCompl {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)
    (Ω : ExtendingStructure lam P_g V) :
    LieAlgebra.RotaBaxterLieEquiv (unifiedOp Ω)
      (RotaBaxterLieOn.Space.op (extensionOfIsCompl hP_g hi hGV Ω).1) where
  toFun u := ⟨isComplLinearEquiv hi hGV (u.fst, u.snd)⟩
  invFun w :=
    let y := (isComplLinearEquiv hi hGV).symm w.toCarrier
    ⟨y.1, y.2⟩
  left_inv u := by
    have h := (isComplLinearEquiv hi hGV).symm_apply_apply (u.fst, u.snd)
    exact UnifiedProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  right_inv w :=
    RotaBaxterLieOn.Space.toCarrier_injective
      ((isComplLinearEquiv hi hGV).apply_symm_apply w.toCarrier)
  map_add' u v :=
    RotaBaxterLieOn.Space.toCarrier_injective
      ((isComplLinearEquiv hi hGV).map_add (u.fst, u.snd) (v.fst, v.snd))
  map_smul' c u :=
    RotaBaxterLieOn.Space.toCarrier_injective
      ((isComplLinearEquiv hi hGV).map_smul c (u.fst, u.snd))
  map_lie' {u v} := by
    apply RotaBaxterLieOn.Space.toCarrier_injective
    change isComplLinearEquiv hi hGV (unifiedCoreBracket Ω.1 (u.fst, u.snd) (v.fst, v.snd)) =
      isComplLinearEquiv hi hGV
        (unifiedCoreBracket Ω.1
          ((isComplLinearEquiv hi hGV).symm (isComplLinearEquiv hi hGV (u.fst, u.snd)))
          ((isComplLinearEquiv hi hGV).symm (isComplLinearEquiv hi hGV (v.fst, v.snd))))
    simp only [LinearEquiv.symm_apply_apply]
  map_rb' u := by
    apply RotaBaxterLieOn.Space.toCarrier_injective
    change isComplLinearEquiv hi hGV (unifiedCoreOp P_g Ω.1 (u.fst, u.snd)) =
      isComplLinearEquiv hi hGV
        (unifiedCoreOp P_g Ω.1
          ((isComplLinearEquiv hi hGV).symm (isComplLinearEquiv hi hGV (u.fst, u.snd))))
    simp only [LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem unifiedProductEquivExtensionOfIsCompl_toCarrier {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)
    (Ω : ExtendingStructure lam P_g V) (u : UnifiedProduct Ω) :
    (unifiedProductEquivExtensionOfIsCompl hP_g hi hGV Ω u).toCarrier =
      i_g u.fst + (u.snd : E) := rfl

/-- Extract the extending structure on a fixed complement `V`
(`hGV : IsCompl (LinearMap.range i_g) V`) induced by a `SubalgebraExtension` `S` on `E`. -/
noncomputable def extendingStructureOfIsCompl {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    ExtendingStructure lam P_g V := by
  let p := injComplRetract hi hGV
  let π := complProj hGV
  let e := isComplLinearEquiv hi hGV
  let Ω₀ : ExtendingMaps k g V :=
    { tril :=
        { toFun := fun x ↦
            { toFun := fun a ↦ π (S.1.ops.bracket (x : E) (i_g a))
              map_add' := fun a b ↦ by simp only [map_add]
              map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply] }
          map_add' := fun x y ↦ LinearMap.ext fun a ↦ by
            simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk,
              AddHom.coe_mk]
          map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by
            simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply] }
      trir :=
        { toFun := fun x ↦
            { toFun := fun a ↦ p (S.1.ops.bracket (x : E) (i_g a))
              map_add' := fun a b ↦ by simp only [map_add]
              map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply] }
          map_add' := fun x y ↦ LinearMap.ext fun a ↦ by
            simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk,
              AddHom.coe_mk]
          map_smul' := fun c x ↦ LinearMap.ext fun a ↦ by
            simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply] }
      f :=
        { toFun := fun x ↦
            { toFun := fun y ↦ p (S.1.ops.bracket (x : E) (y : E))
              map_add' := fun y z ↦ by simp only [Submodule.coe_add, map_add]
              map_smul' := fun c y ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
          map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
            simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk,
              AddHom.coe_mk]
          map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
            simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply] }
      bracketV :=
        { toFun := fun x ↦
            { toFun := fun y ↦ π (S.1.ops.bracket (x : E) (y : E))
              map_add' := fun y z ↦ by simp only [Submodule.coe_add, map_add]
              map_smul' := fun c y ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
          map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
            simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.coe_mk,
              AddHom.coe_mk]
          map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
            simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply] }
      P1 :=
        { toFun := fun x ↦ p (S.1.op (x : E))
          map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]
          map_smul' := fun c x ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] }
      P2 :=
        { toFun := fun x ↦ π (S.1.op (x : E))
          map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]
          map_smul' := fun c x ↦ by simp only [SetLike.val_smul, map_smul, RingHom.id_apply] } }
  have hbr : ∀ u v : g × V, e (unifiedCoreBracket Ω₀ u v) = S.1.ops.bracket (e u) (e v) := by
    intro u v
    have h1 := injComplRetract_add_complProj hi hGV (S.1.ops.bracket (u.2 : E) (i_g v.1))
    have h2 := injComplRetract_add_complProj hi hGV (S.1.ops.bracket (v.2 : E) (i_g u.1))
    have h3 := injComplRetract_add_complProj hi hGV (S.1.ops.bracket (u.2 : E) (v.2 : E))
    simp only [e, isComplLinearEquiv_apply, unifiedCoreBracket_fst, unifiedCoreBracket_snd, Ω₀, p,
      π, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_sub, map_add, map_sub,
      LinearMap.add_apply, S.2.1 u.1 v.1, LieAlgebraOps.ofInstances_bracket,
      S.1.ops.skew (i_g u.1) (v.2 : E)]
    calc i_g ⁅u.1, v.1⁆ + i_g (injComplRetract hi hGV (S.1.ops.bracket (u.2 : E) (i_g v.1))) -
          i_g (injComplRetract hi hGV (S.1.ops.bracket (v.2 : E) (i_g u.1))) +
          i_g (injComplRetract hi hGV (S.1.ops.bracket (u.2 : E) (v.2 : E))) +
          ((complProj hGV (S.1.ops.bracket (u.2 : E) (v.2 : E)) : E) +
           (complProj hGV (S.1.ops.bracket (u.2 : E) (i_g v.1)) : E) -
           (complProj hGV (S.1.ops.bracket (v.2 : E) (i_g u.1)) : E))
        = i_g ⁅u.1, v.1⁆ +
            (i_g (injComplRetract hi hGV (S.1.ops.bracket (u.2 : E) (i_g v.1))) +
             (complProj hGV (S.1.ops.bracket (u.2 : E) (i_g v.1)) : E)) -
            (i_g (injComplRetract hi hGV (S.1.ops.bracket (v.2 : E) (i_g u.1))) +
             (complProj hGV (S.1.ops.bracket (v.2 : E) (i_g u.1)) : E)) +
            (i_g (injComplRetract hi hGV (S.1.ops.bracket (u.2 : E) (v.2 : E))) +
             (complProj hGV (S.1.ops.bracket (u.2 : E) (v.2 : E)) : E)) := by abel
      _ = i_g ⁅u.1, v.1⁆ + S.1.ops.bracket (u.2 : E) (i_g v.1) +
            (-S.1.ops.bracket (v.2 : E) (i_g u.1) + S.1.ops.bracket (u.2 : E) (v.2 : E)) := by
          rw [h1, h2, h3]; abel
  have hop : ∀ u : g × V, e (unifiedCoreOp P_g Ω₀ u) = S.1.op (e u) := by
    intro u
    have h1 := injComplRetract_add_complProj hi hGV (S.1.op (u.2 : E))
    simp only [e, isComplLinearEquiv_apply, unifiedCoreOp_fst, unifiedCoreOp_snd, Ω₀, p, π,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, S.2.2 u.1]
    rw [add_assoc, h1]
  refine ⟨Ω₀, (isUnifiedProduct_iff_isExtendingStructure hP_g Ω₀).1 ⟨?_, ?_, ?_⟩⟩
  · intro u
    apply e.injective
    rw [map_zero, hbr, S.1.ops.lie_self]
  · intro u v w
    apply e.injective
    simp only [map_add, hbr]
    exact S.1.ops.leibniz_lie _ _ _
  · intro u v
    apply e.injective
    rw [hbr, hop, hop, hop]
    simp only [map_add, map_smul, hbr, hop]
    exact (S.1.isRB _ _).trans (by simp only [map_add, map_smul])

/-- Transporting `extendingStructureOfIsCompl hP_g hi hGV S` back along `hGV` recovers `S`
identically. -/
@[simp]
theorem extensionOfIsCompl_extendingStructureOfIsCompl {k : Type*} [CommRing k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {lam : k} {P_g : g →ₗ[k] g}
    (hP_g : LieAlgebra.IsRotaBaxterLieOperator lam P_g)
    {E : Type*} [AddCommGroup E] [Module k E]
    {i_g : g →ₗ[k] E} (hi : Function.Injective i_g)
    {V : Submodule k E} (hGV : IsCompl (LinearMap.range i_g) V)
    (S : SubalgebraExtension lam (LieAlgebraOps.ofInstances k g) P_g i_g) :
    extensionOfIsCompl hP_g hi hGV (extendingStructureOfIsCompl hP_g hi hGV S) = S := by
  let e := isComplLinearEquiv hi hGV
  apply Subtype.ext
  refine RotaBaxterLieOn.ext (LieAlgebraOps.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_))
    (LinearMap.ext fun z ↦ ?_)
  · change e (unifiedCoreBracket (extendingStructureOfIsCompl hP_g hi hGV S).1
        (e.symm x) (e.symm y)) = S.1.ops.bracket x y
    have h1 := injComplRetract_add_complProj hi hGV
      (S.1.ops.bracket ((e.symm x).2 : E) (i_g (e.symm y).1))
    have h2 := injComplRetract_add_complProj hi hGV
      (S.1.ops.bracket ((e.symm y).2 : E) (i_g (e.symm x).1))
    have h3 := injComplRetract_add_complProj hi hGV
      (S.1.ops.bracket ((e.symm x).2 : E) ((e.symm y).2 : E))
    have hx : i_g (e.symm x).1 + ((e.symm x).2 : E) = x := e.apply_symm_apply x
    have hy : i_g (e.symm y).1 + ((e.symm y).2 : E) = y := e.apply_symm_apply y
    simp only [e, isComplLinearEquiv_apply, unifiedCoreBracket_fst, unifiedCoreBracket_snd,
      extendingStructureOfIsCompl, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
      Submodule.coe_sub, map_add, map_sub]
    calc i_g ⁅(e.symm x).1, (e.symm y).1⁆ +
          i_g (injComplRetract hi hGV (S.1.ops.bracket ((e.symm x).2 : E) (i_g (e.symm y).1))) -
          i_g (injComplRetract hi hGV (S.1.ops.bracket ((e.symm y).2 : E) (i_g (e.symm x).1))) +
          i_g (injComplRetract hi hGV (S.1.ops.bracket ((e.symm x).2 : E) ((e.symm y).2 : E))) +
          ((complProj hGV (S.1.ops.bracket ((e.symm x).2 : E) ((e.symm y).2 : E)) : E) +
           (complProj hGV (S.1.ops.bracket ((e.symm x).2 : E) (i_g (e.symm y).1)) : E) -
           (complProj hGV (S.1.ops.bracket ((e.symm y).2 : E) (i_g (e.symm x).1)) : E))
        = i_g ⁅(e.symm x).1, (e.symm y).1⁆ +
            (i_g (injComplRetract hi hGV
                (S.1.ops.bracket ((e.symm x).2 : E) (i_g (e.symm y).1))) +
             (complProj hGV (S.1.ops.bracket ((e.symm x).2 : E) (i_g (e.symm y).1)) : E)) -
            (i_g (injComplRetract hi hGV
                (S.1.ops.bracket ((e.symm y).2 : E) (i_g (e.symm x).1))) +
             (complProj hGV (S.1.ops.bracket ((e.symm y).2 : E) (i_g (e.symm x).1)) : E)) +
            (i_g (injComplRetract hi hGV
                (S.1.ops.bracket ((e.symm x).2 : E) ((e.symm y).2 : E))) +
             (complProj hGV (S.1.ops.bracket ((e.symm x).2 : E) ((e.symm y).2 : E)) : E)) := by
          abel
      _ = S.1.ops.bracket (i_g (e.symm x).1) (i_g (e.symm y).1) +
            S.1.ops.bracket ((e.symm x).2 : E) (i_g (e.symm y).1) +
            S.1.ops.bracket (i_g (e.symm x).1) ((e.symm y).2 : E) +
            S.1.ops.bracket ((e.symm x).2 : E) ((e.symm y).2 : E) := by
          have hbr_g : i_g ⁅(e.symm x).1, (e.symm y).1⁆ =
              S.1.ops.bracket (i_g (e.symm x).1) (i_g (e.symm y).1) :=
            (S.2.1 _ _).symm
          rw [h1, h2, h3, hbr_g, S.1.ops.skew (i_g (e.symm x).1) ((e.symm y).2 : E)]
          abel
      _ = S.1.ops.bracket x y := by
          conv_rhs => rw [← hx, ← hy]
          simp only [map_add, LinearMap.add_apply]; abel
  · change e (unifiedCoreOp P_g (extendingStructureOfIsCompl hP_g hi hGV S).1 (e.symm z)) = S.1.op z
    have h1 := injComplRetract_add_complProj hi hGV (S.1.op ((e.symm z).2 : E))
    have hz : i_g (e.symm z).1 + ((e.symm z).2 : E) = z := e.apply_symm_apply z
    simp only [e, isComplLinearEquiv_apply, unifiedCoreOp_fst, unifiedCoreOp_snd,
      extendingStructureOfIsCompl, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    rw [add_assoc, h1, ← S.2.2, ← map_add, hz]

end SubalgebraExtensions

/-! ### 2. Canonical Non-Abelian Witness on `TauCeti.LieAlgebra.AffineLine ℚ` -/

section Examples

open TauCeti.LieAlgebra

/-- The 1-dimensional translation Lie subalgebra of `AffineLine ℚ`, closed under `projOp ℚ`. -/
def affineLineTranslationSubalgebra : LieSubalgebra ℚ (AffineLine ℚ) :=
  (AffineLine.translationIdeal ℚ).toLieSubalgebra

/-- Closure of `affineLineTranslationSubalgebra` under the weight-`(-1)` Rota–Baxter operator
`AffineLine.projOp ℚ`. -/
theorem affineLineTranslationSubalgebra_isRotaBaxterClosed :
    affineLineTranslationSubalgebra.IsRotaBaxterClosed (AffineLine.projOp ℚ) := by
  intro x hx
  change x ∈ AffineLine.translationIdeal ℚ at hx
  change (AffineLine.projOp ℚ x) ∈ AffineLine.translationIdeal ℚ
  rw [AffineLine.mem_translationIdeal] at hx ⊢
  simp [hx]

/-- The 1-dimensional dilation complement submodule `ℚ · (1, 0)` in `AffineLine ℚ`. -/
def affineLineDilationSubmodule : Submodule ℚ (AffineLine ℚ) :=
  Submodule.span ℚ {AffineLine.dilation ℚ}

/-- `affineLineTranslationSubalgebra` and `affineLineDilationSubmodule` are complementary
subspaces in `AffineLine ℚ`. -/
theorem affineLineIsCompl :
    IsCompl (LinearMap.range affineLineTranslationSubalgebra.toSubmodule.subtype)
      affineLineDilationSubmodule := by
  rw [Submodule.range_subtype, isCompl_iff]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext u
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hu1, hu2⟩
      change u ∈ AffineLine.translationIdeal ℚ at hu1
      have h1 : u.1 = 0 := (AffineLine.mem_translationIdeal (u := u)).mp hu1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      have hc : c = 0 := by simpa [AffineLine.fst_dilation] using h1
      simp [hc]
    · rintro rfl
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · ext u
    simp only [Submodule.mem_top, iff_true]
    have hu : u = u.2 • AffineLine.translation ℚ + u.1 • AffineLine.dilation ℚ := by
      apply AffineLine.ext <;>
        simp [AffineLine.fst_translation, AffineLine.snd_translation,
          AffineLine.fst_dilation, AffineLine.snd_dilation]
    rw [hu]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    change u.2 • AffineLine.translation ℚ ∈ AffineLine.translationIdeal ℚ
    rw [AffineLine.mem_translationIdeal]
    simp [AffineLine.fst_translation]

/-- Weight-`(-1)` extending structure on `affineLineDilationSubmodule` over
`affineLineTranslationSubalgebra` induced by `(AffineLine ℚ, AffineLine.projOp ℚ)`. -/
noncomputable def affineLineExtendingStructure :
    ExtendingStructure (-1 : ℚ)
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineDilationSubmodule :=
  extendingStructureOfIsCompl
    (LieSubalgebra.isRotaBaxterLieOperator_rotaBaxterOp
      (AffineLine.isRotaBaxterLieOperator_projOp ℚ)
      affineLineTranslationSubalgebra affineLineTranslationSubalgebra_isRotaBaxterClosed)
    (fun _ _ h ↦ Subtype.ext h) affineLineIsCompl
    ⟨RotaBaxterLieOn.ofInstances ℚ (-1 : ℚ) (AffineLine ℚ)
      (AffineLine.isRotaBaxterLieOperator_projOp ℚ), fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The unified product `UnifiedProduct affineLineExtendingStructure` is non-abelian and carries a
nonzero Rota–Baxter operator. -/
theorem affineLineUnifiedProduct_nonabelian :
    ∃ u v : UnifiedProduct affineLineExtendingStructure,
      ⁅u, v⁆ ≠ 0 ∧ unifiedOp affineLineExtendingStructure v ≠ 0 := by
  let S₀ : SubalgebraExtension (-1 : ℚ)
      (LieAlgebraOps.ofInstances ℚ affineLineTranslationSubalgebra)
      (affineLineTranslationSubalgebra.rotaBaxterOp (AffineLine.projOp ℚ)
        affineLineTranslationSubalgebra_isRotaBaxterClosed)
      affineLineTranslationSubalgebra.toSubmodule.subtype :=
    ⟨RotaBaxterLieOn.ofInstances ℚ (-1 : ℚ) (AffineLine ℚ)
      (AffineLine.isRotaBaxterLieOperator_projOp ℚ), fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hi : Function.Injective affineLineTranslationSubalgebra.toSubmodule.subtype :=
    fun _ _ h ↦ Subtype.ext h
  have hrb := LieSubalgebra.isRotaBaxterLieOperator_rotaBaxterOp
    (AffineLine.isRotaBaxterLieOperator_projOp ℚ)
    affineLineTranslationSubalgebra affineLineTranslationSubalgebra_isRotaBaxterClosed
  let φ := unifiedProductEquivExtensionOfIsCompl hrb hi affineLineIsCompl
    affineLineExtendingStructure
  have hS : extensionOfIsCompl hrb hi affineLineIsCompl affineLineExtendingStructure = S₀ :=
    extensionOfIsCompl_extendingStructureOfIsCompl hrb hi affineLineIsCompl S₀
  have ht_mem : AffineLine.translation ℚ ∈ affineLineTranslationSubalgebra := by
    change AffineLine.translation ℚ ∈ AffineLine.translationIdeal ℚ
    rw [AffineLine.mem_translationIdeal, AffineLine.fst_translation]
  let u : UnifiedProduct affineLineExtendingStructure :=
    ⟨⟨AffineLine.translation ℚ, ht_mem⟩, 0⟩
  let v : UnifiedProduct affineLineExtendingStructure :=
    ⟨0, ⟨AffineLine.dilation ℚ, Submodule.subset_span rfl⟩⟩
  refine ⟨u, v, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun w ↦ (φ w).toCarrier) h
    rw [φ.map_lie, map_zero, RotaBaxterLieOn.Space.zero_toCarrier,
      RotaBaxterLieOn.Space.bracket_toCarrier] at h1
    change (extensionOfIsCompl hrb hi affineLineIsCompl affineLineExtendingStructure).1.ops.bracket
      (AffineLine.translation ℚ + 0) (0 + AffineLine.dilation ℚ) = 0 at h1
    rw [hS, add_zero, zero_add] at h1
    have hs := congrArg Prod.snd h1
    simp [S₀, RotaBaxterLieOn.ofInstances, AffineLine.snd_lie, AffineLine.fst_translation,
      AffineLine.snd_translation, AffineLine.fst_dilation, AffineLine.snd_dilation] at hs
  · intro h
    have h1 := congrArg (fun w ↦ (φ w).toCarrier) h
    rw [φ.map_rb, map_zero, RotaBaxterLieOn.Space.zero_toCarrier,
      RotaBaxterLieOn.Space.op_toCarrier] at h1
    change (extensionOfIsCompl hrb hi affineLineIsCompl affineLineExtendingStructure).1.op
      (0 + AffineLine.dilation ℚ) = 0 at h1
    rw [hS, zero_add] at h1
    have hf := congrArg Prod.fst h1
    simp [S₀, RotaBaxterLieOn.ofInstances, AffineLine.fst_dilation] at hf

end Examples

end Papers.arxiv_2306_15874
