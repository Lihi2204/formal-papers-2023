module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitheou, Sylvain Attan, Kinvi
   Kangni, "Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras",
   arXiv:2308.04203, https://arxiv.org/abs/2308.04203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04203.Basic
public import Papers.arxiv_2308_04203.Derivations
public import Papers.arxiv_2308_04203.CentralExtensions

/-!
# Relative Rota-Baxter Operators and Linear Deformations

Formalization of the relative Rota-Baxter cohomology complex, linear deformations of relative
Rota-Baxter operators and Hom-Jacobi-Jordan multiplications, Nijenhuis operators, and morphisms
and equivalences of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras from
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`).

## Main declarations

- `Papers.arxiv_2308_04203.IsRelRotaBaxter`, `Papers.arxiv_2308_04203.IsRotaBaxter`:
  relative and ordinary Rota-Baxter operators on Hom-Jacobi-Jordan algebras.
- `Papers.arxiv_2308_04203.rbInducedHomAlgebra`,
  `Papers.arxiv_2308_04203.isHomJacobiJordan_rbInducedHomAlgebra`,
  `Papers.arxiv_2308_04203.rbInducedHomAlgebraHom`: induced Hom-Jacobi-Jordan algebra structure
  `(V, *_T, φ)` associated to a relative Rota-Baxter operator `T`.
- `Papers.arxiv_2308_04203.rbInducedRep`,
  `Papers.arxiv_2308_04203.isHomJacobiJordanRep_rbInducedRep`,
  `Papers.arxiv_2308_04203.rbCohomology`: induced representation `(A, ρ_T, α)` of `(V, *_T, φ)`
  and the resulting relative Rota-Baxter cohomology spaces.
- `Papers.arxiv_2308_04203.GeneratesLinearRBDeformation`,
  `Papers.arxiv_2308_04203.generatesLinearRBDeformation_iff`,
  `Papers.arxiv_2308_04203.generatesLinearRBDeformation_iff_rb_and_der`: linear deformations
  `T + t Z` of a relative Rota-Baxter operator governed by relative Rota-Baxter equations and
  `0`-derivations.
- `Papers.arxiv_2308_04203.linearDeformHomAlgebra`,
  `Papers.arxiv_2308_04203.GeneratesLinearAlgDeformation`,
  `Papers.arxiv_2308_04203.generatesLinearAlgDeformation_iff`,
  `Papers.arxiv_2308_04203.AreEquivalentLinearAlgDeformations`,
  `Papers.arxiv_2308_04203.linearDeform_cohomologous_of_equiv`: linear deformations of regular
  Hom-Jacobi-Jordan algebras and invariance of the cohomology class in `H^2_{ad_{-1}}(A, A)`.
- `Papers.arxiv_2308_04203.nijenhuisMul`, `Papers.arxiv_2308_04203.IsNijenhuisOperator`,
  `Papers.arxiv_2308_04203.nijenhuis_generates_trivial_linearDeform`,
  `Papers.arxiv_2308_04203.inducedLinearAlgDeformation_of_rbDeformation`: Nijenhuis operators,
  triviality of their induced deformations, and passage from relative Rota-Baxter deformations to
  induced algebra deformations.
- `Papers.arxiv_2308_04203.RelRotaBaxterMorphism`, `Papers.arxiv_2308_04203.RelRotaBaxterIso`,
  `Papers.arxiv_2308_04203.RelRotaBaxterIso.symm`,
  `Papers.arxiv_2308_04203.RelRotaBaxterMorphism.toInducedHomAlgebraHom`,
  `Papers.arxiv_2308_04203.conjRelRotaBaxter`: morphisms, isomorphisms, induced algebra
  morphisms, and conjugation of relative Rota-Baxter operators.

All proofs in this file are complete under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

/-! ### Relative Rota-Baxter Operators and Induced Structures -/

section RelRotaBaxter

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A `K`-linear map `T : V →ₗ[K] A` is a **relative Rota-Baxter operator** on a multiplicative
Hom-algebra `H = (A, *, α)` with respect to a left structure map `(V, ρ, φ)` if `T ∘ φ = α ∘ T`
and `T(u) * T(v) = T(ρ(T(u)) v + ρ(T(v)) u)` for all `u, v ∈ V`. -/
structure IsRelRotaBaxter (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) : Prop where
  /-- Commutation with the twisting maps: `T ∘ φ = α ∘ T`. -/
  comp_twist : T.comp M.twist = H.twist.comp T
  /-- Rota-Baxter identity: `T(u) * T(v) = T(ρ(T(u)) v + ρ(T(v)) u)`. -/
  mul_apply : ∀ u v : V, H.mul (T u) (T v) = T (ρ.act (T u) v + ρ.act (T v) u)

/-- Characterization of `IsRelRotaBaxter`. -/
theorem isRelRotaBaxter_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) :
    IsRelRotaBaxter H M ρ T ↔
      T.comp M.twist = H.twist.comp T ∧
      ∀ u v : V, H.mul (T u) (T v) = T (ρ.act (T u) v + ρ.act (T v) u) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.mul_apply⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- Pointwise commutation of a relative Rota-Baxter operator with the twisting maps. -/
theorem IsRelRotaBaxter.map_twist {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T : V →ₗ[K] A}
    (hT : IsRelRotaBaxter H M ρ T) (u : V) :
    T (M.twist u) = H.twist (T u) :=
  DFunLike.congr_fun hT.comp_twist u

/-- A `K`-linear endomorphism `T : A →ₗ[K] A` is a **Rota-Baxter operator** on `H` if it is a
relative Rota-Baxter operator with respect to the adjoint representation `adjointRep H`. -/
def IsRotaBaxter (H : HomAlgebra K A) (T : A →ₗ[K] A) : Prop :=
  IsRelRotaBaxter H H.toHomModule (adjointRep H) T

/-- Characterization of `IsRotaBaxter`. -/
theorem isRotaBaxter_iff (H : HomAlgebra K A) (T : A →ₗ[K] A) :
    IsRotaBaxter H T ↔
      T.comp H.twist = H.twist.comp T ∧
      ∀ x y : A, H.mul (T x) (T y) = T (H.mul (T x) y + H.mul (T y) x) :=
  isRelRotaBaxter_iff H H.toHomModule (adjointRep H) T

/-- The multiplicative Hom-algebra `(V, *_T, φ)` induced on `V` by a relative Rota-Baxter
operator `T : V →ₗ[K] A`, with multiplication `u *_T v = ρ(T(u)) v + ρ(T(v)) u`. -/
def rbInducedHomAlgebra (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A)
    (hT : IsRelRotaBaxter H M ρ T) : HomAlgebra K V where
  twist := M.twist
  mul :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ρ.act (T u) v + ρ.act (T v) u
          map_add' := fun v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun r v ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_add] }
  map_mul' u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, ρ.map_twist, hT.map_twist]

/-- Evaluation of the twisting map of `rbInducedHomAlgebra`. -/
@[simp, grind =]
theorem rbInducedHomAlgebra_twist (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) (hT : IsRelRotaBaxter H M ρ T) :
    (rbInducedHomAlgebra H M ρ T hT).twist = M.twist := rfl

/-- Evaluation of the multiplication of `rbInducedHomAlgebra`. -/
@[simp, grind =]
theorem rbInducedHomAlgebra_mul_apply (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) (hT : IsRelRotaBaxter H M ρ T)
    (u v : V) :
    (rbInducedHomAlgebra H M ρ T hT).mul u v = ρ.act (T u) v + ρ.act (T v) u := rfl

/-- The induced Hom-algebra `(V, *_T, φ)` of a relative Rota-Baxter operator on a
Hom-Jacobi-Jordan algebra `H` with respect to a representation `(V, ρ, φ)` is a
Hom-Jacobi-Jordan algebra. -/
theorem isHomJacobiJordan_rbInducedHomAlgebra {H : HomAlgebra K A}
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} [IsHomJacobiJordanRep H M ρ]
    (T : V →ₗ[K] A) (hT : IsRelRotaBaxter H M ρ T) :
    IsHomJacobiJordan (rbInducedHomAlgebra H M ρ T hT) where
  mul_comm u v := add_comm _ _
  hom_jacobi u v w := by
    have hterm : ∀ a b c : V,
        (rbInducedHomAlgebra H M ρ T hT).mul
            ((rbInducedHomAlgebra H M ρ T hT).mul a b)
            ((rbInducedHomAlgebra H M ρ T hT).twist c) =
          -ρ.act (H.twist (T a)) (ρ.act (T b) c) - ρ.act (H.twist (T b)) (ρ.act (T a) c) +
            ρ.act (H.twist (T c)) (ρ.act (T a) b) + ρ.act (H.twist (T c)) (ρ.act (T b) a) := by
      intro a b c
      simp only [rbInducedHomAlgebra_mul_apply, rbInducedHomAlgebra_twist]
      rw [← hT.mul_apply a b, hT.map_twist c]
      simp only [IsHomJacobiJordanRep.mul_twist_apply, map_add]
      abel
    rw [homJacobian_def, hterm u v w, hterm v w u, hterm w u v]
    abel

/-- A relative Rota-Baxter operator `T : V →ₗ[K] A` defines a Hom-algebra morphism from
`(V, *_T, φ)` to `H`. -/
def rbInducedHomAlgebraHom (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A)
    (hT : IsRelRotaBaxter H M ρ T) :
    HomAlgebraHom (rbInducedHomAlgebra H M ρ T hT) H where
  toLinearMap := T
  map_twist' := hT.map_twist
  map_mul' u v := (hT.mul_apply u v).symm

/-- Evaluation of `rbInducedHomAlgebraHom`. -/
@[simp, grind =]
theorem rbInducedHomAlgebraHom_apply (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) (hT : IsRelRotaBaxter H M ρ T) (u : V) :
    rbInducedHomAlgebraHom H M ρ T hT u = T u := rfl

/-- The induced left action `ρ_T : V →ₗ[K] A →ₗ[K] A` of `(V, *_T, φ)` on `(A, α)` given by
`ρ_T(u)(x) = T(u) * x - T(ρ(x) u)`. -/
def rbInducedRep (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A)
    (hT : IsRelRotaBaxter H M ρ T) :
    HomAlgebra.LeftAction (rbInducedHomAlgebra H M ρ T hT) H.toHomModule where
  act :=
    { toFun := fun u ↦
        { toFun := fun x ↦ H.mul (T u) x - T (ρ.act x u)
          map_add' := fun x₁ x₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun r x ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun x ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r u ↦ LinearMap.ext fun x ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_sub] }
  map_twist' u x := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, rbInducedHomAlgebra_twist, map_sub,
      H.map_mul, ← hT.map_twist, ρ.map_twist]

/-- Evaluation of `rbInducedRep`. -/
@[simp, grind =]
theorem rbInducedRep_apply (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A) (hT : IsRelRotaBaxter H M ρ T)
    (u : V) (x : A) :
    (rbInducedRep H M ρ T hT).act u x = H.mul (T u) x - T (ρ.act x u) := rfl

/-- The triple `(A, ρ_T, α)` is a representation of the induced Hom-Jacobi-Jordan algebra
`(V, *_T, φ)`. -/
theorem isHomJacobiJordanRep_rbInducedRep {H : HomAlgebra K A} [IsHomJacobiJordan H]
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} [IsHomJacobiJordanRep H M ρ]
    (T : V →ₗ[K] A) (hT : IsRelRotaBaxter H M ρ T) :
    IsHomJacobiJordanRep (rbInducedHomAlgebra H M ρ T hT) H.toHomModule
      (rbInducedRep H M ρ T hT) where
  mul_twist_apply u v x := by
    have hstep : ∀ a b : V,
        (rbInducedRep H M ρ T hT).act ((rbInducedHomAlgebra H M ρ T hT).twist a)
          ((rbInducedRep H M ρ T hT).act b x) =
        H.mul (H.twist (T a)) (H.mul (T b) x) -
          T (ρ.act (H.twist (T a)) (ρ.act x b)) -
          T (ρ.act (H.mul (T b) x) (M.twist a)) := by
      intro a b
      simp only [rbInducedRep_apply, rbInducedHomAlgebra_twist, hT.map_twist, map_sub]
      have hrb := hT.mul_apply (M.twist a) (ρ.act x b)
      rw [hT.map_twist a] at hrb
      rw [hrb, map_add]
      abel
    rw [hstep u v, hstep v u]
    simp only [rbInducedRep_apply, rbInducedHomAlgebra_mul_apply]
    rw [← hT.mul_apply u v]
    simp only [map_add]
    have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (T u) (T v) x
    rw [homJacobian_def, HomAlgebra.IsCommutative.mul_comm (H.mul (T v) x) (H.twist (T u)),
      HomAlgebra.IsCommutative.mul_comm (H.mul x (T u)) (H.twist (T v)),
      HomAlgebra.IsCommutative.mul_comm x (T u)] at hj
    have hr1 := IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ) (T u) x v
    have hr2 := IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ) (T v) x u
    have hTsum :
        T (ρ.act (H.twist x) (ρ.act (T u) v) + ρ.act (H.twist x) (ρ.act (T v) u) +
            ρ.act (H.twist (T u)) (ρ.act x v) + ρ.act (H.mul (T v) x) (M.twist u) +
            ρ.act (H.twist (T v)) (ρ.act x u) + ρ.act (H.mul (T u) x) (M.twist v)) = 0 := by
      have hinner :
          ρ.act (H.twist x) (ρ.act (T u) v) + ρ.act (H.twist x) (ρ.act (T v) u) +
              ρ.act (H.twist (T u)) (ρ.act x v) + ρ.act (H.mul (T v) x) (M.twist u) +
              ρ.act (H.twist (T v)) (ρ.act x u) + ρ.act (H.mul (T u) x) (M.twist v) =
            (ρ.act (H.mul (T u) x) (M.twist v) +
              ρ.act (H.twist (T u)) (ρ.act x v) + ρ.act (H.twist x) (ρ.act (T u) v)) +
            (ρ.act (H.mul (T v) x) (M.twist u) +
              ρ.act (H.twist (T v)) (ρ.act x u) + ρ.act (H.twist x) (ρ.act (T v) u)) := by
        abel
      rw [hinner, hr1, hr2]
      have hzero :
          (-ρ.act (H.twist (T u)) (ρ.act x v) - ρ.act (H.twist x) (ρ.act (T u) v) +
            ρ.act (H.twist (T u)) (ρ.act x v) + ρ.act (H.twist x) (ρ.act (T u) v)) +
          (-ρ.act (H.twist (T v)) (ρ.act x u) - ρ.act (H.twist x) (ρ.act (T v) u) +
            ρ.act (H.twist (T v)) (ρ.act x u) + ρ.act (H.twist x) (ρ.act (T v) u)) = 0 := by
        abel
      rw [hzero, map_zero]
    calc H.mul (H.mul (T u) (T v)) (H.twist x) -
            (T (ρ.act (H.twist x) (ρ.act (T u) v)) + T (ρ.act (H.twist x) (ρ.act (T v) u)))
        = (H.mul (H.mul (T u) (T v)) (H.twist x) +
            H.mul (H.twist (T u)) (H.mul (T v) x) +
            H.mul (H.twist (T v)) (H.mul (T u) x)) -
          T (ρ.act (H.twist x) (ρ.act (T u) v) + ρ.act (H.twist x) (ρ.act (T v) u) +
              ρ.act (H.twist (T u)) (ρ.act x v) + ρ.act (H.mul (T v) x) (M.twist u) +
              ρ.act (H.twist (T v)) (ρ.act x u) + ρ.act (H.mul (T u) x) (M.twist v)) -
          (H.mul (H.twist (T u)) (H.mul (T v) x) -
            T (ρ.act (H.twist (T u)) (ρ.act x v)) - T (ρ.act (H.mul (T v) x) (M.twist u))) -
          (H.mul (H.twist (T v)) (H.mul (T u) x) -
            T (ρ.act (H.twist (T v)) (ρ.act x u)) - T (ρ.act (H.mul (T u) x) (M.twist v))) := by
            simp only [map_add]; abel
      _ = -(H.mul (H.twist (T u)) (H.mul (T v) x) -
            T (ρ.act (H.twist (T u)) (ρ.act x v)) - T (ρ.act (H.mul (T v) x) (M.twist u))) -
          (H.mul (H.twist (T v)) (H.mul (T u) x) -
            T (ρ.act (H.twist (T v)) (ρ.act x u)) - T (ρ.act (H.mul (T u) x) (M.twist v))) := by
            rw [hj, hTsum]; abel

/-- The `n`-th cohomology space `H^n_{φ,α}(V, A)` of a relative Rota-Baxter operator `T`. -/
abbrev rbCohomology (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A)
    (hT : IsRelRotaBaxter H M ρ T) (n : ℕ) : Type _ :=
  ZigzagCohomology (rbInducedHomAlgebra H M ρ T hT) H.toHomModule
    (rbInducedRep H M ρ T hT) n

/-- Characterization of degree-`0` cocycles of a relative Rota-Baxter operator `T`. -/
theorem mem_rbCocycleZero_iff (H : HomAlgebra K A) [H.IsCommutative] (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A)
    (hT : IsRelRotaBaxter H M ρ T) (x : A) :
    x ∈ HomCocycleZero (rbInducedHomAlgebra H M ρ T hT) H.toHomModule
      (rbInducedRep H M ρ T hT) ↔
      H.twist x = x ∧ ∀ u : V, H.mul x (T u) - T (ρ.act x u) = 0 := by
  simp only [mem_homCocycleZero_iff, rbInducedRep_apply]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [HomAlgebra.IsCommutative.mul_comm (T u) x]

/-- Characterization of `1`-cocycles of a relative Rota-Baxter operator `T`. Note that the
cocycle condition `d^1_{ρ_T} f = 0` carries a `+` sign on `f(u *_T v)` (correcting a `-` sign
typo in Section 5.1 of `arXiv:2308.04203`). -/
theorem mem_rbCocycleOne_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T : V →ₗ[K] A)
    (hT : IsRelRotaBaxter H M ρ T)
    (f : HomCochain (rbInducedHomAlgebra H M ρ T hT) H.toHomModule 1) :
    f ∈ HomCocycle (rbInducedHomAlgebra H M ρ T hT) H.toHomModule
      (rbInducedRep H M ρ T hT) 1 ↔
      ∀ u v : V,
        H.mul (H.twist (T u)) (f.1 ![v]) + H.mul (H.twist (T v)) (f.1 ![u]) -
          T (ρ.act (f.1 ![u]) (M.twist v) + ρ.act (f.1 ![v]) (M.twist u)) +
          f.1 ![ρ.act (T u) v + ρ.act (T v) u] = 0 := by
  rw [mem_homCocycleOne_iff]
  refine forall₂_congr fun u v ↦ ?_
  simp only [rbInducedHomAlgebra_mul_apply, rbInducedHomAlgebra_twist, rbInducedRep_apply,
    ← hT.map_twist, map_add]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc f.1 ![ρ.act (T u) v + ρ.act (T v) u]
        = -(H.mul (T (M.twist u)) (f.1 ![v]) + H.mul (T (M.twist v)) (f.1 ![u]) -
            (T (ρ.act (f.1 ![u]) (M.twist v)) + T (ρ.act (f.1 ![v]) (M.twist u)))) +
          (H.mul (T (M.twist u)) (f.1 ![v]) + H.mul (T (M.twist v)) (f.1 ![u]) -
            (T (ρ.act (f.1 ![u]) (M.twist v)) + T (ρ.act (f.1 ![v]) (M.twist u))) +
            f.1 ![ρ.act (T u) v + ρ.act (T v) u]) := by abel
      _ = -(H.mul (T (M.twist u)) (f.1 ![v]) - T (ρ.act (f.1 ![v]) (M.twist u))) -
          (H.mul (T (M.twist v)) (f.1 ![u]) - T (ρ.act (f.1 ![u]) (M.twist v))) := by
          rw [h]; abel

end RelRotaBaxter

/-! ### Linear Deformations of Relative Rota-Baxter Operators -/

section LinearRBDeformation

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A `K`-linear map `Z : V →ₗ[K] A` **generates a linear deformation** of a relative Rota-Baxter
operator `T : V →ₗ[K] A` if `T + t • Z` is a relative Rota-Baxter operator for every `t : K`. -/
def GeneratesLinearRBDeformation (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T Z : V →ₗ[K] A) : Prop :=
  ∀ t : K, IsRelRotaBaxter H M ρ (T + t • Z)

/-- Characterization of linear deformations of a relative Rota-Baxter operator `T` over a field
of characteristic `≠ 2`. -/
theorem generatesLinearRBDeformation_iff {H : HomAlgebra K A} [H.IsCommutative]
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} {T : V →ₗ[K] A}
    (hT : IsRelRotaBaxter H M ρ T) [NeZero (2 : K)] (Z : V →ₗ[K] A) :
    GeneratesLinearRBDeformation H M ρ T Z ↔
      Z.comp M.twist = H.twist.comp Z ∧
      (∀ u v : V, H.mul (Z u) (Z v) = Z (ρ.act (Z u) v + ρ.act (Z v) u)) ∧
      (∀ u v : V,
        H.mul (T u) (Z v) + H.mul (T v) (Z u) -
          T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u) = 0) := by
  have hexpand : ∀ (t : K) (u v : V),
      H.mul ((T + t • Z) u) ((T + t • Z) v) -
          (T + t • Z) (ρ.act ((T + t • Z) u) v + ρ.act ((T + t • Z) v) u) =
        t • (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
          T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
        (t * t) • (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u)) := by
    intro t u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      hT.mul_apply u v, HomAlgebra.IsCommutative.mul_comm (Z u) (T v), smul_add, smul_sub,
      mul_smul]
    abel
  constructor
  · intro hdef
    have h1 := hdef 1
    have hcompZ : Z.comp M.twist = H.twist.comp Z := by
      ext u
      have hc := DFunLike.congr_fun h1.comp_twist u
      simp only [LinearMap.comp_apply, LinearMap.add_apply, one_smul,
        map_add, hT.map_twist u] at hc
      exact add_left_cancel hc
    have hquad : ∀ (t : K) (u v : V),
        t • (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
          T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
        (t * t) • (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u)) = 0 := by
      intro t u v
      rw [← hexpand t u v, (hdef t).mul_apply u v, sub_self]
    refine ⟨hcompZ, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · have hp := hquad 1 u v
      have hm := hquad (-1) u v
      simp only [one_smul, one_mul, neg_one_smul, neg_mul, neg_neg] at hp hm
      have h2 : (2 : K) • (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u)) = 0 := by
        rw [two_smul]
        calc (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u)) +
              (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u))
            = ((H.mul (T u) (Z v) + H.mul (T v) (Z u) -
                T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
              (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u))) +
              (-(H.mul (T u) (Z v) + H.mul (T v) (Z u) -
                T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
              (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u))) := by abel
          _ = 0 + 0 := by rw [hp, hm]
          _ = 0 := add_zero 0
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (NeZero.ne 2))
    · have hp := hquad 1 u v
      have hm := hquad (-1) u v
      simp only [one_smul, one_mul, neg_one_smul, neg_mul, neg_neg] at hp hm
      have h2 : (2 : K) • (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
          T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) = 0 := by
        rw [two_smul]
        calc (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
                T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
              (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
                T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u))
            = ((H.mul (T u) (Z v) + H.mul (T v) (Z u) -
                T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
              (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u))) -
              (-(H.mul (T u) (Z v) + H.mul (T v) (Z u) -
                T (ρ.act (Z u) v + ρ.act (Z v) u) - Z (ρ.act (T u) v + ρ.act (T v) u)) +
              (H.mul (Z u) (Z v) - Z (ρ.act (Z u) v + ρ.act (Z v) u))) := by abel
          _ = 0 - 0 := by rw [hp, hm]
          _ = 0 := sub_zero 0
      exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
  · rintro ⟨hcompZ, hmulZ, hderZ⟩ t
    refine ⟨?_, fun u v ↦ ?_⟩
    · ext u
      have hzu : Z (M.twist u) = H.twist (Z u) := DFunLike.congr_fun hcompZ u
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_smul, hT.map_twist u, hzu]
    · apply sub_eq_zero.mp
      rw [hexpand t u v, hderZ u v, sub_eq_zero.mpr (hmulZ u v), smul_zero, smul_zero, add_zero]

/-- `Z` generates a linear deformation of `T` if and only if `Z` is itself a relative
Rota-Baxter operator and a `φ^0`-derivation of `(V, *_T, φ)` with values in `(A, ρ_T, α)`. -/
theorem generatesLinearRBDeformation_iff_rb_and_der {H : HomAlgebra K A} [H.IsCommutative]
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} {T : V →ₗ[K] A}
    (hT : IsRelRotaBaxter H M ρ T) [NeZero (2 : K)] (Z : V →ₗ[K] A) :
    GeneratesLinearRBDeformation H M ρ T Z ↔
      IsRelRotaBaxter H M ρ Z ∧
      IsRepAlphaPowDerivation (rbInducedHomAlgebra H M ρ T hT) H.toHomModule
        (rbInducedRep H M ρ T hT) 0 Z := by
  rw [generatesLinearRBDeformation_iff hT Z, isRelRotaBaxter_iff, isRepAlphaPowDerivation_iff]
  simp only [rbInducedHomAlgebra_twist, rbInducedHomAlgebra_mul_apply,
    HomModule.twistPow_zero, LinearMap.id_apply, rbInducedRep_apply, map_add]
  constructor
  · rintro ⟨hcomp, hmul, hder⟩
    refine ⟨⟨hcomp, hmul⟩, ⟨hcomp, fun u v ↦ ?_⟩⟩
    have h := hder u v
    calc Z (ρ.act (T u) v) + Z (ρ.act (T v) u)
        = (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
            (T (ρ.act (Z u) v) + T (ρ.act (Z v) u))) -
          (H.mul (T u) (Z v) + H.mul (T v) (Z u) -
            (T (ρ.act (Z u) v) + T (ρ.act (Z v) u)) -
            (Z (ρ.act (T u) v) + Z (ρ.act (T v) u))) := by
            abel
      _ = (H.mul (T u) (Z v) - T (ρ.act (Z v) u)) +
          (H.mul (T v) (Z u) - T (ρ.act (Z u) v)) := by rw [h]; abel
  · rintro ⟨⟨hcomp, hmul⟩, ⟨_, hder⟩⟩
    refine ⟨hcomp, hmul, fun u v ↦ ?_⟩
    rw [hder u v]
    abel

end LinearRBDeformation

/-! ### Linear Deformations of Regular Hom-Jacobi-Jordan Algebras and Nijenhuis Operators -/

section LinearAlgDeformation

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

private theorem sum_orderedPair_two {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 2 × Fin 2 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ := by
  have huniv : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩} := by decide
  rw [huniv, Finset.sum_singleton]

private theorem sum_orderedPair_three {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 3 × Fin 3 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
  have huniv : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  rw [huniv]
  simp [add_assoc]

private theorem deltaCoboundary_adNegOne_one_apply {H : HomAlgebra K A} [IsHomJacobiJordan H]
    [IsRegular H] (N : A →ₗ[K] A) (hN : ∀ x : A, N (H.twist x) = H.twist (N x)) (x y : A) :
    (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1
      (cochainOfLinearMap H H.toHomModule N hN)).1 ![x, y] =
    H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := by
  rw [deltaCoboundary_apply, Fin.sum_univ_two, sum_orderedPair_two]
  have hr0 : Fin.removeNth (0 : Fin 2) ![x, y] = ![y] := by ext i; fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![x, y] = ![x] := by ext i; fin_cases i; rfl
  have hi : insertMulTwist H ![x, y] 0 1 (by decide) = ![H.mul x y] := by
    ext i; fin_cases i; rfl
  rw [hr0, hr1, hi]
  have hstep : ∀ w : A, IsRegular.twistZPow H (-1) (H.twist w) = w := by
    intro w
    rw [← IsRegular.twistZPow_one H w, ← IsRegular.twistZPow_add]
    norm_num
  simp only [HomModule.twistPow_one, alphaPowAdjointRep_apply, cochainOfLinearMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hstep]
  rw [HomAlgebra.IsCommutative.mul_comm y (N x), add_comm (H.mul x (N y))]

/-- The deformed multiplicative Hom-algebra `(A, μ_t, α)` with multiplication
`μ_t(u, v) = u * v + t • ψ(u, v)`. -/
def linearDeformHomAlgebra (H : HomAlgebra K A) (ψ : A →ₗ[K] A →ₗ[K] A)
    (hψ : ∀ u v : A, ψ (H.twist u) (H.twist v) = H.twist (ψ u v)) (t : K) : HomAlgebra K A where
  twist := H.twist
  mul := H.mul + t • ψ
  map_mul' u v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, H.map_mul, hψ]

/-- Evaluation of the twisting map of `linearDeformHomAlgebra`. -/
@[simp, grind =]
theorem linearDeformHomAlgebra_twist (H : HomAlgebra K A) (ψ : A →ₗ[K] A →ₗ[K] A)
    (hψ : ∀ u v : A, ψ (H.twist u) (H.twist v) = H.twist (ψ u v)) (t : K) :
    (linearDeformHomAlgebra H ψ hψ t).twist = H.twist := rfl

/-- Evaluation of the multiplication of `linearDeformHomAlgebra`. -/
@[simp, grind =]
theorem linearDeformHomAlgebra_mul (H : HomAlgebra K A) (ψ : A →ₗ[K] A →ₗ[K] A)
    (hψ : ∀ u v : A, ψ (H.twist u) (H.twist v) = H.twist (ψ u v)) (t : K) (u v : A) :
    (linearDeformHomAlgebra H ψ hψ t).mul u v = H.mul u v + t • ψ u v := rfl

/-- An equivariant bilinear map `ψ : A →ₗ[K] A →ₗ[K] A` **generates a linear deformation** of
`H` if `(A, * + t • ψ, α)` is a Hom-Jacobi-Jordan algebra for every `t : K`. -/
def GeneratesLinearAlgDeformation (H : HomAlgebra K A) (ψ : A →ₗ[K] A →ₗ[K] A)
    (hψ : ∀ u v : A, ψ (H.twist u) (H.twist v) = H.twist (ψ u v)) : Prop :=
  ∀ t : K, IsHomJacobiJordan (linearDeformHomAlgebra H ψ hψ t)

/-- `ψ` generates a linear deformation of a regular Hom-Jacobi-Jordan algebra `H` (over a field
of characteristic `≠ 2`) if and only if `(A, ψ, α)` is itself a Hom-Jacobi-Jordan algebra and
`ψ` is a `2`-cocycle with respect to the `α^{-1}`-adjoint representation `ad_{-1}`. -/
theorem generatesLinearAlgDeformation_iff {H : HomAlgebra K A} [IsHomJacobiJordan H]
    [IsRegular H] [NeZero (2 : K)] (ψ : A →ₗ[K] A →ₗ[K] A)
    (hψ : ∀ u v : A, ψ (H.twist u) (H.twist v) = H.twist (ψ u v)) :
    GeneratesLinearAlgDeformation H ψ hψ ↔
      IsHomJacobiJordan { twist := H.twist, mul := ψ, map_mul' := fun u v ↦ (hψ u v).symm } ∧
      cochainOfBilinear H H.toHomModule ψ hψ ∈
        HomCocycle H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
  let Hψ : HomAlgebra K A :=
    { twist := H.twist, mul := ψ, map_mul' := fun u v ↦ (hψ u v).symm }
  let L : A → A → A → A := fun x y z ↦
    H.mul (ψ x y) (H.twist z) + H.mul (ψ y z) (H.twist x) + H.mul (ψ z x) (H.twist y) +
      ψ (H.mul x y) (H.twist z) + ψ (H.mul y z) (H.twist x) + ψ (H.mul z x) (H.twist y)
  have hjac_expand : ∀ (t : K) (x y z : A),
      homJacobian (linearDeformHomAlgebra H ψ hψ t) x y z =
        t • L x y z + (t * t) • homJacobian Hψ x y z := by
    intro t x y z
    simp only [homJacobian_def, linearDeformHomAlgebra_mul, linearDeformHomAlgebra_twist,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, L, Hψ]
    have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y z
    rw [homJacobian_def] at hj
    have hgroup : ∀ (j₁ j₂ j₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : A),
        (j₁ + t • b₁ + (t • a₁ + t • (t • c₁))) +
        (j₂ + t • b₂ + (t • a₂ + t • (t • c₂))) +
        (j₃ + t • b₃ + (t • a₃ + t • (t • c₃))) =
        (j₁ + j₂ + j₃) + (t • (a₁ + a₂ + a₃ + b₁ + b₂ + b₃) +
          (t * t) • (c₁ + c₂ + c₃)) := by
      intro j₁ j₂ j₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
      simp only [smul_add, mul_smul]
      abel
    rw [hgroup, hj, zero_add]
    simp only [smul_add, add_assoc]
  have hd2_formula : ∀ x y z : A,
      (dCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2
        (cochainOfBilinear H H.toHomModule ψ hψ)).1 ![x, y, z] =
      H.mul (H.twist x) (ψ y z) + H.mul (H.twist y) (ψ x z) + H.mul (H.twist z) (ψ x y) +
        ψ (H.mul x y) (H.twist z) + ψ (H.mul x z) (H.twist y) + ψ (H.mul y z) (H.twist x) := by
    intro x y z
    rw [dCoboundary_apply, Fin.sum_univ_three, sum_orderedPair_three]
    have hr0 : Fin.removeNth (0 : Fin 3) ![x, y, z] = ![y, z] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) ![x, y, z] = ![x, z] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
    have hi01 : insertMulTwist H ![x, y, z] 0 1 (by decide) = ![H.mul x y, H.twist z] := by
      ext i; fin_cases i <;> rfl
    have hi02 : insertMulTwist H ![x, y, z] 0 2 (by decide) = ![H.mul x z, H.twist y] := by
      ext i; fin_cases i <;> rfl
    have hi12 : insertMulTwist H ![x, y, z] 1 2 (by decide) = ![H.mul y z, H.twist x] := by
      ext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2, hi01, hi02, hi12]
    have hstep : ∀ w : A,
        IsRegular.twistZPow H (-1) (H.twist (H.twist w)) = H.twist w := by
      intro w
      rw [← IsRegular.twistZPow_one H w, ← IsRegular.twistZPow_one H (IsRegular.twistZPow H 1 w),
        ← IsRegular.twistZPow_add, ← IsRegular.twistZPow_add]
      norm_num
    simp only [HomModule.twistPow_succ_apply, HomModule.twistPow_one,
      alphaPowAdjointRep_apply, cochainOfBilinear_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hstep]
    abel
  constructor
  · intro hdef
    have hcomm : ∀ x y : A, ψ x y = ψ y x := by
      intro x y
      have hc := (hdef 1).mul_comm x y
      simp only [linearDeformHomAlgebra_mul, one_smul,
        HomAlgebra.IsCommutative.mul_comm x y] at hc
      exact add_left_cancel hc
    have hquad : ∀ (t : K) (x y z : A),
        t • L x y z + (t * t) • homJacobian Hψ x y z = 0 := by
      intro t x y z
      rw [← hjac_expand t x y z]
      exact (hdef t).hom_jacobi x y z
    have hL : ∀ x y z : A, L x y z = 0 := by
      intro x y z
      have hp := hquad 1 x y z
      have hm := hquad (-1) x y z
      simp only [one_smul, one_mul, neg_one_smul, neg_mul, neg_neg] at hp hm
      have h2 : (2 : K) • L x y z = 0 := by
        rw [two_smul]
        calc L x y z + L x y z
            = (L x y z + homJacobian Hψ x y z) - (-L x y z + homJacobian Hψ x y z) := by abel
          _ = 0 - 0 := by rw [hp, hm]
          _ = 0 := sub_zero 0
      exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
    have hQ : ∀ x y z : A, homJacobian Hψ x y z = 0 := by
      intro x y z
      have hp := hquad 1 x y z
      simp only [one_smul, one_mul, hL x y z, zero_add] at hp
      exact hp
    refine ⟨{ mul_comm := hcomm, hom_jacobi := hQ }, ?_⟩
    rw [mem_homCocycle_iff, Subtype.ext_iff, MultilinearMap.ext_iff]
    intro v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, hd2_formula]
    have hL0 := hL (v 0) (v 1) (v 2)
    simp only [L, ZeroMemClass.coe_zero, zero_apply, hcomm (v 0) (v 2),
      HomAlgebra.IsCommutative.mul_comm (v 0) (v 2),
      HomAlgebra.IsCommutative.mul_comm (H.twist _) (ψ _ _)] at hL0 ⊢
    rw [← hL0]
    abel
  · rintro ⟨hHψ, hcoc⟩ t
    rw [mem_homCocycle_iff, Subtype.ext_iff, MultilinearMap.ext_iff] at hcoc
    exact
      { mul_comm := fun x y ↦ by
          simp only [linearDeformHomAlgebra_mul]
          rw [HomAlgebra.IsCommutative.mul_comm x y, hHψ.mul_comm x y]
        hom_jacobi := fun x y z ↦ by
          rw [hjac_expand t x y z, hHψ.hom_jacobi x y z, smul_zero, add_zero]
          have hd := hcoc ![x, y, z]
          rw [hd2_formula] at hd
          have hL0 : L x y z = 0 := by
            simp only [L, ZeroMemClass.coe_zero, zero_apply, hHψ.mul_comm x z,
              HomAlgebra.IsCommutative.mul_comm x z,
              HomAlgebra.IsCommutative.mul_comm (ψ _ _) (H.twist _)] at hd ⊢
            rw [← hd]
            abel
          rw [hL0, smul_zero] }

/-- Two linear deformations `μ₁_t = * + t • ψ₁` and `μ₂_t = * + t • ψ₂` of `H` are
**equivalent** if there exists `N : A →ₗ[K] A` such that `Id + t • N` is a Hom-algebra morphism
from `(A, * + t • ψ₂, α)` to `(A, * + t • ψ₁, α)` for every `t : K`. -/
def AreEquivalentLinearAlgDeformations (H : HomAlgebra K A)
    (ψ₁ : A →ₗ[K] A →ₗ[K] A)
    (hψ₁ : ∀ u v : A, ψ₁ (H.twist u) (H.twist v) = H.twist (ψ₁ u v))
    (ψ₂ : A →ₗ[K] A →ₗ[K] A)
    (hψ₂ : ∀ u v : A, ψ₂ (H.twist u) (H.twist v) = H.twist (ψ₂ u v)) : Prop :=
  ∃ N : A →ₗ[K] A, ∀ (t : K) (x y : A),
    ((LinearMap.id : A →ₗ[K] A) + t • N) ((linearDeformHomAlgebra H ψ₂ hψ₂ t).mul x y) =
      (linearDeformHomAlgebra H ψ₁ hψ₁ t).mul
        (((LinearMap.id : A →ₗ[K] A) + t • N) x) (((LinearMap.id : A →ₗ[K] A) + t • N) y) ∧
    ((LinearMap.id : A →ₗ[K] A) + t • N) (H.twist x) =
      H.twist (((LinearMap.id : A →ₗ[K] A) + t • N) x)

/-- If two linear deformations `ψ₁` and `ψ₂` of a regular Hom-Jacobi-Jordan algebra `H` are
equivalent (over a field of characteristic `≠ 2, 3`), then `ψ₂ - ψ₁` is a `2`-coboundary with
respect to `ad_{-1}`. -/
theorem linearDeform_sub_mem_coboundary_of_equiv {H : HomAlgebra K A} [IsHomJacobiJordan H]
    [IsRegular H] [NeZero (2 : K)] [NeZero (3 : K)]
    {ψ₁ : A →ₗ[K] A →ₗ[K] A}
    {hψ₁ : ∀ u v : A, ψ₁ (H.twist u) (H.twist v) = H.twist (ψ₁ u v)}
    {ψ₂ : A →ₗ[K] A →ₗ[K] A}
    {hψ₂ : ∀ u v : A, ψ₂ (H.twist u) (H.twist v) = H.twist (ψ₂ u v)}
    (heq : AreEquivalentLinearAlgDeformations H ψ₁ hψ₁ ψ₂ hψ₂) :
    cochainOfBilinear H H.toHomModule ψ₂ hψ₂ - cochainOfBilinear H H.toHomModule ψ₁ hψ₁ ∈
      HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
  rcases heq with ⟨N, hN⟩
  have htwistN : ∀ x : A, N (H.twist x) = H.twist (N x) := by
    intro x
    have ht := (hN 1 x x).2
    simp only [LinearMap.add_apply, LinearMap.id_apply, one_smul] at ht
    rw [map_add] at ht
    exact add_left_cancel ht
  have hcubic : ∀ (t : K) (x y : A),
      t • (ψ₂ x y + N (H.mul x y) - H.mul x (N y) - H.mul (N x) y - ψ₁ x y) +
        (t * t) • (N (ψ₂ x y) - H.mul (N x) (N y) - ψ₁ x (N y) - ψ₁ (N x) y) +
        (t * t * t) • (-ψ₁ (N x) (N y)) = 0 := by
    intro t x y
    have hm := (hN t x y).1
    simp only [linearDeformHomAlgebra_mul, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, map_add, map_smul, smul_add, sub_eq_add_neg, smul_neg, mul_smul]
      at hm ⊢
    rw [← sub_eq_zero] at hm
    rw [← hm]
    abel
  have hlin : ∀ x y : A,
      ψ₂ x y - ψ₁ x y = H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := by
    intro x y
    let C₁ := ψ₂ x y + N (H.mul x y) - H.mul x (N y) - H.mul (N x) y - ψ₁ x y
    let C₂ := N (ψ₂ x y) - H.mul (N x) (N y) - ψ₁ x (N y) - ψ₁ (N x) y
    let C₃ := -ψ₁ (N x) (N y)
    have h1 : C₁ + C₂ + C₃ = 0 := by
      simpa [C₁, C₂, C₃] using hcubic 1 x y
    have hm1 : -C₁ + C₂ - C₃ = 0 := by
      have h := hcubic (-1) x y
      simp only [neg_one_smul, neg_mul, one_mul, neg_neg] at h
      have h' : -C₁ + C₂ - C₃ =
          -(ψ₂ x y + N (H.mul x y) - H.mul x (N y) - H.mul (N x) y - ψ₁ x y) +
            (1 : K) • (N (ψ₂ x y) - H.mul (N x) (N y) - ψ₁ x (N y) - ψ₁ (N x) y) +
            ψ₁ (N x) (N y) := by
        simp only [C₁, C₂, C₃, one_smul]; abel
      rw [← h]
      exact h'
    have h2 : C₁ + C₃ = 0 := by
      have h2C₂ : (2 : K) • C₂ = 0 := by
        rw [two_smul]
        calc C₂ + C₂ = (C₁ + C₂ + C₃) + (-C₁ + C₂ - C₃) := by abel
          _ = 0 := by rw [h1, hm1, add_zero]
      have hC₂ : C₂ = 0 := (smul_eq_zero.mp h2C₂).resolve_left (NeZero.ne 2)
      rw [hC₂, add_zero] at h1
      exact h1
    have htwo : (2 : K) • C₁ + (4 : K) • C₂ + (8 : K) • C₃ = 0 := by
      have h := hcubic 2 x y
      norm_num at h
      have h' : (2 : K) • C₁ + (4 : K) • C₂ + (8 : K) • C₃ =
          (2 : K) • (ψ₂ x y + N (H.mul x y) - H.mul x (N y) - H.mul (N x) y - ψ₁ x y) +
            (4 : K) • (N (ψ₂ x y) - H.mul (N x) (N y) - ψ₁ x (N y) - ψ₁ (N x) y) +
            -((8 : K) • ψ₁ (N x) (N y)) := by
        simp only [C₁, C₂, C₃, smul_neg]
      rw [← h]
      exact h'
    have h6 : (6 : K) • C₁ = 0 := by
      have h2C₂ : (2 : K) • C₂ = 0 := by
        rw [two_smul]
        calc C₂ + C₂ = (C₁ + C₂ + C₃) + (-C₁ + C₂ - C₃) := by abel
          _ = 0 := by rw [h1, hm1, add_zero]
      have hC₂ : C₂ = 0 := (smul_eq_zero.mp h2C₂).resolve_left (NeZero.ne 2)
      rw [hC₂, smul_zero, add_zero] at htwo
      have hC₃ : C₃ = -C₁ := eq_neg_of_add_eq_zero_right h2
      rw [hC₃, smul_neg] at htwo
      have h6' : ((8 : K) - (2 : K)) • C₁ = 0 := by
        rw [sub_smul]
        calc (8 : K) • C₁ - (2 : K) • C₁ = -((2 : K) • C₁ + -((8 : K) • C₁)) := by abel
          _ = 0 := by rw [htwo, neg_zero]
      have h82 : (8 : K) - (2 : K) = (6 : K) := by norm_num
      rwa [h82] at h6'
    have h6ne : (6 : K) ≠ 0 := by
      have h23 : (2 : K) * (3 : K) ≠ 0 := mul_ne_zero (NeZero.ne 2) (NeZero.ne 3)
      have h6eq : (2 : K) * (3 : K) = (6 : K) := by norm_num
      rwa [h6eq] at h23
    have hC₁ : C₁ = 0 := (smul_eq_zero.mp h6).resolve_left h6ne
    calc ψ₂ x y - ψ₁ x y
        = C₁ + (H.mul (N x) y + H.mul x (N y) - N (H.mul x y)) := by simp only [C₁]; abel
      _ = H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := by rw [hC₁, zero_add]
  let fN : AlphaSkewHomCochain H H.toHomModule 1 :=
    ⟨cochainOfLinearMap H H.toHomModule N htwistN,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  refine ⟨fN, ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1
    (cochainOfLinearMap H H.toHomModule N htwistN)).1 ![v 0, v 1] =
    ψ₂ (v 0) (v 1) - ψ₁ (v 0) (v 1)
  rw [deltaCoboundary_adNegOne_one_apply, hlin]

/-- Equivalent linear deformations of a regular Hom-Jacobi-Jordan algebra define the same
cohomology class in `H^2_{ad_{-1}}(A, A)`. -/
theorem linearDeform_cohomologous_of_equiv {H : HomAlgebra K A} [IsHomJacobiJordan H]
    [IsRegular H] [NeZero (2 : K)] [NeZero (3 : K)]
    {ψ₁ : A →ₗ[K] A →ₗ[K] A}
    {hψ₁ : ∀ u v : A, ψ₁ (H.twist u) (H.twist v) = H.twist (ψ₁ u v)}
    {ψ₂ : A →ₗ[K] A →ₗ[K] A}
    {hψ₂ : ∀ u v : A, ψ₂ (H.twist u) (H.twist v) = H.twist (ψ₂ u v)}
    (hgen₁ : GeneratesLinearAlgDeformation H ψ₁ hψ₁)
    (hgen₂ : GeneratesLinearAlgDeformation H ψ₂ hψ₂)
    (heq : AreEquivalentLinearAlgDeformations H ψ₁ hψ₁ ψ₂ hψ₂) :
    (Submodule.Quotient.mk
      ⟨cochainOfBilinear H H.toHomModule ψ₁ hψ₁,
        ((generatesLinearAlgDeformation_iff ψ₁ hψ₁).mp hgen₁).2⟩ :
        ZigzagCohomology H H.toHomModule (alphaPowAdjointRep H (-1)) 2) =
      Submodule.Quotient.mk
        ⟨cochainOfBilinear H H.toHomModule ψ₂ hψ₂,
          ((generatesLinearAlgDeformation_iff ψ₂ hψ₂).mp hgen₂).2⟩ := by
  rw [Submodule.Quotient.eq]
  have hsub := linearDeform_sub_mem_coboundary_of_equiv heq
  have hneg := (HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2).neg_mem hsub
  simpa [Submodule.mem_comap, neg_sub] using hneg

/-- The Nijenhuis bracket operation `u *_N v = N(u) * v + u * N(v) - N(u * v)` associated to a
linear operator `N : A →ₗ[K] A`. -/
def nijenhuisMul (H : HomAlgebra K A) (N : A →ₗ[K] A) (u v : A) : A :=
  H.mul (N u) v + H.mul u (N v) - N (H.mul u v)

/-- Definitional unfolding of `nijenhuisMul`. -/
theorem nijenhuisMul_def (H : HomAlgebra K A) (N : A →ₗ[K] A) (u v : A) :
    nijenhuisMul H N u v = H.mul (N u) v + H.mul u (N v) - N (H.mul u v) := rfl

/-- The `K`-bilinear map packaging `nijenhuisMul H N`. -/
def nijenhuisMulBilin (H : HomAlgebra K A) (N : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A where
  toFun u :=
    { toFun := fun v ↦ nijenhuisMul H N u v
      map_add' := fun v₁ v₂ ↦ by
        simp only [nijenhuisMul_def, map_add]; abel
      map_smul' := fun r v ↦ by
        simp only [nijenhuisMul_def, map_smul, RingHom.id_apply, smul_add, smul_sub] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [nijenhuisMul_def, map_add, LinearMap.add_apply, LinearMap.coe_mk,
      AddHom.coe_mk]; abel
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [nijenhuisMul_def, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, RingHom.id_apply, smul_add, smul_sub]

/-- Evaluation of `nijenhuisMulBilin`. -/
@[simp, grind =]
theorem nijenhuisMulBilin_apply (H : HomAlgebra K A) (N : A →ₗ[K] A) (u v : A) :
    nijenhuisMulBilin H N u v = nijenhuisMul H N u v := rfl

/-- A `K`-linear endomorphism `N : A →ₗ[K] A` of a Hom-algebra `H = (A, *, α)` is a **Nijenhuis
operator** if `N ∘ α = α ∘ N` and `N(u) * N(v) = N(u *_N v)` for all `u, v ∈ A`. -/
structure IsNijenhuisOperator (H : HomAlgebra K A) (N : A →ₗ[K] A) : Prop where
  /-- Commutation with the twisting map: `N ∘ α = α ∘ N`. -/
  comp_twist : N.comp H.twist = H.twist.comp N
  /-- Nijenhuis identity: `N(u) * N(v) = N(N(u) * v + u * N(v) - N(u * v))`. -/
  mul_apply : ∀ u v : A, H.mul (N u) (N v) = N (nijenhuisMul H N u v)

/-- Characterization of `IsNijenhuisOperator`. -/
theorem isNijenhuisOperator_iff (H : HomAlgebra K A) (N : A →ₗ[K] A) :
    IsNijenhuisOperator H N ↔
      N.comp H.twist = H.twist.comp N ∧
      ∀ u v : A, H.mul (N u) (N v) = N (nijenhuisMul H N u v) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.mul_apply⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- Pointwise commutation of a Nijenhuis operator with `H.twist`. -/
theorem IsNijenhuisOperator.map_twist {H : HomAlgebra K A} {N : A →ₗ[K] A}
    (hN : IsNijenhuisOperator H N) (u : A) :
    N (H.twist u) = H.twist (N u) :=
  DFunLike.congr_fun hN.comp_twist u

/-- Twist equivariance of `nijenhuisMulBilin H N` for a Nijenhuis operator `N`. -/
theorem nijenhuisMulBilin_map_twist {H : HomAlgebra K A} {N : A →ₗ[K] A}
    (hN : IsNijenhuisOperator H N) (u v : A) :
    nijenhuisMulBilin H N (H.twist u) (H.twist v) =
      H.twist (nijenhuisMulBilin H N u v) := by
  simp only [nijenhuisMulBilin_apply, nijenhuisMul_def, hN.map_twist, ← H.map_mul, map_sub, map_add]

/-- A Nijenhuis operator `N` on a regular Hom-Jacobi-Jordan algebra `H` determines a `2`-coboundary
`ψ = δ^1_{-1} N` (`ψ(u, v) = u *_N v`) that generates a trivial linear deformation of `H`. -/
theorem nijenhuis_generates_trivial_linearDeform {H : HomAlgebra K A} [IsHomJacobiJordan H]
    [IsRegular H] {N : A →ₗ[K] A} (hN : IsNijenhuisOperator H N) :
    cochainOfBilinear H H.toHomModule (nijenhuisMulBilin H N) (nijenhuisMulBilin_map_twist hN) =
      deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1
        (cochainOfLinearMap H H.toHomModule N hN.map_twist) ∧
    GeneratesLinearAlgDeformation H (nijenhuisMulBilin H N) (nijenhuisMulBilin_map_twist hN) ∧
    AreEquivalentLinearAlgDeformations H 0 (fun _ _ ↦ by simp)
      (nijenhuisMulBilin H N) (nijenhuisMulBilin_map_twist hN) := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, deltaCoboundary_adNegOne_one_apply]
    rfl
  · intro t
    exact
      { mul_comm := fun x y ↦ by
          simp only [linearDeformHomAlgebra_mul, nijenhuisMulBilin_apply, nijenhuisMul_def]
          rw [HomAlgebra.IsCommutative.mul_comm x y, HomAlgebra.IsCommutative.mul_comm (N x) y,
            HomAlgebra.IsCommutative.mul_comm x (N y), add_comm (H.mul y (N x))]
        hom_jacobi := fun x y z ↦ by
          have hL :
              H.mul (nijenhuisMul H N x y) (H.twist z) +
                H.mul (nijenhuisMul H N y z) (H.twist x) +
                H.mul (nijenhuisMul H N z x) (H.twist y) +
                nijenhuisMul H N (H.mul x y) (H.twist z) +
                nijenhuisMul H N (H.mul y z) (H.twist x) +
                nijenhuisMul H N (H.mul z x) (H.twist y) = 0 := by
            have hj1 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (N x) y z
            have hj2 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x (N y) z
            have hj3 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y (N z)
            have hj0 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y z
            simp only [homJacobian_def, nijenhuisMul_def, map_add, map_sub, LinearMap.add_apply,
              LinearMap.sub_apply, hN.map_twist] at hj1 hj2 hj3 hj0 ⊢
            calc H.mul (H.mul (N x) y) (H.twist z) + H.mul (H.mul x (N y)) (H.twist z) -
                    H.mul (N (H.mul x y)) (H.twist z) +
                  (H.mul (H.mul (N y) z) (H.twist x) + H.mul (H.mul y (N z)) (H.twist x) -
                    H.mul (N (H.mul y z)) (H.twist x)) +
                  (H.mul (H.mul (N z) x) (H.twist y) + H.mul (H.mul z (N x)) (H.twist y) -
                    H.mul (N (H.mul z x)) (H.twist y)) +
                  (H.mul (N (H.mul x y)) (H.twist z) + H.mul (H.mul x y) (H.twist (N z)) -
                    N (H.mul (H.mul x y) (H.twist z))) +
                  (H.mul (N (H.mul y z)) (H.twist x) + H.mul (H.mul y z) (H.twist (N x)) -
                    N (H.mul (H.mul y z) (H.twist x))) +
                  (H.mul (N (H.mul z x)) (H.twist y) + H.mul (H.mul z x) (H.twist (N y)) -
                    N (H.mul (H.mul z x) (H.twist y)))
                = (H.mul (H.mul (N x) y) (H.twist z) + H.mul (H.mul y z) (H.twist (N x)) +
                    H.mul (H.mul z (N x)) (H.twist y)) +
                  (H.mul (H.mul x (N y)) (H.twist z) + H.mul (H.mul (N y) z) (H.twist x) +
                    H.mul (H.mul z x) (H.twist (N y))) +
                  (H.mul (H.mul x y) (H.twist (N z)) + H.mul (H.mul y (N z)) (H.twist x) +
                    H.mul (H.mul (N z) x) (H.twist y)) -
                  N (H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
                    H.mul (H.mul z x) (H.twist y)) := by
                  simp only [map_add]; abel
              _ = 0 := by rw [hj1, hj2, hj3, hj0, map_zero]; abel
          have hQ :
              nijenhuisMul H N (nijenhuisMul H N x y) (H.twist z) +
                nijenhuisMul H N (nijenhuisMul H N y z) (H.twist x) +
                nijenhuisMul H N (nijenhuisMul H N z x) (H.twist y) = 0 := by
            have hstep : ∀ a b c : A,
                nijenhuisMul H N (nijenhuisMul H N a b) (H.twist c) =
                  H.mul (H.mul (N a) (N b)) (H.twist c) +
                    H.mul (H.mul (N a) b) (H.twist (N c)) +
                    H.mul (H.mul a (N b)) (H.twist (N c)) -
                    N (H.mul (H.mul a b) (H.twist (N c)) +
                      H.mul (H.mul (N a) b) (H.twist c) +
                      H.mul (H.mul a (N b)) (H.twist c) -
                      N (H.mul (H.mul a b) (H.twist c))) := by
              intro a b c
              have h1 : N (nijenhuisMul H N a b) = H.mul (N a) (N b) := (hN.mul_apply a b).symm
              have h2 : H.mul (N (H.mul a b)) (H.twist (N c)) =
                  N (nijenhuisMul H N (H.mul a b) (H.twist c)) := by
                rw [← hN.map_twist c]
                exact hN.mul_apply (H.mul a b) (H.twist c)
              rw [nijenhuisMul_def H N (nijenhuisMul H N a b) (H.twist c), h1]
              simp only [nijenhuisMul_def, hN.map_twist c, map_add, map_sub,
                LinearMap.add_apply, LinearMap.sub_apply] at h2 ⊢
              calc H.mul (H.mul (N a) (N b)) (H.twist c) +
                    (H.mul (H.mul (N a) b) (H.twist (N c)) +
                      H.mul (H.mul a (N b)) (H.twist (N c)) -
                      H.mul (N (H.mul a b)) (H.twist (N c))) -
                    (N (H.mul (H.mul (N a) b) (H.twist c)) +
                      N (H.mul (H.mul a (N b)) (H.twist c)) -
                      N (H.mul (N (H.mul a b)) (H.twist c)))
                  = H.mul (H.mul (N a) (N b)) (H.twist c) +
                      H.mul (H.mul (N a) b) (H.twist (N c)) +
                      H.mul (H.mul a (N b)) (H.twist (N c)) -
                      (H.mul (N (H.mul a b)) (H.twist (N c)) +
                        N (H.mul (H.mul (N a) b) (H.twist c)) +
                        N (H.mul (H.mul a (N b)) (H.twist c)) -
                        N (H.mul (N (H.mul a b)) (H.twist c))) := by abel
                _ = _ := by rw [h2]; abel
            rw [hstep x y z, hstep y z x, hstep z x y]
            have hjNN1 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (N x) (N y) z
            have hjNN2 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (N y) (N z) x
            have hjNN3 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (N z) (N x) y
            have hjN1 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (N x) y z
            have hjN2 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x (N y) z
            have hjN3 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y (N z)
            have hj0 := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y z
            simp only [homJacobian_def] at hjNN1 hjNN2 hjNN3 hjN1 hjN2 hjN3 hj0
            have hsumA :
                H.mul (H.mul (N x) (N y)) (H.twist z) + H.mul (H.mul (N x) y) (H.twist (N z)) +
                  H.mul (H.mul x (N y)) (H.twist (N z)) +
                H.mul (H.mul (N y) (N z)) (H.twist x) + H.mul (H.mul (N y) z) (H.twist (N x)) +
                  H.mul (H.mul y (N z)) (H.twist (N x)) +
                H.mul (H.mul (N z) (N x)) (H.twist y) + H.mul (H.mul (N z) x) (H.twist (N y)) +
                  H.mul (H.mul z (N x)) (H.twist (N y)) = 0 := by
              calc _ = (H.mul (H.mul (N x) (N y)) (H.twist z) +
                        H.mul (H.mul (N y) z) (H.twist (N x)) +
                        H.mul (H.mul z (N x)) (H.twist (N y))) +
                      (H.mul (H.mul (N y) (N z)) (H.twist x) +
                        H.mul (H.mul (N z) x) (H.twist (N y)) +
                        H.mul (H.mul x (N y)) (H.twist (N z))) +
                      (H.mul (H.mul (N z) (N x)) (H.twist y) +
                        H.mul (H.mul (N x) y) (H.twist (N z)) +
                        H.mul (H.mul y (N z)) (H.twist (N x))) := by abel
                _ = 0 := by rw [hjNN1, hjNN2, hjNN3]; simp
            have hsumB :
                (H.mul (H.mul x y) (H.twist (N z)) + H.mul (H.mul (N x) y) (H.twist z) +
                  H.mul (H.mul x (N y)) (H.twist z) - N (H.mul (H.mul x y) (H.twist z))) +
                (H.mul (H.mul y z) (H.twist (N x)) + H.mul (H.mul (N y) z) (H.twist x) +
                  H.mul (H.mul y (N z)) (H.twist x) - N (H.mul (H.mul y z) (H.twist x))) +
                (H.mul (H.mul z x) (H.twist (N y)) + H.mul (H.mul (N z) x) (H.twist y) +
                  H.mul (H.mul z (N x)) (H.twist y) - N (H.mul (H.mul z x) (H.twist y))) = 0 := by
              calc _ = (H.mul (H.mul (N x) y) (H.twist z) + H.mul (H.mul y z) (H.twist (N x)) +
                        H.mul (H.mul z (N x)) (H.twist y)) +
                      (H.mul (H.mul x (N y)) (H.twist z) + H.mul (H.mul (N y) z) (H.twist x) +
                        H.mul (H.mul z x) (H.twist (N y))) +
                      (H.mul (H.mul x y) (H.twist (N z)) + H.mul (H.mul y (N z)) (H.twist x) +
                        H.mul (H.mul (N z) x) (H.twist y)) -
                      N (H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
                        H.mul (H.mul z x) (H.twist y)) := by simp only [map_add]; abel
                _ = 0 := by rw [hjN1, hjN2, hjN3, hj0, map_zero]; simp
            calc _ = (H.mul (H.mul (N x) (N y)) (H.twist z) +
                        H.mul (H.mul (N x) y) (H.twist (N z)) +
                        H.mul (H.mul x (N y)) (H.twist (N z)) +
                      H.mul (H.mul (N y) (N z)) (H.twist x) +
                        H.mul (H.mul (N y) z) (H.twist (N x)) +
                        H.mul (H.mul y (N z)) (H.twist (N x)) +
                      H.mul (H.mul (N z) (N x)) (H.twist y) +
                        H.mul (H.mul (N z) x) (H.twist (N y)) +
                        H.mul (H.mul z (N x)) (H.twist (N y))) -
                    N ((H.mul (H.mul x y) (H.twist (N z)) + H.mul (H.mul (N x) y) (H.twist z) +
                        H.mul (H.mul x (N y)) (H.twist z) - N (H.mul (H.mul x y) (H.twist z))) +
                      (H.mul (H.mul y z) (H.twist (N x)) + H.mul (H.mul (N y) z) (H.twist x) +
                        H.mul (H.mul y (N z)) (H.twist x) - N (H.mul (H.mul y z) (H.twist x))) +
                      (H.mul (H.mul z x) (H.twist (N y)) + H.mul (H.mul (N z) x) (H.twist y) +
                        H.mul (H.mul z (N x)) (H.twist y) -
                        N (H.mul (H.mul z x) (H.twist y)))) := by
                  simp only [map_add, map_sub]; abel
              _ = 0 - N 0 := by rw [hsumA, hsumB]
              _ = 0 := by simp
          have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y z
          simp only [homJacobian_def, linearDeformHomAlgebra_mul, linearDeformHomAlgebra_twist,
            nijenhuisMulBilin_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_add] at hj hL hQ ⊢
          have hgroup : ∀ (j₁ j₂ j₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : A),
              (j₁ + t • b₁ + (t • a₁ + t • (t • c₁))) +
              (j₂ + t • b₂ + (t • a₂ + t • (t • c₂))) +
              (j₃ + t • b₃ + (t • a₃ + t • (t • c₃))) =
              (j₁ + j₂ + j₃) + t • (a₁ + a₂ + a₃ + b₁ + b₂ + b₃) +
                t • (t • (c₁ + c₂ + c₃)) := by
            intro j₁ j₂ j₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
            simp only [smul_add]
            abel
          rw [hgroup, hj, hL, hQ, smul_zero, smul_zero, add_zero, add_zero] }
  · refine ⟨N, fun t x y ↦ ⟨?_, ?_⟩⟩
    · simp only [linearDeformHomAlgebra_mul, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_zero, add_zero, map_add, map_smul,
        nijenhuisMulBilin_apply]
      rw [hN.mul_apply x y]
      simp only [nijenhuisMul_def, map_add, map_sub, smul_add, smul_sub]
      abel
    · simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_add,
        map_smul, hN.map_twist]

/-- The `K`-bilinear map `ψ_Z(u, v) = ρ(Z(u)) v + ρ(Z(v)) u` on `V` induced by a linear map
`Z : V →ₗ[K] A`. -/
def rbInducedLinearDeformBilin {H : HomAlgebra K A} (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (Z : V →ₗ[K] A) : V →ₗ[K] V →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦ ρ.act (Z u) v + ρ.act (Z v) u
      map_add' := fun v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun r v ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, smul_add]

/-- Evaluation of `rbInducedLinearDeformBilin`. -/
@[simp, grind =]
theorem rbInducedLinearDeformBilin_apply {H : HomAlgebra K A} (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (Z : V →ₗ[K] A) (u v : V) :
    rbInducedLinearDeformBilin M ρ Z u v = ρ.act (Z u) v + ρ.act (Z v) u := rfl

/-- If `Z : V →ₗ[K] A` generates a linear deformation of a relative Rota-Baxter operator `T`,
then `ψ_Z(u, v) = ρ(Z(u)) v + ρ(Z(v)) u` generates a linear deformation of the induced
Hom-Jacobi-Jordan algebra `(V, *_T, φ)`. -/
theorem inducedLinearAlgDeformation_of_rbDeformation {H : HomAlgebra K A}
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} [IsHomJacobiJordanRep H M ρ]
    {T Z : V →ₗ[K] A} (hT : IsRelRotaBaxter H M ρ T)
    (hZ : GeneratesLinearRBDeformation H M ρ T Z) :
    ∃ hψ : ∀ u v : V,
        rbInducedLinearDeformBilin M ρ Z ((rbInducedHomAlgebra H M ρ T hT).twist u)
          ((rbInducedHomAlgebra H M ρ T hT).twist v) =
        (rbInducedHomAlgebra H M ρ T hT).twist (rbInducedLinearDeformBilin M ρ Z u v),
      GeneratesLinearAlgDeformation (rbInducedHomAlgebra H M ρ T hT)
        (rbInducedLinearDeformBilin M ρ Z) hψ := by
  have hcompZ : ∀ u : V, Z (M.twist u) = H.twist (Z u) := by
    intro u
    have hc := DFunLike.congr_fun (hZ 1).comp_twist u
    simp only [LinearMap.comp_apply, LinearMap.add_apply, one_smul, map_add, hT.map_twist u] at hc
    exact add_left_cancel hc
  have hψ : ∀ u v : V,
      rbInducedLinearDeformBilin M ρ Z ((rbInducedHomAlgebra H M ρ T hT).twist u)
        ((rbInducedHomAlgebra H M ρ T hT).twist v) =
      (rbInducedHomAlgebra H M ρ T hT).twist (rbInducedLinearDeformBilin M ρ Z u v) := by
    intro u v
    simp only [rbInducedLinearDeformBilin_apply, rbInducedHomAlgebra_twist, hcompZ, map_add,
      ρ.map_twist]
  refine ⟨hψ, fun t ↦ ?_⟩
  have heqAlg :
      linearDeformHomAlgebra (rbInducedHomAlgebra H M ρ T hT)
        (rbInducedLinearDeformBilin M ρ Z) hψ t =
      rbInducedHomAlgebra H M ρ (T + t • Z) (hZ t) := by
    ext u v
    · rfl
    · simp only [linearDeformHomAlgebra_mul, rbInducedHomAlgebra_mul_apply,
        rbInducedLinearDeformBilin_apply, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, smul_add]
      abel
  rw [heqAlg]
  exact isHomJacobiJordan_rbInducedHomAlgebra (T + t • Z) (hZ t)

end LinearAlgDeformation

/-! ### Morphisms, Isomorphisms, and Conjugation of Relative Rota-Baxter Operators -/

section RelRotaBaxterMorphisms

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Coercion of a Hom-algebra equivalence to a function. -/
instance {A₁ : Type*} [AddCommGroup A₁] [Module K A₁]
    {A₂ : Type*} [AddCommGroup A₂] [Module K A₂]
    {H₁ : HomAlgebra K A₁} {H₂ : HomAlgebra K A₂} :
    FunLike (HomAlgebraEquiv H₁ H₂) A₁ A₂ where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂
    congr
    exact HomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Commutation of a Hom-algebra equivalence with twisting maps. -/
theorem HomAlgebraEquiv.map_twist {A₁ : Type*} [AddCommGroup A₁] [Module K A₁]
    {A₂ : Type*} [AddCommGroup A₂] [Module K A₂]
    {H₁ : HomAlgebra K A₁} {H₂ : HomAlgebra K A₂}
    (e : HomAlgebraEquiv H₁ H₂) (x : A₁) :
    e (H₁.twist x) = H₂.twist (e x) :=
  e.map_twist' x

/-- Preservation of multiplication by a Hom-algebra equivalence. -/
theorem HomAlgebraEquiv.map_mul {A₁ : Type*} [AddCommGroup A₁] [Module K A₁]
    {A₂ : Type*} [AddCommGroup A₂] [Module K A₂]
    {H₁ : HomAlgebra K A₁} {H₂ : HomAlgebra K A₂}
    (e : HomAlgebraEquiv H₁ H₂) (x y : A₁) :
    e (H₁.mul x y) = H₂.mul (e x) (e y) :=
  e.map_mul' x y

/-- Underlying Hom-algebra morphism of a Hom-algebra equivalence. -/
def HomAlgebraEquiv.toHomAlgebraHom {A₁ : Type*} [AddCommGroup A₁] [Module K A₁]
    {A₂ : Type*} [AddCommGroup A₂] [Module K A₂]
    {H₁ : HomAlgebra K A₁} {H₂ : HomAlgebra K A₂}
    (e : HomAlgebraEquiv H₁ H₂) : HomAlgebraHom H₁ H₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_twist' := e.map_twist'
  map_mul' := e.map_mul'

/-- Inverse of a Hom-algebra equivalence. -/
def HomAlgebraEquiv.symm {A₁ : Type*} [AddCommGroup A₁] [Module K A₁]
    {A₂ : Type*} [AddCommGroup A₂] [Module K A₂]
    {H₁ : HomAlgebra K A₁} {H₂ : HomAlgebra K A₂}
    (e : HomAlgebraEquiv H₁ H₂) : HomAlgebraEquiv H₂ H₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_twist' y := e.toLinearEquiv.injective (by simp [e.map_twist'])
  map_mul' x y := e.toLinearEquiv.injective (by simp [e.map_mul'])

/-- A **morphism of relative Rota-Baxter operators** from `T'` to `T` consists of a Hom-algebra
endomorphism `φ_A : H → H` and a `K`-linear map `φ_V : V →ₗ[K] V` satisfying `φ_V ∘ φ = φ ∘ φ_V`,
`T ∘ φ_V = φ_A ∘ T'`, and `φ_V(ρ(x) u) = ρ(φ_A(x))(φ_V(u))`. -/
structure RelRotaBaxterMorphism (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T' T : V →ₗ[K] A) where
  /-- The Hom-algebra endomorphism on `H`. -/
  φA : HomAlgebraHom H H
  /-- The `K`-linear endomorphism on `V`. -/
  φV : V →ₗ[K] V
  /-- Commutation of `φV` with `M.twist`. -/
  comp_twist_V : φV.comp M.twist = M.twist.comp φV
  /-- Intertwining of `T'` and `T`: `T ∘ φV = φA ∘ T'`. -/
  comm_op : T.comp φV = φA.toLinearMap.comp T'
  /-- Equivariance of the action: `φV(ρ(x) u) = ρ(φA(x))(φV(u))`. -/
  map_act : ∀ (x : A) (u : V), φV (ρ.act x u) = ρ.act (φA x) (φV u)

/-- Pointwise commutation of `f.φV` with `M.twist`. -/
theorem RelRotaBaxterMorphism.map_twist_V {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (f : RelRotaBaxterMorphism H M ρ T' T) (u : V) :
    f.φV (M.twist u) = M.twist (f.φV u) :=
  DFunLike.congr_fun f.comp_twist_V u

/-- Pointwise intertwining `T (f.φV u) = f.φA (T' u)`. -/
theorem RelRotaBaxterMorphism.comm_op_apply {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (f : RelRotaBaxterMorphism H M ρ T' T) (u : V) :
    T (f.φV u) = f.φA (T' u) :=
  DFunLike.congr_fun f.comm_op u

/-- An **isomorphism of relative Rota-Baxter operators** from `T'` to `T` consists of a
Hom-algebra automorphism `φ_A : HomAlgebraEquiv H H` and a `K`-linear automorphism
`φ_V : V ≃ₗ[K] V` satisfying the morphism compatibility identities. -/
structure RelRotaBaxterIso (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (T' T : V →ₗ[K] A) where
  /-- The Hom-algebra automorphism on `H`. -/
  φA : HomAlgebraEquiv H H
  /-- The `K`-linear automorphism on `V`. -/
  φV : V ≃ₗ[K] V
  /-- Commutation of `φV` with `M.twist`. -/
  comp_twist_V : φV.toLinearMap.comp M.twist = M.twist.comp φV.toLinearMap
  /-- Intertwining of `T'` and `T`: `T ∘ φV = φA ∘ T'`. -/
  comm_op : T.comp φV.toLinearMap = φA.toLinearEquiv.toLinearMap.comp T'
  /-- Equivariance of the action: `φV(ρ(x) u) = ρ(φA(x))(φV(u))`. -/
  map_act : ∀ (x : A) (u : V), φV (ρ.act x u) = ρ.act (φA x) (φV u)

/-- Pointwise commutation of `e.φV` with `M.twist`. -/
theorem RelRotaBaxterIso.map_twist_V {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (e : RelRotaBaxterIso H M ρ T' T) (u : V) :
    e.φV (M.twist u) = M.twist (e.φV u) :=
  DFunLike.congr_fun e.comp_twist_V u

/-- Pointwise intertwining `T (e.φV u) = e.φA (T' u)`. -/
theorem RelRotaBaxterIso.comm_op_apply {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (e : RelRotaBaxterIso H M ρ T' T) (u : V) :
    T (e.φV u) = e.φA (T' u) :=
  DFunLike.congr_fun e.comm_op u

/-- Underlying `RelRotaBaxterMorphism` of a `RelRotaBaxterIso`. -/
def RelRotaBaxterIso.toRelRotaBaxterMorphism {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (e : RelRotaBaxterIso H M ρ T' T) : RelRotaBaxterMorphism H M ρ T' T where
  φA := e.φA.toHomAlgebraHom
  φV := e.φV.toLinearMap
  comp_twist_V := e.comp_twist_V
  comm_op := e.comm_op
  map_act := e.map_act

/-- If `(φ_A, φ_V)` is an isomorphism of relative Rota-Baxter operators from `T'` to `T`, then
`(φ_A⁻¹, φ_V⁻¹)` is an isomorphism from `T` to `T'`. -/
def RelRotaBaxterIso.symm {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (e : RelRotaBaxterIso H M ρ T' T) : RelRotaBaxterIso H M ρ T T' where
  φA := e.φA.symm
  φV := e.φV.symm
  comp_twist_V := by
    ext u
    apply e.φV.injective
    simp [e.map_twist_V]
  comm_op := by
    ext u
    apply e.φA.toLinearEquiv.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, HomAlgebraEquiv.symm]
    rw [e.φA.toLinearEquiv.apply_symm_apply]
    change e.φA (T' (e.φV.symm u)) = T u
    rw [← e.comm_op_apply, e.φV.apply_symm_apply]
  map_act x u := by
    apply e.φV.injective
    simp only [HomAlgebraEquiv.symm]
    rw [e.φV.apply_symm_apply, e.map_act]
    change ρ.act x u = ρ.act (e.φA.toLinearEquiv (e.φA.toLinearEquiv.symm x)) (e.φV (e.φV.symm u))
    rw [e.φA.toLinearEquiv.apply_symm_apply, e.φV.apply_symm_apply]

/-- A morphism `(φ_A, φ_V)` from `T'` to `T` induces a Hom-algebra morphism `φ_V` from
`(V, *_{T'}, φ)` to `(V, *_T, φ)`. -/
def RelRotaBaxterMorphism.toInducedHomAlgebraHom {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (f : RelRotaBaxterMorphism H M ρ T' T)
    (hT' : IsRelRotaBaxter H M ρ T') (hT : IsRelRotaBaxter H M ρ T) :
    HomAlgebraHom (rbInducedHomAlgebra H M ρ T' hT') (rbInducedHomAlgebra H M ρ T hT) where
  toLinearMap := f.φV
  map_twist' := f.map_twist_V
  map_mul' u v := by
    simp only [rbInducedHomAlgebra_mul_apply, map_add, f.map_act, ← f.comm_op_apply]

/-- An isomorphism `(φ_A, φ_V)` from `T'` to `T` induces a Hom-algebra equivalence `φ_V` from
`(V, *_{T'}, φ)` to `(V, *_T, φ)`. -/
def RelRotaBaxterIso.toInducedHomAlgebraEquiv {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T' T : V →ₗ[K] A}
    (e : RelRotaBaxterIso H M ρ T' T)
    (hT' : IsRelRotaBaxter H M ρ T') (hT : IsRelRotaBaxter H M ρ T) :
    HomAlgebraEquiv (rbInducedHomAlgebra H M ρ T' hT') (rbInducedHomAlgebra H M ρ T hT) where
  toLinearEquiv := e.φV
  map_twist' := e.map_twist_V
  map_mul' u v := by
    simp only [rbInducedHomAlgebra_mul_apply, map_add, e.map_act, ← e.comm_op_apply]

/-- Conjugation of a relative Rota-Baxter operator `T` by a compatible pair of automorphisms
`(φ_A, φ_V)` yields a relative Rota-Baxter operator `T' = φ_A⁻¹ ∘ T ∘ φ_V`. -/
theorem conjRelRotaBaxter {H : HomAlgebra K A} {M : HomModule K V}
    {ρ : HomAlgebra.LeftAction H M} {T : V →ₗ[K] A}
    (hT : IsRelRotaBaxter H M ρ T)
    (φA : HomAlgebraEquiv H H) (φV : V ≃ₗ[K] V)
    (hcompV : φV.toLinearMap.comp M.twist = M.twist.comp φV.toLinearMap)
    (hact : ∀ (x : A) (u : V), φV (ρ.act x u) = ρ.act (φA x) (φV u)) :
    IsRelRotaBaxter H M ρ
      (φA.toLinearEquiv.symm.toLinearMap.comp (T.comp φV.toLinearMap)) where
  comp_twist := by
    ext u
    apply φA.toLinearEquiv.injective
    have hV : φV (M.twist u) = M.twist (φV u) := DFunLike.congr_fun hcompV u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hV, hT.map_twist]
    rw [φA.toLinearEquiv.apply_symm_apply]
    have htw := φA.map_twist (φA.toLinearEquiv.symm (T (φV u)))
    change φA.toLinearEquiv (H.twist (φA.toLinearEquiv.symm (T (φV u)))) =
      H.twist (φA.toLinearEquiv (φA.toLinearEquiv.symm (T (φV u)))) at htw
    rw [φA.toLinearEquiv.apply_symm_apply] at htw
    exact htw.symm
  mul_apply u v := by
    let T' : V →ₗ[K] A := φA.toLinearEquiv.symm.toLinearMap.comp (T.comp φV.toLinearMap)
    have hcomm : ∀ w : V, φA (T' w) = T (φV w) := fun w ↦
      φA.toLinearEquiv.apply_symm_apply (T (φV w))
    apply φA.toLinearEquiv.injective
    calc φA (H.mul (T' u) (T' v))
        = H.mul (φA (T' u)) (φA (T' v)) := φA.map_mul (T' u) (T' v)
      _ = H.mul (T (φV u)) (T (φV v)) := by rw [hcomm u, hcomm v]
      _ = T (ρ.act (T (φV u)) (φV v) + ρ.act (T (φV v)) (φV u)) := hT.mul_apply (φV u) (φV v)
      _ = T (ρ.act (φA (T' u)) (φV v) + ρ.act (φA (T' v)) (φV u)) := by rw [hcomm u, hcomm v]
      _ = T (φV (ρ.act (T' u) v) + φV (ρ.act (T' v) u)) := by rw [hact, hact]
      _ = T (φV (ρ.act (T' u) v + ρ.act (T' v) u)) := by rw [← map_add]
      _ = φA (T' (ρ.act (T' u) v + ρ.act (T' v) u)) := (hcomm _).symm

end RelRotaBaxterMorphisms

end Papers.arxiv_2308_04203
