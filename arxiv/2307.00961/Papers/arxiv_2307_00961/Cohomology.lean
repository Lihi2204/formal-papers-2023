module

public import Papers.arxiv_2307_00961.EmbeddingTensor
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Representations and Cohomology of Embedding Tensors on 3-Hom-Lie Algebras

Formalization of Section 3 of *Embedding tensors on 3-Hom-Lie algebras* (`arXiv:2307.00961v1`):
representations of 3-Hom-Leibniz algebras, the induced representation `(L; l_T, m_T, r_T, α)` of
the 3-Hom-Leibniz algebra `(V, [·, ·, ·]_T, β)` on `L` (Lemma 3.2), the cochain spaces
`C^n_{3HLei}(L, V)` and `C^n_T(V, L)`, the coboundary operators `δ` and `δ_T`, the degree-0
coboundary map `℘(a, b)`, the proof that `δ_T (℘(a, b)) = 0` (Proposition 3.3), and the
cohomology groups `H^1_T(V, L) = Z^1_T(V, L) / B^1_T(V, L)` and `H^n_{3HLei}(L, V)`.

## Main declarations

- `ThreeHomLeibnizRep`: representation `(V; l, m, r, β)` of a 3-Hom-Leibniz algebra
  `(L, [·, ·, ·]_L, α)` satisfying twist equivariance and Eqs. (3.1)–(3.5).
- `EmbeddingTensor.repLeft`, `EmbeddingTensor.repMid`,
  `EmbeddingTensor.repRight`, `EmbeddingTensor.inducedRep`: Lemma 3.2
  constructing the representation `(L; l_T, m_T, r_T, α)` of `(V, [·, ·, ·]_T, β)` on `L`.
- `ThreeHomLeibnizRep.Cochain1`, `ThreeHomLeibnizRep.Cochain2`,
  `ThreeHomLeibnizRep.CochainN`: `1`-cochains, `2`-cochains, and general `n`-cochains
  `C^n_{3HLei}(L, V)` (`n ≥ 1`) commuting with `α̃^{⊗ (n-1)} ⊗ α` and `β`.
- `ThreeHomLeibnizRep.coboundary1`, `ThreeHomLeibnizRep.coboundaryNOnPairs`:
  the degree-`1` coboundary map `δ : C^1_{3HLei} → C^2_{3HLei}` and the general degree-`n`
  coboundary formula on pure fundamental pairs `(x₁, y₁), …, (xₙ, yₙ)` and `z`.
- `Papers.arxiv_2307_00961.EmbeddingTensor.Cochain0`, `Papers.arxiv_2307_00961.EmbeddingTensor.wp`,
  `EmbeddingTensor.coboundary0`, `EmbeddingTensor.coboundary1`: the
  degree-`0` cochain module `C^0_T(V, L)`, the operator `℘(a, b)`, and the coboundary maps
  `δ_T : C^0_T → C^1_T` and `δ_T : C^1_T → C^2_T`.
- `Papers.arxiv_2307_00961.EmbeddingTensor.coboundary1_wp_eq_zero`,
  `Papers.arxiv_2307_00961.EmbeddingTensor.coboundary1_comp_coboundary0`: Proposition 3.3 proving
  `δ_T(℘(a, b)) = 0` for all `(a, b) ∈ C^0_T(V, L)` when `(L, [·, ·, ·], α)` and `(V; ρ, β)` are
  regular.
- `EmbeddingTensor.Cocycles1`, `EmbeddingTensor.Coboundaries1`,
  `EmbeddingTensor.Cohomology1`: `Z^1_T(V, L)`, `B^1_T(V, L)`, and the first cohomology
  group `H^1_T(V, L) = Z^1_T(V, L) / B^1_T(V, L)` of an embedding tensor `T`.

## Source correspondence

- `main.tex` (Section 3):
  - Definition 3.1 & Eqs. (3.1)–(3.5) (lines 371–397): `ThreeHomLeibnizRep`.
  - `n`-cochains and coboundary `δ` (lines 399–419): `ThreeHomLeibnizRep.Cochain1`,
    `ThreeHomLeibnizRep.Cochain2`, `ThreeHomLeibnizRep.CochainN`,
    `ThreeHomLeibnizRep.coboundary1`, `ThreeHomLeibnizRep.coboundaryNOnPairs`.
  - Lemma 3.2 (lines 422–483): `EmbeddingTensor.inducedRep`.
  - `δ_T` in degree `1` and degree `0` (`℘(a, b)`) (lines 487–509):
    `EmbeddingTensor.coboundary1`, `EmbeddingTensor.Cochain0`, `EmbeddingTensor.wp`,
    `EmbeddingTensor.coboundary0`.
  - Proposition 3.3 (lines 511–534): `EmbeddingTensor.coboundary1_wp_eq_zero`,
    `EmbeddingTensor.coboundary1_comp_coboundary0`.
  - Cohomology groups `H^1_T(V, L)` (lines 539–543): `EmbeddingTensor.Cocycles1`,
    `EmbeddingTensor.Coboundaries1`, `EmbeddingTensor.Cohomology1`.
-/

public section

namespace Papers.arxiv_2307_00961

universe u v w

/-! ### Representations of 3-Hom-Leibniz algebras -/

/-- A representation `(V; l, m, r, β)` of a 3-Hom-Leibniz algebra `(L, [·, ·, ·]_L, α)` consists of
a `K`-module `V`, a linear endomorphism `β : V →ₗ[K] V`, and three trilinear actions `l`, `m`, `r`
satisfying twist compatibility and the five ternary Leibniz representation identities. -/
@[ext]
structure ThreeHomLeibnizRep {K : Type u} {L : Type v} [CommRing K]
    [AddCommGroup L] [Module K L] (A : ThreeHomLeibnizAlgebra K L)
    (V : Type w) [AddCommGroup V] [Module K V] where
  /-- Left action `l : L →ₗ L →ₗ V →ₗ V`. -/
  l : L →ₗ[K] L →ₗ[K] V →ₗ[K] V
  /-- Middle action `m : L →ₗ V →ₗ L →ₗ V`. -/
  m : L →ₗ[K] V →ₗ[K] L →ₗ[K] V
  /-- Right action `r : V →ₗ L →ₗ L →ₗ V`. -/
  r : V →ₗ[K] L →ₗ[K] L →ₗ[K] V
  /-- Twisting endomorphism `β : V →ₗ[K] V`. -/
  twist : V →ₗ[K] V
  /-- Twist compatibility for `l`: `l(α(x), α(y), β(u)) = β(l(x, y, u))`. -/
  l_twist : ∀ x y : L, ∀ u : V, l (A.twist x) (A.twist y) (twist u) = twist (l x y u)
  /-- Twist compatibility for `m`: `m(α(x), β(u), α(z)) = β(m(x, u, z))`. -/
  m_twist : ∀ x z : L, ∀ u : V, m (A.twist x) (twist u) (A.twist z) = twist (m x u z)
  /-- Twist compatibility for `r`: `r(β(u), α(y), α(z)) = β(r(u, y, z))`. -/
  r_twist : ∀ y z : L, ∀ u : V, r (twist u) (A.twist y) (A.twist z) = twist (r u y z)
  /-- First ternary Leibniz action identity (`l` with `l`). -/
  eq_3_1 : ∀ a b x y : L, ∀ u : V,
    l (A.bracket a b x) (A.twist y) (twist u) +
      l (A.twist x) (A.bracket a b y) (twist u) +
      l (A.twist x) (A.twist y) (l a b u) =
    l (A.twist a) (A.twist b) (l x y u)
  /-- Second ternary Leibniz action identity (`l` with `m`). -/
  eq_3_2 : ∀ a b x z : L, ∀ u : V,
    m (A.bracket a b x) (twist u) (A.twist z) +
      m (A.twist x) (l a b u) (A.twist z) +
      m (A.twist x) (twist u) (A.bracket a b z) =
    l (A.twist a) (A.twist b) (m x u z)
  /-- Third ternary Leibniz action identity (`l` with `r`). -/
  eq_3_3 : ∀ a b y z : L, ∀ u : V,
    r (l a b u) (A.twist y) (A.twist z) +
      r (twist u) (A.bracket a b y) (A.twist z) +
      r (twist u) (A.twist y) (A.bracket a b z) =
    l (A.twist a) (A.twist b) (r u y z)
  /-- Fourth ternary Leibniz action identity (`m` on a bracket). -/
  eq_3_4 : ∀ a x y z : L, ∀ u : V,
    r (m a u x) (A.twist y) (A.twist z) +
      m (A.twist x) (m a u y) (A.twist z) +
      l (A.twist x) (A.twist y) (m a u z) =
    m (A.twist a) (twist u) (A.bracket x y z)
  /-- Fifth ternary Leibniz action identity (`r` on a bracket). -/
  eq_3_5 : ∀ b x y z : L, ∀ u : V,
    r (r u b x) (A.twist y) (A.twist z) +
      m (A.twist x) (r u b y) (A.twist z) +
      l (A.twist x) (A.twist y) (r u b z) =
    r (twist u) (A.twist b) (A.bracket x y z)

/-! ### Induced representation of `(V, [·, ·, ·]_T, β)` on `L` -/

namespace EmbeddingTensor

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}

/-- Induced left action `l_T(u, v, x) = [Tu, Tv, x]` of `V` on `L`. -/
def repLeft (T : EmbeddingTensor A R) : V →ₗ[K] V →ₗ[K] L →ₗ[K] L where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun x ↦ A.br (T u) (T v) x
          map_add' := fun x₁ x₂ ↦ A.br_add_right (T u) (T v) x₁ x₂
          map_smul' := fun c x ↦ A.br_smul_right c (T u) (T v) x }
      map_add' := fun v₁ v₂ ↦ by ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.add_apply, map_add, ThreeHomLieAlgebra.br_add_mid]
      map_smul' := fun c v ↦ by ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply, RingHom.id_apply, map_smul, ThreeHomLieAlgebra.br_smul_mid] }
  map_add' u₁ u₂ := by
    ext v x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      ThreeHomLieAlgebra.br_add_left]
  map_smul' c u := by
    ext v x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      ThreeHomLieAlgebra.br_smul_left]

@[simp]
lemma repLeft_apply (T : EmbeddingTensor A R) (u v : V) (x : L) :
    T.repLeft u v x = A.br (T u) (T v) x := by rfl

/-- Induced middle action `m_T(u, x, v) = [Tu, x, Tv] - T(ρ(Tu, x)v)` of `V` on `L`. -/
def repMid (T : EmbeddingTensor A R) : V →ₗ[K] L →ₗ[K] V →ₗ[K] L where
  toFun u :=
    { toFun := fun x ↦
        { toFun := fun v ↦ A.br (T u) x (T v) - T (R.act (T u) x v)
          map_add' := fun v₁ v₂ ↦ by
            simp only [map_add, ThreeHomLieAlgebra.br_add_right]; abel
          map_smul' := fun c v ↦ by
            simp only [map_smul, ThreeHomLieAlgebra.br_smul_right, RingHom.id_apply, smul_sub] }
      map_add' := fun x₁ x₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ThreeHomLieAlgebra.br_add_mid, ThreeHomLieRep.act_add_right, map_add]
        abel
      map_smul' := fun c x ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          ThreeHomLieAlgebra.br_smul_mid, ThreeHomLieRep.act_smul_right, map_smul, smul_sub] }
  map_add' u₁ u₂ := by
    ext x v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      ThreeHomLieAlgebra.br_add_left, ThreeHomLieRep.act_add_left]
    abel
  map_smul' c u := by
    ext x v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      ThreeHomLieAlgebra.br_smul_left, ThreeHomLieRep.act_smul_left, smul_sub]

@[simp]
lemma repMid_apply (T : EmbeddingTensor A R) (u : V) (x : L) (v : V) :
    T.repMid u x v = A.br (T u) x (T v) - T (R.act (T u) x v) := by rfl

/-- Induced right action `r_T(x, u, v) = [x, Tu, Tv] - T(ρ(x, Tu)v)` of `V` on `L`. -/
def repRight (T : EmbeddingTensor A R) : L →ₗ[K] V →ₗ[K] V →ₗ[K] L where
  toFun x :=
    { toFun := fun u ↦
        { toFun := fun v ↦ A.br x (T u) (T v) - T (R.act x (T u) v)
          map_add' := fun v₁ v₂ ↦ by
            simp only [map_add, ThreeHomLieAlgebra.br_add_right]; abel
          map_smul' := fun c v ↦ by
            simp only [map_smul, ThreeHomLieAlgebra.br_smul_right, RingHom.id_apply, smul_sub] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          ThreeHomLieAlgebra.br_add_mid, ThreeHomLieRep.act_add_right]
        abel
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, ThreeHomLieAlgebra.br_smul_mid, ThreeHomLieRep.act_smul_right, smul_sub] }
  map_add' x₁ x₂ := by
    ext u v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ThreeHomLieAlgebra.br_add_left, ThreeHomLieRep.act_add_left, map_add]
    abel
  map_smul' c x := by
    ext u v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      ThreeHomLieAlgebra.br_smul_left, ThreeHomLieRep.act_smul_left, map_smul, smul_sub]

@[simp]
lemma repRight_apply (T : EmbeddingTensor A R) (x : L) (u v : V) :
    T.repRight x u v = A.br x (T u) (T v) - T (R.act x (T u) v) := by rfl

private lemma act_comm_sum_eq (p q r s : L) (w : V) :
    R.act (A.br p q r) (A.twist s) (R.twist w) +
      R.act (A.twist r) (A.br p q s) (R.twist w) +
      R.act (A.twist r) (A.twist s) (R.act p q w) =
    R.act (A.twist p) (A.twist q) (R.act r s w) := by
  have h23 := R.act_comm_apply p q r s w
  have hswap : R.act (A.twist r) (A.br p q s) (R.twist w) =
      -R.act (A.br p q s) (A.twist r) (R.twist w) := by
    rw [R.act_swap (A.br p q s) (A.twist r)]; rfl
  rw [hswap]
  have hsub := sub_eq_zero.mpr h23
  have h0 :
      (R.act (A.br p q r) (A.twist s) (R.twist w) +
        -R.act (A.br p q s) (A.twist r) (R.twist w) +
        R.act (A.twist r) (A.twist s) (R.act p q w)) -
      R.act (A.twist p) (A.twist q) (R.act r s w) = 0 := by
    calc
      (R.act (A.br p q r) (A.twist s) (R.twist w) +
        -R.act (A.br p q s) (A.twist r) (R.twist w) +
        R.act (A.twist r) (A.twist s) (R.act p q w)) -
      R.act (A.twist p) (A.twist q) (R.act r s w)
          = -(R.act (A.twist p) (A.twist q) (R.act r s w) -
              R.act (A.twist r) (A.twist s) (R.act p q w) -
              (R.act (A.br p q r) (A.twist s) (R.twist w) -
                R.act (A.br p q s) (A.twist r) (R.twist w))) := by abel
      _ = 0 := by rw [hsub, neg_zero]
  exact sub_eq_zero.mp h0

/-- Helper identity establishing the fourth ternary Leibniz action identity for
`(L; l_T, m_T, r_T, α)`. -/
lemma inducedRep_eq_3_4 (T : EmbeddingTensor A R) (a x y z : V) (u : L) :
    T.repRight (T.repMid a u x) (R.twist y) (R.twist z) +
      T.repMid (R.twist x) (T.repMid a u y) (R.twist z) +
      T.repLeft (R.twist x) (R.twist y) (T.repMid a u z) =
    T.repMid (R.twist a) (A.twist u) (T.inducedThreeHomLeibniz.bracket x y z) := by
  simp only [repRight_apply, repMid_apply, repLeft_apply, inducedThreeHomLeibniz_bracket,
    T.map_twist]
  simp only [ThreeHomLieAlgebra.br_sub_left, ThreeHomLieAlgebra.br_sub_mid,
    ThreeHomLieAlgebra.br_sub_right, ThreeHomLieRep.act_sub_left, ThreeHomLieRep.act_sub_right,
    LinearMap.sub_apply, map_sub]
  have hc1 : A.br (T (R.act (T a) u x)) (A.twist (T y)) (A.twist (T z)) =
      T (R.act (T (R.act (T a) u x)) (A.twist (T y)) (R.twist z)) := by
    rw [← T.map_twist y, ← T.map_twist z]
    exact T.bracket_map (R.act (T a) u x) (R.twist y) (R.twist z)
  have hc2 : A.br (A.twist (T x)) (T (R.act (T a) u y)) (A.twist (T z)) =
      T (R.act (A.twist (T x)) (T (R.act (T a) u y)) (R.twist z)) := by
    rw [← T.map_twist x, ← T.map_twist z]
    exact T.bracket_map (R.twist x) (R.act (T a) u y) (R.twist z)
  have hc3 : A.br (A.twist (T x)) (A.twist (T y)) (T (R.act (T a) u z)) =
      T (R.act (A.twist (T x)) (A.twist (T y)) (R.act (T a) u z)) := by
    rw [← T.map_twist x, ← T.map_twist y]
    exact T.bracket_map (R.twist x) (R.twist y) (R.act (T a) u z)
  have hbr_rhs : A.br (A.twist (T a)) (A.twist u) (T (R.act (T x) (T y) z)) =
      A.br (A.twist (T a)) (A.twist u) (A.br (T x) (T y) (T z)) := by
    rw [← T.bracket_map x y z]
  have hHFJ := A.homFilippovJacobi_br (T a) u (T x) (T y) (T z)
  have hTrho : T (R.act (A.br (T a) u (T x)) (A.twist (T y)) (R.twist z)) +
        T (R.act (A.twist (T x)) (A.br (T a) u (T y)) (R.twist z)) +
        T (R.act (A.twist (T x)) (A.twist (T y)) (R.act (T a) u z)) =
      T (R.act (A.twist (T a)) (A.twist u) (R.act (T x) (T y) z)) := by
    rw [← map_add, ← map_add, act_comm_sum_eq (T a) u (T x) (T y) z]
  rw [hc1, hc2, hc3, hbr_rhs]
  calc
    (A.br (A.br (T a) u (T x)) (A.twist (T y)) (A.twist (T z)) -
        T (R.act (T (R.act (T a) u x)) (A.twist (T y)) (R.twist z)) -
        (T (R.act (A.br (T a) u (T x)) (A.twist (T y)) (R.twist z)) -
          T (R.act (T (R.act (T a) u x)) (A.twist (T y)) (R.twist z)))) +
      (A.br (A.twist (T x)) (A.br (T a) u (T y)) (A.twist (T z)) -
        T (R.act (A.twist (T x)) (T (R.act (T a) u y)) (R.twist z)) -
        (T (R.act (A.twist (T x)) (A.br (T a) u (T y)) (R.twist z)) -
          T (R.act (A.twist (T x)) (T (R.act (T a) u y)) (R.twist z)))) +
      (A.br (A.twist (T x)) (A.twist (T y)) (A.br (T a) u (T z)) -
        T (R.act (A.twist (T x)) (A.twist (T y)) (R.act (T a) u z)))
        = (A.br (A.br (T a) u (T x)) (A.twist (T y)) (A.twist (T z)) +
            A.br (A.twist (T x)) (A.br (T a) u (T y)) (A.twist (T z)) +
            A.br (A.twist (T x)) (A.twist (T y)) (A.br (T a) u (T z))) -
          (T (R.act (A.br (T a) u (T x)) (A.twist (T y)) (R.twist z)) +
            T (R.act (A.twist (T x)) (A.br (T a) u (T y)) (R.twist z)) +
            T (R.act (A.twist (T x)) (A.twist (T y)) (R.act (T a) u z))) := by abel
    _ = A.br (A.twist (T a)) (A.twist u) (A.br (T x) (T y) (T z)) -
          T (R.act (A.twist (T a)) (A.twist u) (R.act (T x) (T y) z)) := by
      rw [← hHFJ, hTrho]

/-- Helper identity establishing the fifth ternary Leibniz action identity for
`(L; l_T, m_T, r_T, α)`. -/
lemma inducedRep_eq_3_5 (T : EmbeddingTensor A R) (b x y z : V) (u : L) :
    T.repRight (T.repRight u b x) (R.twist y) (R.twist z) +
      T.repMid (R.twist x) (T.repRight u b y) (R.twist z) +
      T.repLeft (R.twist x) (R.twist y) (T.repRight u b z) =
    T.repRight (A.twist u) (R.twist b) (T.inducedThreeHomLeibniz.bracket x y z) := by
  simp only [repRight_apply, repMid_apply, repLeft_apply, inducedThreeHomLeibniz_bracket,
    T.map_twist]
  simp only [ThreeHomLieAlgebra.br_sub_left, ThreeHomLieAlgebra.br_sub_mid,
    ThreeHomLieAlgebra.br_sub_right, ThreeHomLieRep.act_sub_left, ThreeHomLieRep.act_sub_right,
    LinearMap.sub_apply, map_sub]
  have hc1 : A.br (T (R.act u (T b) x)) (A.twist (T y)) (A.twist (T z)) =
      T (R.act (T (R.act u (T b) x)) (A.twist (T y)) (R.twist z)) := by
    rw [← T.map_twist y, ← T.map_twist z]
    exact T.bracket_map (R.act u (T b) x) (R.twist y) (R.twist z)
  have hc2 : A.br (A.twist (T x)) (T (R.act u (T b) y)) (A.twist (T z)) =
      T (R.act (A.twist (T x)) (T (R.act u (T b) y)) (R.twist z)) := by
    rw [← T.map_twist x, ← T.map_twist z]
    exact T.bracket_map (R.twist x) (R.act u (T b) y) (R.twist z)
  have hc3 : A.br (A.twist (T x)) (A.twist (T y)) (T (R.act u (T b) z)) =
      T (R.act (A.twist (T x)) (A.twist (T y)) (R.act u (T b) z)) := by
    rw [← T.map_twist x, ← T.map_twist y]
    exact T.bracket_map (R.twist x) (R.twist y) (R.act u (T b) z)
  have hbr_rhs : A.br (A.twist u) (A.twist (T b)) (T (R.act (T x) (T y) z)) =
      A.br (A.twist u) (A.twist (T b)) (A.br (T x) (T y) (T z)) := by
    rw [← T.bracket_map x y z]
  have hHFJ := A.homFilippovJacobi_br u (T b) (T x) (T y) (T z)
  have hTrho : T (R.act (A.br u (T b) (T x)) (A.twist (T y)) (R.twist z)) +
        T (R.act (A.twist (T x)) (A.br u (T b) (T y)) (R.twist z)) +
        T (R.act (A.twist (T x)) (A.twist (T y)) (R.act u (T b) z)) =
      T (R.act (A.twist u) (A.twist (T b)) (R.act (T x) (T y) z)) := by
    rw [← map_add, ← map_add, act_comm_sum_eq u (T b) (T x) (T y) z]
  rw [hc1, hc2, hc3, hbr_rhs]
  calc
    (A.br (A.br u (T b) (T x)) (A.twist (T y)) (A.twist (T z)) -
        T (R.act (T (R.act u (T b) x)) (A.twist (T y)) (R.twist z)) -
        (T (R.act (A.br u (T b) (T x)) (A.twist (T y)) (R.twist z)) -
          T (R.act (T (R.act u (T b) x)) (A.twist (T y)) (R.twist z)))) +
      (A.br (A.twist (T x)) (A.br u (T b) (T y)) (A.twist (T z)) -
        T (R.act (A.twist (T x)) (T (R.act u (T b) y)) (R.twist z)) -
        (T (R.act (A.twist (T x)) (A.br u (T b) (T y)) (R.twist z)) -
          T (R.act (A.twist (T x)) (T (R.act u (T b) y)) (R.twist z)))) +
      (A.br (A.twist (T x)) (A.twist (T y)) (A.br u (T b) (T z)) -
        T (R.act (A.twist (T x)) (A.twist (T y)) (R.act u (T b) z)))
        = (A.br (A.br u (T b) (T x)) (A.twist (T y)) (A.twist (T z)) +
            A.br (A.twist (T x)) (A.br u (T b) (T y)) (A.twist (T z)) +
            A.br (A.twist (T x)) (A.twist (T y)) (A.br u (T b) (T z))) -
          (T (R.act (A.br u (T b) (T x)) (A.twist (T y)) (R.twist z)) +
            T (R.act (A.twist (T x)) (A.br u (T b) (T y)) (R.twist z)) +
            T (R.act (A.twist (T x)) (A.twist (T y)) (R.act u (T b) z))) := by abel
    _ = A.br (A.twist u) (A.twist (T b)) (A.br (T x) (T y) (T z)) -
          T (R.act (A.twist u) (A.twist (T b)) (R.act (T x) (T y) z)) := by
      rw [← hHFJ, hTrho]

/-- For any embedding tensor `T : V →ₗ[K] L`, `(L; l_T, m_T, r_T, α)` is a representation of the
induced 3-Hom-Leibniz algebra `(V, [·, ·, ·]_T, β)`. -/
def inducedRep (T : EmbeddingTensor A R) :
    ThreeHomLeibnizRep T.inducedThreeHomLeibniz L where
  l := T.repLeft
  m := T.repMid
  r := T.repRight
  twist := A.twist
  l_twist := fun u v x ↦ by
    simp only [repLeft_apply, inducedThreeHomLeibniz_twist, T.map_twist,
      ThreeHomLieAlgebra.twist_br]
  m_twist := fun u v x ↦ by
    simp only [repMid_apply, inducedThreeHomLeibniz_twist, T.map_twist,
      ThreeHomLieAlgebra.twist_br, R.act_twist_apply, map_sub]
  r_twist := fun u v x ↦ by
    simp only [repRight_apply, inducedThreeHomLeibniz_twist, T.map_twist,
      ThreeHomLieAlgebra.twist_br, R.act_twist_apply, map_sub]
  eq_3_1 := fun u v s t x ↦ by
    simp only [repLeft_apply, inducedThreeHomLeibniz_bracket, inducedThreeHomLeibniz_twist,
      T.map_twist, ← T.bracket_map]
    exact (A.homFilippovJacobi_br (T u) (T v) (T s) (T t) x).symm
  eq_3_2 := fun u v s t x ↦ by
    simp only [repMid_apply, repLeft_apply, inducedThreeHomLeibniz_bracket,
      inducedThreeHomLeibniz_twist, T.map_twist, ← T.bracket_map,
      ThreeHomLieAlgebra.br_sub_right]
    have hHFJ := A.homFilippovJacobi_br (T u) (T v) (T s) x (T t)
    have hTact : T (R.act (A.twist (T u)) (A.twist (T v)) (R.act (T s) x t)) =
        A.br (A.twist (T u)) (A.twist (T v)) (T (R.act (T s) x t)) := by
      rw [← T.map_twist u, ← T.map_twist v]
      exact (T.bracket_map (R.twist u) (R.twist v) (R.act (T s) x t)).symm
    have hTrho : T (R.act (A.br (T u) (T v) (T s)) (A.twist x) (R.twist t)) +
          T (R.act (A.twist (T s)) (A.br (T u) (T v) x) (R.twist t)) +
          T (R.act (A.twist (T s)) (A.twist x) (R.act (T u) (T v) t)) =
        A.br (A.twist (T u)) (A.twist (T v)) (T (R.act (T s) x t)) := by
      rw [← map_add, ← map_add, act_comm_sum_eq (T u) (T v) (T s) x t, hTact]
    calc
      (A.br (A.br (T u) (T v) (T s)) (A.twist x) (A.twist (T t)) -
          T (R.act (A.br (T u) (T v) (T s)) (A.twist x) (R.twist t))) +
        (A.br (A.twist (T s)) (A.br (T u) (T v) x) (A.twist (T t)) -
          T (R.act (A.twist (T s)) (A.br (T u) (T v) x) (R.twist t))) +
        (A.br (A.twist (T s)) (A.twist x) (A.br (T u) (T v) (T t)) -
          T (R.act (A.twist (T s)) (A.twist x) (R.act (T u) (T v) t)))
          = (A.br (A.br (T u) (T v) (T s)) (A.twist x) (A.twist (T t)) +
              A.br (A.twist (T s)) (A.br (T u) (T v) x) (A.twist (T t)) +
              A.br (A.twist (T s)) (A.twist x) (A.br (T u) (T v) (T t))) -
            (T (R.act (A.br (T u) (T v) (T s)) (A.twist x) (R.twist t)) +
              T (R.act (A.twist (T s)) (A.br (T u) (T v) x) (R.twist t)) +
              T (R.act (A.twist (T s)) (A.twist x) (R.act (T u) (T v) t))) := by abel
      _ = A.br (A.twist (T u)) (A.twist (T v)) (A.br (T s) x (T t)) -
            A.br (A.twist (T u)) (A.twist (T v)) (T (R.act (T s) x t)) := by
        rw [← hHFJ, hTrho]
  eq_3_3 := fun u v s t x ↦ by
    simp only [repRight_apply, repLeft_apply, inducedThreeHomLeibniz_bracket,
      inducedThreeHomLeibniz_twist, T.map_twist, ← T.bracket_map,
      ThreeHomLieAlgebra.br_sub_right]
    have hHFJ := A.homFilippovJacobi_br (T u) (T v) x (T s) (T t)
    have hTact : T (R.act (A.twist (T u)) (A.twist (T v)) (R.act x (T s) t)) =
        A.br (A.twist (T u)) (A.twist (T v)) (T (R.act x (T s) t)) := by
      rw [← T.map_twist u, ← T.map_twist v]
      exact (T.bracket_map (R.twist u) (R.twist v) (R.act x (T s) t)).symm
    have hTrho : T (R.act (A.br (T u) (T v) x) (A.twist (T s)) (R.twist t)) +
          T (R.act (A.twist x) (A.br (T u) (T v) (T s)) (R.twist t)) +
          T (R.act (A.twist x) (A.twist (T s)) (R.act (T u) (T v) t)) =
        A.br (A.twist (T u)) (A.twist (T v)) (T (R.act x (T s) t)) := by
      rw [← map_add, ← map_add, act_comm_sum_eq (T u) (T v) x (T s) t, hTact]
    calc
      (A.br (A.br (T u) (T v) x) (A.twist (T s)) (A.twist (T t)) -
          T (R.act (A.br (T u) (T v) x) (A.twist (T s)) (R.twist t))) +
        (A.br (A.twist x) (A.br (T u) (T v) (T s)) (A.twist (T t)) -
          T (R.act (A.twist x) (A.br (T u) (T v) (T s)) (R.twist t))) +
        (A.br (A.twist x) (A.twist (T s)) (A.br (T u) (T v) (T t)) -
          T (R.act (A.twist x) (A.twist (T s)) (R.act (T u) (T v) t)))
          = (A.br (A.br (T u) (T v) x) (A.twist (T s)) (A.twist (T t)) +
              A.br (A.twist x) (A.br (T u) (T v) (T s)) (A.twist (T t)) +
              A.br (A.twist x) (A.twist (T s)) (A.br (T u) (T v) (T t))) -
            (T (R.act (A.br (T u) (T v) x) (A.twist (T s)) (R.twist t)) +
              T (R.act (A.twist x) (A.br (T u) (T v) (T s)) (R.twist t)) +
              T (R.act (A.twist x) (A.twist (T s)) (R.act (T u) (T v) t))) := by abel
      _ = A.br (A.twist (T u)) (A.twist (T v)) (A.br x (T s) (T t)) -
          A.br (A.twist (T u)) (A.twist (T v)) (T (R.act x (T s) t)) := by
        rw [← hHFJ, hTrho]
  eq_3_4 := T.inducedRep_eq_3_4
  eq_3_5 := T.inducedRep_eq_3_5

@[simp]
lemma inducedRep_twist (T : EmbeddingTensor A R) : T.inducedRep.twist = A.twist := by rfl

lemma inducedRep_l_apply (T : EmbeddingTensor A R) (u v : V) (x : L) :
    T.inducedRep.l u v x = A.br (T.toLinearMap u) (T.toLinearMap v) x := by rfl

lemma inducedRep_m_apply (T : EmbeddingTensor A R) (u : V) (x : L) (v : V) :
    T.inducedRep.m u x v =
      A.br (T.toLinearMap u) x (T.toLinearMap v) -
        T.toLinearMap (R.act (T.toLinearMap u) x v) := by rfl

lemma inducedRep_r_apply (T : EmbeddingTensor A R) (x : L) (u v : V) :
    T.inducedRep.r x u v =
      A.br x (T.toLinearMap u) (T.toLinearMap v) -
        T.toLinearMap (R.act x (T.toLinearMap u) v) := by rfl

end EmbeddingTensor

/-! ### Cochains and coboundary operators of 3-Hom-Leibniz algebras -/

namespace ThreeHomLeibnizRep

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLeibnizAlgebra K L}

/-- The `K`-submodule `C¹_{3HLei}(L, V) = {f ∈ Hom_K(L, V) | β ∘ f = f ∘ α}` of `1`-cochains. -/
def Cochain1 (M : ThreeHomLeibnizRep A V) : Submodule K (L →ₗ[K] V) where
  carrier := {f | ∀ x : L, M.twist (f x) = f (A.twist x)}
  add_mem' {f g} hf hg x := by simp [hf x, hg x]
  zero_mem' x := by simp
  smul_mem' c {f} hf x := by simp [hf x]

lemma mem_cochain1_iff (M : ThreeHomLeibnizRep A V) (f : L →ₗ[K] V) :
    f ∈ M.Cochain1 ↔ ∀ x : L, M.twist (f x) = f (A.twist x) := by rfl

/-- The `K`-submodule `C²_{3HLei}(L, V)` of `2`-cochains `f : L →ₗ L →ₗ L →ₗ V` satisfying
`β(f(x, y, z)) = f(α(x), α(y), α(z))`. -/
def Cochain2 (M : ThreeHomLeibnizRep A V) : Submodule K (L →ₗ[K] L →ₗ[K] L →ₗ[K] V) where
  carrier := {f | ∀ x y z : L, M.twist (f x y z) = f (A.twist x) (A.twist y) (A.twist z)}
  add_mem' {f g} hf hg x y z := by simp [hf x y z, hg x y z]
  zero_mem' x y z := by simp
  smul_mem' c {f} hf x y z := by simp [hf x y z]

lemma mem_cochain2_iff (M : ThreeHomLeibnizRep A V) (f : L →ₗ[K] L →ₗ[K] L →ₗ[K] V) :
    f ∈ M.Cochain2 ↔ ∀ x y z : L, M.twist (f x y z) = f (A.twist x) (A.twist y) (A.twist z) := by
  rfl

/-- For a `1`-cochain `f`, the underlying trilinear map of `δ f`:
`(δ f)(u, v, w) = -f([u, v, w]_L) + l(u, v, f(w)) + m(u, f(v), w) + r(f(u), v, w)`. -/
def coboundary1Raw (M : ThreeHomLeibnizRep A V) (f : L →ₗ[K] V) :
    L →ₗ[K] L →ₗ[K] L →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            -f (A.bracket u v w) + M.l u v (f w) + M.m u (f v) w + M.r (f u) v w
          map_add' := fun w₁ w₂ ↦ by simp only [map_add, neg_add]; abel
          map_smul' := fun c w ↦ by
            simp only [map_smul, RingHom.id_apply, smul_add, smul_neg] }
      map_add' := fun v₁ v₂ ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]
        abel
      map_smul' := fun c v ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, smul_add, smul_neg] }
  map_add' u₁ u₂ := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]
    abel
  map_smul' c u := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      smul_add, smul_neg]

@[simp]
lemma coboundary1Raw_apply (M : ThreeHomLeibnizRep A V) (f : L →ₗ[K] V) (u v w : L) :
    M.coboundary1Raw f u v w =
      -f (A.bracket u v w) + M.l u v (f w) + M.m u (f v) w + M.r (f u) v w := by rfl

lemma coboundary1Raw_mem_cochain2 (M : ThreeHomLeibnizRep A V) {f : L →ₗ[K] V}
    (hf : f ∈ M.Cochain1) : M.coboundary1Raw f ∈ M.Cochain2 := by
  intro u v w
  have hf' : ∀ x : L, M.twist (f x) = f (A.twist x) := hf
  simp only [coboundary1Raw_apply, map_add, map_neg, ← M.l_twist, ← M.m_twist, ← M.r_twist, hf',
    A.map_bracket]

/-- The degree-`1` coboundary operator `δ : C¹_{3HLei}(L, V) →ₗ[K] C²_{3HLei}(L, V)`. -/
def coboundary1 (M : ThreeHomLeibnizRep A V) : M.Cochain1 →ₗ[K] M.Cochain2 where
  toFun f := ⟨M.coboundary1Raw f.1, M.coboundary1Raw_mem_cochain2 f.2⟩
  map_add' f g := by
    ext u v w
    simp only [Submodule.coe_add, LinearMap.add_apply, coboundary1Raw_apply, map_add, neg_add]
    abel
  map_smul' c f := by
    ext u v w
    simp only [SetLike.val_smul, LinearMap.smul_apply, RingHom.id_apply, coboundary1Raw_apply,
      map_smul, smul_add, smul_neg]

@[simp]
lemma coboundary1_apply (M : ThreeHomLeibnizRep A V) (f : M.Cochain1) (u v w : L) :
    (M.coboundary1 f).1 u v w =
      -f.1 (A.bracket u v w) + M.l u v (f.1 w) + M.m u (f.1 v) w + M.r (f.1 u) v w := by rfl

/-- General `(n + 1)`-cochains `C^{n+1}_{3HLei}(L, V)` (`n + 1 ≥ 1`), modeled as multilinear maps
on `n` fundamental pairs `⋀[K]^2 L` plus one `L`-argument commuting with `(α̃^{⊗ n} ⊗ α)` and
`β`. -/
noncomputable def CochainN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    Submodule K (MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 L) (L →ₗ[K] V)) where
  carrier :=
    {f | ∀ (X : Fin n → ⋀[K]^2 L) (z : L),
      M.twist (f X z) = f (fun i ↦ exteriorPower.map 2 A.twist (X i)) (A.twist z)}
  add_mem' {f g} hf hg X z := by simp [hf X z, hg X z]
  zero_mem' X z := by simp
  smul_mem' c {f} hf X z := by simp [hf X z]

lemma mem_cochainN_iff (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ ⋀[K]^2 L) (L →ₗ[K] V)) :
    f ∈ M.CochainN n ↔
      ∀ (X : Fin n → ⋀[K]^2 L) (z : L),
        M.twist (f X z) = f (fun i ↦ exteriorPower.map 2 A.twist (X i)) (A.twist z) := by rfl

/-- Evaluation of the general `(n + 1)`-coboundary operator `δ f` on `(n + 1)` pure fundamental
pairs `X₀ = (x₀, y₀), …, Xₙ = (xₙ, yₙ)` and `z ∈ L`. -/
noncomputable def coboundaryNOnPairs (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : M.CochainN n) (X : Fin (n + 1) → L × L) (z : L) : V :=
  let w (i : Fin (n + 1)) : ⋀[K]^2 L := ThreeHomLieAlgebra.wedge2 (K := K) (X i).1 (X i).2
  let αw (i : Fin (n + 1)) : ⋀[K]^2 L :=
    ThreeHomLieAlgebra.wedge2 (K := K) (A.twist (X i).1) (A.twist (X i).2)
  let brWedge (j k : Fin (n + 1)) : ⋀[K]^2 L :=
    ThreeHomLieAlgebra.wedge2 (K := K) (A.twist (X k).1)
        (A.bracket (X j).1 (X j).2 (X k).2) +
      ThreeHomLieAlgebra.wedge2 (K := K) (A.bracket (X j).1 (X j).2 (X k).1)
        (A.twist (X k).2)
  let term1 : V :=
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      if j < k then
        ((-1 : ℤ) ^ (j.1 + 1)) •
          f.1 (Fin.removeNth j (Function.update αw k (brWedge j k))) (A.twist z)
      else 0
  let term2 : V :=
    ∑ j : Fin (n + 1),
      ((-1 : ℤ) ^ (j.1 + 1)) •
        f.1 (Fin.removeNth j αw) (A.bracket (X j).1 (X j).2 z)
  let term3 : V :=
    ∑ j : Fin (n + 1),
      ((-1 : ℤ) ^ (j.1 + 2)) •
        M.l ((A.twist ^ n) (X j).1) ((A.twist ^ n) (X j).2)
          (f.1 (Fin.removeNth j w) z)
  let last : Fin (n + 1) := Fin.last n
  let initW : Fin n → ⋀[K]^2 L := fun i ↦ w i.castSucc
  let term4 : V :=
    ((-1 : ℤ) ^ (n + 2)) •
      (M.m ((A.twist ^ n) (X last).1) (f.1 initW (X last).2) ((A.twist ^ n) z) +
       M.r (f.1 initW (X last).1) ((A.twist ^ n) (X last).2) ((A.twist ^ n) z))
  term1 + term2 + term3 + term4

lemma coboundaryNOnPairs_eq (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : M.CochainN n) (X : Fin (n + 1) → L × L) (z : L) :
    M.coboundaryNOnPairs n f X z =
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if j < k then
          ((-1 : ℤ) ^ (j.1 + 1)) •
            f.1 (Fin.removeNth j (Function.update
                (fun i ↦ ThreeHomLieAlgebra.wedge2 (K := K) (A.twist (X i).1) (A.twist (X i).2))
                k (ThreeHomLieAlgebra.wedge2 (K := K) (A.twist (X k).1)
                    (A.bracket (X j).1 (X j).2 (X k).2) +
                  ThreeHomLieAlgebra.wedge2 (K := K) (A.bracket (X j).1 (X j).2 (X k).1)
                    (A.twist (X k).2)))) (A.twist z)
        else 0) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 1)) •
          f.1 (Fin.removeNth j
              (fun i ↦ ThreeHomLieAlgebra.wedge2 (K := K) (A.twist (X i).1) (A.twist (X i).2)))
            (A.bracket (X j).1 (X j).2 z)) +
      (∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.1 + 2)) •
          M.l ((A.twist ^ n) (X j).1) ((A.twist ^ n) (X j).2)
            (f.1 (Fin.removeNth j
              (fun i ↦ ThreeHomLieAlgebra.wedge2 (K := K) (X i).1 (X i).2)) z)) +
      ((-1 : ℤ) ^ (n + 2)) •
        (M.m ((A.twist ^ n) (X (Fin.last n)).1)
            (f.1 (fun i : Fin n ↦ ThreeHomLieAlgebra.wedge2 (K := K)
              (X i.castSucc).1 (X i.castSucc).2) (X (Fin.last n)).2) ((A.twist ^ n) z) +
         M.r (f.1 (fun i : Fin n ↦ ThreeHomLieAlgebra.wedge2 (K := K)
              (X i.castSucc).1 (X i.castSucc).2) (X (Fin.last n)).1)
            ((A.twist ^ n) (X (Fin.last n)).2) ((A.twist ^ n) z)) := by rfl

/-- At `n = 0` (degree `1`), `coboundaryNOnPairs` recovers the degree-`1` coboundary formula
`-f([x, y, z]_L) + l(x, y, f(z)) + m(x, f(y), z) + r(f(x), y, z)`. -/
lemma coboundaryNOnPairs_zero (M : ThreeHomLeibnizRep A V)
    (f : M.CochainN 0) (X : Fin 1 → L × L) (z : L) :
    M.coboundaryNOnPairs 0 f X z =
      -f.1 Fin.elim0 (A.bracket (X 0).1 (X 0).2 z) +
        M.l (X 0).1 (X 0).2 (f.1 Fin.elim0 z) +
        M.m (X 0).1 (f.1 Fin.elim0 (X 0).2) z +
        M.r (f.1 Fin.elim0 (X 0).1) (X 0).2 z := by
  have hempty : ∀ g : Fin 0 → ⋀[K]^2 L, g = Fin.elim0 := by
    intro g; ext i; exact Fin.elim0 i
  simp only [coboundaryNOnPairs, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Int.reduceNeg, Fin.val_eq_zero, zero_add, pow_one, hempty, neg_smul, one_smul,
    Finset.sum_singleton, not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Finset.sum_neg_distrib,
    even_two, Even.neg_pow, one_pow, pow_zero, one_apply_eq_self, Fin.last_zero, smul_add]
  abel

end ThreeHomLeibnizRep

/-! ### Degree-0 cochains `C⁰_T(V, L)` and operator `℘(a, b)` -/

namespace EmbeddingTensor

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}

/-- The `α`-fixed submodule `{x ∈ L | α(x) = x}` of a 3-Hom-Lie algebra `A`. -/
def fixedSubmodule (A : ThreeHomLieAlgebra K L) : Submodule K L where
  carrier := {x | A.twist x = x}
  add_mem' {x y} hx hy := by
    change A.twist (x + y) = x + y
    rw [map_add, hx, hy]
  zero_mem' := map_zero A.twist
  smul_mem' c {x} hx := by
    change A.twist (c • x) = c • x
    rw [map_smul, hx]

lemma mem_fixedSubmodule_iff (A : ThreeHomLieAlgebra K L) (x : L) :
    x ∈ fixedSubmodule A ↔ A.twist x = x := by rfl

/-- The `0`-cochain space `C⁰_T(V, L) := ⋀[K]^2 L^α` of exterior bivectors of `α`-fixed elements
of `L`. -/
abbrev Cochain0 (A : ThreeHomLieAlgebra K L) := ⋀[K]^2 (fixedSubmodule A)

/-- The `1`-cochain space `C¹_T(V, L) := C¹_{3HLei}(V, L)` of an embedding tensor `T`. -/
abbrev Cochain1 (T : EmbeddingTensor A R) := T.inducedRep.Cochain1

/-- The `2`-cochain space `C²_T(V, L) := C²_{3HLei}(V, L)` of an embedding tensor `T`. -/
abbrev Cochain2 (T : EmbeddingTensor A R) := T.inducedRep.Cochain2

/-- The coboundary operator `δ_T : C¹_T(V, L) →ₗ[K] C²_T(V, L)`. -/
def coboundary1 (T : EmbeddingTensor A R) : T.Cochain1 →ₗ[K] T.Cochain2 :=
  T.inducedRep.coboundary1

@[simp]
lemma coboundary1_apply (T : EmbeddingTensor A R) (f : T.Cochain1) (u v w : V) :
    (T.coboundary1 f).1 u v w =
      -f.1 (R.act (T u) (T v) w) + A.br (T u) (T v) (f.1 w) +
      (A.br (T u) (f.1 v) (T w) - T (R.act (T u) (f.1 v) w)) +
      (A.br (f.1 u) (T v) (T w) - T (R.act (f.1 u) (T v) w)) := by rfl

/-- The linear map `℘(a, b) : V →ₗ[K] L` defined for any `a, b ∈ L` (when `R` is regular) by
`℘(a, b)(v) = T(ρ(a, b)(β⁻¹(v))) - [a, b, T(β⁻¹(v))]`. -/
noncomputable def wp (T : EmbeddingTensor A R) (hR : R.IsRegular) (a b : L) : V →ₗ[K] L where
  toFun v :=
    T (R.act a b ((R.twistEquiv hR).symm v)) - A.br a b (T ((R.twistEquiv hR).symm v))
  map_add' v₁ v₂ := by
    simp only [map_add, ThreeHomLieAlgebra.br_add_right]; abel
  map_smul' c v := by
    simp only [map_smul, ThreeHomLieAlgebra.br_smul_right, RingHom.id_apply, smul_sub]

@[simp]
lemma wp_apply (T : EmbeddingTensor A R) (hR : R.IsRegular) (a b : L) (v : V) :
    T.wp hR a b v =
      T (R.act a b ((R.twistEquiv hR).symm v)) - A.br a b (T ((R.twistEquiv hR).symm v)) := by rfl

lemma wp_mem_cochain1 (T : EmbeddingTensor A R) (hR : R.IsRegular)
    {a b : L} (ha : A.twist a = a) (hb : A.twist b = b) :
    T.wp hR a b ∈ T.Cochain1 := by
  intro v
  simp only [inducedRep_twist, inducedThreeHomLeibniz_twist, wp_apply, map_sub,
    ThreeHomLieAlgebra.twist_br, ThreeHomLieRep.twistEquiv_symm_twist, ha, hb, ← T.map_twist]
  have hact := R.act_twist_apply a b ((R.twistEquiv hR).symm v)
  rw [ha, hb, ThreeHomLieRep.twist_twistEquiv_symm] at hact
  rw [← hact, ThreeHomLieRep.twist_twistEquiv_symm]

/-- The degree-`0` coboundary operator `δ_T : C⁰_T(V, L) →ₗ[K] C¹_T(V, L)` induced by
`a ∧ b ↦ ℘(a, b)` on `⋀[K]^2 L^α`. -/
noncomputable def coboundary0 (T : EmbeddingTensor A R) (hR : R.IsRegular) :
    Cochain0 A →ₗ[K] T.Cochain1 :=
  exteriorPower.alternatingMapLinearEquiv <|
    mkAlt2
      { toFun := fun a ↦
          { toFun := fun b ↦ ⟨T.wp hR a.1 b.1, T.wp_mem_cochain1 hR a.2 b.2⟩
            map_add' := fun b₁ b₂ ↦ by
              ext v
              simp only [Submodule.coe_add, LinearMap.add_apply, wp_apply,
                ThreeHomLieRep.act_add_right, ThreeHomLieAlgebra.br_add_mid, map_add]
              abel
            map_smul' := fun c b ↦ by
              ext v
              simp only [SetLike.val_smul, LinearMap.smul_apply, RingHom.id_apply, wp_apply,
                ThreeHomLieRep.act_smul_right, ThreeHomLieAlgebra.br_smul_mid, map_smul, smul_sub] }
        map_add' := fun a₁ a₂ ↦ by
          ext b v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
            wp_apply, ThreeHomLieRep.act_add_left, ThreeHomLieAlgebra.br_add_left, map_add]
          abel
        map_smul' := fun c a ↦ by
          ext b v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            SetLike.val_smul, wp_apply, ThreeHomLieRep.act_smul_left,
            ThreeHomLieAlgebra.br_smul_left, map_smul, smul_sub] }
      (fun a ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, LinearMap.zero_apply,
          wp_apply, ThreeHomLieRep.act_self, ThreeHomLieAlgebra.br_self_12, map_zero, sub_zero])

@[simp]
lemma coboundary0_wedge2 (T : EmbeddingTensor A R) (hR : R.IsRegular)
    (a b : fixedSubmodule A) (v : V) :
    (T.coboundary0 hR (ThreeHomLieAlgebra.wedge2 (K := K) a b)).1 v = T.wp hR a.1 b.1 v := by
  simp only [coboundary0, ThreeHomLieAlgebra.wedge2_def,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, mkAlt2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, LinearMap.coe_mk, AddHom.coe_mk]

/-- For an embedding tensor `T` on a regular 3-Hom-Lie algebra `(L, [·, ·, ·], α)` with respect to
a regular representation `(V; ρ, β)`, and any `a, b ∈ L` with `α(a) = a` and `α(b) = b`, we have
`δ_T(℘(a, b)) = 0`. -/
theorem coboundary1_wp_eq_zero (T : EmbeddingTensor A R) (hA : A.IsRegular) (hR : R.IsRegular)
    {a b : L} (ha : A.twist a = a) (hb : A.twist b = b) :
    T.coboundary1 ⟨T.wp hR a b, T.wp_mem_cochain1 hR ha hb⟩ = 0 := by
  ext u v w
  simp only [coboundary1_apply, wp_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  set αi := (A.twistEquiv hA).symm
  set βi := (R.twistEquiv hR).symm
  have hβi_act : βi (R.act (T u) (T v) w) = R.act (αi (T u)) (αi (T v)) (βi w) :=
    R.twistEquiv_symm_act hA hR (T u) (T v) w
  have hTβi : ∀ x : V, T (βi x) = αi (T x) := fun x ↦ T.twistEquiv_symm_map hA hR x
  have hTact_inv :
      T (R.act (αi (T u)) (αi (T v)) (βi w)) = A.br (T (βi u)) (T (βi v)) (T (βi w)) := by
    rw [← hTβi u, ← hTβi v]
    exact (T.bracket_map (βi u) (βi v) (βi w)).symm
  simp only [ThreeHomLieAlgebra.br_sub_left, ThreeHomLieAlgebra.br_sub_mid,
    ThreeHomLieAlgebra.br_sub_right, ThreeHomLieRep.act_sub_left, ThreeHomLieRep.act_sub_right,
    LinearMap.sub_apply, map_sub, neg_sub]
  have hbr_w : A.br (T u) (T v) (T (R.act a b (βi w))) =
      T (R.act (T u) (T v) (R.act a b (βi w))) := T.bracket_map u v (R.act a b (βi w))
  have hbr_v : A.br (T u) (T (R.act a b (βi v))) (T w) =
      T (R.act (T u) (T (R.act a b (βi v))) w) := T.bracket_map u (R.act a b (βi v)) w
  have hbr_u : A.br (T (R.act a b (βi u))) (T v) (T w) =
      T (R.act (T (R.act a b (βi u))) (T v) w) := T.bracket_map (R.act a b (βi u)) v w
  rw [hβi_act, hTact_inv, hbr_w, hbr_v, hbr_u]
  have hHFJ := A.homFilippovJacobi_br a b (T (βi u)) (T (βi v)) (T (βi w))
  have hTu : A.twist (T (βi u)) = T u := by rw [← T.map_twist, ThreeHomLieRep.twist_twistEquiv_symm]
  have hTv : A.twist (T (βi v)) = T v := by rw [← T.map_twist, ThreeHomLieRep.twist_twistEquiv_symm]
  have hTw : A.twist (T (βi w)) = T w := by rw [← T.map_twist, ThreeHomLieRep.twist_twistEquiv_symm]
  rw [ha, hb, hTu, hTv, hTw] at hHFJ
  have h23 := R.act_comm_apply a b (αi (T u)) (αi (T v)) (βi w)
  have hαu : A.twist (αi (T u)) = T u := A.twist_twistEquiv_symm hA (T u)
  have hαv : A.twist (αi (T v)) = T v := A.twist_twistEquiv_symm hA (T v)
  have hβw : R.twist (βi w) = w := R.twist_twistEquiv_symm hR w
  rw [ha, hb, hαu, hαv, hβw, ← hTβi u, ← hTβi v] at h23
  have hswap : R.act (T u) (A.br a b (T (βi v))) w = -R.act (A.br a b (T (βi v))) (T u) w := by
    rw [R.act_swap (A.br a b (T (βi v))) (T u)]; rfl
  have hrho_zero :
      -R.act a b (R.act (αi (T u)) (αi (T v)) (βi w)) +
        R.act (T u) (T v) (R.act a b (βi w)) +
        R.act (T u) (A.br a b (T (βi v))) w +
        R.act (A.br a b (T (βi u))) (T v) w = 0 := by
    rw [hswap]
    have h23' : R.act a b (R.act (T (βi u)) (T (βi v)) (βi w)) -
          R.act (T u) (T v) (R.act a b (βi w)) =
        R.act (A.br a b (T (βi u))) (T v) w - R.act (A.br a b (T (βi v))) (T u) w := h23
    rw [← hTβi u, ← hTβi v]
    have hsub := sub_eq_zero.mpr h23'
    calc
      -R.act a b (R.act (T (βi u)) (T (βi v)) (βi w)) +
          R.act (T u) (T v) (R.act a b (βi w)) +
          -R.act (A.br a b (T (βi v))) (T u) w +
          R.act (A.br a b (T (βi u))) (T v) w
          = -(R.act a b (R.act (T (βi u)) (T (βi v)) (βi w)) -
              R.act (T u) (T v) (R.act a b (βi w)) -
              (R.act (A.br a b (T (βi u))) (T v) w -
                R.act (A.br a b (T (βi v))) (T u) w)) := by abel
      _ = 0 := by rw [hsub, neg_zero]
  have hTrho_zero :
      -T (R.act a b (R.act (αi (T u)) (αi (T v)) (βi w))) +
        T (R.act (T u) (T v) (R.act a b (βi w))) +
        T (R.act (T u) (A.br a b (T (βi v))) w) +
        T (R.act (A.br a b (T (βi u))) (T v) w) = 0 := by
    rw [← map_neg, ← map_add, ← map_add, ← map_add, hrho_zero, map_zero]
  have hHFJ_zero :
      A.br a b (A.br (T (βi u)) (T (βi v)) (T (βi w))) -
        A.br (T u) (T v) (A.br a b (T (βi w))) -
        A.br (T u) (A.br a b (T (βi v))) (T w) -
        A.br (A.br a b (T (βi u))) (T v) (T w) = 0 := by
    rw [hHFJ]; abel
  calc
    A.br a b (A.br (T (βi u)) (T (βi v)) (T (βi w))) -
        T (R.act a b (R.act (αi (T u)) (αi (T v)) (βi w))) +
      (T (R.act (T u) (T v) (R.act a b (βi w))) - A.br (T u) (T v) (A.br a b (T (βi w)))) +
      (T (R.act (T u) (T (R.act a b (βi v))) w) - A.br (T u) (A.br a b (T (βi v))) (T w) -
        (T (R.act (T u) (T (R.act a b (βi v))) w) - T (R.act (T u) (A.br a b (T (βi v))) w))) +
      (T (R.act (T (R.act a b (βi u))) (T v) w) - A.br (A.br a b (T (βi u))) (T v) (T w) -
        (T (R.act (T (R.act a b (βi u))) (T v) w) - T (R.act (A.br a b (T (βi u))) (T v) w)))
        = (A.br a b (A.br (T (βi u)) (T (βi v)) (T (βi w))) -
            A.br (T u) (T v) (A.br a b (T (βi w))) -
            A.br (T u) (A.br a b (T (βi v))) (T w) -
            A.br (A.br a b (T (βi u))) (T v) (T w)) +
          (-T (R.act a b (R.act (αi (T u)) (αi (T v)) (βi w))) +
            T (R.act (T u) (T v) (R.act a b (βi w))) +
            T (R.act (T u) (A.br a b (T (βi v))) w) +
            T (R.act (A.br a b (T (βi u))) (T v) w)) := by abel
    _ = 0 := by rw [hHFJ_zero, hTrho_zero, add_zero]

/-- For an embedding tensor `T` on a regular 3-Hom-Lie algebra with respect to a regular
representation, the composition `C⁰_T(V, L) → C¹_T(V, L) → C²_T(V, L)` is the zero map. -/
theorem coboundary1_comp_coboundary0 (T : EmbeddingTensor A R) (hA : A.IsRegular)
    (hR : R.IsRegular) :
    T.coboundary1.comp (T.coboundary0 hR) = 0 := by
  apply LinearMap.ext
  intro X
  change T.coboundary1 (T.coboundary0 hR X) = 0
  refine ThreeHomLieAlgebra.wedge2_induction (K := K) (L := fixedSubmodule A)
    (P := fun X ↦ T.coboundary1 (T.coboundary0 hR X) = 0)
    (by simp) ?_ (fun u v hu hv ↦ by simp [hu, hv]) (fun c u hu ↦ by simp [hu]) X
  intro a b
  have h : T.coboundary0 hR (ThreeHomLieAlgebra.wedge2 (K := K) a b) =
      ⟨T.wp hR a.1 b.1, T.wp_mem_cochain1 hR a.2 b.2⟩ := by
    ext v; exact T.coboundary0_wedge2 hR a b v
  rw [h]
  exact T.coboundary1_wp_eq_zero hA hR a.2 b.2

/-! ### Cocycles, coboundaries, and first cohomology group `H¹_T(V, L)` -/

/-- The `K`-submodule `Z¹_T(V, L) = ker(δ_T : C¹_T → C²_T)` of `1`-cocycles of `T`. -/
def Cocycles1 (T : EmbeddingTensor A R) : Submodule K T.Cochain1 :=
  LinearMap.ker T.coboundary1

lemma mem_cocycles1_iff (T : EmbeddingTensor A R) (f : T.Cochain1) :
    f ∈ T.Cocycles1 ↔ T.coboundary1 f = 0 := by rfl

/-- The `K`-submodule `B¹_T(V, L) = im(δ_T : C⁰_T → C¹_T)` of `1`-coboundaries of `T`. -/
noncomputable def Coboundaries1 (T : EmbeddingTensor A R) (hR : R.IsRegular) :
    Submodule K T.Cochain1 :=
  LinearMap.range (T.coboundary0 hR)

lemma coboundaries1_le_cocycles1 (T : EmbeddingTensor A R) (hA : A.IsRegular) (hR : R.IsRegular) :
    T.Coboundaries1 hR ≤ T.Cocycles1 := by
  rintro f ⟨X, rfl⟩
  exact LinearMap.congr_fun (T.coboundary1_comp_coboundary0 hA hR) X

/-- `B¹_T(V, L)` viewed as a `K`-submodule of `Z¹_T(V, L)` (when `R` is regular). -/
noncomputable def coboundaries1InCocycles1 (T : EmbeddingTensor A R) (hR : R.IsRegular) :
    Submodule K T.Cocycles1 :=
  (T.Coboundaries1 hR).comap T.Cocycles1.subtype

lemma mem_coboundaries1InCocycles1_iff (T : EmbeddingTensor A R) (hR : R.IsRegular)
    (f : T.Cocycles1) :
    f ∈ T.coboundaries1InCocycles1 hR ↔ f.1 ∈ T.Coboundaries1 hR := by rfl

/-- The first cohomology group `H¹_T(V, L) = Z¹_T(V, L) / B¹_T(V, L)` of an embedding tensor `T`
on a regular 3-Hom-Lie algebra with respect to a regular representation. -/
abbrev Cohomology1 (T : EmbeddingTensor A R) (hR : R.IsRegular) :=
  T.Cocycles1 ⧸ T.coboundaries1InCocycles1 hR

/-- The cohomology class `[f] ∈ H¹_T(V, L)` of a `1`-cocycle `f ∈ Z¹_T(V, L)`. -/
noncomputable def cohomologyClass1 (T : EmbeddingTensor A R) (hR : R.IsRegular)
    (f : T.Cocycles1) : T.Cohomology1 hR :=
  Submodule.Quotient.mk f

lemma cohomologyClass1_eq_iff (T : EmbeddingTensor A R) (hR : R.IsRegular)
    (f₁ f₂ : T.Cocycles1) :
    T.cohomologyClass1 hR f₁ = T.cohomologyClass1 hR f₂ ↔
      f₁.1 - f₂.1 ∈ T.Coboundaries1 hR := by
  change (Submodule.Quotient.mk f₁ : T.Cohomology1 hR) = Submodule.Quotient.mk f₂ ↔ _
  rw [Submodule.Quotient.eq]
  rfl

lemma wp_mem_coboundaries1 (T : EmbeddingTensor A R) (hR : R.IsRegular)
    {a b : L} (ha : A.twist a = a) (hb : A.twist b = b) :
    (⟨T.wp hR a b, T.wp_mem_cochain1 hR ha hb⟩ : T.Cochain1) ∈ T.Coboundaries1 hR := by
  refine ⟨ThreeHomLieAlgebra.wedge2 (K := K) ⟨a, ha⟩ ⟨b, hb⟩, ?_⟩
  ext v
  exact T.coboundary0_wedge2 hR ⟨a, ha⟩ ⟨b, hb⟩ v

end EmbeddingTensor

end Papers.arxiv_2307_00961
