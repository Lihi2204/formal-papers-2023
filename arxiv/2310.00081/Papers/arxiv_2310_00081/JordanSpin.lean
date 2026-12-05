module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Tactic.Positivity
import Papers.arxiv_2310_00081.PolyhedralCones

/-!
# Jordan Spin Algebra, Lorentz Cone, and Spectraplex Projection

This module formalizes the Jordan spin algebra `ℝ^m × ℝ`, the Lorentz / second-order cone, and its
closed-form spectraplex projection from Section 3 of Welington de Oliveira, Valentina Sessa, and
David Sossa, *"Computing critical angles between two convex cones"* (`arXiv:2310.00081v1`), in Lean
with standard Lean axioms:

1. **Jordan spin algebra (`JordanSpin m`)**: `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` equipped
   with `(ξ, t) ∘ (η, s) = (s • ξ + t • η, ⟪ξ, η⟫ + t * s)` and `CommJordan.EuclideanJordanAlgebra`.
2. **Lorentz and second-order cones (`lorentzCone m`, `ProperCone.secondOrderCone`)**: salience,
   nontriviality, symmetric-cone characterization `‖x.vec‖ ≤ x.scalar`, and canonical LISC
   representations (Examples 1(b) and 2(b)).
3. **Rank-`2`, `(1 / 2)`-scalarizability, and closed-form projection (`m > 0`)**: primitive
   idempotent characterization, `jordanRank = 2`, `jordanTrace x = 2 * x.scalar`, `(1/2)`-
   scalarizability, and closed-form projection `projSpectraplexSpin b = (b.vec / max 1 ‖b.vec‖, 1)`
   together with its `(1/2)`-scaled simplex spectral reduction (Example 3(b)).

## Main declarations

- `Papers.arxiv_2310_00081.JordanSpin`,
  `Papers.arxiv_2310_00081.JordanSpin.instEuclideanJordanAlgebra`,
  `Papers.arxiv_2310_00081.JordanSpin.toLpLinearIsometryEquiv`,
  `Papers.arxiv_2310_00081.JordanSpin.toSecondOrderEquiv`.
- `Papers.arxiv_2310_00081.lorentzCone`,
  `Papers.arxiv_2310_00081.mem_symmetricCone_jordanSpin_iff`,
  `Papers.arxiv_2310_00081.isLiscRep_lorentzCone`,
  `Papers.arxiv_2310_00081.isLiscRep_secondOrderCone`.
- `Papers.arxiv_2310_00081.isPrimitiveIdempotent_jordanSpin_iff`,
  `Papers.arxiv_2310_00081.jordanRank_jordanSpin`,
  `Papers.arxiv_2310_00081.jordanTrace_jordanSpin`,
  `Papers.arxiv_2310_00081.isScalarizable_half_jordanSpin`,
  `Papers.arxiv_2310_00081.projSpectraplexSpin`,
  `Papers.arxiv_2310_00081.eq_projSpectraplexSpin_iff`,
  `Papers.arxiv_2310_00081.orderedEigvals_and_proj_jordanSpin`.

## Source correspondence

`main.tex`, Section 3:
- Example 1(b): `JordanSpin`, `mem_symmetricCone_jordanSpin_iff`,
  `jordanRank_jordanSpin`, `isScalarizable_half_jordanSpin`.
- Example 3(b) (, `\eqref{solspin}`): `projSpectraplexSpin`,
  `isMinOn_projSpectraplexSpin`, `eq_projSpectraplexSpin_iff`, `orderedEigvals_and_proj_jordanSpin`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2310_00081

/-! ### 1. The Jordan Spin Algebra `JordanSpin m` -/

/-- The Jordan spin algebra `ℝ^m × ℝ` with inner product `⟪(ξ, t), (η, s)⟫ = ⟪ξ, η⟫ + t * s`
and Jordan product `(ξ, t) ∘ (η, s) = (s • ξ + t • η, ⟪ξ, η⟫ + t * s)`. -/
@[ext]
structure JordanSpin (m : ℕ) where
  /-- Underlying element of `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`. -/
  toLp : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)

namespace JordanSpin

section BasicOps
variable {m : ℕ}

/-- Spatial component `ξ ∈ ℝ^m` of `(ξ, t) : JordanSpin m`. -/
def vec (x : JordanSpin m) : EuclideanSpace ℝ (Fin m) := x.toLp.fst

/-- Scalar component `t ∈ ℝ` of `(ξ, t) : JordanSpin m`. -/
def scalar (x : JordanSpin m) : ℝ := x.toLp.snd

/-- Constructor `mkVecScalar ξ t` building `(ξ, t) : JordanSpin m`. -/
def mkVecScalar (ξ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : JordanSpin m :=
  ⟨WithLp.toLp 2 (ξ, t)⟩

/-- Definitional unfolding of `JordanSpin.vec`. -/
theorem vec_def (x : JordanSpin m) : x.vec = x.toLp.fst := rfl

/-- Definitional unfolding of `JordanSpin.scalar`. -/
theorem scalar_def (x : JordanSpin m) : x.scalar = x.toLp.snd := rfl

/-- Definitional unfolding of `JordanSpin.mkVecScalar`. -/
theorem mkVecScalar_def (ξ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    mkVecScalar ξ t = ⟨WithLp.toLp 2 (ξ, t)⟩ := rfl

/-- Extensionality for `JordanSpin m` in terms of `vec` and `scalar`. -/
@[ext]
theorem ext_vec_scalar {x y : JordanSpin m}
    (hvec : x.vec = y.vec) (hscalar : x.scalar = y.scalar) : x = y :=
  JordanSpin.ext ((WithLp.equiv 2 _).injective (Prod.ext hvec hscalar))

private lemma vec_mk (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    (⟨z⟩ : JordanSpin m).vec = z.fst := rfl

private lemma scalar_mk (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    (⟨z⟩ : JordanSpin m).scalar = z.snd := rfl

/-- Canonical `CommJordan.EuclideanJordanAlgebra` structure on `JordanSpin m`. -/
noncomputable instance instEuclideanJordanAlgebra :
    CommJordan.EuclideanJordanAlgebra (JordanSpin m) where
  zero := ⟨0⟩
  one := mkVecScalar 0 1
  add x y := ⟨x.toLp + y.toLp⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul n x := ⟨n • x.toLp⟩
  smul r x := ⟨r • x.toLp⟩
  natCast k := mkVecScalar 0 (k : ℝ)
  intCast k := mkVecScalar 0 (k : ℝ)
  mul x y := mkVecScalar (y.scalar • x.vec + x.scalar • y.vec)
    (⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar)
  dist x y := dist x.toLp y.toLp
  norm x := ‖x.toLp‖
  inner x y := ⟪x.toLp, y.toLp⟫_ℝ
  add_assoc x y z := JordanSpin.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := JordanSpin.ext (zero_add x.toLp)
  add_zero x := JordanSpin.ext (add_zero x.toLp)
  nsmul_zero x := JordanSpin.ext (zero_nsmul x.toLp)
  nsmul_succ n x := JordanSpin.ext (succ_nsmul x.toLp n)
  zsmul_zero' x := JordanSpin.ext (zero_zsmul x.toLp)
  zsmul_succ' n x := JordanSpin.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := JordanSpin.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := JordanSpin.ext (neg_add_cancel x.toLp)
  sub_eq_add_neg x y := JordanSpin.ext (sub_eq_add_neg x.toLp y.toLp)
  add_comm x y := JordanSpin.ext (add_comm x.toLp y.toLp)
  left_distrib x y z := ext_vec_scalar
    (by
      have hf : (y.toLp + z.toLp).fst = y.toLp.fst + z.toLp.fst :=
        congrArg Prod.fst (WithLp.ofLp_add 2 y.toLp z.toLp)
      have hs : (y.toLp + z.toLp).snd = y.toLp.snd + z.toLp.snd :=
        congrArg Prod.snd (WithLp.ofLp_add 2 y.toLp z.toLp)
      change (y.toLp + z.toLp).snd • x.vec + x.scalar • (y.toLp + z.toLp).fst =
        (y.scalar • x.vec + x.scalar • y.vec) + (z.scalar • x.vec + x.scalar • z.vec)
      rw [hf, hs]; simp only [vec, scalar, add_smul, smul_add]; abel)
    (by
      have hf : (y.toLp + z.toLp).fst = y.toLp.fst + z.toLp.fst :=
        congrArg Prod.fst (WithLp.ofLp_add 2 y.toLp z.toLp)
      have hs : (y.toLp + z.toLp).snd = y.toLp.snd + z.toLp.snd :=
        congrArg Prod.snd (WithLp.ofLp_add 2 y.toLp z.toLp)
      change ⟪x.vec, (y.toLp + z.toLp).fst⟫_ℝ + x.scalar * (y.toLp + z.toLp).snd =
        (⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar) + (⟪x.vec, z.vec⟫_ℝ + x.scalar * z.scalar)
      rw [hf, hs]; simp only [vec, scalar, inner_add_right]; ring)
  right_distrib x y z := ext_vec_scalar
    (by
      have hf : (x.toLp + y.toLp).fst = x.toLp.fst + y.toLp.fst :=
        congrArg Prod.fst (WithLp.ofLp_add 2 x.toLp y.toLp)
      have hs : (x.toLp + y.toLp).snd = x.toLp.snd + y.toLp.snd :=
        congrArg Prod.snd (WithLp.ofLp_add 2 x.toLp y.toLp)
      change z.scalar • (x.toLp + y.toLp).fst + (x.toLp + y.toLp).snd • z.vec =
        (z.scalar • x.vec + x.scalar • z.vec) + (z.scalar • y.vec + y.scalar • z.vec)
      rw [hf, hs]; simp only [vec, scalar, add_smul, smul_add]; abel)
    (by
      have hf : (x.toLp + y.toLp).fst = x.toLp.fst + y.toLp.fst :=
        congrArg Prod.fst (WithLp.ofLp_add 2 x.toLp y.toLp)
      have hs : (x.toLp + y.toLp).snd = x.toLp.snd + y.toLp.snd :=
        congrArg Prod.snd (WithLp.ofLp_add 2 x.toLp y.toLp)
      change ⟪(x.toLp + y.toLp).fst, z.vec⟫_ℝ + (x.toLp + y.toLp).snd * z.scalar =
        (⟪x.vec, z.vec⟫_ℝ + x.scalar * z.scalar) + (⟪y.vec, z.vec⟫_ℝ + y.scalar * z.scalar)
      rw [hf, hs]; simp only [vec, scalar, inner_add_left]; ring)
  zero_mul x := ext_vec_scalar
    (by
      change x.scalar • (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst +
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd • x.vec =
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst
      simp [vec])
    (by
      change ⟪(0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst, x.vec⟫_ℝ +
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd * x.scalar =
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd
      simp [vec, scalar])
  mul_zero x := ext_vec_scalar
    (by
      change (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd • x.vec +
        x.scalar • (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst =
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst
      simp [vec])
    (by
      change ⟪x.vec, (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst⟫_ℝ +
        x.scalar * (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd =
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd
      simp [vec, scalar])
  one_mul x := ext_vec_scalar
    (by
      change x.scalar • (0 : EuclideanSpace ℝ (Fin m)) + (1 : ℝ) • x.vec = x.vec
      simp [vec])
    (by
      change ⟪(0 : EuclideanSpace ℝ (Fin m)), x.vec⟫_ℝ + (1 : ℝ) * x.scalar = x.scalar
      simp [scalar])
  mul_one x := ext_vec_scalar
    (by
      change (1 : ℝ) • x.vec + x.scalar • (0 : EuclideanSpace ℝ (Fin m)) = x.vec
      simp [vec])
    (by
      change ⟪x.vec, (0 : EuclideanSpace ℝ (Fin m))⟫_ℝ + x.scalar * (1 : ℝ) = x.scalar
      simp [scalar])
  mul_comm x y := ext_vec_scalar
    (by
      change y.scalar • x.vec + x.scalar • y.vec = x.scalar • y.vec + y.scalar • x.vec
      rw [add_comm])
    (by
      change ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar = ⟪y.vec, x.vec⟫_ℝ + y.scalar * x.scalar
      rw [real_inner_comm, mul_comm x.scalar])
  natCast_zero := ext_vec_scalar
    (by
      change (0 : EuclideanSpace ℝ (Fin m)) = (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst
      simp)
    (by
      change ((0 : ℕ) : ℝ) = (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd
      simp)
  natCast_succ n := ext_vec_scalar
    (by
      have hf : ((mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)).toLp +
          (mkVecScalar 0 1).toLp).fst =
          (mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)).toLp.fst +
            (mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) 1).toLp.fst :=
        congrArg Prod.fst (WithLp.ofLp_add 2 _ _)
      change (0 : EuclideanSpace ℝ (Fin m)) =
        ((mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)).toLp + (mkVecScalar 0 1).toLp).fst
      rw [hf]; simp [mkVecScalar])
    (by
      have hs : ((mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)).toLp +
          (mkVecScalar 0 1).toLp).snd =
          (mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)).toLp.snd +
            (mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) 1).toLp.snd :=
        congrArg Prod.snd (WithLp.ofLp_add 2 _ _)
      change ((n + 1 : ℕ) : ℝ) =
        ((mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)).toLp + (mkVecScalar 0 1).toLp).snd
      rw [hs]; simp [mkVecScalar])
  intCast_ofNat n := ext_vec_scalar
    (by change (0 : EuclideanSpace ℝ (Fin m)) = 0; rfl)
    (by change ((n : ℤ) : ℝ) = (n : ℝ); simp)
  intCast_negSucc n := ext_vec_scalar
    (by
      change (0 : EuclideanSpace ℝ (Fin m)) =
        (-(mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) ((n + 1 : ℕ) : ℝ)).toLp).fst
      simp [mkVecScalar])
    (by
      change ((Int.negSucc n : ℤ) : ℝ) =
        (-(mkVecScalar (0 : EuclideanSpace ℝ (Fin m)) ((n + 1 : ℕ) : ℝ)).toLp).snd
      simp [mkVecScalar])
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  eq_of_dist_eq_zero h := JordanSpin.ext (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.toLp y.toLp
  one_smul x := JordanSpin.ext (_root_.one_smul ℝ x.toLp)
  mul_smul a b x := JordanSpin.ext (mul_smul a b x.toLp)
  smul_zero a := JordanSpin.ext (_root_.smul_zero a)
  smul_add a x y := JordanSpin.ext (_root_.smul_add a x.toLp y.toLp)
  add_smul a b x := JordanSpin.ext (_root_.add_smul a b x.toLp)
  zero_smul x := JordanSpin.ext (_root_.zero_smul ℝ x.toLp)
  norm_smul_le a x := norm_smul_le a x.toLp
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toLp
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.toLp y.toLp
  add_left x y z := InnerProductSpace.add_left x.toLp y.toLp z.toLp
  smul_left x y a := InnerProductSpace.smul_left x.toLp y.toLp a
  smul_comm a x y := ext_vec_scalar
    (by
      have hf : (a • y.toLp).fst = a • y.vec := congrArg Prod.fst (WithLp.ofLp_smul 2 a y.toLp)
      have hs : (a • y.toLp).snd = a * y.scalar := congrArg Prod.snd (WithLp.ofLp_smul 2 a y.toLp)
      change (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).fst =
        (a • y.toLp).snd • x.vec + x.scalar • (a • y.toLp).fst
      rw [hf, hs, show (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).fst =
        a • (y.scalar • x.vec + x.scalar • y.vec) from
        congrArg Prod.fst (WithLp.ofLp_smul 2 a _)]
      module)
    (by
      have hf : (a • y.toLp).fst = a • y.vec := congrArg Prod.fst (WithLp.ofLp_smul 2 a y.toLp)
      have hs : (a • y.toLp).snd = a * y.scalar := congrArg Prod.snd (WithLp.ofLp_smul 2 a y.toLp)
      change (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).snd =
        ⟪x.vec, (a • y.toLp).fst⟫_ℝ + x.scalar * (a • y.toLp).snd
      rw [hf, hs, show (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).snd =
        a * (⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar) from
        congrArg Prod.snd (WithLp.ofLp_smul 2 a _), real_inner_smul_right]
      ring)
  smul_assoc a x y := ext_vec_scalar
    (by
      have hf : (a • x.toLp).fst = a • x.vec := congrArg Prod.fst (WithLp.ofLp_smul 2 a x.toLp)
      have hs : (a • x.toLp).snd = a * x.scalar := congrArg Prod.snd (WithLp.ofLp_smul 2 a x.toLp)
      change y.scalar • (a • x.toLp).fst + (a • x.toLp).snd • y.vec =
        (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
          ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).fst
      rw [hf, hs, show (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).fst =
        a • (y.scalar • x.vec + x.scalar • y.vec) from
        congrArg Prod.fst (WithLp.ofLp_smul 2 a _)]
      module)
    (by
      have hf : (a • x.toLp).fst = a • x.vec := congrArg Prod.fst (WithLp.ofLp_smul 2 a x.toLp)
      have hs : (a • x.toLp).snd = a * x.scalar := congrArg Prod.snd (WithLp.ofLp_smul 2 a x.toLp)
      change ⟪(a • x.toLp).fst, y.vec⟫_ℝ + (a • x.toLp).snd * y.scalar =
        (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
          ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).snd
      rw [hf, hs, show (a • (WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar))).snd =
        a * (⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar) from
        congrArg Prod.snd (WithLp.ofLp_smul 2 a _), real_inner_smul_left]
      ring)
  lmul_comm_rmul_rmul x y := by
    let sm (a b : JordanSpin m) : JordanSpin m :=
      mkVecScalar (b.scalar • a.vec + a.scalar • b.vec) (⟪a.vec, b.vec⟫_ℝ + a.scalar * b.scalar)
    have hv (ξ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : (mkVecScalar ξ t).vec = ξ := rfl
    have hs (ξ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : (mkVecScalar ξ t).scalar = t := rfl
    exact ext_vec_scalar
      (by
        change (sm (sm x y) (sm x x)).vec = (sm x (sm y (sm x x))).vec
        dsimp only [sm]
        simp only [hv, hs, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y.vec x.vec]
        module)
      (by
        change (sm (sm x y) (sm x x)).scalar = (sm x (sm y (sm x x))).scalar
        dsimp only [sm]
        simp only [hv, hs, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y.vec x.vec]
        ring)
  inner_mul_left x y z := by
    change ⟪WithLp.toLp 2 (y.scalar • x.vec + x.scalar • y.vec,
        ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar), z.toLp⟫_ℝ =
      ⟪x.toLp, WithLp.toLp 2 (z.scalar • y.vec + y.scalar • z.vec,
        ⟪y.vec, z.vec⟫_ℝ + y.scalar * z.scalar)⟫_ℝ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪y.scalar • x.vec + x.scalar • y.vec, z.vec⟫_ℝ +
        z.scalar * (⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar) =
      ⟪x.vec, z.scalar • y.vec + y.scalar • z.vec⟫_ℝ +
        (⟪y.vec, z.vec⟫_ℝ + y.scalar * z.scalar) * x.scalar
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y.vec x.vec]
    ring

@[simp] theorem zero_vec : (0 : JordanSpin m).vec = 0 := by
  change (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).fst = 0; simp

@[simp] theorem zero_scalar : (0 : JordanSpin m).scalar = 0 := by
  change (0 : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).snd = 0; simp

@[simp] theorem one_vec : (1 : JordanSpin m).vec = 0 := rfl
@[simp] theorem one_scalar : (1 : JordanSpin m).scalar = 1 := rfl
@[simp] theorem mkVecScalar_vec (ξ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (mkVecScalar ξ t).vec = ξ := rfl
@[simp] theorem mkVecScalar_scalar (ξ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (mkVecScalar ξ t).scalar = t := rfl

@[simp] theorem add_vec (x y : JordanSpin m) : (x + y).vec = x.vec + y.vec := by
  change (x.toLp + y.toLp).fst = _; simp [vec]

@[simp] theorem add_scalar (x y : JordanSpin m) : (x + y).scalar = x.scalar + y.scalar := by
  change (x.toLp + y.toLp).snd = _; simp [scalar]

@[simp] theorem neg_vec (x : JordanSpin m) : (-x).vec = -x.vec := by
  change (-x.toLp).fst = _; simp [vec]

@[simp] theorem neg_scalar (x : JordanSpin m) : (-x).scalar = -x.scalar := by
  change (-x.toLp).snd = _; simp [scalar]

@[simp] theorem sub_vec (x y : JordanSpin m) : (x - y).vec = x.vec - y.vec := by
  change (x.toLp - y.toLp).fst = _; simp [vec]

@[simp] theorem sub_scalar (x y : JordanSpin m) : (x - y).scalar = x.scalar - y.scalar := by
  change (x.toLp - y.toLp).snd = _; simp [scalar]

@[simp] theorem smul_vec (r : ℝ) (x : JordanSpin m) : (r • x).vec = r • x.vec := by
  change (r • x.toLp).fst = _; simp [vec]

@[simp] theorem smul_scalar (r : ℝ) (x : JordanSpin m) : (r • x).scalar = r * x.scalar := by
  change (r • x.toLp).snd = _; simp [scalar]

@[simp] theorem mul_vec (x y : JordanSpin m) :
    (x * y).vec = y.scalar • x.vec + x.scalar • y.vec := rfl
@[simp] theorem mul_scalar (x y : JordanSpin m) :
    (x * y).scalar = ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar := rfl

/-- Inner product formula `⟪x, y⟫_ℝ = ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar`. -/
theorem inner_eq (x y : JordanSpin m) : ⟪x, y⟫_ℝ = ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar := by
  change ⟪x.toLp, y.toLp⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  change ⟪x.vec, y.vec⟫_ℝ + y.scalar * x.scalar = ⟪x.vec, y.vec⟫_ℝ + x.scalar * y.scalar
  ring

/-- Squared norm formula `‖x‖ ^ 2 = ‖x.vec‖ ^ 2 + x.scalar ^ 2`. -/
theorem norm_sq_eq (x : JordanSpin m) : ‖x‖ ^ 2 = ‖x.vec‖ ^ 2 + x.scalar ^ 2 := by
  change ‖x.toLp‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [vec, scalar]

/-- Unit pairing `⟪(1 : JordanSpin m), x⟫_ℝ = x.scalar`. -/
@[simp]
theorem inner_one_eq (x : JordanSpin m) : ⟪(1 : JordanSpin m), x⟫_ℝ = x.scalar := by
  rw [inner_eq, one_vec, one_scalar, inner_zero_left, zero_add, one_mul]

/-- Linear isometry equivalence `JordanSpin m ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`. -/
noncomputable def toLpLinearIsometryEquiv (m : ℕ) :
    JordanSpin m ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun := JordanSpin.toLp; invFun := JordanSpin.mk
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp] theorem toLpLinearIsometryEquiv_apply (x : JordanSpin m) :
    toLpLinearIsometryEquiv m x = x.toLp := rfl

@[simp] theorem toLpLinearIsometryEquiv_symm_apply
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    (toLpLinearIsometryEquiv m).symm z = ⟨z⟩ := rfl

/-- Linear isometry swapping `(ξ, t)` and `(t, ξ)` between `WithLp 2` products. -/
noncomputable def swapSecondOrderEquiv (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun z := WithLp.toLp 2 (z.snd, z.fst)
  invFun w := WithLp.toLp 2 (w.snd, w.fst)
  left_inv z := (WithLp.equiv 2 _).injective (Prod.ext rfl rfl)
  right_inv w := (WithLp.equiv 2 _).injective (Prod.ext rfl rfl)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, add_comm]; rfl

@[simp] theorem swapSecondOrderEquiv_apply (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    swapSecondOrderEquiv m z = WithLp.toLp 2 (z.snd, z.fst) := rfl

@[simp] theorem swapSecondOrderEquiv_symm_apply
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    (swapSecondOrderEquiv m).symm w = WithLp.toLp 2 (w.snd, w.fst) := rfl

/-- Linear isometry equivalence `JordanSpin m ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
noncomputable def toSecondOrderEquiv (m : ℕ) :
    JordanSpin m ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  (toLpLinearIsometryEquiv m).trans (swapSecondOrderEquiv m)

@[simp] theorem toSecondOrderEquiv_apply (x : JordanSpin m) :
    toSecondOrderEquiv m x = WithLp.toLp 2 (x.scalar, x.vec) := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (JordanSpin m) :=
  (toLpLinearIsometryEquiv m).symm.toLinearEquiv.finiteDimensional

instance instNontrivial : Nontrivial (JordanSpin m) :=
  ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg scalar h)⟩⟩

end BasicOps

end JordanSpin

/-! ### 2. Lorentz Cone and LISC Representations -/

/-- The coordinate-ordered Lorentz cone `{(ξ, t) | ‖ξ‖ ≤ t}`. -/
noncomputable def lorentzCone (m : ℕ) : ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))).comap
    (JordanSpin.swapSecondOrderEquiv m).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional carrier equality for `lorentzCone m`. -/
theorem lorentzCone_def (m : ℕ) :
    (lorentzCone m : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))) = {z | ‖z.fst‖ ≤ z.snd} := by
  ext z; rfl

/-- Membership characterization for `lorentzCone m`. -/
@[simp, grind =]
theorem mem_lorentzCone_iff {m : ℕ} {z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)} :
    z ∈ lorentzCone m ↔ ‖z.fst‖ ≤ z.snd := Iff.rfl

/-- `lorentzCone m` is salient. -/
theorem isSalient_lorentzCone (m : ℕ) : (lorentzCone m).IsSalient :=
  ProperCone.isSalient_secondOrderCone.comap_of_injective
    (JordanSpin.swapSecondOrderEquiv m).injective

/-- `lorentzCone m` is a nontrivial closed convex cone for every `m : ℕ`. -/
theorem isNontrivialCone_lorentzCone (m : ℕ) : IsNontrivialCone (lorentzCone m) := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) ∈ lorentzCone m := by simp
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ z.snd) hmem; simp at h0
  · have hmem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), (-1 : ℝ)) ∈
        (⊤ : ProperCone ℝ _) := trivial
    rw [← htop, mem_lorentzCone_iff] at hmem; simp at hmem; linarith

/-- `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_secondOrderCone (m : ℕ) :
    IsNontrivialCone (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))) := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m)) := by simp
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦ z.fst) hmem; simp at h0
  · have hmem : WithLp.toLp 2 ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈
        (⊤ : ProperCone ℝ _) := trivial
    rw [← htop, ProperCone.mem_secondOrderCone_iff] at hmem; simp at hmem; linarith

/-- Membership in `symmetricCone (JordanSpin m)` is equivalent to `‖x.vec‖ ≤ x.scalar`. -/
theorem mem_symmetricCone_jordanSpin_iff {m : ℕ} {x : JordanSpin m} :
    x ∈ symmetricCone (JordanSpin m) ↔ ‖x.vec‖ ≤ x.scalar := by
  rw [mem_symmetricCone_iff_exists_sq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    rw [JordanSpin.mul_vec, JordanSpin.mul_scalar, real_inner_self_eq_norm_sq]
    have hvec : y.scalar • y.vec + y.scalar • y.vec = (2 * y.scalar) • y.vec := by module
    rw [hvec, norm_smul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs, mul_assoc]
    nlinarith [sq_nonneg (|y.scalar| - ‖y.vec‖), sq_abs y.scalar]
  · by_cases hvec : x.vec = 0
    · refine ⟨JordanSpin.mkVecScalar 0 (Real.sqrt x.scalar), JordanSpin.ext_vec_scalar
        (by simp [hvec]) ?_⟩
      simp only [JordanSpin.mul_scalar, JordanSpin.mkVecScalar_vec, JordanSpin.mkVecScalar_scalar,
        inner_zero_left, zero_add]
      exact Real.mul_self_sqrt (by rw [hvec, norm_zero] at hx; exact hx)
    · have hvn : 0 < ‖x.vec‖ := norm_pos_iff.mpr hvec
      let l1 := x.scalar + ‖x.vec‖; let l2 := x.scalar - ‖x.vec‖
      have hl1 : 0 ≤ l1 := by dsimp [l1]; linarith
      have hl2 : 0 ≤ l2 := by dsimp [l2]; linarith
      let s := (Real.sqrt l1 + Real.sqrt l2) / 2; let d := (Real.sqrt l1 - Real.sqrt l2) / 2
      let u : EuclideanSpace ℝ (Fin m) := ‖x.vec‖⁻¹ • x.vec
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      refine ⟨JordanSpin.mkVecScalar (d • u) s, JordanSpin.ext_vec_scalar ?_ ?_⟩
      · simp only [JordanSpin.mul_vec, JordanSpin.mkVecScalar_scalar, JordanSpin.mkVecScalar_vec,
          u, smul_smul, ← add_smul]
        have hsd : s * (d * ‖x.vec‖⁻¹) + s * (d * ‖x.vec‖⁻¹) = 1 := by
          have h2 : 2 * s * d = ‖x.vec‖ := by
            calc 2 * s * d = (Real.sqrt l1 ^ 2 - Real.sqrt l2 ^ 2) / 2 := by dsimp [s, d]; ring
              _ = ‖x.vec‖ := by rw [Real.sq_sqrt hl1, Real.sq_sqrt hl2]; dsimp [l1, l2]; ring
          calc s * (d * ‖x.vec‖⁻¹) + s * (d * ‖x.vec‖⁻¹) = (2 * s * d) * ‖x.vec‖⁻¹ := by ring
            _ = 1 := by rw [h2, mul_inv_cancel₀ hvn.ne']
        rw [hsd, one_smul]
      · simp only [JordanSpin.mul_scalar, JordanSpin.mkVecScalar_vec, JordanSpin.mkVecScalar_scalar,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu,
          one_pow, mul_one]
        calc d * d + s * s = (Real.sqrt l1 ^ 2 + Real.sqrt l2 ^ 2) / 2 := by dsimp [s, d]; ring
          _ = x.scalar := by rw [Real.sq_sqrt hl1, Real.sq_sqrt hl2]; dsimp [l1, l2]; ring

/-- Canonical LISC representation of `lorentzCone m` on `JordanSpin m`. -/
theorem isLiscRep_lorentzCone (m : ℕ) :
    IsLiscRep (JordanSpin.toLpLinearIsometryEquiv m).toLinearMap (lorentzCone m) := by
  refine ⟨?_, fun _ hc h0 ↦ hc.ne_zero ((JordanSpin.toLpLinearIsometryEquiv m).injective h0),
    isSalient_lorentzCone m⟩
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_jordanSpin_iff, mem_lorentzCone_iff]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z⟩, hz, rfl⟩⟩

/-- `lorentzCone m` is a LISC cone for every `m : ℕ`. -/
theorem isLiscCone_lorentzCone (m : ℕ) : IsLiscCone (lorentzCone m) :=
  (isLiscRep_lorentzCone m).isLiscCone

/-- Canonical LISC representation of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))`. -/
theorem isLiscRep_secondOrderCone (m : ℕ) :
    IsLiscRep (JordanSpin.toSecondOrderEquiv m).toLinearMap
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))) := by
  refine ⟨?_, fun _ hc h0 ↦ hc.ne_zero ((JordanSpin.toSecondOrderEquiv m).injective h0),
    ProperCone.isSalient_secondOrderCone⟩
  ext z; simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_jordanSpin_iff,
    ProperCone.mem_secondOrderCone_iff]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx,
    fun hz ↦ ⟨JordanSpin.mkVecScalar z.snd z.fst, hz,
      (WithLp.equiv 2 _).injective (Prod.ext rfl rfl)⟩⟩

/-- `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))` is a LISC cone for every `m : ℕ`. -/
theorem isLiscCone_secondOrderCone (m : ℕ) :
    IsLiscCone (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))) :=
  (isLiscRep_secondOrderCone m).isLiscCone

/-! ### 3. Rank-2, `(1 / 2)`-Scalarizability, and Closed-Form Spectraplex Projection -/

section JordanSpinRankTwo

private lemma jordanSpin_idempotent_scalar_cases {m : ℕ} {a : JordanSpin m}
    (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 ∨ a.scalar = 1 / 2 := by
  have hvec : (2 * a.scalar) • a.vec = a.vec := by
    have hv := congrArg JordanSpin.vec ha.eq
    simp only [JordanSpin.mul_vec] at hv
    calc (2 * a.scalar) • a.vec = a.scalar • a.vec + a.scalar • a.vec := by module
      _ = a.vec := hv
  have hsc : ‖a.vec‖ ^ 2 + a.scalar ^ 2 = a.scalar := by
    have hs := congrArg JordanSpin.scalar ha.eq
    simpa [JordanSpin.mul_scalar, real_inner_self_eq_norm_sq, sq] using hs
  by_cases ha0 : a.vec = 0
  · rw [ha0, norm_zero, zero_pow two_ne_zero, zero_add] at hsc
    rcases mul_eq_zero.mp (show a.scalar * (a.scalar - 1) = 0 by linarith) with hs0 | hs1
    · exact Or.inl (JordanSpin.ext_vec_scalar (by simp [ha0]) (by simpa using hs0))
    · exact Or.inr (Or.inl (JordanSpin.ext_vec_scalar (by simp [ha0])
        (by simpa using sub_eq_zero.mp hs1)))
  · right; right
    linarith [(smul_eq_zero.mp (by rw [sub_smul, one_smul, hvec, sub_self] :
      (2 * a.scalar - 1) • a.vec = 0)).resolve_right ha0]

private lemma jordanSpin_mk_half_primitive {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : ‖v‖ = 1 / 2) :
    CommJordan.IsPrimitiveIdempotent (JordanSpin.mkVecScalar v (1 / 2)) := by
  refine ⟨JordanSpin.ext_vec_scalar (by simp; module)
      (by simp only [JordanSpin.mul_scalar, JordanSpin.mkVecScalar_vec,
        JordanSpin.mkVecScalar_scalar, real_inner_self_eq_norm_sq, hv]; norm_num),
    fun h0 ↦ by have hs := congrArg JordanSpin.scalar h0; norm_num at hs,
    fun a b ha hb _ hadd ↦ ?_⟩
  have hsum : a.scalar + b.scalar = 1 / 2 := by
    have hs := congrArg JordanSpin.scalar hadd
    simpa only [JordanSpin.add_scalar, JordanSpin.mkVecScalar_scalar] using hs
  rcases jordanSpin_idempotent_scalar_cases ha with rfl | rfl | ha_h <;>
    rcases jordanSpin_idempotent_scalar_cases hb with rfl | rfl | hb_h
  · norm_num [JordanSpin.zero_scalar] at hsum
  · norm_num [JordanSpin.zero_scalar, JordanSpin.one_scalar] at hsum
  · exact Or.inl rfl
  · norm_num [JordanSpin.zero_scalar, JordanSpin.one_scalar] at hsum
  · norm_num [JordanSpin.one_scalar] at hsum
  · simp only [JordanSpin.one_scalar] at hsum; linarith
  · exact Or.inr rfl
  · simp only [JordanSpin.one_scalar] at hsum; linarith
  · linarith

/-- For `m > 0`, `c : JordanSpin m` is primitive iff `c.scalar = 1 / 2 ∧ ‖c.vec‖ = 1 / 2`. -/
theorem isPrimitiveIdempotent_jordanSpin_iff {m : ℕ} [NeZero m] {c : JordanSpin m} :
    CommJordan.IsPrimitiveIdempotent c ↔ c.scalar = 1 / 2 ∧ ‖c.vec‖ = 1 / 2 := by
  refine ⟨fun hc ↦ ?_, fun ⟨hsc, hvec⟩ ↦ ?_⟩
  · rcases jordanSpin_idempotent_scalar_cases hc.1 with rfl | rfl | hhalf
    · exact absurd rfl hc.2.1
    · let u : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 (1 : ℝ)
      have hu : ‖u‖ = 1 := by simp [u]
      let a := JordanSpin.mkVecScalar ((1 / 2 : ℝ) • u) (1 / 2)
      let b := JordanSpin.mkVecScalar (-(1 / 2 : ℝ) • u) (1 / 2)
      have hna : ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      have hnb : ‖-(1 / 2 : ℝ) • u‖ = 1 / 2 := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hu, mul_one]
      have hab : a * b = 0 := JordanSpin.ext_vec_scalar (by simp [a, b]) (by
        simp only [a, b, JordanSpin.mul_scalar, JordanSpin.mkVecScalar_vec,
          JordanSpin.mkVecScalar_scalar, JordanSpin.zero_scalar,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
        norm_num)
      rcases hc.2.2 a b (jordanSpin_mk_half_primitive hna).1 (jordanSpin_mk_half_primitive hnb).1
          hab (JordanSpin.ext_vec_scalar (by simp [a, b]) (by simp [a, b]; norm_num)) with
          h0 | h0
      · have hs := congrArg JordanSpin.scalar h0; norm_num [a] at hs
      · have hs := congrArg JordanSpin.scalar h0; norm_num [b] at hs
    · have hsc : ‖c.vec‖ ^ 2 + c.scalar ^ 2 = c.scalar := by
        have hs := congrArg JordanSpin.scalar hc.1.eq
        simpa [JordanSpin.mul_scalar, real_inner_self_eq_norm_sq, sq] using hs
      rw [hhalf] at hsc; exact ⟨hhalf, by nlinarith [norm_nonneg c.vec]⟩
  · rw [show c = JordanSpin.mkVecScalar c.vec (1 / 2) from JordanSpin.ext_vec_scalar rfl hsc]
    exact jordanSpin_mk_half_primitive hvec

private noncomputable def jordanSpinFrameOfUnit {m : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (hu : ‖u‖ = 1) : CommJordan.JordanFrame (JordanSpin m) 2 :=
  let c0 := JordanSpin.mkVecScalar ((1 / 2 : ℝ) • u) (1 / 2)
  let c1 := JordanSpin.mkVecScalar (-(1 / 2 : ℝ) • u) (1 / 2)
  have hc0 : CommJordan.IsPrimitiveIdempotent c0 := jordanSpin_mk_half_primitive (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one])
  have hc1 : CommJordan.IsPrimitiveIdempotent c1 := jordanSpin_mk_half_primitive (by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hu, mul_one])
  have horth : c0 * c1 = 0 := JordanSpin.ext_vec_scalar (by simp [c0, c1]) (by
    simp only [c0, c1, JordanSpin.mul_scalar, JordanSpin.mkVecScalar_vec,
      JordanSpin.mkVecScalar_scalar, JordanSpin.zero_scalar,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    norm_num)
  { idem := ![c0, c1]
    isPrimitive := fun i ↦ by fin_cases i <;> [exact hc0; exact hc1]
    orthogonal := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact horth | exact (mul_comm c1 c0 ▸ horth)
    sum_eq_one := by
      rw [Fin.sum_univ_two]
      exact JordanSpin.ext_vec_scalar (by simp [c0, c1]) (by simp [c0, c1]; norm_num) }

/-- For `m > 0`, `CommJordan.jordanRank (JordanSpin m) = 2`. -/
@[simp]
theorem jordanRank_jordanSpin (m : ℕ) [NeZero m] : CommJordan.jordanRank (JordanSpin m) = 2 :=
  (CommJordan.jordanFrame_card_eq_rank
    (jordanSpinFrameOfUnit (EuclideanSpace.single 0 (1 : ℝ)) (by simp))).symm

/-- For `m > 0`, `CommJordan.jordanTrace (JordanSpin m) x = 2 * x.scalar`. -/
@[simp]
theorem jordanTrace_jordanSpin {m : ℕ} [NeZero m] (x : JordanSpin m) :
    CommJordan.jordanTrace (JordanSpin m) x = 2 * x.scalar := by
  obtain ⟨F, α, rfl⟩ := CommJordan.exists_jordanFrame_spectral_decomp_rank x
  rw [CommJordan.jordanTrace_sum_jordanFrame]
  have hsc : ∀ s : Finset (Fin (CommJordan.jordanRank (JordanSpin m))),
      (∑ i ∈ s, α i • F.idem i).scalar = ∑ i ∈ s, α i * (F.idem i).scalar := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, JordanSpin.add_scalar,
        JordanSpin.smul_scalar, ih]
  rw [hsc Finset.univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isPrimitiveIdempotent_jordanSpin_iff.mp (F.isPrimitive i)).1]; ring

/-- `JordanSpin m` (`m > 0`) is scalarizable with scaling factor `κ = 1 / 2`. -/
theorem isScalarizable_half_jordanSpin (m : ℕ) [NeZero m] :
    IsScalarizable (1 / 2) (JordanSpin m) :=
  ⟨by norm_num, fun x y ↦ by
    rw [jordanTrace_jordanSpin, JordanSpin.mul_scalar, JordanSpin.inner_eq]; ring⟩

/-- Membership characterization for `spectraplex (JordanSpin m)`. -/
theorem mem_spectraplex_jordanSpin_iff {m : ℕ} {x : JordanSpin m} :
    x ∈ spectraplex (JordanSpin m) ↔ x.scalar = 1 ∧ ‖x.vec‖ ≤ 1 := by
  rw [mem_spectraplex_iff, mem_symmetricCone_jordanSpin_iff, JordanSpin.inner_one_eq]
  exact ⟨fun ⟨hx, h1⟩ ↦ ⟨h1, h1 ▸ hx⟩, fun ⟨h1, hx⟩ ↦ ⟨h1 ▸ hx, h1⟩⟩

/-- Closed-form projection `((1 / max 1 ‖b.vec‖) • b.vec, 1)` onto `spectraplex (JordanSpin m)`. -/
noncomputable def projSpectraplexSpin {m : ℕ} (b : JordanSpin m) : JordanSpin m :=
  JordanSpin.mkVecScalar ((1 / max 1 ‖b.vec‖) • b.vec) 1

/-- Definitional unfolding of `projSpectraplexSpin`. -/
theorem projSpectraplexSpin_def {m : ℕ} (b : JordanSpin m) :
    projSpectraplexSpin b = JordanSpin.mkVecScalar ((1 / max 1 ‖b.vec‖) • b.vec) 1 := rfl

@[simp] theorem projSpectraplexSpin_vec {m : ℕ} (b : JordanSpin m) :
    (projSpectraplexSpin b).vec = (1 / max 1 ‖b.vec‖) • b.vec := rfl

@[simp] theorem projSpectraplexSpin_scalar {m : ℕ} (b : JordanSpin m) :
    (projSpectraplexSpin b).scalar = 1 := rfl

/-- `projSpectraplexSpin b` lies in `spectraplex (JordanSpin m)`. -/
theorem projSpectraplexSpin_mem {m : ℕ} (b : JordanSpin m) :
    projSpectraplexSpin b ∈ spectraplex (JordanSpin m) := by
  rw [mem_spectraplex_jordanSpin_iff]
  have hpos : 0 < max (1 : ℝ) ‖b.vec‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨rfl, ?_⟩
  rw [projSpectraplexSpin_vec, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hpos.le),
    one_div_mul_eq_div]
  exact div_le_one_of_le₀ (le_max_right _ _) hpos.le

/-- `projSpectraplexSpin b` solves the spectraplex projection problem on `JordanSpin m`. -/
theorem isMinOn_projSpectraplexSpin {m : ℕ} (b : JordanSpin m) :
    IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - b‖ ^ 2)
      (spectraplex (JordanSpin m)) (projSpectraplexSpin b) := by
  intro x hx; rw [mem_spectraplex_jordanSpin_iff] at hx
  change (1 / 2 : ℝ) * ‖projSpectraplexSpin b - b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - b‖ ^ 2
  rw [JordanSpin.norm_sq_eq, JordanSpin.norm_sq_eq]
  simp only [JordanSpin.sub_vec, JordanSpin.sub_scalar, projSpectraplexSpin_vec,
    projSpectraplexSpin_scalar, hx.1]
  have hle : ‖(1 / max (1 : ℝ) ‖b.vec‖) • b.vec - b.vec‖ ^ 2 ≤ ‖x.vec - b.vec‖ ^ 2 := by
    by_cases hb : ‖b.vec‖ ≤ 1
    · rw [max_eq_left hb, one_div_one, one_smul, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hgt : 1 < ‖b.vec‖ := lt_of_not_ge hb
      rw [max_eq_right hgt.le]
      let p : EuclideanSpace ℝ (Fin m) := (1 / ‖b.vec‖) • b.vec
      have hb0 : ‖b.vec‖ ≠ 0 := ne_of_gt (zero_lt_one.trans hgt)
      have hp : ‖p‖ = 1 := by
        dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)),
          one_div_mul_eq_div, div_self hb0]
      have hbp : b.vec - p = (‖b.vec‖ - 1) • p := by
        dsimp [p]; rw [sub_smul, smul_smul, mul_one_div, div_self hb0, one_smul, one_smul]
      have hvi : ⟪b.vec - p, x.vec - p⟫_ℝ ≤ 0 := by
        rw [hbp, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hp, one_pow]
        have hcs : ⟪p, x.vec⟫_ℝ ≤ 1 :=
          (abs_le.mp (abs_real_inner_le_norm p x.vec)).2.trans (by rw [hp, one_mul]; exact hx.2)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hdiff : x.vec - b.vec = (x.vec - p) - (b.vec - p) := by abel
      have hsq : ‖x.vec - b.vec‖ ^ 2 =
          ‖x.vec - p‖ ^ 2 + ‖p - b.vec‖ ^ 2 - 2 * ⟪b.vec - p, x.vec - p⟫_ℝ := by
        rw [hdiff, norm_sub_sq_real, norm_sub_rev b.vec p, real_inner_comm]; ring
      change ‖p - b.vec‖ ^ 2 ≤ ‖x.vec - b.vec‖ ^ 2
      rw [hsq]; nlinarith [sq_nonneg ‖x.vec - p‖]
  linarith

/-- Uniqueness characterization of `projSpectraplexSpin b` on `spectraplex (JordanSpin m)`. -/
theorem eq_projSpectraplexSpin_iff {m : ℕ} {b x : JordanSpin m} :
    (x ∈ spectraplex (JordanSpin m) ∧
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2) (spectraplex (JordanSpin m)) x) ↔
      x = projSpectraplexSpin b :=
  ⟨fun ⟨hx_mem, hx_min⟩ ↦ unique_isMinOn_hilbert convex_spectraplex hx_mem
      (projSpectraplexSpin_mem b) hx_min (isMinOn_projSpectraplexSpin b),
    fun h ↦ h ▸ ⟨projSpectraplexSpin_mem b, isMinOn_projSpectraplexSpin b⟩⟩

/-- Spectral decomposition and `(1/2)`-scaled simplex reduction on `JordanSpin m` (`m > 0`). -/
theorem orderedEigvals_and_proj_jordanSpin {m : ℕ} [NeZero m] (b : JordanSpin m) :
    orderedEigvals b (Fin.cast (jordanRank_jordanSpin m).symm 0) = b.scalar + ‖b.vec‖ ∧
      orderedEigvals b (Fin.cast (jordanRank_jordanSpin m).symm 1) = b.scalar - ‖b.vec‖ ∧
      ∃ (F : CommJordan.JordanFrame (JordanSpin m) (CommJordan.jordanRank (JordanSpin m)))
        (ξBar : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSpin m)))),
        b = ∑ i, (orderedEigvals b i) • F.idem i ∧
        ξBar ∈ scaledSimplex (CommJordan.jordanRank (JordanSpin m)) (1 / 2) ∧
        IsMinOn (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - orderedEigvals b‖ ^ 2)
          (scaledSimplex (CommJordan.jordanRank (JordanSpin m)) (1 / 2)) ξBar ∧
        ∑ i, (ξBar i) • F.idem i = projSpectraplexSpin b := by
  let u : EuclideanSpace ℝ (Fin m) :=
    if b.vec = 0 then EuclideanSpace.single 0 (1 : ℝ) else ‖b.vec‖⁻¹ • b.vec
  have hu : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with h0
    · simp
    · have hp : 0 < ‖b.vec‖ := norm_pos_iff.mpr h0
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  let F0 := jordanSpinFrameOfUnit u hu
  let e : Fin (CommJordan.jordanRank (JordanSpin m)) ≃ Fin 2 := finCongr (jordanRank_jordanSpin m)
  let F : CommJordan.JordanFrame (JordanSpin m) (CommJordan.jordanRank (JordanSpin m)) :=
    { idem := fun i ↦ F0.idem (e i), isPrimitive := fun i ↦ F0.isPrimitive (e i)
      orthogonal := fun i j hij ↦ F0.orthogonal (e.injective.ne hij)
      sum_eq_one := (e.sum_comp F0.idem).trans F0.sum_eq_one }
  let lam : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSpin m))) :=
    WithLp.toLp 2 fun i ↦ if e i = 0 then b.scalar + ‖b.vec‖ else b.scalar - ‖b.vec‖
  have hanti : Antitone lam.ofLp := fun i j hij ↦ by
    have hij' : (e i).1 ≤ (e j).1 := hij
    have hi2 := (e i).2; have hj2 := (e j).2
    by_cases hi : e i = 0 <;> by_cases hj : e j = 0
    · simp [lam, hi, hj]
    · simp only [lam, hi, hj, ↓reduceIte]; linarith [norm_nonneg b.vec]
    · exfalso; apply hi; ext; omega
    · simp [lam, hi, hj]
  have hb_eq : b = ∑ i, (lam i) • F.idem i := by
    rw [e.sum_comp fun k : Fin 2 ↦
      (if k = 0 then b.scalar + ‖b.vec‖ else b.scalar - ‖b.vec‖) • F0.idem k, Fin.sum_univ_two]
    refine JordanSpin.ext_vec_scalar ?_ ?_
    · simp only [JordanSpin.add_vec, JordanSpin.smul_vec, F0, jordanSpinFrameOfUnit,
        Matrix.cons_val_zero, Matrix.cons_val_one, JordanSpin.mkVecScalar_vec, ↓reduceIte,
        Fin.reduceEq]
      have hlin : (b.scalar + ‖b.vec‖) • ((1 / 2 : ℝ) • u) +
          (b.scalar - ‖b.vec‖) • (-(1 / 2 : ℝ) • u) = ‖b.vec‖ • u := by module
      rw [hlin]; dsimp [u]; split_ifs with h0
      · simp [h0]
      · exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h0) b.vec).symm
    · simp only [JordanSpin.add_scalar, JordanSpin.smul_scalar, F0, jordanSpinFrameOfUnit,
        Matrix.cons_val_zero, Matrix.cons_val_one, JordanSpin.mkVecScalar_scalar, ↓reduceIte,
        Fin.reduceEq]; ring
  have heig : orderedEigvals b = lam := by
    conv_lhs => rw [hb_eq]; exact orderedEigvals_sum_idem F hanti
  let m0 : ℝ := min 1 ‖b.vec‖
  let ξBar : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSpin m))) :=
    WithLp.toLp 2 fun i ↦ if e i = 0 then 1 + m0 else 1 - m0
  have hξ_mem : ξBar ∈ scaledSimplex (CommJordan.jordanRank (JordanSpin m)) (1 / 2) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [ξBar]
      split_ifs <;> linarith [min_le_left (1 : ℝ) ‖b.vec‖, le_min zero_le_one (norm_nonneg b.vec)]
    · rw [e.sum_comp fun k : Fin 2 ↦ if k = 0 then 1 + m0 else 1 - m0, Fin.sum_univ_two]
      norm_num
  have hξ_min : IsMinOn (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - orderedEigvals b‖ ^ 2)
      (scaledSimplex (CommJordan.jordanRank (JordanSpin m)) (1 / 2)) ξBar := by
    intro ξ hξ; rw [mem_scaledSimplex_iff] at hξ
    change (1 / 2 : ℝ) * ‖ξBar - orderedEigvals b‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖ξ - orderedEigvals b‖ ^ 2
    rw [heig]
    have hnorm : ∀ w : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSpin m))),
        ‖w - lam‖ ^ 2 = (w (e.symm 0) - (b.scalar + ‖b.vec‖)) ^ 2 +
          (w (e.symm 1) - (b.scalar - ‖b.vec‖)) ^ 2 := fun w ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hs := (e.sum_comp fun k : Fin 2 ↦
        (w (e.symm k) - (if k = 0 then b.scalar + ‖b.vec‖ else b.scalar - ‖b.vec‖)) ^ 2)
      rw [Fin.sum_univ_two] at hs; simp only [↓reduceIte, Fin.reduceEq] at hs
      rw [← hs]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [lam]
    have hsum2 : ξ (e.symm 0) + ξ (e.symm 1) = 2 := by
      have hs := e.sum_comp fun k : Fin 2 ↦ ξ (e.symm k)
      rw [Fin.sum_univ_two] at hs
      have hs' : ∑ i, ξ i = 2 := by linarith [hξ.2]
      calc ξ (e.symm 0) + ξ (e.symm 1) = ∑ i, ξ (e.symm (e i)) := hs.symm
        _ = ∑ i, ξ i := Finset.sum_congr rfl fun i _ ↦ by simp
        _ = 2 := hs'
    have h1_sub : ξ (e.symm 1) = 2 - ξ (e.symm 0) := by linarith
    have hxi0_ge : 0 ≤ ξ (e.symm 0) := hξ.1 (e.symm 0)
    have hxi0_le : ξ (e.symm 0) ≤ 2 := by linarith [hξ.1 (e.symm 1)]
    rw [hnorm ξBar, hnorm ξ, h1_sub]
    simp only [ξBar, Equiv.apply_symm_apply, ↓reduceIte, Fin.reduceEq]
    have hcross : 0 ≤ (m0 - ‖b.vec‖) * (ξ (e.symm 0) - (1 + m0)) := by
      dsimp only [m0]
      rcases le_total 1 ‖b.vec‖ with hb1 | hb1
      · rw [min_eq_left hb1]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [min_eq_right hb1, sub_self, zero_mul]
    nlinarith [sq_nonneg (ξ (e.symm 0) - (1 + m0))]
  have hrecon : ∑ i, (ξBar i) • F.idem i = projSpectraplexSpin b := by
    rw [e.sum_comp fun k : Fin 2 ↦ (if k = 0 then 1 + m0 else 1 - m0) • F0.idem k,
      Fin.sum_univ_two]
    refine JordanSpin.ext_vec_scalar ?_ ?_
    · simp only [JordanSpin.add_vec, JordanSpin.smul_vec, F0, jordanSpinFrameOfUnit,
        Matrix.cons_val_zero, Matrix.cons_val_one, JordanSpin.mkVecScalar_vec, ↓reduceIte,
        Fin.reduceEq, projSpectraplexSpin]
      have hlin : (1 + m0) • ((1 / 2 : ℝ) • u) + (1 - m0) • (-(1 / 2 : ℝ) • u) = m0 • u := by
        module
      rw [hlin]; dsimp [u, m0]; split_ifs with h0
      · simp [h0]
      · rw [smul_smul, mul_comm]
        rcases le_total 1 ‖b.vec‖ with hb1 | hb1
        · rw [min_eq_left hb1, max_eq_right hb1, mul_one, one_div]
        · rw [min_eq_right hb1, max_eq_left hb1, one_div_one,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · simp only [JordanSpin.add_scalar, JordanSpin.smul_scalar, F0, jordanSpinFrameOfUnit,
        Matrix.cons_val_zero, Matrix.cons_val_one, JordanSpin.mkVecScalar_scalar, ↓reduceIte,
        Fin.reduceEq, projSpectraplexSpin]; ring
  exact ⟨by simp [heig, lam, e], by simp [heig, lam, e], F, ξBar, heig ▸ hb_eq,
    hξ_mem, hξ_min, hrecon⟩

end JordanSpinRankTwo

end Papers.arxiv_2310_00081
