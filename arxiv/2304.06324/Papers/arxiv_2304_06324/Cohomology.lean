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
public import PaperLib.Algebra.NonAssociative.LieYamaguti.PostLieYamaguti
public import Mathlib.Algebra.Module.ULift

/-!
# Cohomology of Relative Rota–Baxter Operators of Weight One on Lie–Yamaguti Algebras

Formalization of Section 5.1 of Jia Zhao, Senrong Xu, and Yu Qiao, *"Post Lie-Yamaguti algebras,
relative Rota-Baxter operators of nonzero weights, and their deformations"* (`arXiv:2304.06324`),
on the canonical bundled `LieYamaguti` carriers under standard Lean axioms:

- **Induced representation (`\label{newrep1}`–`\label{newrepre}`)**: `rboRho`, `rboMu`, `rboDT`,
  `rboDT_eq`, `rboRep`.
- **Degree-`0` coboundary (`\label{0cochain}`, `\label{0co}`)**: `rboZeroCoboundaryPair`,
  `rboZeroCoboundary`, `rboZeroCoboundaryPair_isCocycle`, `rboZeroCoboundaryPair_mem_cocycles`,
  `coboundary_one_comp_rboZeroCoboundary`, `coboundary_one_rboZeroCoboundary_apply`.
- **Cochain complex & cohomology**: `RBOCochain`, `rboCoboundary`, `rboCocycles`, `rboCoboundaries`,
  `RBOCohomology`, `mkRBOCohomology`, `rboCohomologySuccSuccEquiv`, `mkRBOCochainTwo`,
  `rboCochain_two_ext`, `mem_rboCocycles_one_iff_expanded`, `mem_rboCocycles_two_iff`.
- **Functoriality (`\label{pro1}`, `\label{w1}`, `\label{w2}`)**: `rboHomToRepHom`,
  `rboHom_descent_and_rep_intertwine`, `rboHomDescentEquiv`, `rboCochainMap`,
  `rboCoboundary_comp_rboCochainMap`, `rboCohomologyMap`, `rboCohomologyEquiv`.
- **Non-vacuity witnesses**: `fourDimCohomology_witness`, `fourDimFullRankCohomology_witness`.

## Formalization notes

- Display typos in `\label{pro1}` (`main.tex:1095`, `\rho_T` for `\mu_T`) and the cochain-map
  proof (`main.tex:1173`) are repaired in `Papers/arxiv_2304_06324/CohomologyFunctor.lean` and
  documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w

private def mkTrilinear {R A B C D : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (f : A → B → C → D) (ha₁ : ∀ a₁ a₂ b c, f (a₁ + a₂) b c = f a₁ b c + f a₂ b c)
    (hs₁ : ∀ (r : R) a b c, f (r • a) b c = r • f a b c)
    (ha₂ : ∀ a b₁ b₂ c, f a (b₁ + b₂) c = f a b₁ c + f a b₂ c)
    (hs₂ : ∀ (r : R) a b c, f a (r • b) c = r • f a b c)
    (ha₃ : ∀ a b c₁ c₂, f a b (c₁ + c₂) = f a b c₁ + f a b c₂)
    (hs₃ : ∀ (r : R) a b c, f a b (r • c) = r • f a b c) : A →ₗ[R] B →ₗ[R] (C →ₗ[R] D) :=
  LinearMap.mk₂ R (fun a b ↦
    ({ toFun := f a b, map_add' := ha₃ a b, map_smul' := fun r ↦ hs₃ r a b } : C →ₗ[R] D))
    (fun a₁ a₂ b ↦ LinearMap.ext (ha₁ a₁ a₂ b)) (fun r a b ↦ LinearMap.ext (hs₁ r a b))
    (fun a b₁ b₂ ↦ LinearMap.ext (ha₂ a b₁ b₂)) (fun r a b ↦ LinearMap.ext (hs₂ r a b))

/-! ### 1. Induced operators `ρ_T`, `μ_T`, `D_T` and representation `rboRep` -/

section InducedOperators

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Linear operator `ρ_T : H →ₗ[R] End_R(G)`, `ρ_T(u)(x) = [T u, x]_G + T (ρ(x) u)`. -/
def rboRho (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) : H →ₗ[R] Module.End R G where
  toFun u :=
    { toFun := fun x ↦ LYG.bracket (T u) x + T (act.rho x u)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_add]

/-- Defining formula for `rboRho`. -/
theorem rboRho_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (u : H) (x : G) :
    rboRho act T u x = LYG.bracket (T u) x + T (act.rho x u) := by rfl

/-- Pointwise evaluation of `rboRho`. -/
@[simp, grind =] theorem rboRho_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (u : H) (x : G) : rboRho act T u x = LYG.bracket (T u) x + T (act.rho x u) := by rfl

/-- Bilinear operator `μ_T(u, v)(x) = {x, T u, T v}_G - T (D(x, T u) v - θ(x, T v) u)`. -/
def rboMu (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] Module.End R G :=
  mkTrilinear (fun u v x ↦
      LYG.triple x (T u) (T v) - T (act.derivOp x (T u) v - act.theta x (T v) u))
    (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, map_sub]; abel)
    (fun _ _ _ _ ↦ by simp [smul_sub])

/-- Defining formula for `rboMu`. -/
theorem rboMu_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (u v : H) (x : G) :
    rboMu act T u v x =
      LYG.triple x (T u) (T v) - T (act.derivOp x (T u) v - act.theta x (T v) u) := by rfl

/-- Pointwise evaluation of `rboMu`. -/
@[simp, grind =] theorem rboMu_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (u v : H) (x : G) : rboMu act T u v x =
      LYG.triple x (T u) (T v) - T (act.derivOp x (T u) v - act.theta x (T v) u) := by rfl

/-- Skew bilinear operator `D_T(u, v)(x) = {T u, T v, x}_G - T (θ(T v, x) u - θ(T u, x) v)`. -/
def rboDT (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] Module.End R G :=
  mkTrilinear (fun u v x ↦
      LYG.triple (T u) (T v) x - T (act.theta (T v) x u - act.theta (T u) x v))
    (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, map_sub]; abel)
    (fun _ _ _ _ ↦ by simp [smul_sub])

/-- Defining formula for `rboDT`. -/
theorem rboDT_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (u v : H) (x : G) :
    rboDT act T u v x =
      LYG.triple (T u) (T v) x - T (act.theta (T v) x u - act.theta (T u) x v) := by rfl

/-- Pointwise evaluation of `rboDT`. -/
@[simp, grind =] theorem rboDT_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (u v : H) (x : G) : rboDT act T u v x =
      LYG.triple (T u) (T v) x - T (act.theta (T v) x u - act.theta (T u) x v) := by rfl

/-- Skew-symmetry of `rboDT` in its two arguments. -/
theorem rboDT_skew (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (u v : H) :
    rboDT act T v u = -rboDT act T u v := by
  ext x; simp only [rboDT_apply, LinearMap.neg_apply, LYG.triple_skew_left (T u) (T v) x, map_sub]
  abel

/-- Double diagonal `2 • rboDT act T u u = 0` over any commutative ring `R`. -/
theorem two_nsmul_rboDT_self (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (u : H) :
    2 • rboDT act T u u = 0 := by rw [two_nsmul]; nth_rw 2 [rboDT_skew]; exact add_neg_cancel _

/-- Diagonal vanishing `rboDT act T u u = 0` when `2` is invertible in `R`. -/
@[simp] theorem rboDT_self [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (u : H) : rboDT act T u u = 0 := by ext x; simp [LYG.triple_self_left]

/-- Diagonal vanishing `rboDT act T u u = 0` when `G` is additively torsion-free. -/
theorem rboDT_self_of_isAddTorsionFree [IsAddTorsionFree G]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (u : H) : rboDT act T u u = 0 := by
  ext x; exact two_nsmul_eq_zero.mp <| by
    simpa [two_nsmul] using LinearMap.congr_fun (two_nsmul_rboDT_self act T u) x

end InducedOperators

section SemidirectProjection

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

private def sdInl (G H : Type*) [Zero H] : G → G × H := fun x ↦ (x, 0)
private def sdGraph (T : H →ₗ[R] G) : H → G × H := fun u ↦ (T u, u)
private def sdProj (T : H →ₗ[R] G) : G × H →ₗ[R] G where
  toFun e := e.1 - T e.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp [smul_sub]
@[simp] private theorem sdProj_apply (T : H →ₗ[R] G) (e : G × H) : sdProj T e = e.1 - T e.2 := rfl
private theorem sdDecomp (T : H →ₗ[R] G) (e : G × H) :
    e = sdInl G H (sdProj T e) + sdGraph T e.2 := by ext <;> simp [sdInl, sdGraph]
private theorem sdProj_sdInl (T : H →ₗ[R] G) (x : G) :
    sdProj T (sdInl G H x) = x := by simp [sdInl]
private theorem sdProj_sdGraph (T : H →ₗ[R] G) (u : H) :
    sdProj T (sdGraph T u) = 0 := by simp [sdGraph]

private theorem sdGraph_bracket (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (u v : H) :
    act.semidirect.bracket (sdGraph T u) (sdGraph T v) =
      sdGraph T ((act.descentAlgebra T hT).bracket u v) := by
  ext
  · simp only [sdGraph, act.semidirect_bracket_apply, act.descentAlgebra_bracket_apply]
    simpa [one_smul] using hT.map_bracket u v
  · simp [sdGraph, act.semidirect_bracket_apply, act.descentAlgebra_bracket_apply]

private theorem sdGraph_triple (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (u v w : H) :
    act.semidirect.triple (sdGraph T u) (sdGraph T v) (sdGraph T w) =
      sdGraph T ((act.descentAlgebra T hT).triple u v w) := by
  ext
  · simp only [sdGraph, act.semidirect_triple_apply, act.descentAlgebra_triple_apply]
    simpa [one_mul, one_smul] using hT.map_triple u v w
  · simp [sdGraph, act.semidirect_triple_apply, act.descentAlgebra_triple_apply]

private theorem sdProj_bracket_sdGraph (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (u : H) (e : G × H) :
    sdProj T (act.semidirect.bracket (sdGraph T u) e) = rboRho act T u (sdProj T e) := by
  conv_lhs => rw [sdDecomp T e]
  rw [map_add, map_add, sdGraph_bracket act T hT, sdProj_sdGraph, add_zero]
  simp only [sdProj_apply, sdGraph, sdInl, act.semidirect_bracket_apply, map_zero, add_zero,
    zero_sub, map_neg, sub_neg_eq_add, rboRho_apply]

private theorem sdProj_bracket_sdGraph_right (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (e : G × H) (u : H) :
    sdProj T (act.semidirect.bracket e (sdGraph T u)) = -rboRho act T u (sdProj T e) := by
  rw [act.semidirect.bracket_skew e (sdGraph T u), map_neg, sdProj_bracket_sdGraph act T hT]

private theorem sdProj_triple_left_sdGraph (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (e : G × H) (u v : H) :
    sdProj T (act.semidirect.triple e (sdGraph T u) (sdGraph T v)) =
      rboMu act T u v (sdProj T e) := by
  conv_lhs => rw [sdDecomp T e]
  rw [act.semidirect.triple.map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
    sdGraph_triple act T hT, sdProj_sdGraph, add_zero]
  simp only [sdProj_apply, sdGraph, sdInl, act.semidirect_triple_apply, map_zero,
    LinearMap.zero_apply, add_zero, rboMu_apply]

private theorem sdProj_triple_mid_sdGraph (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (u : H) (e : G × H) (v : H) :
    sdProj T (act.semidirect.triple (sdGraph T u) e (sdGraph T v)) =
      -rboMu act T u v (sdProj T e) := by
  rw [act.semidirect.triple_skew_left (sdGraph T u) e (sdGraph T v), map_neg,
    sdProj_triple_left_sdGraph act T hT]

private theorem sdProj_triple_right_sdGraph (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (u v : H) (e : G × H) :
    sdProj T (act.semidirect.triple (sdGraph T u) (sdGraph T v) e) =
      rboDT act T u v (sdProj T e) := by
  conv_lhs => rw [sdDecomp T e]
  rw [map_add, map_add, sdGraph_triple act T hT, sdProj_sdGraph, add_zero]
  simp only [sdProj_apply, sdGraph, sdInl, act.semidirect_triple_apply, map_zero, zero_add,
    add_zero, rboDT_apply]

/-- **Lemma 5.1 (`\label{newrep3}`)**: `D_{ρ_T, μ_T}` agrees with `rboDT act T`. -/
theorem rboDT_eq (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (u v : H) (x : G) :
    rboMu act T v u x - rboMu act T u v x + rboRho act T u (rboRho act T v x) -
      rboRho act T v (rboRho act T u x) -
      rboRho act T ((act.descentAlgebra T hT).bracket u v) x = rboDT act T u v x := by
  have h1 := congrArg (sdProj T)
    (act.semidirect.jacobi_add_triple (sdGraph T u) (sdGraph T v) (sdInl G H x))
  simp only [map_add, map_zero, map_neg, neg_neg, sdGraph_bracket act T hT,
    sdProj_bracket_sdGraph act T hT, sdProj_bracket_sdGraph_right act T hT,
    sdProj_triple_right_sdGraph act T hT, sdProj_triple_mid_sdGraph act T hT,
    sdProj_triple_left_sdGraph act T hT, sdProj_sdInl] at h1
  rw [← sub_eq_zero, show (rboMu act T v u x - rboMu act T u v x +
      rboRho act T u (rboRho act T v x) - rboRho act T v (rboRho act T u x) -
      rboRho act T ((act.descentAlgebra T hT).bracket u v) x) - rboDT act T u v x =
      -(rboRho act T ((act.descentAlgebra T hT).bracket u v) x +
        -rboRho act T u (rboRho act T v x) + rboRho act T v (rboRho act T u x) +
        (rboDT act T u v x + -rboMu act T v u x + rboMu act T u v x)) from by abel, h1, neg_zero]

/-- **Proposition 5.2 (`\label{newrepre}`)**: induced representation `(G; ρ_T, μ_T)`. -/
def rboRep (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    LieYamaguti.Representation (act.descentAlgebra T hT) G where
  rho := rboRho act T; theta := rboMu act T; derivOp := rboDT act T
  r1 u v := LinearMap.ext fun x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← rboDT_eq act T hT u v x]; abel
  r2 u v w := LinearMap.ext fun x ↦ by
    simpa only [map_add, map_zero, sdGraph_bracket act T hT, sdProj_triple_right_sdGraph act T hT,
      sdProj_sdInl, LinearMap.add_apply, LinearMap.zero_apply] using congrArg (sdProj T)
      (act.semidirect.triple_bracket_cycle (sdGraph T u) (sdGraph T v) (sdGraph T w) (sdInl G H x))
  r3 u v w := LinearMap.ext fun x ↦ by
    have h := congrArg (sdProj T)
      (act.semidirect.triple_bracket_cycle (sdGraph T u) (sdGraph T v) (sdInl G H x) (sdGraph T w))
    simp only [map_add, map_zero, map_neg, sdGraph_bracket act T hT,
      sdProj_triple_mid_sdGraph act T hT, sdProj_triple_left_sdGraph act T hT,
      sdProj_bracket_sdGraph_right act T hT, sdProj_bracket_sdGraph act T hT, sdProj_sdInl] at h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← sub_eq_zero, show rboMu act T ((act.descentAlgebra T hT).bracket u v) w x -
        (rboMu act T u w (rboRho act T v x) - rboMu act T v w (rboRho act T u x)) =
        -(-rboMu act T ((act.descentAlgebra T hT).bracket u v) w x +
          rboMu act T u w (rboRho act T v x) + -rboMu act T v w (rboRho act T u x)) from by abel,
      h, neg_zero]
  r4 u v w := LinearMap.ext fun x ↦ by
    have h := congrArg (sdProj T)
      (act.semidirect.triple_bracket_right (sdGraph T u) (sdGraph T v) (sdGraph T w) (sdInl G H x))
    simp only [map_add, sdGraph_triple act T hT, sdProj_triple_right_sdGraph act T hT,
      sdProj_bracket_sdGraph act T hT, sdProj_sdInl] at h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]; rw [h]; abel
  r5 u v w := LinearMap.ext fun x ↦ by
    have h := congrArg (sdProj T)
      (act.semidirect.triple_bracket_right (sdInl G H x) (sdGraph T u) (sdGraph T v) (sdGraph T w))
    simp only [map_add, sdGraph_bracket act T hT, sdProj_triple_left_sdGraph act T hT,
      sdProj_bracket_sdGraph_right act T hT, sdProj_bracket_sdGraph act T hT, sdProj_sdInl] at h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]; rw [h]; abel
  r6 u v w t := LinearMap.ext fun x ↦ by
    have h := congrArg (sdProj T) (act.semidirect.triple_triple
      (sdGraph T u) (sdGraph T v) (sdInl G H x) (sdGraph T w) (sdGraph T t))
    simp only [map_add, sdGraph_triple act T hT, sdProj_triple_right_sdGraph act T hT,
      sdProj_triple_left_sdGraph act T hT, sdProj_sdInl] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]; rw [h]; abel
  r7 u v w t := LinearMap.ext fun x ↦ by
    have h := congrArg (sdProj T) (act.semidirect.triple_triple
      (sdInl G H x) (sdGraph T u) (sdGraph T v) (sdGraph T w) (sdGraph T t))
    simp only [map_add, sdGraph_triple act T hT, sdProj_triple_left_sdGraph act T hT,
      sdProj_triple_mid_sdGraph act T hT, sdProj_triple_right_sdGraph act T hT, sdProj_sdInl] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]; rw [h]; abel

/-- First representation map of `rboRep act T hT` is `rboRho act T`. -/
@[simp] theorem rboRep_rho (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) : (rboRep act T hT).rho = rboRho act T :=
  by rfl

/-- Second representation map of `rboRep act T hT` is `rboMu act T`. -/
@[simp] theorem rboRep_theta (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) : (rboRep act T hT).theta = rboMu act T :=
  by rfl

/-- Derived operator map of `rboRep act T hT` is `rboDT act T`. -/
@[simp] theorem rboRep_derivOp (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (rboRep act T hT).derivOp = rboDT act T := by rfl

/-! ### 2. Degree-`0` coboundary map `δ` and its `1`-cocycle property -/

/-- Bilinear `0`-cochain map `(x, y) ↦ (v ↦ T (D(x, y) v) - {x, y, T v}_G)`. -/
def rboZeroCoboundaryPair (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    G →ₗ[R] G →ₗ[R] (H →ₗ[R] G) :=
  mkTrilinear (fun x y v ↦ T (act.derivOp x y v) - LYG.triple x y (T v))
    (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ _ ↦ by simp only [map_add]; abel) (fun _ _ _ _ ↦ by simp [smul_sub])

/-- Defining formula for `rboZeroCoboundaryPair`. -/
theorem rboZeroCoboundaryPair_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x y : G) (v : H) :
    rboZeroCoboundaryPair act T x y v = T (act.derivOp x y v) - LYG.triple x y (T v) := by rfl

/-- Pointwise evaluation of `rboZeroCoboundaryPair`. -/
@[simp, grind =] theorem rboZeroCoboundaryPair_apply (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (x y : G) (v : H) :
    rboZeroCoboundaryPair act T x y v = T (act.derivOp x y v) - LYG.triple x y (T v) := by rfl

/-- Double diagonal `2 • rboZeroCoboundaryPair act T x x = 0` over any commutative ring `R`. -/
theorem two_nsmul_rboZeroCoboundaryPair_self (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x : G) : 2 • rboZeroCoboundaryPair act T x x = 0 := by
  ext v
  have hD := congrArg (fun f : Module.End R H ↦ f v) (act.two_nsmul_derivOp_self x)
  have hT := LYG.two_nsmul_triple_self_left x (T v)
  rw [two_nsmul, LinearMap.add_apply, LinearMap.zero_apply] at hD ⊢; rw [two_nsmul] at hT
  calc (rboZeroCoboundaryPair act T x x v) + (rboZeroCoboundaryPair act T x x v)
      = T (act.derivOp x x v + act.derivOp x x v) -
          (LYG.triple x x (T v) + LYG.triple x x (T v)) := by simp [map_add]; abel
    _ = 0 := by rw [hD, hT, map_zero, sub_self]

/-- Diagonal vanishing `rboZeroCoboundaryPair act T x x = 0` when `2` is invertible in `R`. -/
@[simp] theorem rboZeroCoboundaryPair_self [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (x : G) :
    rboZeroCoboundaryPair act T x x = 0 := by ext v; simp [LYG.triple_self_left]

/-- Diagonal vanishing `rboZeroCoboundaryPair act T x x = 0` when `G` is torsion-free. -/
theorem rboZeroCoboundaryPair_self_of_isAddTorsionFree [IsAddTorsionFree G]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (x : G) :
    rboZeroCoboundaryPair act T x x = 0 := by
  ext v; exact two_nsmul_eq_zero.mp <| by
    simpa [two_nsmul] using LinearMap.congr_fun (two_nsmul_rboZeroCoboundaryPair_self act T x) v

private theorem sdProj_triple_sdInl_sdGraph (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x y : G) (v : H) :
    sdProj T (act.semidirect.triple (sdInl G H x) (sdInl G H y) (sdGraph T v)) =
      -rboZeroCoboundaryPair act T x y v := by
  simp only [sdProj_apply, sdInl, sdGraph, act.semidirect_triple_apply, map_zero,
    LinearMap.zero_apply, add_zero, sub_zero, rboZeroCoboundaryPair_apply]; abel

/-- Raw derivation cocycle identities for `rboZeroCoboundaryPair` (`main.tex` Prop. 5.4). -/
theorem rboZeroCoboundaryPair_isCocycle (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (x y : G) :
    (∀ u v : H,
      rboZeroCoboundaryPair act T x y ((act.descentAlgebra T hT).bracket u v) =
        rboRho act T u (rboZeroCoboundaryPair act T x y v) -
          rboRho act T v (rboZeroCoboundaryPair act T x y u)) ∧
    (∀ u v w : H,
      rboZeroCoboundaryPair act T x y ((act.descentAlgebra T hT).triple u v w) =
        rboDT act T u v (rboZeroCoboundaryPair act T x y w) +
          rboMu act T v w (rboZeroCoboundaryPair act T x y u) -
          rboMu act T u w (rboZeroCoboundaryPair act T x y v)) := by
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · have h3 := congrArg (sdProj T)
      (act.semidirect.triple_bracket_right (sdInl G H x) (sdInl G H y) (sdGraph T u) (sdGraph T v))
    simp only [sdGraph_bracket act T hT, sdProj_triple_sdInl_sdGraph, map_add, map_neg, neg_neg,
      sdProj_bracket_sdGraph_right act T hT, sdProj_bracket_sdGraph act T hT] at h3
    rw [← sub_eq_zero,
      show rboZeroCoboundaryPair act T x y ((act.descentAlgebra T hT).bracket u v) -
        (rboRho act T u (rboZeroCoboundaryPair act T x y v) -
          rboRho act T v (rboZeroCoboundaryPair act T x y u)) =
        -(-rboZeroCoboundaryPair act T x y ((act.descentAlgebra T hT).bracket u v) -
          (rboRho act T v (rboZeroCoboundaryPair act T x y u) +
            -rboRho act T u (rboZeroCoboundaryPair act T x y v))) from by abel,
      sub_eq_zero.mpr h3, neg_zero]
  · have h4 := congrArg (sdProj T) (act.semidirect.triple_triple
      (sdInl G H x) (sdInl G H y) (sdGraph T u) (sdGraph T v) (sdGraph T w))
    simp only [sdGraph_triple act T hT, sdProj_triple_sdInl_sdGraph, map_add, map_neg, neg_neg,
      sdProj_triple_left_sdGraph act T hT, sdProj_triple_mid_sdGraph act T hT,
      sdProj_triple_right_sdGraph act T hT] at h4
    rw [← sub_eq_zero,
      show rboZeroCoboundaryPair act T x y ((act.descentAlgebra T hT).triple u v w) -
        (rboDT act T u v (rboZeroCoboundaryPair act T x y w) +
          rboMu act T v w (rboZeroCoboundaryPair act T x y u) -
          rboMu act T u w (rboZeroCoboundaryPair act T x y v)) =
        -(-rboZeroCoboundaryPair act T x y ((act.descentAlgebra T hT).triple u v w) -
          (-rboMu act T v w (rboZeroCoboundaryPair act T x y u) +
            rboMu act T u w (rboZeroCoboundaryPair act T x y v) +
            -rboDT act T u v (rboZeroCoboundaryPair act T x y w))) from by abel,
      sub_eq_zero.mpr h4, neg_zero]

section DegreeZeroCoboundary

variable [Invertible (2 : R)]

/-- Linear lift `δ : ⋀[R]^2 G →ₗ[R] LieYamaguti.Cochain R H G 1` of `rboZeroCoboundaryPair`. -/
noncomputable def rboZeroCoboundary (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    ⋀[R]^2 G →ₗ[R] LieYamaguti.Cochain R H G 1 :=
  (LieYamaguti.Cochain.oneEquiv R H G).symm.toLinearMap ∘ₗ
    LieYamaguti.liftWedgePair (rboZeroCoboundaryPair act T) (rboZeroCoboundaryPair_self act T)

/-- Defining formula for `rboZeroCoboundary`. -/
theorem rboZeroCoboundary_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    rboZeroCoboundary act T = (LieYamaguti.Cochain.oneEquiv R H G).symm.toLinearMap ∘ₗ
      LieYamaguti.liftWedgePair (rboZeroCoboundaryPair act T)
        (rboZeroCoboundaryPair_self act T) := by rfl

/-- Evaluating `rboZeroCoboundary` on an elementary wedge pair `x ∧ y`. -/
@[simp] theorem oneEquiv_rboZeroCoboundary_wedgePair (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (x y : G) :
    LieYamaguti.Cochain.oneEquiv R H G
      (rboZeroCoboundary act T (LieYamaguti.wedgePair R x y)) =
        rboZeroCoboundaryPair act T x y := by
  rw [rboZeroCoboundary_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LieYamaguti.liftWedgePair_wedgePair]

/-- Pointwise evaluation of `rboZeroCoboundary` on an arbitrary `2`-vector `X : ⋀[R]^2 G`. -/
theorem oneEquiv_rboZeroCoboundary_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (X : ⋀[R]^2 G) (v : H) :
    LieYamaguti.Cochain.oneEquiv R H G (rboZeroCoboundary act T X) v =
      T (act.toRepresentation.liftDerivOp ⟨X⟩ v) - LYG.liftLeftDeriv ⟨X⟩ (T v) := by
  let lhs : ⋀[R]^2 G →ₗ[R] (H →ₗ[R] G) :=
    (LieYamaguti.Cochain.oneEquiv R H G).toLinearMap ∘ₗ rboZeroCoboundary act T
  let rhs : ⋀[R]^2 G →ₗ[R] (H →ₗ[R] G) :=
    { toFun := fun W ↦
        { toFun := fun u ↦ T (act.toRepresentation.liftDerivOp ⟨W⟩ u) - LYG.liftLeftDeriv ⟨W⟩ (T u)
          map_add' := fun _ _ ↦ by simp only [map_add]; abel
          map_smul' := fun _ _ ↦ by simp [smul_sub] }
      map_add' := fun W₁ W₂ ↦ LinearMap.ext fun u ↦ by
        change T (act.toRepresentation.liftDerivOp (⟨W₁⟩ + ⟨W₂⟩) u) -
            LYG.liftLeftDeriv (⟨W₁⟩ + ⟨W₂⟩) (T u) = _
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r W ↦ LinearMap.ext fun u ↦ by
        change T (act.toRepresentation.liftDerivOp (r • ⟨W⟩) u) -
            LYG.liftLeftDeriv (r • ⟨W⟩) (T u) = _
        simp [smul_sub] }
  have hEq : lhs = rhs := LieYamaguti.linearMap_ext_wedgePair fun x y ↦ LinearMap.ext fun u ↦ by
    have hmk : (⟨LieYamaguti.wedgePair R x y⟩ : LieYamaguti.LeftLeibnizWedge LYG) =
        LieYamaguti.LeftLeibnizWedge.mkPair LYG x y :=
      LieYamaguti.LeftLeibnizWedge.ext (LieYamaguti.LeftLeibnizWedge.mkPair_val x y).symm
    simp only [lhs, rhs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      oneEquiv_rboZeroCoboundary_wedgePair, rboZeroCoboundaryPair_apply, LinearMap.coe_mk,
      AddHom.coe_mk, hmk, LieYamaguti.Representation.liftDerivOp_mkPair,
      LieYamaguti.Algebra.liftLeftDeriv_mkPair]
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) v

/-- **Proposition 5.4 (`\label{0co}`)**: `δ(x, y)` defines a `1`-cocycle in `rboRep act T hT`. -/
theorem rboZeroCoboundaryPair_mem_cocycles (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (x y : G) :
    (LieYamaguti.Cochain.oneEquiv R H G).symm (rboZeroCoboundaryPair act T x y) ∈
      (rboRep act T hT).cocycles 1 := by
  rw [(rboRep act T hT).mem_cocycles_one_iff]
  simpa only [LinearEquiv.apply_symm_apply, rboRep_rho, rboRep_theta, rboRep_derivOp] using
    rboZeroCoboundaryPair_isCocycle act T hT x y

/-- Operator square-zero law `(rboRep act T hT).coboundary 1 ∘ₗ rboZeroCoboundary act T = 0`. -/
@[simp] theorem coboundary_one_comp_rboZeroCoboundary (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    ((rboRep act T hT).coboundary 1).comp (rboZeroCoboundary act T) = 0 := by
  refine LieYamaguti.linearMap_ext_wedgePair fun x y ↦ ?_
  have hc := ((rboRep act T hT).mem_cocycles_iff _).mp
    (rboZeroCoboundaryPair_mem_cocycles act T hT x y)
  have hw : rboZeroCoboundary act T (LieYamaguti.wedgePair R x y) =
      (LieYamaguti.Cochain.oneEquiv R H G).symm (rboZeroCoboundaryPair act T x y) :=
    (LieYamaguti.Cochain.oneEquiv R H G).injective (by simp)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hw, hc]

/-- Pointwise square-zero law `(rboRep act T hT).coboundary 1 (rboZeroCoboundary act T X) = 0`. -/
@[simp] theorem coboundary_one_rboZeroCoboundary_apply (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (X : ⋀[R]^2 G) :
    (rboRep act T hT).coboundary 1 (rboZeroCoboundary act T X) = 0 :=
  DFunLike.congr_fun (coboundary_one_comp_rboZeroCoboundary act T hT) X

/-- Every element in the image of `rboZeroCoboundary act T` is a `1`-cocycle in
`rboRep act T hT`. -/
theorem rboZeroCoboundary_mem_cocycles (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (X : ⋀[R]^2 G) :
    rboZeroCoboundary act T X ∈ (rboRep act T hT).cocycles 1 := by
  rw [(rboRep act T hT).mem_cocycles_iff]; exact coboundary_one_rboZeroCoboundary_apply act T hT X

end DegreeZeroCoboundary

end SemidirectProjection

/-! ### 3. Cochain complex and cohomology of a weight-`1` relative Rota–Baxter operator -/

section RBOComplex

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Graded `R`-module `ℭ_T^p(H, G)` of `p`-cochains: `0 ↦ ULift (⋀[R]^2 G)` and `n+1 ↦ Cochain`. -/
@[expose] def RBOCochain (_act : LieYamaguti.Action LYG LYH) (_T : H →ₗ[R] G)
    (_hT : LieYamaguti.IsRelativeRotaBaxterOp _act 1 _T) : ℕ → Type (max u v w)
  | 0 => ULift.{w} (⋀[R]^2 G)
  | n + 1 => LieYamaguti.Cochain R H G (n + 1)

namespace RBOCochain

/-- Additive commutative group structure on `RBOCochain act T hT p` in every degree `p`. -/
instance instAddCommGroup (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (p : ℕ) → AddCommGroup (RBOCochain act T hT p)
  | 0 => inferInstanceAs (AddCommGroup (ULift.{w} (⋀[R]^2 G)))
  | n + 1 => inferInstanceAs (AddCommGroup (LieYamaguti.Cochain R H G (n + 1)))

/-- `R`-module structure on `RBOCochain act T hT p` in every degree `p`. -/
instance instModule (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (p : ℕ) → Module R (RBOCochain act T hT p)
  | 0 => inferInstanceAs (Module R (ULift.{w} (⋀[R]^2 G)))
  | n + 1 => inferInstanceAs (Module R (LieYamaguti.Cochain R H G (n + 1)))

/-- Canonical `R`-linear identification `ℭ_T^{n+1}(H, G) ≃ₗ[R] LieYamaguti.Cochain R H G (n+1)`. -/
def succEquiv (_act : LieYamaguti.Action LYG LYH) (_T : H →ₗ[R] G)
    (_hT : LieYamaguti.IsRelativeRotaBaxterOp _act 1 _T) (n : ℕ) :
    RBOCochain _act _T _hT (n + 1) ≃ₗ[R] LieYamaguti.Cochain R H G (n + 1) where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical `R`-linear identification `ℭ_T^0(H, G) ≃ₗ[R] ⋀[R]^2 G`. -/
def zeroEquiv (_act : LieYamaguti.Action LYG LYH) (_T : H →ₗ[R] G)
    (_hT : LieYamaguti.IsRelativeRotaBaxterOp _act 1 _T) :
    RBOCochain _act _T _hT 0 ≃ₗ[R] ⋀[R]^2 G := ULift.moduleEquiv

/-- Evaluating `RBOCochain.zeroEquiv` returns `c.down`. -/
@[simp] theorem zeroEquiv_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (c : RBOCochain act T hT 0) :
    zeroEquiv act T hT c = c.down := by rfl

/-- Evaluating `(RBOCochain.zeroEquiv).symm` wraps an element of `⋀[R]^2 G`. -/
@[simp] theorem zeroEquiv_symm_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (X : ⋀[R]^2 G) :
    (zeroEquiv act T hT).symm X = ⟨X⟩ := by rfl

/-- Canonical `R`-linear identification `ℭ_T^1(H, G) ≃ₗ[R] (H →ₗ[R] G)`. -/
def oneEquiv (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    RBOCochain act T hT 1 ≃ₗ[R] (H →ₗ[R] G) :=
  (succEquiv act T hT 0).trans (LieYamaguti.Cochain.oneEquiv R H G)

/-- Pointwise evaluation identifying `RBOCochain.oneEquiv` with `LieYamaguti.Cochain.oneEquiv`. -/
theorem oneEquiv_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (c : RBOCochain act T hT 1) :
    oneEquiv act T hT c = LieYamaguti.Cochain.oneEquiv R H G (succEquiv act T hT 0 c) := by rfl

/-- Pointwise evaluation identifying `(RBOCochain.oneEquiv).symm` with
`(LieYamaguti.Cochain.oneEquiv).symm`. -/
theorem oneEquiv_symm_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (f : H →ₗ[R] G) :
    (oneEquiv act T hT).symm f =
      (succEquiv act T hT 0).symm ((LieYamaguti.Cochain.oneEquiv R H G).symm f) := by rfl

/-- Canonical `R`-linear identification `ℭ_T^{n+2}(H, G)` with multilinear pairs. -/
def succSuccEquiv (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ) :
    RBOCochain act T hT (n + 2) ≃ₗ[R]
      (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 H) G ×
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 H) (H →ₗ[R] G)) :=
  (succEquiv act T hT (n + 1)).trans (LieYamaguti.Cochain.succSuccEquiv R H G n)

/-- Pointwise evaluation identifying `RBOCochain.succSuccEquiv` with
`LieYamaguti.Cochain.succSuccEquiv`. -/
theorem succSuccEquiv_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ)
    (c : RBOCochain act T hT (n + 2)) :
    succSuccEquiv act T hT n c =
      LieYamaguti.Cochain.succSuccEquiv R H G n (succEquiv act T hT (n + 1) c) := by rfl

end RBOCochain

section ComplexAndCohomology

/-- Coboundary operator `∂^p : ℭ_T^p(H, G) →ₗ[R] ℭ_T^{p+1}(H, G)` of `T`. -/
noncomputable def rboCoboundary [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (p : ℕ) → RBOCochain act T hT p →ₗ[R] RBOCochain act T hT (p + 1)
  | 0 => (RBOCochain.succEquiv act T hT 0).symm.toLinearMap ∘ₗ
      rboZeroCoboundary act T ∘ₗ (RBOCochain.zeroEquiv act T hT).toLinearMap
  | n + 1 => (RBOCochain.succEquiv act T hT (n + 1)).symm.toLinearMap ∘ₗ
      (rboRep act T hT).coboundary (n + 1) ∘ₗ (RBOCochain.succEquiv act T hT n).toLinearMap

/-- Compatibility of `RBOCochain.succEquiv` with the degree-`0` coboundary `rboCoboundary ... 0`. -/
theorem succEquiv_rboCoboundary_zero [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (c : RBOCochain act T hT 0) :
    RBOCochain.succEquiv act T hT 0 (rboCoboundary act T hT 0 c) =
      rboZeroCoboundary act T (RBOCochain.zeroEquiv act T hT c) := by
  rw [rboCoboundary, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- Compatibility of `RBOCochain.succEquiv` with the positive-degree coboundary
`rboCoboundary ... (n + 1)`. -/
theorem succEquiv_rboCoboundary_succ [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ)
    (c : RBOCochain act T hT (n + 1)) :
    RBOCochain.succEquiv act T hT (n + 1) (rboCoboundary act T hT (n + 1) c) =
      (rboRep act T hT).coboundary (n + 1) (RBOCochain.succEquiv act T hT n c) := by
  rw [rboCoboundary, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- Square-zero property `∂^{p+1} (∂^p c) = 0` in all degrees `p : ℕ`. -/
@[simp] theorem rboCoboundary_rboCoboundary_apply [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    ∀ (p : ℕ) (c : RBOCochain act T hT p),
      rboCoboundary act T hT (p + 1) (rboCoboundary act T hT p c) = 0
  | 0, c => (RBOCochain.succEquiv act T hT 1).injective <| by
      rw [succEquiv_rboCoboundary_succ, succEquiv_rboCoboundary_zero,
        coboundary_one_rboZeroCoboundary_apply, map_zero]
  | n + 1, c => (RBOCochain.succEquiv act T hT (n + 2)).injective <| by
      rw [succEquiv_rboCoboundary_succ, succEquiv_rboCoboundary_succ,
        (rboRep act T hT).coboundary_coboundary_apply (n + 1), map_zero]

/-- Operator square-zero law `(∂^{p+1}).comp ∂^p = 0`. -/
@[simp] theorem rboCoboundary_comp_rboCoboundary [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    (rboCoboundary act T hT (p + 1)).comp (rboCoboundary act T hT p) = 0 :=
  LinearMap.ext (rboCoboundary_rboCoboundary_apply act T hT p)

/-- Degree-`p` cocycle submodule `𝒵_T^p(H, G) := ker ∂^p`. -/
noncomputable def rboCocycles [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    Submodule R (RBOCochain act T hT p) :=
  LinearMap.ker (rboCoboundary act T hT p)

/-- Defining formula for `rboCocycles`. -/
theorem rboCocycles_def [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    rboCocycles act T hT p = LinearMap.ker (rboCoboundary act T hT p) := by rfl

/-- Membership criterion for `rboCocycles`. -/
@[simp, grind =] theorem mem_rboCocycles_iff [Invertible (2 : R)]
    {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T} {p : ℕ} (c : RBOCochain act T hT p) :
    c ∈ rboCocycles act T hT p ↔ rboCoboundary act T hT p c = 0 := LinearMap.mem_ker

/-- Degree-`p` coboundary submodule `ℬ_T^0(H, G) := ⊥` and `ℬ_T^{p+1}(H, G) := range ∂^p`. -/
noncomputable def rboCoboundaries [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    (p : ℕ) → Submodule R (RBOCochain act T hT p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (rboCoboundary act T hT p)

/-- Degree-`0` coboundaries vanish (`ℬ_T^0 = ⊥`). -/
@[simp] theorem rboCoboundaries_zero [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) :
    rboCoboundaries act T hT 0 = ⊥ := by rfl

/-- Degree-`(p + 1)` coboundaries equal `range ∂^p`. -/
@[simp] theorem rboCoboundaries_succ [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    rboCoboundaries act T hT (p + 1) = LinearMap.range (rboCoboundary act T hT p) := by rfl

/-- Membership criterion for `rboCoboundaries` in positive degrees. -/
theorem mem_rboCoboundaries_succ_iff [Invertible (2 : R)] {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T} {p : ℕ}
    (c : RBOCochain act T hT (p + 1)) :
    c ∈ rboCoboundaries act T hT (p + 1) ↔
      ∃ b : RBOCochain act T hT p, rboCoboundary act T hT p b = c := by
  rw [rboCoboundaries_succ, LinearMap.mem_range]

/-- Every coboundary in `ℬ_T^p(H, G)` is a cocycle in `𝒵_T^p(H, G)`. -/
theorem rboCoboundaries_le_rboCocycles [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    rboCoboundaries act T hT p ≤ rboCocycles act T hT p := by
  cases p; · simp
  exact LinearMap.range_le_ker_iff.mpr (rboCoboundary_comp_rboCoboundary act T hT _)

/-- **Definition 5.5 (`main.tex:1079-1081`)**: degree-`p` cohomology `ℋ_T^p(H, G)`. -/
@[expose] def RBOCohomology [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    Type (max u v w) :=
  rboCocycles act T hT p ⧸
    (rboCoboundaries act T hT p).comap (rboCocycles act T hT p).subtype

/-- Additive commutative group structure on `RBOCohomology act T hT p`. -/
noncomputable instance instAddCommGroupRBOCohomology [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    AddCommGroup (RBOCohomology act T hT p) := Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `RBOCohomology act T hT p`. -/
noncomputable instance instModuleRBOCohomology [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    Module R (RBOCohomology act T hT p) := Submodule.Quotient.module _

/-- Canonical quotient map `𝒵_T^p(H, G) →ₗ[R] ℋ_T^p(H, G)`. -/
noncomputable def mkRBOCohomology [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    rboCocycles act T hT p →ₗ[R] RBOCohomology act T hT p :=
  Submodule.mkQ ((rboCoboundaries act T hT p).comap (rboCocycles act T hT p).subtype)

/-- Defining formula for `mkRBOCohomology`. -/
theorem mkRBOCohomology_def [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    mkRBOCohomology act T hT p =
      Submodule.mkQ ((rboCoboundaries act T hT p).comap (rboCocycles act T hT p).subtype) := by rfl

/-- Surjectivity of `mkRBOCohomology act T hT p`. -/
theorem mkRBOCohomology_surjective [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) :
    Function.Surjective (mkRBOCohomology act T hT p) := Submodule.mkQ_surjective _

/-- A cocycle represents the zero cohomology class iff it lies in `rboCoboundaries act T hT p`. -/
@[simp, grind =] theorem mkRBOCohomology_eq_zero_iff [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ) (z : rboCocycles act T hT p) :
    mkRBOCohomology act T hT p z = 0 ↔ z.1 ∈ rboCoboundaries act T hT p :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cocycles represent the same cohomology class iff their difference is a coboundary. -/
theorem mkRBOCohomology_eq_iff [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (p : ℕ)
    (z₁ z₂ : rboCocycles act T hT p) :
    mkRBOCohomology act T hT p z₁ = mkRBOCohomology act T hT p z₂ ↔
      (z₁ - z₂).1 ∈ rboCoboundaries act T hT p := by
  rw [← sub_eq_zero, ← map_sub, mkRBOCohomology_eq_zero_iff]

/-- In degrees `n + 2`, `RBOCohomology` coincides with Yamaguti cohomology of `rboRep act T hT`. -/
noncomputable def rboCohomologySuccSuccEquiv [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ) :
    RBOCohomology act T hT (n + 2) ≃ₗ[R] (rboRep act T hT).cohomology (n + 2) := by
  let e := RBOCochain.succEquiv act T hT (n + 1)
  have hmem : ∀ c : RBOCochain act T hT (n + 2),
      c ∈ rboCocycles act T hT (n + 2) ↔ e c ∈ (rboRep act T hT).cocycles (n + 2) := fun c ↦ by
    rw [mem_rboCocycles_iff, (rboRep act T hT).mem_cocycles_iff,
      ← succEquiv_rboCoboundary_succ act T hT (n + 1) c]
    exact (RBOCochain.succEquiv act T hT (n + 2)).map_eq_zero_iff
  let eZ : rboCocycles act T hT (n + 2) ≃ₗ[R] (rboRep act T hT).cocycles (n + 2) :=
    { toFun := fun z ↦ ⟨e z.1, (hmem z.1).mp z.2⟩
      invFun := fun z ↦ ⟨e.symm z.1, (hmem (e.symm z.1)).mpr (by simp)⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (e.map_add z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (e.map_smul r z.1) }
  let f : RBOCohomology act T hT (n + 2) →ₗ[R] (rboRep act T hT).cohomology (n + 2) :=
    Submodule.mapQ _ _ eZ.toLinearMap fun z hz ↦ by
      rcases (mem_rboCoboundaries_succ_iff z.1).mp hz with ⟨b, hb⟩
      change e z.1 ∈ (rboRep act T hT).coboundaries (n +
        2); rw [(rboRep act T hT).coboundaries_succ]
      exact ⟨RBOCochain.succEquiv act T hT n b, by rw [← succEquiv_rboCoboundary_succ, hb]⟩
  let g : (rboRep act T hT).cohomology (n + 2) →ₗ[R] RBOCohomology act T hT (n + 2) :=
    Submodule.mapQ _ _ eZ.symm.toLinearMap fun z hz ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, (rboRep act T hT).coboundaries_succ,
        LinearMap.mem_range] at hz
      rcases hz with ⟨b, hb⟩
      change e.symm z.1 ∈ rboCoboundaries act T hT (n + 2); rw [mem_rboCoboundaries_succ_iff]
      refine ⟨(RBOCochain.succEquiv act T hT n).symm b, ?_⟩
      apply (RBOCochain.succEquiv act T hT (n + 1)).injective
      rw [succEquiv_rboCoboundary_succ, LinearEquiv.apply_symm_apply, hb]; rfl
  refine LinearEquiv.ofLinearMap f g (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · obtain ⟨z, rfl⟩ := (rboRep act T hT).mkCohomology_surjective (n + 2) y
    rw [LinearMap.comp_apply, LinearMap.id_apply, (rboRep act T hT).mkCohomology_def]
    exact congrArg (Submodule.mkQ _) (eZ.apply_symm_apply z)
  · obtain ⟨z, rfl⟩ := mkRBOCohomology_surjective act T hT (n + 2) x
    rw [LinearMap.comp_apply, LinearMap.id_apply, mkRBOCohomology_def]
    exact congrArg (Submodule.mkQ _) (eZ.symm_apply_apply z)

/-! ### 4. Low-degree evaluation formulas and `2`-cochain constructors for deformations -/

/-- Evaluation of `∂^0` on an arbitrary `X : ⋀[R]^2 G` under `RBOCochain.oneEquiv`. -/
theorem rboOneEquiv_rboCoboundary_zero_apply [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (X : ⋀[R]^2 G) (v : H) :
    RBOCochain.oneEquiv act T hT
      (rboCoboundary act T hT 0 ((RBOCochain.zeroEquiv act T hT).symm X)) v =
      T (act.toRepresentation.liftDerivOp ⟨X⟩ v) - LYG.liftLeftDeriv ⟨X⟩ (T v) := by
  rw [RBOCochain.oneEquiv_apply, succEquiv_rboCoboundary_zero, LinearEquiv.apply_symm_apply]
  exact oneEquiv_rboZeroCoboundary_apply act T X v

/-- Evaluation of `∂^0` on a pure wedge `x ∧ y : ⋀[R]^2 G`. -/
theorem rboOneEquiv_rboCoboundary_zero_wedgePair_apply [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (x y : G) (v : H) :
    RBOCochain.oneEquiv act T hT
      (rboCoboundary act T hT 0
        ((RBOCochain.zeroEquiv act T hT).symm (LieYamaguti.wedgePair R x y))) v =
      T (act.derivOp x y v) - LYG.triple x y (T v) := by
  rw [RBOCochain.oneEquiv_apply, succEquiv_rboCoboundary_zero, LinearEquiv.apply_symm_apply,
    oneEquiv_rboZeroCoboundary_wedgePair, rboZeroCoboundaryPair_apply]

/-- Expanded raw-`H` evaluation formula for `(∂^1 c)_I(u ∧ v)`. -/
theorem rboCoboundary_one_fst_wedgePair_expanded [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (c : RBOCochain act T hT 1) (u v : H) :
    (RBOCochain.succSuccEquiv act T hT 0 (rboCoboundary act T hT 1 c)).1
        ![LieYamaguti.wedgePair R u v] =
      LYG.bracket (T u) (RBOCochain.oneEquiv act T hT c v) +
        LYG.bracket (RBOCochain.oneEquiv act T hT c u) (T v) +
        T (act.rho (RBOCochain.oneEquiv act T hT c v) u -
          act.rho (RBOCochain.oneEquiv act T hT c u) v) -
        RBOCochain.oneEquiv act T hT c
          (act.rho (T u) v - act.rho (T v) u + LYH.bracket u v) := by
  rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
    (rboRep act T hT).coboundary_one_fst]
  simp only [← RBOCochain.oneEquiv_apply, rboRep_rho, rboRho_apply,
    act.descentAlgebra_bracket_apply, map_sub,
    LYG.bracket_skew (T v) (RBOCochain.oneEquiv act T hT c u)]; abel

/-- Expanded raw-`H` evaluation formula for `(∂^1 c)_II(u ∧ v)(w)`. -/
theorem rboCoboundary_one_snd_wedgePair_expanded [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (c : RBOCochain act T hT 1) (u v w : H) :
    (RBOCochain.succSuccEquiv act T hT 0 (rboCoboundary act T hT 1 c)).2
        ![LieYamaguti.wedgePair R u v] w =
      LYG.triple (RBOCochain.oneEquiv act T hT c u) (T v) (T w) +
        LYG.triple (T u) (RBOCochain.oneEquiv act T hT c v) (T w) +
        LYG.triple (T u) (T v) (RBOCochain.oneEquiv act T hT c w) -
        T (act.derivOp (RBOCochain.oneEquiv act T hT c u) (T v) w +
          act.derivOp (T u) (RBOCochain.oneEquiv act T hT c v) w +
          act.theta (RBOCochain.oneEquiv act T hT c v) (T w) u +
          act.theta (T v) (RBOCochain.oneEquiv act T hT c w) u -
          act.theta (RBOCochain.oneEquiv act T hT c u) (T w) v -
          act.theta (T u) (RBOCochain.oneEquiv act T hT c w) v) -
        RBOCochain.oneEquiv act T hT c
          (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u -
            act.theta (T u) (T w) v + LYH.triple u v w) := by
  rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
    (rboRep act T hT).coboundary_one_snd]
  simp only [← RBOCochain.oneEquiv_apply]
  set f := RBOCochain.oneEquiv act T hT c
  simp only [rboRep_derivOp, rboRep_theta, rboDT_apply, rboMu_apply,
    act.descentAlgebra_triple_apply, LYG.triple_skew_left (T u) (f v) (T w),
    act.derivOp_skew (f v) (T u), LinearMap.neg_apply, map_add, map_sub, map_neg]; abel

/-- Explicit characterization of `1`-cocycles in `rboCocycles act T hT 1` on raw operations. -/
theorem mem_rboCocycles_one_iff_expanded [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (c : RBOCochain act T hT 1) :
    c ∈ rboCocycles act T hT 1 ↔
      (∀ u v : H,
        LYG.bracket (T u) (RBOCochain.oneEquiv act T hT c v) +
          LYG.bracket (RBOCochain.oneEquiv act T hT c u) (T v) +
          T (act.rho (RBOCochain.oneEquiv act T hT c v) u -
            act.rho (RBOCochain.oneEquiv act T hT c u) v) -
          RBOCochain.oneEquiv act T hT c
            (act.rho (T u) v - act.rho (T v) u + LYH.bracket u v) = 0) ∧
      (∀ u v w : H,
        LYG.triple (RBOCochain.oneEquiv act T hT c u) (T v) (T w) +
          LYG.triple (T u) (RBOCochain.oneEquiv act T hT c v) (T w) +
          LYG.triple (T u) (T v) (RBOCochain.oneEquiv act T hT c w) -
          T (act.derivOp (RBOCochain.oneEquiv act T hT c u) (T v) w +
            act.derivOp (T u) (RBOCochain.oneEquiv act T hT c v) w +
            act.theta (RBOCochain.oneEquiv act T hT c v) (T w) u +
            act.theta (T v) (RBOCochain.oneEquiv act T hT c w) u -
            act.theta (RBOCochain.oneEquiv act T hT c u) (T w) v -
            act.theta (T u) (RBOCochain.oneEquiv act T hT c w) v) -
          RBOCochain.oneEquiv act T hT c
            (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u -
              act.theta (T u) (T w) v + LYH.triple u v w) = 0) := by
  rw [mem_rboCocycles_iff]
  refine ⟨fun hc ↦ ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h1 := rboCoboundary_one_fst_wedgePair_expanded act T hT c u v
    rw [hc, map_zero, Prod.fst_zero, zero_apply] at h1; exact h1.symm
  · have h2 := rboCoboundary_one_snd_wedgePair_expanded act T hT c u v w
    rw [hc, map_zero, Prod.snd_zero, zero_apply, LinearMap.zero_apply] at h2; exact h2.symm
  · apply (RBOCochain.succEquiv act T hT 1).injective
    rw [succEquiv_rboCoboundary_succ, map_zero, ← (rboRep act T hT).mem_cocycles_iff,
      (rboRep act T hT).mem_cocycles_one_iff]
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · have huv := h₁ u v
      rw [← rboCoboundary_one_fst_wedgePair_expanded, RBOCochain.succSuccEquiv_apply,
        succEquiv_rboCoboundary_succ, (rboRep act T hT).coboundary_one_fst] at huv
      exact (sub_eq_zero.mp huv).symm
    · have huvw := h₂ u v w
      rw [← rboCoboundary_one_snd_wedgePair_expanded, RBOCochain.succSuccEquiv_apply,
        succEquiv_rboCoboundary_succ, (rboRep act T hT).coboundary_one_snd] at huvw
      exact (sub_eq_zero.mp huvw).symm

/-- Extensionality for `2`-cochains in `RBOCochain act T hT 2` on pure wedge pairs `u ∧ v`. -/
theorem rboCochain_two_ext {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T} {c₁ c₂ : RBOCochain act T hT 2}
    (h₁ : ∀ u v : H,
      (RBOCochain.succSuccEquiv act T hT 0 c₁).1 ![LieYamaguti.wedgePair R u v] =
        (RBOCochain.succSuccEquiv act T hT 0 c₂).1 ![LieYamaguti.wedgePair R u v])
    (h₂ : ∀ u v w : H,
      (RBOCochain.succSuccEquiv act T hT 0 c₁).2 ![LieYamaguti.wedgePair R u v] w =
        (RBOCochain.succSuccEquiv act T hT 0 c₂).2 ![LieYamaguti.wedgePair R u v] w) :
    c₁ = c₂ := by
  apply (RBOCochain.succSuccEquiv act T hT 0).injective
  have hfun : ∀ x : ⋀[R]^2 H, (fun _ : Fin 1 ↦ x) = ![x] := fun x ↦ by
    funext i; rw [Subsingleton.elim i 0]; rfl
  refine Prod.ext ?_ ?_
  · apply (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) (⋀[R]^2 H) G (0 : Fin 1)).symm.injective
    refine LieYamaguti.linearMap_ext_wedgePair fun u v ↦ ?_
    change (RBOCochain.succSuccEquiv act T hT 0 c₁).1
        (fun _ : Fin 1 ↦ LieYamaguti.wedgePair R u v) =
      (RBOCochain.succSuccEquiv act T hT 0 c₂).1 (fun _ : Fin 1 ↦ LieYamaguti.wedgePair R u v)
    rw [hfun]; exact h₁ u v
  · apply (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) (⋀[R]^2 H) (H →ₗ[R] G)
      (0 : Fin 1)).symm.injective
    refine LieYamaguti.linearMap_ext_wedgePair fun u v ↦ LinearMap.ext fun w ↦ ?_
    change ((RBOCochain.succSuccEquiv act T hT 0 c₁).2
        (fun _ : Fin 1 ↦ LieYamaguti.wedgePair R u v)) w =
      ((RBOCochain.succSuccEquiv act T hT 0 c₂).2
        (fun _ : Fin 1 ↦ LieYamaguti.wedgePair R u v)) w
    rw [hfun]; exact h₂ u v w

/-- Constructor building a `2`-cochain `(f, g) : RBOCochain act T hT 2` from skew maps `B₁, B₂`. -/
noncomputable def mkRBOCochainTwo (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    (B₁ : H →ₗ[R] H →ₗ[R] G) (hB₁ : ∀ u : H, B₁ u u = 0)
    (B₂ : H →ₗ[R] H →ₗ[R] H →ₗ[R] G) (hB₂ : ∀ u w : H, B₂ u u w = 0) :
    RBOCochain act T hT 2 :=
  (RBOCochain.succSuccEquiv act T hT 0).symm
    (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) (⋀[R]^2 H) G (0 : Fin 1)
        (LieYamaguti.liftWedgePair B₁ hB₁),
      MultilinearMap.ofSubsingletonₗ R (RingHom.id R) (⋀[R]^2 H) (H →ₗ[R] G) (0 : Fin 1)
        (LieYamaguti.liftWedgePair B₂ fun u ↦ LinearMap.ext (hB₂ u)))

/-- First component of `mkRBOCochainTwo` evaluated on a pure wedge pair `u ∧ v`. -/
@[simp] theorem mkRBOCochainTwo_fst_wedgePair (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    (B₁ : H →ₗ[R] H →ₗ[R] G) (hB₁ : ∀ u : H, B₁ u u = 0)
    (B₂ : H →ₗ[R] H →ₗ[R] H →ₗ[R] G) (hB₂ : ∀ u w : H, B₂ u u w = 0) (u v : H) :
    (RBOCochain.succSuccEquiv act T hT 0
      (mkRBOCochainTwo act T hT B₁ hB₁ B₂ hB₂)).1 ![LieYamaguti.wedgePair R u v] = B₁ u v := by
  rw [mkRBOCochainTwo, LinearEquiv.apply_symm_apply]
  exact LieYamaguti.liftWedgePair_wedgePair B₁ hB₁ u v

/-- Second component of `mkRBOCochainTwo` evaluated on a pure wedge pair `u ∧ v` and `w`. -/
@[simp] theorem mkRBOCochainTwo_snd_wedgePair (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    (B₁ : H →ₗ[R] H →ₗ[R] G) (hB₁ : ∀ u : H, B₁ u u = 0)
    (B₂ : H →ₗ[R] H →ₗ[R] H →ₗ[R] G) (hB₂ : ∀ u w : H, B₂ u u w = 0) (u v w : H) :
    (RBOCochain.succSuccEquiv act T hT 0
      (mkRBOCochainTwo act T hT B₁ hB₁ B₂ hB₂)).2 ![LieYamaguti.wedgePair R u v] w = B₂ u v w := by
  rw [mkRBOCochainTwo, LinearEquiv.apply_symm_apply]
  exact congrArg (fun f : H →ₗ[R] G ↦ f w)
    (LieYamaguti.liftWedgePair_wedgePair B₂ (fun u ↦ LinearMap.ext (hB₂ u)) u v)

/-- Degree-`2` coboundary component `(∂^2 fg)_I(u₁ ∧ v₁, u₂ ∧ v₂)`. -/
theorem rboCoboundary_two_fst_wedgePair [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    (fg : RBOCochain act T hT 2) (u₁ v₁ u₂ v₂ : H) :
    (RBOCochain.succSuccEquiv act T hT 1 (rboCoboundary act T hT 2 fg)).1
        ![LieYamaguti.wedgePair R u₁ v₁, LieYamaguti.wedgePair R u₂ v₂] =
      -(rboRho act T u₂
          ((RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁] v₂) -
        rboRho act T v₂
          ((RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁] u₂) -
        (RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁]
          ((act.descentAlgebra T hT).bracket u₂ v₂)) +
      rboDT act T u₁ v₁
        ((RBOCochain.succSuccEquiv act T hT 0 fg).1 ![LieYamaguti.wedgePair R u₂ v₂]) -
      (RBOCochain.succSuccEquiv act T hT 0 fg).1
        ![LieYamaguti.wedgePair R ((act.descentAlgebra T hT).triple u₁ v₁ u₂) v₂] -
      (RBOCochain.succSuccEquiv act T hT 0 fg).1
        ![LieYamaguti.wedgePair R u₂ ((act.descentAlgebra T hT).triple u₁ v₁ v₂)] := by
  rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
    (rboRep act T hT).coboundary_two_fst_wedgePair]
  simp only [← RBOCochain.succSuccEquiv_apply, rboRep_rho, rboRep_derivOp]

/-- Degree-`2` coboundary component `(∂^2 fg)_II(u₁ ∧ v₁, u₂ ∧ v₂)(w)`. -/
theorem rboCoboundary_two_snd_wedgePair [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    (fg : RBOCochain act T hT 2) (u₁ v₁ u₂ v₂ w : H) :
    (RBOCochain.succSuccEquiv act T hT 1 (rboCoboundary act T hT 2 fg)).2
        ![LieYamaguti.wedgePair R u₁ v₁, LieYamaguti.wedgePair R u₂ v₂] w =
      rboMu act T u₂ w
          ((RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁] v₂) -
        rboMu act T v₂ w
          ((RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁] u₂) +
        rboDT act T u₁ v₁
          ((RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₂ v₂] w) -
        rboDT act T u₂ v₂
          ((RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁] w) -
        (RBOCochain.succSuccEquiv act T hT 0 fg).2
          ![LieYamaguti.wedgePair R ((act.descentAlgebra T hT).triple u₁ v₁ u₂) v₂] w -
        (RBOCochain.succSuccEquiv act T hT 0 fg).2
          ![LieYamaguti.wedgePair R u₂ ((act.descentAlgebra T hT).triple u₁ v₁ v₂)] w -
        (RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₂ v₂]
          ((act.descentAlgebra T hT).triple u₁ v₁ w) +
        (RBOCochain.succSuccEquiv act T hT 0 fg).2 ![LieYamaguti.wedgePair R u₁ v₁]
          ((act.descentAlgebra T hT).triple u₂ v₂ w) := by
  rw [RBOCochain.succSuccEquiv_apply, succEquiv_rboCoboundary_succ,
    (rboRep act T hT).coboundary_two_snd_wedgePair]
  simp only [← RBOCochain.succSuccEquiv_apply, rboRep_theta, rboRep_derivOp]

private theorem multilinear_two_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M]
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ ⋀[R]^2 H) M) :
    F = 0 ↔ ∀ u₁ v₁ u₂ v₂ : H,
      F ![LieYamaguti.wedgePair R u₁ v₁, LieYamaguti.wedgePair R u₂ v₂] = 0 := by
  refine ⟨by rintro rfl _ _ _ _; rfl, fun h ↦ ?_⟩
  have hcons : ∀ a b : ⋀[R]^2 H, Fin.cons a (fun _ : Fin 1 ↦ b) = ![a, b] := fun a b ↦ by
    ext i; fin_cases i <;> rfl
  let Gmap : ⋀[R]^2 H →ₗ[R] ⋀[R]^2 H →ₗ[R] M :=
    (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) (⋀[R]^2 H) M (0 : Fin 1)).symm.toLinearMap.comp
      (MultilinearMap.curryLeft F)
  have hG : Gmap = 0 := LieYamaguti.linearMap_ext₂_wedgePair fun u₁ v₁ u₂ v₂ ↦ by
    change F (Fin.cons (LieYamaguti.wedgePair R u₁ v₁)
      (fun _ : Fin 1 ↦ LieYamaguti.wedgePair R u₂ v₂)) = 0
    rw [hcons]; exact h u₁ v₁ u₂ v₂
  ext w; rw [← FinVec.etaExpand_eq w]
  have h0 := DFunLike.congr_fun (DFunLike.congr_fun hG (w 0)) (w 1)
  change F (Fin.cons (w 0) (fun _ : Fin 1 ↦ w 1)) = 0 at h0; rwa [hcons] at h0

/-- Explicit characterization of `2`-cocycles in `rboCocycles act T hT 2`. -/
theorem mem_rboCocycles_two_iff [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    (fg : RBOCochain act T hT 2) :
    fg ∈ rboCocycles act T hT 2 ↔
      (∀ u₁ v₁ u₂ v₂ : H,
        (RBOCochain.succSuccEquiv act T hT 1 (rboCoboundary act T hT 2 fg)).1
          ![LieYamaguti.wedgePair R u₁ v₁, LieYamaguti.wedgePair R u₂ v₂] = 0) ∧
      (∀ u₁ v₁ u₂ v₂ w : H,
        (RBOCochain.succSuccEquiv act T hT 1 (rboCoboundary act T hT 2 fg)).2
          ![LieYamaguti.wedgePair R u₁ v₁, LieYamaguti.wedgePair R u₂ v₂] w = 0) := by
  rw [mem_rboCocycles_iff, ← (RBOCochain.succSuccEquiv act T hT 1).map_eq_zero_iff, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, multilinear_two_eq_zero_iff, multilinear_two_eq_zero_iff]
  simp [LinearMap.ext_iff]

end ComplexAndCohomology

end RBOComplex

end Papers.arxiv_2304_06324
