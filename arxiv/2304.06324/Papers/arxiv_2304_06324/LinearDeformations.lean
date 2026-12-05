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

public import Papers.arxiv_2304_06324.Basic
public import Papers.arxiv_2304_06324.Deformations

/-!
# Linear Deformations of Relative Rota–Baxter Operators of Weight One

Formalization of Section 5.2.1 of Jia Zhao, Senrong Xu, and Yu Qiao (`arXiv:2304.06324`) on the
canonical bundled carriers `LieYamaguti.Algebra`, `LieYamaguti.Action`, `LieYamaguti.RBOHom`,
`LieYamaguti.LeftLeibnizWedge`, and `LieYamaguti.FourDimNonLie` under standard Lean axioms.

## Source correspondence
- `main.tex` lines 1183–1228 (Section 5.2.1, Definitions 5.8–5.9,
  Eq. `(57)`, Theorem 5.10).

## Formalization notes
- **Cocycle/cohomology degree (`main.tex` lines 1190, 1226)**: `𝔗` is referred to as a
  "$2$-cocycle" in $\mathcal{H}_T^2(\mathfrak{h}, \mathfrak{g})$, whereas
  `𝔗 ∈ Hom(h, g) ≃ ℭ_T^1(h, g)` and Eq. `(57)` places `𝔗₂ - 𝔗₁ ∈ im ∂^0`; formalized in degree
  `1` (`Papers/arxiv-2304.06324/Errata.lean`, `Papers/arxiv-2304.06324/README.md`).
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w

open scoped Polynomial
open BaseChangeYamaguti (baseChangeAction baseChangeLinear baseChangeLinear_inl inl inl_add
  inl_sub inl_zero)
open LieYamaguti (FourDimNonLie IsRelativeRotaBaxterOp LeftLeibnizWedge RBOHom
  isRelativeRotaBaxterOp_iff)

/-! ### 1. Linear deformations and polynomial families -/

section PolyMap

variable (R : Type u) {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

/-- Polynomial family `T + X • 𝔗 : BaseChangeYamaguti R R[X] H →ₗ[R[X]]
BaseChangeYamaguti R R[X] G`. -/
noncomputable def polyLinearMap (T 𝔗 : H →ₗ[R] G) :
    BaseChangeYamaguti R R[X] H →ₗ[R[X]] BaseChangeYamaguti R R[X] G :=
  baseChangeLinear T + (Polynomial.X : R[X]) • baseChangeLinear 𝔗

theorem polyLinearMap_def (T 𝔗 : H →ₗ[R] G) :
    polyLinearMap R T 𝔗 = baseChangeLinear T + (Polynomial.X : R[X]) • baseChangeLinear 𝔗 :=
  by rfl

theorem polyLinearMap_apply (T 𝔗 : H →ₗ[R] G) (x : BaseChangeYamaguti R R[X] H) :
    polyLinearMap R T 𝔗 x =
      baseChangeLinear T x + (Polynomial.X : R[X]) • baseChangeLinear 𝔗 x := by rfl

@[simp] theorem polyLinearMap_inl (T 𝔗 : H →ₗ[R] G) (u : H) :
    polyLinearMap R T 𝔗 (inl u) = inl (T u) + (Polynomial.X : R[X]) • inl (𝔗 u) := by
  simp [polyLinearMap_apply]

end PolyMap

@[simp] theorem polyCoeffVal_X_smul_inl {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (k : ℕ) (m : M) :
    polyCoeffVal k ((Polynomial.X : R[X]) • inl (R := R) (S := R[X]) m) =
      if k = 1 then m else 0 := by
  have h := polyCoeffVal_X_pow_smul_inl (R := R) k 1 m
  rw [pow_one] at h; simpa [eq_comm] using h

theorem polyCoeffVal_polyLinearMap_inl {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (k : ℕ) (T 𝔗 : H →ₗ[R] G) (u : H) :
    polyCoeffVal k (polyLinearMap R T 𝔗 (inl u)) =
      if k = 0 then T u else if k = 1 then 𝔗 u else 0 := by
  rcases k with _ | _ | k <;> simp [polyLinearMap_inl]

section LinearDeformations

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Predicate asserting that `𝔗 : H →ₗ[R] G` generates a scalar linear deformation `T + t • 𝔗`
of a weight-`1` relative Rota–Baxter operator `T` over `R`. -/
def GeneratesLinearDeformation (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) : Prop :=
  ∀ t : R, IsRelativeRotaBaxterOp act 1 (T + t • 𝔗)

theorem generatesLinearDeformation_def (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) :
    GeneratesLinearDeformation act T 𝔗 ↔
      ∀ t : R, IsRelativeRotaBaxterOp act 1 (T + t • 𝔗) := by rfl

theorem generatesLinearDeformation_iff (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) :
    GeneratesLinearDeformation act T 𝔗 ↔
      (∀ (t : R) (u v : H), LYG.bracket ((T + t • 𝔗) u) ((T + t • 𝔗) v) =
        (T + t • 𝔗) (act.rho ((T + t • 𝔗) u) v - act.rho ((T + t • 𝔗) v) u +
          LYH.bracket u v)) ∧
      (∀ (t : R) (u v w : H), LYG.triple ((T + t • 𝔗) u) ((T + t • 𝔗) v) ((T + t • 𝔗) w) =
        (T + t • 𝔗) (act.derivOp ((T + t • 𝔗) u) ((T + t • 𝔗) v) w +
          act.theta ((T + t • 𝔗) v) ((T + t • 𝔗) w) u -
          act.theta ((T + t • 𝔗) u) ((T + t • 𝔗) w) v + LYH.triple u v w)) := by
  simp only [GeneratesLinearDeformation, isRelativeRotaBaxterOp_iff, one_smul, one_mul, forall_and]

/-- Predicate asserting that `T + X • 𝔗` is a weight-`1` relative Rota–Baxter operator over the
polynomial ring `R[X]`. -/
def GeneratesPolyLinearDeformation (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) :
    Prop :=
  IsRelativeRotaBaxterOp (baseChangeAction R[X] act) 1 (polyLinearMap R T 𝔗)

theorem generatesPolyLinearDeformation_def (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) :
    GeneratesPolyLinearDeformation act T 𝔗 ↔
      IsRelativeRotaBaxterOp (baseChangeAction R[X] act) 1 (polyLinearMap R T 𝔗) := by rfl

theorem generatesPolyLinearDeformation_iff (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) :
    GeneratesPolyLinearDeformation act T 𝔗 ↔
      (∀ u v : H,
        rboBinaryDefect (baseChangeAction R[X] act) (polyLinearMap R T 𝔗) (inl u) (inl v) = 0) ∧
      (∀ u v w : H, rboTernaryDefect (baseChangeAction R[X] act) (polyLinearMap R T 𝔗)
        (inl u) (inl v) (inl w) = 0) :=
  isRelativeRotaBaxterOp_baseChange_iff_inl act (polyLinearMap R T 𝔗)

/-! ### 2. `1`-cocycle deduction and quadratic characterization -/

/-- Canonical degree-`1` cochain in `RBOCochain act T hT 1` representing `𝔗 : H →ₗ[R] G`. -/
noncomputable def rboLinearCocycle (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (𝔗 : H →ₗ[R] G) : RBOCochain act T hT 1 :=
  (RBOCochain.oneEquiv act T hT).symm 𝔗

theorem rboLinearCocycle_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (𝔗 : H →ₗ[R] G) :
    rboLinearCocycle act T hT 𝔗 = (RBOCochain.oneEquiv act T hT).symm 𝔗 := by rfl

@[simp] theorem oneEquiv_rboLinearCocycle (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (𝔗 : H →ₗ[R] G) :
    RBOCochain.oneEquiv act T hT (rboLinearCocycle act T hT 𝔗) = 𝔗 :=
  (RBOCochain.oneEquiv act T hT).apply_symm_apply 𝔗

@[simp] theorem rboLinearCocycle_zero (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) : rboLinearCocycle act T hT (0 : H →ₗ[R] G) = 0 :=
  map_zero _

@[simp] theorem rboLinearCocycle_add (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (𝔗₁ 𝔗₂ : H →ₗ[R] G) :
    rboLinearCocycle act T hT (𝔗₁ + 𝔗₂) =
      rboLinearCocycle act T hT 𝔗₁ + rboLinearCocycle act T hT 𝔗₂ := map_add _ _ _

@[simp] theorem rboLinearCocycle_neg (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (𝔗 : H →ₗ[R] G) :
    rboLinearCocycle act T hT (-𝔗) = -rboLinearCocycle act T hT 𝔗 := map_neg _ _

@[simp] theorem rboLinearCocycle_sub (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (𝔗₁ 𝔗₂ : H →ₗ[R] G) :
    rboLinearCocycle act T hT (𝔗₁ - 𝔗₂) =
      rboLinearCocycle act T hT 𝔗₁ - rboLinearCocycle act T hT 𝔗₂ := map_sub _ _ _

@[simp] theorem rboLinearCocycle_smul (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (r : R) (𝔗 : H →ₗ[R] G) :
    rboLinearCocycle act T hT (r • 𝔗) = r • rboLinearCocycle act T hT 𝔗 := map_smul _ _ _

/-- Characterization of `rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1` via its two
coboundary components. -/
theorem rboLinearCocycle_mem_cocycles_iff [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (𝔗 : H →ₗ[R] G) :
    rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1 ↔
      (∀ u v : H, LYG.bracket (T u) (𝔗 v) + LYG.bracket (𝔗 u) (T v) +
        T (act.rho (𝔗 v) u - act.rho (𝔗 u) v) -
        𝔗 (act.rho (T u) v - act.rho (T v) u + LYH.bracket u v) = 0) ∧
      (∀ u v w : H, LYG.triple (𝔗 u) (T v) (T w) + LYG.triple (T u) (𝔗 v) (T w) +
        LYG.triple (T u) (T v) (𝔗 w) -
        T (act.derivOp (𝔗 u) (T v) w + act.derivOp (T u) (𝔗 v) w +
          act.theta (𝔗 v) (T w) u + act.theta (T v) (𝔗 w) u -
          act.theta (𝔗 u) (T w) v - act.theta (T u) (𝔗 w) v) -
        𝔗 (act.derivOp (T u) (T v) w + act.theta (T v) (T w) u -
          act.theta (T u) (T w) v + LYH.triple u v w) = 0) := by
  rw [mem_rboCocycles_one_iff_expanded, oneEquiv_rboLinearCocycle]

section DefectPoly
variable {S GS HS : Type*} [CommRing S] [AddCommGroup GS] [Module S GS] [AddCommGroup HS]
variable [Module S HS] {LYGS : LieYamaguti.Algebra S GS} {LYHS : LieYamaguti.Algebra S HS}
private def linBinTerm (actS : LieYamaguti.Action LYGS LYHS) (T₀ T₁ : HS →ₗ[S] GS) (u v : HS) :
    GS :=
  LYGS.bracket (T₀ u) (T₁ v) + LYGS.bracket (T₁ u) (T₀ v) +
    T₀ (actS.rho (T₁ v) u - actS.rho (T₁ u) v) -
    T₁ (actS.rho (T₀ u) v - actS.rho (T₀ v) u + LYHS.bracket u v)
private def quadBinTerm (actS : LieYamaguti.Action LYGS LYHS) (T₁ : HS →ₗ[S] GS) (u v : HS) :
    GS :=
  LYGS.bracket (T₁ u) (T₁ v) - T₁ (actS.rho (T₁ u) v - actS.rho (T₁ v) u)
private def linTriTerm (actS : LieYamaguti.Action LYGS LYHS) (T₀ T₁ : HS →ₗ[S] GS)
    (u v w : HS) : GS :=
  LYGS.triple (T₁ u) (T₀ v) (T₀ w) + LYGS.triple (T₀ u) (T₁ v) (T₀ w) +
    LYGS.triple (T₀ u) (T₀ v) (T₁ w) -
    T₀ (actS.derivOp (T₁ u) (T₀ v) w + actS.derivOp (T₀ u) (T₁ v) w +
      actS.theta (T₁ v) (T₀ w) u + actS.theta (T₀ v) (T₁ w) u -
      actS.theta (T₁ u) (T₀ w) v - actS.theta (T₀ u) (T₁ w) v) -
    T₁ (actS.derivOp (T₀ u) (T₀ v) w + actS.theta (T₀ v) (T₀ w) u -
      actS.theta (T₀ u) (T₀ w) v + LYHS.triple u v w)
private def quadTriTerm (actS : LieYamaguti.Action LYGS LYHS) (T₀ T₁ : HS →ₗ[S] GS)
    (u v w : HS) : GS :=
  LYGS.triple (T₀ u) (T₁ v) (T₁ w) + LYGS.triple (T₁ u) (T₀ v) (T₁ w) +
    LYGS.triple (T₁ u) (T₁ v) (T₀ w) -
    T₀ (actS.derivOp (T₁ u) (T₁ v) w + actS.theta (T₁ v) (T₁ w) u -
      actS.theta (T₁ u) (T₁ w) v) -
    T₁ (actS.derivOp (T₁ u) (T₀ v) w + actS.derivOp (T₀ u) (T₁ v) w +
      actS.theta (T₁ v) (T₀ w) u + actS.theta (T₀ v) (T₁ w) u -
      actS.theta (T₁ u) (T₀ w) v - actS.theta (T₀ u) (T₁ w) v)
private def cubicTriTerm (actS : LieYamaguti.Action LYGS LYHS) (T₁ : HS →ₗ[S] GS)
    (u v w : HS) : GS :=
  LYGS.triple (T₁ u) (T₁ v) (T₁ w) -
    T₁ (actS.derivOp (T₁ u) (T₁ v) w + actS.theta (T₁ v) (T₁ w) u -
      actS.theta (T₁ u) (T₁ w) v)
private theorem rboBinaryDefect_linear_comb (actS : LieYamaguti.Action LYGS LYHS)
    (T₀ T₁ : HS →ₗ[S] GS) (s : S) (u v : HS) :
    rboBinaryDefect actS (T₀ + s • T₁) u v = rboBinaryDefect actS T₀ u v +
      s • linBinTerm actS T₀ T₁ u v + (s * s) • quadBinTerm actS T₁ u v := by
  simp only [rboBinaryDefect_apply, linBinTerm, quadBinTerm, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]; abel
private theorem rboTernaryDefect_linear_comb (actS : LieYamaguti.Action LYGS LYHS)
    (T₀ T₁ : HS →ₗ[S] GS) (s : S) (u v w : HS) :
    rboTernaryDefect actS (T₀ + s • T₁) u v w = rboTernaryDefect actS T₀ u v w +
      s • linTriTerm actS T₀ T₁ u v w + (s * s) • quadTriTerm actS T₀ T₁ u v w +
      (s * s * s) • cubicTriTerm actS T₁ u v w := by
  simp only [rboTernaryDefect_apply, linTriTerm, quadTriTerm, cubicTriTerm, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, mul_assoc]
  abel
end DefectPoly

private theorem rboBinaryDefect_polyLinearMap_inl (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) (u v : H) :
    rboBinaryDefect (baseChangeAction R[X] act) (polyLinearMap R T 𝔗) (inl u) (inl v) =
      inl (rboBinaryDefect act T u v) + (Polynomial.X : R[X]) • inl (linBinTerm act T 𝔗 u v) +
        (Polynomial.X : R[X]) ^ 2 • inl (quadBinTerm act 𝔗 u v) := by
  rw [polyLinearMap_def, rboBinaryDefect_linear_comb]
  simp only [rboBinaryDefect_apply, linBinTerm, quadBinTerm, map_add, map_sub,
    baseChangeLinear_inl, BaseChangeYamaguti.baseChangeAlgebra_bracket_inl,
    BaseChangeYamaguti.baseChangeAction_rho_inl, inl_add, inl_sub, sq]

private theorem rboTernaryDefect_polyLinearMap_inl (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) (u v w : H) :
    rboTernaryDefect (baseChangeAction R[X] act) (polyLinearMap R T 𝔗)
        (inl u) (inl v) (inl w) =
      inl (rboTernaryDefect act T u v w) + (Polynomial.X : R[X]) • inl (linTriTerm act T 𝔗 u v w) +
        (Polynomial.X : R[X]) ^ 2 • inl (quadTriTerm act T 𝔗 u v w) +
        (Polynomial.X : R[X]) ^ 3 • inl (cubicTriTerm act 𝔗 u v w) := by
  rw [polyLinearMap_def, rboTernaryDefect_linear_comb]
  simp only [rboTernaryDefect_apply, linTriTerm, quadTriTerm, cubicTriTerm, map_add, map_sub,
    baseChangeLinear_inl, BaseChangeYamaguti.baseChangeAlgebra_triple_inl,
    BaseChangeYamaguti.baseChangeAction_derivOp_inl, BaseChangeYamaguti.baseChangeAction_theta_inl,
    inl_add, inl_sub, show (Polynomial.X : R[X]) ^ 2 = Polynomial.X * Polynomial.X from sq _,
    show (Polynomial.X : R[X]) ^ 3 = Polynomial.X * Polynomial.X * Polynomial.X by ring]

/-- Over any commutative ring `R` with `2` invertible, `T + X • 𝔗` is a polynomial weight-`1`
relative Rota–Baxter operator iff `𝔗` is a `1`-cocycle, `𝔗` is a weight-`0` relative Rota–Baxter
operator, and the quadratic ternary cross-term vanishes. -/
theorem generatesPolyLinearDeformation_iff_cocycle_and_quadratic [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T) :
    GeneratesPolyLinearDeformation act T 𝔗 ↔
      rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1 ∧ IsRelativeRotaBaxterOp act 0 𝔗 ∧
      (∀ u v w : H, LYG.triple (T u) (𝔗 v) (𝔗 w) + LYG.triple (𝔗 u) (T v) (𝔗 w) +
        LYG.triple (𝔗 u) (𝔗 v) (T w) =
        T (act.derivOp (𝔗 u) (𝔗 v) w + act.theta (𝔗 v) (𝔗 w) u -
          act.theta (𝔗 u) (𝔗 w) v) +
          𝔗 (act.derivOp (𝔗 u) (T v) w + act.derivOp (T u) (𝔗 v) w +
            act.theta (𝔗 v) (T w) u + act.theta (T v) (𝔗 w) u -
            act.theta (𝔗 u) (T w) v - act.theta (T u) (𝔗 w) v)) := by
  have hTd := (isRelativeRotaBaxterOp_one_iff_defect act T).mp hT
  rw [generatesPolyLinearDeformation_iff, rboLinearCocycle_mem_cocycles_iff,
    isRelativeRotaBaxterOp_iff]
  simp only [zero_smul, add_zero, mul_zero]
  constructor
  · rintro ⟨hbin, htri⟩
    have hb := fun k u v ↦ by
      have hc := congrArg (polyCoeffVal k) (hbin u v)
      rwa [rboBinaryDefect_polyLinearMap_inl, hTd.1 u v, inl_zero, zero_add] at hc
    have ht := fun k u v w ↦ by
      have hc := congrArg (polyCoeffVal k) (htri u v w)
      rwa [rboTernaryDefect_polyLinearMap_inl, hTd.2 u v w, inl_zero, zero_add] at hc
    refine ⟨⟨fun u v ↦ (by simpa using hb 1 u v : linBinTerm act T 𝔗 u v = 0),
      fun u v w ↦ (by simpa using ht 1 u v w : linTriTerm act T 𝔗 u v w = 0)⟩,
      ⟨fun u v ↦ sub_eq_zero.mp (by simpa using hb 2 u v : quadBinTerm act 𝔗 u v = 0),
       fun u v w ↦ sub_eq_zero.mp (by simpa using ht 3 u v w : cubicTriTerm act 𝔗 u v w = 0)⟩,
      fun u v w ↦ sub_eq_zero.mp (by
        simpa [quadTriTerm, sub_add_eq_sub_sub] using
          (by simpa using ht 2 u v w : quadTriTerm act T 𝔗 u v w = 0))⟩
  · rintro ⟨⟨hlinB, hlinT⟩, ⟨hquadB, hcubT⟩, hquadT⟩
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · rw [rboBinaryDefect_polyLinearMap_inl, hTd.1 u v,
        show linBinTerm act T 𝔗 u v = 0 from hlinB u v,
        show quadBinTerm act 𝔗 u v = 0 from sub_eq_zero.mpr (hquadB u v)]; simp
    · rw [rboTernaryDefect_polyLinearMap_inl, hTd.2 u v w,
        show linTriTerm act T 𝔗 u v w = 0 from hlinT u v w,
        show quadTriTerm act T 𝔗 u v w = 0 from by
          simpa [quadTriTerm, sub_add_eq_sub_sub] using sub_eq_zero.mpr (hquadT u v w),
        show cubicTriTerm act 𝔗 u v w = 0 from sub_eq_zero.mpr (hcubT u v w)]; simp

/-- Every generator `𝔗` of a polynomial linear deformation over `R` is a `1`-cocycle. -/
theorem generatesPolyLinearDeformation_mem_cocycles [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (hdef : GeneratesPolyLinearDeformation act T 𝔗) :
    rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1 :=
  ((generatesPolyLinearDeformation_iff_cocycle_and_quadratic act T 𝔗 hT).mp hdef).1

/-- Every generator `𝔗` of a scalar linear deformation over `R` is a degree-`1` cocycle in
`rboCocycles act T hT 1` whenever `G` is `6`-torsion-free, proved via `t = 1, -1, 2`. -/
theorem generatesLinearDeformation_mem_cocycles [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (h6 : ∀ g : G, 6 • g = 0 → g = 0) (hdef : GeneratesLinearDeformation act T 𝔗) :
    rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1 := by
  have hTd := (isRelativeRotaBaxterOp_one_iff_defect act T).mp hT
  rw [rboLinearCocycle_mem_cocycles_iff]
  refine ⟨fun u v ↦ h6 _ ?_, fun u v w ↦ h6 _ ?_⟩
  · have h1 := ((isRelativeRotaBaxterOp_one_iff_defect act _).mp (hdef 1)).1 u v
    have hm1 := ((isRelativeRotaBaxterOp_one_iff_defect act _).mp (hdef (-1))).1 u v
    rw [rboBinaryDefect_linear_comb, hTd.1 u v, zero_add] at h1 hm1
    simp only [one_smul, one_mul, neg_smul, mul_neg, neg_mul, neg_neg] at h1 hm1
    have h6eq : 6 • linBinTerm act T 𝔗 u v = 0 := by
      calc 6 • linBinTerm act T 𝔗 u v
          = 3 • (linBinTerm act T 𝔗 u v + quadBinTerm act 𝔗 u v) -
              3 • (-linBinTerm act T 𝔗 u v + quadBinTerm act 𝔗 u v) := by
            simp only [smul_add, smul_neg]; abel
        _ = 0 := by rw [h1, hm1, smul_zero, sub_self]
    simpa [linBinTerm] using h6eq
  · have h1 := ((isRelativeRotaBaxterOp_one_iff_defect act _).mp (hdef 1)).2 u v w
    have hm1 := ((isRelativeRotaBaxterOp_one_iff_defect act _).mp (hdef (-1))).2 u v w
    have h2 := ((isRelativeRotaBaxterOp_one_iff_defect act _).mp (hdef 2)).2 u v w
    rw [rboTernaryDefect_linear_comb, hTd.2 u v w, zero_add] at h1 hm1 h2
    simp only [one_smul, one_mul, neg_smul, mul_neg, neg_mul, neg_neg] at h1 hm1
    have h8c : (2 : R) * 2 * 2 = ((8 : ℕ) : R) := by norm_num
    have h4c : (2 : R) * 2 = ((4 : ℕ) : R) := by norm_num
    have h2c : (2 : R) = ((2 : ℕ) : R) := by norm_num
    rw [h8c, h4c, h2c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul] at h2
    have h6eq : 6 • linTriTerm act T 𝔗 u v w = 0 := by
      calc 6 • linTriTerm act T 𝔗 u v w
          = 6 • (linTriTerm act T 𝔗 u v w + quadTriTerm act T 𝔗 u v w +
              cubicTriTerm act 𝔗 u v w) -
            2 • (-linTriTerm act T 𝔗 u v w + quadTriTerm act T 𝔗 u v w +
              -cubicTriTerm act 𝔗 u v w) -
            (2 • linTriTerm act T 𝔗 u v w + 4 • quadTriTerm act T 𝔗 u v w +
              8 • cubicTriTerm act 𝔗 u v w) := by simp only [smul_add, smul_neg]; abel
        _ = 0 := by rw [h1, hm1, h2]; simp only [smul_zero, sub_self]
    simpa [linTriTerm] using h6eq

/-- Torsion-free corollary of `generatesLinearDeformation_mem_cocycles`. -/
theorem generatesLinearDeformation_mem_cocycles_of_isAddTorsionFree [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    [IsAddTorsionFree G] (hdef : GeneratesLinearDeformation act T 𝔗) :
    rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1 :=
  generatesLinearDeformation_mem_cocycles act T 𝔗 hT
    (fun _ hg ↦ (nsmul_eq_zero_iff_right (by decide)).mp hg) hdef

end LinearDeformations

/-- Characteristic-zero field corollary of `generatesLinearDeformation_mem_cocycles`. -/
theorem generatesLinearDeformation_mem_cocycles_of_charZero
    {K : Type u} {G : Type v} {H : Type w} [Field K] [CharZero K] [AddCommGroup G] [Module K G]
    [AddCommGroup H] [Module K H] {LYG : LieYamaguti.Algebra K G} {LYH : LieYamaguti.Algebra K H}
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[K] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (hdef : GeneratesLinearDeformation act T 𝔗) :
    rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1 :=
  generatesLinearDeformation_mem_cocycles act T 𝔗 hT
    (fun g hg ↦ by
      have hgK : ((6 : ℕ) : K) • g = 0 := by rwa [Nat.cast_smul_eq_nsmul]
      exact (smul_eq_zero.mp hgK).resolve_left (by norm_num)) hdef

private theorem eq_zero_of_two_nsmul (R : Type u) [CommRing R] [Invertible (2 : R)]
    {G : Type v} [AddCommGroup G] [Module R G] {g : G} (hg : 2 • g = 0) : g = 0 := by
  have h2 : (2 : R) • g = 0 := by
    rwa [← Nat.cast_smul_eq_nsmul R 2 g, Nat.cast_ofNat] at hg
  calc
    g = (⅟(2 : R) * (2 : R)) • g := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • g) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-! ### 3. Equivalence and triviality of linear deformations -/

section LinearDeformationEquiv

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Equivalence of scalar linear deformations `T + t • 𝔗₁` and `T + t • 𝔗₂`. -/
def LinearDeformationEquiv [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗₁ 𝔗₂ : H →ₗ[R] G) : Prop :=
  ∃ X : LeftLeibnizWedge LYG, ∀ t : R, ∃ φ : RBOHom act (T + t • 𝔗₂) (T + t • 𝔗₁),
    φ.psiG.toLinearMap = LinearMap.id + t • LYG.liftLeftDeriv X ∧
    φ.psiH.toLinearMap = LinearMap.id + t • act.toRepresentation.liftDerivOp X

theorem linearDeformationEquiv_def [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗₁ 𝔗₂ : H →ₗ[R] G) :
    LinearDeformationEquiv act T 𝔗₁ 𝔗₂ ↔
      ∃ X : LeftLeibnizWedge LYG, ∀ t : R, ∃ φ : RBOHom act (T + t • 𝔗₂) (T + t • 𝔗₁),
        φ.psiG.toLinearMap = LinearMap.id + t • LYG.liftLeftDeriv X ∧
        φ.psiH.toLinearMap = LinearMap.id + t • act.toRepresentation.liftDerivOp X := by rfl

/-- Equivalence of polynomial linear deformations `T + X • 𝔗₁` and `T + X • 𝔗₂` over `R[X]`. -/
def LinearDeformationPolyEquiv [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗₁ 𝔗₂ : H →ₗ[R] G) : Prop :=
  ∃ X : LeftLeibnizWedge LYG,
    ∃ φ : RBOHom (baseChangeAction R[X] act) (polyLinearMap R T 𝔗₂) (polyLinearMap R T 𝔗₁),
      φ.psiG.toLinearMap =
        LinearMap.id + (Polynomial.X : R[X]) • baseChangeLinear (LYG.liftLeftDeriv X) ∧
      φ.psiH.toLinearMap =
        LinearMap.id +
          (Polynomial.X : R[X]) • baseChangeLinear (act.toRepresentation.liftDerivOp X)

theorem linearDeformationPolyEquiv_def [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗₁ 𝔗₂ : H →ₗ[R] G) :
    LinearDeformationPolyEquiv act T 𝔗₁ 𝔗₂ ↔
      ∃ X : LeftLeibnizWedge LYG,
        ∃ φ : RBOHom (baseChangeAction R[X] act) (polyLinearMap R T 𝔗₂) (polyLinearMap R T 𝔗₁),
          φ.psiG.toLinearMap =
            LinearMap.id + (Polynomial.X : R[X]) • baseChangeLinear (LYG.liftLeftDeriv X) ∧
          φ.psiH.toLinearMap =
            LinearMap.id + (Polynomial.X : R[X]) •
              baseChangeLinear (act.toRepresentation.liftDerivOp X) := by rfl

/-- A scalar linear deformation `T + t • 𝔗` is trivial if it is equivalent to `T`. -/
def IsTrivialLinearDeformation [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) : Prop :=
  LinearDeformationEquiv act T 𝔗 0

theorem isTrivialLinearDeformation_def [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) :
    IsTrivialLinearDeformation act T 𝔗 ↔ LinearDeformationEquiv act T 𝔗 0 := by rfl

/-- A polynomial linear deformation `T + X • 𝔗` is trivial if it is polynomial-equivalent to `T`.
-/
def IsTrivialPolyLinearDeformation [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) : Prop :=
  LinearDeformationPolyEquiv act T 𝔗 0

theorem isTrivialPolyLinearDeformation_def [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) :
    IsTrivialPolyLinearDeformation act T 𝔗 ↔ LinearDeformationPolyEquiv act T 𝔗 0 := by rfl

/-- Reflexivity of `LinearDeformationEquiv`. -/
theorem linearDeformationEquiv_refl [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) :
    LinearDeformationEquiv act T 𝔗 𝔗 :=
  ⟨0, fun t ↦ ⟨RBOHom.id act (T + t • 𝔗),
    by rw [map_zero, smul_zero, add_zero, RBOHom.id_psiG, LieYamaguti.Hom.toLinearMap_id],
    by rw [map_zero, smul_zero, add_zero, RBOHom.id_psiH, LieYamaguti.Hom.toLinearMap_id]⟩⟩

/-- Reflexivity of `LinearDeformationPolyEquiv`. -/
theorem linearDeformationPolyEquiv_refl [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T 𝔗 : H →ₗ[R] G) :
    LinearDeformationPolyEquiv act T 𝔗 𝔗 :=
  ⟨0, RBOHom.id (baseChangeAction R[X] act) (polyLinearMap R T 𝔗),
    by
      rw [map_zero, BaseChangeYamaguti.baseChangeLinear_zero, smul_zero, add_zero, RBOHom.id_psiG,
        LieYamaguti.Hom.toLinearMap_id],
    by
      rw [map_zero, BaseChangeYamaguti.baseChangeLinear_zero, smul_zero, add_zero, RBOHom.id_psiH,
        LieYamaguti.Hom.toLinearMap_id]⟩

/-! ### 4. Cohomological invariance -/

private theorem sub_eq_zeroCoboundary_of_pointwise [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (X : LeftLeibnizWedge LYG)
    (hpt : ∀ v : H,
      𝔗₂ v - 𝔗₁ v = T (act.toRepresentation.liftDerivOp X v) - LYG.liftLeftDeriv X (T v)) :
    𝔗₂ - 𝔗₁ = LieYamaguti.Cochain.oneEquiv R H G (rboZeroCoboundary act T X.val) ∧
      rboLinearCocycle act T hT 𝔗₂ - rboLinearCocycle act T hT 𝔗₁ =
        rboCoboundary act T hT 0 ((RBOCochain.zeroEquiv act T hT).symm X.val) := by
  refine ⟨LinearMap.ext fun v ↦ ?_,
    (RBOCochain.oneEquiv act T hT).injective <| LinearMap.ext fun v ↦ ?_⟩
  · exact (hpt v).trans (oneEquiv_rboZeroCoboundary_apply act T X.val v).symm
  · rw [← rboLinearCocycle_sub, oneEquiv_rboLinearCocycle, rboOneEquiv_rboCoboundary_zero_apply]
    exact hpt v

/-- Polynomial equivalence of `𝔗₁` and `𝔗₂` places `𝔗₂ - 𝔗₁` in `im ∂^0`. -/
theorem linearDeformationPolyEquiv_sub_eq_zeroCoboundary [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (heq : LinearDeformationPolyEquiv act T 𝔗₁ 𝔗₂) :
    ∃ X : ⋀[R]^2 G,
      𝔗₂ - 𝔗₁ = LieYamaguti.Cochain.oneEquiv R H G (rboZeroCoboundary act T X) ∧
      rboLinearCocycle act T hT 𝔗₂ - rboLinearCocycle act T hT 𝔗₁ =
        rboCoboundary act T hT 0 ((RBOCochain.zeroEquiv act T hT).symm X) := by
  rcases heq with ⟨X, φ, hG, hH⟩
  refine ⟨X.val, sub_eq_zeroCoboundary_of_pointwise act T 𝔗₁ 𝔗₂ hT X fun v ↦ ?_⟩
  have hG1 := DFunLike.congr_fun hG (polyLinearMap R T 𝔗₂ (inl v))
  have hH1 := DFunLike.congr_fun hH (inl v)
  have hcomm := φ.comm_op_apply (inl v)
  change φ.psiG.toLinearMap (polyLinearMap R T 𝔗₂ (inl v)) =
    (polyLinearMap R T 𝔗₁) (φ.psiH.toLinearMap (inl v)) at hcomm
  rw [hG1, hH1] at hcomm
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, polyLinearMap_inl,
    map_add, map_smul, baseChangeLinear_inl, smul_add, smul_smul] at hcomm
  have hc1 := congrArg (polyCoeffVal 1) hcomm
  simp only [← sq, polyCoeffVal_add, polyCoeffVal_inl, polyCoeffVal_X_smul_inl,
    polyCoeffVal_X_pow_smul_inl] at hc1
  norm_num at hc1
  rw [add_comm _ (𝔗₂ v), add_comm (𝔗₁ v)] at hc1
  exact sub_eq_sub_iff_add_eq_add.mpr hc1

/-- Scalar equivalence of `𝔗₁` and `𝔗₂` places `𝔗₂ - 𝔗₁` in `im ∂^0`. -/
theorem linearDeformationEquiv_sub_eq_zeroCoboundary [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T) (heq : LinearDeformationEquiv act T 𝔗₁ 𝔗₂) :
    ∃ X : ⋀[R]^2 G,
      𝔗₂ - 𝔗₁ = LieYamaguti.Cochain.oneEquiv R H G (rboZeroCoboundary act T X) ∧
      rboLinearCocycle act T hT 𝔗₂ - rboLinearCocycle act T hT 𝔗₁ =
        rboCoboundary act T hT 0 ((RBOCochain.zeroEquiv act T hT).symm X) := by
  rcases heq with ⟨X, hX⟩
  refine ⟨X.val, sub_eq_zeroCoboundary_of_pointwise act T 𝔗₁ 𝔗₂ hT X fun v ↦ ?_⟩
  have hrel : ∀ t : R,
      t • (𝔗₂ v - 𝔗₁ v - (T (act.toRepresentation.liftDerivOp X v) - LYG.liftLeftDeriv X (T v))) +
        (t * t) • (LYG.liftLeftDeriv X (𝔗₂ v) - 𝔗₁ (act.toRepresentation.liftDerivOp X v)) =
        0 := fun t ↦ by
    rcases hX t with ⟨φ, hG, hH⟩
    have hG1 := DFunLike.congr_fun hG ((T + t • 𝔗₂) v)
    have hH1 := DFunLike.congr_fun hH v
    have hcomm := φ.comm_op_apply v
    change φ.psiG.toLinearMap ((T + t • 𝔗₂) v) = (T + t • 𝔗₁) (φ.psiH.toLinearMap v) at hcomm
    rw [hG1, hH1] at hcomm
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_add, map_smul,
      smul_add, smul_smul] at hcomm
    calc _ = (T v + t • LYG.liftLeftDeriv X (T v) +
              (t • 𝔗₂ v + (t * t) • LYG.liftLeftDeriv X (𝔗₂ v))) -
            (T v + t • 𝔗₁ v +
              (t • T (act.toRepresentation.liftDerivOp X v) +
                (t * t) • 𝔗₁ (act.toRepresentation.liftDerivOp X v))) := by
          simp only [smul_sub]; abel
      _ = 0 := sub_eq_zero.mpr hcomm
  have h1 := hrel 1; have hm1 := hrel (-1)
  simp only [one_smul, one_mul, neg_smul, mul_neg, neg_mul, neg_neg] at h1 hm1
  have h2eq :
      2 • (𝔗₂ v - 𝔗₁ v -
        (T (act.toRepresentation.liftDerivOp X v) - LYG.liftLeftDeriv X (T v))) = 0 := by
    have hcomb := congrArg₂ (· - ·) h1 hm1
    simp only [sub_zero] at hcomb; rw [← hcomb, two_nsmul]; abel
  exact sub_eq_zero.mp (eq_zero_of_two_nsmul R h2eq)

/-- Cocycle form of cohomological invariance for polynomial equivalence. -/
theorem linearDeformationPolyEquiv_cohomology_eq_of_mem_cocycles [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T)
    (hc₁ : rboLinearCocycle act T hT 𝔗₁ ∈ rboCocycles act T hT 1)
    (hc₂ : rboLinearCocycle act T hT 𝔗₂ ∈ rboCocycles act T hT 1)
    (heq : LinearDeformationPolyEquiv act T 𝔗₁ 𝔗₂) :
    mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗₁, hc₁⟩ =
      mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗₂, hc₂⟩ := by
  rcases linearDeformationPolyEquiv_sub_eq_zeroCoboundary act T 𝔗₁ 𝔗₂ hT heq with ⟨X, _, hc⟩
  symm; rw [mkRBOCohomology_eq_iff, mem_rboCoboundaries_succ_iff]
  exact ⟨(RBOCochain.zeroEquiv act T hT).symm X, hc.symm⟩

/-- Equivalent polynomial linear deformations have the same class in `RBOCohomology act T hT 1`. -/
theorem linearDeformationPolyEquiv_cohomology_eq [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T)
    (h₁ : GeneratesPolyLinearDeformation act T 𝔗₁)
    (h₂ : GeneratesPolyLinearDeformation act T 𝔗₂)
    (heq : LinearDeformationPolyEquiv act T 𝔗₁ 𝔗₂) :
    mkRBOCohomology act T hT 1
        ⟨rboLinearCocycle act T hT 𝔗₁,
          generatesPolyLinearDeformation_mem_cocycles act T 𝔗₁ hT h₁⟩ =
      mkRBOCohomology act T hT 1
        ⟨rboLinearCocycle act T hT 𝔗₂,
          generatesPolyLinearDeformation_mem_cocycles act T 𝔗₂ hT h₂⟩ :=
  linearDeformationPolyEquiv_cohomology_eq_of_mem_cocycles act T 𝔗₁ 𝔗₂ hT _ _ heq

/-- Equivalent `1`-cocycles have the same class in `RBOCohomology act T hT 1`. -/
theorem linearDeformationEquiv_cohomology_eq [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T)
    (hc₁ : rboLinearCocycle act T hT 𝔗₁ ∈ rboCocycles act T hT 1)
    (hc₂ : rboLinearCocycle act T hT 𝔗₂ ∈ rboCocycles act T hT 1)
    (heq : LinearDeformationEquiv act T 𝔗₁ 𝔗₂) :
    mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗₁, hc₁⟩ =
      mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗₂, hc₂⟩ := by
  rcases linearDeformationEquiv_sub_eq_zeroCoboundary act T 𝔗₁ 𝔗₂ hT heq with ⟨X, _, hc⟩
  symm; rw [mkRBOCohomology_eq_iff, mem_rboCoboundaries_succ_iff]
  exact ⟨(RBOCochain.zeroEquiv act T hT).symm X, hc.symm⟩

/-- Equivalent scalar linear deformations have the same class in `RBOCohomology act T hT 1` when
`G` is `6`-torsion-free. -/
theorem linearDeformationEquiv_cohomology_eq_of_generates [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G)
    (hT : IsRelativeRotaBaxterOp act 1 T)
    (h6 : ∀ g : G, 6 • g = 0 → g = 0) (h₁ : GeneratesLinearDeformation act T 𝔗₁)
    (h₂ : GeneratesLinearDeformation act T 𝔗₂) (heq : LinearDeformationEquiv act T 𝔗₁ 𝔗₂) :
    mkRBOCohomology act T hT 1
        ⟨rboLinearCocycle act T hT 𝔗₁,
          generatesLinearDeformation_mem_cocycles act T 𝔗₁ hT h6 h₁⟩ =
      mkRBOCohomology act T hT 1
        ⟨rboLinearCocycle act T hT 𝔗₂,
          generatesLinearDeformation_mem_cocycles act T 𝔗₂ hT h6 h₂⟩ :=
  linearDeformationEquiv_cohomology_eq act T 𝔗₁ 𝔗₂ hT _ _ heq

private theorem cohomology_eq_zero_of_eq_zero_cocycle [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    {hc : rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1}
    (h : ∀ hz : rboLinearCocycle act T hT (0 : H →ₗ[R] G) ∈ rboCocycles act T hT 1,
      mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗, hc⟩ =
        mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 0, hz⟩) :
    mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗, hc⟩ = 0 := by
  have hz : rboLinearCocycle act T hT (0 : H →ₗ[R] G) ∈ rboCocycles act T hT 1 := by
    rw [rboLinearCocycle_zero]; exact Submodule.zero_mem _
  have heq := h hz
  rwa [show (⟨rboLinearCocycle act T hT 0, hz⟩ : rboCocycles act T hT 1) = 0 from
    Subtype.ext (rboLinearCocycle_zero act T hT), map_zero] at heq

/-- Trivial polynomial linear deformations vanish in `RBOCohomology act T hT 1` (cocycle form). -/
theorem isTrivialPolyLinearDeformation_cohomology_eq_zero_of_mem_cocycles [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (hc : rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1)
    (htriv : IsTrivialPolyLinearDeformation act T 𝔗) :
    mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗, hc⟩ = 0 :=
  cohomology_eq_zero_of_eq_zero_cocycle act T 𝔗 hT fun hz ↦
    linearDeformationPolyEquiv_cohomology_eq_of_mem_cocycles act T 𝔗 0 hT hc hz htriv

/-- Trivial polynomial linear deformations vanish in `RBOCohomology act T hT 1`. -/
theorem isTrivialPolyLinearDeformation_cohomology_eq_zero [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (hdef : GeneratesPolyLinearDeformation act T 𝔗)
    (htriv : IsTrivialPolyLinearDeformation act T 𝔗) :
    mkRBOCohomology act T hT 1
        ⟨rboLinearCocycle act T hT 𝔗,
          generatesPolyLinearDeformation_mem_cocycles act T 𝔗 hT hdef⟩ = 0 :=
  isTrivialPolyLinearDeformation_cohomology_eq_zero_of_mem_cocycles act T 𝔗 hT _ htriv

/-- Trivial scalar linear deformations vanish in `RBOCohomology act T hT 1`. -/
theorem isTrivialLinearDeformation_cohomology_eq_zero [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (hc : rboLinearCocycle act T hT 𝔗 ∈ rboCocycles act T hT 1)
    (htriv : IsTrivialLinearDeformation act T 𝔗) :
    mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT 𝔗, hc⟩ = 0 :=
  cohomology_eq_zero_of_eq_zero_cocycle act T 𝔗 hT fun hz ↦
    linearDeformationEquiv_cohomology_eq act T 𝔗 0 hT hc hz htriv

/-- Trivial scalar linear deformations starting from `GeneratesLinearDeformation` vanish in
`RBOCohomology act T hT 1` when `G` is `6`-torsion-free. -/
theorem isTrivialLinearDeformation_cohomology_eq_zero_of_generates [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) (hT : IsRelativeRotaBaxterOp act 1 T)
    (h6 : ∀ g : G, 6 • g = 0 → g = 0)
    (hdef : GeneratesLinearDeformation act T 𝔗) (htriv : IsTrivialLinearDeformation act T 𝔗) :
    mkRBOCohomology act T hT 1
        ⟨rboLinearCocycle act T hT 𝔗,
          generatesLinearDeformation_mem_cocycles act T 𝔗 hT h6 hdef⟩ = 0 :=
  isTrivialLinearDeformation_cohomology_eq_zero act T 𝔗 hT _ htriv

end LinearDeformationEquiv

/-! ### 5. Non-vacuity witness on `LieYamaguti.FourDimNonLie ℚ` -/

section FourDimLinearDeformationWitness

/-- Linear map `x ↦ ⟨x.c₂, 0, 0, 0⟩` on `LieYamaguti.FourDimNonLie ℚ`. -/
def fourDimLinearDefOp : FourDimNonLie ℚ →ₗ[ℚ] FourDimNonLie ℚ where
  toFun x := ⟨x.c₂, 0, 0, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem fourDimLinearDefOp_apply (x : FourDimNonLie ℚ) :
    fourDimLinearDefOp x = ⟨x.c₂, 0, 0, 0⟩ := by rfl

/-- Non-vacuity witness on `FourDimNonLie ℚ`: `fourDimLinearDefOp` generates a nontrivial scalar
and polynomial linear deformation of `fourDimProjectionRBO ℚ` with nonzero class in
`RBOCohomology`. -/
theorem fourDimLinearDef_witness :
    let act := fourDimSelfAction ℚ; let T := fourDimProjectionRBO ℚ
    let hT : IsRelativeRotaBaxterOp act 1 T := fourDimProjectionRBO_isRelativeRotaBaxterOp ℚ
    IsRelativeRotaBaxterOp act 1 T ∧ GeneratesLinearDeformation act T fourDimLinearDefOp ∧
      GeneratesPolyLinearDeformation act T fourDimLinearDefOp ∧
      (∃ hc : rboLinearCocycle act T hT fourDimLinearDefOp ∈ rboCocycles act T hT 1,
        mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT fourDimLinearDefOp, hc⟩ ≠ 0) ∧
      ¬ IsTrivialLinearDeformation act T fourDimLinearDefOp := by
  intro act T hT
  have hgen : GeneratesLinearDeformation act T fourDimLinearDefOp := by
    rw [generatesLinearDeformation_iff]
    refine ⟨fun t u v ↦ ?_, fun t u v w ↦ ?_⟩ <;>
      (ext <;> simp [act, T, fourDimLinearDefOp])
  have hc : rboLinearCocycle act T hT fourDimLinearDefOp ∈ rboCocycles act T hT 1 :=
    generatesLinearDeformation_mem_cocycles_of_charZero act T fourDimLinearDefOp hT hgen
  have hpoly : GeneratesPolyLinearDeformation act T fourDimLinearDefOp := by
    rw [generatesPolyLinearDeformation_iff_cocycle_and_quadratic act T fourDimLinearDefOp hT]
    refine ⟨hc, (isRelativeRotaBaxterOp_iff _ _ _).mpr ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩,
      fun u v w ↦ ?_⟩ <;> (ext <;> simp [act, T, fourDimLinearDefOp])
  have hnz :
      mkRBOCohomology act T hT 1 ⟨rboLinearCocycle act T hT fourDimLinearDefOp, hc⟩ ≠ 0 := by
    rw [ne_eq, mkRBOCohomology_eq_zero_iff, mem_rboCoboundaries_succ_iff]
    rintro ⟨c₀, hc₀⟩
    have hc₁ := congrArg (fun c : RBOCochain act T hT 1 ↦
      (RBOCochain.oneEquiv act T hT c FourDimNonLie.e₂).c₁) hc₀
    rw [show c₀ = (RBOCochain.zeroEquiv act T hT).symm (RBOCochain.zeroEquiv act T hT c₀) from
        ((RBOCochain.zeroEquiv act T hT).symm_apply_apply c₀).symm,
      rboOneEquiv_rboCoboundary_zero_apply, oneEquiv_rboLinearCocycle] at hc₁
    set X : LeftLeibnizWedge (FourDimNonLie.algebra ℚ) := ⟨RBOCochain.zeroEquiv act T hT c₀⟩
    have hTrep : T (act.toRepresentation.liftDerivOp X FourDimNonLie.e₂) = 0 :=
      DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
        (f := T.comp (act.toRepresentation.liftDerivOp.flip FourDimNonLie.e₂)) (g := 0)
        fun x y ↦ by ext <;> simp [act, T]) X
    let c₁Map : FourDimNonLie ℚ →ₗ[ℚ] ℚ :=
      { toFun := (·.c₁), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hleft :
        ((FourDimNonLie.algebra ℚ).liftLeftDeriv X (T FourDimNonLie.e₂)).c₁ = 0 :=
      DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
        (f := c₁Map.comp ((FourDimNonLie.algebra ℚ).liftLeftDeriv.flip (T FourDimNonLie.e₂)))
        (g := 0) fun x y ↦ by simp [c₁Map, T]) X
    simp only [FourDimNonLie.sub_c₁, hTrep, FourDimNonLie.zero_c₁, hleft, sub_self,
      fourDimLinearDefOp_apply, FourDimNonLie.e₂_c₂] at hc₁
    norm_num at hc₁
  have hntriv : ¬ IsTrivialLinearDeformation act T fourDimLinearDefOp := fun htriv ↦
    hnz (isTrivialLinearDeformation_cohomology_eq_zero act T fourDimLinearDefOp hT hc htriv)
  exact ⟨hT, hgen, hpoly, ⟨hc, hnz⟩, hntriv⟩

end FourDimLinearDeformationWitness

end Papers.arxiv_2304_06324
