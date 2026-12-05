module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2301_00388.AutomorphismsW2Full
public import Papers.arxiv_2301_00388.AutomorphismsW2Char3
public import Papers.arxiv_2301_00388.MultiplicationW2FullChar3

import all Papers.arxiv_2301_00388.AutomorphismsW2Full
import all Papers.arxiv_2301_00388.KantorAlgebras
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2.3 (The Case $3R = 0$): Automorphisms of $W(2)_R$ in Characteristic $3$

Formalization of `main.tex` lines 1956–2078
(`\subsubsection{The case $3R=0$.}`) of *Conservative algebras of $2$-dimensional algebras, V*
(`arXiv:2301.00388v1`) by Ivan Kaygorodov, Dolores Martín Barquero, and Cándido Martín González,
proved under standard Lean axioms. Main declarations: `traceBilinRadical`,
`traceBilinRadicalImage`, `traceBilinRadical_image_aut_invariant`, `remark_gfurp`,
`w2FullChar3AutMat`, `w2FullChar3Aut`, `w2Full_char3_aut_rowMat_eq`,
`w2FullChar3AutEquivProdAff2`, `aff2ProdFunctor`, and `autFunctorW2FullIsoChar3`.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix
open NonAssocAlgebra hiding traceBilinRadical mem_traceBilinRadical_iff mul_mem_traceBilinRadical

/-! ### 1. Trace-orthogonal ideal invariance & Remark `\label{gfurp}` -/

/-- The two-sided trace orthogonal `{T ∈ S | ∀ U ∈ S, trace(T * U) = 0}` of a subalgebra
`S : Subalgebra R (Module.End R M)` over an arbitrary commutative ring `R`. -/
noncomputable def traceBilinRadical (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (S : Subalgebra R (Module.End R M)) : Submodule R S where
  carrier := {T : S | ∀ U : S, LinearMap.trace R M (T.1 * U.1) = 0}
  zero_mem' _ := by simp
  add_mem' h₁ h₂ U := by rw [Subalgebra.coe_add, add_mul, map_add, h₁ U, h₂ U, add_zero]
  smul_mem' r T h U := by rw [SetLike.val_smul, smul_mul_assoc, map_smul, h U, smul_zero]

theorem traceBilinRadical_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (S : Subalgebra R (Module.End R M)) : (traceBilinRadical R M S : Set S) =
      {T : S | ∀ U : S, LinearMap.trace R M (T.1 * U.1) = 0} := (rfl)

@[simp] theorem mem_traceBilinRadical_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {S : Subalgebra R (Module.End R M)} {T : S} :
    T ∈ traceBilinRadical R M S ↔ ∀ U : S, LinearMap.trace R M (T.1 * U.1) = 0 := Iff.rfl

/-- Over a field, `traceBilinRadical` agrees with `NonAssocAlgebra.traceBilinRadical`. -/
theorem traceBilinRadical_eq_nonAssocAlgebra {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (S : Subalgebra F (Module.End F M)) :
    traceBilinRadical F M S = NonAssocAlgebra.traceBilinRadical F M S := by
  ext T; rw [mem_traceBilinRadical_iff, NonAssocAlgebra.mem_traceBilinRadical_iff]

/-- `traceBilinRadical R M S` is a two-sided ideal of `S`. -/
theorem mul_mem_traceBilinRadical {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {S : Subalgebra R (Module.End R M)} (A T : S) (hT : T ∈ traceBilinRadical R M S) :
    A * T ∈ traceBilinRadical R M S ∧ T * A ∈ traceBilinRadical R M S :=
  ⟨fun U ↦ by rw [Subalgebra.coe_mul, mul_assoc, LinearMap.trace_mul_comm (R := R) A.1,
      mul_assoc]; exact hT (U * A),
   fun U ↦ by rw [Subalgebra.coe_mul, mul_assoc]; exact hT (A * U)⟩

section AutTraceInvariance

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

omit [IsScalarTower R A A] in
private theorem conj_mulLeft_eq (θ : NonUnitalAlgAut R A) (a : A) :
    θ.toEquiv.toLinearEquiv.conj (LinearMap.mulLeft R a) = LinearMap.mulLeft R (θ a) := by
  ext x; change θ (a * θ⁻¹ x) = θ a * x; rw [aut_map_mul, θ.apply_inv_apply]

omit [SMulCommClass R A A] in
private theorem conj_mulRight_eq (θ : NonUnitalAlgAut R A) (a : A) :
    θ.toEquiv.toLinearEquiv.conj (LinearMap.mulRight R a) = LinearMap.mulRight R (θ a) := by
  ext x; change θ (θ⁻¹ x * a) = x * θ a; rw [aut_map_mul, θ.apply_inv_apply]

omit [SMulCommClass R A A] [IsScalarTower R A A] in
private theorem conj_mul_eq (e : A ≃ₗ[R] A) (S T : Module.End R A) :
    e.conj (S * T) = e.conj S * e.conj T := by ext x; simp [mul_apply_eq_comp, e.symm_apply_apply]

/-- Conjugation by an `R`-algebra automorphism `θ` preserves `unitalMulAlg R A`. -/
theorem conj_mem_unitalMulAlg (θ : NonUnitalAlgAut R A) {T : Module.End R A}
    (hT : T ∈ unitalMulAlg R A) : θ.toEquiv.toLinearEquiv.conj T ∈ unitalMulAlg R A := by
  rw [unitalMulAlg_def] at hT; induction hT using Algebra.adjoin_induction with
  | mem _ hy =>
    rcases mem_mulGeneratorSet_iff.mp hy with ⟨a, rfl | rfl⟩
    · exact conj_mulLeft_eq θ a ▸ mulLeft_mem_unitalMulAlg (θ a)
    · exact conj_mulRight_eq θ a ▸ mulRight_mem_unitalMulAlg (θ a)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show θ.toEquiv.toLinearEquiv.conj 1 = 1 from
      LinearMap.ext fun _ ↦ by simp]; exact SMulMemClass.smul_mem r (one_mem _)
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [conj_mul_eq]; exact mul_mem ha hb

/-- Conjugation by an `R`-algebra automorphism `θ` preserves
`traceBilinRadical R A (unitalMulAlg R A)`. -/
theorem conj_mem_traceBilinRadical
    (θ : NonUnitalAlgAut R A) {T : unitalMulAlg R A}
    (hT : T ∈ traceBilinRadical R A (unitalMulAlg R A)) :
    (⟨θ.toEquiv.toLinearEquiv.conj T.1, conj_mem_unitalMulAlg θ T.2⟩ : unitalMulAlg R A) ∈
      traceBilinRadical R A (unitalMulAlg R A) := fun U ↦ by
  let e := θ.toEquiv.toLinearEquiv
  rw [← show e.conj (T.1 * e.symm.conj U.1) = e.conj T.1 * U.1 by
    rw [conj_mul_eq]; congr 1; ext x; simp, LinearMap.trace_conj' _ e]
  exact hT ⟨e.symm.conj U.1, conj_mem_unitalMulAlg θ⁻¹ U.2⟩

variable (R A) in
/-- Two-sided ideal `M^⊥ · A` spanned by images of `traceBilinRadical R A (unitalMulAlg R A)`. -/
noncomputable def traceBilinRadicalImage : Submodule R A :=
  Submodule.span R {y : A | ∃ T ∈ traceBilinRadical R A (unitalMulAlg R A), ∃ a : A, T.1 a = y}

theorem traceBilinRadicalImage_def : traceBilinRadicalImage R A = Submodule.span R
    {y : A | ∃ T ∈ traceBilinRadical R A (unitalMulAlg R A), ∃ a : A, T.1 a = y} := (rfl)

/-- `traceBilinRadicalImage R A` is a two-sided ideal submodule of `A`. -/
theorem traceBilinRadicalImage_isTwoSidedIdeal :
    IsTwoSidedIdealSubmodule R (traceBilinRadicalImage R A) := by
  refine ⟨fun b y hy ↦ ?_, fun y hy b ↦ ?_⟩ <;> induction hy using Submodule.span_induction with
    | mem _ h => rcases h with ⟨T, hT, a, rfl⟩; first
      | exact Submodule.subset_span ⟨⟨LinearMap.mulLeft R b, mulLeft_mem_unitalMulAlg b⟩ * T,
          (mul_mem_traceBilinRadical _ T hT).1, a, rfl⟩
      | exact Submodule.subset_span ⟨⟨LinearMap.mulRight R b, mulRight_mem_unitalMulAlg b⟩ * T,
          (mul_mem_traceBilinRadical _ T hT).1, a, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      first | rw [mul_add]; exact add_mem h₁ h₂ | rw [add_mul]; exact add_mem h₁ h₂
    | smul r _ _ h => first
      | rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
      | rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- Generating-set membership invariance of `M^⊥ · A` under any `R`-algebra automorphism `θ`. -/
theorem traceBilinRadical_image_mem_aut_iff
    (θ : NonUnitalAlgAut R A) (y : A) :
    (∃ T ∈ traceBilinRadical R A (unitalMulAlg R A), ∃ a : A, T.1 a = θ y) ↔
      (∃ T ∈ traceBilinRadical R A (unitalMulAlg R A), ∃ a : A, T.1 a = y) := by
  have step (φ : NonUnitalAlgAut R A) (z : A) :
      (∃ T ∈ traceBilinRadical R A (unitalMulAlg R A), ∃ a : A, T.1 a = z) →
        ∃ T ∈ traceBilinRadical R A (unitalMulAlg R A), ∃ a : A, T.1 a = φ z := by
    rintro ⟨T, hT, a, rfl⟩
    exact ⟨⟨_, conj_mem_unitalMulAlg φ T.2⟩, conj_mem_traceBilinRadical φ hT, φ a,
      by change φ (T.1 (φ⁻¹ (φ a))) = _; rw [φ.inv_apply_apply]⟩
  exact ⟨fun h ↦ by simpa only [θ.inv_apply_apply] using step θ⁻¹ (θ y) h, step θ y⟩

/-- The two-sided trace-orthogonal ideal `traceBilinRadicalImage R A` is invariant under every
`R`-algebra automorphism `θ`. -/
theorem traceBilinRadical_image_aut_invariant
    (θ : NonUnitalAlgAut R A) :
    Submodule.map (θ.toEquiv.toLinearEquiv : A →ₗ[R] A) (traceBilinRadicalImage R A) =
      traceBilinRadicalImage R A := by
  have hsub (φ : NonUnitalAlgAut R A) : Submodule.map (φ.toEquiv.toLinearEquiv : A →ₗ[R] A)
      (traceBilinRadicalImage R A) ≤ traceBilinRadicalImage R A := by
    rw [traceBilinRadicalImage_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨T, hT, a, rfl⟩, rfl⟩; exact Submodule.subset_span <|
      (traceBilinRadical_image_mem_aut_iff φ (T.1 a)).mpr ⟨T, hT, a, rfl⟩
  exact le_antisymm (hsub θ) fun y hy ↦ Submodule.mem_map.mpr
    ⟨θ⁻¹ y, hsub θ⁻¹ (Submodule.mem_map.mpr ⟨y, hy, rfl⟩), θ.apply_inv_apply y⟩

end AutTraceInvariance

section RemarkGfurp

variable (F R U : Type*) [Field F] [NonUnitalNonAssocRing U] [Module F U] [SMulCommClass F U U]
  [IsScalarTower F U U] [CommRing R] [Algebra F R]

/-- The image submodule `I · U` inside `U` of a submodule `I : Submodule F (mulAlg F U)`. -/
def mulAlgActionSubmodule (I : Submodule F (mulAlg F U)) : Submodule F U :=
  Submodule.span F {y : U | ∃ T ∈ I, ∃ u : U, T.1 u = y}

theorem mulAlgActionSubmodule_def (I : Submodule F (mulAlg F U)) :
    mulAlgActionSubmodule F U I = Submodule.span F {y : U | ∃ T ∈ I, ∃ u : U, T.1 u = y} := (rfl)

/-- If `I` is left-closed under `mulAlg F U`, then `I · U` is a two-sided ideal of `U`. -/
theorem mulAlgActionSubmodule_isTwoSidedIdeal {I : Submodule F (mulAlg F U)}
    (hI : ∀ A : mulAlg F U, ∀ T ∈ I, A * T ∈ I) :
    IsTwoSidedIdealSubmodule F (mulAlgActionSubmodule F U I) := by
  refine ⟨fun b y hy ↦ ?_, fun y hy b ↦ ?_⟩ <;> induction hy using Submodule.span_induction with
    | mem _ h => rcases h with ⟨T, hT, u, rfl⟩; first
      | exact Submodule.subset_span ⟨⟨LinearMap.mulLeft F b, mulLeft_mem_mulAlg b⟩ * T,
          hI _ T hT, u, rfl⟩
      | exact Submodule.subset_span ⟨⟨LinearMap.mulRight F b, mulRight_mem_mulAlg b⟩ * T,
          hI _ T hT, u, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      first | rw [mul_add]; exact add_mem h₁ h₂ | rw [add_mul]; exact add_mem h₁ h₂
    | smul r _ _ h => first
      | rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
      | rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- The induced `R`-submodule `I_R` inside `Module.End R (TensorProduct F R U)` spanned by base
changes `T.baseChange R` for `T ∈ I`. -/
noncomputable def mulAlgBaseChangeSubmodule (I : Submodule F (mulAlg F U)) :
    Submodule R (Module.End R (TensorProduct F R U)) :=
  Submodule.span R {S : Module.End R (TensorProduct F R U) | ∃ T ∈ I, T.1.baseChange R = S}

theorem mulAlgBaseChangeSubmodule_def (I : Submodule F (mulAlg F U)) :
    mulAlgBaseChangeSubmodule F R U I = Submodule.span R
      {S : Module.End R (TensorProduct F R U) | ∃ T ∈ I, T.1.baseChange R = S} := (rfl)

omit [SMulCommClass F U U] [IsScalarTower F U U] in
/-- Over a field `F`, base change of any submodule inclusion `N.subtype : N →ₗ[F] U` is
injective, identifying `R ⊗[F] N` with its image submodule `N_R` inside `R ⊗[F] U`. -/
theorem submodule_baseChange_injective (N : Submodule F U) :
    Function.Injective (N.subtype.baseChange R) := by
  obtain ⟨g, hg⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  have h : (g.baseChange R).comp (N.subtype.baseChange R) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  exact Function.HasLeftInverse.injective ⟨g.baseChange R, fun x ↦ LinearMap.congr_fun h x⟩

/-- Remark `\label{gfurp}` (`main.tex:1963–1968`): inside `U_R = R ⊗[F] U`, the scalar-extended
ideal `(I · U)_R` coincides with `I_R · U_R`, where `I_R` is the `R`-submodule of `End_R(U_R)`
induced by base change of `I`. -/
theorem remark_gfurp (I : Submodule F (mulAlg F U)) :
    LinearMap.range ((mulAlgActionSubmodule F U I).subtype.baseChange R) =
      Submodule.span R {y : TensorProduct F R U |
        ∃ S ∈ mulAlgBaseChangeSubmodule F R U I, ∃ z : TensorProduct F R U, S z = y} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, rfl⟩; induction w using TensorProduct.inductionOn with
    | tmul r x =>
      rcases x with ⟨x, hx⟩; rw [LinearMap.baseChange_tmul, Submodule.coe_subtype]
      induction hx using Submodule.span_induction generalizing r with
      | mem _ h =>
        rcases h with ⟨T, hT, u, rfl⟩
        exact Submodule.subset_span ⟨T.1.baseChange R, Submodule.subset_span ⟨T, hT, rfl⟩,
          r ⊗ₜ[F] u, rfl⟩
      | zero => simp [TensorProduct.tmul_zero]
      | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem (ha r) (hb r)
      | smul c _ _ ha => rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']; exact ha (c • r)
    | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  · rintro _ ⟨S, hS, z, rfl⟩; induction hS using Submodule.span_induction generalizing z with
    | mem _ h => rcases h with ⟨T, hT, rfl⟩; induction z using TensorProduct.inductionOn with
      | tmul r u => exact ⟨r ⊗ₜ[F] ⟨T.1 u, Submodule.subset_span ⟨T, hT, u, rfl⟩⟩, rfl⟩
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [LinearMap.add_apply]; exact add_mem (h₁ z) (h₂ z)
    | smul c _ _ hS => rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hS z)

/-- Specialization of Remark `\label{gfurp}` to `W2Full` via `w2FullScalarExtensionEquiv F R`:
extending scalars maps `w2FullChar3Ideal F` onto `w2FullChar3Ideal R`. -/
theorem w2FullChar3Ideal_baseChange_map_eq :
    Submodule.map (toLinearEquiv (w2FullScalarExtensionEquiv F R)).toLinearMap
        (LinearMap.range ((w2FullChar3Ideal F).subtype.baseChange R)) = w2FullChar3Ideal R := by
  refine le_antisymm ?_ (w2FullChar3Ideal_def R ▸ Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; induction w using TensorProduct.inductionOn with
    | tmul r x =>
      rcases x with ⟨x, hx⟩; rw [LinearMap.baseChange_tmul, Submodule.coe_subtype]
      change w2FullScalarExtensionEquiv F R (r ⊗ₜ[F] x) ∈ w2FullChar3Ideal R
      rw [w2FullScalarExtensionEquiv_tmul, mem_w2FullChar3Ideal_iff]
      have := (mem_w2FullChar3Ideal_iff x).mp hx; simp_all
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  · have hgen (i j : Fin 8) (hx : w2FullBasis F i + w2FullBasis F j ∈ w2FullChar3Ideal F) :
        w2FullBasis R i + w2FullBasis R j ∈ Submodule.map (toLinearEquiv
          (w2FullScalarExtensionEquiv F R)).toLinearMap
          (LinearMap.range ((w2FullChar3Ideal F).subtype.baseChange R)) :=
      ⟨(1 : R) ⊗ₜ[F] (w2FullBasis F i + w2FullBasis F j), ⟨(1 : R) ⊗ₜ[F] ⟨_, hx⟩, rfl⟩, by
        change w2FullScalarExtensionEquiv F R ((1 : R) ⊗ₜ[F] _) = _
        rw [w2FullScalarExtensionEquiv_tmul, one_smul, map_add, w2FullRingMap_w2FullBasis,
          w2FullRingMap_w2FullBasis]⟩
    rintro _ (rfl | rfl) <;>
      exact hgen _ _ (w2FullChar3Ideal_def F ▸ Submodule.subset_span (by simp))

end RemarkGfurp

/-! ### 2. Explicit $8 \times 8$ matrix `\eqref{frogopro}` and automorphisms `w2FullChar3Aut` -/

/-- The $8 \times 8$ row-convention automorphism matrix $M_{a,b,c,k}$ of `\eqref{frogopro}` over
any commutative ring `R` (`main.tex:2054–2066`). -/
def w2FullChar3AutMat (R : Type*) [CommRing R] (a b : Rˣ) (c k : R) :
    Matrix (Fin 8) (Fin 8) R := Matrix.of fun i j ↦
  if i = 0 then if j = 0 then 1 else if j = 2 then c else 0
  else if i = 1 then if j = 0 then -(c * (↑(a⁻¹) : R)) else if j = 1 then (↑(a⁻¹) : R)
    else if j = 2 then c ^ 2 * (↑(a⁻¹) : R) else if j = 3 then -(c ^ 3 * (↑(a⁻¹) : R)) else 0
  else if i = 2 then if j = 2 then (a : R) else 0
  else if i = 3 then if j = 3 then (a : R) ^ 2 else 0
  else if i = 4 then if j = 0 then (b : R) - 1 else if j = 2 then (b : R) * c - c
    else if j = 4 then (b : R) else if j = 5 then (b : R) * c else 0
  else if i = 5 then if j = 2 then (a : R) * (b : R) - a else if j = 5 then (a : R) * b else 0
  else if i = 6 then if j = 2 then (a : R) * k else if j = 5 then (a : R) * k
    else if j = 6 then (a : R) else 0
  else if j = 0 then -k else if j = 2 then -(c * k) else if j = 4 then -k
    else if j = 5 then -(c * k) else if j = 6 then -c else if j = 7 then 1 else 0

theorem w2FullChar3AutMat_def (R : Type*) [CommRing R] (a b : Rˣ) (c k : R) :
    w2FullChar3AutMat R a b c k = Matrix.of (fun i j ↦ w2FullChar3AutMat R a b c k i j) := (rfl)

@[simp] theorem w2FullChar3AutMat_apply {R : Type*} [CommRing R] (a b : Rˣ) (c k : R)
    (i j : Fin 8) : w2FullChar3AutMat R a b c k i j =
    if i = 0 then if j = 0 then 1 else if j = 2 then c else 0
    else if i = 1 then if j = 0 then -(c * (↑(a⁻¹) : R)) else if j = 1 then (↑(a⁻¹) : R)
      else if j = 2 then c ^ 2 * (↑(a⁻¹) : R) else if j = 3 then -(c ^ 3 * (↑(a⁻¹) : R)) else 0
    else if i = 2 then if j = 2 then (a : R) else 0
    else if i = 3 then if j = 3 then (a : R) ^ 2 else 0
    else if i = 4 then if j = 0 then (b : R) - 1 else if j = 2 then (b : R) * c - c
      else if j = 4 then (b : R) else if j = 5 then (b : R) * c else 0
    else if i = 5 then if j = 2 then (a : R) * (b : R) - a else if j = 5 then (a : R) * b else 0
    else if i = 6 then if j = 2 then (a : R) * k else if j = 5 then (a : R) * k
      else if j = 6 then (a : R) else 0
    else if j = 0 then -k else if j = 2 then -(c * k) else if j = 4 then -k
      else if j = 5 then -(c * k) else if j = 6 then -c else if j = 7 then 1 else 0 := (rfl)

@[simp] theorem w2FullChar3AutMat_one (R : Type*) [CommRing R] :
    w2FullChar3AutMat R 1 1 0 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma w2FullChar3AutMat_b_one_eq_w2FullAutMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a : Rˣ) (c : R) : w2FullChar3AutMat R a 1 c 0 = w2FullAutMat R (-(c * (↑(a⁻¹) : R))) a := by
  have ha := Units.mul_inv a; have h2 : (2 : R) = -1 := by linear_combination h3
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [w2FullChar3AutMat_apply, w2FullAutMat_apply, w2AutMat_apply, h3, h2,
      show (a : R) * (c * (↑(a⁻¹) : R)) = c by linear_combination c * ha,
      show (a : R) * -(c * (↑(a⁻¹) : R)) = -c by linear_combination -(c * ha),
      show (a : R) * (c * (↑(a⁻¹) : R)) ^ 2 = c ^ 2 * (↑(a⁻¹) : R) by
        linear_combination c ^ 2 * (↑(a⁻¹) : R) * ha,
      show (a : R) ^ 2 * (-(c * (↑(a⁻¹) : R))) ^ 3 = -(c ^ 3 * (↑(a⁻¹) : R)) by
        linear_combination -(c ^ 3 * (↑(a⁻¹) : R) * ((a : R) * (↑(a⁻¹) : R) + 1) * ha)]

private lemma w2FullChar3AutMat_factor2_mul {R : Type*} [CommRing R] (b b' : Rˣ) (k k' : R) :
    w2FullChar3AutMat R 1 b 0 k * w2FullChar3AutMat R 1 b' 0 k' =
      w2FullChar3AutMat R 1 (b * b') 0 (k * (b' : R) + k') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

private lemma w2FullChar3AutMat_eq_factor2 {R : Type*} [CommRing R] (a b : Rˣ) (c k : R) :
    w2FullChar3AutMat R a b c k = w2FullChar3AutMat R 1 b 0 k * w2FullChar3AutMat R a 1 c 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

private lemma w2FullChar3AutMat_b_one_comm {R : Type*} [CommRing R] (a b : Rˣ) (c k : R) :
    w2FullChar3AutMat R a 1 c 0 * w2FullChar3AutMat R 1 b 0 k =
      w2FullChar3AutMat R 1 b 0 k * w2FullChar3AutMat R a 1 c 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

private lemma w2FullChar3AutMat_b_one_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a a' : Rˣ) (c c' : R) : w2FullChar3AutMat R a 1 c 0 * w2FullChar3AutMat R a' 1 c' 0 =
      w2FullChar3AutMat R (a * a') 1 (c * (a' : R) + c') 0 := by
  simp only [w2FullChar3AutMat_b_one_eq_w2FullAutMat h3, w2FullAutMat_mul]; congr 1
  simp only [_root_.mul_inv_rev, Units.val_mul]; linear_combination c * (↑(a⁻¹) : R) * a'.mul_inv

/-- Matrix multiplication group law when `(3 : R) = 0`:
$M_{a,b,c,k} M_{a',b',c',k'} = M_{a a', b b', c a' + c', k b' + k'}$. -/
theorem w2FullChar3AutMat_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a b a' b' : Rˣ) (c k c' k' : R) :
    w2FullChar3AutMat R a b c k * w2FullChar3AutMat R a' b' c' k' =
      w2FullChar3AutMat R (a * a') (b * b') (c * (a' : R) + c') (k * (b' : R) + k') := by
  rw [w2FullChar3AutMat_eq_factor2, w2FullChar3AutMat_eq_factor2 a' b' c' k', Matrix.mul_assoc,
    ← Matrix.mul_assoc (w2FullChar3AutMat R a 1 c 0), w2FullChar3AutMat_b_one_comm,
    Matrix.mul_assoc, ← Matrix.mul_assoc (w2FullChar3AutMat R 1 b 0 k),
    w2FullChar3AutMat_factor2_mul, w2FullChar3AutMat_b_one_mul h3, ← w2FullChar3AutMat_eq_factor2]

/-- Inverse of `M_{a,b,c,k}` is `M_{a⁻¹,b⁻¹,-(c*a⁻¹),-(k*b⁻¹)}` (fixing `main.tex:2074`). -/
theorem w2FullChar3AutMat_mul_inv {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b : Rˣ)
    (c k : R) : w2FullChar3AutMat R a b c k *
      w2FullChar3AutMat R a⁻¹ b⁻¹ (-(c * (↑(a⁻¹) : R))) (-(k * (↑(b⁻¹) : R))) = 1 := by
  simp [w2FullChar3AutMat_mul h3]

theorem w2FullChar3AutMat_inv_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b : Rˣ)
    (c k : R) : w2FullChar3AutMat R a⁻¹ b⁻¹ (-(c * (↑(a⁻¹) : R))) (-(k * (↑(b⁻¹) : R))) *
      w2FullChar3AutMat R a b c k = 1 := by
  rw [w2FullChar3AutMat_mul h3, inv_mul_cancel, inv_mul_cancel]; simp [mul_assoc, Units.inv_mul]

private noncomputable def w2FullChar3Factor2 (R : Type*) [CommRing R] (h3 : (3 : R) = 0)
    (b : Rˣ) (k : R) : NonUnitalAlgAut R (W2Full R) :=
  w2FullAutOfRowMat (w2FullChar3AutMat R 1 b 0 k)
    (w2FullChar3AutMat R 1 b⁻¹ 0 (-(k * (↑(b⁻¹) : R))))
    (by simpa using w2FullChar3AutMat_mul_inv h3 1 b 0 k)
    (by simpa using w2FullChar3AutMat_inv_mul h3 1 b 0 k) (fun _ _ ↦ by
      have h2 : (2 : R) = -1 := by linear_combination h3
      have hc (x : W2Full R) (m : Fin 8) :
          (w2FullRowLin (w2FullChar3AutMat R 1 b 0 k) x).toFun m =
            if m = 0 then x.toFun 0 + ((b : R) - 1) * x.toFun 4 - k * x.toFun 7
            else if m = 2 then x.toFun 2 + ((b : R) - 1) * x.toFun 5 + k * x.toFun 6
            else if m = 4 then (b : R) * x.toFun 4 - k * x.toFun 7
            else if m = 5 then (b : R) * x.toFun 5 + k * x.toFun 6 else x.toFun m := by
        fin_cases m <;> simp [w2FullRowLin_toFun, Fin.sum_univ_eight] <;> ring
      have hmul (x y : W2Full R) : w2FullRowLin (w2FullChar3AutMat R 1 b 0 k) (x * y) =
          w2FullRowLin (w2FullChar3AutMat R 1 b 0 k) x *
            w2FullRowLin (w2FullChar3AutMat R 1 b 0 k) y := by
        apply w2Full_ext8 <;> simp only [hc, W2Full.mul_toFun_zero, W2Full.mul_toFun_one,
          W2Full.mul_toFun_two, W2Full.mul_toFun_three, W2Full.mul_toFun_four,
          W2Full.mul_toFun_five, W2Full.mul_toFun_six, W2Full.mul_toFun_seven, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, h3, h2] <;> ring
      exact hmul _ _)

@[simp] private theorem w2FullChar3Factor2_rowMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (b : Rˣ) (k : R) :
    (w2FullChar3Factor2 R h3 b k).rowMat (w2FullBasis R) = w2FullChar3AutMat R 1 b 0 k :=
  w2FullAutOfRowMat_rowMat _ _ _ _ _

/-- Automorphism `w2FullChar3Aut R h3 a b c k` with row matrix `\eqref{frogopro}`,
constructed via $M_{a,b,c,k} = M_{1,b,0,k} M_{a,1,c,0}$. -/
noncomputable def w2FullChar3Aut (R : Type*) [CommRing R] (h3 : (3 : R) = 0)
    (a b : Rˣ) (c k : R) : NonUnitalAlgAut R (W2Full R) :=
  w2FullAut R (-(c * (↑(a⁻¹) : R))) a * w2FullChar3Factor2 R h3 b k

@[simp] theorem w2FullChar3Aut_rowMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a b : Rˣ) (c k : R) :
    (w2FullChar3Aut R h3 a b c k).rowMat (w2FullBasis R) = w2FullChar3AutMat R a b c k := by
  rw [w2FullChar3Aut, NonUnitalAlgAut.rowMat_mul, w2FullChar3Factor2_rowMat, w2FullAut_rowMat,
    ← w2FullChar3AutMat_b_one_eq_w2FullAutMat h3, ← w2FullChar3AutMat_eq_factor2]

theorem w2FullChar3Aut_one (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    w2FullChar3Aut R h3 1 1 0 0 = 1 := NonUnitalAlgAut.rowMat_inj (w2FullBasis R) <| by
  rw [w2FullChar3Aut_rowMat, w2FullChar3AutMat_one, NonUnitalAlgAut.rowMat_one]

theorem w2FullChar3Aut_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (a₁ b₁ a₂ b₂ : Rˣ) (c₁ k₁ c₂ k₂ : R) :
    w2FullChar3Aut R h3 a₁ b₁ c₁ k₁ * w2FullChar3Aut R h3 a₂ b₂ c₂ k₂ =
      w2FullChar3Aut R h3 (a₁ * a₂) (b₁ * b₂) ((a₁ : R) * c₂ + c₁) ((b₁ : R) * k₂ + k₁) :=
  NonUnitalAlgAut.rowMat_inj (w2FullBasis R) <| by
    simp only [NonUnitalAlgAut.rowMat_mul, w2FullChar3Aut_rowMat, w2FullChar3AutMat_mul h3]
    rw [mul_comm a₂ a₁, mul_comm b₂ b₁, mul_comm c₂ (a₁ : R), mul_comm k₂ (b₁ : R)]

theorem w2FullChar3Aut_inv {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b : Rˣ) (c k : R) :
    (w2FullChar3Aut R h3 a b c k)⁻¹ = w2FullChar3Aut R h3 a⁻¹ b⁻¹
      (-(c * (↑(a⁻¹) : R))) (-(k * (↑(b⁻¹) : R))) := inv_eq_of_mul_eq_one_left <| by
  rw [w2FullChar3Aut_mul h3, inv_mul_cancel, inv_mul_cancel, ← w2FullChar3Aut_one R h3]
  congr 2 <;> ring

/-! ### 3. Main Theorem (`main.tex:2069–2072`): classification for `3R = 0` -/

private lemma bm {R : Type*} [CommRing R] (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 8)
    (x : W2Full R) (h : w2FullBasis R i * w2FullBasis R j = x := by apply w2Full_ext8 <;> simp) :
    θ (w2FullBasis R i) * θ (w2FullBasis R j) = θ x := by rw [← aut_map_mul, h]

private lemma bmc {R : Type*} [CommRing R] (θ : NonUnitalAlgAut R (W2Full R)) (i j k : Fin 8)
    (x : W2Full R) (h : w2FullBasis R i * w2FullBasis R j = x := by apply w2Full_ext8 <;> simp) :
    (θ (w2FullBasis R i) * θ (w2FullBasis R j)).toFun k = (θ x).toFun k := by
  rw [← aut_map_mul, h]

private lemma bmc0 {R : Type*} [CommRing R] (θ : NonUnitalAlgAut R (W2Full R)) (i j k : Fin 8)
    (h : w2FullBasis R i * w2FullBasis R j = 0 := by apply w2Full_ext8 <;> simp) :
    (θ (w2FullBasis R i) * θ (w2FullBasis R j)).toFun k = 0 := by
  rw [← aut_map_mul, h, aut_map_zero, W2Full.zero_toFun]

private lemma char3_mul_two_eq_zero {R : Type*} [CommRing R] (h3 : (3 : R) = 0) {r : R}
    (hr : 2 * r = 0) : r = 0 := by linear_combination r * h3 - hr

private lemma w2FullChar3_trace_mulLeft {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (w : W2Full R) : LinearMap.trace R (W2Full R) (LinearMap.mulLeft R w) = -w.toFun 7 := by
  rw [LinearMap.trace_eq_matrix_trace R (w2FullBasis R), Matrix.trace, Fin.sum_univ_eight]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    w2FullBasis_repr, W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_two,
    W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five, W2Full.mul_toFun_six,
    W2Full.mul_toFun_seven, w2FullBasis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
    mul_zero, add_zero, sub_zero]
  linear_combination -(4 * w.toFun 4 + w.toFun 7) * h3

private lemma w2FullChar3_coord7_invariant {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) (w : W2Full R) : (θ w).toFun 7 = w.toFun 7 :=
  neg_inj.mp <| by rw [← w2FullChar3_trace_mulLeft h3 (θ w), ← w2FullChar3_trace_mulLeft h3 w,
    ← conj_mulLeft_eq, LinearMap.trace_conj']

private lemma w2FullChar3_coord7_basis {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) (i : Fin 8) :
    (θ (w2FullBasis R i)).toFun 7 = if i = 7 then 1 else 0 := by
  rw [w2FullChar3_coord7_invariant h3]; simp

private lemma map_w2FullLeftAnnihilator_mem {R : Type*} [CommRing R]
    (θ : NonUnitalAlgAut R (W2Full R)) {z : W2Full R} (hz : z ∈ w2FullLeftAnnihilator R) :
    θ z ∈ w2FullLeftAnnihilator R := mem_w2FullLeftAnnihilator_iff.mpr fun y ↦ by
  rw [← θ.apply_inv_apply y, ← aut_map_mul, mem_w2FullLeftAnnihilator_iff.mp hz (θ⁻¹ y),
    aut_map_zero]

private lemma w2FullChar3_col1_col3_sparse {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    (∀ i : Fin 8, i ≠ 1 → (θ (w2FullBasis R i)).toFun 1 = 0) ∧
      (∀ i : Fin 8, i ≠ 1 → i ≠ 3 → (θ (w2FullBasis R i)).toFun 3 = 0) := by
  have hc7 : (θ (w2FullBasis R 7)).toFun 7 = 1 := by rw [w2FullChar3_coord7_basis h3]; simp
  have hm1 (x y : W2Full R) : (x * y).toFun 1 = x.toFun 7 * y.toFun 1 := by
    rw [W2Full.mul_toFun_one]; linear_combination
      (-x.toFun 0 * y.toFun 1 + x.toFun 1 * y.toFun 0 - x.toFun 4 * y.toFun 1) * h3
  have hm3 (x y : W2Full R) : (x * y).toFun 3 = x.toFun 7 * y.toFun 3 := by
    rw [W2Full.mul_toFun_three]; linear_combination (x.toFun 0 * y.toFun 3 -
      x.toFun 2 * y.toFun 2 + (x.toFun 5 + x.toFun 6) * y.toFun 2 - x.toFun 7 * y.toFun 3) * h3
  have h31 := ((mem_w2FullLeftAnnihilator_iff_coords _).mp (map_w2FullLeftAnnihilator_mem θ
    ((mem_w2FullLeftAnnihilator_iff_coords (w2FullBasis R 3)).mpr (by simp)))).1
  have hkill (k : Fin 8) (hm : ∀ j : Fin 8, (θ (w2FullBasis R 7) * θ (w2FullBasis R j)).toFun k =
      (θ (w2FullBasis R j)).toFun k) (j : Fin 8) (hj1 : j ≠ 1) (hj3 : j ≠ 3) :
      (θ (w2FullBasis R j)).toFun k = 0 := by
    have hn (m : Fin 8) (h0 : w2FullBasis R 7 * w2FullBasis R m = -w2FullBasis R m := by
        apply w2Full_ext8 <;> simp) : (θ (w2FullBasis R m)).toFun k = 0 :=
      char3_mul_two_eq_zero h3 <| by
        have h := (hm m).symm.trans (bmc θ 7 m k (-w2FullBasis R m) h0)
        rw [aut_map_neg, W2Full.neg_toFun] at h; linear_combination h
    fin_cases j; exacts [(hm 0).symm.trans (bmc0 θ 7 0 k), absurd rfl hj1, hn 2, absurd rfl hj3,
      (hm 4).symm.trans (bmc0 θ 7 4 k), hn 5, hn 6, (hm 7).symm.trans (bmc0 θ 7 7 k)]
  refine ⟨fun i hi ↦ if hi3 : i = 3 then hi3 ▸ h31 else hkill 1 (fun j ↦
    (hm1 _ _).trans (by rw [hc7, one_mul])) i hi hi3, fun i hi1 hi3 ↦ hkill 3 (fun j ↦
    (hm3 _ _).trans (by rw [hc7, one_mul])) i hi1 hi3⟩

private lemma w2FullChar3_unit_a {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    (θ (w2FullBasis R 1)).toFun 1 * (θ⁻¹ (w2FullBasis R 1)).toFun 1 = 1 := by
  have h := congrFun (congrFun (θ.rowMat_mul_inv (w2FullBasis R)) 1) 1
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, ← w2FullRowMat_coord] at h
  rwa [Finset.sum_eq_single 1 (fun i _ hi ↦ by
    rw [(w2FullChar3_col1_col3_sparse h3 θ⁻¹).1 i hi, mul_zero]) (by simp)] at h

private lemma mul_row0 {R : Type*} [CommRing R] (h3 : (3 : R) = 0) {x : W2Full R} {a : Rˣ}
    {c : R} (hx : ∀ j : Fin 8, x.toFun j = w2FullChar3AutMat R a 1 c 0 0 j) (y : W2Full R) :
    (x * y).toFun 0 = -y.toFun 0 - c * y.toFun 1 ∧ (x * y).toFun 2 = y.toFun 2 + c * y.toFun 0 ∧
      (x * y).toFun 4 = -y.toFun 4 ∧ (x * y).toFun 5 = y.toFun 5 + c * y.toFun 4 ∧
      (x * y).toFun 6 = y.toFun 6 - c * y.toFun 7 :=
  ⟨by simp [hx], by simp [hx]; linear_combination -c * y.toFun 0 * h3,
   by simp [hx], by simp [hx], by simp [hx]⟩

private lemma w2FullChar3_rows0123 {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃ (a : Rˣ) (c : R), (θ (w2FullBasis R 6)).toFun 6 = (a : R) ∧
      (∀ i : Fin 8, i ≠ 1 → (θ (w2FullBasis R i)).toFun 4 - (θ (w2FullBasis R i)).toFun 0 =
        if i = 0 then -1 else if i = 4 then 1 else 0) ∧
      (∀ j : Fin 8, (θ (w2FullBasis R 0)).toFun j = w2FullChar3AutMat R a 1 c 0 0 j) ∧
      (∀ j : Fin 8, (θ (w2FullBasis R 1)).toFun j = w2FullChar3AutMat R a 1 c 0 1 j) ∧
      (∀ j : Fin 8, (θ (w2FullBasis R 2)).toFun j = w2FullChar3AutMat R a 1 c 0 2 j) ∧
      (∀ j : Fin 8, (θ (w2FullBasis R 3)).toFun j = w2FullChar3AutMat R a 1 c 0 3 j) := by
  have hcol7 := w2FullChar3_coord7_basis h3 θ
  obtain ⟨hcol1, hcol3⟩ := w2FullChar3_col1_col3_sparse h3 θ
  have hc1 (i : Fin 8) (hi : i ≠ 1 := by decide) := hcol1 i hi
  have ha1 := w2FullChar3_unit_a h3 θ
  let a : Rˣ := ⟨(θ⁻¹ (w2FullBasis R 1)).toFun 1, (θ (w2FullBasis R 1)).toFun 1,
    by rw [mul_comm, ha1], ha1⟩
  have ha_inv : ((a⁻¹ : Rˣ) : R) = (θ (w2FullBasis R 1)).toFun 1 := rfl
  have h66 : (θ (w2FullBasis R 6)).toFun 6 = (a : R) := a⁻¹.isUnit.mul_left_cancel <| by
    rw [Units.inv_mul, ha_inv]
    simpa [W2Full.mul_toFun_seven, hcol7 6, hcol7 7] using bmc θ 1 6 7 (w2FullBasis R 7)
  have hdiff (i : Fin 8) (hi : i ≠ 1 := by decide) : (θ (w2FullBasis R i)).toFun 4 -
      (θ (w2FullBasis R i)).toFun 0 = if i = 0 then -1 else if i = 4 then 1 else 0 := by
    have hm7 := congrArg (·.toFun 7) (aut_map_mul θ (w2FullBasis R i) (w2FullBasis R 7)).symm
    rw [W2Full.mul_toFun_seven, hcol7 7, hcol1 i hi, w2FullChar3_coord7_invariant h3] at hm7
    simp only [↓reduceIte, mul_one, zero_mul, add_zero] at hm7
    rw [show (θ (w2FullBasis R i)).toFun 4 - (θ (w2FullBasis R i)).toFun 0 =
      (w2FullBasis R i * w2FullBasis R 7).toFun 7 by
      linear_combination hm7 + (θ (w2FullBasis R i)).toFun 4 * h3]
    fin_cases i <;> simp [w2Full_e_mul_e, (by linear_combination -h3 : (-2 : R) = 1)]
  obtain ⟨h31, h30_4, h32_56, _⟩ := (mem_w2FullLeftAnnihilator_iff_coords _).mp
    (map_w2FullLeftAnnihilator_mem θ <|
      (mem_w2FullLeftAnnihilator_iff_coords (w2FullBasis R 3)).mpr (by simp))
  have h36 : (θ (w2FullBasis R 3)).toFun 6 = 0 := a⁻¹.isUnit.mul_right_eq_zero.mp <| by
    rw [ha_inv]
    simpa [W2Full.mul_toFun_seven, hcol7 3, hcol7 2] using bmc θ 1 3 7 (w2FullBasis R 2)
  have hd0 := hdiff 0; simp only [↓reduceIte] at hd0
  have h30 : (θ (w2FullBasis R 3)).toFun 0 = 0 := by
    have hc := bmc0 θ 0 3 0 (by apply w2Full_ext8 <;> simp [h3])
    simp only [W2Full.mul_toFun_zero, hc1 0, h31, mul_zero, zero_mul, add_zero, sub_zero] at hc
    linear_combination -hc - 2 * (θ (w2FullBasis R 3)).toFun 0 * hd0 -
      ((θ (w2FullBasis R 0)).toFun 0 - 1) * (θ (w2FullBasis R 3)).toFun 0 * h3
  have h34 := char3_mul_two_eq_zero h3 (by linear_combination h30_4 - h30)
  have h32 : (θ (w2FullBasis R 3)).toFun 2 = 0 := by
    have hc := bmc0 θ 0 3 2 (by apply w2Full_ext8 <;> simp [h3])
    simp only [W2Full.mul_toFun_two, hc1 0, hcol7 0, h30, mul_zero, zero_mul, add_zero,
      sub_zero, Fin.reduceEq, ↓reduceIte] at hc
    linear_combination hc + (θ (w2FullBasis R 3)).toFun 2 * hd0
  have h35 : (θ (w2FullBasis R 3)).toFun 5 = 0 := by linear_combination -h32_56 + h32 - h36
  have he13 := bm θ 1 3 (w2FullBasis R 2)
  have h2j (j : Fin 8) (hj : j ≠ 2 := by decide) : (θ (w2FullBasis R 2)).toFun j = 0 := by
    have hcj := congrArg (·.toFun j) he13
    fin_cases j <;> first | exact absurd rfl hj | exact hc1 2 |
      exact hcol3 2 (by decide) (by decide) | exact hcol7 2 |
      (simp [h30, h31, h32, h34, h35, h36, hcol7 3] at hcj; exact hcj.symm)
  have h22_rel : (θ (w2FullBasis R 1)).toFun 1 * (θ (w2FullBasis R 3)).toFun 3 =
      (θ (w2FullBasis R 2)).toFun 2 := by
    simpa [h30, h32, hcol7 1] using congrArg (·.toFun 2) he13
  have he12 : θ (w2FullBasis R 1) * θ (w2FullBasis R 2) = -θ (w2FullBasis R 0) := by
    rw [bm θ 1 2 (-w2FullBasis R 0) (by
      apply w2Full_ext8 <;> simp [(by linear_combination h3 : (2 : R) = -1)]), aut_map_neg]
  have h0k {k : Fin 8} (hk : k = 4 ∨ k = 5 ∨ k = 6) : (θ (w2FullBasis R 0)).toFun k = 0 := by
    have hk' := congrArg (·.toFun k) he12
    rcases hk with rfl | rfl | rfl <;> simpa [h2j 4, h2j 5, h2j 6, h2j 7] using hk'
  have h00 : (θ (w2FullBasis R 0)).toFun 0 = 1 := by linear_combination h0k (.inl rfl) - hd0
  have h22 : (θ (w2FullBasis R 2)).toFun 2 = (a : R) := a⁻¹.isUnit.mul_left_cancel <| by
    have hc := congrArg (·.toFun 0) he12
    simp only [W2Full.mul_toFun_zero, W2Full.neg_toFun, h2j 0, h2j 1, h00, mul_zero, add_zero,
      sub_zero, neg_zero] at hc
    rw [Units.inv_mul, ha_inv]
    linear_combination -hc + (θ (w2FullBasis R 1)).toFun 1 * (θ (w2FullBasis R 2)).toFun 2 * h3
  have h33 : (θ (w2FullBasis R 3)).toFun 3 = (a : R) ^ 2 := by
    rw [← one_mul ((θ _).toFun 3), ← a.mul_inv, mul_assoc, ha_inv, h22_rel, h22, sq]
  set c : R := (θ (w2FullBasis R 0)).toFun 2
  have hrow0 (j : Fin 8) : (θ (w2FullBasis R 0)).toFun j = w2FullChar3AutMat R a 1 c 0 0 j := by
    fin_cases j <;> simp [h00, hc1 0, hcol3 0 (by decide) (by decide),
      h0k (.inl rfl), h0k (.inr (.inl rfl)), h0k (.inr (.inr rfl)), hcol7 0, c]
  have he01 (k : Fin 8) := bmc0 θ 0 1 k (by apply w2Full_ext8 <;> simp [h3])
  obtain ⟨m10, m12, m14, m15, m16⟩ := mul_row0 h3 hrow0 (θ (w2FullBasis R 1))
  have h14 : (θ (w2FullBasis R 1)).toFun 4 = 0 := neg_eq_zero.mp (m14.symm.trans (he01 4))
  have h15 : (θ (w2FullBasis R 1)).toFun 5 = 0 := by
    linear_combination m15.symm.trans (he01 5) - c * h14
  have h16 : (θ (w2FullBasis R 1)).toFun 6 = 0 := by simpa [m16, hcol7 1] using he01 6
  have h10 : (θ (w2FullBasis R 1)).toFun 0 = -(c * ((a⁻¹ : Rˣ) : R)) := by
    linear_combination -(m10.symm.trans (he01 0)) + c * ha_inv
  have h12 : (θ (w2FullBasis R 1)).toFun 2 = c ^ 2 * ((a⁻¹ : Rˣ) : R) := by
    linear_combination m12.symm.trans (he01 2) - c * h10
  have h13 : (θ (w2FullBasis R 1)).toFun 3 = -(c ^ 3 * ((a⁻¹ : Rˣ) : R)) := by
    have hc := bmc0 θ 1 1 2; simp only [W2Full.mul_toFun_two, h14, h15, h16, hcol7 1,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero] at hc
    rw [h10, h12, ← ha_inv] at hc; exact a⁻¹.isUnit.mul_left_cancel (by linear_combination hc)
  refine ⟨a, c, h66, fun i hi ↦ hdiff i hi, hrow0,
    fun j ↦ by fin_cases j <;> simp [h10, ha_inv, h12, h13, h14, h15, h16, hcol7 1],
    fun j ↦ by fin_cases j <;> simp [h2j 0, h2j 1, h22, h2j 3, h2j 4, h2j 5, h2j 6, h2j 7],
    fun j ↦ by fin_cases j <;> simp [h30, h31, h32, h33, h34, h35, h36, hcol7 3]⟩

private lemma w2FullChar3_rows45 {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) (a : Rˣ) (c : R)
    (hrow0 : ∀ j : Fin 8, (θ (w2FullBasis R 0)).toFun j = w2FullChar3AutMat R a 1 c 0 0 j)
    (hrow2 : ∀ j : Fin 8, (θ (w2FullBasis R 2)).toFun j = w2FullChar3AutMat R a 1 c 0 2 j) :
    ∃ b : Rˣ,
      (∀ j : Fin 8, (θ (w2FullBasis R 4)).toFun j = w2FullChar3AutMat R a b c 0 4 j) ∧
      (∀ j : Fin 8, (θ (w2FullBasis R 5)).toFun j = w2FullChar3AutMat R a b c 0 5 j) := by
  have hadd (x y : W2Full R) : θ (x + y) = θ x + θ y := θ.toEquiv.toLinearEquiv.map_add x y
  have hm (i j : Fin 8) (hij : w2FullBasis R i + w2FullBasis R j ∈ w2FullChar3Ideal R) :=
    (mem_w2FullChar3Ideal_iff _).mp ((w2FullChar3Ideal_mem_aut_iff h3 θ _).mpr hij)
  obtain ⟨h41', h43', h46', h47', h404, h425⟩ :=
    hm 0 4 (w2FullChar3Ideal_def R ▸ Submodule.subset_span (Or.inl rfl))
  obtain ⟨h51', h53', h56', h57', h504, h525⟩ :=
    hm 2 5 (w2FullChar3Ideal_def R ▸ Submodule.subset_span (Or.inr rfl))
  simp only [hadd, W2Full.add_toFun, hrow0, w2FullChar3AutMat_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, zero_add] at h41' h43' h46' h47' h404 h425
  simp only [hadd, W2Full.add_toFun, hrow2, w2FullChar3AutMat_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, zero_add] at h51' h53' h56' h57' h504 h525
  set b0 := (θ (w2FullBasis R 4)).toFun 4
  have h40 : (θ (w2FullBasis R 4)).toFun 0 = b0 - 1 := by linear_combination h404
  obtain ⟨m50, _, _, _, _⟩ := mul_row0 h3 hrow0 (θ (w2FullBasis R 5))
  have h50 : (θ (w2FullBasis R 5)).toFun 0 = 0 := char3_mul_two_eq_zero h3 <| by
    linear_combination -(m50.symm.trans (bmc θ 0 5 0 (w2FullBasis R 5))) - c * h51'
  have h54 : (θ (w2FullBasis R 5)).toFun 4 = 0 := h504.symm.trans h50
  obtain ⟨_, m42, _, _, _⟩ := mul_row0 h3 hrow0 (θ (w2FullBasis R 4))
  have h42 : (θ (w2FullBasis R 4)).toFun 2 = b0 * c - c :=
    sub_eq_zero.mp <| char3_mul_two_eq_zero h3 <| by
      have hc := bmc θ 0 4 2 (-w2FullBasis R 4); rw [aut_map_neg, W2Full.neg_toFun] at hc
      linear_combination m42.symm.trans hc - c * h40 - c * (b0 - 1) * h3
  have h45' : (θ (w2FullBasis R 4)).toFun 5 = b0 * c := by linear_combination -h425 + h42
  have h55 : (θ (w2FullBasis R 5)).toFun 5 = (a : R) * b0 := by
    simpa [hrow2, h46', h47'] using (bmc θ 2 4 5 (w2FullBasis R 5)).symm
  have h52 : (θ (w2FullBasis R 5)).toFun 2 = (a : R) * b0 - a := by linear_combination h525 + h55
  obtain ⟨_, _, _, _, _, _, hN2, _⟩ := w2FullChar3_rows0123 h3 θ⁻¹
  have hM55N : (θ (w2FullBasis R 5)).toFun 5 * (θ⁻¹ (w2FullBasis R 5)).toFun 5 = 1 := by
    have h := congrFun (congrFun (θ.rowMat_mul_inv (w2FullBasis R)) 5) 5
    rw [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply_eq] at h
    simpa [← w2FullRowMat_coord, h50, h51', h53', h54, h56', h57', hN2 5] using h
  have hb_mul : b0 * ((a : R) * (θ⁻¹ (w2FullBasis R 5)).toFun 5) = 1 := by
    linear_combination hM55N - (θ⁻¹ (w2FullBasis R 5)).toFun 5 * h55
  exact ⟨⟨b0, _, hb_mul, by rw [mul_comm, hb_mul]⟩,
    fun j ↦ by fin_cases j <;> simp [b0, h40, h41', h42, h43', h45', h46', h47'],
    fun j ↦ by fin_cases j <;> simp [h50, h51', h52, h53', h54, h55, h56', h57']⟩

/-- Main Theorem (`main.tex:2069–2072`): for `3R = 0`, `θ.rowMat (w2FullBasis R)` equals
`w2FullChar3AutMat R a b c k` (`\eqref{frogopro}`) for unique `((a, b), (c, k))`. -/
theorem w2Full_char3_aut_rowMat_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃! p : (Rˣ × Rˣ) × (R × R),
      θ.rowMat (w2FullBasis R) = w2FullChar3AutMat R p.1.1 p.1.2 p.2.1 p.2.2 := by
  obtain ⟨a, c, h66, hdiff, hrow0, hrow1, hrow2, hrow3⟩ := w2FullChar3_rows0123 h3 θ
  obtain ⟨b, hrow4, hrow5⟩ := w2FullChar3_rows45 h3 θ a c hrow0 hrow2
  obtain ⟨hcol1, hcol3⟩ := w2FullChar3_col1_col3_sparse h3 θ
  have hcol7 := w2FullChar3_coord7_basis h3 θ
  obtain ⟨m60, _, _, _, _⟩ := mul_row0 h3 hrow0 (θ (w2FullBasis R 6))
  have h60 : (θ (w2FullBasis R 6)).toFun 0 = 0 := char3_mul_two_eq_zero h3 <| by
    linear_combination -(m60.symm.trans (bmc θ 0 6 0 (w2FullBasis R 6))) - c * hcol1 6 (by decide)
  have h64 : (θ (w2FullBasis R 6)).toFun 4 = 0 := by simpa [h60] using hdiff 6 (by decide)
  have h65 : (θ (w2FullBasis R 6)).toFun 5 = (θ (w2FullBasis R 6)).toFun 2 := by
    have hc := bmc θ 6 4 5 (-w2FullBasis R 5); rw [aut_map_neg, W2Full.neg_toFun] at hc
    simp only [W2Full.mul_toFun_five, hrow4, hrow5, w2FullChar3AutMat_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, h60, h64, h66, hcol7 6, zero_mul, sub_zero] at hc
    exact b.isUnit.mul_left_cancel (by linear_combination -hc)
  set k : R := ((a⁻¹ : Rˣ) : R) * (θ (w2FullBasis R 6)).toFun 2
  have h62 : (θ (w2FullBasis R 6)).toFun 2 = (a : R) * k := by simp [k, ← mul_assoc]
  have hrow6 (j : Fin 8) : (θ (w2FullBasis R 6)).toFun j = w2FullChar3AutMat R a b c k 6 j := by
    have h61 := hcol1 6 (by decide); have h63 := hcol3 6 (by decide) (by decide)
    fin_cases j <;> simp [h60, h61, h62, h63, h64, h65.trans h62, h66, hcol7 6]
  let ψ := w2FullChar3Aut R h3 a b c k
  have hψ (m j : Fin 8) : (ψ (w2FullBasis R m)).toFun j = w2FullChar3AutMat R a b c k m j := by
    rw [w2FullRowMat_coord, w2FullChar3Aut_rowMat]
  have heq {m} (hm : ∀ t, (θ (w2FullBasis R m)).toFun t = w2FullChar3AutMat R a b c k m t) :
      θ (w2FullBasis R m) = ψ (w2FullBasis R m) := by ext t; exact (hm t).trans (hψ m t).symm
  have hrow7 (j : Fin 8) : (θ (w2FullBasis R 7)).toFun j = w2FullChar3AutMat R a b c k 7 j := by
    rw [← hψ 7 j, ← bm θ 1 6 (w2FullBasis R 7), heq hrow1, heq hrow6,
      bm ψ 1 6 (w2FullBasis R 7)]
  refine ⟨⟨(a, b), (c, k)⟩, ?_, fun ⟨⟨a', b'⟩, ⟨c', k'⟩⟩ h' ↦ ?_⟩
  · ext i j; rw [← w2FullRowMat_coord]; fin_cases i <;>
      simp [hrow0, hrow1, hrow2, hrow3, hrow4, hrow5, hrow6, hrow7]
  · refine Prod.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) (Prod.ext ?_ (neg_inj.mp ?_))
    · simpa [hrow2 2] using (congrFun (congrFun h' 2) 2).symm
    · simpa [hrow4 4] using (congrFun (congrFun h' 4) 4).symm
    · simpa [hrow0 2] using (congrFun (congrFun h' 0) 2).symm
    · simpa [hrow7 0] using (congrFun (congrFun h' 7) 0).symm

/-- Corollary of `w2Full_char3_aut_rowMat_eq`: every `θ : NonUnitalAlgAut R (W2Full R)` when
`(3 : R) = 0` equals `w2FullChar3Aut R h3 a b c k` for unique parameters `((a, b), (c, k))`. -/
theorem w2Full_char3_aut_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃! p : (Rˣ × Rˣ) × (R × R), θ = w2FullChar3Aut R h3 p.1.1 p.1.2 p.2.1 p.2.2 := by
  obtain ⟨p, hmat, huniq⟩ := w2Full_char3_aut_rowMat_eq h3 θ
  exact ⟨p, NonUnitalAlgAut.rowMat_inj _ (hmat.trans (w2FullChar3Aut_rowMat _ _ _ _ _).symm),
    fun q hq ↦ huniq q (hq ▸ w2FullChar3Aut_rowMat h3 q.1.1 q.1.2 q.2.1 q.2.2)⟩

/-! ### 4. Direct product `Aut_R(W(2)_R) ≃* Aff_2(R) × Aff_2(R)` & group scheme -/

private noncomputable def w2FullChar3Unit11 {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) : Rˣ :=
  have h : θ.rowMat (w2FullBasis R) 1 1 * θ.rowMat (w2FullBasis R) 2 2 = 1 := by
    obtain ⟨p, hθ, _⟩ := w2Full_char3_aut_rowMat_eq h3 θ; rw [hθ]; simp [Units.inv_mul]
  ⟨_, _, h, by rw [mul_comm, h]⟩

private noncomputable def w2FullChar3InvUnit44 {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) : Rˣ :=
  have h : (θ⁻¹).rowMat (w2FullBasis R) 4 4 * θ.rowMat (w2FullBasis R) 4 4 = 1 := by
    obtain ⟨p, hθ, _⟩ := w2Full_char3_aut_eq h3 θ
    rw [hθ, w2FullChar3Aut_inv h3, w2FullChar3Aut_rowMat, w2FullChar3Aut_rowMat]; simp
  ⟨_, _, h, by rw [mul_comm, h]⟩

private lemma prodAff2_of_eq {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    {θ : NonUnitalAlgAut R (W2Full R)} {a b : Rˣ} {c k : R}
    (hθ : θ = w2FullChar3Aut R h3 a b c k) :
    (aff2Mk (θ.rowMat (w2FullBasis R) 1 0) (w2FullChar3Unit11 h3 θ),
     aff2Mk (θ.rowMat (w2FullBasis R) 7 0 * (θ⁻¹).rowMat (w2FullBasis R) 4 4)
       (w2FullChar3InvUnit44 h3 θ)) =
      (aff2Mk (-(c * (↑(a⁻¹) : R))) a⁻¹, aff2Mk (-(k * (↑(b⁻¹) : R))) b⁻¹) := by
  subst hθ; let φ := w2FullChar3Aut R h3 a b c k
  have h44 : (φ⁻¹).rowMat (w2FullBasis R) 4 4 = (↑(b⁻¹) : R) := by
    rw [w2FullChar3Aut_inv h3, w2FullChar3Aut_rowMat]; simp
  rw [show w2FullChar3Unit11 h3 φ = a⁻¹ from Units.ext <| by
      change φ.rowMat (w2FullBasis R) 1 1 = _; rw [w2FullChar3Aut_rowMat]; simp,
    show w2FullChar3InvUnit44 h3 φ = b⁻¹ from Units.ext h44, h44, w2FullChar3Aut_rowMat]; simp

private lemma aff2Mk_neg_inv {R : Type*} [CommRing R] (t : Rˣ) (z : R) :
    aff2Mk (-(-(z * (↑(t⁻¹) : R)) * (↑((t⁻¹)⁻¹) : R))) (t⁻¹)⁻¹ = aff2Mk z t := by
  congr 1; simp [mul_assoc, Units.inv_mul]

/-- When `(3 : R) = 0`, $\mathrm{Aut}_R(W(2)_R) \cong \mathrm{Aff}_2(R) \times \mathrm{Aff}_2(R)$,
sending $M_{a,b,c,k}$ to $\left(\begin{pmatrix} 1 & -c/a \\ 0 & a^{-1} \end{pmatrix},
\begin{pmatrix} 1 & -k/b \\ 0 & b^{-1} \end{pmatrix}\right)$. -/
noncomputable def w2FullChar3AutEquivProdAff2 (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    NonUnitalAlgAut R (W2Full R) ≃* aff2Subgroup R × aff2Subgroup R where
  toFun θ := (aff2Mk (θ.rowMat (w2FullBasis R) 1 0) (w2FullChar3Unit11 h3 θ),
    aff2Mk (θ.rowMat (w2FullBasis R) 7 0 * (θ⁻¹).rowMat (w2FullBasis R) 4 4)
      (w2FullChar3InvUnit44 h3 θ))
  invFun p := w2FullChar3Aut R h3 (aff2DiagUnit p.1)⁻¹ (aff2DiagUnit p.2)⁻¹
    (-(((p.1.1 : Matrix (Fin 2) (Fin 2) R) 0 1) * (↑((aff2DiagUnit p.1)⁻¹) : R)))
    (-(((p.2.1 : Matrix (Fin 2) (Fin 2) R) 0 1) * (↑((aff2DiagUnit p.2)⁻¹) : R)))
  left_inv θ := by
    obtain ⟨p, hθ, _⟩ := w2Full_char3_aut_eq h3 θ
    obtain ⟨h1, h2⟩ := Prod.mk.inj (prodAff2_of_eq h3 hθ); dsimp only
    rw [h1, h2, aff2DiagUnit_aff2Mk, aff2DiagUnit_aff2Mk, aff2Mk_coe_01, aff2Mk_coe_01,
      inv_inv, inv_inv, hθ]; congr 2 <;> simp [mul_assoc, Units.inv_mul]
  right_inv := fun ⟨g₁, g₂⟩ ↦ by
    rcases eq_aff2Mk g₁ with ⟨x₁, u₁, rfl⟩; rcases eq_aff2Mk g₂ with ⟨x₂, u₂, rfl⟩; dsimp only
    rw [aff2DiagUnit_aff2Mk, aff2DiagUnit_aff2Mk, aff2Mk_coe_01, aff2Mk_coe_01,
      prodAff2_of_eq h3 rfl]; exact Prod.ext (aff2Mk_neg_inv u₁ x₁) (aff2Mk_neg_inv u₂ x₂)
  map_mul' θ₁ θ₂ := by
    obtain ⟨⟨⟨a₁, b₁⟩, ⟨c₁, k₁⟩⟩, h₁, _⟩ := w2Full_char3_aut_eq h3 θ₁
    obtain ⟨⟨⟨a₂, b₂⟩, ⟨c₂, k₂⟩⟩, h₂, _⟩ := w2Full_char3_aut_eq h3 θ₂
    have step (u₁ u₂ : Rˣ) (x₁ x₂ : R) :
        aff2Mk (-(((u₁ : R) * x₂ + x₁) * (↑((u₁ * u₂)⁻¹) : R))) (u₁ * u₂)⁻¹ =
          aff2Mk (-(x₁ * (↑(u₁⁻¹) : R))) u₁⁻¹ * aff2Mk (-(x₂ * (↑(u₂⁻¹) : R))) u₂⁻¹ := by
      rw [aff2Mk_mul, _root_.mul_inv_rev, mul_comm u₂⁻¹ u₁⁻¹]; congr 1
      simp only [Units.val_mul]; linear_combination -(x₂ * (↑(u₂⁻¹) : R)) * Units.mul_inv u₁
    change (_, _) = ((_, _) : aff2Subgroup R × aff2Subgroup R)
    rw [prodAff2_of_eq h3 (by rw [h₁, h₂, w2FullChar3Aut_mul]), prodAff2_of_eq h3 h₁,
      prodAff2_of_eq h3 h₂]; exact Prod.ext (step a₁ a₂ c₁ c₂) (step b₁ b₂ k₁ k₂)

@[simp] theorem w2FullChar3AutEquivProdAff2_apply_w2FullChar3Aut {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (a b : Rˣ) (c k : R) :
    w2FullChar3AutEquivProdAff2 R h3 (w2FullChar3Aut R h3 a b c k) =
      (aff2Mk (-(c * (↑(a⁻¹) : R))) a⁻¹, aff2Mk (-(k * (↑(b⁻¹) : R))) b⁻¹) :=
  prodAff2_of_eq h3 rfl

@[simp] theorem w2FullChar3AutEquivProdAff2_symm_apply {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (x : R) (a : Rˣ) (y : R) (b : Rˣ) :
    (w2FullChar3AutEquivProdAff2 R h3).symm (aff2Mk x a, aff2Mk y b) =
      w2FullChar3Aut R h3 a⁻¹ b⁻¹ (-(x * (↑(a⁻¹) : R))) (-(y * (↑(b⁻¹) : R))) := by
  rw [MulEquiv.symm_apply_eq, w2FullChar3AutEquivProdAff2_apply_w2FullChar3Aut,
    aff2Mk_neg_inv, aff2Mk_neg_inv]

@[simp] theorem w2FullChar3AutEquivProdAff2_fst_coe_apply {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 2) :
    ((((w2FullChar3AutEquivProdAff2 R h3 θ).1 : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then if j = 0 then 1 else θ.rowMat (w2FullBasis R) 1 0
      else if j = 0 then 0 else θ.rowMat (w2FullBasis R) 1 1 := (aff2Mk_apply _ _ i j : _)

@[simp] theorem w2FullChar3AutEquivProdAff2_snd_coe_apply {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 2) :
    ((((w2FullChar3AutEquivProdAff2 R h3 θ).2 : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then if j = 0 then 1
        else θ.rowMat (w2FullBasis R) 7 0 * (θ⁻¹).rowMat (w2FullBasis R) 4 4
      else if j = 0 then 0 else (θ⁻¹).rowMat (w2FullBasis R) 4 4 := (aff2Mk_apply _ _ i j : _)

/-- Group isomorphism `NonUnitalAlgAut R (W2Full R) ≃* TauCeti.AffineGroup R ×
TauCeti.AffineGroup R` when `(3 : R) = 0`. -/
noncomputable def w2FullChar3AutEquivProdAffineGroup (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    NonUnitalAlgAut R (W2Full R) ≃* TauCeti.AffineGroup R × TauCeti.AffineGroup R :=
  (w2FullChar3AutEquivProdAff2 R h3).trans
    (MulEquiv.prodCongr (aff2SubgroupEquivAffineGroup R) (aff2SubgroupEquivAffineGroup R))

private def aff2ElemMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    aff2Subgroup R →* aff2Subgroup S where
  toFun g := ⟨Matrix.GeneralLinearGroup.map α g.1, by simp [g.2.1], by simp [g.2.2]⟩
  map_one' := by ext i j; simp
  map_mul' _ _ := by ext i j; simp

section GroupScheme
open CategoryTheory

/-- Direct product group functor $\mathbf{Aff}_2 \times \mathbf{Aff}_2 : \mathbf{Alg}_F \to
\mathbf{Grp}$ sending an `F`-algebra `R` to `aff2Subgroup R × aff2Subgroup R`. -/
def aff2ProdFunctor.{v, u} (F : Type u) [Field F] : CommAlgCat.{v} F ⥤ GrpCat.{v} where
  obj R := GrpCat.of (aff2Subgroup R × aff2Subgroup R)
  map α := GrpCat.ofHom
    { toFun := fun p ↦ (aff2ElemMap α.hom.toRingHom p.1, aff2ElemMap α.hom.toRingHom p.2)
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp }
  map_id R := by apply GrpCat.ext; intro _; apply Prod.ext <;> ext i j <;> simp [aff2ElemMap]
  map_comp α β := by apply GrpCat.ext; intro _; apply Prod.ext <;> ext i j <;> simp [aff2ElemMap]

/-- First projection natural transformation `aff2ProdFunctor F ⟶ aff2Functor F`. -/
def aff2ProdFst.{v, u} (F : Type u) [Field F] :
    aff2ProdFunctor.{v, u} F ⟶ aff2Functor.{v, u} F where
  app R := GrpCat.ofHom (MonoidHom.fst (aff2Subgroup R) (aff2Subgroup R))
  naturality {_ _} _ := GrpCat.ext fun _ ↦ Subtype.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl))

/-- Second projection natural transformation `aff2ProdFunctor F ⟶ aff2Functor F`. -/
def aff2ProdSnd.{v, u} (F : Type u) [Field F] :
    aff2ProdFunctor.{v, u} F ⟶ aff2Functor.{v, u} F where
  app R := GrpCat.ofHom (MonoidHom.snd (aff2Subgroup R) (aff2Subgroup R))
  naturality {_ _} _ := GrpCat.ext fun _ ↦ Subtype.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl))

/-- Universal property of `aff2ProdFunctor F` as the categorical product of `aff2Functor F` with
itself in `CommAlgCat.{v} F ⥤ GrpCat.{v}`. -/
theorem aff2ProdFunctor_universal.{v, u} (F : Type u) [Field F]
    (G : CommAlgCat.{v} F ⥤ GrpCat.{v}) (f₁ f₂ : G ⟶ aff2Functor.{v, u} F) :
    ∃! h : G ⟶ aff2ProdFunctor.{v, u} F,
      h ≫ aff2ProdFst.{v, u} F = f₁ ∧ h ≫ aff2ProdSnd.{v, u} F = f₂ := by
  refine ⟨⟨fun R ↦ GrpCat.ofHom ⟨⟨fun x ↦ (f₁.app R x, f₂.app R x),
      Prod.ext (map_one _) (map_one _)⟩, fun _ _ ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩,
    fun {R S} α ↦ GrpCat.ext fun x ↦ Prod.ext
      (congrArg (fun u : _ ↦ (u x : aff2Subgroup S)) (f₁.naturality α))
      (congrArg (fun u : _ ↦ (u x : aff2Subgroup S)) (f₂.naturality α))⟩,
    ⟨by ext R x; rfl, by ext R x; rfl⟩, fun h' ⟨h'₁, h'₂⟩ ↦ ?_⟩
  ext R x; exact Prod.ext (congrArg (fun u : _ ↦ (u.app R x : aff2Subgroup R)) h'₁)
    (congrArg (fun u : _ ↦ (u.app R x : aff2Subgroup R)) h'₂)

/-- For `F` with `(3 : F) = 0`, `autFunctorW2Full F ≅ aff2ProdFunctor F` (`main.tex:2076`). -/
noncomputable def autFunctorW2FullIsoChar3.{v, u} (F : Type u) [Field F] (h3 : (3 : F) = 0) :
    autFunctorW2Full.{v, u} F ≅ aff2ProdFunctor.{v, u} F :=
  have h3Alg : ∀ (T : CommAlgCat.{v} F), (3 : T) = 0 := fun T ↦ by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F T) h3
  NatIso.ofComponents (fun R ↦ (w2FullChar3AutEquivProdAff2 R (h3Alg R)).toGrpIso)
    fun {R S} α ↦ GrpCat.ext fun (θ : NonUnitalAlgAut R (W2Full R)) ↦ by
      apply Prod.ext <;> refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
      · change ((((w2FullChar3AutEquivProdAff2 S (h3Alg S) (w2FullAutMap α.hom.toRingHom θ)).1 :
            aff2Subgroup S) : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) i j =
          α.hom (((((w2FullChar3AutEquivProdAff2 R (h3Alg R) θ).1 : aff2Subgroup R) :
            GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j)
        fin_cases i <;> fin_cases j <;> simp [-NonUnitalAlgAut.rowMat_apply, w2FullAutMap_rowMat]
      · change ((((w2FullChar3AutEquivProdAff2 S (h3Alg S) (w2FullAutMap α.hom.toRingHom θ)).2 :
            aff2Subgroup S) : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) i j =
          α.hom (((((w2FullChar3AutEquivProdAff2 R (h3Alg R) θ).2 : aff2Subgroup R) :
            GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j)
        fin_cases i <;> fin_cases j <;>
          simp [-NonUnitalAlgAut.rowMat_apply, ← map_inv, w2FullAutMap_rowMat, map_mul]

end GroupScheme

private lemma zmod3_aut_ne_of_rowMat {φ ψ : NonUnitalAlgAut (ZMod 3) (W2Full (ZMod 3))}
    (i j : Fin 8) (h : φ.rowMat (w2FullBasis _) i j ≠ ψ.rowMat (w2FullBasis _) i j) :
    φ ≠ ψ := fun heq ↦ h (congrArg (fun ξ : NonUnitalAlgAut _ _ ↦ ξ.rowMat _ i j) heq)

/-- Non-vacuity check: `NonUnitalAlgAut (ZMod 3) (W2Full (ZMod 3))` is non-abelian. -/
theorem w2FullChar3Aut_nonabelian_zmod3 :
    ∃ φ ψ : NonUnitalAlgAut (ZMod 3) (W2Full (ZMod 3)), φ * ψ ≠ ψ * φ :=
  ⟨w2FullChar3Aut (ZMod 3) rfl (-1) 1 0 0, w2FullChar3Aut (ZMod 3) rfl 1 1 1 0,
    zmod3_aut_ne_of_rowMat 0 2 (by simp only [w2FullChar3Aut_mul, w2FullChar3Aut_rowMat]; decide)⟩

/-- Non-vacuity check over `ZMod 3`: nontrivial elements from the two `Aff₂` factors commute. -/
theorem w2FullChar3Aut_commuting_factors_zmod3 :
    let φ := w2FullChar3Aut (ZMod 3) rfl (-1) 1 1 0
    let ψ := w2FullChar3Aut (ZMod 3) rfl 1 (-1) 0 1
    φ ≠ 1 ∧ ψ ≠ 1 ∧ φ ≠ ψ ∧ φ * ψ = ψ * φ :=
  ⟨zmod3_aut_ne_of_rowMat 0 2 (by rw [w2FullChar3Aut_rowMat, NonUnitalAlgAut.rowMat_one]; decide),
   zmod3_aut_ne_of_rowMat 4 4 (by rw [w2FullChar3Aut_rowMat, NonUnitalAlgAut.rowMat_one]; decide),
   zmod3_aut_ne_of_rowMat 0 2 (by rw [w2FullChar3Aut_rowMat, w2FullChar3Aut_rowMat]; decide),
   by rw [w2FullChar3Aut_mul, w2FullChar3Aut_mul]; rfl⟩

end Papers.arxiv_2301_00388
