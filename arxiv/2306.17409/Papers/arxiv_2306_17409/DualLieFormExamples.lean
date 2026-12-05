module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2306_17409.DifferentialFormCohomology

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Odd-Form Coboundary Obstruction and Dual Lie Algebra Cohomology of Type [12]

This module formalizes the dual Lie algebra grading/basis infrastructure and Example 3.1 in
Section 3.1 of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`), under
standard Lean axioms:

1. **Dual Lie exterior grading equivalences and ordered exterior bases**: defines
   `dualLiePosGrading` (`k`-forms in grade `k + 1`) and `dualLieNegGrading` (`k`-forms in grade
   `-(k + 1)`), relates their generalized Poisson-like cohomology to the direct form-degree
   `integerGrading`, and builds ordered lexicographic bases on `dualLiePosGrading`.
2. **The 4-dimensional Type [12] Lie algebra and Chevalley–Eilenberg differential**: defines
   `TypeTwelveLieAlgebra` on `ℝ^4` with basis `y_1, y_2, y_3, y_4` satisfying
   `[y_1, y_3] = y_1`, `[y_1, y_4] = -y_2`, `[y_2, y_3] = y_2`, `[y_2, y_4] = y_1`, and proves
   `d z_1 = -z_{13} - z_{24}`, `d z_2 = z_{14} - z_{23}`, `d z_3 = d z_4 = 0`.
3. **1-form coboundary matrices, square-zero obstruction, and Betti-number sequences**: for any
   `1`-form `φ = ∑_{i=1}^4 c_i z_i`, proves `[φ, φ] = 0` unconditionally, establishes the exact
   matrix representations `A(0, 2)`, `A(1, 3)`, `A(2, 4)` (and `A(3, 5) = A(4, 6) = 0`), proves
   `d_φ^2(1) = -2 (c_1^2 + c_2^2) z_{1234}` and `d_φ^2 = 0` on `⋀^j` (`j ≥ 1`) so that
   `d_φ ∘ₗ d_φ = 0 ↔ c_1^2 + c_2^2 = 0`, and establishes all three Betti-number sequences
   `[1, 4, 6, 4, 1]`, `[1, 2, 6, 2, 1]`, and `[1, 2, 5, 2, 0]`.

## Main declarations

- `Papers.arxiv_2306_17409.dualLiePosGrading`, `Papers.arxiv_2306_17409.dualLieNegGrading`,
  `Papers.arxiv_2306_17409.dualLiePosCohomologyEquivFormDegree`.
- `Papers.arxiv_2306_17409.TypeTwelveLieAlgebra`, `Papers.arxiv_2306_17409.typeTwelveBasis`,
  `Papers.arxiv_2306_17409.diff_typeTwelveZ`, `Papers.arxiv_2306_17409.typeTwelveOneForm`.
- `Papers.arxiv_2306_17409.typeTwelveMat02`, `Papers.arxiv_2306_17409.typeTwelveMat13`,
  `Papers.arxiv_2306_17409.typeTwelveMat24`,
  `Papers.arxiv_2306_17409.typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff`,
  `Papers.arxiv_2306_17409.typeTwelve_betti_zero_regime`,
  `Papers.arxiv_2306_17409.typeTwelve_betti_c3_ne_zero_c4_eq_zero`,
  `Papers.arxiv_2306_17409.typeTwelve_betti_c4_ne_zero`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  -  (`lines 1034–1094`): `TypeTwelveLieAlgebra`, `diff_typeTwelveZ`,
    `dualLieSuperBracket_typeTwelveOneForm_self`, `toMatrix_transpose_typeTwelvePiece0`,
    `toMatrix_transpose_typeTwelvePiece1`, `toMatrix_transpose_typeTwelvePiece2`,
    `typeTwelveOneForm_coboundaryOp_sq_one`, `typeTwelveOneForm_coboundaryOp_sq_of_pos_deg`,
    `typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff`,
    `typeTwelve_betti_zero_regime`, `typeTwelve_betti_c3_ne_zero_c4_eq_zero`,
    `typeTwelve_betti_c4_ne_zero`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum ExteriorAlgebra Matrix

namespace Papers.arxiv_2306_17409

/-! ### 1. Dual Lie exterior grading equivalences and ordered exterior basis constructors -/

section DualLieGradingAndBasis

/-- Every `ℝ`-module is additive torsion-free. -/
theorem dualLie_isAddTorsionFree_real (M : Type*) [AddCommGroup M] [Module ℝ M] :
    IsAddTorsionFree M where
  eq_of_nsmul_eq_nsmul_of_addCommute {n} hn {x y} _ hxy := by
    have hsub : (n : ℝ) • (x - y) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, smul_sub, hxy, sub_self]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hzero : x - y = 0 := by
      calc
        x - y = ((n : ℝ)⁻¹ * (n : ℝ)) • (x - y) := by rw [inv_mul_cancel₀ hnR, one_smul]
        _ = (n : ℝ)⁻¹ • ((n : ℝ) • (x - y)) := mul_smul _ _ _
        _ = 0 := by rw [hsub, smul_zero]
    exact sub_eq_zero.mp hzero

/-- Positive Lie superalgebra grading `i ↦ integerGrading R (Module.Dual R 𝔪) (i - 1)` on the dual
exterior algebra of `𝔪`, placing `k`-forms `⋀[R]^k (Module.Dual R 𝔪)` in degree `k + 1`. -/
def dualLiePosGrading (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] (i : ℤ) :
    Submodule R (ExteriorAlgebra R (Module.Dual R 𝔪)) :=
  TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1)

theorem dualLiePosGrading_def (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] :
    dualLiePosGrading R 𝔪 =
      fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1) := by rfl

@[simp, grind =]
theorem dualLiePosGrading_apply (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] (i : ℤ) :
    dualLiePosGrading R 𝔪 i =
      TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1) := by rfl

/-- Negative Lie superalgebra grading `i ↦ integerGrading R (Module.Dual R 𝔪) (-i - 1)` on the dual
exterior algebra of `𝔪`, placing `k`-forms `⋀[R]^k (Module.Dual R 𝔪)` in degree `-(k + 1)`. -/
def dualLieNegGrading (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] (i : ℤ) :
    Submodule R (ExteriorAlgebra R (Module.Dual R 𝔪)) :=
  TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (-i - 1)

theorem dualLieNegGrading_def (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] :
    dualLieNegGrading R 𝔪 =
      fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (-i - 1) := by rfl

@[simp, grind =]
theorem dualLieNegGrading_apply (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] (i : ℤ) :
    dualLieNegGrading R 𝔪 i =
      TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (-i - 1) := by rfl

theorem dualLiePosGrading_succ_natCast (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪]
    (k : ℕ) :
    dualLiePosGrading R 𝔪 ((k : ℤ) + 1) = ⋀[R]^k (Module.Dual R 𝔪) := by
  rw [dualLiePosGrading_apply, add_sub_cancel_right, TauCeti.ExteriorAlgebra.integerGrading_natCast]

/-- Canonical `R`-linear equivalence identifying `dualLiePosGrading R 𝔪 (k + 1)` with the `k`-th
dual exterior power `⋀[R]^k (Module.Dual R 𝔪)`. -/
def dualLiePosGradingEquivExteriorPower (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪]
    (k : ℕ) :
    dualLiePosGrading R 𝔪 ((k : ℤ) + 1) ≃ₗ[R] ⋀[R]^k (Module.Dual R 𝔪) :=
  LinearEquiv.ofEq _ _ (dualLiePosGrading_succ_natCast R 𝔪 k)

@[simp, grind =]
theorem coe_dualLiePosGradingEquivExteriorPower (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪]
    [Module R 𝔪] (k : ℕ) (x : dualLiePosGrading R 𝔪 ((k : ℤ) + 1)) :
    (dualLiePosGradingEquivExteriorPower R 𝔪 k x : ExteriorAlgebra R (Module.Dual R 𝔪)) = x.1 := by
  rfl

@[simp, grind =]
theorem coe_dualLiePosGradingEquivExteriorPower_symm (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪]
    [Module R 𝔪] (k : ℕ) (x : ⋀[R]^k (Module.Dual R 𝔪)) :
    ((dualLiePosGradingEquivExteriorPower R 𝔪 k).symm x :
      ExteriorAlgebra R (Module.Dual R 𝔪)) = x.1 := by rfl

/-- Equivalence of `IsCoboundaryOp` between `dualLiePosGrading R 𝔪` and the direct form-degree
grading `TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)`. -/
theorem isCoboundaryOp_dualLiePosGrading_iff_integerGrading {R 𝔪 : Type*} [CommRing R]
    [AddCommGroup 𝔪] [Module R 𝔪] {q : ℤ}
    {Φ : ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪)} :
    IsCoboundaryOp (dualLiePosGrading R 𝔪) q Φ ↔
      IsCoboundaryOp (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) q Φ := by
  refine ⟨fun h ↦ ⟨fun {i x} hx ↦ ?_, h.comp_self⟩, fun h ↦ ⟨fun {i x} hx ↦ ?_, h.comp_self⟩⟩
  · have hm := h.map_mem (i := i + 1) (by simpa [dualLiePosGrading_apply] using hx)
    simpa [dualLiePosGrading_apply, show i + 1 + q - 1 = i + q by ring] using hm
  · have hm := h.map_mem (i := i - 1) hx
    simpa [dualLiePosGrading_apply, show i - 1 + q = i + q - 1 by ring] using hm

/-- Canonical `R`-linear isomorphism identifying `GeneralizedPoissonCohomology` on
`dualLiePosGrading R 𝔪` in grade `i + 1` with `GeneralizedPoissonCohomology` on the direct
form-degree grading `integerGrading R (Module.Dual R 𝔪)` in form degree `i`. -/
def dualLiePosCohomologyEquivFormDegree {R 𝔪 : Type*} [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪]
    {q : ℤ} {Φ : ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hΦ_pos : IsCoboundaryOp (dualLiePosGrading R 𝔪) q Φ)
    (hΦ_form : IsCoboundaryOp (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) q Φ)
    (i : ℤ) :
    GeneralizedPoissonCohomology (dualLiePosGrading R 𝔪) q Φ hΦ_pos (i + 1) ≃ₗ[R]
      GeneralizedPoissonCohomology (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) q Φ
        hΦ_form i :=
  generalizedPoissonCohomologyEquiv hΦ_pos (i + 1) hΦ_form i
    (LinearEquiv.ofEq _ _ (by
      rw [dualLiePosGrading_apply]
      exact congrArg (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) (by ring)))
    (LinearEquiv.ofEq _ _ (by rw [dualLiePosGrading_apply, add_sub_cancel_right]))
    (LinearEquiv.ofEq _ _ (by
      rw [dualLiePosGrading_apply]
      exact congrArg (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪)) (by ring)))
    (fun _ ↦ by rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply])
    (fun _ ↦ by
      rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply, coe_gradedPieceHom_apply])

theorem dualLie_finrank_range_eq_rank_toMatrix_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (b₁ : Module.Basis m ℝ M₁) (b₂ : Module.Basis n ℝ M₂)
    (f : M₁ →ₗ[ℝ] M₂) :
    Module.finrank ℝ (LinearMap.range f) = ((LinearMap.toMatrix b₁ b₂ f)ᵀ).rank := by
  classical
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_range_toLin _ b₂ b₁, Matrix.toLin_toMatrix]

/-- Ordered basis of `dualLiePosGrading ℝ 𝔪 (k + 1)` indexed by `Fin m` from an enumeration of
order embeddings `Fin k ↪o Fin d`. -/
noncomputable def mkDualPosGradingBasis {d k m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin k ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose k) :
    Module.Basis (Fin m) ℝ (dualLiePosGrading ℝ 𝔪 ((k : ℤ) + 1)) :=
  have hc : Fintype.card (Fin m) = Fintype.card (Set.powersetCard (Fin d) k) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin, hcard]
  ((b.dualBasis.exteriorPower k).reindex
    (((Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, hc.trans (Fintype.card_congr Set.powersetCard.ofFinEmbEquiv.symm)⟩)).trans
      Set.powersetCard.ofFinEmbEquiv).symm)).map
    (dualLiePosGradingEquivExteriorPower ℝ 𝔪 k).symm

theorem coe_mkDualPosGradingBasis {d k m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin k ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose k) (j : Fin m) :
    (mkDualPosGradingBasis b f hinj hcard j : ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ιMulti ℝ k (b.dualBasis ∘ f j) := by
  simp [mkDualPosGradingBasis, exteriorPower.ιMulti_family]

/-- Explicit `Fin 1 ↪o Fin d` constructor. -/
def mkFinOrderEmb1 {d : ℕ} (a : Fin d) : Fin 1 ↪o Fin d :=
  OrderEmbedding.ofStrictMono ![a] (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)

@[simp] theorem mkFinOrderEmb1_zero {d : ℕ} (a : Fin d) : mkFinOrderEmb1 a 0 = a := by rfl

/-- Explicit `Fin 2 ↪o Fin d` constructor from `a < b`. -/
def mkFinOrderEmb2 {d : ℕ} (a b : Fin d) (h : a < b) : Fin 2 ↪o Fin d :=
  OrderEmbedding.ofStrictMono ![a, b] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h)

@[simp] theorem mkFinOrderEmb2_zero {d : ℕ} (a b : Fin d) (h : a < b) :
    mkFinOrderEmb2 a b h 0 = a := by rfl
@[simp] theorem mkFinOrderEmb2_one {d : ℕ} (a b : Fin d) (h : a < b) :
    mkFinOrderEmb2 a b h 1 = b := by rfl

/-- Explicit `Fin 3 ↪o Fin d` constructor from `a < b < c`. -/
def mkFinOrderEmb3 {d : ℕ} (a b c : Fin d) (h1 : a < b) (h2 : b < c) : Fin 3 ↪o Fin d :=
  OrderEmbedding.ofStrictMono ![a, b, c] (fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h1 | exact h2 | exact lt_trans h1 h2)

@[simp] theorem mkFinOrderEmb3_zero {d : ℕ} (a b c : Fin d) (h1 : a < b) (h2 : b < c) :
    mkFinOrderEmb3 a b c h1 h2 0 = a := by rfl
@[simp] theorem mkFinOrderEmb3_one {d : ℕ} (a b c : Fin d) (h1 : a < b) (h2 : b < c) :
    mkFinOrderEmb3 a b c h1 h2 1 = b := by rfl
@[simp] theorem mkFinOrderEmb3_two {d : ℕ} (a b c : Fin d) (h1 : a < b) (h2 : b < c) :
    mkFinOrderEmb3 a b c h1 h2 2 = c := by rfl

/-- Explicit `Fin 4 ↪o Fin d` constructor from `a < b < c < e`. -/
def mkFinOrderEmb4 {d : ℕ} (a b c e : Fin d) (h1 : a < b) (h2 : b < c) (h3 : c < e) :
    Fin 4 ↪o Fin d :=
  OrderEmbedding.ofStrictMono ![a, b, c, e] (fun i j hij ↦ by
    have h13 := lt_trans h1 h2; have h24 := lt_trans h2 h3; have h14 := lt_trans h13 h3
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h1 | exact h2 | exact h3 |
        exact h13 | exact h24 | exact h14)

@[simp] theorem mkFinOrderEmb4_zero {d : ℕ} (a b c e : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) : mkFinOrderEmb4 a b c e h1 h2 h3 0 = a := by rfl
@[simp] theorem mkFinOrderEmb4_one {d : ℕ} (a b c e : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) : mkFinOrderEmb4 a b c e h1 h2 h3 1 = b := by rfl
@[simp] theorem mkFinOrderEmb4_two {d : ℕ} (a b c e : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) : mkFinOrderEmb4 a b c e h1 h2 h3 2 = c := by rfl
@[simp] theorem mkFinOrderEmb4_three {d : ℕ} (a b c e : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) : mkFinOrderEmb4 a b c e h1 h2 h3 3 = e := by rfl

/-- Explicit `Fin 5 ↪o Fin d` constructor from `a < b < c < e < g`. -/
def mkFinOrderEmb5 {d : ℕ} (a b c e g : Fin d) (h1 : a < b) (h2 : b < c) (h3 : c < e)
    (h4 : e < g) : Fin 5 ↪o Fin d :=
  OrderEmbedding.ofStrictMono ![a, b, c, e, g] (fun i j hij ↦ by
    have h13 := lt_trans h1 h2; have h24 := lt_trans h2 h3; have h35 := lt_trans h3 h4
    have h14 := lt_trans h13 h3; have h25 := lt_trans h24 h4; have h15 := lt_trans h14 h4
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h1 | exact h2 | exact h3 | exact h4 |
        exact h13 | exact h24 | exact h35 | exact h14 | exact h25 | exact h15)

@[simp] theorem mkFinOrderEmb5_zero {d : ℕ} (a b c e g : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) (h4 : e < g) : mkFinOrderEmb5 a b c e g h1 h2 h3 h4 0 = a := by rfl
@[simp] theorem mkFinOrderEmb5_one {d : ℕ} (a b c e g : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) (h4 : e < g) : mkFinOrderEmb5 a b c e g h1 h2 h3 h4 1 = b := by rfl
@[simp] theorem mkFinOrderEmb5_two {d : ℕ} (a b c e g : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) (h4 : e < g) : mkFinOrderEmb5 a b c e g h1 h2 h3 h4 2 = c := by rfl
@[simp] theorem mkFinOrderEmb5_three {d : ℕ} (a b c e g : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) (h4 : e < g) : mkFinOrderEmb5 a b c e g h1 h2 h3 h4 3 = e := by rfl
@[simp] theorem mkFinOrderEmb5_four {d : ℕ} (a b c e g : Fin d) (h1 : a < b) (h2 : b < c)
    (h3 : c < e) (h4 : e < g) : mkFinOrderEmb5 a b c e g h1 h2 h3 h4 4 = g := by rfl

private theorem dualExterior_ιMulti_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : Fin 0 → M) : ExteriorAlgebra.ιMulti ℝ 0 v = 1 := by
  simp [ExteriorAlgebra.ιMulti_zero_apply]

private theorem dualExterior_ιMulti_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : Fin 1 → M) : ExteriorAlgebra.ιMulti ℝ 1 v = ExteriorAlgebra.ι ℝ (v 0) := by
  simp [ExteriorAlgebra.ιMulti_succ_apply]

private theorem dualExterior_ιMulti_two {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : Fin 2 → M) :
    ExteriorAlgebra.ιMulti ℝ 2 v = ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, dualExterior_ιMulti_one]; rfl

private theorem dualExterior_ιMulti_three {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : Fin 3 → M) :
    ExteriorAlgebra.ιMulti ℝ 3 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) * ExteriorAlgebra.ι ℝ (v 2) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, dualExterior_ιMulti_two, mul_assoc]; rfl

private theorem dualExterior_ιMulti_four {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : Fin 4 → M) :
    ExteriorAlgebra.ιMulti ℝ 4 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) *
        ExteriorAlgebra.ι ℝ (v 2) * ExteriorAlgebra.ι ℝ (v 3) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, dualExterior_ιMulti_three]
  simp only [Matrix.vecTail, mul_assoc]; rfl

private theorem dualExterior_ιMulti_five {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : Fin 5 → M) :
    ExteriorAlgebra.ιMulti ℝ 5 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) *
        ExteriorAlgebra.ι ℝ (v 2) * ExteriorAlgebra.ι ℝ (v 3) * ExteriorAlgebra.ι ℝ (v 4) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, dualExterior_ιMulti_four]
  simp only [Matrix.vecTail, mul_assoc]; rfl

theorem coe_mkDualPosGradingBasis_zero {d m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin 0 ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose 0) (j : Fin m) :
    (mkDualPosGradingBasis (k := 0) b f hinj hcard j :
      ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) = 1 :=
  (coe_mkDualPosGradingBasis (k := 0) b f hinj hcard j).trans (dualExterior_ιMulti_zero _)

theorem coe_mkDualPosGradingBasis_one {d m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin 1 ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose 1) (j : Fin m) :
    (mkDualPosGradingBasis (k := 1) b f hinj hcard j :
      ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) = ExteriorAlgebra.ι ℝ (b.dualBasis (f j 0)) :=
  (coe_mkDualPosGradingBasis (k := 1) b f hinj hcard j).trans (dualExterior_ιMulti_one _)

theorem coe_mkDualPosGradingBasis_two {d m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin 2 ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose 2) (j : Fin m) :
    (mkDualPosGradingBasis (k := 2) b f hinj hcard j :
      ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ι ℝ (b.dualBasis (f j 0)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 1)) :=
  (coe_mkDualPosGradingBasis (k := 2) b f hinj hcard j).trans (dualExterior_ιMulti_two _)

theorem coe_mkDualPosGradingBasis_three {d m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin 3 ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose 3) (j : Fin m) :
    (mkDualPosGradingBasis (k := 3) b f hinj hcard j :
      ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ι ℝ (b.dualBasis (f j 0)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 1)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 2)) :=
  (coe_mkDualPosGradingBasis (k := 3) b f hinj hcard j).trans (dualExterior_ιMulti_three _)

theorem coe_mkDualPosGradingBasis_four {d m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin 4 ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose 4) (j : Fin m) :
    (mkDualPosGradingBasis (k := 4) b f hinj hcard j :
      ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ι ℝ (b.dualBasis (f j 0)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 1)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 2)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 3)) :=
  (coe_mkDualPosGradingBasis (k := 4) b f hinj hcard j).trans (dualExterior_ιMulti_four _)

theorem coe_mkDualPosGradingBasis_five {d m : ℕ} {𝔪 : Type*} [AddCommGroup 𝔪] [Module ℝ 𝔪]
    (b : Module.Basis (Fin d) ℝ 𝔪) (f : Fin m → (Fin 5 ↪o Fin d))
    (hinj : Function.Injective f) (hcard : m = d.choose 5) (j : Fin m) :
    (mkDualPosGradingBasis (k := 5) b f hinj hcard j :
      ExteriorAlgebra ℝ (Module.Dual ℝ 𝔪)) =
      ExteriorAlgebra.ι ℝ (b.dualBasis (f j 0)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 1)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 2)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 3)) *
        ExteriorAlgebra.ι ℝ (b.dualBasis (f j 4)) :=
  (coe_mkDualPosGradingBasis (k := 5) b f hinj hcard j).trans (dualExterior_ιMulti_five _)

end DualLieGradingAndBasis

/-! ### 2. The 4-dimensional Type [12] Lie algebra and its dual exterior algebra -/

section TypeTwelveCarrierAndDiff

/-- The 4-dimensional real Lie algebra of Type [12], spanned by `y_1, y_2, y_3, y_4` with nonzero
brackets `[y_1, y_3] = y_1`, `[y_1, y_4] = -y_2`, `[y_2, y_3] = y_2`, and `[y_2, y_4] = y_1`. -/
@[ext]
structure TypeTwelveLieAlgebra where
  /-- Coordinates `(x_1, x_2, x_3, x_4)` in the standard basis `(y_1, y_2, y_3, y_4)`. -/
  coords : Fin 4 → ℝ

namespace TypeTwelveLieAlgebra

instance instZero : Zero TypeTwelveLieAlgebra := ⟨⟨0⟩⟩
instance instAdd : Add TypeTwelveLieAlgebra := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg TypeTwelveLieAlgebra := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub TypeTwelveLieAlgebra := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulReal : SMul ℝ TypeTwelveLieAlgebra := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp, grind =] theorem zero_coords : (0 : TypeTwelveLieAlgebra).coords = 0 := by rfl
@[simp, grind =]
theorem add_coords (x y : TypeTwelveLieAlgebra) : (x + y).coords = x.coords + y.coords := by rfl
@[simp, grind =] theorem neg_coords (x : TypeTwelveLieAlgebra) : (-x).coords = -x.coords := by rfl
@[simp, grind =]
theorem sub_coords (x y : TypeTwelveLieAlgebra) : (x - y).coords = x.coords - y.coords := by rfl
@[simp, grind =]
theorem smul_coords (r : ℝ) (x : TypeTwelveLieAlgebra) : (r • x).coords = r • x.coords := by rfl

instance instAddCommGroup : AddCommGroup TypeTwelveLieAlgebra where
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  nsmul n x := ⟨n • x.coords⟩
  nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul n x := ⟨n • x.coords⟩
  zsmul_zero' x := by ext i; exact zero_zsmul (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext i; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance instModule : Module ℝ TypeTwelveLieAlgebra where
  one_smul x := by ext i; exact one_smul ℝ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul ℝ (x.coords i)

instance instBracket : Bracket TypeTwelveLieAlgebra TypeTwelveLieAlgebra where
  bracket u v :=
    ⟨![(u.coords 0 * v.coords 2 - u.coords 2 * v.coords 0) +
        (u.coords 1 * v.coords 3 - u.coords 3 * v.coords 1),
      -(u.coords 0 * v.coords 3 - u.coords 3 * v.coords 0) +
        (u.coords 1 * v.coords 2 - u.coords 2 * v.coords 1),
      0, 0]⟩

theorem lie_def (u v : TypeTwelveLieAlgebra) :
    ⁅u, v⁆ =
      ⟨![(u.coords 0 * v.coords 2 - u.coords 2 * v.coords 0) +
          (u.coords 1 * v.coords 3 - u.coords 3 * v.coords 1),
        -(u.coords 0 * v.coords 3 - u.coords 3 * v.coords 0) +
          (u.coords 1 * v.coords 2 - u.coords 2 * v.coords 1),
        0, 0]⟩ := by rfl

@[simp, grind =]
theorem lie_coords (u v : TypeTwelveLieAlgebra) :
    ⁅u, v⁆.coords =
      ![(u.coords 0 * v.coords 2 - u.coords 2 * v.coords 0) +
          (u.coords 1 * v.coords 3 - u.coords 3 * v.coords 1),
        -(u.coords 0 * v.coords 3 - u.coords 3 * v.coords 0) +
          (u.coords 1 * v.coords 2 - u.coords 2 * v.coords 1),
        0, 0] := by rfl

instance instLieRing : LieRing TypeTwelveLieAlgebra where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp <;> ring

instance instLieAlgebra : LieAlgebra ℝ TypeTwelveLieAlgebra where
  lie_smul r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate `ℝ`-linear equivalence `TypeTwelveLieAlgebra ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def equivFun : TypeTwelveLieAlgebra ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := x.coords
  invFun v := ⟨v⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem equivFun_apply (x : TypeTwelveLieAlgebra) : equivFun x = x.coords := by rfl

@[simp, grind =]
theorem equivFun_symm_apply (v : Fin 4 → ℝ) : (equivFun.symm v).coords = v := by rfl

end TypeTwelveLieAlgebra

/-- Standard basis `(y_1, y_2, y_3, y_4)` of `TypeTwelveLieAlgebra`. -/
noncomputable def typeTwelveBasis : Module.Basis (Fin 4) ℝ TypeTwelveLieAlgebra :=
  (Pi.basisFun ℝ (Fin 4)).map TypeTwelveLieAlgebra.equivFun.symm

theorem typeTwelveBasis_def :
    typeTwelveBasis = (Pi.basisFun ℝ (Fin 4)).map TypeTwelveLieAlgebra.equivFun.symm := by rfl

@[simp, grind =]
theorem typeTwelveBasis_coords (i : Fin 4) : (typeTwelveBasis i).coords = Pi.single i 1 := by
  simp [typeTwelveBasis]

@[simp, grind =]
theorem typeTwelveBasis_repr_apply (x : TypeTwelveLieAlgebra) (i : Fin 4) :
    typeTwelveBasis.repr x i = x.coords i := by
  simp [typeTwelveBasis]

@[grind =]
theorem typeTwelveBasis_dualBasis_apply (i : Fin 4) (x : TypeTwelveLieAlgebra) :
    typeTwelveBasis.dualBasis i x = x.coords i := by
  rw [Module.Basis.dualBasis_apply, typeTwelveBasis_repr_apply]

/-- Complete bracket relations on `typeTwelveBasis`. -/
theorem lie_typeTwelveBasis :
    ⁅typeTwelveBasis 0, typeTwelveBasis 1⁆ = 0 ∧
    ⁅typeTwelveBasis 0, typeTwelveBasis 2⁆ = typeTwelveBasis 0 ∧
    ⁅typeTwelveBasis 0, typeTwelveBasis 3⁆ = -typeTwelveBasis 1 ∧
    ⁅typeTwelveBasis 1, typeTwelveBasis 2⁆ = typeTwelveBasis 1 ∧
    ⁅typeTwelveBasis 1, typeTwelveBasis 3⁆ = typeTwelveBasis 0 ∧
    ⁅typeTwelveBasis 2, typeTwelveBasis 3⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> simp)

/-- Dual degree-`1` generator `z_{i+1} = ι(typeTwelveBasis.dualBasis i)`. -/
noncomputable def typeTwelveZ (i : Fin 4) :
    ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  ExteriorAlgebra.ι ℝ (typeTwelveBasis.dualBasis i)

theorem typeTwelveZ_def (i : Fin 4) :
    typeTwelveZ i = ExteriorAlgebra.ι ℝ (typeTwelveBasis.dualBasis i) := by rfl

/-- Ordered `2`-form basis element `z_1 ∧ z_2` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ12 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 1
/-- Ordered `2`-form basis element `z_1 ∧ z_3` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ13 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 2
/-- Ordered `2`-form basis element `z_1 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ14 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 3
/-- Ordered `2`-form basis element `z_2 ∧ z_3` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ23 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 1 * typeTwelveZ 2
/-- Ordered `2`-form basis element `z_2 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ24 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 1 * typeTwelveZ 3
/-- Ordered `2`-form basis element `z_3 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ34 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 2 * typeTwelveZ 3

theorem typeTwelveZ12_def : typeTwelveZ12 = typeTwelveZ 0 * typeTwelveZ 1 := by rfl
theorem typeTwelveZ13_def : typeTwelveZ13 = typeTwelveZ 0 * typeTwelveZ 2 := by rfl
theorem typeTwelveZ14_def : typeTwelveZ14 = typeTwelveZ 0 * typeTwelveZ 3 := by rfl
theorem typeTwelveZ23_def : typeTwelveZ23 = typeTwelveZ 1 * typeTwelveZ 2 := by rfl
theorem typeTwelveZ24_def : typeTwelveZ24 = typeTwelveZ 1 * typeTwelveZ 3 := by rfl
theorem typeTwelveZ34_def : typeTwelveZ34 = typeTwelveZ 2 * typeTwelveZ 3 := by rfl

/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_3` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ123 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 2
/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ124 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 3
/-- Ordered `3`-form basis element `z_1 ∧ z_3 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ134 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 2 * typeTwelveZ 3
/-- Ordered `3`-form basis element `z_2 ∧ z_3 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ234 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 1 * typeTwelveZ 2 * typeTwelveZ 3
/-- Top `4`-form basis element `z_1 ∧ z_2 ∧ z_3 ∧ z_4` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveZ1234 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 2 * typeTwelveZ 3

theorem typeTwelveZ123_def :
    typeTwelveZ123 = typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 2 := by rfl
theorem typeTwelveZ124_def :
    typeTwelveZ124 = typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 3 := by rfl
theorem typeTwelveZ134_def :
    typeTwelveZ134 = typeTwelveZ 0 * typeTwelveZ 2 * typeTwelveZ 3 := by rfl
theorem typeTwelveZ234_def :
    typeTwelveZ234 = typeTwelveZ 1 * typeTwelveZ 2 * typeTwelveZ 3 := by rfl
theorem typeTwelveZ1234_def :
    typeTwelveZ1234 = typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 2 * typeTwelveZ 3 := by rfl

@[simp] private lemma tz_self (i : Fin 4) : typeTwelveZ i * typeTwelveZ i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[simp] private lemma mul_tz_self (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra))
    (i : Fin 4) : x * typeTwelveZ i * typeTwelveZ i = 0 := by
  rw [mul_assoc, tz_self, mul_zero]

private lemma tz_swap {i j : Fin 4} :
    typeTwelveZ i * typeTwelveZ j = -(typeTwelveZ j * typeTwelveZ i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma mul_tz_swap (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra))
    {i j : Fin 4} :
    x * typeTwelveZ i * typeTwelveZ j = -(x * typeTwelveZ j * typeTwelveZ i) := by
  rw [mul_assoc, tz_swap, mul_neg, ← mul_assoc]

@[simp] private lemma tsw10 : typeTwelveZ 1 * typeTwelveZ 0 = -(typeTwelveZ 0 * typeTwelveZ 1) :=
  tz_swap
@[simp] private lemma tsw20 : typeTwelveZ 2 * typeTwelveZ 0 = -(typeTwelveZ 0 * typeTwelveZ 2) :=
  tz_swap
@[simp] private lemma tsw21 : typeTwelveZ 2 * typeTwelveZ 1 = -(typeTwelveZ 1 * typeTwelveZ 2) :=
  tz_swap
@[simp] private lemma tsw30 : typeTwelveZ 3 * typeTwelveZ 0 = -(typeTwelveZ 0 * typeTwelveZ 3) :=
  tz_swap
@[simp] private lemma tsw31 : typeTwelveZ 3 * typeTwelveZ 1 = -(typeTwelveZ 1 * typeTwelveZ 3) :=
  tz_swap
@[simp] private lemma tsw32 : typeTwelveZ 3 * typeTwelveZ 2 = -(typeTwelveZ 2 * typeTwelveZ 3) :=
  tz_swap

@[simp] private lemma mtsw10 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    x * typeTwelveZ 1 * typeTwelveZ 0 = -(x * typeTwelveZ 0 * typeTwelveZ 1) := mul_tz_swap x
@[simp] private lemma mtsw20 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    x * typeTwelveZ 2 * typeTwelveZ 0 = -(x * typeTwelveZ 0 * typeTwelveZ 2) := mul_tz_swap x
@[simp] private lemma mtsw21 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    x * typeTwelveZ 2 * typeTwelveZ 1 = -(x * typeTwelveZ 1 * typeTwelveZ 2) := mul_tz_swap x
@[simp] private lemma mtsw30 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    x * typeTwelveZ 3 * typeTwelveZ 0 = -(x * typeTwelveZ 0 * typeTwelveZ 3) := mul_tz_swap x
@[simp] private lemma mtsw31 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    x * typeTwelveZ 3 * typeTwelveZ 1 = -(x * typeTwelveZ 1 * typeTwelveZ 3) := mul_tz_swap x
@[simp] private lemma mtsw32 (x : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    x * typeTwelveZ 3 * typeTwelveZ 2 = -(x * typeTwelveZ 2 * typeTwelveZ 3) := mul_tz_swap x

private def t12Emb0 : Fin 1 → (Fin 0 ↪o Fin 4) := fun _ ↦
  OrderEmbedding.ofStrictMono ![] (fun i _ _ ↦ Fin.elim0 i)

private def t12Emb1 : Fin 4 → (Fin 1 ↪o Fin 4) := mkFinOrderEmb1

private def t12Emb2 : Fin 6 → (Fin 2 ↪o Fin 4)
  | 0 => mkFinOrderEmb2 0 1 (by decide) | 1 => mkFinOrderEmb2 0 2 (by decide)
  | 2 => mkFinOrderEmb2 0 3 (by decide) | 3 => mkFinOrderEmb2 1 2 (by decide)
  | 4 => mkFinOrderEmb2 1 3 (by decide) | 5 => mkFinOrderEmb2 2 3 (by decide)

private def t12Emb3 : Fin 4 → (Fin 3 ↪o Fin 4)
  | 0 => mkFinOrderEmb3 0 1 2 (by decide) (by decide)
  | 1 => mkFinOrderEmb3 0 1 3 (by decide) (by decide)
  | 2 => mkFinOrderEmb3 0 2 3 (by decide) (by decide)
  | 3 => mkFinOrderEmb3 1 2 3 (by decide) (by decide)

private def t12Emb4 : Fin 1 → (Fin 4 ↪o Fin 4) := fun _ ↦
  mkFinOrderEmb4 0 1 2 3 (by decide) (by decide) (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ TypeTwelveLieAlgebra 1` (`⋀^0`, `[1]`). -/
noncomputable def typeTwelveExtBasis0 :
    Module.Basis (Fin 1) ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 1) :=
  mkDualPosGradingBasis (k := 0) typeTwelveBasis t12Emb0
    (fun i j _ ↦ Subsingleton.elim i j) (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ TypeTwelveLieAlgebra 2` (`⋀^1`, `z_1..z_4`). -/
noncomputable def typeTwelveExtBasis1 :
    Module.Basis (Fin 4) ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 2) :=
  mkDualPosGradingBasis (k := 1) typeTwelveBasis t12Emb1
    (fun i j h ↦ by
      have hv := congrArg (fun g : Fin 1 ↪o Fin 4 ↦ g 0) h
      simpa [t12Emb1] using hv)
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ TypeTwelveLieAlgebra 3` (`⋀^2`, `z_{12}..z_{34}`). -/
noncomputable def typeTwelveExtBasis2 :
    Module.Basis (Fin 6) ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 3) :=
  mkDualPosGradingBasis (k := 2) typeTwelveBasis t12Emb2
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> (dsimp at h; first | rfl | (
        exfalso
        have hv := congrArg (fun g : Fin 2 ↪o Fin 4 ↦ (g 0, g 1)) h
        simp [t12Emb2] at hv)))
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ TypeTwelveLieAlgebra 4` (`⋀^3`, `z_{123}..z_{234}`). -/
noncomputable def typeTwelveExtBasis3 :
    Module.Basis (Fin 4) ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 4) :=
  mkDualPosGradingBasis (k := 3) typeTwelveBasis t12Emb3
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> (dsimp at h; first | rfl | (
        exfalso
        have hv := congrArg (fun g : Fin 3 ↪o Fin 4 ↦ (g 0, g 1, g 2)) h
        simp [t12Emb3] at hv)))
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ TypeTwelveLieAlgebra 5` (`⋀^4`, `[z_{1234}]`). -/
noncomputable def typeTwelveExtBasis4 :
    Module.Basis (Fin 1) ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 5) :=
  mkDualPosGradingBasis (k := 4) typeTwelveBasis t12Emb4
    (fun i j _ ↦ Subsingleton.elim i j) (by decide)

@[simp, grind =]
theorem coe_typeTwelveExtBasis0 (i : Fin 1) :
    (typeTwelveExtBasis0 i : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) = 1 :=
  (coe_mkDualPosGradingBasis (k := 0) typeTwelveBasis t12Emb0 _ _ i).trans
    (dualExterior_ιMulti_zero _)

@[simp, grind =]
theorem coe_typeTwelveExtBasis1 (i : Fin 4) :
    (typeTwelveExtBasis1 i : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) =
      typeTwelveZ i := by
  refine (coe_mkDualPosGradingBasis (k := 1) typeTwelveBasis t12Emb1 _ _ i).trans ?_
  rw [dualExterior_ιMulti_one]
  simp only [Function.comp_apply, ← typeTwelveZ_def]
  simp [t12Emb1]

theorem coe_typeTwelveExtBasis2 :
    (fun m : Fin 6 ↦
        (typeTwelveExtBasis2 m : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra))) =
      ![typeTwelveZ12, typeTwelveZ13, typeTwelveZ14,
        typeTwelveZ23, typeTwelveZ24, typeTwelveZ34] := by
  ext m
  refine (coe_mkDualPosGradingBasis (k := 2) typeTwelveBasis t12Emb2 _ _ m).trans ?_
  rw [dualExterior_ιMulti_two]
  simp only [Function.comp_apply, ← typeTwelveZ_def]
  fin_cases m <;>
    simp [t12Emb2, typeTwelveZ12_def, typeTwelveZ13_def, typeTwelveZ14_def,
      typeTwelveZ23_def, typeTwelveZ24_def, typeTwelveZ34_def]

theorem coe_typeTwelveExtBasis3 :
    (fun m : Fin 4 ↦
        (typeTwelveExtBasis3 m : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra))) =
      ![typeTwelveZ123, typeTwelveZ124, typeTwelveZ134, typeTwelveZ234] := by
  ext m
  refine (coe_mkDualPosGradingBasis (k := 3) typeTwelveBasis t12Emb3 _ _ m).trans ?_
  rw [dualExterior_ιMulti_three]
  simp only [Function.comp_apply, ← typeTwelveZ_def]
  fin_cases m <;>
    simp [t12Emb3, typeTwelveZ123_def, typeTwelveZ124_def,
      typeTwelveZ134_def, typeTwelveZ234_def]

@[simp, grind =]
theorem coe_typeTwelveExtBasis4 (i : Fin 1) :
    (typeTwelveExtBasis4 i : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) =
      typeTwelveZ1234 := by
  refine (coe_mkDualPosGradingBasis (k := 4) typeTwelveBasis t12Emb4 _ _ i).trans ?_
  rw [dualExterior_ιMulti_four]
  simp only [Function.comp_apply, ← typeTwelveZ_def]
  simp [t12Emb4, typeTwelveZ1234_def]

private lemma diff_ι_typeTwelve (α : Module.Dual ℝ TypeTwelveLieAlgebra) :
    ChevalleyEilenberg.diff typeTwelveBasis (ExteriorAlgebra.ι ℝ α) =
      (-α ⁅typeTwelveBasis 0, typeTwelveBasis 1⁆) • typeTwelveZ12 +
      (-α ⁅typeTwelveBasis 0, typeTwelveBasis 2⁆) • typeTwelveZ13 +
      (-α ⁅typeTwelveBasis 0, typeTwelveBasis 3⁆) • typeTwelveZ14 +
      (-α ⁅typeTwelveBasis 1, typeTwelveBasis 2⁆) • typeTwelveZ23 +
      (-α ⁅typeTwelveBasis 1, typeTwelveBasis 3⁆) • typeTwelveZ24 +
      (-α ⁅typeTwelveBasis 2, typeTwelveBasis 3⁆) • typeTwelveZ34 := by
  have f0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
  have f1 : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} := by decide
  have f2 : Finset.univ.filter ((2 : Fin 4) < ·) = {3} := by decide
  have f3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
  rw [ChevalleyEilenberg.diff_ι, ChevalleyEilenberg.oneDiff_def, Fin.sum_univ_four, f0, f1, f2, f3]
  simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Finset.sum_empty,
    ← typeTwelveZ_def, ← typeTwelveZ12_def, ← typeTwelveZ13_def, ← typeTwelveZ14_def,
    ← typeTwelveZ23_def, ← typeTwelveZ24_def, ← typeTwelveZ34_def, add_zero]
  abel

/-- Chevalley–Eilenberg differential on the dual generators `(z_1, z_2, z_3, z_4)` of
`TypeTwelveLieAlgebra`: `d z_1 = -z_{13} - z_{24}`, `d z_2 = z_{14} - z_{23}`, and
`d z_3 = d z_4 = 0`. -/
theorem diff_typeTwelveZ :
    (fun i : Fin 4 ↦ ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ i)) =
      ![-typeTwelveZ13 - typeTwelveZ24, typeTwelveZ14 - typeTwelveZ23, 0, 0] := by
  obtain ⟨l01, l02, l03, l12, l13, l23⟩ := lie_typeTwelveBasis
  ext i
  fin_cases i <;>
  · dsimp
    rw [typeTwelveZ_def, diff_ι_typeTwelve, l01, l02, l03, l12, l13, l23]
    simp [sub_eq_add_neg]

@[simp] private lemma diff_tz0 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 0) = -typeTwelveZ13 - typeTwelveZ24 :=
  congrFun diff_typeTwelveZ 0

@[simp] private lemma diff_tz1 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 1) = typeTwelveZ14 - typeTwelveZ23 :=
  congrFun diff_typeTwelveZ 1

@[simp] private lemma diff_tz2 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 2) = 0 :=
  congrFun diff_typeTwelveZ 2

@[simp] private lemma diff_tz3 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 3) = 0 :=
  congrFun diff_typeTwelveZ 3

private lemma diff_tz_mul (i : Fin 4)
    (ω : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ i * ω) =
      ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ i) * ω -
        typeTwelveZ i * ChevalleyEilenberg.diff typeTwelveBasis ω := by
  rw [typeTwelveZ_def, ChevalleyEilenberg.diff_mul_of_mem_exteriorPower typeTwelveBasis
    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _) ω, pow_one, neg_one_smul, sub_eq_add_neg]

@[simp] private lemma diff_tz01 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 0 * typeTwelveZ 1) =
      (2 : ℝ) • typeTwelveZ123 := by
  rw [diff_tz_mul]
  simp [typeTwelveZ13_def, typeTwelveZ14_def, typeTwelveZ23_def, typeTwelveZ24_def,
    typeTwelveZ123_def, sub_eq_add_neg, add_mul, mul_add, ← mul_assoc, two_smul]

@[simp] private lemma diff_tz02 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 0 * typeTwelveZ 2) = typeTwelveZ234 := by
  rw [diff_tz_mul]
  simp [typeTwelveZ13_def, typeTwelveZ24_def, typeTwelveZ234_def, sub_eq_add_neg, add_mul]

@[simp] private lemma diff_tz03 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 0 * typeTwelveZ 3) = -typeTwelveZ134 := by
  rw [diff_tz_mul]
  simp [typeTwelveZ13_def, typeTwelveZ24_def, typeTwelveZ134_def, sub_eq_add_neg, add_mul]

@[simp] private lemma diff_tz12_prod :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 1 * typeTwelveZ 2) = -typeTwelveZ134 := by
  rw [diff_tz_mul]
  simp [typeTwelveZ14_def, typeTwelveZ23_def, typeTwelveZ134_def, sub_eq_add_neg, add_mul]

@[simp] private lemma diff_tz13_prod :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 1 * typeTwelveZ 3) = -typeTwelveZ234 := by
  rw [diff_tz_mul]
  simp [typeTwelveZ14_def, typeTwelveZ23_def, typeTwelveZ234_def, sub_eq_add_neg, add_mul]

@[simp] private lemma diff_tz23_prod :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 2 * typeTwelveZ 3) = 0 := by
  rw [diff_tz_mul]; simp

private lemma tz12_mem : typeTwelveZ12 ∈ ⋀[ℝ]^2 (Module.Dual ℝ TypeTwelveLieAlgebra) := by
  have hb0 : (typeTwelveExtBasis2 0 : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) =
      typeTwelveZ12 := congrFun coe_typeTwelveExtBasis2 0
  rw [← hb0, ← dualLiePosGrading_succ_natCast ℝ _ 2]
  exact (typeTwelveExtBasis2 0).2

@[simp] private lemma diff_tz012 :
    ChevalleyEilenberg.diff typeTwelveBasis
      (typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 2) = 0 := by
  rw [← typeTwelveZ12_def,
    ChevalleyEilenberg.diff_mul_of_mem_exteriorPower typeTwelveBasis tz12_mem]
  simp [typeTwelveZ12_def, typeTwelveZ123_def]

@[simp] private lemma diff_tz013 :
    ChevalleyEilenberg.diff typeTwelveBasis (typeTwelveZ 0 * typeTwelveZ 1 * typeTwelveZ 3) =
      (2 : ℝ) • typeTwelveZ1234 := by
  rw [← typeTwelveZ12_def,
    ChevalleyEilenberg.diff_mul_of_mem_exteriorPower typeTwelveBasis tz12_mem]
  simp [typeTwelveZ12_def, typeTwelveZ123_def, typeTwelveZ1234_def]

@[simp] private lemma diff_tz023 :
    ChevalleyEilenberg.diff typeTwelveBasis
      (typeTwelveZ 0 * typeTwelveZ 2 * typeTwelveZ 3) = 0 := by
  rw [mul_assoc, diff_tz_mul]
  simp [typeTwelveZ13_def, typeTwelveZ24_def, sub_eq_add_neg, add_mul, ← mul_assoc]

@[simp] private lemma diff_tz123_prod :
    ChevalleyEilenberg.diff typeTwelveBasis
      (typeTwelveZ 1 * typeTwelveZ 2 * typeTwelveZ 3) = 0 := by
  rw [mul_assoc, diff_tz_mul]
  simp [typeTwelveZ14_def, typeTwelveZ23_def, sub_eq_add_neg, add_mul, ← mul_assoc]

end TypeTwelveCarrierAndDiff

/-! ### 3. 1-form coboundary matrices, square-zero obstruction, and Betti regimes on Type [12] -/

section TypeTwelveCohomology

/-- General `1`-form `φ = ∑_{i=1}^4 c_i z_i` on `TypeTwelveLieAlgebra*`. -/
noncomputable def typeTwelveOneForm (c : Fin 4 → ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra) :=
  ∑ i : Fin 4, c i • typeTwelveZ i

theorem typeTwelveOneForm_def (c : Fin 4 → ℝ) :
    typeTwelveOneForm c = ∑ i : Fin 4, c i • typeTwelveZ i := by rfl

theorem typeTwelveOneForm_eq (c : Fin 4 → ℝ) :
    typeTwelveOneForm c =
      c 0 • typeTwelveZ 0 + c 1 • typeTwelveZ 1 +
        c 2 • typeTwelveZ 2 + c 3 • typeTwelveZ 3 := by
  rw [typeTwelveOneForm_def, Fin.sum_univ_four]

theorem typeTwelveOneForm_mem_exteriorPower (c : Fin 4 → ℝ) :
    typeTwelveOneForm c ∈ ⋀[ℝ]^1 (Module.Dual ℝ TypeTwelveLieAlgebra) := by
  rw [typeTwelveOneForm_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)

theorem typeTwelveOneForm_mem_posGrading (c : Fin 4 → ℝ) :
    typeTwelveOneForm c ∈ dualLiePosGrading ℝ TypeTwelveLieAlgebra 2 := by
  rw [show (2 : ℤ) = (1 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
  exact typeTwelveOneForm_mem_exteriorPower c

/-- For every `c : Fin 4 → ℝ`, `typeTwelveOneForm c` automatically satisfies `[φ, φ] = 0`. -/
@[simp, grind =]
theorem dualLieSuperBracket_typeTwelveOneForm_self (c : Fin 4 → ℝ) :
    dualLieSuperBracket typeTwelveBasis (typeTwelveOneForm c) (typeTwelveOneForm c) = 0 := by
  let _ := dualLie_isAddTorsionFree_real (ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra))
  exact dualLieSuperBracket_self_eq_zero_of_odd typeTwelveBasis odd_one
    (typeTwelveOneForm_mem_exteriorPower c)

/-- Homogeneous degree-`2` shift of `d_φ` on `dualLiePosGrading ℝ TypeTwelveLieAlgebra` for every
`c : Fin 4 → ℝ`. -/
theorem typeTwelveOneForm_coboundaryOp_mem (c : Fin 4 → ℝ) ⦃i : ℤ⦄
    ⦃U : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)⦄
    (hU : U ∈ dualLiePosGrading ℝ TypeTwelveLieAlgebra i) :
    coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) U ∈
      dualLiePosGrading ℝ TypeTwelveLieAlgebra (i + 2) :=
  coboundaryOp_mem (isGradedLieAlgebra_dualLie_pos typeTwelveBasis)
    (typeTwelveOneForm_mem_posGrading c) hU

/-- Row-matrix `A(0, 2)` (`1 × 6`) of `d_φ : ⋀^0 → ⋀^2` on `TypeTwelveLieAlgebra*`. -/
def typeTwelveMat02 (c : Fin 4 → ℝ) : Matrix (Fin 1) (Fin 6) ℝ :=
  Matrix.of ![![0, c 0, -c 1, c 1, c 0, 0]]

theorem typeTwelveMat02_def (c : Fin 4 → ℝ) :
    typeTwelveMat02 c = Matrix.of ![![0, c 0, -c 1, c 1, c 0, 0]] := by rfl

/-- Row-matrix `A(1, 3)` (`4 × 4`) of `d_φ : ⋀^1 → ⋀^3` on `TypeTwelveLieAlgebra*`. -/
def typeTwelveMat13 (c : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2 * c 1, 0, -c 3, c 2], ![-2 * c 0, 0, -c 2, -c 3],
    ![0, 0, c 1, -c 0], ![0, 0, c 0, c 1]]

theorem typeTwelveMat13_def (c : Fin 4 → ℝ) :
    typeTwelveMat13 c =
      Matrix.of ![![2 * c 1, 0, -c 3, c 2], ![-2 * c 0, 0, -c 2, -c 3],
        ![0, 0, c 1, -c 0], ![0, 0, c 0, c 1]] := by rfl

/-- Row-matrix `A(2, 4)` (`6 × 1`) of `d_φ : ⋀^2 → ⋀^4` on `TypeTwelveLieAlgebra*`. -/
def typeTwelveMat24 (c : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of ![![-2 * c 3], ![0], ![2 * c 1], ![0], ![-2 * c 0], ![0]]

theorem typeTwelveMat24_def (c : Fin 4 → ℝ) :
    typeTwelveMat24 c =
      Matrix.of ![![-2 * c 3], ![0], ![2 * c 1], ![0], ![-2 * c 0], ![0]] := by rfl

/-- Action of `d_φ` on `1 ∈ ⋀^0`. -/
theorem coboundaryOp_typeTwelveOneForm_one (c : Fin 4 → ℝ) :
    coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) 1 =
      c 0 • typeTwelveZ13 - c 1 • typeTwelveZ14 +
        c 1 • typeTwelveZ23 + c 0 • typeTwelveZ24 := by
  rw [dualLie_coboundaryOp_of_odd typeTwelveBasis odd_one
    (typeTwelveOneForm_mem_exteriorPower c), mul_one, typeTwelveOneForm_eq]
  simp [sub_eq_add_neg]; abel

/-- Action of `d_φ` on the `1`-form basis `[z_1, z_2, z_3, z_4]`. -/
theorem coboundaryOp_typeTwelveOneForm_on_basis1 (c : Fin 4 → ℝ) :
    (fun i : Fin 4 ↦
        coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)
          (typeTwelveZ i)) =
      ![(2 * c 1) • typeTwelveZ123 - c 3 • typeTwelveZ134 + c 2 • typeTwelveZ234,
        (-2 * c 0) • typeTwelveZ123 - c 2 • typeTwelveZ134 - c 3 • typeTwelveZ234,
        c 1 • typeTwelveZ134 - c 0 • typeTwelveZ234,
        c 0 • typeTwelveZ134 + c 1 • typeTwelveZ234] := by
  ext i
  rw [dualLie_coboundaryOp_of_odd typeTwelveBasis odd_one (typeTwelveOneForm_mem_exteriorPower c),
    typeTwelveOneForm_eq]
  fin_cases i
  · dsimp
    have h2 : c 1 * 2 = 2 * c 1 := mul_comm _ _
    simp [add_mul, smul_smul, sub_eq_add_neg, h2]; abel
  · dsimp
    have h2 : c 0 * 2 = 2 * c 0 := mul_comm _ _
    simp [add_mul, smul_smul, sub_eq_add_neg, h2]; abel
  · dsimp; simp [add_mul, sub_eq_add_neg]
  · dsimp; simp [add_mul]; abel

/-- Action of `d_φ` on the `2`-form basis `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]`. -/
theorem coboundaryOp_typeTwelveOneForm_on_basis2 (c : Fin 4 → ℝ) :
    (fun m : Fin 6 ↦
        coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)
          (![typeTwelveZ12, typeTwelveZ13, typeTwelveZ14,
            typeTwelveZ23, typeTwelveZ24, typeTwelveZ34] m)) =
      ![(-2 * c 3) • typeTwelveZ1234, 0, (2 * c 1) • typeTwelveZ1234,
        0, (-2 * c 0) • typeTwelveZ1234, 0] := by
  ext m
  rw [dualLie_coboundaryOp_of_odd typeTwelveBasis odd_one (typeTwelveOneForm_mem_exteriorPower c),
    typeTwelveOneForm_eq]
  fin_cases m
  · dsimp; simp [typeTwelveZ12_def, add_mul, ← mul_assoc, smul_smul]; congr 1; ring
  · dsimp; simp [typeTwelveZ13_def, add_mul, ← mul_assoc]
  · dsimp; simp [typeTwelveZ14_def, add_mul, ← mul_assoc, smul_smul]; congr 1; ring
  · dsimp; simp [typeTwelveZ23_def, add_mul, ← mul_assoc]
  · dsimp; simp [typeTwelveZ24_def, add_mul, ← mul_assoc, smul_smul]; congr 1; ring
  · dsimp; simp [typeTwelveZ34_def, add_mul, ← mul_assoc]

/-- `d_φ` vanishes on `⋀^j (TypeTwelveLieAlgebra*)` whenever `3 ≤ j` (`A(3, 5) = A(4, 6) = 0`). -/
theorem coboundaryOp_typeTwelveOneForm_eq_zero_of_three_le (c : Fin 4 → ℝ) {j : ℕ} (hj : 3 ≤ j)
    {U : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)}
    (hU : U ∈ ⋀[ℝ]^j (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) U = 0 := by
  have hm : coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) U ∈
      dualLiePosGrading ℝ TypeTwelveLieAlgebra (((j : ℤ) + 1) + 2) :=
    typeTwelveOneForm_coboundaryOp_mem c (by rwa [dualLiePosGrading_succ_natCast])
  rw [show ((j : ℤ) + 1) + 2 = ((j + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
    dualLiePosGrading_succ_natCast,
    exteriorPower_dual_eq_bot_of_card_lt typeTwelveBasis (by simp; omega), Submodule.mem_bot] at hm
  exact hm

/-- Exact matrix representation `(toMatrix ... (gradedPieceHom ... 1))ᵀ = A(0, 2)` for all `c`. -/
theorem toMatrix_transpose_typeTwelvePiece0 (c : Fin 4 → ℝ) :
    (LinearMap.toMatrix typeTwelveExtBasis0 typeTwelveExtBasis2
      (gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
        (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
        (typeTwelveOneForm_coboundaryOp_mem c) 1))ᵀ =
      typeTwelveMat02 c := by
  let f := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
    (typeTwelveOneForm_coboundaryOp_mem c) 1
  have hb1 := congrFun coe_typeTwelveExtBasis2 1
  have hb2 := congrFun coe_typeTwelveExtBasis2 2
  have hb3 := congrFun coe_typeTwelveExtBasis2 3
  have hb4 := congrFun coe_typeTwelveExtBasis2 4
  have hf0 : f (typeTwelveExtBasis0 0) =
      c 0 • typeTwelveExtBasis2 1 - c 1 • typeTwelveExtBasis2 2 +
        c 1 • typeTwelveExtBasis2 3 + c 0 • typeTwelveExtBasis2 4 :=
    Subtype.ext (by
      simpa [f, coe_typeTwelveExtBasis0, hb1, hb2, hb3, hb4] using
        coboundaryOp_typeTwelveOneForm_one c)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (typeTwelveExtBasis2.repr (f (typeTwelveExtBasis0 i))) j = typeTwelveMat02 c i j
  fin_cases i
  fin_cases j <;> simp [hf0, typeTwelveMat02_def]

/-- Exact matrix representation `(toMatrix ... (gradedPieceHom ... 2))ᵀ = A(1, 3)` for all `c`. -/
theorem toMatrix_transpose_typeTwelvePiece1 (c : Fin 4 → ℝ) :
    (LinearMap.toMatrix typeTwelveExtBasis1 typeTwelveExtBasis3
      (gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
        (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
        (typeTwelveOneForm_coboundaryOp_mem c) 2))ᵀ =
      typeTwelveMat13 c := by
  let f := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
    (typeTwelveOneForm_coboundaryOp_mem c) 2
  have hb := coboundaryOp_typeTwelveOneForm_on_basis1 c
  have hc0 := congrFun coe_typeTwelveExtBasis3 0
  have hc2 := congrFun coe_typeTwelveExtBasis3 2
  have hc3 := congrFun coe_typeTwelveExtBasis3 3
  have hf0 : f (typeTwelveExtBasis1 0) =
      (2 * c 1) • typeTwelveExtBasis3 0 - c 3 • typeTwelveExtBasis3 2 +
        c 2 • typeTwelveExtBasis3 3 :=
    Subtype.ext (by simpa [f, coe_typeTwelveExtBasis1, hc0, hc2, hc3] using congrFun hb 0)
  have hf1 : f (typeTwelveExtBasis1 1) =
      (-2 * c 0) • typeTwelveExtBasis3 0 - c 2 • typeTwelveExtBasis3 2 -
        c 3 • typeTwelveExtBasis3 3 :=
    Subtype.ext (by simpa [f, coe_typeTwelveExtBasis1, hc0, hc2, hc3] using congrFun hb 1)
  have hf2 : f (typeTwelveExtBasis1 2) =
      c 1 • typeTwelveExtBasis3 2 - c 0 • typeTwelveExtBasis3 3 :=
    Subtype.ext (by simpa [f, coe_typeTwelveExtBasis1, hc2, hc3] using congrFun hb 2)
  have hf3 : f (typeTwelveExtBasis1 3) =
      c 0 • typeTwelveExtBasis3 2 + c 1 • typeTwelveExtBasis3 3 :=
    Subtype.ext (by simpa [f, coe_typeTwelveExtBasis1, hc2, hc3] using congrFun hb 3)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (typeTwelveExtBasis3.repr (f (typeTwelveExtBasis1 i))) j = typeTwelveMat13 c i j
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, typeTwelveMat13_def]

/-- Exact matrix representation `(toMatrix ... (gradedPieceHom ... 3))ᵀ = A(2, 4)` for all `c`. -/
theorem toMatrix_transpose_typeTwelvePiece2 (c : Fin 4 → ℝ) :
    (LinearMap.toMatrix typeTwelveExtBasis2 typeTwelveExtBasis4
      (gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
        (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
        (typeTwelveOneForm_coboundaryOp_mem c) 3))ᵀ =
      typeTwelveMat24 c := by
  let f := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
    (typeTwelveOneForm_coboundaryOp_mem c) 3
  have hb := coboundaryOp_typeTwelveOneForm_on_basis2 c
  have hc0 := coe_typeTwelveExtBasis4 0
  have hf : ∀ m : Fin 6,
      (f (typeTwelveExtBasis2 m) : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) =
        ![(-2 * c 3) • typeTwelveZ1234, 0, (2 * c 1) • typeTwelveZ1234,
          0, (-2 * c 0) • typeTwelveZ1234, 0] m := fun m ↦ by
    simpa [f, congrFun coe_typeTwelveExtBasis2 m] using congrFun hb m
  have hf0 : f (typeTwelveExtBasis2 0) = (-2 * c 3) • typeTwelveExtBasis4 0 :=
    Subtype.ext (by simpa [hc0] using hf 0)
  have hf1 : f (typeTwelveExtBasis2 1) = 0 := Subtype.ext (hf 1)
  have hf2 : f (typeTwelveExtBasis2 2) = (2 * c 1) • typeTwelveExtBasis4 0 :=
    Subtype.ext (by simpa [hc0] using hf 2)
  have hf3 : f (typeTwelveExtBasis2 3) = 0 := Subtype.ext (hf 3)
  have hf4 : f (typeTwelveExtBasis2 4) = (-2 * c 0) • typeTwelveExtBasis4 0 :=
    Subtype.ext (by simpa [hc0] using hf 4)
  have hf5 : f (typeTwelveExtBasis2 5) = 0 := Subtype.ext (hf 5)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (typeTwelveExtBasis4.repr (f (typeTwelveExtBasis2 i))) j = typeTwelveMat24 c i j
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, hf4, hf5, typeTwelveMat24_def]

/-- Square of `d_φ` on `1 ∈ ⋀^0`: `d_φ(d_φ(1)) = -2 (c_1^2 + c_2^2) z_{1234}`. -/
theorem typeTwelveOneForm_coboundaryOp_sq_one (c : Fin 4 → ℝ) :
    let dφ := coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)
    dφ (dφ 1) = (-2 * (c 0 ^ 2 + c 1 ^ 2)) • typeTwelveZ1234 := by
  intro dφ
  have hb := coboundaryOp_typeTwelveOneForm_on_basis2 c
  have h13 := congrFun hb 1
  have h14 := congrFun hb 2
  have h23 := congrFun hb 3
  have h24 := congrFun hb 4
  dsimp at h13 h14 h23 h24
  change dφ (dφ 1) = _
  rw [coboundaryOp_typeTwelveOneForm_one c, map_add, map_add, map_sub,
    map_smul, map_smul, map_smul, map_smul, h13, h14, h23, h24]
  simp only [smul_zero, zero_sub, add_zero, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  ring

/-- `d_φ ∘ d_φ` vanishes identically on `⋀^j (TypeTwelveLieAlgebra*)` for every `j ≥ 1`. -/
theorem typeTwelveOneForm_coboundaryOp_sq_of_pos_deg (c : Fin 4 → ℝ) {j : ℕ} (hj : 1 ≤ j)
    {U : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)}
    (hU : U ∈ ⋀[ℝ]^j (Module.Dual ℝ TypeTwelveLieAlgebra)) :
    let dφ := coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)
    dφ (dφ U) = 0 := by
  intro dφ
  have hm1 : dφ U ∈ ⋀[ℝ]^(j + 2) (Module.Dual ℝ TypeTwelveLieAlgebra) := by
    have hm := typeTwelveOneForm_coboundaryOp_mem c
      (by rwa [dualLiePosGrading_succ_natCast] :
        U ∈ dualLiePosGrading ℝ TypeTwelveLieAlgebra ((j : ℤ) + 1))
    rwa [show ((j : ℤ) + 1) + 2 = ((j + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
      dualLiePosGrading_succ_natCast] at hm
  exact coboundaryOp_typeTwelveOneForm_eq_zero_of_three_le c (by omega) hm1

private lemma typeTwelveZ1234_ne_zero : typeTwelveZ1234 ≠ 0 := by
  rw [← coe_typeTwelveExtBasis4 0]
  exact fun h ↦ typeTwelveExtBasis4.ne_zero 0 (Subtype.ext h)

/-- **Square-zero criterion on `TypeTwelveLieAlgebra*`**: despite `[φ, φ] = 0` holding for all `c`,
`d_φ ∘ₗ d_φ = 0` holds if and only if `c 0 ^ 2 + c 1 ^ 2 = 0` (equivalently `c 0 = 0 ∧ c 1 = 0`). -/
theorem typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff (c : Fin 4 → ℝ) :
    let dφ := coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)
    (dφ ∘ₗ dφ = 0 ↔ c 0 ^ 2 + c 1 ^ 2 = 0) ∧
    (c 0 ^ 2 + c 1 ^ 2 = 0 ↔ c 0 = 0 ∧ c 1 = 0) := by
  intro dφ
  have hsum : c 0 ^ 2 + c 1 ^ 2 = 0 ↔ c 0 = 0 ∧ c 1 = 0 := by
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
    have h0le : 0 ≤ c 0 ^ 2 := sq_nonneg (c 0)
    have h1le : 0 ≤ c 1 ^ 2 := sq_nonneg (c 1)
    have h0sq : c 0 ^ 2 = 0 := le_antisymm (by linarith) h0le
    have h1sq : c 1 ^ 2 = 0 := le_antisymm (by linarith) h1le
    exact ⟨pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h0sq,
      pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h1sq⟩
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, hsum⟩
  · have h1 : dφ (dφ 1) = 0 := by simpa using LinearMap.congr_fun h 1
    rw [typeTwelveOneForm_coboundaryOp_sq_one c, smul_eq_zero] at h1
    rcases h1 with hsc | hz
    · linarith
    · exact False.elim (typeTwelveZ1234_ne_zero hz)
  · classical
    apply LinearMap.ext
    intro U
    let 𝒟 : ℕ → Submodule ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra)) :=
      fun n ↦ ⋀[ℝ]^n (Module.Dual ℝ TypeTwelveLieAlgebra)
    rw [← DirectSum.sum_support_decompose 𝒟 U, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let x := (DirectSum.decompose 𝒟 U j : ExteriorAlgebra ℝ (Module.Dual ℝ TypeTwelveLieAlgebra))
    have hx : x ∈ 𝒟 j := (DirectSum.decompose 𝒟 U j).2
    change dφ (dφ x) = 0
    cases j with
    | zero =>
      have hx' : x ∈ dualLiePosGrading ℝ TypeTwelveLieAlgebra 1 := by
        rwa [show (1 : ℤ) = (0 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
      let y : dualLiePosGrading ℝ TypeTwelveLieAlgebra 1 := ⟨x, hx'⟩
      have hy : y = (typeTwelveExtBasis0.repr y 0) • typeTwelveExtBasis0 0 := by
        simpa using (typeTwelveExtBasis0.sum_repr y).symm
      have hval : x = (typeTwelveExtBasis0.repr y 0) • 1 := by
        simpa [coe_typeTwelveExtBasis0] using congrArg Subtype.val hy
      rw [hval, map_smul, map_smul, typeTwelveOneForm_coboundaryOp_sq_one c, h, mul_zero,
        zero_smul, smul_zero]
    | succ k =>
      exact typeTwelveOneForm_coboundaryOp_sq_of_pos_deg c (Nat.succ_le_succ (Nat.zero_le k)) hx

/-- Explicit non-integrability witness: whenever `c 0 ≠ 0 ∨ c 1 ≠ 0`, `[φ, φ] = 0` holds while
`d_φ ∘ₗ d_φ ≠ 0`. -/
theorem typeTwelveOneForm_bracket_zero_and_coboundaryOp_sq_ne_zero {c : Fin 4 → ℝ}
    (hc : c 0 ≠ 0 ∨ c 1 ≠ 0) :
    dualLieSuperBracket typeTwelveBasis (typeTwelveOneForm c) (typeTwelveOneForm c) = 0 ∧
      coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) ∘ₗ
        coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) ≠ 0 := by
  obtain ⟨hiff, hsum⟩ := typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff c
  refine ⟨dualLieSuperBracket_typeTwelveOneForm_self c, fun h0 ↦ ?_⟩
  obtain ⟨hc0, hc1⟩ := hsum.mp (hiff.mp h0)
  rcases hc with h | h <;> exact h (by assumption)

/-- When `c 0 ^ 2 + c 1 ^ 2 = 0`, `d_φ` is a degree-`2` coboundary operator on
`dualLiePosGrading ℝ TypeTwelveLieAlgebra` (and degree `-2` on `dualLieNegGrading`). -/
theorem typeTwelveOneForm_isCoboundaryOp {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0) :
    IsCoboundaryOp (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) :=
  ⟨typeTwelveOneForm_coboundaryOp_mem c,
    (typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff c).1.mpr hc⟩

theorem typeTwelveOneForm_isCoboundaryOp_neg {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0) :
    IsCoboundaryOp (dualLieNegGrading ℝ TypeTwelveLieAlgebra) (-2)
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) := by
  rw [dualLieNegGrading_def]
  exact isCoboundaryOp_cdga_neg_iff_pos.mpr (typeTwelveOneForm_isCoboundaryOp hc)

private lemma dualLiePosGrading_typeTwelve_eq_bot_of_not_Icc {i : ℤ} (hi : i < 1 ∨ 5 < i) :
    dualLiePosGrading ℝ TypeTwelveLieAlgebra i = ⊥ := by
  rw [dualLiePosGrading_apply]
  rcases hi with hlt | hgt
  · exact TauCeti.ExteriorAlgebra.integerGrading_of_neg (by omega)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
    rw [hk, TauCeti.ExteriorAlgebra.integerGrading_natCast]
    exact exteriorPower_dual_eq_bot_of_card_lt typeTwelveBasis (by simp; omega)

private lemma finrank_range_typeTwelve_zero_of_out {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0)
    {i : ℤ} (hi : i < 1 ∨ 3 < i) :
    let hΦ := typeTwelveOneForm_isCoboundaryOp hc
    Module.finrank ℝ (LinearMap.range (gradedPieceHom
      (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c))
      hΦ.map_mem i)) = 0 := by
  intro hΦ
  let f := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ.map_mem i
  have : Subsingleton (LinearMap.range f) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    rcases hi with hlt | hgt
    · have hbot := dualLiePosGrading_typeTwelve_eq_bot_of_not_Icc (i := i) (Or.inl hlt)
      obtain ⟨x, hx⟩ := a.2
      obtain ⟨y, hy⟩ := b.2
      have hx0 : x = 0 := Subtype.ext (Submodule.mem_bot ℝ |>.mp (hbot ▸ x.2))
      have hy0 : y = 0 := Subtype.ext (Submodule.mem_bot ℝ |>.mp (hbot ▸ y.2))
      rw [← hx, ← hy, hx0, hy0]
    · have hbot := dualLiePosGrading_typeTwelve_eq_bot_of_not_Icc (i := i + 2) (Or.inr (by omega))
      have ha0 : a.1 = 0 := Subtype.ext (Submodule.mem_bot ℝ |>.mp (hbot ▸ a.1.2))
      have hb0 : b.1 = 0 := Subtype.ext (Submodule.mem_bot ℝ |>.mp (hbot ▸ b.1.2))
      rw [ha0, hb0]
  exact Module.finrank_zero_of_subsingleton

private lemma typeTwelve_betti_from_matrix_ranks {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0) :
    let hΦ := typeTwelveOneForm_isCoboundaryOp hc
    let r02 := (typeTwelveMat02 c).rank
    let r13 := (typeTwelveMat13 c).rank
    let r24 := (typeTwelveMat24 c).rank
    r02 = 0 ∧ r13 ≤ 2 ∧ r24 ≤ 1 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 1) = 1 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 2) =
        4 - r13 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 3) =
        6 - r24 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 4) =
        4 - r13 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 5) =
        1 - r24 := by
  intro hΦ r02 r13 r24
  obtain ⟨hc0, hc1⟩ := (typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff c).2.mp hc
  have hm02 : typeTwelveMat02 c = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [typeTwelveMat02_def, hc0, hc1]
  have hr02 : r02 = 0 := by simp [r02, hm02]
  have hr13_le : r13 ≤ 2 := by
    let P : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
    let Q : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 0, -c 3, c 2], ![0, 0, -c 2, -c 3]]
    have hPQ : typeTwelveMat13 c = P * Q := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, typeTwelveMat13_def, hc0, hc1, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      r13 = (P * Q).rank := by dsimp [r13]; rw [hPQ]
      _ ≤ Q.rank := Matrix.rank_mul_le_right P Q
      _ ≤ 2 := Matrix.rank_le_height Q
  have hr24_le : r24 ≤ 1 := Matrix.rank_le_width (typeTwelveMat24 c)
  have hd1 : Module.finrank ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 1) = 1 := by
    rw [Module.finrank_eq_card_basis typeTwelveExtBasis0, Fintype.card_fin]
  have hd2 : Module.finrank ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 2) = 4 := by
    rw [Module.finrank_eq_card_basis typeTwelveExtBasis1, Fintype.card_fin]
  have hd3 : Module.finrank ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 3) = 6 := by
    rw [Module.finrank_eq_card_basis typeTwelveExtBasis2, Fintype.card_fin]
  have hd4 : Module.finrank ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 4) = 4 := by
    rw [Module.finrank_eq_card_basis typeTwelveExtBasis3, Fintype.card_fin]
  have hd5 : Module.finrank ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 5) = 1 := by
    rw [Module.finrank_eq_card_basis typeTwelveExtBasis4, Fintype.card_fin]
  have _ : Module.Finite ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 1) :=
    Module.Finite.of_basis typeTwelveExtBasis0
  have _ : Module.Finite ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 2) :=
    Module.Finite.of_basis typeTwelveExtBasis1
  have _ : Module.Finite ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 3) :=
    Module.Finite.of_basis typeTwelveExtBasis2
  have _ : Module.Finite ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 4) :=
    Module.Finite.of_basis typeTwelveExtBasis3
  have _ : Module.Finite ℝ (dualLiePosGrading ℝ TypeTwelveLieAlgebra 5) :=
    Module.Finite.of_basis typeTwelveExtBasis4
  let g1 := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ.map_mem 1
  let g2 := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ.map_mem 2
  let g3 := gradedPieceHom (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
    (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ.map_mem 3
  have hg1 : Module.finrank ℝ (LinearMap.range g1) = r02 :=
    (dualLie_finrank_range_eq_rank_toMatrix_transpose
      typeTwelveExtBasis0 typeTwelveExtBasis2 g1).trans
      (congrArg Matrix.rank (toMatrix_transpose_typeTwelvePiece0 c))
  have hg2 : Module.finrank ℝ (LinearMap.range g2) = r13 :=
    (dualLie_finrank_range_eq_rank_toMatrix_transpose
      typeTwelveExtBasis1 typeTwelveExtBasis3 g2).trans
      (congrArg Matrix.rank (toMatrix_transpose_typeTwelvePiece1 c))
  have hg3 : Module.finrank ℝ (LinearMap.range g3) = r24 :=
    (dualLie_finrank_range_eq_rank_toMatrix_transpose
      typeTwelveExtBasis2 typeTwelveExtBasis4 g3).trans
      (congrArg Matrix.rank (toMatrix_transpose_typeTwelvePiece2 c))
  have hg_neg1 := finrank_range_typeTwelve_zero_of_out hc (i := -1) (Or.inl (by decide))
  have hg0 := finrank_range_typeTwelve_zero_of_out hc (i := 0) (Or.inl (by decide))
  have hg4 := finrank_range_typeTwelve_zero_of_out hc (i := 4) (Or.inr (by decide))
  have hg5 := finrank_range_typeTwelve_zero_of_out hc (i := 5) (Or.inr (by decide))
  have hb1 := finrank_generalizedPoissonCohomology_add_ranges hΦ 1
  have hb2 := finrank_generalizedPoissonCohomology_add_ranges hΦ 2
  have hb3 := finrank_generalizedPoissonCohomology_add_ranges hΦ 3
  have hb4 := finrank_generalizedPoissonCohomology_add_ranges hΦ 4
  have hb5 := finrank_generalizedPoissonCohomology_add_ranges hΦ 5
  change _ + Module.finrank ℝ (LinearMap.range g1) +
    Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 2 _ _ (-1))) = _ at hb1
  change _ + Module.finrank ℝ (LinearMap.range g2) +
    Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 2 _ _ 0)) = _ at hb2
  change _ + Module.finrank ℝ (LinearMap.range g3) +
    Module.finrank ℝ (LinearMap.range g1) = _ at hb3
  change _ + Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 2 _ _ 4)) +
    Module.finrank ℝ (LinearMap.range g2) = _ at hb4
  change _ + Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 2 _ _ 5)) +
    Module.finrank ℝ (LinearMap.range g3) = _ at hb5
  rw [hg1, hg_neg1, hd1, hr02] at hb1
  rw [hg2, hg0, hd2] at hb2
  rw [hg3, hg1, hd3, hr02] at hb3
  rw [hg4, hg2, hd4] at hb4
  rw [hg5, hg3, hd5] at hb5
  refine ⟨hr02, hr13_le, hr24_le, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma rank_typeTwelveMat13_eq_two {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0)
    (h23 : c 2 ≠ 0 ∨ c 3 ≠ 0) :
    (typeTwelveMat13 c).rank = 2 := by
  obtain ⟨_, hr13_le, _, _⟩ := typeTwelve_betti_from_matrix_ranks hc
  have hpos : 0 < c 2 ^ 2 + c 3 ^ 2 := by
    rcases h23 with h2 | h3
    · have := sq_pos_of_ne_zero h2; have := sq_nonneg (c 3); linarith
    · have := sq_pos_of_ne_zero h3; have := sq_nonneg (c 2); linarith
  have hdet : ((typeTwelveMat13 c).submatrix ![0, 1] ![2, 3]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hval : ((typeTwelveMat13 c).submatrix ![0, 1] ![2, 3] 0 0 *
        (typeTwelveMat13 c).submatrix ![0, 1] ![2, 3] 1 1 -
        (typeTwelveMat13 c).submatrix ![0, 1] ![2, 3] 0 1 *
        (typeTwelveMat13 c).submatrix ![0, 1] ![2, 3] 1 0) = c 2 ^ 2 + c 3 ^ 2 := by
      simp [typeTwelveMat13_def]
      ring
    rw [hval]
    linarith
  have hge : 2 ≤ (typeTwelveMat13 c).rank := by
    have hr : ((typeTwelveMat13 c).submatrix ![0, 1] ![2, 3]).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    exact le_trans (by rw [hr]) (Matrix.rank_submatrix_le (typeTwelveMat13 c) ![0, 1] ![2, 3])
  exact le_antisymm hr13_le hge

/-- **Betti-number regime 1 (`c_1^2 + c_2^2 = 0` and `c_3 = c_4 = 0`)**: `d_φ = 0` and the Betti
numbers at form degrees `j = 0, 1, 2, 3, 4` are `[1, 4, 6, 4, 1]` (`Nat.choose 4 j`). -/
theorem typeTwelve_betti_zero_regime {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0)
    (hc2 : c 2 = 0) (hc3 : c 3 = 0) :
    let hΦ := typeTwelveOneForm_isCoboundaryOp hc
    coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c) = 0 ∧
    (∀ j : Fin 5, Nat.choose 4 j.1 = ![1, 4, 6, 4, 1] j) ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 1) = 1 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 2) = 4 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 3) = 6 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 4) = 4 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 5) = 1 := by
  intro hΦ
  obtain ⟨hc0, hc1⟩ := (typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff c).2.mp hc
  have hφ0 : typeTwelveOneForm c = 0 := by simp [typeTwelveOneForm_eq, hc0, hc1, hc2, hc3]
  have hm13 : typeTwelveMat13 c = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [typeTwelveMat13_def, hc0, hc1, hc2, hc3]
  have hm24 : typeTwelveMat24 c = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [typeTwelveMat24_def, hc0, hc1, hc3]
  obtain ⟨_, _, _, hb1, hb2, hb3, hb4, hb5⟩ := typeTwelve_betti_from_matrix_ranks hc
  refine ⟨by simp [coboundaryOp_def, hφ0], by decide, hb1, ?_, ?_, ?_, ?_⟩ <;>
    simp [hb2, hb3, hb4, hb5, hm13, hm24]

/-- **Betti-number regime 2 (`c_1^2 + c_2^2 = 0`, `c_3 ≠ 0`, `c_4 = 0`)**: `rank A(1, 3) = 2`,
`rank A(0, 2) = rank A(2, 4) = 0`, and the Betti numbers are `[1, 2, 6, 2, 1]`. -/
theorem typeTwelve_betti_c3_ne_zero_c4_eq_zero {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0)
    (hc2 : c 2 ≠ 0) (hc3 : c 3 = 0) :
    let hΦ := typeTwelveOneForm_isCoboundaryOp hc
    (typeTwelveMat02 c).rank = 0 ∧ (typeTwelveMat13 c).rank = 2 ∧
    (typeTwelveMat24 c).rank = 0 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 1) = 1 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 2) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 3) = 6 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 4) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 5) = 1 := by
  intro hΦ
  obtain ⟨hc0, hc1⟩ := (typeTwelveOneForm_coboundaryOp_comp_self_eq_zero_iff c).2.mp hc
  have hr13 := rank_typeTwelveMat13_eq_two hc (Or.inl hc2)
  have hm24 : typeTwelveMat24 c = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [typeTwelveMat24_def, hc0, hc1, hc3]
  obtain ⟨hr02, _, _, hb1, hb2, hb3, hb4, hb5⟩ := typeTwelve_betti_from_matrix_ranks hc
  refine ⟨hr02, hr13, by simp [hm24], hb1, ?_, ?_, ?_, ?_⟩ <;>
    simp [hb2, hb3, hb4, hb5, hr13, hm24]

/-- **Betti-number regime 3 (`c_1^2 + c_2^2 = 0`, `c_4 ≠ 0`)**: `rank A(1, 3) = 2`,
`rank A(2, 4) = 1`, `rank A(0, 2) = 0`, and the Betti numbers are `[1, 2, 5, 2, 0]`. -/
theorem typeTwelve_betti_c4_ne_zero {c : Fin 4 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 = 0)
    (hc3 : c 3 ≠ 0) :
    let hΦ := typeTwelveOneForm_isCoboundaryOp hc
    (typeTwelveMat02 c).rank = 0 ∧ (typeTwelveMat13 c).rank = 2 ∧
    (typeTwelveMat24 c).rank = 1 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 1) = 1 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 2) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 3) = 5 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 4) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology (dualLiePosGrading ℝ TypeTwelveLieAlgebra) 2
      (coboundaryOp (dualLieSuperBracket typeTwelveBasis) (typeTwelveOneForm c)) hΦ 5) = 0 := by
  intro hΦ
  have hr13 := rank_typeTwelveMat13_eq_two hc (Or.inr hc3)
  obtain ⟨hr02, _, hr24_le, hb1, hb2, hb3, hb4, hb5⟩ := typeTwelve_betti_from_matrix_ranks hc
  have hdet : ((typeTwelveMat24 c).submatrix ![0] ![0]).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [typeTwelveMat24_def, hc3]
  have hr24 : (typeTwelveMat24 c).rank = 1 := by
    refine le_antisymm hr24_le ?_
    have hr1 : ((typeTwelveMat24 c).submatrix ![0] ![0]).rank = 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    exact le_trans (by rw [hr1]) (Matrix.rank_submatrix_le (typeTwelveMat24 c) ![0] ![0])
  refine ⟨hr02, hr13, hr24, hb1, ?_, ?_, ?_, ?_⟩ <;>
    simp [hb2, hb3, hb4, hb5, hr13, hr24]

end TypeTwelveCohomology

end Papers.arxiv_2306_17409
