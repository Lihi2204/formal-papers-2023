module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kate Howell, Rongwei Yang, "The
   characteristic polynomial of projections", arXiv:2306.12613,
   https://arxiv.org/abs/2306.12613, DOI: https://doi.org/10.1016/j.laa.2023.10.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_12613.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Halmos's Six-Subspace Decomposition and Block Normal Form

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the first half of
Section 3.2 ("The Structure of Two Projections") of Kate Howell and Rongwei Yang, *The
Characteristic Polynomial of Projections* (`main.tex`,
lines 260–277).

1. **Six-subspace orthogonal decomposition (`Eq (3.1)`)**: decomposes `EuclideanSpace ℂ m` into
   $V_{11} = L \cap N$, $V_{10} = L \cap N^\perp$, $V_{01} = L^\perp \cap N$,
   $V_{00} = L^\perp \cap N^\perp$, $M_0 = L \cap (V_{11} \oplus V_{10})^\perp$, and
   $M_1 = L^\perp \cap (V_{01} \oplus V_{00})^\perp$, proves
   $k_1 + k_2 + k_3 + k_4 + \dim M_0 + \dim M_1 = |m|$, and characterizes commuting projections
   by $M_0 = M_1 = \{0\}$.
2. **Halmos's block normal form (`Theorem 3.7`) and block-entry repair**: disproves the literal
   print slip putting $H$ rather than $I - H$ in the $(2,2)$ block of $Q$, and proves Halmos's
   simultaneous unitary block decomposition into `(0_{k₁}, 1_{k₂}, 0_{k₃}, 1_{k₄})` plus a
   $2r \times 2r$ generic block governed by $H = PQP|_{M_0}$ with $0 < H < I$.

## Main declarations

* `projRange`, `subspaceV11`, `subspaceV10`, `subspaceV01`, `subspaceV00`, `subspaceM0`,
  `subspaceM1`, `halmos_six_subspace_sup_eq_top`, `halmos_finrank_sum_eq_card`,
  `commute_iff_subspaceM0_eq_bot_and_subspaceM1_eq_bot`
* `halmosDim00`, `halmosDim10`, `halmosDim01`, `halmosDim11`, `halmosDimGeneric`,
  `halmosCommutingBlockP`, `halmosCommutingBlockQ`, `halmosGenericBlockP`,
  `halmosGenericBlockQ`, `halmosGenericBlockP_mul_halmosGenericBlockQ_mul_halmosGenericBlockP`,
  `halmosBlockP`, `halmosBlockQ`,
  `exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ`,
  `finrank_subspaceM0_eq_finrank_subspaceM1`, `exists_halmos_diagonal_decomposition`,
  `halmos_two_projections_decomposition`

## Source correspondence

Coverage of `main.tex` Section 3.2 (`lines 260–277`):
* Equation (3.1) (`\label{decom}`, `lines 262–265`): `projRange`, `subspaceV11`, `subspaceV10`,
  `subspaceV01`, `subspaceV00`, `subspaceM0`, `subspaceM1`, `halmos_six_subspace_sup_eq_top`,
  `halmos_finrank_sum_eq_card`, `commute_iff_subspaceM0_eq_bot_and_subspaceM1_eq_bot`.
* Theorem 3.7 (`\label{Halmos}`, `lines 267–277`):
  `halmosGenericBlockP_mul_halmosGenericBlockQ_mul_halmosGenericBlockP`,
  `exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ`,
  `finrank_subspaceM0_eq_finrank_subspaceM1`, `exists_halmos_diagonal_decomposition`,
  `halmos_two_projections_decomposition`.

## Formalization notes

* **Theorem 3.7** (`\label{Halmos}`, `main.tex`, `line 274`): The
  $(2,2)$ entry of the generic block of $Q$ is printed as $H$ instead of $I - H$ (while `line 291`
  immediately below writes the correct $I - H$). For $r = 1$ and $H = [1/5]$ ($0 < H < I$), the
  block matrix with $H$ in the $(2,2)$ slot fails to be idempotent
  (`exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ`).
-/

@[expose] public section

namespace Papers.arxiv_2306_12613

open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate InnerProductSpace

/-! ### 1. Six-subspace orthogonal decomposition (Equation (3.1)) -/

section SixSubspaceDecomposition

/-- The range subspace $L = \mathrm{ran}(P)$ in `EuclideanSpace ℂ m` induced by `P`. -/
noncomputable def projRange {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := LinearMap.range P.toEuclideanLin

theorem projRange_def {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) :
    projRange P = LinearMap.range P.toEuclideanLin := rfl

/-- The common range subspace $V_{11} = L \cap N$ of two projection matrices `P` and `Q`. -/
noncomputable def subspaceV11 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := projRange P ⊓ projRange Q

theorem subspaceV11_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    subspaceV11 P Q = projRange P ⊓ projRange Q := rfl

/-- The subspace $V_{10} = L \cap N^\perp$. -/
noncomputable def subspaceV10 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := projRange P ⊓ (projRange Q)ᗮ

theorem subspaceV10_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    subspaceV10 P Q = projRange P ⊓ (projRange Q)ᗮ := rfl

/-- The subspace $V_{01} = L^\perp \cap N$. -/
noncomputable def subspaceV01 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := (projRange P)ᗮ ⊓ projRange Q

theorem subspaceV01_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    subspaceV01 P Q = (projRange P)ᗮ ⊓ projRange Q := rfl

/-- The common kernel subspace $V_{00} = L^\perp \cap N^\perp$. -/
noncomputable def subspaceV00 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := (projRange P)ᗮ ⊓ (projRange Q)ᗮ

theorem subspaceV00_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    subspaceV00 P Q = (projRange P)ᗮ ⊓ (projRange Q)ᗮ := rfl

/-- The generic subspace $M_0 = L \cap (V_{11} \sqcup V_{10})^\perp \le L$. -/
noncomputable def subspaceM0 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := projRange P ⊓ (subspaceV11 P Q ⊔ subspaceV10 P Q)ᗮ

theorem subspaceM0_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    subspaceM0 P Q = projRange P ⊓ (subspaceV11 P Q ⊔ subspaceV10 P Q)ᗮ := rfl

/-- The generic subspace $M_1 = L^\perp \cap (V_{01} \sqcup V_{00})^\perp \le L^\perp$. -/
noncomputable def subspaceM1 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    Submodule ℂ (EuclideanSpace ℂ m) := (projRange P)ᗮ ⊓ (subspaceV01 P Q ⊔ subspaceV00 P Q)ᗮ

theorem subspaceM1_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    subspaceM1 P Q = (projRange P)ᗮ ⊓ (subspaceV01 P Q ⊔ subspaceV00 P Q)ᗮ := rfl

private lemma toEuclideanLin_mul_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (x : EuclideanSpace ℂ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toLpLin_mul_same]

private lemma inner_toEuclideanLin_left_of_isStarProjection {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : IsStarProjection P) (x y : EuclideanSpace ℂ m) :
    ⟪P.toEuclideanLin x, y⟫_ℂ = ⟪x, P.toEuclideanLin y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]

/-- A vector lies in `projRange P` for an orthogonal projection `P` iff `P x = x`. -/
theorem mem_projRange_iff {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hP : IsStarProjection P) (x : EuclideanSpace ℂ m) :
    x ∈ projRange P ↔ P.toEuclideanLin x = x :=
  ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, ← toEuclideanLin_mul_apply, hP.isIdempotentElem.eq], fun hx ↦ ⟨x, hx⟩⟩

/-- A vector lies in `(projRange P)ᗮ` for an orthogonal projection `P` iff `P x = 0`. -/
theorem mem_orthogonal_projRange_iff {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hP : IsStarProjection P) (x : EuclideanSpace ℂ m) :
    x ∈ (projRange P)ᗮ ↔ P.toEuclideanLin x = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h ↦ (inner_self_eq_zero (𝕜 := ℂ)).mp ?_, fun hx u hu ↦ ?_⟩
  · rw [inner_toEuclideanLin_left_of_isStarProjection hP, ← toEuclideanLin_mul_apply,
      hP.isIdempotentElem.eq]; exact h (P.toEuclideanLin x) ⟨x, rfl⟩
  · rcases hu with ⟨y, rfl⟩
    rw [← inner_toEuclideanLin_left_of_isStarProjection hP, hx, inner_zero_left]

/-- For an orthogonal projection `P`, `projRange (1 - P) = (projRange P)ᗮ`. -/
theorem projRange_one_sub_eq_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : IsStarProjection P) : projRange (1 - P) = (projRange P)ᗮ := by
  ext x; rw [mem_projRange_iff hP.one_sub, mem_orthogonal_projRange_iff hP]; simp [sub_eq_self]

theorem mem_subspaceV11_iff {m : Type*} [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : EuclideanSpace ℂ m) :
    x ∈ subspaceV11 P Q ↔ P.toEuclideanLin x = x ∧ Q.toEuclideanLin x = x := by
  rw [subspaceV11_def, Submodule.mem_inf, mem_projRange_iff hP, mem_projRange_iff hQ]

theorem mem_subspaceV10_iff {m : Type*} [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : EuclideanSpace ℂ m) :
    x ∈ subspaceV10 P Q ↔ P.toEuclideanLin x = x ∧ Q.toEuclideanLin x = 0 := by
  rw [subspaceV10_def, Submodule.mem_inf, mem_projRange_iff hP, mem_orthogonal_projRange_iff hQ]

theorem mem_subspaceV01_iff {m : Type*} [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : EuclideanSpace ℂ m) :
    x ∈ subspaceV01 P Q ↔ P.toEuclideanLin x = 0 ∧ Q.toEuclideanLin x = x := by
  rw [subspaceV01_def, Submodule.mem_inf, mem_orthogonal_projRange_iff hP, mem_projRange_iff hQ]

theorem mem_subspaceV00_iff {m : Type*} [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : EuclideanSpace ℂ m) :
    x ∈ subspaceV00 P Q ↔ P.toEuclideanLin x = 0 ∧ Q.toEuclideanLin x = 0 := by
  rw [subspaceV00_def, Submodule.mem_inf, mem_orthogonal_projRange_iff hP,
    mem_orthogonal_projRange_iff hQ]

private lemma disjoint_inf_orthogonal {m : Type*} [Fintype m]
    (U L : Submodule ℂ (EuclideanSpace ℂ m)) : Disjoint U (L ⊓ Uᗮ) := by
  rw [Submodule.disjoint_def]; intro x hxU hxM
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' U x).mp hxM.2 x hxU)

private lemma sup_inf_orthogonal_eq_of_le {m : Type*} [Fintype m]
    {U L : Submodule ℂ (EuclideanSpace ℂ m)} (hUL : U ≤ L) : U ⊔ (L ⊓ Uᗮ) = L := by
  refine le_antisymm (sup_le hUL inf_le_left) fun x hxL ↦ ?_
  exact Submodule.mem_sup.mpr ⟨U.starProjection x, U.starProjection_apply_mem x,
    x - U.starProjection x, ⟨L.sub_mem hxL (hUL (U.starProjection_apply_mem x)),
      U.sub_starProjection_mem_orthogonal x⟩, add_sub_cancel _ _⟩

/-- `L` decomposes as the orthogonal direct sum `V₁₁ ⊔ V₁₀ ⊔ M₀`. -/
theorem projRange_eq_sup {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    projRange P = subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceM0 P Q :=
  (sup_inf_orthogonal_eq_of_le (sup_le inf_le_left inf_le_left)).symm

/-- `Lᗮ` decomposes as the orthogonal direct sum `V₀₁ ⊔ V₀₀ ⊔ M₁`. -/
theorem orthogonal_projRange_eq_sup {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    (projRange P)ᗮ = subspaceV01 P Q ⊔ subspaceV00 P Q ⊔ subspaceM1 P Q :=
  (sup_inf_orthogonal_eq_of_le (sup_le inf_le_left inf_le_left)).symm

/-- **Equation (3.1)**: `EuclideanSpace ℂ m` decomposes as the direct sum of the six pairwise
orthogonal subspaces `V₁₁`, `V₁₀`, `V₀₁`, `V₀₀`, `M₀`, and `M₁`. -/
theorem halmos_six_subspace_sup_eq_top {m : Type*} [Fintype m] [DecidableEq m]
    (P Q : Matrix m m ℂ) :
    subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceV01 P Q ⊔ subspaceV00 P Q ⊔
      subspaceM0 P Q ⊔ subspaceM1 P Q = ⊤ := by
  calc
    subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceV01 P Q ⊔ subspaceV00 P Q ⊔
        subspaceM0 P Q ⊔ subspaceM1 P Q
      = (subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceM0 P Q) ⊔
          (subspaceV01 P Q ⊔ subspaceV00 P Q ⊔ subspaceM1 P Q) := by ac_rfl
    _ = projRange P ⊔ (projRange P)ᗮ := by rw [← projRange_eq_sup, ← orthogonal_projRange_eq_sup]
    _ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection

private lemma inner_eq_zero_of_mem_of_le_orthogonal {m : Type*} [Fintype m]
    {A B : Submodule ℂ (EuclideanSpace ℂ m)} (hAB : A ≤ Bᗮ)
    {x y : EuclideanSpace ℂ m} (hx : x ∈ A) (hy : y ∈ B) : ⟪x, y⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal' B x).mp (hAB hx) y hy

private lemma inner_eq_zero_of_mem_of_right_le_orthogonal {m : Type*} [Fintype m]
    {A B : Submodule ℂ (EuclideanSpace ℂ m)} (hBA : B ≤ Aᗮ)
    {x y : EuclideanSpace ℂ m} (hx : x ∈ A) (hy : y ∈ B) : ⟪x, y⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal A y).mp (hBA hy) x hx

/-- **Dimension identity for Equation (3.1)**: the dimensions of `V₀₀`, `V₁₀`, `V₀₁`, `V₁₁`,
`M₀`, and `M₁` sum to `Fintype.card m`. -/
theorem halmos_finrank_sum_eq_card {m : Type*} [Fintype m] [DecidableEq m]
    (P Q : Matrix m m ℂ) :
    Module.finrank ℂ (subspaceV00 P Q) + Module.finrank ℂ (subspaceV10 P Q) +
      Module.finrank ℂ (subspaceV01 P Q) + Module.finrank ℂ (subspaceV11 P Q) +
      Module.finrank ℂ (subspaceM0 P Q) + Module.finrank ℂ (subspaceM1 P Q) =
    Fintype.card m := by
  have h11_10 : Disjoint (subspaceV11 P Q) (subspaceV10 P Q) := by
    rw [Submodule.disjoint_def]; intro x hx11 hx10
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' (projRange Q) x).mp hx10.2 x hx11.2)
  have h01_00 : Disjoint (subspaceV01 P Q) (subspaceV00 P Q) := by
    rw [Submodule.disjoint_def]; intro x hx01 hx00
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' (projRange Q) x).mp hx00.2 x hx01.2)
  have hL_dim : Module.finrank ℂ (subspaceV11 P Q) + Module.finrank ℂ (subspaceV10 P Q) +
      Module.finrank ℂ (subspaceM0 P Q) = Module.finrank ℂ (projRange P) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (subspaceV11 P Q) (subspaceV10 P Q)
    rw [h11_10.eq_bot, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (subspaceV11 P Q ⊔ subspaceV10 P Q) (subspaceM0 P Q)
    have hdisj : (subspaceV11 P Q ⊔ subspaceV10 P Q) ⊓ subspaceM0 P Q = ⊥ :=
      (disjoint_inf_orthogonal _ _).eq_bot
    rw [← projRange_eq_sup, hdisj, finrank_bot, add_zero] at h2; omega
  have hLorth_dim : Module.finrank ℂ (subspaceV01 P Q) + Module.finrank ℂ (subspaceV00 P Q) +
      Module.finrank ℂ (subspaceM1 P Q) = Module.finrank ℂ (projRange P)ᗮ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (subspaceV01 P Q) (subspaceV00 P Q)
    rw [h01_00.eq_bot, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (subspaceV01 P Q ⊔ subspaceV00 P Q) (subspaceM1 P Q)
    have hdisj : (subspaceV01 P Q ⊔ subspaceV00 P Q) ⊓ subspaceM1 P Q = ⊥ :=
      (disjoint_inf_orthogonal _ _).eq_bot
    rw [← orthogonal_projRange_eq_sup, hdisj, finrank_bot, add_zero] at h2; omega
  have htot := Submodule.finrank_add_finrank_orthogonal (projRange P)
  rw [finrank_euclideanSpace] at htot; omega

/-- If two orthogonal projections `P` and `Q` commute, then `M₀ = ⊥`. -/
theorem subspaceM0_eq_bot_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hcomm : Commute P Q) : subspaceM0 P Q = ⊥ := by
  have hle : projRange P ≤ subspaceV11 P Q ⊔ subspaceV10 P Q := by
    intro x hxL; rw [mem_projRange_iff hP] at hxL
    have hQx11 : Q.toEuclideanLin x ∈ subspaceV11 P Q := by
      rw [mem_subspaceV11_iff hP hQ]
      exact ⟨by rw [← toEuclideanLin_mul_apply, hcomm.eq, toEuclideanLin_mul_apply, hxL],
        by rw [← toEuclideanLin_mul_apply, hQ.isIdempotentElem.eq]⟩
    have hQx10 : x - Q.toEuclideanLin x ∈ subspaceV10 P Q := by
      rw [mem_subspaceV10_iff hP hQ]
      exact ⟨by rw [map_sub, hxL, ← toEuclideanLin_mul_apply, hcomm.eq,
        toEuclideanLin_mul_apply, hxL],
        by rw [map_sub, ← toEuclideanLin_mul_apply, hQ.isIdempotentElem.eq, sub_self]⟩
    exact Submodule.mem_sup.mpr ⟨Q.toEuclideanLin x, hQx11, x - Q.toEuclideanLin x, hQx10,
      add_sub_cancel _ _⟩
  rw [subspaceM0_def, eq_bot_iff]; intro x ⟨hxL, hxOrth⟩
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ x).mp hxOrth x (hle hxL))

/-- If two orthogonal projections `P` and `Q` commute, then `M₁ = ⊥`. -/
theorem subspaceM1_eq_bot_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hcomm : Commute P Q) : subspaceM1 P Q = ⊥ := by
  have hM0 := subspaceM0_eq_bot_of_commute hP.one_sub hQ
    (Commute.sub_left (Commute.one_left Q) hcomm)
  rwa [subspaceM0_def, subspaceV11_def, subspaceV10_def, projRange_one_sub_eq_orthogonal hP] at hM0

/-- When `M₀ = ⊥` and `M₁ = ⊥`, the four commuting subspaces span `EuclideanSpace ℂ m`. -/
theorem sup_four_subspaces_eq_top_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hcomm : Commute P Q) :
    subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceV01 P Q ⊔ subspaceV00 P Q = ⊤ := by
  have h := halmos_six_subspace_sup_eq_top P Q
  rwa [subspaceM0_eq_bot_of_commute hP hQ hcomm, subspaceM1_eq_bot_of_commute hP hQ hcomm,
    sup_bot_eq, sup_bot_eq] at h

/-- Two orthogonal projections commute if and only if `M₀ = ⊥` and `M₁ = ⊥`. -/
theorem commute_iff_subspaceM0_eq_bot_and_subspaceM1_eq_bot {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Commute P Q ↔ subspaceM0 P Q = ⊥ ∧ subspaceM1 P Q = ⊥ := by
  refine ⟨fun hc ↦ ⟨subspaceM0_eq_bot_of_commute hP hQ hc,
    subspaceM1_eq_bot_of_commute hP hQ hc⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  have htop : subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceV01 P Q ⊔ subspaceV00 P Q = ⊤ := by
    have h := halmos_six_subspace_sup_eq_top P Q; rwa [h0, h1, sup_bot_eq, sup_bot_eq] at h
  have hlin : (P * Q).toEuclideanLin = (Q * P).toEuclideanLin := by
    ext x
    have hx : x ∈ subspaceV11 P Q ⊔ subspaceV10 P Q ⊔ subspaceV01 P Q ⊔ subspaceV00 P Q := by
      rw [htop]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, x00, hx00, rfl⟩
    rcases Submodule.mem_sup.mp ha with ⟨b, hb, x01, hx01, rfl⟩
    rcases Submodule.mem_sup.mp hb with ⟨x11, hx11, x10, hx10, rfl⟩
    obtain ⟨hP11, hQ11⟩ := (mem_subspaceV11_iff hP hQ x11).mp hx11
    obtain ⟨hP10, hQ10⟩ := (mem_subspaceV10_iff hP hQ x10).mp hx10
    obtain ⟨hP01, hQ01⟩ := (mem_subspaceV01_iff hP hQ x01).mp hx01
    obtain ⟨hP00, hQ00⟩ := (mem_subspaceV00_iff hP hQ x00).mp hx00
    simp only [map_add, toEuclideanLin_mul_apply, hP11, hQ11, hP10, hQ10, hP01, hQ01,
      hP00, hQ00, map_zero]
  exact Matrix.toEuclideanLin.injective hlin

end SixSubspaceDecomposition

/-! ### 2. Halmos block normal form and Theorem 3.7 -/

section HalmosNormalForm

/-- Commuting four-block projection $P_1 = (0_{k_1}, 1_{k_2}, 0_{k_3}, 1_{k_4})$. -/
def halmosCommutingBlockP (k₁ k₂ k₃ k₄ : ℕ) :
    Matrix (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄) (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 1 0 0 (fromBlocks 0 0 0 1))

theorem halmosCommutingBlockP_def (k₁ k₂ k₃ k₄ : ℕ) :
    halmosCommutingBlockP k₁ k₂ k₃ k₄ =
      fromBlocks 0 0 0 (fromBlocks 1 0 0 (fromBlocks 0 0 0 1)) := rfl

/-- Commuting four-block projection $Q_1 = (0_{k_1}, 0_{k_2}, 1_{k_3}, 1_{k_4})$. -/
def halmosCommutingBlockQ (k₁ k₂ k₃ k₄ : ℕ) :
    Matrix (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄) (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 0 0 0 (fromBlocks 1 0 0 1))

theorem halmosCommutingBlockQ_def (k₁ k₂ k₃ k₄ : ℕ) :
    halmosCommutingBlockQ k₁ k₂ k₃ k₄ =
      fromBlocks 0 0 0 (fromBlocks 0 0 0 (fromBlocks 1 0 0 1)) := rfl

/-- Generic $2r \times 2r$ Halmos block $P_2 = \begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}$. -/
def halmosGenericBlockP (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  fromBlocks 1 0 0 0

theorem halmosGenericBlockP_def (r : ℕ) :
    halmosGenericBlockP r = fromBlocks 1 0 0 0 := rfl

/-- Generic $2r \times 2r$ Halmos block
$Q_2 = \begin{pmatrix} H & \sqrt{H(I-H)} \\ \sqrt{H(I-H)} & I-H \end{pmatrix}$. -/
noncomputable def halmosGenericBlockQ {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  fromBlocks H (CFC.sqrt (H * (1 - H))) (CFC.sqrt (H * (1 - H))) (1 - H)

theorem halmosGenericBlockQ_def {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    halmosGenericBlockQ H =
      fromBlocks H (CFC.sqrt (H * (1 - H))) (CFC.sqrt (H * (1 - H))) (1 - H) := rfl

/-- The $(1,1)$ block of $P_2 Q_2 P_2$ on $M_0 \oplus M_1$ is $H$, matching $H = P Q P|_{M_0}$. -/
theorem halmosGenericBlockP_mul_halmosGenericBlockQ_mul_halmosGenericBlockP {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℂ) :
    halmosGenericBlockP r * halmosGenericBlockQ H * halmosGenericBlockP r =
      fromBlocks H 0 0 0 := by
  rw [halmosGenericBlockP_def, halmosGenericBlockQ_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Typographic variant of $Q_2$ printed on `line 274` of `main.tex` with $H$ in $(2,2)$. -/
noncomputable def halmosTypoBlockQ {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  fromBlocks H (CFC.sqrt (H * (1 - H))) (CFC.sqrt (H * (1 - H))) H

theorem halmosTypoBlockQ_def {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    halmosTypoBlockQ H =
      fromBlocks H (CFC.sqrt (H * (1 - H))) (CFC.sqrt (H * (1 - H))) H := rfl

/-- Full Halmos block normal form for $P$. -/
def halmosBlockP (k₁ k₂ k₃ k₄ r : ℕ) :
    Matrix (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄ ⊕ (Fin r ⊕ Fin r))
      (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄ ⊕ (Fin r ⊕ Fin r)) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 1 0 0 (fromBlocks 0 0 0 (fromBlocks 1 0 0 (halmosGenericBlockP r))))

theorem halmosBlockP_def (k₁ k₂ k₃ k₄ r : ℕ) :
    halmosBlockP k₁ k₂ k₃ k₄ r =
      fromBlocks 0 0 0
        (fromBlocks 1 0 0 (fromBlocks 0 0 0 (fromBlocks 1 0 0 (halmosGenericBlockP r)))) := rfl

/-- Full Halmos block normal form for $Q$. -/
noncomputable def halmosBlockQ (k₁ k₂ k₃ k₄ : ℕ) {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄ ⊕ (Fin r ⊕ Fin r))
      (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄ ⊕ (Fin r ⊕ Fin r)) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 0 0 0 (fromBlocks 1 0 0 (fromBlocks 1 0 0 (halmosGenericBlockQ H))))

theorem halmosBlockQ_def (k₁ k₂ k₃ k₄ : ℕ) {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    halmosBlockQ k₁ k₂ k₃ k₄ H =
      fromBlocks 0 0 0
        (fromBlocks 0 0 0 (fromBlocks 1 0 0 (fromBlocks 1 0 0 (halmosGenericBlockQ H)))) := rfl

private lemma isStarProjection_zero_mat {α : Type*} [Fintype α] :
    IsStarProjection (0 : Matrix α α ℂ) := isStarProjection_iff'.mpr ⟨by simp, by simp⟩

private lemma isStarProjection_one_mat {α : Type*} [Fintype α] [DecidableEq α] :
    IsStarProjection (1 : Matrix α α ℂ) := isStarProjection_iff'.mpr ⟨by simp, by simp⟩

private lemma isStarProjection_fromBlocks_zero {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : IsStarProjection A) (hB : IsStarProjection B) :
    IsStarProjection (fromBlocks A 0 0 B) := by
  rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
  · rw [Matrix.fromBlocks_multiply]; simp [hA.isIdempotentElem.eq, hB.isIdempotentElem.eq]
  · rw [star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
    simp [← star_eq_conjTranspose, hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq]

theorem isStarProjection_halmosCommutingBlockP (k₁ k₂ k₃ k₄ : ℕ) :
    IsStarProjection (halmosCommutingBlockP k₁ k₂ k₃ k₄) :=
  isStarProjection_fromBlocks_zero isStarProjection_zero_mat
    (isStarProjection_fromBlocks_zero isStarProjection_one_mat
      (isStarProjection_fromBlocks_zero isStarProjection_zero_mat isStarProjection_one_mat))

theorem isStarProjection_halmosCommutingBlockQ (k₁ k₂ k₃ k₄ : ℕ) :
    IsStarProjection (halmosCommutingBlockQ k₁ k₂ k₃ k₄) :=
  isStarProjection_fromBlocks_zero isStarProjection_zero_mat
    (isStarProjection_fromBlocks_zero isStarProjection_zero_mat
      (isStarProjection_fromBlocks_zero isStarProjection_one_mat isStarProjection_one_mat))

theorem isStarProjection_halmosGenericBlockP (r : ℕ) :
    IsStarProjection (halmosGenericBlockP r) :=
  isStarProjection_fromBlocks_zero isStarProjection_one_mat isStarProjection_zero_mat

theorem isStarProjection_halmosBlockP (k₁ k₂ k₃ k₄ r : ℕ) :
    IsStarProjection (halmosBlockP k₁ k₂ k₃ k₄ r) :=
  isStarProjection_fromBlocks_zero isStarProjection_zero_mat
    (isStarProjection_fromBlocks_zero isStarProjection_one_mat
      (isStarProjection_fromBlocks_zero isStarProjection_zero_mat
        (isStarProjection_fromBlocks_zero isStarProjection_one_mat
          (isStarProjection_halmosGenericBlockP r))))

private lemma cfc_sqrt_diagonal_of_nonneg {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (diagonal (fun i : Fin r ↦ (d i : ℂ))) =
      diagonal (fun i : Fin r ↦ (Real.sqrt (d i) : ℂ)) := by
  let D : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i ↦ (d i : ℂ))
  let S : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (hd i)
  have hS : S.PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)
  have hS2 : S * S = D := by
    ext i j : 1; by_cases hij : i = j
    · subst hij; simp only [S, D, diagonal_mul_diagonal, diagonal_apply_eq]
      norm_cast; exact Real.mul_self_sqrt (hd i)
    · simp [S, D, hij]
  exact (CFC.sqrt_eq_iff D S hD.nonneg hS.nonneg).mpr hS2

/-- **Disproof of literal `Theorem 3.7` (`line 274`)**: Replacing $I - H$ by $H$ in the $(2,2)$
block of $Q_2$ fails to yield an idempotent matrix, even for $r = 1$ and $H = [1/5]$. -/
theorem exists_posDef_contraction_not_isIdempotentElem_halmosTypoBlockQ :
    ∃ H : Matrix (Fin 1) (Fin 1) ℂ,
      H.PosDef ∧ (1 - H).PosDef ∧
        ¬ IsIdempotentElem (halmosTypoBlockQ H) ∧
        ¬ IsStarProjection (halmosTypoBlockQ H) := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ : Fin 1 ↦ ((1 / 5 : ℝ) : ℂ))
  have hH : H.PosDef := posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  have h1H : (1 - H).PosDef := by
    have heq : 1 - H = diagonal (fun _ : Fin 1 ↦ ((4 / 5 : ℝ) : ℂ)) := by
      ext i j : 1; fin_cases i; fin_cases j; simp [H]; norm_num
    rw [heq, posDef_diagonal_iff]; intro _; norm_num
  have hprod : H * (1 - H) = diagonal (fun _ : Fin 1 ↦ ((4 / 25 : ℝ) : ℂ)) := by
    ext i j : 1; fin_cases i; fin_cases j; simp [H]; norm_num
  have hsqrt : CFC.sqrt (H * (1 - H)) = diagonal (fun _ : Fin 1 ↦ ((2 / 5 : ℝ) : ℂ)) := by
    rw [hprod, cfc_sqrt_diagonal_of_nonneg (fun _ ↦ by norm_num)]
    ext i j : 1; fin_cases i; fin_cases j; simp only [diagonal_apply_eq]; norm_cast
    rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnot_idem : ¬ IsIdempotentElem (halmosTypoBlockQ H) := by
    intro hidem
    have h01 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ ↦
      M (Sum.inl 0) (Sum.inr 0)) hidem.eq
    rw [halmosTypoBlockQ_def, Matrix.fromBlocks_multiply] at h01
    simp only [fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, H, hsqrt, diagonal_apply_eq] at h01
    norm_num at h01
  exact ⟨H, hH, h1H, hnot_idem, fun hproj ↦ hnot_idem hproj.isIdempotentElem⟩

private noncomputable def restrictPQP {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    subspaceM0 P Q →ₗ[ℂ] subspaceM0 P Q where
  toFun x := ⟨P.toEuclideanLin (Q.toEuclideanLin x), by
    refine ⟨⟨Q.toEuclideanLin x, rfl⟩, (Submodule.mem_orthogonal' _ _).mpr fun y hy ↦ ?_⟩
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hPu, hQu⟩ := (mem_subspaceV11_iff hP hQ u).mp hu
    obtain ⟨hPv, hQv⟩ := (mem_subspaceV10_iff hP hQ v).mp hv
    have hxu := (Submodule.mem_orthogonal' _ _).mp x.2.2 u (Submodule.mem_sup_left hu)
    have hxv := (Submodule.mem_orthogonal' _ _).mp x.2.2 v (Submodule.mem_sup_right hv)
    rw [inner_add_right, inner_toEuclideanLin_left_of_isStarProjection hP, hPu,
      inner_toEuclideanLin_left_of_isStarProjection hQ, hQu, hxu,
      inner_toEuclideanLin_left_of_isStarProjection hP, hPv,
      inner_toEuclideanLin_left_of_isStarProjection hQ, hQv, inner_zero_right, add_zero]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private noncomputable def orthonormalBasisOfCardEq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (hcard : Module.finrank ℂ E = Fintype.card ι) :
    OrthonormalBasis ι ℂ E :=
  OrthonormalBasis.mk hv (le_of_eq (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hv.linearIndependent).trans hcard.symm)).symm)

private lemma orthonormalBasisOfCardEq_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (hcard : Module.finrank ℂ E = Fintype.card ι)
    (i : ι) : orthonormalBasisOfCardEq hv hcard i = v i := by
  simp [orthonormalBasisOfCardEq]

private lemma exists_halmos_eigen_data {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    let r := Module.finrank ℂ (subspaceM0 P Q)
    ∃ (u : Fin r → EuclideanSpace ℂ m) (v : Fin r → EuclideanSpace ℂ m) (lam : Fin r → ℝ),
      (∀ i, u i ∈ subspaceM0 P Q) ∧ (∀ i, v i ∈ subspaceM1 P Q) ∧
      Orthonormal ℂ u ∧ Orthonormal ℂ v ∧ (∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, P.toEuclideanLin (u i) = u i) ∧ (∀ i, P.toEuclideanLin (v i) = 0) ∧
      (∀ i, Q.toEuclideanLin (u i) =
        (lam i : ℂ) • u i + (Real.sqrt (lam i * (1 - lam i)) : ℂ) • v i) ∧
      (∀ i, Q.toEuclideanLin (v i) =
        (Real.sqrt (lam i * (1 - lam i)) : ℂ) • u i + ((1 - lam i : ℝ) : ℂ) • v i) := by
  intro r
  let b₀ := stdOrthonormalBasis ℂ (subspaceM0 P Q)
  let T₀ := restrictPQP hP hQ
  let Hraw : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ ⟪b₀ i, T₀ (b₀ j)⟫_ℂ
  have hHraw : Hraw.IsHermitian := by
    ext i j : 1
    simp only [Hraw, Matrix.of_apply, conjTranspose_apply, RCLike.star_def, inner_conj_symm,
      Submodule.coe_inner]
    have hPi : P.toEuclideanLin (b₀ i) = b₀ i := (mem_projRange_iff hP _).mp (b₀ i).2.1
    have hPj : P.toEuclideanLin (b₀ j) = b₀ j := (mem_projRange_iff hP _).mp (b₀ j).2.1
    dsimp [T₀, restrictPQP]
    conv_lhs =>
      rw [inner_toEuclideanLin_left_of_isStarProjection hP, hPj,
        inner_toEuclideanLin_left_of_isStarProjection hQ, ← hPi,
        inner_toEuclideanLin_left_of_isStarProjection hP]
  let V := hHraw.eigenvectorBasis; let lam := hHraw.eigenvalues
  let e₀ : OrthonormalBasis (Fin r) ℂ (subspaceM0 P Q) := V.map b₀.repr.symm
  let u : Fin r → EuclideanSpace ℂ m := fun i ↦ (e₀ i : EuclideanSpace ℂ m)
  have hu_mem : ∀ i, u i ∈ subspaceM0 P Q := fun i ↦ (e₀ i).2
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [u, Submodule.coe_inner] using orthonormal_iff_ite.mp e₀.orthonormal i j
  have hT₀_eig : ∀ i, T₀ (e₀ i) = (lam i : ℂ) • e₀ i := by
    intro i; apply b₀.repr.injective; ext k : 1
    have he₀i : e₀ i = ∑ j : Fin r, V i j • b₀ j := by
      calc e₀ i = ∑ j : Fin r, b₀.repr (e₀ i) j • b₀ j := (b₀.sum_repr (e₀ i)).symm
        _ = ∑ j : Fin r, V i j • b₀ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            have hrep : b₀.repr (e₀ i) = V i := by
              dsimp only [e₀]
              rw [OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply]
            exact congrFun (congrArg WithLp.ofLp hrep) j
    rw [he₀i, map_sum, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, PiLp.smul_apply, Finset.sum_apply,
      smul_eq_mul, OrthonormalBasis.repr_apply_apply, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp b₀.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmul := congrFun (hHraw.mulVec_eigenvectorBasis i) k
    simp only [mulVec, dotProduct, Hraw, Matrix.of_apply] at hmul
    calc ∑ x : Fin r, (V i).ofLp x * ⟪b₀ k, T₀ (b₀ x)⟫_ℂ
        = ∑ x : Fin r, ⟪b₀ k, T₀ (b₀ x)⟫_ℂ * (V i).ofLp x :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (lam i : ℂ) * (V i).ofLp k := hmul
  have hPQu : ∀ i, P.toEuclideanLin (Q.toEuclideanLin (u i)) = (lam i : ℂ) • u i := fun i ↦
    congrArg Subtype.val (hT₀_eig i)
  have hPu : ∀ i, P.toEuclideanLin (u i) = u i := fun i ↦
    (mem_projRange_iff hP (u i)).mp (hu_mem i).1
  have hlam_ioo : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hQnorm : ((lam i : ℝ) : ℂ) = ⟪Q.toEuclideanLin (u i), Q.toEuclideanLin (u i)⟫_ℂ := by
      calc ((lam i : ℝ) : ℂ) = ⟪u i, (lam i : ℂ) • u i⟫_ℂ := by
            rw [inner_smul_right, orthonormal_iff_ite.mp hu_orth i i]; simp
        _ = ⟪u i, P.toEuclideanLin (Q.toEuclideanLin (u i))⟫_ℂ := by rw [hPQu i]
        _ = ⟪P.toEuclideanLin (u i), Q.toEuclideanLin (u i)⟫_ℂ :=
            (inner_toEuclideanLin_left_of_isStarProjection hP _ _).symm
        _ = ⟪u i, Q.toEuclideanLin (u i)⟫_ℂ := by rw [hPu i]
        _ = ⟪Q.toEuclideanLin (u i), Q.toEuclideanLin (u i)⟫_ℂ := by
            rw [inner_toEuclideanLin_left_of_isStarProjection hQ, ← toEuclideanLin_mul_apply,
              hQ.isIdempotentElem.eq]
    have hnorm : lam i = ‖Q.toEuclideanLin (u i)‖ ^ 2 := by
      have hre := congrArg RCLike.re hQnorm
      rw [inner_self_eq_norm_sq] at hre
      norm_cast at hre
    have hlam_pos : 0 < lam i := by
      by_contra hle; push Not at hle
      have hsq0 : ‖Q.toEuclideanLin (u i)‖ ^ 2 = 0 :=
        le_antisymm (hnorm ▸ hle) (sq_nonneg _)
      have hQ0 : Q.toEuclideanLin (u i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have horth0 := (Submodule.mem_orthogonal' _ _).mp (hu_mem i).2 (u i)
        (Submodule.mem_sup_right ((mem_subspaceV10_iff hP hQ (u i)).mpr ⟨hPu i, hQ0⟩))
      have h1 := orthonormal_iff_ite.mp hu_orth i i
      simp only [horth0, ↓reduceIte] at h1
      exact one_ne_zero h1.symm
    have hlam_lt : lam i < 1 := by
      have hQu_inner : ⟪u i, Q.toEuclideanLin (u i)⟫_ℂ = (lam i : ℂ) := by
        calc ⟪u i, Q.toEuclideanLin (u i)⟫_ℂ
          _ = ⟪P.toEuclideanLin (u i), Q.toEuclideanLin (u i)⟫_ℂ := by rw [hPu i]
          _ = ⟪u i, P.toEuclideanLin (Q.toEuclideanLin (u i))⟫_ℂ :=
              inner_toEuclideanLin_left_of_isStarProjection hP _ _
          _ = (lam i : ℂ) := by
              rw [hPQu i, inner_smul_right, orthonormal_iff_ite.mp hu_orth i i]; simp
      have hQu_inner' : ⟪Q.toEuclideanLin (u i), u i⟫_ℂ = (lam i : ℂ) := by
        calc ⟪Q.toEuclideanLin (u i), u i⟫_ℂ
          _ = ⟪Q.toEuclideanLin (u i), P.toEuclideanLin (u i)⟫_ℂ := by rw [hPu i]
          _ = ⟪P.toEuclideanLin (Q.toEuclideanLin (u i)), u i⟫_ℂ :=
              (inner_toEuclideanLin_left_of_isStarProjection hP _ _).symm
          _ = (lam i : ℂ) := by
              rw [hPQu i, inner_smul_left, Complex.conj_ofReal,
                orthonormal_iff_ite.mp hu_orth i i]; simp
      have horth_ii : ⟪u i, u i⟫_ℂ = 1 := by
        have h1 := orthonormal_iff_ite.mp hu_orth i i
        simpa using h1
      have hdiff : ((1 - lam i : ℝ) : ℂ) =
          ⟪u i - Q.toEuclideanLin (u i), u i - Q.toEuclideanLin (u i)⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          horth_ii, hQu_inner, hQu_inner', ← hQnorm]; push_cast; ring
      have hnorm_diff : 1 - lam i = ‖u i - Q.toEuclideanLin (u i)‖ ^ 2 := by
        have hre := congrArg RCLike.re hdiff
        rw [inner_self_eq_norm_sq] at hre
        norm_cast at hre
      by_contra hge; push Not at hge
      have hsq0 : ‖u i - Q.toEuclideanLin (u i)‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      have hQu : Q.toEuclideanLin (u i) = u i :=
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
      have horth0 := (Submodule.mem_orthogonal' _ _).mp (hu_mem i).2 (u i)
        (Submodule.mem_sup_left ((mem_subspaceV11_iff hP hQ (u i)).mpr ⟨hPu i, hQu⟩))
      have h1 := orthonormal_iff_ite.mp hu_orth i i
      simp only [horth0, ↓reduceIte] at h1
      exact one_ne_zero h1.symm
    exact ⟨hlam_pos, hlam_lt⟩
  let c : Fin r → ℝ := fun i ↦ Real.sqrt (lam i * (1 - lam i))
  have hc_pos : ∀ i, 0 < c i := fun i ↦
    Real.sqrt_pos.mpr (mul_pos (hlam_ioo i).1 (sub_pos.mpr (hlam_ioo i).2))
  let w : Fin r → EuclideanSpace ℂ m := fun i ↦ Q.toEuclideanLin (u i) - (lam i : ℂ) • u i
  let v : Fin r → EuclideanSpace ℂ m := fun i ↦ ((c i)⁻¹ : ℂ) • w i
  have hv_mem : ∀ i, v i ∈ subspaceM1 P Q := by
    intro i
    have hPw : P.toEuclideanLin (w i) = 0 := by simp [w, hPQu i, hPu i]
    refine ⟨(mem_orthogonal_projRange_iff hP (v i)).mpr (by simp [v, hPw]),
      (Submodule.mem_orthogonal' _ _).mpr fun y hy ↦ ?_⟩
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨hPa, hQa⟩ := (mem_subspaceV01_iff hP hQ a).mp ha
    obtain ⟨hPb, hQb⟩ := (mem_subspaceV00_iff hP hQ b).mp hb
    have hua : ⟪u i, a⟫_ℂ = 0 := by
      rw [← hPu i, inner_toEuclideanLin_left_of_isStarProjection hP, hPa, inner_zero_right]
    have hub : ⟪u i, b⟫_ℂ = 0 := by
      rw [← hPu i, inner_toEuclideanLin_left_of_isStarProjection hP, hPb, inner_zero_right]
    have hwa : ⟪w i, a⟫_ℂ = 0 := by
      have h1 : ⟪(lam i : ℂ) • u i, a⟫_ℂ = 0 := by rw [inner_smul_left, hua, mul_zero]
      dsimp only [w]
      rw [inner_sub_left, inner_toEuclideanLin_left_of_isStarProjection hQ, hQa, hua, h1, sub_zero]
    have hwb : ⟪w i, b⟫_ℂ = 0 := by
      have h1 : ⟪(lam i : ℂ) • u i, b⟫_ℂ = 0 := by rw [inner_smul_left, hub, mul_zero]
      dsimp only [w]
      rw [inner_sub_left, inner_toEuclideanLin_left_of_isStarProjection hQ, hQb, inner_zero_right,
        h1, sub_zero]
    simp [v, inner_add_right, inner_smul_left, hwa, hwb]
  have hw_inner : ∀ i j,
      ⟪w i, w j⟫_ℂ = if i = j then ((lam i * (1 - lam i) : ℝ) : ℂ) else 0 := by
    intro i j
    have hQuQu : ⟪Q.toEuclideanLin (u i), Q.toEuclideanLin (u j)⟫_ℂ =
        (lam j : ℂ) * ⟪u i, u j⟫_ℂ := by
      conv_lhs =>
        rw [inner_toEuclideanLin_left_of_isStarProjection hQ, ← toEuclideanLin_mul_apply,
          hQ.isIdempotentElem.eq, ← hPu i,
          inner_toEuclideanLin_left_of_isStarProjection hP, hPQu j, inner_smul_right]
    have hQuu : ⟪Q.toEuclideanLin (u i), u j⟫_ℂ = (lam i : ℂ) * ⟪u i, u j⟫_ℂ := by
      conv_lhs => rw [← hPu j]
      rw [← inner_toEuclideanLin_left_of_isStarProjection hP, hPQu i,
        inner_smul_left, Complex.conj_ofReal]
    have huQu : ⟪u i, Q.toEuclideanLin (u j)⟫_ℂ = (lam j : ℂ) * ⟪u i, u j⟫_ℂ := by
      conv_lhs =>
        rw [← hPu i, inner_toEuclideanLin_left_of_isStarProjection hP, hPQu j, inner_smul_right]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hQuQu, hQuu, huQu, orthonormal_iff_ite.mp hu_orth i j]
    split_ifs with hij
    · subst hij; push_cast; ring
    · simp
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [v, inner_smul_left, inner_smul_right, hw_inner i j]
    split_ifs with hij
    · subst hij
      simp only [map_inv₀, Complex.conj_ofReal]
      norm_cast
      have hsq : c i ^ 2 = lam i * (1 - lam i) :=
        Real.sq_sqrt (mul_nonneg (hlam_ioo i).1.le (sub_nonneg.mpr (hlam_ioo i).2.le))
      have hne : c i ≠ 0 := (hc_pos i).ne'
      field_simp [hne]; exact hsq.symm
    · rw [mul_zero, mul_zero]
  have hPv : ∀ i, P.toEuclideanLin (v i) = 0 := fun i ↦
    (mem_orthogonal_projRange_iff hP (v i)).mp (hv_mem i).1
  have hcv : ∀ i, (c i : ℂ) • v i = w i := fun i ↦ by
    simp only [v, smul_smul]; norm_cast; rw [mul_inv_cancel₀ (hc_pos i).ne', one_smul]
  have hQu : ∀ i, Q.toEuclideanLin (u i) = (lam i : ℂ) • u i + (c i : ℂ) • v i := fun i ↦ by
    rw [hcv i]; simp [w]
  have hQv : ∀ i, Q.toEuclideanLin (v i) =
      (c i : ℂ) • u i + ((1 - lam i : ℝ) : ℂ) • v i := by
    intro i
    have hQw : Q.toEuclideanLin (w i) =
        ((lam i * (1 - lam i) : ℝ) : ℂ) • u i + ((1 - lam i : ℝ) : ℂ) • w i := by
      simp only [w, map_sub, map_smul, ← toEuclideanLin_mul_apply, hQ.isIdempotentElem.eq]
      have hsub : Q.toEuclideanLin (u i) - (lam i : ℂ) • Q.toEuclideanLin (u i) =
          ((1 - lam i : ℝ) : ℂ) • Q.toEuclideanLin (u i) := by push_cast; rw [sub_smul, one_smul]
      rw [hsub, hQu i, smul_add, smul_smul]; push_cast; module
    simp only [v, map_smul, hQw, smul_add, smul_smul]; congr 1
    · congr 1
      norm_cast
      have hsq : c i ^ 2 = lam i * (1 - lam i) :=
        Real.sq_sqrt (mul_nonneg (hlam_ioo i).1.le (sub_nonneg.mpr (hlam_ioo i).2.le))
      have hne : c i ≠ 0 := (hc_pos i).ne'
      field_simp [hne]; exact hsq.symm
    · rw [← hcv i, smul_smul, mul_comm ((c i : ℂ)⁻¹), ← smul_smul, hcv i]
  exact ⟨u, v, lam, hu_mem, hv_mem, hu_orth, hv_orth, hlam_ioo, hPu, hPv, hQu, hQv⟩

/-- The dimension $k_1 = \dim(L^\perp \cap N^\perp)$ in Halmos's decomposition. -/
noncomputable def halmosDim00 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) : ℕ :=
  Module.finrank ℂ (subspaceV00 P Q)

theorem halmosDim00_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    halmosDim00 P Q = Module.finrank ℂ (subspaceV00 P Q) := rfl

/-- The dimension $k_2 = \dim(L \cap N^\perp)$ in Halmos's decomposition. -/
noncomputable def halmosDim10 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) : ℕ :=
  Module.finrank ℂ (subspaceV10 P Q)

theorem halmosDim10_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    halmosDim10 P Q = Module.finrank ℂ (subspaceV10 P Q) := rfl

/-- The dimension $k_3 = \dim(L^\perp \cap N)$ in Halmos's decomposition. -/
noncomputable def halmosDim01 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) : ℕ :=
  Module.finrank ℂ (subspaceV01 P Q)

theorem halmosDim01_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    halmosDim01 P Q = Module.finrank ℂ (subspaceV01 P Q) := rfl

/-- The dimension $k_4 = \dim(L \cap N)$ in Halmos's decomposition. -/
noncomputable def halmosDim11 {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) : ℕ :=
  Module.finrank ℂ (subspaceV11 P Q)

theorem halmosDim11_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    halmosDim11 P Q = Module.finrank ℂ (subspaceV11 P Q) := rfl

/-- The generic block rank $r = \dim M_0$ in Halmos's decomposition. -/
noncomputable def halmosDimGeneric {m : Type*} [Fintype m] [DecidableEq m]
    (P Q : Matrix m m ℂ) : ℕ :=
  Module.finrank ℂ (subspaceM0 P Q)

theorem halmosDimGeneric_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    halmosDimGeneric P Q = Module.finrank ℂ (subspaceM0 P Q) := rfl

/-- **Dimension equality in Theorem 3.7**: for any two orthogonal projections `P` and `Q`,
$\dim M_0 = \dim M_1$. -/
theorem finrank_subspaceM0_eq_finrank_subspaceM1 {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Module.finrank ℂ (subspaceM0 P Q) = Module.finrank ℂ (subspaceM1 P Q) := by
  have hle (A B : Matrix m m ℂ) (hA : IsStarProjection A) (hB : IsStarProjection B) :
      Module.finrank ℂ (subspaceM0 A B) ≤ Module.finrank ℂ (subspaceM1 A B) := by
    obtain ⟨_, v, _, _, hv_mem, _, hv_orth, _, _, _, _, _⟩ := exists_halmos_eigen_data hA hB
    let v' : Fin (Module.finrank ℂ (subspaceM0 A B)) → subspaceM1 A B := fun i ↦ ⟨v i, hv_mem i⟩
    have hv'_orth : Orthonormal ℂ v' := by rw [orthonormal_iff_ite] at hv_orth ⊢; exact hv_orth
    simpa using hv'_orth.linearIndependent.fintype_card_le_finrank
  have hM1_eq : subspaceM1 P Q = subspaceM0 (1 - P) (1 - Q) := by
    rw [subspaceM1_def, subspaceM0_def, subspaceV11_def, subspaceV10_def,
      projRange_one_sub_eq_orthogonal hP, projRange_one_sub_eq_orthogonal hQ,
      Submodule.orthogonal_orthogonal, sup_comm]; rfl
  have hM0_eq : subspaceM1 (1 - P) (1 - Q) = subspaceM0 P Q := by
    simp only [subspaceM1_def, subspaceM0_def, subspaceV01_def, subspaceV00_def,
      subspaceV11_def, subspaceV10_def, projRange_one_sub_eq_orthogonal hP,
      projRange_one_sub_eq_orthogonal hQ, Submodule.orthogonal_orthogonal, sup_comm]
  have hle2 := hle (1 - P) (1 - Q) hP.one_sub hQ.one_sub
  rw [← hM1_eq, hM0_eq] at hle2
  exact le_antisymm (hle P Q hP hQ) hle2

theorem exists_halmos_diagonal_decomposition {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ (lam : Fin (halmosDimGeneric P Q) → ℝ)
      (e : (Fin (halmosDim00 P Q) ⊕ Fin (halmosDim10 P Q) ⊕ Fin (halmosDim01 P Q) ⊕
        Fin (halmosDim11 P Q) ⊕ (Fin (halmosDimGeneric P Q) ⊕ Fin (halmosDimGeneric P Q))) ≃ m)
      (U : Matrix m m ℂ),
      (∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1) ∧
      U ∈ unitaryGroup m ℂ ∧
      U * P * Uᴴ = (halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) (halmosDimGeneric P Q)).reindex e e ∧
      U * Q * Uᴴ = (halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) (diagonal fun i : Fin (halmosDimGeneric P Q) ↦ (lam i : ℂ))).reindex
        e e := by
  rw [halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def, halmosDimGeneric_def]
  let k₁ := Module.finrank ℂ (subspaceV00 P Q)
  let k₂ := Module.finrank ℂ (subspaceV10 P Q)
  let k₃ := Module.finrank ℂ (subspaceV01 P Q)
  let k₄ := Module.finrank ℂ (subspaceV11 P Q)
  let r := Module.finrank ℂ (subspaceM0 P Q)
  obtain ⟨u, v, lam, hu_mem, hv_mem, hu_orth, hv_orth, hlam_ioo, hPu, hPv, hQu, hQv⟩ :=
    exists_halmos_eigen_data hP hQ
  let b00 := stdOrthonormalBasis ℂ (subspaceV00 P Q)
  let b10 := stdOrthonormalBasis ℂ (subspaceV10 P Q)
  let b01 := stdOrthonormalBasis ℂ (subspaceV01 P Q)
  let b11 := stdOrthonormalBasis ℂ (subspaceV11 P Q)
  let ι := Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄ ⊕ (Fin r ⊕ Fin r)
  let vec : ι → EuclideanSpace ℂ m
    | Sum.inl i => (b00 i : EuclideanSpace ℂ m)
    | Sum.inr (Sum.inl i) => (b10 i : EuclideanSpace ℂ m)
    | Sum.inr (Sum.inr (Sum.inl i)) => (b01 i : EuclideanSpace ℂ m)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => (b11 i : EuclideanSpace ℂ m)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => u i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => v i
  have hvec_orth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]
    have hV00_L : subspaceV00 P Q ≤ (projRange P)ᗮ := inf_le_left
    have hV00_N : subspaceV00 P Q ≤ (projRange Q)ᗮ := inf_le_right
    have hV10_L : subspaceV10 P Q ≤ projRange P := inf_le_left
    have hV10_N : subspaceV10 P Q ≤ (projRange Q)ᗮ := inf_le_right
    have hV01_L : subspaceV01 P Q ≤ (projRange P)ᗮ := inf_le_left
    have hV01_N : subspaceV01 P Q ≤ projRange Q := inf_le_right
    have hV11_L : subspaceV11 P Q ≤ projRange P := inf_le_left
    have hV11_N : subspaceV11 P Q ≤ projRange Q := inf_le_right
    have hM0_L : subspaceM0 P Q ≤ projRange P := inf_le_left
    have hM0_V : subspaceM0 P Q ≤ (subspaceV11 P Q ⊔ subspaceV10 P Q)ᗮ := inf_le_right
    have hM1_L : subspaceM1 P Q ≤ (projRange P)ᗮ := inf_le_left
    have hM1_V : subspaceM1 P Q ≤ (subspaceV01 P Q ⊔ subspaceV00 P Q)ᗮ := inf_le_right
    rintro (i | i | i | i | i | i) (j | j | j | j | j | j) <;> dsimp only [vec, ι]
    · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b00.orthonormal i j
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV00_L (b00 i).2 (hV10_L (b10 j).2)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV00_N (b00 i).2 (hV01_N (b01 j).2)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV00_L (b00 i).2 (hV11_L (b11 j).2)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV00_L (b00 i).2 (hM0_L (hu_mem j))
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM1_V
        (Submodule.mem_sup_right (b00 i).2) (hv_mem j)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV00_L (hV10_L (b10 i).2) (b00 j).2
    · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b10.orthonormal i j
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV01_L (hV10_L (b10 i).2) (b01 j).2
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV10_N (b10 i).2 (hV11_N (b11 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM0_V
        (Submodule.mem_sup_right (b10 i).2) (hu_mem j)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM1_L (hV10_L (b10 i).2) (hv_mem j)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV00_N (hV01_N (b01 i).2) (b00 j).2
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV01_L (b01 i).2 (hV10_L (b10 j).2)
    · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b01.orthonormal i j
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV01_L (b01 i).2 (hV11_L (b11 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hV01_L (b01 i).2 (hM0_L (hu_mem j))
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM1_V
        (Submodule.mem_sup_left (b01 i).2) (hv_mem j)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV00_L (hV11_L (b11 i).2) (b00 j).2
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV10_N (hV11_N (b11 i).2) (b10 j).2
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV01_L (hV11_L (b11 i).2) (b01 j).2
    · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b11.orthonormal i j
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM0_V
        (Submodule.mem_sup_left (b11 i).2) (hu_mem j)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM1_L (hV11_L (b11 i).2) (hv_mem j)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV00_L (hM0_L (hu_mem i)) (b00 j).2
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM0_V (hu_mem i)
        (Submodule.mem_sup_right (b10 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hV01_L (hM0_L (hu_mem i)) (b01 j).2
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM0_V (hu_mem i)
        (Submodule.mem_sup_left (b11 j).2)
    · convert orthonormal_iff_ite.mp hu_orth i j using 2; simp
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_right_le_orthogonal hM1_L (hM0_L (hu_mem i)) (hv_mem j)
    · simp only [reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM1_V (hv_mem i)
        (Submodule.mem_sup_right (b00 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM1_L (hv_mem i) (hV10_L (b10 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM1_V (hv_mem i)
        (Submodule.mem_sup_left (b01 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM1_L (hv_mem i) (hV11_L (b11 j).2)
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_of_mem_of_le_orthogonal hM1_L (hv_mem i) (hM0_L (hu_mem j))
    · convert orthonormal_iff_ite.mp hv_orth i j using 2; simp
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ m) = Fintype.card ι := by
    rw [finrank_euclideanSpace]; simp only [ι, Fintype.card_sum, Fintype.card_fin]
    have hsum := halmos_finrank_sum_eq_card P Q
    have hr_eq := (finrank_subspaceM0_eq_finrank_subspaceM1 hP hQ).symm
    dsimp [k₁, k₂, k₃, k₄, r] at hsum ⊢; omega
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ m) := orthonormalBasisOfCardEq hvec_orth hcard
  have hb_apply : ∀ a : ι, b a = vec a := orthonormalBasisOfCardEq_apply hvec_orth hcard
  let bStd := EuclideanSpace.basisFun m ℂ
  let e : ι ≃ m := b.toBasis.indexEquiv bStd.toBasis
  let b' := b.reindex e
  let U : Matrix m m ℂ := (bStd.toBasis.toMatrix b'.toBasis)ᴴ
  have hU_mem : U ∈ unitaryGroup m ℂ :=
    Unitary.star_mem (bStd.toMatrix_orthonormalBasis_mem_unitary b')
  have hconj_entry (A : Matrix m m ℂ) (k l : ι) :
      (U * A * Uᴴ) (e k) (e l) = ⟪b k, A.toEuclideanLin (b l)⟫_ℂ := by
    rw [conjTranspose_conjTranspose]
    have hbek : b' (e k) = b k := by simp [b']
    have hbel : b' (e l) = b l := by simp [b']
    simp only [U, bStd, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply', mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul, hbek, hbel]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  let H : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i : Fin r ↦ (lam i : ℂ))
  have h1H_eq : 1 - H = diagonal (fun i : Fin r ↦ ((1 - lam i : ℝ) : ℂ)) := by
    ext i j : 1; by_cases hij : i = j <;> simp [H, hij]
  have hsqrtH : CFC.sqrt (H * (1 - H)) =
      diagonal (fun i : Fin r ↦ (Real.sqrt (lam i * (1 - lam i)) : ℂ)) := by
    have hprod : H * (1 - H) = diagonal (fun i : Fin r ↦ ((lam i * (1 - lam i) : ℝ) : ℂ)) := by
      rw [h1H_eq]; ext i j : 1; by_cases hij : i = j <;> simp [H, hij]
    rw [hprod]
    exact cfc_sqrt_diagonal_of_nonneg fun i ↦
      mul_nonneg (hlam_ioo i).1.le (sub_nonneg.mpr (hlam_ioo i).2.le)
  have hP_lin (l : ι) :
      P.toEuclideanLin (b l) = ∑ k : ι, halmosBlockP k₁ k₂ k₃ k₄ r k l • b k := by
    rw [hb_apply l]
    rcases l with j | j | j | j | j | j
    · simp only [vec, ((mem_subspaceV00_iff hP hQ _).mp (b00 j).2).1]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with i | i | i | i | i | i <;> simp [halmosBlockP_def, halmosGenericBlockP_def]
    · simp only [vec, ((mem_subspaceV10_iff hP hQ _).mp (b10 j).2).1]; symm
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl j))]
      · simp [halmosBlockP_def, hb_apply, vec]
      · intro k _ hk
        rcases k with i | i | i | i | i | i
        · simp [halmosBlockP_def]
        · have hij : i ≠ j := fun h ↦ hk (by subst h; rfl)
          simp [halmosBlockP_def, hij]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [vec, ((mem_subspaceV01_iff hP hQ _).mp (b01 j).2).1]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with i | i | i | i | i | i <;> simp [halmosBlockP_def, halmosGenericBlockP_def]
    · simp only [vec, ((mem_subspaceV11_iff hP hQ _).mp (b11 j).2).1]; symm
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))]
      · simp [halmosBlockP_def, hb_apply, vec]
      · intro k _ hk
        rcases k with i | i | i | i | i | i
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · have hij : i ≠ j := fun h ↦ hk (by subst h; rfl)
          simp [halmosBlockP_def, hij]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [vec, hPu j]; symm
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))]
      · simp [halmosBlockP_def, halmosGenericBlockP_def, hb_apply, vec]
      · intro k _ hk
        rcases k with i | i | i | i | i | i
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · simp [halmosBlockP_def]
        · have hij : i ≠ j := fun h ↦ hk (by subst h; rfl)
          simp [halmosBlockP_def, halmosGenericBlockP_def, hij]
        · simp [halmosBlockP_def, halmosGenericBlockP_def]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [vec, hPv j]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with i | i | i | i | i | i <;> simp [halmosBlockP_def, halmosGenericBlockP_def]
  have hQ_lin (l : ι) :
      Q.toEuclideanLin (b l) = ∑ k : ι, halmosBlockQ k₁ k₂ k₃ k₄ H k l • b k := by
    rw [hb_apply l]
    rcases l with j | j | j | j | j | j
    · simp only [vec, ((mem_subspaceV00_iff hP hQ _).mp (b00 j).2).2]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with i | i | i | i | i | i <;> simp [halmosBlockQ_def, halmosGenericBlockQ_def]
    · simp only [vec, ((mem_subspaceV10_iff hP hQ _).mp (b10 j).2).2]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with i | i | i | i | i | i <;> simp [halmosBlockQ_def, halmosGenericBlockQ_def]
    · simp only [vec, ((mem_subspaceV01_iff hP hQ _).mp (b01 j).2).2]; symm
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inl j)))]
      · simp [halmosBlockQ_def, hb_apply, vec]
      · intro k _ hk
        rcases k with i | i | i | i | i | i
        · simp [halmosBlockQ_def]
        · simp [halmosBlockQ_def]
        · have hij : i ≠ j := fun h ↦ hk (by subst h; rfl)
          simp [halmosBlockQ_def, hij]
        · simp [halmosBlockQ_def]
        · simp [halmosBlockQ_def]
        · simp [halmosBlockQ_def]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [vec, ((mem_subspaceV11_iff hP hQ _).mp (b11 j).2).2]; symm
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))]
      · simp [halmosBlockQ_def, hb_apply, vec]
      · intro k _ hk
        rcases k with i | i | i | i | i | i
        · simp [halmosBlockQ_def]
        · simp [halmosBlockQ_def]
        · simp [halmosBlockQ_def]
        · have hij : i ≠ j := fun h ↦ hk (by subst h; rfl)
          simp [halmosBlockQ_def, hij]
        · simp [halmosBlockQ_def]
        · simp [halmosBlockQ_def]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · let idxU : ι := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      let idxV : ι := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
      have hne_uv : idxU ≠ idxV := by
        intro h; dsimp only [idxU, idxV, ι] at h; cases h
      simp only [vec, hQu j]; symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxU),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_uv.symm, Finset.mem_univ idxV⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase idxU).erase idxV,
          halmosBlockQ k₁ k₂ k₃ k₄ H k idxU • b k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkV : k ≠ idxV := (Finset.mem_erase.mp hk).1
        have hkU : k ≠ idxU := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rcases k with i | i | i | i | i | i
        · simp [idxU, halmosBlockQ_def]
        · simp [idxU, halmosBlockQ_def]
        · simp [idxU, halmosBlockQ_def]
        · simp [idxU, halmosBlockQ_def]
        · have hij : i ≠ j := fun h ↦ hkU (by subst h; rfl)
          simp [idxU, halmosBlockQ_def, halmosGenericBlockQ_def, H, hij]
        · have hij : i ≠ j := fun h ↦ hkV (by subst h; rfl)
          simp [idxU, halmosBlockQ_def, halmosGenericBlockQ_def, hsqrtH, hij]
      rw [hrest, add_zero]
      simp [idxU, idxV, halmosBlockQ_def, halmosGenericBlockQ_def, H, hsqrtH, hb_apply, vec]
    · let idxU : ι := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      let idxV : ι := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
      have hne_uv : idxU ≠ idxV := by
        intro h; dsimp only [idxU, idxV, ι] at h; cases h
      simp only [vec, hQv j]; symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxU),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_uv.symm, Finset.mem_univ idxV⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase idxU).erase idxV,
          halmosBlockQ k₁ k₂ k₃ k₄ H k idxV • b k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkV : k ≠ idxV := (Finset.mem_erase.mp hk).1
        have hkU : k ≠ idxU := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rcases k with i | i | i | i | i | i
        · simp [idxV, halmosBlockQ_def]
        · simp [idxV, halmosBlockQ_def]
        · simp [idxV, halmosBlockQ_def]
        · simp [idxV, halmosBlockQ_def]
        · have hij : i ≠ j := fun h ↦ hkU (by subst h; rfl)
          simp [idxV, halmosBlockQ_def, halmosGenericBlockQ_def, hsqrtH, hij]
        · have hij : i ≠ j := fun h ↦ hkV (by subst h; rfl)
          simp [idxV, halmosBlockQ_def, halmosGenericBlockQ_def, h1H_eq, hij]
      rw [hrest, add_zero]
      simp only [idxU, idxV, halmosBlockQ_def, halmosGenericBlockQ_def, fromBlocks_apply₂₂]
      rw [hsqrtH]
      simp [H, hb_apply, vec]
  have hP_conj : U * P * Uᴴ = (halmosBlockP k₁ k₂ k₃ k₄ r).reindex e e := by
    ext p q : 1; obtain ⟨k, rfl⟩ := e.surjective p; obtain ⟨l, rfl⟩ := e.surjective q
    rw [hconj_entry P k l, hP_lin l, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k]; simp [reindex_apply]
  have hQ_conj : U * Q * Uᴴ = (halmosBlockQ k₁ k₂ k₃ k₄ H).reindex e e := by
    ext p q : 1; obtain ⟨k, rfl⟩ := e.surjective p; obtain ⟨l, rfl⟩ := e.surjective q
    rw [hconj_entry Q k l, hQ_lin l, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k]; simp [reindex_apply]
  exact ⟨lam, e, U, hlam_ioo, hU_mem, hP_conj, hQ_conj⟩

/-- **Theorem 3.7 (Halmos's Two-Projections Theorem)**: For any two orthogonal projection matrices
`P, Q : Matrix m m ℂ`, there exist a positive-definite contraction `H : Matrix (Fin r) (Fin r) ℂ`,
an index equivalence `e`, and a unitary matrix `U ∈ unitaryGroup m ℂ` simultaneously conjugating
`P` and `Q` to `(halmosBlockP k₁ k₂ k₃ k₄ r).reindex e e` and
`(halmosBlockQ k₁ k₂ k₃ k₄ H).reindex e e`. -/
theorem halmos_two_projections_decomposition {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ (H : Matrix (Fin (halmosDimGeneric P Q)) (Fin (halmosDimGeneric P Q)) ℂ)
      (e : (Fin (halmosDim00 P Q) ⊕ Fin (halmosDim10 P Q) ⊕ Fin (halmosDim01 P Q) ⊕
        Fin (halmosDim11 P Q) ⊕ (Fin (halmosDimGeneric P Q) ⊕ Fin (halmosDimGeneric P Q))) ≃ m)
      (U : Matrix m m ℂ),
      H.PosDef ∧ (1 - H).PosDef ∧
      U ∈ unitaryGroup m ℂ ∧
      U * P * Uᴴ = (halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) (halmosDimGeneric P Q)).reindex e e ∧
      U * Q * Uᴴ = (halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) H).reindex e e := by
  obtain ⟨lam, e, U, hlam_ioo, hU_mem, hP_conj, hQ_conj⟩ :=
    exists_halmos_diagonal_decomposition hP hQ
  let H : Matrix (Fin (halmosDimGeneric P Q)) (Fin (halmosDimGeneric P Q)) ℂ :=
    diagonal (fun i ↦ (lam i : ℂ))
  have hH_pos : H.PosDef := posDef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_pos.mpr (hlam_ioo i).1
  have h1H_pos : (1 - H).PosDef := by
    have h1H : 1 - H =
        diagonal (fun i : Fin (halmosDimGeneric P Q) ↦ ((1 - lam i : ℝ) : ℂ)) := by
      ext i j : 1; by_cases hij : i = j <;> simp [H, hij]
    rw [h1H, posDef_diagonal_iff]; intro i
    exact RCLike.ofReal_pos.mpr (sub_pos.mpr (hlam_ioo i).2)
  exact ⟨H, e, U, hH_pos, h1H_pos, hU_mem, hP_conj, hQ_conj⟩

end HalmosNormalForm

end Papers.arxiv_2306_12613
