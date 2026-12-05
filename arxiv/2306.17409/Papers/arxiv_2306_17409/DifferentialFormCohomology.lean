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

public import PaperLib.Algebra.LieSuperalgebra.ChevalleyEilenbergAlgebra
public import PaperLib.Geometry.Manifold.SmoothFormAlgebra
public import Papers.arxiv_2306_17409.CoboundaryCohomology
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero

import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Poisson-Like Cohomology of Differential Forms and Dual Lie Superalgebras

This module formalizes the general commutative differential graded algebra (CDGA) Koszul Lie
superalgebra bracket, its positive and negative gradings, the differential-form coboundary and
de Rham comparison results, and the dual Lie algebra exterior superalgebra setup (including low
dimension automatic integrability of `2`-forms) in Section 3 of Kentaro Mikami, Tadayoshi Mizutani,
and Hajime Sato, *Poisson-like cohomologies associated with some Lie superalgebras*
(`arXiv:2306.17409v1`), under standard Lean axioms:

1. **Koszul Lie superalgebra bracket and grading isomorphism on CDGAs**: defines
   `cdgaSuperBracket 𝒜 d` by `[α, β] = (-1)^a • d (α * β)` on `α ∈ 𝒜 a`, establishes
   `TauCeti.IsGradedLieAlgebra` for both the negative grading `-(a + 1)` (`i ↦ 𝒜 (-i - 1)`) and
   the positive grading `a + 1` (`i ↦ 𝒜 (i - 1)`), shows that the identity map is a Lie
   superalgebra grading isomorphism inducing linear equivalences on
   `GeneralizedPoissonCohomology`, and proves the even-degree coboundary identities
   `d_φ = d ∘ e_φ = e_{d φ} + e_φ ∘ d` and `d_φ ∘ₗ d_φ = 0` when `d (φ * φ) = 0`.
2. **Smooth differential forms and comparison with de Rham cohomology**: specializes to
   `Manifold.SmoothFormAlgebra I M` on any `C²` manifold with corners `M`, proves coboundary
   integrability and operator decompositions for general and closed even `p`-forms, and constructs
   the canonical `ℝ`-linear isomorphism `smoothFormOneCohomologyEquivDeRham` identifying the
   Poisson-like cohomology of the constant `0`-form `1` with `TauCeti.deRhamCohomology I M k`.
3. **Dual Lie exterior superalgebra and automatic `2`-form integrability in dimension `≤ 4`**:
   defines `dualLieSuperBracket b` on `ExteriorAlgebra R (Module.Dual R 𝔪)` via
   `ChevalleyEilenberg.diff b`, proves automatic `[φ, φ] = 0` for odd-degree forms, and proves
   that whenever `Fintype.card ι ≤ 4` (in particular in dimension `4`) every `2`-form satisfies
   `[φ, φ] = 0` and defines generalized Poisson-like coboundary operators and cohomologies.

## Main declarations

- `Papers.arxiv_2306_17409.cdgaSuperBracket`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_cdga_neg`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_cdga_pos`,
  `Papers.arxiv_2306_17409.cdgaGradingCohomologyEquiv`,
  `Papers.arxiv_2306_17409.cdga_coboundaryOp_eq_comp_mulLeft`,
  `Papers.arxiv_2306_17409.cdga_coboundaryOp_eq_mulLeft_add`,
  `Papers.arxiv_2306_17409.cdga_isCoboundaryOp_of_even_pos`,
  `Papers.arxiv_2306_17409.cdga_isCoboundaryOp_of_even_neg`,
  `Papers.arxiv_2306_17409.cdga_coboundaryOp_of_closed_even`.
- `Papers.arxiv_2306_17409.smoothFormSuperBracket`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_smoothForm_neg`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_smoothForm_pos`,
  `Papers.arxiv_2306_17409.smoothForm_coboundaryOp_of`,
  `Papers.arxiv_2306_17409.smoothForm_isCoboundaryOp_pos`,
  `Papers.arxiv_2306_17409.smoothForm_coboundaryOp_of_closed_even`,
  `Papers.arxiv_2306_17409.smoothFormOneCohomologyEquivDeRham`,
  `Papers.arxiv_2306_17409.smoothFormOneCohomologyNegEquivDeRham`.
- `Papers.arxiv_2306_17409.dualLieSuperBracket`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_dualLie_neg`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_dualLie_pos`,
  `Papers.arxiv_2306_17409.dualLieSuperBracket_self_eq_zero_of_odd`,
  `Papers.arxiv_2306_17409.dualLieSuperBracket_self_eq_zero_of_twoForm_card_le_four`,
  `Papers.arxiv_2306_17409.dualLie_isCoboundaryOp_twoForm_pos_of_card_le_four`,
  `Papers.arxiv_2306_17409.dualLie_isCoboundaryOp_twoForm_neg_of_card_le_four`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 3 Koszul differential-form bracket and `-(a + 1)` vs `a + 1` grading isomorphism
    (`lines 942–953`): `cdgaSuperBracket`, `isGradedLieAlgebra_cdga_neg`,
    `isGradedLieAlgebra_cdga_pos`, `cdgaGradingRefl_isomorphism`,
    `cdgaGradingCohomologyEquiv`, `smoothFormSuperBracket`, `isGradedLieAlgebra_smoothForm_neg`,
    `isGradedLieAlgebra_smoothForm_pos`.
  - Section 3 Proposition 3.1 (1) & (2) and constant `0`-form `1` de Rham isomorphism
    (`lines 959–986`): `smoothForm_coboundaryOp_of`,
    `smoothForm_coboundaryOp_eq_extDeriv_comp_mulLeft`, `smoothForm_coboundaryOp_eq_mulLeft_add`,
    `smoothForm_coboundaryOp_comp_self`, `smoothForm_isCoboundaryOp_pos`,
    `smoothForm_coboundaryOp_of_closed_even`, `smoothForm_isCoboundaryOp_of_closed_even_pos`,
    `smoothFormOneCohomologyEquivDeRham`, `smoothFormOneCohomologyNegEquivDeRham`.
  - Section 3 dual Lie exterior superalgebra and odd-degree self-bracket (`lines 1020–1032`):
    `dualLieSuperBracket`, `isGradedLieAlgebra_dualLie_neg`, `isGradedLieAlgebra_dualLie_pos`,
    `dualLieSuperBracket_self_eq_zero_of_odd`, `dualLie_coboundaryOp_of_odd`.
  - Section 3.1 and Example 3.2 on `2`-forms when `dim 𝔪 ≤ 4` (`lines 1097–1115`):
    `exteriorPower_dual_eq_bot_of_card_lt`,
    `dualLieSuperBracket_self_eq_zero_of_twoForm_card_le_four`,
    `dualLie_isCoboundaryOp_twoForm_pos_of_card_le_four`,
    `dualLie_isCoboundaryOp_twoForm_neg_of_card_le_four`,
    `dualLie_isCoboundaryOp_twoForm_pos_of_card_eq_four`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff DirectSum ExteriorAlgebra Manifold Manifold.SmoothFormAlgebra

namespace Papers.arxiv_2306_17409

/-! ### 1. General CDGA Koszul Lie superalgebra, grading isomorphism, and even coboundaries -/

section CDGASuperBracket

/-- The Koszul Lie superalgebra bracket `[α, β] = (-1)^a • d (α * β)` for `α ∈ 𝒜 a` on a
graded `R`-algebra `(A, 𝒜)` equipped with an `R`-linear operator `d : A →ₗ[R] A`. -/
noncomputable def cdgaSuperBracket {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  (DirectSum.toModule R ℤ (A →ₗ[R] A) fun a ↦
    ({ toFun := fun (α : 𝒜 a) ↦ a.negOnePow • (d ∘ₗ LinearMap.mulLeft R (α : A))
       map_add' := fun α₁ α₂ ↦ LinearMap.ext fun b ↦ by
         simp only [Submodule.coe_add, add_mul, map_add, LinearMap.smul_apply,
           LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_add, LinearMap.add_apply]
       map_smul' := fun r α ↦ LinearMap.ext fun b ↦ by
         simp only [SetLike.val_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
           LinearMap.comp_apply, LinearMap.mulLeft_apply, RingHom.id_apply]
         exact smul_comm _ _ _ } : 𝒜 a →ₗ[R] A →ₗ[R] A)) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- Unapplied definitional formula for `cdgaSuperBracket 𝒜 d`. -/
theorem cdgaSuperBracket_def :
    cdgaSuperBracket 𝒜 d =
      (DirectSum.toModule R ℤ (A →ₗ[R] A) fun a ↦
        ({ toFun := fun (α : 𝒜 a) ↦ a.negOnePow • (d ∘ₗ LinearMap.mulLeft R (α : A))
           map_add' := fun α₁ α₂ ↦ LinearMap.ext fun b ↦ by
             simp only [Submodule.coe_add, add_mul, map_add, LinearMap.smul_apply,
               LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_add, LinearMap.add_apply]
           map_smul' := fun r α ↦ LinearMap.ext fun b ↦ by
             simp only [SetLike.val_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
               LinearMap.comp_apply, LinearMap.mulLeft_apply, RingHom.id_apply]
             exact smul_comm _ _ _ } : 𝒜 a →ₗ[R] A →ₗ[R] A)) ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap := by rfl

private lemma units_smul_mem {M : Type*} [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hx]

private lemma units_smul_mul {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Homogeneous evaluation `[α, β] = (-1)^a • d (α * β)` for `α ∈ 𝒜 a`. -/
theorem cdgaSuperBracket_of_mem_left {a : ℤ} {α : A} (hα : α ∈ 𝒜 a) (β : A) :
    cdgaSuperBracket 𝒜 d α β = a.negOnePow • d (α * β) := by
  rw [cdgaSuperBracket_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (ℳ := 𝒜) hα,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ ↦ 𝒜 i), DirectSum.toModule_lof]
  simp

/-- When `α ∈ 𝒜 a` has even degree `a`, `cdgaSuperBracket 𝒜 d α β = d (α * β)`. -/
theorem cdgaSuperBracket_of_even_left {a : ℤ} (ha : Even a) {α : A} (hα : α ∈ 𝒜 a) (β : A) :
    cdgaSuperBracket 𝒜 d α β = d (α * β) := by
  rw [cdgaSuperBracket_of_mem_left hα β, Int.negOnePow_even _ ha, one_smul]

/-- When `α ∈ 𝒜 a` has odd degree `a`, `cdgaSuperBracket 𝒜 d α β = -d (α * β)`. -/
theorem cdgaSuperBracket_of_odd_left {a : ℤ} (ha : Odd a) {α : A} (hα : α ∈ 𝒜 a) (β : A) :
    cdgaSuperBracket 𝒜 d α β = -d (α * β) := by
  rw [cdgaSuperBracket_of_mem_left hα β, Int.negOnePow_odd _ ha, Units.neg_smul, one_smul]

@[simp, grind =]
theorem cdgaSuperBracket_one_left (β : A) :
    cdgaSuperBracket 𝒜 d 1 β = d β := by
  rw [cdgaSuperBracket_of_even_left Even.zero (SetLike.one_mem_graded 𝒜) β, one_mul]

private lemma cdga_double_bracket (hA : TauCeti.IsCommDGAlgebra 𝒜 d) {a b : ℤ} {α β : A}
    (hα : α ∈ 𝒜 a) (hβ : β ∈ 𝒜 b) (γ : A) :
    cdgaSuperBracket 𝒜 d (cdgaSuperBracket 𝒜 d α β) γ =
      a.negOnePow • (d (α * β) * d γ) := by
  have hmem : cdgaSuperBracket 𝒜 d α β ∈ 𝒜 (a + b + 1) := by
    rw [cdgaSuperBracket_of_mem_left hα β]
    exact units_smul_mem _ _ (hA.isDGAlgebra.map_mem (SetLike.mul_mem_graded hα hβ))
  rw [cdgaSuperBracket_of_mem_left hmem γ, cdgaSuperBracket_of_mem_left hα β,
    units_smul_mul, LinearMap.map_smul_of_tower, smul_smul,
    hA.isDGAlgebra.leibniz (hA.isDGAlgebra.map_mem (SetLike.mul_mem_graded hα hβ)) γ,
    hA.isDGAlgebra.sq_zero, zero_mul, zero_add, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  have hp : ((a + b + 1) + a + (a + b + 1)).negOnePow = a.negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨a + b + 1, by ring⟩
  rw [hp]

private lemma cdga_double_bracket_cyclic (hA : TauCeti.IsCommDGAlgebra 𝒜 d)
    {a b : ℤ} (c : ℤ) {α β γ : A} (hα : α ∈ 𝒜 a) (hβ : β ∈ 𝒜 b) :
    ((-a - 1) * (-c - 1)).negOnePow • cdgaSuperBracket 𝒜 d (cdgaSuperBracket 𝒜 d α β) γ =
      (a * c + c + 1).negOnePow • (d α * (β * d γ)) +
        (a * c + a + c + 1).negOnePow • (α * (d β * d γ)) := by
  rw [cdga_double_bracket hA hα hβ γ, smul_smul, ← Int.negOnePow_add,
    hA.isDGAlgebra.leibniz hα β, add_mul, units_smul_mul, smul_add, smul_smul,
    ← Int.negOnePow_add, mul_assoc, mul_assoc]
  have p1 : ((-a - 1) * (-c - 1) + a).negOnePow = (a * c + c + 1).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨a, by ring⟩
  have p2 : ((-a - 1) * (-c - 1) + a + a).negOnePow = (a * c + a + c + 1).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨a, by ring⟩
  rw [p1, p2]

private lemma cdga_pair_cancel (hA : TauCeti.IsCommDGAlgebra 𝒜 d)
    {a b c : ℤ} {α β γ : A} (hα : α ∈ 𝒜 a) (hβ : β ∈ 𝒜 b) (hγ : γ ∈ 𝒜 c) :
    (a * c + c + 1).negOnePow • (d α * (β * d γ)) +
      (b * a + b + a + 1).negOnePow • (β * (d γ * d α)) = 0 := by
  have hdα : d α ∈ 𝒜 (a + 1) := hA.isDGAlgebra.map_mem hα
  have hdγ : d γ ∈ 𝒜 (c + 1) := hA.isDGAlgebra.map_mem hγ
  have h1 : d γ * d α = ((c + 1) * (a + 1)).negOnePow • (d α * d γ) :=
    hA.isGradedCommutative.mul_comm_koszul hdγ hdα
  have h2 : β * d α = (b * (a + 1)).negOnePow • (d α * β) :=
    hA.isGradedCommutative.mul_comm_koszul hβ hdα
  rw [h1, mul_units_smul, ← mul_assoc (d α) β (d γ), ← mul_assoc β (d α) (d γ), h2,
    units_smul_mul, mul_assoc, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hpow : (b * a + b + a + 1 + (c + 1) * (a + 1) + b * (a + 1)).negOnePow =
      -((a * c + c + 1).negOnePow) := by
    rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
    exact ⟨b * a + b + a, by ring⟩
  rw [hpow, Units.neg_smul, add_neg_cancel]

/-- **CDGA Koszul Lie superalgebra theorem (negative grading)**: for any commutative differential
graded `R`-algebra `(A, 𝒜, d)`, equipping `A` with the grading `i ↦ 𝒜 (-i - 1)` (so `a`-forms sit
in grade `-(a + 1)`) and `cdgaSuperBracket 𝒜 d` yields a degree-`0` `ℤ`-graded Lie superalgebra. -/
theorem isGradedLieAlgebra_cdga_neg (hA : TauCeti.IsCommDGAlgebra 𝒜 d) :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ 𝒜 (-i - 1)) 0 (cdgaSuperBracket 𝒜 d) := by
  refine isGradedLieAlgebra_iff_paperJacobi.mpr ⟨?_, ?_, ?_⟩
  · intro p q α β hα hβ
    rw [cdgaSuperBracket_of_mem_left hα β]
    have hm : d (α * β) ∈ 𝒜 ((-p - 1) + (-q - 1) + 1) :=
      hA.isDGAlgebra.map_mem (SetLike.mul_mem_graded hα hβ)
    rw [show (-p - 1) + (-q - 1) + 1 = -(p + q) - 1 by ring] at hm
    exact units_smul_mem _ _ hm
  · intro p q α β hα hβ
    rw [cdgaSuperBracket_of_mem_left hα β, cdgaSuperBracket_of_mem_left hβ α,
      hA.isGradedCommutative.mul_comm_koszul hβ hα, LinearMap.map_smul_of_tower, smul_smul,
      smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    have hpow : (p * q + (-q - 1) + (-q - 1) * (-p - 1)).negOnePow = -((-p - 1).negOnePow) := by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
      exact ⟨p * q + p, by ring⟩
    rw [hpow, Units.neg_smul, add_neg_cancel]
  · intro x y z α β γ hα hβ hγ
    have hxa : x = -(-x - 1) - 1 := by ring
    have hyb : y = -(-y - 1) - 1 := by ring
    have hzc : z = -(-z - 1) - 1 := by ring
    rw [hxa, hyb, hzc, cdga_double_bracket_cyclic hA (-z - 1) hα hβ,
      cdga_double_bracket_cyclic hA (-x - 1) hβ hγ, cdga_double_bracket_cyclic hA (-y - 1) hγ hα]
    have p1 := cdga_pair_cancel hA hα hβ hγ
    have p2 := cdga_pair_cancel hA hβ hγ hα
    have p3 := cdga_pair_cancel hA hγ hα hβ
    have hre : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : A,
        (u₁ + u₂) + (v₁ + v₂) + (w₁ + w₂) = (u₁ + v₂) + (v₁ + w₂) + (w₁ + u₂) := by
      intros; abel
    rw [hre, p1, p2, p3, add_zero, add_zero]

/-- **CDGA Koszul Lie superalgebra theorem (positive grading)**: equipping `A` with the grading
`i ↦ 𝒜 (i - 1)` (so `a`-forms sit in grade `a + 1`) and `cdgaSuperBracket 𝒜 d` yields a degree-`0`
`ℤ`-graded Lie superalgebra. -/
theorem isGradedLieAlgebra_cdga_pos (hA : TauCeti.IsCommDGAlgebra 𝒜 d) :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ 𝒜 (i - 1)) 0 (cdgaSuperBracket 𝒜 d) := by
  have h := (isGradedLieAlgebra_neg_iff (fun i : ℤ ↦ 𝒜 (-i - 1)) (cdgaSuperBracket 𝒜 d)).mpr
    (isGradedLieAlgebra_cdga_neg hA)
  simpa only [neg_neg] using h

/-- The identity linear equivalence `LinearEquiv.refl R A` is a Lie superalgebra grading
isomorphism between the negative grading `k ↦ 𝒜 (-k - 1)` and the positive grading
`j ↦ 𝒜 (j - 1)`, preserving `cdgaSuperBracket 𝒜 d` and mapping grade `j` onto grade `-j`. -/
theorem cdgaGradingRefl_isomorphism :
    (∀ x y : A, LinearEquiv.refl R A (cdgaSuperBracket 𝒜 d x y) =
      cdgaSuperBracket 𝒜 d (LinearEquiv.refl R A x) (LinearEquiv.refl R A y)) ∧
    (∀ i : ℤ, (fun k : ℤ ↦ 𝒜 (-k - 1)) (-i) = (fun j : ℤ ↦ 𝒜 (j - 1)) i) ∧
    (∀ (j : ℤ) (x : A),
      x ∈ (fun k : ℤ ↦ 𝒜 (-k - 1)) j ↔
        LinearEquiv.refl R A x ∈ (fun k : ℤ ↦ 𝒜 (k - 1)) (-j)) := by
  refine ⟨fun _ _ ↦ by rfl, fun _ ↦ by simp, fun _ _ ↦ Iff.rfl⟩

omit [GradedAlgebra 𝒜] in
/-- Equivalence of `IsCoboundaryOp` between the negative grading `-q` on `i ↦ 𝒜 (-i - 1)` and the
positive grading `q` on `i ↦ 𝒜 (i - 1)`. -/
theorem isCoboundaryOp_cdga_neg_iff_pos {q : ℤ} {Φ : A →ₗ[R] A} :
    IsCoboundaryOp (fun i : ℤ ↦ 𝒜 (-i - 1)) (-q) Φ ↔
      IsCoboundaryOp (fun i : ℤ ↦ 𝒜 (i - 1)) q Φ := by
  refine ⟨fun h ↦ ⟨fun {i x} hx ↦ ?_, h.comp_self⟩, fun h ↦ ⟨fun {i x} hx ↦ ?_, h.comp_self⟩⟩
  · have hm := h.map_mem (i := -i) (by simpa using hx)
    rwa [show -(-i + -q) - 1 = i + q - 1 by ring] at hm
  · have hm := h.map_mem (i := -i) hx
    rwa [show -i + q - 1 = -(i + -q) - 1 by ring] at hm

omit [GradedAlgebra 𝒜] in
/-- Canonical linear isomorphism between the generalized Poisson-like cohomology groups for the
negative CDGA grading `k ↦ 𝒜 (-k - 1)` at grade `-i` (operator degree `-q`) and the positive CDGA
grading `j ↦ 𝒜 (j - 1)` at grade `i` (operator degree `q`), induced by the identity map. -/
def cdgaGradingCohomologyEquiv {q : ℤ} {Φ : A →ₗ[R] A}
    (hΦ_neg : IsCoboundaryOp (fun k : ℤ ↦ 𝒜 (-k - 1)) (-q) Φ)
    (hΦ_pos : IsCoboundaryOp (fun j : ℤ ↦ 𝒜 (j - 1)) q Φ) (i : ℤ) :
    GeneralizedPoissonCohomology (fun k : ℤ ↦ 𝒜 (-k - 1)) (-q) Φ hΦ_neg (-i) ≃ₗ[R]
      GeneralizedPoissonCohomology (fun j : ℤ ↦ 𝒜 (j - 1)) q Φ hΦ_pos i :=
  generalizedPoissonCohomologyEquiv hΦ_neg (-i) hΦ_pos i
    (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by ring)))
    (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by ring)))
    (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by ring)))
    (fun x ↦ by rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply])
    (fun y ↦ by
      rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply, coe_gradedPieceHom_apply])

omit [GradedAlgebra 𝒜] in
/-- Definitional formula for `cdgaGradingCohomologyEquiv`. -/
theorem cdgaGradingCohomologyEquiv_def {q : ℤ} {Φ : A →ₗ[R] A}
    (hΦ_neg : IsCoboundaryOp (fun k : ℤ ↦ 𝒜 (-k - 1)) (-q) Φ)
    (hΦ_pos : IsCoboundaryOp (fun j : ℤ ↦ 𝒜 (j - 1)) q Φ) (i : ℤ) :
    cdgaGradingCohomologyEquiv hΦ_neg hΦ_pos i =
      generalizedPoissonCohomologyEquiv hΦ_neg (-i) hΦ_pos i
        (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by ring)))
        (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by ring)))
        (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by ring)))
        (fun x ↦ by rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply])
        (fun y ↦ by
          rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply,
            coe_gradedPieceHom_apply]) := by rfl

omit [GradedAlgebra 𝒜] in
@[simp]
theorem cdgaGradingCohomologyEquiv_mk {q : ℤ} {Φ : A →ₗ[R] A}
    (hΦ_neg : IsCoboundaryOp (fun k : ℤ ↦ 𝒜 (-k - 1)) (-q) Φ)
    (hΦ_pos : IsCoboundaryOp (fun j : ℤ ↦ 𝒜 (j - 1)) q Φ) (i : ℤ)
    (z : LinearMap.ker (gradedPieceHom (fun k : ℤ ↦ 𝒜 (-k - 1)) (-q) Φ hΦ_neg.map_mem (-i))) :
    cdgaGradingCohomologyEquiv hΦ_neg hΦ_pos i (GeneralizedPoissonCohomology.mk z) =
      GeneralizedPoissonCohomology.mk (hΦ := hΦ_pos) ⟨⟨z.1.1, by simpa using z.1.2⟩, by
        have hz := z.2
        rw [mem_ker_gradedPieceHom_iff] at hz ⊢
        exact hz⟩ := by
  rw [cdgaGradingCohomologyEquiv_def, generalizedPoissonCohomologyEquiv_mk]
  congr 1

/-- When `φ ∈ 𝒜 p` has even degree `p`, `coboundaryOp (cdgaSuperBracket 𝒜 d) φ` equals
`d ∘ₗ LinearMap.mulLeft R φ`. -/
theorem cdga_coboundaryOp_eq_comp_mulLeft {p : ℤ} (hp : Even p) {φ : A} (hφ : φ ∈ 𝒜 p) :
    coboundaryOp (cdgaSuperBracket 𝒜 d) φ = d ∘ₗ LinearMap.mulLeft R φ := by
  ext U
  simp [coboundaryOp_apply, cdgaSuperBracket_of_even_left hp hφ]

/-- Leibniz expansion `d_φ = e_{d φ} + e_φ ∘ d` for an even-degree element `φ ∈ 𝒜 p` in a CDGA. -/
theorem cdga_coboundaryOp_eq_mulLeft_add (hA : TauCeti.IsCommDGAlgebra 𝒜 d) {p : ℤ} (hp : Even p)
    {φ : A} (hφ : φ ∈ 𝒜 p) :
    coboundaryOp (cdgaSuperBracket 𝒜 d) φ =
      LinearMap.mulLeft R (d φ) + LinearMap.mulLeft R φ ∘ₗ d := by
  ext U
  simp only [coboundaryOp_apply, cdgaSuperBracket_of_even_left hp hφ, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.comp_apply, hA.isDGAlgebra.leibniz hφ U,
    Int.negOnePow_even _ hp, one_smul]

/-- In a torsion-free CDGA `(A, 𝒜, d)`, if `φ ∈ 𝒜 p` has even degree `p` and satisfies
`d (φ * φ) = 0`, then `d_φ ∘ₗ d_φ = 0`. -/
theorem cdga_coboundaryOp_comp_self_of_even (hA : TauCeti.IsCommDGAlgebra 𝒜 d) [IsAddTorsionFree A]
    {p : ℤ} (hp : Even p) {φ : A} (hφ : φ ∈ 𝒜 p) (hφφ : d (φ * φ) = 0) :
    coboundaryOp (cdgaSuperBracket 𝒜 d) φ ∘ₗ coboundaryOp (cdgaSuperBracket 𝒜 d) φ = 0 := by
  let _ : DirectSum.Decomposition (fun i : ℤ ↦ 𝒜 (i - 1)) :=
    decompositionReindex 𝒜 (Equiv.subRight (1 : ℤ))
  have hodd : Odd (p + 1) := by obtain ⟨k, rfl⟩ := hp; exact ⟨k, by ring⟩
  have hmem : φ ∈ (fun i : ℤ ↦ 𝒜 (i - 1)) (p + 1) := by simpa using hφ
  have hbr : cdgaSuperBracket 𝒜 d φ φ = 0 := by
    rw [cdgaSuperBracket_of_even_left hp hφ, hφφ]
  exact coboundaryOp_comp_self (isGradedLieAlgebra_cdga_pos hA) hodd hmem hbr

/-- Even-degree CDGA coboundary operator theorem (positive grading): for `[IsAddTorsionFree A]`,
`Even p`, `φ ∈ 𝒜 p`, and `d (φ * φ) = 0`, `coboundaryOp (cdgaSuperBracket 𝒜 d) φ` is a degree
`p + 1` coboundary operator on `i ↦ 𝒜 (i - 1)`. -/
theorem cdga_isCoboundaryOp_of_even_pos (hA : TauCeti.IsCommDGAlgebra 𝒜 d) [IsAddTorsionFree A]
    {p : ℤ} (hp : Even p) {φ : A} (hφ : φ ∈ 𝒜 p) (hφφ : d (φ * φ) = 0) :
    IsCoboundaryOp (fun i : ℤ ↦ 𝒜 (i - 1)) (p + 1) (coboundaryOp (cdgaSuperBracket 𝒜 d) φ) where
  map_mem {_ U} hU := by
    have hmem : φ ∈ (fun j : ℤ ↦ 𝒜 (j - 1)) (p + 1) := by simpa using hφ
    exact coboundaryOp_mem (isGradedLieAlgebra_cdga_pos hA) hmem hU
  comp_self := cdga_coboundaryOp_comp_self_of_even hA hp hφ hφφ

/-- Even-degree CDGA coboundary operator theorem (negative grading): for `[IsAddTorsionFree A]`,
`Even p`, `φ ∈ 𝒜 p`, and `d (φ * φ) = 0`, `coboundaryOp (cdgaSuperBracket 𝒜 d) φ` is a degree
`-(p + 1)` coboundary operator on `i ↦ 𝒜 (-i - 1)`. -/
theorem cdga_isCoboundaryOp_of_even_neg (hA : TauCeti.IsCommDGAlgebra 𝒜 d) [IsAddTorsionFree A]
    {p : ℤ} (hp : Even p) {φ : A} (hφ : φ ∈ 𝒜 p) (hφφ : d (φ * φ) = 0) :
    IsCoboundaryOp (fun i : ℤ ↦ 𝒜 (-i - 1)) (-(p + 1))
      (coboundaryOp (cdgaSuperBracket 𝒜 d) φ) :=
  isCoboundaryOp_cdga_neg_iff_pos.mpr (cdga_isCoboundaryOp_of_even_pos hA hp hφ hφφ)

/-- When `φ ∈ 𝒜 p` has even degree `p` and is closed (`d φ = 0`), `d (φ * φ) = 0`,
`[φ, φ] = 0`, and `d_φ = LinearMap.mulLeft R φ ∘ₗ d`. -/
theorem cdga_coboundaryOp_of_closed_even (hA : TauCeti.IsCommDGAlgebra 𝒜 d) {p : ℤ} (hp : Even p)
    {φ : A} (hφ : φ ∈ 𝒜 p) (hdφ : d φ = 0) :
    d (φ * φ) = 0 ∧
      cdgaSuperBracket 𝒜 d φ φ = 0 ∧
      coboundaryOp (cdgaSuperBracket 𝒜 d) φ = LinearMap.mulLeft R φ ∘ₗ d := by
  have hsq : d (φ * φ) = 0 := by
    rw [hA.isDGAlgebra.leibniz hφ φ, hdφ, zero_mul, mul_zero, smul_zero, add_zero]
  have h0 : LinearMap.mulLeft R (0 : A) = 0 := by ext; simp
  refine ⟨hsq, ?_, ?_⟩
  · rw [cdgaSuperBracket_of_even_left hp hφ, hsq]
  · rw [cdga_coboundaryOp_eq_mulLeft_add hA hp hφ, hdφ, h0, zero_add]

/-- Every closed even-degree element `φ ∈ 𝒜 p` (`d φ = 0`) in a torsion-free CDGA defines a
degree `p + 1` coboundary operator on `i ↦ 𝒜 (i - 1)`. -/
theorem cdga_isCoboundaryOp_of_closed_even_pos (hA : TauCeti.IsCommDGAlgebra 𝒜 d)
    [IsAddTorsionFree A] {p : ℤ} (hp : Even p) {φ : A} (hφ : φ ∈ 𝒜 p) (hdφ : d φ = 0) :
    IsCoboundaryOp (fun i : ℤ ↦ 𝒜 (i - 1)) (p + 1) (coboundaryOp (cdgaSuperBracket 𝒜 d) φ) :=
  cdga_isCoboundaryOp_of_even_pos hA hp hφ (cdga_coboundaryOp_of_closed_even hA hp hφ hdφ).1

/-- Every closed even-degree element `φ ∈ 𝒜 p` (`d φ = 0`) in a torsion-free CDGA defines a
degree `-(p + 1)` coboundary operator on `i ↦ 𝒜 (-i - 1)`. -/
theorem cdga_isCoboundaryOp_of_closed_even_neg (hA : TauCeti.IsCommDGAlgebra 𝒜 d)
    [IsAddTorsionFree A] {p : ℤ} (hp : Even p) {φ : A} (hφ : φ ∈ 𝒜 p) (hdφ : d φ = 0) :
    IsCoboundaryOp (fun i : ℤ ↦ 𝒜 (-i - 1)) (-(p + 1))
      (coboundaryOp (cdgaSuperBracket 𝒜 d) φ) :=
  isCoboundaryOp_cdga_neg_iff_pos.mpr (cdga_isCoboundaryOp_of_closed_even_pos hA hp hφ hdφ)

end CDGASuperBracket

/-! ### 2. Smooth differential forms on manifolds and comparison with de Rham cohomology -/

section SmoothFormCohomology

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

variable (I M) in
/-- Koszul Lie superalgebra bracket `[α, β] = (-1)^a d(α ∧ β)` on the graded algebra
`Manifold.SmoothFormAlgebra I M` of smooth differential forms on `M`. -/
noncomputable def smoothFormSuperBracket :
    Manifold.SmoothFormAlgebra I M →ₗ[ℝ]
      Manifold.SmoothFormAlgebra I M →ₗ[ℝ] Manifold.SmoothFormAlgebra I M :=
  cdgaSuperBracket (Manifold.SmoothFormAlgebra.intGrading I M)
    (Manifold.SmoothFormAlgebra.extDeriv I M)

/-- Definitional formula for `smoothFormSuperBracket`. -/
theorem smoothFormSuperBracket_def :
    smoothFormSuperBracket I M =
      cdgaSuperBracket (Manifold.SmoothFormAlgebra.intGrading I M)
        (Manifold.SmoothFormAlgebra.extDeriv I M) := by rfl

@[simp, grind =]
theorem smoothFormSuperBracket_of_of (a b : ℕ) (α : SmoothForm I M ℝ a)
    (β : SmoothForm I M ℝ b) :
    smoothFormSuperBracket I M (DirectSum.of (SmoothForm I M ℝ) a α)
        (DirectSum.of (SmoothForm I M ℝ) b β) =
      (a : ℤ).negOnePow • DirectSum.of (SmoothForm I M ℝ) (a + b + 1)
        (mextDerivₗ I (F := ℝ) (a + b) (SmoothForm.wedge α β)) := by
  rw [smoothFormSuperBracket_def,
    cdgaSuperBracket_of_mem_left (Manifold.SmoothFormAlgebra.of_mem_intGrading a α),
    Manifold.SmoothFormAlgebra.of_mul_of, Manifold.SmoothFormAlgebra.extDeriv_of]

variable (I M) in
/-- Smooth differential forms `⨁ j, Λ^j T*M` form a degree-`0` `ℤ`-graded Lie superalgebra under
`smoothFormSuperBracket I M` with the negative grading `-(j + 1)` (`i ↦ intGrading I M (-i - 1)`).
-/
theorem isGradedLieAlgebra_smoothForm_neg :
    TauCeti.IsGradedLieAlgebra
      (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1)) 0
      (smoothFormSuperBracket I M) :=
  isGradedLieAlgebra_cdga_neg (Manifold.SmoothFormAlgebra.isCommDGAlgebra I M)

variable (I M) in
/-- Smooth differential forms `⨁ j, Λ^j T*M` form a degree-`0` `ℤ`-graded Lie superalgebra under
`smoothFormSuperBracket I M` with the positive grading `j + 1` (`i ↦ intGrading I M (i - 1)`). -/
theorem isGradedLieAlgebra_smoothForm_pos :
    TauCeti.IsGradedLieAlgebra
      (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) 0
      (smoothFormSuperBracket I M) :=
  isGradedLieAlgebra_cdga_pos (Manifold.SmoothFormAlgebra.isCommDGAlgebra I M)

private lemma even_natCast_int {p : ℕ} (hp : Even p) : Even (p : ℤ) := by
  obtain ⟨k, rfl⟩ := hp
  exact ⟨k, by omega⟩

private lemma smoothForm_isAddTorsionFree : IsAddTorsionFree (Manifold.SmoothFormAlgebra I M) where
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

/-- For an even `p`-form `φ`, `[of φ, of φ] = 0` holds if and only if `d(φ ∧ φ) = 0`. -/
theorem smoothFormSuperBracket_self_eq_zero_iff {p : ℕ} (hp : Even p) (φ : SmoothForm I M ℝ p) :
    smoothFormSuperBracket I M (DirectSum.of (SmoothForm I M ℝ) p φ)
        (DirectSum.of (SmoothForm I M ℝ) p φ) = 0 ↔
      mextDerivₗ I (F := ℝ) (p + p) (SmoothForm.wedge φ φ) = 0 := by
  rw [smoothFormSuperBracket_of_of, Int.negOnePow_even _ (even_natCast_int hp), one_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have heval := congrArg (fun w : Manifold.SmoothFormAlgebra I M ↦ w (p + p + 1)) h
  simpa using heval

/-- Action of `d_φ = coboundaryOp (smoothFormSuperBracket I M) (of p φ)` on homogeneous `q`-forms
when `φ` is an even `p`-form: `d_φ(U) = d(φ ∧ U)`. -/
theorem smoothForm_coboundaryOp_of {p : ℕ} (hp : Even p) (φ : SmoothForm I M ℝ p)
    (q : ℕ) (U : SmoothForm I M ℝ q) :
    coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ)
        (DirectSum.of (SmoothForm I M ℝ) q U) =
      DirectSum.of (SmoothForm I M ℝ) (p + q + 1)
        (mextDerivₗ I (F := ℝ) (p + q) (SmoothForm.wedge φ U)) := by
  rw [coboundaryOp_apply, smoothFormSuperBracket_of_of,
    Int.negOnePow_even _ (even_natCast_int hp), one_smul]

/-- Operator factorization `d_φ = d ∘ e_φ` on `Manifold.SmoothFormAlgebra I M` for an even `p`-form
`φ`. -/
theorem smoothForm_coboundaryOp_eq_extDeriv_comp_mulLeft {p : ℕ} (hp : Even p)
    (φ : SmoothForm I M ℝ p) :
    coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ) =
      Manifold.SmoothFormAlgebra.extDeriv I M ∘ₗ
        LinearMap.mulLeft ℝ (DirectSum.of (SmoothForm I M ℝ) p φ) :=
  cdga_coboundaryOp_eq_comp_mulLeft (even_natCast_int hp)
    (Manifold.SmoothFormAlgebra.of_mem_intGrading p φ)

/-- Operator decomposition `d_φ = e_{d φ} + e_φ ∘ d` on `Manifold.SmoothFormAlgebra I M` for an
even `p`-form `φ`. -/
theorem smoothForm_coboundaryOp_eq_mulLeft_add {p : ℕ} (hp : Even p) (φ : SmoothForm I M ℝ p) :
    coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ) =
      LinearMap.mulLeft ℝ
          (Manifold.SmoothFormAlgebra.extDeriv I M (DirectSum.of (SmoothForm I M ℝ) p φ)) +
        LinearMap.mulLeft ℝ (DirectSum.of (SmoothForm I M ℝ) p φ) ∘ₗ
          Manifold.SmoothFormAlgebra.extDeriv I M :=
  cdga_coboundaryOp_eq_mulLeft_add (Manifold.SmoothFormAlgebra.isCommDGAlgebra I M)
    (even_natCast_int hp) (Manifold.SmoothFormAlgebra.of_mem_intGrading p φ)

/-- If `φ : SmoothForm I M ℝ p` has even degree `p` and satisfies `d(φ ∧ φ) = 0`, then
`d_φ ∘ₗ d_φ = 0`. -/
theorem smoothForm_coboundaryOp_comp_self {p : ℕ} (hp : Even p) (φ : SmoothForm I M ℝ p)
    (hφφ : mextDerivₗ I (F := ℝ) (p + p) (SmoothForm.wedge φ φ) = 0) :
    coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ) ∘ₗ
      coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ) = 0 := by
  let _ : IsAddTorsionFree (Manifold.SmoothFormAlgebra I M) := smoothForm_isAddTorsionFree
  rw [smoothFormSuperBracket_def]
  refine cdga_coboundaryOp_comp_self_of_even (Manifold.SmoothFormAlgebra.isCommDGAlgebra I M)
    (even_natCast_int hp) (Manifold.SmoothFormAlgebra.of_mem_intGrading p φ) ?_
  rw [Manifold.SmoothFormAlgebra.of_mul_of, Manifold.SmoothFormAlgebra.extDeriv_of, hφφ, map_zero]

/-- Smooth differential form coboundary theorem (positive grading): any even `p`-form `φ` with
`d(φ ∧ φ) = 0` defines a degree `p + 1` coboundary operator on
`i ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)`, hence well-defined Poisson-like cohomology
groups. -/
theorem smoothForm_isCoboundaryOp_pos {p : ℕ} (hp : Even p) (φ : SmoothForm I M ℝ p)
    (hφφ : mextDerivₗ I (F := ℝ) (p + p) (SmoothForm.wedge φ φ) = 0) :
    IsCoboundaryOp (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) ((p : ℤ) + 1)
      (coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ)) := by
  let _ : IsAddTorsionFree (Manifold.SmoothFormAlgebra I M) := smoothForm_isAddTorsionFree
  rw [smoothFormSuperBracket_def]
  refine cdga_isCoboundaryOp_of_even_pos (Manifold.SmoothFormAlgebra.isCommDGAlgebra I M)
    (even_natCast_int hp) (Manifold.SmoothFormAlgebra.of_mem_intGrading p φ) ?_
  rw [Manifold.SmoothFormAlgebra.of_mul_of, Manifold.SmoothFormAlgebra.extDeriv_of, hφφ, map_zero]

/-- Smooth differential form coboundary theorem (negative grading): any even `p`-form `φ` with
`d(φ ∧ φ) = 0` defines a degree `-(p + 1)` coboundary operator on
`i ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1)`. -/
theorem smoothForm_isCoboundaryOp_neg {p : ℕ} (hp : Even p) (φ : SmoothForm I M ℝ p)
    (hφφ : mextDerivₗ I (F := ℝ) (p + p) (SmoothForm.wedge φ φ) = 0) :
    IsCoboundaryOp (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1))
      (-((p : ℤ) + 1))
      (coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ)) :=
  isCoboundaryOp_cdga_neg_iff_pos.mpr (smoothForm_isCoboundaryOp_pos hp φ hφφ)

/-- For any closed `p`-form `φ ∈ TauCeti.closedForms I M p`, `d(φ ∧ φ) = 0`. -/
theorem smoothForm_wedge_self_closed_of_closed_even {p : ℕ} {φ : SmoothForm I M ℝ p}
    (hφ : φ ∈ TauCeti.closedForms I M p) :
    mextDerivₗ I (F := ℝ) (p + p) (SmoothForm.wedge φ φ) = 0 := by
  have hd : mextDerivₗ I (F := ℝ) p φ = 0 :=
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ
  rw [SmoothForm.mextDerivₗ_wedge φ φ, hd]
  have h0l : SmoothForm.wedge (0 : SmoothForm I M ℝ (p + 1)) φ = 0 :=
    LinearMap.map_zero₂ SmoothForm.wedge φ
  have h0r : SmoothForm.wedge φ (0 : SmoothForm I M ℝ (p + 1)) = 0 :=
    map_zero (SmoothForm.wedge φ)
  rw [h0l, h0r, map_zero, map_zero, smul_zero, add_zero]

/-- For a closed even `p`-form `φ ∈ TauCeti.closedForms I M p`, `d_φ = e_φ ∘ d`. -/
theorem smoothForm_coboundaryOp_of_closed_even {p : ℕ} (hp : Even p) {φ : SmoothForm I M ℝ p}
    (hφ : φ ∈ TauCeti.closedForms I M p) :
    coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ) =
      LinearMap.mulLeft ℝ (DirectSum.of (SmoothForm I M ℝ) p φ) ∘ₗ
        Manifold.SmoothFormAlgebra.extDeriv I M := by
  have hd : mextDerivₗ I (F := ℝ) p φ = 0 :=
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ
  rw [smoothFormSuperBracket_def]
  refine (cdga_coboundaryOp_of_closed_even (Manifold.SmoothFormAlgebra.isCommDGAlgebra I M)
    (even_natCast_int hp) (Manifold.SmoothFormAlgebra.of_mem_intGrading p φ) ?_).2.2
  rw [Manifold.SmoothFormAlgebra.extDeriv_of, hd, map_zero]

/-- Every closed even `p`-form `φ ∈ TauCeti.closedForms I M p` defines a degree `p + 1` coboundary
operator on `i ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)`. -/
theorem smoothForm_isCoboundaryOp_of_closed_even_pos {p : ℕ} (hp : Even p)
    {φ : SmoothForm I M ℝ p} (hφ : φ ∈ TauCeti.closedForms I M p) :
    IsCoboundaryOp (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) ((p : ℤ) + 1)
      (coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ)) :=
  smoothForm_isCoboundaryOp_pos hp φ (smoothForm_wedge_self_closed_of_closed_even hφ)

/-- Every closed even `p`-form `φ ∈ TauCeti.closedForms I M p` defines a degree `-(p + 1)`
coboundary operator on `i ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1)`. -/
theorem smoothForm_isCoboundaryOp_of_closed_even_neg {p : ℕ} (hp : Even p)
    {φ : SmoothForm I M ℝ p} (hφ : φ ∈ TauCeti.closedForms I M p) :
    IsCoboundaryOp (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1))
      (-((p : ℤ) + 1))
      (coboundaryOp (smoothFormSuperBracket I M) (DirectSum.of (SmoothForm I M ℝ) p φ)) :=
  isCoboundaryOp_cdga_neg_iff_pos.mpr (smoothForm_isCoboundaryOp_of_closed_even_pos hp hφ)

/-- The unit `1 : Manifold.SmoothFormAlgebra I M` is the embedded constant `0`-form
`Manifold.SmoothFormAlgebra.constSmoothForm I M 1`. -/
theorem smoothForm_one_eq_of_constSmoothForm :
    (1 : Manifold.SmoothFormAlgebra I M) =
      DirectSum.of (SmoothForm I M ℝ) 0 (Manifold.SmoothFormAlgebra.constSmoothForm I M 1) := by
  rw [DirectSum.one_def, Manifold.SmoothFormAlgebra.gOne_one]

/-- On the constant `0`-form `1`, `coboundaryOp (smoothFormSuperBracket I M) 1` equals
`Manifold.SmoothFormAlgebra.extDeriv I M`. -/
theorem smoothForm_coboundaryOp_one :
    coboundaryOp (smoothFormSuperBracket I M) (1 : Manifold.SmoothFormAlgebra I M) =
      Manifold.SmoothFormAlgebra.extDeriv I M := by
  ext U
  simp [coboundaryOp_apply, smoothFormSuperBracket_def]

@[simp, grind =]
theorem smoothFormSuperBracket_one_left (U : Manifold.SmoothFormAlgebra I M) :
    smoothFormSuperBracket I M 1 U = Manifold.SmoothFormAlgebra.extDeriv I M U := by
  simp [smoothFormSuperBracket_def]

/-- Pointwise action of `coboundaryOp (smoothFormSuperBracket I M) 1` as `extDeriv I M`. -/
theorem smoothForm_coboundaryOp_one_apply (U : Manifold.SmoothFormAlgebra I M) :
    coboundaryOp (smoothFormSuperBracket I M) (1 : Manifold.SmoothFormAlgebra I M) U =
      Manifold.SmoothFormAlgebra.extDeriv I M U := by
  simp

variable (I M) in
/-- For the constant `0`-form `1 : Manifold.SmoothFormAlgebra I M`, `d_1` is a degree `1`
coboundary operator on the positive grading `i ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)`.
-/
theorem smoothForm_isCoboundaryOp_one_pos :
    IsCoboundaryOp (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) 1
      (coboundaryOp (smoothFormSuperBracket I M) 1) := by
  rw [smoothForm_one_eq_of_constSmoothForm]
  simpa using smoothForm_isCoboundaryOp_of_closed_even_pos Even.zero
    (Manifold.SmoothFormAlgebra.constSmoothForm_mem_closedForms 1)

variable (I M) in
/-- For the constant `0`-form `1 : Manifold.SmoothFormAlgebra I M`, `d_1` is a degree `-1`
coboundary operator on the negative grading
`i ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1)`. -/
theorem smoothForm_isCoboundaryOp_one_neg :
    IsCoboundaryOp (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1)) (-1)
      (coboundaryOp (smoothFormSuperBracket I M) 1) :=
  isCoboundaryOp_cdga_neg_iff_pos.mpr (smoothForm_isCoboundaryOp_one_pos I M)

private noncomputable def smoothFormSummandEquiv (k : ℕ) :
    (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) ((k : ℤ) + 1) ≃ₗ[ℝ]
      SmoothForm I M ℝ k where
  toFun x := x.1 k
  invFun φ := ⟨DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) k φ, by
    dsimp
    rw [add_sub_cancel_right]
    exact Manifold.SmoothFormAlgebra.lof_mem_intGrading k φ⟩
  left_inv x := Subtype.ext <| by
    have hm : (x : Manifold.SmoothFormAlgebra I M) ∈
        Manifold.SmoothFormAlgebra.intGrading I M ((k : ℤ) + 1 - 1) := x.2
    rw [add_sub_cancel_right, Manifold.SmoothFormAlgebra.intGrading_natCast,
      DirectSum.mem_summand] at hm
    obtain ⟨φ, hφ⟩ := hm
    have hx : (x : Manifold.SmoothFormAlgebra I M) = DirectSum.of (SmoothForm I M ℝ) k φ :=
      hφ.symm
    have hxk : (x : Manifold.SmoothFormAlgebra I M) k = φ := by
      rw [hx]
      simp
    dsimp only
    rw [hxk, hx, DirectSum.lof_eq_of]
  right_inv φ := by simp
  map_add' x y := rfl
  map_smul' r x := rfl

private noncomputable def smoothFormOneCocycleEquivClosed (k : ℕ) :
    LinearMap.ker
        (gradedPieceHom (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) 1
          (coboundaryOp (smoothFormSuperBracket I M) 1)
          (smoothForm_isCoboundaryOp_one_pos I M).map_mem ((k : ℤ) + 1)) ≃ₗ[ℝ]
      TauCeti.closedForms I M k where
  toFun z := ⟨smoothFormSummandEquiv k z.1, by
    have hz : coboundaryOp (smoothFormSuperBracket I M) 1
        (z.1 : Manifold.SmoothFormAlgebra I M) = 0 := by
      have hz' := z.2
      rwa [mem_ker_gradedPieceHom_iff] at hz'
    rw [smoothForm_coboundaryOp_one_apply] at hz
    have hx : (z.1 : Manifold.SmoothFormAlgebra I M) =
        DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) k (z.1.1 k) :=
      congrArg Subtype.val ((smoothFormSummandEquiv (I := I) (M := M) k).left_inv z.1).symm
    rw [hx, Manifold.SmoothFormAlgebra.extDeriv_lof] at hz
    rw [TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero]
    change mextDerivₗ I (F := ℝ) k (z.1.1 k) = 0
    have heval := congrArg (fun w : Manifold.SmoothFormAlgebra I M ↦ w (k + 1)) hz
    simpa using heval⟩
  invFun φ := ⟨(smoothFormSummandEquiv k).symm φ.1, by
    rw [mem_ker_gradedPieceHom_iff]
    change coboundaryOp (smoothFormSuperBracket I M) 1
      (DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) k φ.1) = 0
    rw [smoothForm_coboundaryOp_one_apply, Manifold.SmoothFormAlgebra.extDeriv_lof,
      (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ.1).mp φ.2, map_zero]⟩
  left_inv z := Subtype.ext ((smoothFormSummandEquiv k).left_inv z.1)
  right_inv φ := Subtype.ext ((smoothFormSummandEquiv k).right_inv φ.1)
  map_add' z₁ z₂ := Subtype.ext ((smoothFormSummandEquiv k).map_add z₁.1 z₂.1)
  map_smul' r z := Subtype.ext ((smoothFormSummandEquiv k).map_smul r z.1)

/-- Local additive group shortcut instance for `Manifold.SmoothFormAlgebra.intGrading I M j`. -/
noncomputable local instance instAddCommGroupSmoothFormIntGrading (j : ℤ) :
    AddCommGroup ↥(Manifold.SmoothFormAlgebra.intGrading I M j) :=
  Submodule.addCommGroup (Manifold.SmoothFormAlgebra.intGrading I M j)

/-- Local `ℝ`-module shortcut instance for `Manifold.SmoothFormAlgebra.intGrading I M j`. -/
noncomputable local instance instModuleSmoothFormIntGrading (j : ℤ) :
    Module ℝ ↥(Manifold.SmoothFormAlgebra.intGrading I M j) :=
  Submodule.module (Manifold.SmoothFormAlgebra.intGrading I M j)

variable (I M) in
/-- **Canonical linear isomorphism with de Rham cohomology (positive grading)**: for the constant
`0`-form `1 : Manifold.SmoothFormAlgebra I M`, the Poisson-like cohomology in superalgebra grade
`(k : ℤ) + 1` (`k`-forms) is canonically `ℝ`-linearly isomorphic to `TauCeti.deRhamCohomology I M k`
for every `k : ℕ`. -/
noncomputable def smoothFormOneCohomologyEquivDeRham (k : ℕ) :
    GeneralizedPoissonCohomology
        (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1)) 1
        (coboundaryOp (smoothFormSuperBracket I M) 1)
        (smoothForm_isCoboundaryOp_one_pos I M) ((k : ℤ) + 1) ≃ₗ[ℝ]
      TauCeti.deRhamCohomology I M k :=
  (Submodule.Quotient.equiv _ (LinearMap.ker (TauCeti.deRhamCohomology.mk I (M := M) k))
    (smoothFormOneCocycleEquivClosed (I := I) (M := M) k) (by
      ext φ
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        TauCeti.deRhamCohomology.ker_mk]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_gradedCoboundaryImage_iff] at hz
        obtain ⟨x, hx, hxz⟩ := hz
        rw [smoothForm_coboundaryOp_one_apply] at hxz
        cases k with
        | zero =>
          have hx0 : x = 0 := by
            have hm : x ∈ Manifold.SmoothFormAlgebra.intGrading I M (-1) := by simpa using hx
            rwa [Manifold.SmoothFormAlgebra.intGrading_of_neg (by omega), Submodule.mem_bot] at hm
          subst hx0
          rw [map_zero] at hxz
          have hz0 : z.1.1 = 0 := hxz.symm
          change z.1.1 0 ∈ TauCeti.exactForms I M 0
          rw [hz0, DirectSum.zero_apply, TauCeti.exactForms_zero, Submodule.mem_bot]
        | succ m =>
          have hm : x ∈ DirectSum.summand ℝ (SmoothForm I M ℝ) m := by
            have hm' : x ∈ Manifold.SmoothFormAlgebra.intGrading I M (m : ℤ) := by
              simpa [show ((m + 1 : ℕ) : ℤ) + 1 - 1 - 1 = (m : ℤ) by omega] using hx
            rwa [Manifold.SmoothFormAlgebra.intGrading_natCast] at hm'
          rw [DirectSum.mem_summand] at hm
          obtain ⟨ψ, rfl⟩ := hm
          rw [Manifold.SmoothFormAlgebra.extDeriv_of] at hxz
          change z.1.1 (m + 1) ∈ TauCeti.exactForms I M (m + 1)
          rw [TauCeti.exactForms_succ, LinearMap.mem_range]
          refine ⟨ψ, ?_⟩
          have heval := congrArg (fun w : Manifold.SmoothFormAlgebra I M ↦ w (m + 1)) hxz
          simpa using heval
      · intro hex
        cases k with
        | zero =>
          rw [TauCeti.exactForms_zero, Submodule.mem_bot] at hex
          refine ⟨0, zero_mem _, Subtype.ext ?_⟩
          exact hex.symm
        | succ m =>
          rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hex
          obtain ⟨ψ, hψ⟩ := hex
          let x := DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) m ψ
          have hx_mem : x ∈ (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (i - 1))
              (((m + 1 : ℕ) : ℤ) + 1 - 1) := by
            change x ∈ Manifold.SmoothFormAlgebra.intGrading I M (((m + 1 : ℕ) : ℤ) + 1 - 1 - 1)
            rw [show ((m + 1 : ℕ) : ℤ) + 1 - 1 - 1 = (m : ℤ) by omega]
            exact Manifold.SmoothFormAlgebra.lof_mem_intGrading m ψ
          refine ⟨(smoothFormOneCocycleEquivClosed (I := I) (M := M) (m + 1)).symm φ, ?_,
            (smoothFormOneCocycleEquivClosed (m + 1)).apply_symm_apply φ⟩
          rw [mem_gradedCoboundaryImage_iff]
          refine ⟨x, hx_mem, ?_⟩
          rw [smoothForm_coboundaryOp_one_apply]
          change Manifold.SmoothFormAlgebra.extDeriv I M x =
            DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) (m + 1) φ.1
          rw [Manifold.SmoothFormAlgebra.extDeriv_lof, hψ])).trans
    ((TauCeti.deRhamCohomology.mk I (M := M) k).quotKerEquivOfSurjective
      (TauCeti.deRhamCohomology.mk_surjective I (M := M) k))

/-- On a closed `k`-form `φ`, `smoothFormOneCohomologyEquivDeRham I M k` sends the Poisson-like
cohomology class of `DirectSum.of _ k φ` to `TauCeti.deRhamCohomology.mk I k ⟨φ, hφ⟩`. -/
@[simp]
theorem smoothFormOneCohomologyEquivDeRham_mk (k : ℕ) (φ : SmoothForm I M ℝ k)
    (hφ : φ ∈ TauCeti.closedForms I M k) :
    smoothFormOneCohomologyEquivDeRham I M k
        (GeneralizedPoissonCohomology.mk (hΦ := smoothForm_isCoboundaryOp_one_pos I M)
          ⟨⟨DirectSum.of (SmoothForm I M ℝ) k φ, by
              change DirectSum.of (SmoothForm I M ℝ) k φ ∈
                Manifold.SmoothFormAlgebra.intGrading I M ((k : ℤ) + 1 - 1)
              rw [add_sub_cancel_right]
              exact Manifold.SmoothFormAlgebra.of_mem_intGrading k φ⟩, by
            rw [mem_ker_gradedPieceHom_iff, smoothForm_coboundaryOp_one_apply,
              Manifold.SmoothFormAlgebra.extDeriv_of,
              (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ, map_zero]⟩) =
      TauCeti.deRhamCohomology.mk I k ⟨φ, hφ⟩ := by
  simp only [smoothFormOneCohomologyEquivDeRham, GeneralizedPoissonCohomology.mk_def,
    LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.Quotient.equiv_apply]
  refine congrArg (TauCeti.deRhamCohomology.mk I (M := M) k) (Subtype.ext ?_)
  exact DirectSum.of_eq_same k φ

variable (I M) in
/-- **Canonical linear isomorphism with de Rham cohomology (negative grading)**: for the constant
`0`-form `1 : Manifold.SmoothFormAlgebra I M`, the Poisson-like cohomology in negative grade
`-((k : ℤ) + 1)` is canonically `ℝ`-linearly isomorphic to `TauCeti.deRhamCohomology I M k`. -/
noncomputable def smoothFormOneCohomologyNegEquivDeRham (k : ℕ) :
    GeneralizedPoissonCohomology
        (fun i : ℤ ↦ Manifold.SmoothFormAlgebra.intGrading I M (-i - 1)) (-1)
        (coboundaryOp (smoothFormSuperBracket I M) 1)
        (smoothForm_isCoboundaryOp_one_neg I M) (-((k : ℤ) + 1)) ≃ₗ[ℝ]
      TauCeti.deRhamCohomology I M k :=
  (cdgaGradingCohomologyEquiv (smoothForm_isCoboundaryOp_one_neg I M)
    (smoothForm_isCoboundaryOp_one_pos I M) ((k : ℤ) + 1)).trans
    (smoothFormOneCohomologyEquivDeRham I M k)

end SmoothFormCohomology

/-! ### 3. Dual Lie exterior superalgebra and automatic `2`-form integrability in dimension `≤ 4` -/

section DualLieSuperalgebra

variable {R 𝔪 ι : Type*} [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪] [Fintype ι] [LinearOrder ι]

/-- Koszul Lie superalgebra bracket `[α, β] = (-1)^a • d (α ∧ β)` on the exterior algebra
`ExteriorAlgebra R (Module.Dual R 𝔪)` of the dual of a finite-rank Lie `R`-algebra `𝔪`, built from
the Chevalley–Eilenberg differential `ChevalleyEilenberg.diff b`. -/
noncomputable def dualLieSuperBracket (b : Module.Basis ι R 𝔪) :
    ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R]
      ExteriorAlgebra R (Module.Dual R 𝔪) →ₗ[R] ExteriorAlgebra R (Module.Dual R 𝔪) :=
  cdgaSuperBracket (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪))
    (ChevalleyEilenberg.diff b)

/-- Definitional formula for `dualLieSuperBracket b`. -/
theorem dualLieSuperBracket_def (b : Module.Basis ι R 𝔪) :
    dualLieSuperBracket b =
      cdgaSuperBracket (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪))
        (ChevalleyEilenberg.diff b) := by rfl

/-- Basis-independence of `dualLieSuperBracket`. -/
theorem dualLieSuperBracket_eq {ι₂ : Type*} [Fintype ι₂] [LinearOrder ι₂]
    (b₁ : Module.Basis ι R 𝔪) (b₂ : Module.Basis ι₂ R 𝔪) :
    dualLieSuperBracket b₁ = dualLieSuperBracket b₂ := by
  rw [dualLieSuperBracket_def, dualLieSuperBracket_def, ChevalleyEilenberg.diff_eq b₁ b₂]

/-- Homogeneous evaluation `[α, β] = (-1)^a • diff b (α * β)` for `α ∈ ⋀[R]^a (Module.Dual R 𝔪)`.
-/
theorem dualLieSuperBracket_of_mem_left (b : Module.Basis ι R 𝔪) {a : ℕ}
    {α : ExteriorAlgebra R (Module.Dual R 𝔪)} (hα : α ∈ ⋀[R]^a (Module.Dual R 𝔪))
    (β : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    dualLieSuperBracket b α β = (a : ℤ).negOnePow • ChevalleyEilenberg.diff b (α * β) := by
  have hmem : α ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (a : ℤ) := by
    rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]
  exact cdgaSuperBracket_of_mem_left hmem β

/-- Even-degree evaluation `[α, β] = diff b (α * β)` for `α ∈ ⋀[R]^a (Module.Dual R 𝔪)` with
`Even a`. -/
theorem dualLieSuperBracket_of_even_left (b : Module.Basis ι R 𝔪) {a : ℕ} (ha : Even a)
    {α : ExteriorAlgebra R (Module.Dual R 𝔪)} (hα : α ∈ ⋀[R]^a (Module.Dual R 𝔪))
    (β : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    dualLieSuperBracket b α β = ChevalleyEilenberg.diff b (α * β) := by
  have hza : Even (a : ℤ) := by obtain ⟨k, rfl⟩ := ha; exact ⟨k, by omega⟩
  rw [dualLieSuperBracket_of_mem_left b hα β, Int.negOnePow_even _ hza, one_smul]

/-- Odd-degree evaluation `[α, β] = -diff b (α * β)` for `α ∈ ⋀[R]^a (Module.Dual R 𝔪)` with
`Odd a`. -/
theorem dualLieSuperBracket_of_odd_left (b : Module.Basis ι R 𝔪) {a : ℕ} (ha : Odd a)
    {α : ExteriorAlgebra R (Module.Dual R 𝔪)} (hα : α ∈ ⋀[R]^a (Module.Dual R 𝔪))
    (β : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    dualLieSuperBracket b α β = -ChevalleyEilenberg.diff b (α * β) := by
  have hza : Odd (a : ℤ) := by obtain ⟨k, rfl⟩ := ha; exact ⟨k, by omega⟩
  rw [dualLieSuperBracket_of_mem_left b hα β, Int.negOnePow_odd _ hza, Units.neg_smul, one_smul]

/-- `ExteriorAlgebra R (Module.Dual R 𝔪)` with `dualLieSuperBracket b` is a degree-`0` `ℤ`-graded
Lie superalgebra under the negative grading `-(j + 1)` (`i ↦ integerGrading (-i - 1)`). -/
theorem isGradedLieAlgebra_dualLie_neg (b : Module.Basis ι R 𝔪) :
    TauCeti.IsGradedLieAlgebra
      (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (-i - 1)) 0
      (dualLieSuperBracket b) :=
  isGradedLieAlgebra_cdga_neg (ChevalleyEilenberg.isCommDGAlgebra b)

/-- `ExteriorAlgebra R (Module.Dual R 𝔪)` with `dualLieSuperBracket b` is a degree-`0` `ℤ`-graded
Lie superalgebra under the positive grading `j + 1` (`i ↦ integerGrading (i - 1)`). -/
theorem isGradedLieAlgebra_dualLie_pos (b : Module.Basis ι R 𝔪) :
    TauCeti.IsGradedLieAlgebra
      (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1)) 0
      (dualLieSuperBracket b) :=
  isGradedLieAlgebra_cdga_pos (ChevalleyEilenberg.isCommDGAlgebra b)

/-- Every odd-degree exterior form `φ ∈ ⋀[R]^p (Module.Dual R 𝔪)` (`Odd p`) in a torsion-free dual
exterior algebra automatically satisfies `dualLieSuperBracket b φ φ = 0`. -/
theorem dualLieSuperBracket_self_eq_zero_of_odd
    [IsAddTorsionFree (ExteriorAlgebra R (Module.Dual R 𝔪))] (b : Module.Basis ι R 𝔪)
    {p : ℕ} (hp : Odd p) {φ : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hφ : φ ∈ ⋀[R]^p (Module.Dual R 𝔪)) :
    dualLieSuperBracket b φ φ = 0 := by
  have hmem : φ ∈ (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1))
      ((p : ℤ) + 1) := by
    dsimp
    rwa [add_sub_cancel_right, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  have heven : Even ((p : ℤ) + 1) := by obtain ⟨k, rfl⟩ := hp; exact ⟨k + 1, by push_cast; ring⟩
  exact bracket_self_eq_zero_of_even (isGradedLieAlgebra_dualLie_pos b) heven hmem

/-- For an odd-degree form `φ ∈ ⋀[R]^p (Module.Dual R 𝔪)` (`Odd p`), the coboundary operator acts
by `d_φ(U) = -diff b (φ * U)`. -/
theorem dualLie_coboundaryOp_of_odd (b : Module.Basis ι R 𝔪) {p : ℕ} (hp : Odd p)
    {φ : ExteriorAlgebra R (Module.Dual R 𝔪)} (hφ : φ ∈ ⋀[R]^p (Module.Dual R 𝔪))
    (U : ExteriorAlgebra R (Module.Dual R 𝔪)) :
    coboundaryOp (dualLieSuperBracket b) φ U = -ChevalleyEilenberg.diff b (φ * U) := by
  rw [coboundaryOp_apply, dualLieSuperBracket_of_odd_left b hp hφ U]

/-- Above the rank `Fintype.card ι` of `𝔪`, every exterior power `⋀[R]^k (Module.Dual R 𝔪)`
(`Fintype.card ι < k`) vanishes. -/
theorem exteriorPower_dual_eq_bot_of_card_lt (b : Module.Basis ι R 𝔪) {k : ℕ}
    (hk : Fintype.card ι < k) :
    ⋀[R]^k (Module.Dual R 𝔪) = ⊥ := by
  rw [eq_bot_iff]
  intro Ω hΩ
  rw [Submodule.mem_bot]
  refine ExteriorAlgebra.exteriorPairing_left_nondegenerate b ?_
  have hlin : ExteriorAlgebra.exteriorPairing R 𝔪 Ω = 0 :=
    b.ExteriorAlgebra.ext fun s ↦ by
      have hs : s.card ≠ k := ne_of_lt (lt_of_le_of_lt (Finset.card_le_univ s) hk)
      exact ExteriorAlgebra.exteriorPairing_of_mem_exteriorPower_ne b hΩ hs
  exact fun U ↦ LinearMap.congr_fun hlin U

/-- **Automatic `2`-form integrability in dimension `≤ 4`**: when `𝔪` has a basis `b` of
cardinality `Fintype.card ι ≤ 4`, every `2`-form `φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)` satisfies
`ChevalleyEilenberg.diff b (φ * φ) = 0` and `dualLieSuperBracket b φ φ = 0` (since `[φ, φ]` lies
in `⋀[R]^5 (Module.Dual R 𝔪) = ⊥`). -/
theorem dualLieSuperBracket_self_eq_zero_of_twoForm_card_le_four (b : Module.Basis ι R 𝔪)
    (hcard : Fintype.card ι ≤ 4) {φ : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hφ : φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)) :
    ChevalleyEilenberg.diff b (φ * φ) = 0 ∧ dualLieSuperBracket b φ φ = 0 := by
  have hmem4 : φ * φ ∈ ⋀[R]^(2 + 2) (Module.Dual R 𝔪) := SetLike.mul_mem_graded hφ hφ
  have hmem5 : ChevalleyEilenberg.diff b (φ * φ) ∈ ⋀[R]^5 (Module.Dual R 𝔪) :=
    ChevalleyEilenberg.diff_mem_exteriorPower b hmem4
  rw [exteriorPower_dual_eq_bot_of_card_lt b (by omega), Submodule.mem_bot] at hmem5
  refine ⟨hmem5, ?_⟩
  rw [dualLieSuperBracket_of_even_left b even_two hφ φ, hmem5]

/-- When `Fintype.card ι ≤ 4` and `ExteriorAlgebra R (Module.Dual R 𝔪)` is torsion-free, every
`2`-form `φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)` defines a degree `3` coboundary operator on the positive
grading `i ↦ integerGrading (i - 1)`. -/
theorem dualLie_isCoboundaryOp_twoForm_pos_of_card_le_four
    [IsAddTorsionFree (ExteriorAlgebra R (Module.Dual R 𝔪))] (b : Module.Basis ι R 𝔪)
    (hcard : Fintype.card ι ≤ 4) {φ : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hφ : φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)) :
    IsCoboundaryOp
      (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1)) 3
      (coboundaryOp (dualLieSuperBracket b) φ) := by
  have hmem : φ ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) ((2 : ℕ) : ℤ) := by
    rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]
  rw [dualLieSuperBracket_def]
  exact cdga_isCoboundaryOp_of_even_pos (ChevalleyEilenberg.isCommDGAlgebra b)
    (by decide : Even (2 : ℤ)) hmem
    (dualLieSuperBracket_self_eq_zero_of_twoForm_card_le_four b hcard hφ).1

/-- When `Fintype.card ι ≤ 4` and `ExteriorAlgebra R (Module.Dual R 𝔪)` is torsion-free, every
`2`-form `φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)` defines a degree `-3` coboundary operator on the negative
grading `i ↦ integerGrading (-i - 1)`. -/
theorem dualLie_isCoboundaryOp_twoForm_neg_of_card_le_four
    [IsAddTorsionFree (ExteriorAlgebra R (Module.Dual R 𝔪))] (b : Module.Basis ι R 𝔪)
    (hcard : Fintype.card ι ≤ 4) {φ : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hφ : φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)) :
    IsCoboundaryOp
      (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (-i - 1)) (-3)
      (coboundaryOp (dualLieSuperBracket b) φ) :=
  isCoboundaryOp_cdga_neg_iff_pos.mpr
    (dualLie_isCoboundaryOp_twoForm_pos_of_card_le_four b hcard hφ)

/-- **Four-dimensional Lie algebra `2`-form coboundary corollary**: on the dual exterior algebra of
any `4`-dimensional Lie `R`-algebra (`Fintype.card ι = 4`), every `2`-form satisfies `[φ, φ] = 0`
and defines generalized Poisson-like coboundary operators and cohomologies. -/
theorem dualLie_isCoboundaryOp_twoForm_pos_of_card_eq_four
    [IsAddTorsionFree (ExteriorAlgebra R (Module.Dual R 𝔪))] (b : Module.Basis ι R 𝔪)
    (hcard : Fintype.card ι = 4) {φ : ExteriorAlgebra R (Module.Dual R 𝔪)}
    (hφ : φ ∈ ⋀[R]^2 (Module.Dual R 𝔪)) :
    dualLieSuperBracket b φ φ = 0 ∧
      IsCoboundaryOp
        (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R 𝔪) (i - 1)) 3
        (coboundaryOp (dualLieSuperBracket b) φ) :=
  ⟨(dualLieSuperBracket_self_eq_zero_of_twoForm_card_le_four b (by omega) hφ).2,
    dualLie_isCoboundaryOp_twoForm_pos_of_card_le_four b (by omega) hφ⟩

end DualLieSuperalgebra

end Papers.arxiv_2306_17409
