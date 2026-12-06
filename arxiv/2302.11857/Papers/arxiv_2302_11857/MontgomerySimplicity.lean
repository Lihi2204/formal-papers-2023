module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.MontgomeryStep3

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Montgomery's Simplicity Theorem for Graded-Simple Associative Superalgebras

Formalization of Section 3.1, Theorem 3.1.1 (`\label{ThM}`, `[Mon, Th. 3.8]`, with condition
`\label{Cond}`) of Dimitry Leites and Irina Shchepochkina, *"Supertraces on queerified algebras"*
(`arXiv:2302.11857v1`), proved in full generality for noncommutative `ZMod 2`-graded simple
associative algebras `(A, 𝒜)` with `(2 : A) ≠ 0` (covering every characteristic `≠ 2`, including
characteristic `3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11857.derivedDecomposition`,
  `Papers.arxiv_2302_11857.derivedLieSuperalgebra`,
  `Papers.arxiv_2302_11857.slIdeal`,
  `Papers.arxiv_2302_11857.slGrading`,
  `Papers.arxiv_2302_11857.slDecomposition`,
  `Papers.arxiv_2302_11857.slLieSuperalgebra`:
  the derived Lie superalgebra `(A^S)^{(1)}` and the quotient Lie superalgebra
  `SL(A) := (A^S)^{(1)} ⧸ ((A^S)^{(1)} ∩ Z)`.
- `Papers.arxiv_2302_11857.centerSubmodule_eq_top_of_forall_comm`:
  exactness of the noncommutativity hypothesis `∃ x y, x * y ≠ y * x`.
- `Papers.arxiv_2302_11857.isSimpleLieSuperalgebra_sl`:
  Montgomery's Theorem 3.1.1 (`\label{ThM}`, `[Mon, Th. 3.8]`): `SL(A)` is a simple Lie
  superalgebra in every characteristic `≠ 2`.
- `Papers.arxiv_2302_11857.isSimpleLieSuperalgebra_derived_of_inf_eq_bot`:
  when `[A, A]_s ∩ Z = ⊥`, the derived Lie superalgebra `(A^S)^{(1)}` itself is simple.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.1, Theorem 3.1.1 (`\label{ThM}`, lines 261–268; `\label{Cond}`, line 265).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open scoped DirectSum
open Superalgebra LieSuperalgebra

section MontgomeryTheorem

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

/-- Canonical internal `ZMod 2`-direct-sum decomposition on `(A^S)^{(1)} = derivedSubmodule 𝒜`.
-/
@[expose, instance_reducible]
noncomputable def derivedDecomposition :
    DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
  decompositionSubGrading 𝒜 (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜)

/-- Canonical Lie superalgebra structure on `(A^S)^{(1)} = derivedSubmodule 𝒜`. -/
@[expose, instance_reducible]
noncomputable def derivedLieSuperalgebra :
    let _ := derivedDecomposition 𝒜
    LieSuperalgebra R (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
  LieSuperalgebra.subalgebra 𝒜 (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜)
    fun x _ y _ ↦ LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 x y

/-- The graded Lie ideal `(A^S)^{(1)} ∩ Z` inside `(A^S)^{(1)}`. -/
@[expose]
def slIdeal : Submodule R ↥(LieSuperalgebra.derivedSubmodule 𝒜) :=
  (LieSuperalgebra.centerSubmodule 𝒜).comap (LieSuperalgebra.derivedSubmodule 𝒜).subtype

/-- `(A^S)^{(1)} ∩ Z` is a graded submodule of `subGrading 𝒜 (derivedSubmodule 𝒜)`. -/
theorem isGradedSubmodule_slIdeal :
    let _ := derivedDecomposition 𝒜
    IsGradedSubmodule (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) (slIdeal 𝒜) := by
  let instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  change IsGradedSubmodule (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) (slIdeal 𝒜)
  intro i x hx
  change (proj (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) i x : A) ∈
    LieSuperalgebra.centerSubmodule 𝒜
  rw [coe_proj_subGrading]
  exact LieSuperalgebra.isGradedSubmodule_centerSubmodule 𝒜 i (x : A) hx

/-- `(A^S)^{(1)} ∩ Z` is a graded Lie ideal of `subGrading 𝒜 (derivedSubmodule 𝒜)`. -/
theorem isGradedLieIdeal_slIdeal :
    let _ := derivedDecomposition 𝒜
    let _ := derivedLieSuperalgebra 𝒜
    IsGradedLieIdeal (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) (slIdeal 𝒜) := by
  let instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  let instL : LieSuperalgebra R (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedLieSuperalgebra 𝒜
  change IsGradedLieIdeal (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) (slIdeal 𝒜)
  refine ⟨isGradedSubmodule_slIdeal 𝒜, fun x u hu ↦ ?_⟩
  change LieSuperalgebra.bracket 𝒜 (x : A) (u : A) ∈ LieSuperalgebra.centerSubmodule 𝒜
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j →
      LieSuperalgebra.bracket 𝒜 b a = 0 → LieSuperalgebra.bracket 𝒜 a b = 0 :=
    fun ha hb hba ↦ (LieSuperalgebra.bracket_eq_zero_comm_of_mem 𝒜 ha hb).mpr hba
  have h00 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 0 (u : A)) (proj 𝒜 0 (x : A)) = 0 :=
    (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule 𝒜 0 _ hu) _
  have h10 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 (u : A)) (proj 𝒜 0 (x : A)) = 0 :=
    (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule 𝒜 1 _ hu) _
  have h01 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 0 (u : A)) (proj 𝒜 1 (x : A)) = 0 :=
    (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule 𝒜 0 _ hu) _
  have h11 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 (u : A)) (proj 𝒜 1 (x : A)) = 0 :=
    (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule 𝒜 1 _ hu) _
  rw [← proj_zero_add_proj_one 𝒜 (x : A), ← proj_zero_add_proj_one 𝒜 (u : A)]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem 𝒜 0 (x : A)) (proj_mem 𝒜 0 (u : A)) h00,
    hhom (proj_mem 𝒜 1 (x : A)) (proj_mem 𝒜 0 (u : A)) h01,
    hhom (proj_mem 𝒜 0 (x : A)) (proj_mem 𝒜 1 (u : A)) h10,
    hhom (proj_mem 𝒜 1 (x : A)) (proj_mem 𝒜 1 (u : A)) h11]
  simp only [add_zero]
  exact Submodule.zero_mem _

/-- The `ZMod 2`-grading on `SL(A) := (A^S)^{(1)} ⧸ ((A^S)^{(1)} ∩ Z)`. -/
@[expose]
def slGrading : ZMod 2 →
    Submodule R (↥(LieSuperalgebra.derivedSubmodule 𝒜) ⧸ slIdeal 𝒜) :=
  quotGrading (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) (slIdeal 𝒜)

/-- Internal `ZMod 2`-direct-sum decomposition of `SL(A)`. -/
@[expose, instance_reducible]
noncomputable def slDecomposition : DirectSum.Decomposition (slGrading 𝒜) :=
  let _instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  quotDecomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜))
    (isGradedSubmodule_slIdeal 𝒜)

/-- Canonical Lie superalgebra structure on `SL(A) := (A^S)^{(1)} ⧸ ((A^S)^{(1)} ∩ Z)`. -/
@[expose, instance_reducible]
noncomputable def slLieSuperalgebra :
    let _ := slDecomposition 𝒜
    LieSuperalgebra R (slGrading 𝒜) :=
  let _instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  let _instL : LieSuperalgebra R (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedLieSuperalgebra 𝒜
  quotLieSuperalgebra (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜))
    (isGradedLieIdeal_slIdeal 𝒜)

/-- Quotient-map compatibility of the bracket on `SL(A)`. -/
theorem slLieSuperalgebra_bracket_mkQ
    (x y : ↥(LieSuperalgebra.derivedSubmodule 𝒜)) :
    let _ := slDecomposition 𝒜
    (slLieSuperalgebra 𝒜).bracket ((slIdeal 𝒜).mkQ x) ((slIdeal 𝒜).mkQ y) =
      (slIdeal 𝒜).mkQ ⟨LieSuperalgebra.bracket 𝒜 (x : A) (y : A),
        LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 (x : A) (y : A)⟩ := by
  let _instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  let instL : LieSuperalgebra R (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedLieSuperalgebra 𝒜
  change (quotLieSuperalgebra (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜))
      (isGradedLieIdeal_slIdeal 𝒜)).bracket ((slIdeal 𝒜).mkQ x) ((slIdeal 𝒜).mkQ y) =
    (slIdeal 𝒜).mkQ (instL.bracket x y)
  exact quotLieSuperalgebra_bracket_mkQ _ (isGradedLieIdeal_slIdeal 𝒜) x y

/-- Characterization of the noncommutativity hypothesis in Theorem 3.1.1: under `(2 : A) ≠ 0`,
graded simplicity, and `\label{Cond}`, `[A, A]_s ≤ Z` (equivalently `A = Z`) happens if and only
if `A` is a commutative field (`∀ x y : A, x * y = y * x`). -/
theorem centerSubmodule_eq_top_of_forall_comm (hsimple : IsGradedSimpleAlgebra 𝒜)
    (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    (hcomm : ∀ x y : A, x * y = y * x) :
    LieSuperalgebra.centerSubmodule 𝒜 = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  have ha0 : proj 𝒜 0 a ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
    (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mpr
      ⟨Subring.mem_center_iff.mpr fun y ↦ hcomm y _, proj_mem 𝒜 0 a⟩
  have ha1_sq : (proj 𝒜 1 a) ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
    refine (mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mpr
      ⟨Subring.mem_center_iff.mpr fun z ↦ hcomm z _, ?_⟩
    rw [pow_two]
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
      SetLike.mul_mem_graded (proj_mem 𝒜 1 a) (proj_mem 𝒜 1 a)
  have ha1_Z : proj 𝒜 1 a ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
    hcond _ (proj_mem 𝒜 1 a) ha1_sq
  have ha1 : proj 𝒜 1 a = 0 :=
    (Submodule.mem_bot R).mp
      (Superalgebra.inf_eq_bot 𝒜 ▸ ⟨centerSubmodule_le_zero 𝒜 hsimple h2 ha1_Z, proj_mem 𝒜 1 a⟩)
  rw [← proj_zero_add_proj_one 𝒜 a, ha1, add_zero]
  exact ha0

/-- When `A` is noncommutative (`∃ x y : A, x * y ≠ y * x`), `[(A^S)^{(1)}, (A^S)^{(1)}]_s ≰ Z`,
so `SL(A)` is non-abelian. -/
theorem not_derivedSubmodule_sub_le_slIdeal_of_noncomm (hsimple : IsGradedSimpleAlgebra 𝒜)
    (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    (hnc : ∃ x y : A, x * y ≠ y * x) :
    let _ := derivedDecomposition 𝒜
    let _ := derivedLieSuperalgebra 𝒜
    ¬ LieSuperalgebra.derivedSubmodule (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) ≤
      slIdeal 𝒜 := by
  dsimp only
  intro hle
  have hL₀_gr := LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜
  have hL₀_abel : ∀ w₁ ∈ LieSuperalgebra.derivedSubmodule 𝒜,
      ∀ w₂ ∈ LieSuperalgebra.derivedSubmodule 𝒜,
        LieSuperalgebra.bracket 𝒜 w₁ w₂ ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
    intro w₁ hw₁ w₂ hw₂
    have hm := hle (@LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _ _ _
      (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜))
      (derivedDecomposition 𝒜) (derivedLieSuperalgebra 𝒜) ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩)
    change (((derivedLieSuperalgebra 𝒜).bracket ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ : A) ∈
      LieSuperalgebra.centerSubmodule 𝒜) at hm
    rwa [derivedLieSuperalgebra, LieSuperalgebra.coe_subalgebra_bracket] at hm
  have hL₀_Z : LieSuperalgebra.derivedSubmodule 𝒜 ≤ LieSuperalgebra.centerSubmodule 𝒜 :=
    derived_ideal_abelian_imp_le_center 𝒜 hsimple h2 hcond hL₀_gr
      (fun l _ w _ ↦ LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 l w) hL₀_abel
  have hA_Z : ∀ a : A, a ∈ LieSuperalgebra.centerSubmodule 𝒜 := fun a ↦ by
    have ha0 : proj 𝒜 0 a ∈ LieSuperalgebra.centerSubmodule 𝒜 :=
      mem_centerSubmodule_of_mem_zero_of_forall_lie_lie_eq_zero 𝒜 hsimple h2 (proj_mem 𝒜 0 a)
        fun r ↦ by
          have hmem : LieSuperalgebra.bracket 𝒜 (proj 𝒜 0 a) r ∈
              LieSuperalgebra.centerSubmodule 𝒜 :=
            hL₀_Z (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 (proj 𝒜 0 a) r)
          have hzc := ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp hmem).1
          rw [bracket_ofGradedAlgebra_zero_left 𝒜 (proj_mem 𝒜 0 a) r] at hzc
          rw [sub_eq_zero.mpr (Subring.mem_center_iff.mp hzc (proj 𝒜 0 a))]
    have ha1 : proj 𝒜 1 a = 0 :=
      eq_zero_of_mem_one_of_forall_bracket_bracket_eq_zero 𝒜 hsimple h2 hcond (proj_mem 𝒜 1 a)
        fun r ↦ by
          have hmem : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 a) r ∈
              LieSuperalgebra.centerSubmodule 𝒜 :=
            hL₀_Z (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 (proj 𝒜 1 a) r)
          rw [LieSuperalgebra.bracket_skew_of_mem_zero_right (ℒ := 𝒜) (proj 𝒜 1 a)
              (centerSubmodule_le_zero 𝒜 hsimple h2 hmem),
            (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp hmem _, neg_zero]
    rw [← proj_zero_add_proj_one 𝒜 a, ha1, add_zero]
    exact ha0
  rcases hnc with ⟨x, y, hxy⟩
  have hxc := ((mem_centerSubmodule_iff_mem_center_and_zero 𝒜 hsimple h2).mp (hA_Z x)).1
  exact hxy (Subring.mem_center_iff.mp hxc y).symm

/-- **Montgomery's Simplicity Theorem (`main.tex` §3.1, Theorem 3.1.1 `\label{ThM}`,
`[Mon, Th. 3.8]`)**: let `(A, 𝒜)` be a noncommutative `ZMod 2`-graded simple associative algebra
with `(2 : A) ≠ 0` satisfying condition `\label{Cond}`:
`∀ u ∈ 𝒜 1, u ^ 2 ∈ Z → u ∈ Z` (where `Z = LieSuperalgebra.centerSubmodule 𝒜`).
Then the quotient Lie superalgebra `SL(A) := (A^S)^{(1)} ⧸ ((A^S)^{(1)} ∩ Z)` is a simple Lie
superalgebra in every characteristic `≠ 2`. -/
theorem isSimpleLieSuperalgebra_sl (hsimple : IsGradedSimpleAlgebra 𝒜) (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    (hnc : ∃ x y : A, x * y ≠ y * x) :
    let _ := slDecomposition 𝒜
    let _ := slLieSuperalgebra 𝒜
    IsSimpleLieSuperalgebra (slGrading 𝒜) := by
  let instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  let instL : LieSuperalgebra R (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedLieSuperalgebra 𝒜
  dsimp only [slDecomposition, slLieSuperalgebra, slGrading]
  refine isSimpleLieSuperalgebra_quot_of_dichotomy
    (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜))
    (isGradedLieIdeal_slIdeal 𝒜) ?_
    (not_derivedSubmodule_sub_le_slIdeal_of_noncomm 𝒜 hsimple h2 hcond hnc)
  intro U ⟨hU_gr, hU_ideal⟩
  let U' : Submodule R A := U.map (LieSuperalgebra.derivedSubmodule 𝒜).subtype
  have hU'_le : U' ≤ LieSuperalgebra.derivedSubmodule 𝒜 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hU'_gr : IsGradedSubmodule 𝒜 U' := by
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨proj (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) i x, hU_gr i x hx,
      coe_proj_subGrading 𝒜 i x⟩
  have hU'_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ u ∈ U',
      LieSuperalgebra.bracket 𝒜 l u ∈ U' := by
    rintro l hl _ ⟨u, hu, rfl⟩
    exact ⟨_, hU_ideal ⟨l, hl⟩ u hu, rfl⟩
  rcases montgomery_derived_ideal_dichotomy 𝒜 hsimple h2 hcond hU'_le hU'_gr hU'_ideal with
    hle | htop
  · left
    intro u hu
    exact hle ⟨u, hu, rfl⟩
  · right
    refine eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_
    have hx' : x ∈ U' := htop ▸ hx
    rcases hx' with ⟨y, hy, hyx⟩
    rwa [show (⟨x, hx⟩ : ↥(LieSuperalgebra.derivedSubmodule 𝒜)) = y from Subtype.ext hyx.symm]

/-- **Derived Lie superalgebra simplicity when `[A, A]_s ∩ Z = ⊥`**: under the hypotheses of
Theorem 3.1.1, if additionally `derivedSubmodule 𝒜 ⊓ centerSubmodule 𝒜 = ⊥` (as holds for `W_n`
over a characteristic-`0` field), then `(A^S)^{(1)}` itself is a simple Lie superalgebra. -/
theorem isSimpleLieSuperalgebra_derived_of_inf_eq_bot (hsimple : IsGradedSimpleAlgebra 𝒜)
    (h2 : (2 : A) ≠ 0)
    (hcond : ∀ u ∈ 𝒜 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜)
    (hnc : ∃ x y : A, x * y ≠ y * x)
    (hinf : LieSuperalgebra.derivedSubmodule 𝒜 ⊓ LieSuperalgebra.centerSubmodule 𝒜 = ⊥) :
    let _ := derivedDecomposition 𝒜
    let _ := derivedLieSuperalgebra 𝒜
    IsSimpleLieSuperalgebra (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) := by
  let instD : DirectSum.Decomposition (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedDecomposition 𝒜
  let instL : LieSuperalgebra R (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) :=
    derivedLieSuperalgebra 𝒜
  change IsSimpleLieSuperalgebra (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜))
  have hsl_bot : slIdeal 𝒜 = ⊥ := by
    refine eq_bot_iff.mpr fun ⟨x, hx⟩ hxz ↦ Subtype.ext <| (Submodule.mem_bot R).mp ?_
    exact hinf ▸ ⟨hx, hxz⟩
  refine ⟨fun hab ↦ ?_, fun U ⟨hU_gr, hU_ideal⟩ ↦ ?_⟩
  · have hnon := not_derivedSubmodule_sub_le_slIdeal_of_noncomm 𝒜 hsimple h2 hcond hnc
    refine hnon ((LieSuperalgebra.derivedSubmodule_le_iff _).mpr fun x y ↦ ?_)
    rw [hab x y]
    exact Submodule.zero_mem _
  · let U' : Submodule R A := U.map (LieSuperalgebra.derivedSubmodule 𝒜).subtype
    have hU'_le : U' ≤ LieSuperalgebra.derivedSubmodule 𝒜 := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hU'_gr : IsGradedSubmodule 𝒜 U' := by
      rintro i _ ⟨x, hx, rfl⟩
      exact ⟨proj (subGrading 𝒜 (LieSuperalgebra.derivedSubmodule 𝒜)) i x, hU_gr i x hx,
        coe_proj_subGrading 𝒜 i x⟩
    have hU'_ideal : ∀ l ∈ LieSuperalgebra.derivedSubmodule 𝒜, ∀ u ∈ U',
        LieSuperalgebra.bracket 𝒜 l u ∈ U' := by
      rintro l hl _ ⟨u, hu, rfl⟩; exact ⟨_, hU_ideal ⟨l, hl⟩ u hu, rfl⟩
    rcases montgomery_derived_ideal_dichotomy 𝒜 hsimple h2 hcond hU'_le hU'_gr hU'_ideal with
      hle | htop
    · left
      refine eq_bot_iff.mpr fun u hu ↦ ?_
      have huZ : u ∈ slIdeal 𝒜 := hle ⟨u, hu, rfl⟩
      rwa [hsl_bot] at huZ
    · right
      refine eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_
      have hx' : x ∈ U' := htop ▸ hx
      rcases hx' with ⟨y, hy, hyx⟩
      rwa [show (⟨x, hx⟩ : ↥(LieSuperalgebra.derivedSubmodule 𝒜)) = y from Subtype.ext hyx.symm]

end MontgomeryTheorem

end

end Papers.arxiv_2302_11857
