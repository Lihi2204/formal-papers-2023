module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v1,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2310_11519.Defs
public import Papers.arxiv_2310_11519.Examples
public import Papers.arxiv_2310_11519.LowDimSemisimple
public import Papers.arxiv_2310_11519.NilpotentTheory

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open PaperLib (NormSymAlg)
open scoped NonUnitalAlgEquiv

/-!
# Low-Dimensional Classification Tables and Jordan-Isomorphic Non-Isomorphic Pairs

Complete formal verification of the two-dimensional and three-dimensional complex associative
algebra classification tables and concrete opposite-algebra pairs from `arXiv:2310.11519v1`
("On some counterparts of Rickart $*$-algebras", by F. N. Arzikulov and U. I. Khakimov), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All concrete finite-dimensional table algebras are constructed using the canonical
`LinearMap.BilinAlg` carrier from `PaperLib.Algebra.NonAssoc.LeftSymmetric`.

## Main declarations

- **Table 1 (`𝒜₂¹`, `𝒜₂²`, `𝒜₂³`, `𝒜₂⁴`)**:
  - `TableA21` (`-`), `TableA22` (`+`), `TableA23` (`+`), `TableA24` (`+`), with complete
    basis multiplication tables, complex verdicts `table1_complex`, and universal Condition (B)
    failure witnesses (`not_satisfiesConditionB_tableA22`, `not_satisfiesConditionB_tableA23`).
- **Table 2 (`𝒜₃¹` through `𝒜₃¹²`)**:
  - `TableA3NilParam` (`𝒜₃¹` `-`, `𝒜₃²(α)` for `α ≠ -1` `-`, `𝒜₃²(-1)` `+`), `TableA33` (`-`),
    `TableA34`..`TableA36`, `TableA38`..`TableA311` (all `+`), `TableA37` (`+`, proving both
    `IsPeirce2Case1Basis` and `IsPeirce2Case2Basis`, plus `¬ SatisfiesConditionB`), and `TableA312`
    (`-`), with complete basis multiplication tables and complex verdicts `table2_complex`.
- **Concrete Jordan-isomorphic non-isomorphic pairs**:
  - `tableA22_tableA23_jordan_pair` (`𝒜₂²` vs `𝒜₂³`),
  - `tableA34_tableA36_jordan_pair` (`𝒜₃⁴` vs `𝒜₃⁶`),
  - `TableAs419`, `tableAs419_opposite_jordan_pair` (`As₄¹⁹` vs `(As₄¹⁹)ᵐᵒᵖ`, plus
    `¬ SatisfiesConditionB`).

## Source correspondence

- `main.tex` (`arXiv:2310.11519v1`): L154–166 (Example 4),
  L480–485 (`As₄¹⁹`), L1050–1077 (Table 1), L1085–1140 (Table 2).
- Note that `𝒜₄⁸` and `𝒜₄⁹` in `main.tex` L158–163 are cited from `[RRB]` without printed
  multiplication tables in `main.tex`.
- See `README.md#formalization-notes` for universal Condition (B) failures on `TableA22`,
  `TableA23`, `TableA37`, and `TableAs419`.
-/

public section

namespace Papers.arxiv_2310_11519

/-! ### 1. Shared Finite-Dimensional Decomposition and Condition (B) Helpers -/

section GenericCarrier

private theorem isCompl_of_decomp {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    {S N : NonUnitalSubalgebra F R}
    (hdisj : ∀ x, x ∈ S → x ∈ N → x = 0)
    (hcodisj : ∀ x, ∃ s ∈ S, ∃ n ∈ N, x = s + n) :
    IsCompl S.toSubmodule N.toSubmodule := by
  rw [isCompl_iff, disjoint_iff, Submodule.eq_bot_iff, codisjoint_iff, Submodule.eq_top_iff']
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [Submodule.mem_inf] at hx; exact hdisj x hx.1 hx.2
  · obtain ⟨s, hs, n, hn, rfl⟩ := hcodisj x; exact Submodule.add_mem_sup hs hn

private theorem field_sq_zero_of_sandwich {F : Type*} [Field F] {x c : F}
    (hx : x ≠ 0) (h : x * (c * c) * x = 0) : c = 0 := by
  rcases mul_eq_zero.mp h with h1 | hx'
  · rcases mul_eq_zero.mp h1 with hx' | hcc
    · exact False.elim (hx hx')
    · exact mul_self_eq_zero.mp hcc
  · exact False.elim (hx hx')

/-- Shared criterion for existential Condition (B) on a 1-idempotent algebra `S ⊕ N` where
`S = F e₁` with `e₁² = e₁`, `N * N = 0`, and `x * (c • e₁) * x` has `e₁`-coordinate `p(x)² c`. -/
private theorem satisfiesExistentialConditionB_oneIdem {F R : Type*} [Field F] [NonUnitalRing R]
    [Module F R] [SMulCommClass F R R] [IsScalarTower F R R] {S N : NonUnitalSubalgebra F R}
    (e₁ : R) (p : R → F) (he₁S : e₁ ∈ S) (he₁_id : IsIdempotentElem e₁)
    (hsq : sqSet (S : Set R) ∪ sqSet (N : Set R) = {y : R | ∃ c : F, y = (c * c) • e₁})
    (hzero_quad : ∀ x : R, p x = 0 → ∀ c : F, x * ((c * c) • e₁) * x = 0)
    (hproj_quad : ∀ x : R, ∀ c : F, p (x * ((c * c) • e₁) * x) = p x * (c * c) * p x)
    (hp0 : p 0 = 0) :
    SatisfiesExistentialConditionB S N := by
  rw [satisfiesExistentialConditionB_iff]
  intro x
  by_cases hx : p x = 0
  · refine ⟨e₁, he₁S, he₁_id, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, hsq, Set.mem_ofPred_eq,
      mem_peirceCorner_iff_mul_eq he₁_id]
    refine ⟨fun ⟨_, c, hy⟩ ↦ ?_, fun ⟨_, c, hy⟩ ↦ ⟨hy ▸ hzero_quad x hx c, c, hy⟩⟩
    subst hy
    refine ⟨⟨?_, ?_⟩, c, rfl⟩
    · rw [mul_smul_comm, he₁_id.eq]
    · rw [smul_mul_assoc, he₁_id.eq]
  · refine ⟨0, zero_mem S, IsIdempotentElem.zero, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, hsq, Set.mem_ofPred_eq,
      mem_peirceCorner_iff_mul_eq (IsIdempotentElem.zero : IsIdempotentElem (0 : R))]
    constructor
    · rintro ⟨hxy, c, rfl⟩
      have hpc : p x * (c * c) * p x = 0 := by
        have h := congrArg p hxy; rwa [hproj_quad, hp0] at h
      have hc0 : c = 0 := field_sq_zero_of_sandwich hx hpc
      subst hc0
      exact ⟨⟨by simp, by simp⟩, 0, by simp⟩
    · rintro ⟨⟨h0, _⟩, hy⟩
      have hy0 : y = 0 := by simpa using h0.symm
      subst hy0
      exact ⟨by simp, hy⟩

/-- Shared criterion for existential Condition (B) on a 2-idempotent algebra `S ⊕ N` with
`S = F e₁ ⊕ F e₂`, `N² = 0`, and diagonal Peirce corners on `S`. -/
private theorem satisfiesExistentialConditionB_twoIdem {F R : Type*} [Field F] [NonUnitalRing R]
    [Module F R] {S N : NonUnitalSubalgebra F R}
    (diag : F → F → R) (p₁ p₂ : R → F)
    (hp0 : p₁ 0 = 0 ∧ p₂ 0 = 0)
    (hdiag_mem : ∀ c₁ c₂, diag c₁ c₂ ∈ S)
    (hdiag_idem : ∀ c₁ c₂, c₁ * c₁ = c₁ → c₂ * c₂ = c₂ → IsIdempotentElem (diag c₁ c₂))
    (hsq : sqSet (S : Set R) ∪ sqSet (N : Set R) =
      {y : R | ∃ c₁ c₂ : F, y = diag (c₁ * c₁) (c₂ * c₂)})
    (hquad_proj : ∀ x c₁ c₂,
      p₁ (x * diag c₁ c₂ * x) = p₁ x * c₁ * p₁ x ∧ p₂ (x * diag c₁ c₂ * x) = p₂ x * c₂ * p₂ x)
    (hdiag_peirce : ∀ d₁ d₂ c₁ c₂,
      diag d₁ d₂ * diag c₁ c₂ * diag d₁ d₂ = diag (d₁ * c₁ * d₁) (d₂ * c₂ * d₂))
    (hquad_peirce : ∀ x d₁ d₂ a,
      p₁ x * d₁ = 0 → p₂ x * d₂ = 0 → x * (diag d₁ d₂ * a * diag d₁ d₂) * x = 0) :
    SatisfiesExistentialConditionB S N := by
  classical
  rw [satisfiesExistentialConditionB_iff]
  intro x
  let d₁ : F := if p₁ x = 0 then 1 else 0
  let d₂ : F := if p₂ x = 0 then 1 else 0
  have hd₁ : d₁ * d₁ = d₁ := by dsimp [d₁]; split_ifs <;> simp
  have hd₂ : d₂ * d₂ = d₂ := by dsimp [d₂]; split_ifs <;> simp
  refine ⟨diag d₁ d₂, hdiag_mem d₁ d₂, hdiag_idem d₁ d₂ hd₁ hd₂, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, hsq, Set.mem_ofPred_eq,
    mem_peirceCorner_iff]
  constructor
  · rintro ⟨hxy, c₁, c₂, rfl⟩
    have h1 : p₁ x * (c₁ * c₁) * p₁ x = 0 := by
      have h := congrArg p₁ hxy; rwa [(hquad_proj _ _ _).1, hp0.1] at h
    have h2 : p₂ x * (c₂ * c₂) * p₂ x = 0 := by
      have h := congrArg p₂ hxy; rwa [(hquad_proj _ _ _).2, hp0.2] at h
    refine ⟨⟨diag (c₁ * c₁) (c₂ * c₂), ?_⟩, c₁, c₂, rfl⟩
    rw [hdiag_peirce]
    congr 1
    · by_cases hx1 : p₁ x = 0
      · dsimp [d₁]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx1)), one_mul, mul_one]
      · rw [field_sq_zero_of_sandwich hx1 h1]; ring
    · by_cases hx2 : p₂ x = 0
      · dsimp [d₂]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx2)), one_mul, mul_one]
      · rw [field_sq_zero_of_sandwich hx2 h2]; ring
  · rintro ⟨⟨a, rfl⟩, hy⟩
    have hx1 : p₁ x * d₁ = 0 := by dsimp [d₁]; split_ifs with h <;> simp [h]
    have hx2 : p₂ x * d₂ = 0 := by dsimp [d₂]; split_ifs with h <;> simp [h]
    exact ⟨hquad_peirce x d₁ d₂ a hx1 hx2, hy⟩

end GenericCarrier

/-! ### 2. Table 1 (`𝒜₂¹`, `𝒜₂²`, `𝒜₂³`, `𝒜₂⁴`) -/

section Table1

/-- Bilinear multiplication map for the 2D nilpotent algebra `𝒜₂¹` (`n₁² = n₂`). -/
@[nolint defsWithUnderscore]
def mulA21 (F : Type*) [CommRing F] : (F × F) →ₗ[F] (F × F) →ₗ[F] (F × F) where
  toFun x :=
    { toFun := fun y ↦ (0, x.1 * y.1)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := by ext <;> simp [add_mul]
  map_smul' _ _ := by ext <;> simp [mul_assoc]

/-- Evaluation of `mulA21 F`. -/
@[simp, grind =] theorem mulA21_apply {F : Type*} [CommRing F] (x y : F × F) :
    mulA21 F x y = (0, x.1 * y.1) := by rfl

/-- Associativity of `mulA21 F`. -/
theorem mulA21_isAssociative (F : Type*) [CommRing F] : LinearMap.IsAssociative (mulA21 F) := by
  intro _ _ _; ext <;> simp

/-- Two-dimensional nilpotent algebra `𝒜₂¹` (`n₁² = n₂`). -/
@[nolint defsWithUnderscore]
abbrev TableA21 (F : Type*) [CommRing F] := LinearMap.BilinAlg (mulA21 F)

/-- Associative ring structure on `TableA21 F`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableA21 {F : Type*} [CommRing F] : NonUnitalRing (TableA21 F) :=
  LinearMap.BilinAlg.nonUnitalRing (mulA21_isAssociative F)

/-- `TableA21 F` (`𝒜₂¹`) has dimension `2`, is nilpotent (`m = 2`), satisfies `n₁² = n₂`, and is
NOT an almost inner Rickart algebra (`-`) over any field `F`. -/
theorem tableA21_properties (F : Type*) [Field F] :
    Module.finrank F (TableA21 F) = 2 ∧
      ((⟨(1, 0)⟩ : TableA21 F) * ⟨(1, 0)⟩ = ⟨(0, 1)⟩) ∧
      IsNilpotentAlg (TableA21 F) ∧
      ¬ IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F (TableA21 F)) ⊤ := by
  have hnil : IsNilpotentAlg (TableA21 F) := by
    rw [isNilpotentAlg_iff]
    refine ⟨2, fun f ↦ ?_⟩
    rw [prodPow_succ, prodPow_succ, prodPow_zero]
    ext <;> simp
  refine ⟨by rw [(LinearMap.ofBilinAlg (mulA21 F)).finrank_eq, Module.finrank_prod,
      Module.finrank_self], by ext <;> simp, hnil, ?_⟩
  rw [theorem_1_3 hnil]
  intro hsq
  have h := congrArg (fun z : TableA21 F ↦ z.val.2) (hsq ⟨(1, 0)⟩)
  simp only [LinearMap.BilinAlg.mul_val, mulA21_apply, mul_one, LinearMap.BilinAlg.zero_val,
    Prod.snd_zero, one_ne_zero] at h

/-- Indicator coefficient `0` or `1` in `F` for a Boolean parameter. -/
@[nolint defsWithUnderscore]
def boolCoeff (F : Type*) [Zero F] [One F] (b : Bool) : F := if b then 1 else 0

/-- Simplification of `boolCoeff F true`. -/
@[simp] theorem boolCoeff_true (F : Type*) [Zero F] [One F] : boolCoeff F true = 1 := by rfl
/-- Simplification of `boolCoeff F false`. -/
@[simp] theorem boolCoeff_false (F : Type*) [Zero F] [One F] : boolCoeff F false = 0 := by rfl

private theorem boolCoeff_mul_self (F : Type*) [CommRing F] (b : Bool) :
    boolCoeff F b * boolCoeff F b = boolCoeff F b := by cases b <;> simp

/-- Bilinear multiplication map for the 2D 1-idempotent family `𝒜₂²`, `𝒜₂³`, `𝒜₂⁴` on `F × F`
(`e₁² = e₁`, `e₁ n₁ = l • n₁`, `n₁ e₁ = r • n₁`, `n₁² = 0`). -/
@[nolint defsWithUnderscore]
def mulOneIdem2D (F : Type*) [CommRing F] (l r : Bool) :
    (F × F) →ₗ[F] (F × F) →ₗ[F] (F × F) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.1, boolCoeff F l * (x.1 * y.2) + boolCoeff F r * (x.2 * y.1))
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulOneIdem2D F l r`. -/
@[simp, grind =] theorem mulOneIdem2D_apply {F : Type*} [CommRing F] {l r : Bool} (x y : F × F) :
    mulOneIdem2D F l r x y =
      (x.1 * y.1, boolCoeff F l * (x.1 * y.2) + boolCoeff F r * (x.2 * y.1)) := by rfl

/-- Associativity of `mulOneIdem2D F l r`. -/
theorem mulOneIdem2D_isAssociative (F : Type*) [CommRing F] (l r : Bool) :
    LinearMap.IsAssociative (mulOneIdem2D F l r) := by
  intro a b c
  ext
  · simp [mul_assoc]
  · have hl := boolCoeff_mul_self F l
    have hr := boolCoeff_mul_self F r
    change boolCoeff F l * ((a.1 * b.1) * c.2) +
        boolCoeff F r * ((boolCoeff F l * (a.1 * b.2) + boolCoeff F r * (a.2 * b.1)) * c.1) =
      boolCoeff F l * (a.1 * (boolCoeff F l * (b.1 * c.2) + boolCoeff F r * (b.2 * c.1))) +
        boolCoeff F r * (a.2 * (b.1 * c.1))
    linear_combination (a.1 * b.1 * c.2) * (-hl) + (a.2 * b.1 * c.1) * hr

/-- Parameterized 2D 1-idempotent algebra covering `𝒜₂²`, `𝒜₂³`, `𝒜₂⁴`. -/
@[nolint defsWithUnderscore]
abbrev TableOneIdem2D (F : Type*) [CommRing F] (l r : Bool) :=
  LinearMap.BilinAlg (mulOneIdem2D F l r)

/-- Associative ring structure on `TableOneIdem2D F l r`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableOneIdem2D {F : Type*} [CommRing F] {l r : Bool} :
    NonUnitalRing (TableOneIdem2D F l r) :=
  LinearMap.BilinAlg.nonUnitalRing (mulOneIdem2D_isAssociative F l r)

/-- Two-dimensional algebra `𝒜₂²` (`e₁² = e₁`, `e₁ n₁ = n₁`). -/
@[nolint defsWithUnderscore]
abbrev TableA22 (F : Type*) [CommRing F] := TableOneIdem2D F true false
/-- Two-dimensional algebra `𝒜₂³` (`e₁² = e₁`, `n₁ e₁ = n₁`). -/
@[nolint defsWithUnderscore]
abbrev TableA23 (F : Type*) [CommRing F] := TableOneIdem2D F false true
/-- Two-dimensional algebra `𝒜₂⁴` (`e₁² = e₁`, `e₁ n₁ = n₁`, `n₁ e₁ = n₁`). -/
@[nolint defsWithUnderscore]
abbrev TableA24 (F : Type*) [CommRing F] := TableOneIdem2D F true true

/-- Semisimple subalgebra `F e₁` of `TableOneIdem2D F l r`. -/
@[nolint defsWithUnderscore]
def oneIdem2DSemisimple (F : Type*) [CommRing F] (l r : Bool) :
    NonUnitalSubalgebra F (TableOneIdem2D F l r) where
  carrier := {x | x.val.2 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' _ _ hx := by change _ * _ = 0; rw [hx, mul_zero]
  mul_mem' ha hb := by
    change (LinearMap.BilinAlg.mk _ * LinearMap.BilinAlg.mk _ : TableOneIdem2D F l r).val.2 = 0
    have ha' : (_ : TableOneIdem2D F l r).val.2 = 0 := ha
    have hb' : (_ : TableOneIdem2D F l r).val.2 = 0 := hb
    rw [LinearMap.BilinAlg.mul_val, mulOneIdem2D_apply]
    simp [ha', hb']

/-- Nilpotent ideal `F n₁` of `TableOneIdem2D F l r`. -/
@[nolint defsWithUnderscore]
def oneIdem2DNil (F : Type*) [CommRing F] (l r : Bool) :
    NonUnitalSubalgebra F (TableOneIdem2D F l r) where
  carrier := {x | x.val.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' _ _ hx := by change _ * _ = 0; rw [hx, mul_zero]
  mul_mem' ha _ := by change _ * _ = 0; rw [ha, zero_mul]

/-- Membership characterization for `oneIdem2DSemisimple`. -/
@[simp, grind =] theorem mem_oneIdem2DSemisimple_iff {F : Type*} [CommRing F] {l r : Bool}
    {x : TableOneIdem2D F l r} : x ∈ oneIdem2DSemisimple F l r ↔ x.val.2 = 0 := Iff.rfl

/-- Membership characterization for `oneIdem2DNil`. -/
@[simp, grind =] theorem mem_oneIdem2DNil_iff {F : Type*} [CommRing F] {l r : Bool}
    {x : TableOneIdem2D F l r} : x ∈ oneIdem2DNil F l r ↔ x.val.1 = 0 := Iff.rfl

/-- `TableOneIdem2D F l r` (`𝒜₂²`, `𝒜₂³`, `𝒜₂⁴`) has dimension `2`, decomposes as `S ⊕ N` with
`S = F e₁` one-dimensional simple and `N = F n₁` a two-sided nilpotent ideal (`N² = 0`), and
satisfies existential Condition (B) and Condition (A) (`+`) over every field `F`. -/
theorem tableOneIdem2D_properties (F : Type*) [Field F] (l r : Bool) :
    Module.finrank F (TableOneIdem2D F l r) = 2 ∧
      IsCompl (oneIdem2DSemisimple F l r).toSubmodule (oneIdem2DNil F l r).toSubmodule ∧
      IsSimpleOneDimAlg F (oneIdem2DSemisimple F l r) ∧
      IsTwoSided (oneIdem2DNil F l r) ∧
      IsNilpotentSubalg (oneIdem2DNil F l r) ∧
      SatisfiesExistentialConditionB (oneIdem2DSemisimple F l r) (oneIdem2DNil F l r) ∧
      IsAlmostInnerRickart (oneIdem2DSemisimple F l r) (oneIdem2DNil F l r) := by
  have hcompl := isCompl_of_decomp (S := oneIdem2DSemisimple F l r) (N := oneIdem2DNil F l r)
    (fun x hS hN ↦ by
      rw [mem_oneIdem2DSemisimple_iff] at hS; rw [mem_oneIdem2DNil_iff] at hN
      ext <;> simp [hS, hN])
    (fun x ↦ ⟨⟨(x.val.1, 0)⟩, rfl, ⟨(0, x.val.2)⟩, rfl, by ext <;> simp⟩)
  let eS : oneIdem2DSemisimple F l r ≃ₗ[F] F :=
    { toFun := fun x ↦ x.1.val.1, invFun := fun c ↦ ⟨⟨(c, 0)⟩, rfl⟩,
      left_inv := fun x ↦ Subtype.ext (by ext <;> simp [mem_oneIdem2DSemisimple_iff.mp x.2]),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS : IsSimpleOneDimAlg F (oneIdem2DSemisimple F l r) := by
    rw [isSimpleOneDimAlg_iff]
    refine ⟨by rw [eS.finrank_eq, Module.finrank_self], ⟨⟨(1, 0)⟩, rfl⟩,
      ⟨⟨(1, 0)⟩, rfl⟩, fun h ↦ ?_⟩
    have h1 : (((⟨(1, 0)⟩ : TableOneIdem2D F l r) * ⟨(1, 0)⟩).val.1) = 0 :=
      congrArg (fun z : oneIdem2DSemisimple F l r ↦ z.1.val.1) h
    simp only [LinearMap.BilinAlg.mul_val, mulOneIdem2D_apply, mul_one, one_ne_zero] at h1
  have hN2 : IsTwoSided (oneIdem2DNil F l r) := by
    rw [isTwoSided_iff]; intro a x hx; rw [mem_oneIdem2DNil_iff] at hx ⊢
    exact ⟨by simp [hx], by simp [hx]⟩
  have hNnil : IsNilpotentSubalg (oneIdem2DNil F l r) := by
    rw [isNilpotentSubalg_iff]
    refine ⟨1, fun f hf ↦ ?_⟩
    rw [prodPow_succ, prodPow_zero]
    ext <;> simp [mem_oneIdem2DNil_iff.mp (hf 0), mem_oneIdem2DNil_iff.mp (hf 1)]
  have hsq : sqSet (oneIdem2DSemisimple F l r : Set (TableOneIdem2D F l r)) ∪
      sqSet (oneIdem2DNil F l r : Set (TableOneIdem2D F l r)) =
      {y : TableOneIdem2D F l r | ∃ c : F, y = (c * c) • (⟨(1, 0)⟩ : TableOneIdem2D F l r)} := by
    ext y
    simp only [Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_oneIdem2DSemisimple_iff,
      mem_oneIdem2DNil_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a.val.1, by ext <;> simp [ha]⟩
      · exact ⟨0, by ext <;> simp [ha]⟩
    · rintro ⟨c, rfl⟩
      exact Or.inl ⟨⟨(c, 0)⟩, rfl, by ext <;> simp⟩
  have hEB : SatisfiesExistentialConditionB (oneIdem2DSemisimple F l r) (oneIdem2DNil F l r) :=
    satisfiesExistentialConditionB_oneIdem ⟨(1, 0)⟩ (fun x ↦ x.val.1) rfl
      (by rw [isIdempotentElem_iff]; ext <;> simp) hsq
      (fun x hx c ↦ by ext <;> simp [hx])
      (fun x c ↦ by simp) rfl
  exact ⟨by rw [(LinearMap.ofBilinAlg (mulOneIdem2D F l r)).finrank_eq, Module.finrank_prod,
      Module.finrank_self], hcompl, hS, hN2, hNnil, hEB, hEB.isAlmostInnerRickart⟩

/-- Basis multiplication tables for `𝒜₂²`, `𝒜₂³`, and `𝒜₂⁴`. -/
theorem table1_oneIdem_basis_mul (F : Type*) [CommRing F] :
    ((⟨(1, 0)⟩ : TableA22 F) * ⟨(1, 0)⟩ = ⟨(1, 0)⟩ ∧
      (⟨(1, 0)⟩ : TableA22 F) * ⟨(0, 1)⟩ = ⟨(0, 1)⟩ ∧
      (⟨(0, 1)⟩ : TableA22 F) * ⟨(1, 0)⟩ = 0) ∧
    ((⟨(1, 0)⟩ : TableA23 F) * ⟨(1, 0)⟩ = ⟨(1, 0)⟩ ∧
      (⟨(1, 0)⟩ : TableA23 F) * ⟨(0, 1)⟩ = 0 ∧
      (⟨(0, 1)⟩ : TableA23 F) * ⟨(1, 0)⟩ = ⟨(0, 1)⟩) ∧
    ((⟨(1, 0)⟩ : TableA24 F) * ⟨(1, 0)⟩ = ⟨(1, 0)⟩ ∧
      (⟨(1, 0)⟩ : TableA24 F) * ⟨(0, 1)⟩ = ⟨(0, 1)⟩ ∧
      (⟨(0, 1)⟩ : TableA24 F) * ⟨(1, 0)⟩ = ⟨(0, 1)⟩) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ext <;> simp

/-- `TableA22 F` (`𝒜₂²`) fails universal Condition (B), witnessed at `x = e₁` and
`e' = e₁ + n₁ ∉ S`. -/
theorem not_satisfiesConditionB_tableA22 (F : Type*) [Field F] :
    ¬ SatisfiesConditionB (oneIdem2DSemisimple F true false) (oneIdem2DNil F true false) := by
  rw [satisfiesConditionB_iff]
  intro hB
  have hid : IsIdempotentElem (⟨(1, 1)⟩ : TableA22 F) := by
    rw [isIdempotentElem_iff]; ext <;> simp
  have heq :
      innerQuadAnn ({(⟨(1, 0)⟩ : TableA22 F)} : Set (TableA22 F)) ∩
        (sqSet (oneIdem2DSemisimple F true false : Set (TableA22 F)) ∪
          sqSet (oneIdem2DNil F true false : Set (TableA22 F))) =
      peirceCorner (⟨(1, 1)⟩ : TableA22 F) ∩
        (sqSet (oneIdem2DSemisimple F true false : Set (TableA22 F)) ∪
          sqSet (oneIdem2DNil F true false : Set (TableA22 F))) := by
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff_mul_eq hid,
      Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_oneIdem2DSemisimple_iff,
      mem_oneIdem2DNil_iff]
    constructor
    · rintro ⟨hx, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa using congrArg (fun z : TableA22 F ↦ z.val.1) hx)
        have ha0 : a = 0 := by ext <;> simp [ha, ha1]
        subst ha0; exact ⟨⟨by simp, by simp⟩, Or.inl ⟨0, rfl, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha]
        rw [ha0]; exact ⟨⟨by simp, by simp⟩, Or.inr ⟨0, rfl, by simp⟩⟩
    · rintro ⟨⟨_, hyr⟩, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa [ha] using congrArg (fun z : TableA22 F ↦ z.val.2) hyr)
        have ha0 : a = 0 := by ext <;> simp [ha, ha1]
        subst ha0; exact ⟨by simp, Or.inl ⟨0, rfl, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha]
        rw [ha0]; exact ⟨by simp, Or.inr ⟨0, rfl, by simp⟩⟩
  have hmem := hB ⟨(1, 0)⟩ ⟨(1, 1)⟩ hid heq
  rw [mem_oneIdem2DSemisimple_iff] at hmem
  exact one_ne_zero hmem

/-- `TableA23 F` (`𝒜₂³`) fails universal Condition (B), witnessed at `x = e₁` and
`e' = e₁ + n₁ ∉ S`. -/
theorem not_satisfiesConditionB_tableA23 (F : Type*) [Field F] :
    ¬ SatisfiesConditionB (oneIdem2DSemisimple F false true) (oneIdem2DNil F false true) := by
  rw [satisfiesConditionB_iff]
  intro hB
  have hid : IsIdempotentElem (⟨(1, 1)⟩ : TableA23 F) := by
    rw [isIdempotentElem_iff]; ext <;> simp
  have heq :
      innerQuadAnn ({(⟨(1, 0)⟩ : TableA23 F)} : Set (TableA23 F)) ∩
        (sqSet (oneIdem2DSemisimple F false true : Set (TableA23 F)) ∪
          sqSet (oneIdem2DNil F false true : Set (TableA23 F))) =
      peirceCorner (⟨(1, 1)⟩ : TableA23 F) ∩
        (sqSet (oneIdem2DSemisimple F false true : Set (TableA23 F)) ∪
          sqSet (oneIdem2DNil F false true : Set (TableA23 F))) := by
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff_mul_eq hid,
      Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_oneIdem2DSemisimple_iff,
      mem_oneIdem2DNil_iff]
    constructor
    · rintro ⟨hx, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa using congrArg (fun z : TableA23 F ↦ z.val.1) hx)
        have ha0 : a = 0 := by ext <;> simp [ha, ha1]
        subst ha0; exact ⟨⟨by simp, by simp⟩, Or.inl ⟨0, rfl, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha]
        rw [ha0]; exact ⟨⟨by simp, by simp⟩, Or.inr ⟨0, rfl, by simp⟩⟩
    · rintro ⟨⟨hyl, _⟩, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa [ha] using congrArg (fun z : TableA23 F ↦ z.val.2) hyl)
        have ha0 : a = 0 := by ext <;> simp [ha, ha1]
        subst ha0; exact ⟨by simp, Or.inl ⟨0, rfl, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha]
        rw [ha0]; exact ⟨by simp, Or.inr ⟨0, rfl, by simp⟩⟩
  have hmem := hB ⟨(1, 0)⟩ ⟨(1, 1)⟩ hid heq
  rw [mem_oneIdem2DSemisimple_iff] at hmem
  exact one_ne_zero hmem

/-- Complete complex verdicts for all four 2D algebras `𝒜₂¹` (`-`), `𝒜₂²` (`+`), `𝒜₂³` (`+`),
and `𝒜₂⁴` (`+`). -/
theorem table1_complex :
    ¬ IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℂ (TableA21 ℂ)) ⊤ ∧
      IsAlmostInnerRickart (oneIdem2DSemisimple ℂ true false) (oneIdem2DNil ℂ true false) ∧
      IsAlmostInnerRickart (oneIdem2DSemisimple ℂ false true) (oneIdem2DNil ℂ false true) ∧
      IsAlmostInnerRickart (oneIdem2DSemisimple ℂ true true) (oneIdem2DNil ℂ true true) :=
  ⟨(tableA21_properties ℂ).2.2.2,
    (tableOneIdem2D_properties ℂ true false).2.2.2.2.2.2,
    (tableOneIdem2D_properties ℂ false true).2.2.2.2.2.2,
    (tableOneIdem2D_properties ℂ true true).2.2.2.2.2.2⟩

end Table1

/-! ### 3. Table 2 — Nilpotent 3D Algebras (`𝒜₃¹`, `𝒜₃²(α)`, `𝒜₃³`) -/

section Table2Nilpotent

/-- Bilinear multiplication map for the 3D nilpotent family `𝒜₃²(α)`
(`n₁ n₃ = n₂`, `n₃ n₁ = α • n₂`, specializing to `𝒜₃¹` at `α = 1`, `𝒜₃²(α)` for `α ≠ ±1`, and
`𝒜₃²(-1)` at `α = -1`). -/
@[nolint defsWithUnderscore]
def mulA3NilParam {F : Type*} [CommRing F] (α : F) :
    (F × F × F) →ₗ[F] (F × F × F) →ₗ[F] (F × F × F) where
  toFun x :=
    { toFun := fun y ↦ (0, x.1 * y.2.2 + α * (x.2.2 * y.1), 0)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulA3NilParam α`. -/
@[simp, grind =] theorem mulA3NilParam_apply {F : Type*} [CommRing F] (α : F)
    (x y : F × F × F) :
    mulA3NilParam α x y = (0, x.1 * y.2.2 + α * (x.2.2 * y.1), 0) := by rfl

/-- Associativity of `mulA3NilParam α`. -/
theorem mulA3NilParam_isAssociative {F : Type*} [CommRing F] (α : F) :
    LinearMap.IsAssociative (mulA3NilParam α) := by
  intro _ _ _; ext <;> simp

/-- Three-dimensional nilpotent family `𝒜₃²(α)` (and `𝒜₃¹` at `α = 1`). -/
@[nolint defsWithUnderscore]
abbrev TableA3NilParam {F : Type*} [CommRing F] (α : F) :=
  LinearMap.BilinAlg (mulA3NilParam α)

/-- Associative ring structure on `TableA3NilParam α`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableA3NilParam {F : Type*} [CommRing F] {α : F} :
    NonUnitalRing (TableA3NilParam α) :=
  LinearMap.BilinAlg.nonUnitalRing (mulA3NilParam_isAssociative α)

/-- `TableA3NilParam α` has dimension `3`, satisfies `n₁ n₃ = n₂` and `n₃ n₁ = α • n₂`, is
nilpotent (`m = 2`), and is almost inner Rickart if and only if `α = -1`. -/
theorem tableA3NilParam_properties {F : Type*} [Field F] (α : F) :
    Module.finrank F (TableA3NilParam α) = 3 ∧
      ((⟨(1, 0, 0)⟩ : TableA3NilParam α) * ⟨(0, 0, 1)⟩ = ⟨(0, 1, 0)⟩ ∧
        (⟨(0, 0, 1)⟩ : TableA3NilParam α) * ⟨(1, 0, 0)⟩ = α • ⟨(0, 1, 0)⟩) ∧
      IsNilpotentAlg (TableA3NilParam α) ∧
      (IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F (TableA3NilParam α)) ⊤ ↔ α = -1) := by
  have hnil : IsNilpotentAlg (TableA3NilParam α) := by
    rw [isNilpotentAlg_iff]
    refine ⟨2, fun f ↦ ?_⟩
    rw [prodPow_succ, prodPow_succ, prodPow_zero]
    ext <;> simp
  refine ⟨by rw [(LinearMap.ofBilinAlg (mulA3NilParam α)).finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self], ⟨by ext <;> simp, by ext <;> simp⟩, hnil, ?_⟩
  rw [theorem_1_3 hnil]
  constructor
  · intro hsq
    have h := congrArg (fun z : TableA3NilParam α ↦ z.val.2.1) (hsq ⟨(1, 0, 1)⟩)
    simp only [LinearMap.BilinAlg.mul_val, mulA3NilParam_apply, mul_one,
      LinearMap.BilinAlg.zero_val, Prod.snd_zero, Prod.fst_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  · rintro rfl x
    ext <;> simp only [LinearMap.BilinAlg.mul_val, mulA3NilParam_apply, LinearMap.BilinAlg.zero_val,
      Prod.fst_zero, Prod.snd_zero]; ring

/-- Bilinear multiplication map for the 3D nilpotent algebra `𝒜₃³`
(`n₁² = n₂`, `n₁ n₂ = n₂ n₁ = n₃`). -/
@[nolint defsWithUnderscore]
def mulA33 (F : Type*) [CommRing F] :
    (F × F × F) →ₗ[F] (F × F × F) →ₗ[F] (F × F × F) where
  toFun x :=
    { toFun := fun y ↦ (0, x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulA33 F`. -/
@[simp, grind =] theorem mulA33_apply {F : Type*} [CommRing F] (x y : F × F × F) :
    mulA33 F x y = (0, x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1) := by rfl

/-- Associativity of `mulA33 F`. -/
theorem mulA33_isAssociative (F : Type*) [CommRing F] : LinearMap.IsAssociative (mulA33 F) := by
  intro _ _ _; ext <;> simp only [mulA33_apply, mul_zero, zero_mul, add_zero, zero_add]; ring

/-- Three-dimensional nilpotent algebra `𝒜₃³` (`n₁² = n₂`, `n₁ n₂ = n₂ n₁ = n₃`). -/
@[nolint defsWithUnderscore]
abbrev TableA33 (F : Type*) [CommRing F] := LinearMap.BilinAlg (mulA33 F)

/-- Associative ring structure on `TableA33 F`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableA33 {F : Type*} [CommRing F] : NonUnitalRing (TableA33 F) :=
  LinearMap.BilinAlg.nonUnitalRing (mulA33_isAssociative F)

/-- `TableA33 F` (`𝒜₃³`) has dimension `3`, satisfies `n₁² = n₂` and `n₁ n₂ = n₂ n₁ = n₃`, is
nilpotent (`m = 3`), and is NOT almost inner Rickart (`-`) over any field `F`. -/
theorem tableA33_properties (F : Type*) [Field F] :
    Module.finrank F (TableA33 F) = 3 ∧
      ((⟨(1, 0, 0)⟩ : TableA33 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
        (⟨(1, 0, 0)⟩ : TableA33 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
        (⟨(0, 1, 0)⟩ : TableA33 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩) ∧
      IsNilpotentAlg (TableA33 F) ∧
      ¬ IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F (TableA33 F)) ⊤ := by
  have hnil : IsNilpotentAlg (TableA33 F) := by
    rw [isNilpotentAlg_iff]
    refine ⟨3, fun f ↦ ?_⟩
    rw [prodPow_succ, prodPow_succ, prodPow_succ, prodPow_zero]
    ext <;> simp
  refine ⟨by rw [(LinearMap.ofBilinAlg (mulA33 F)).finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self],
    ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp⟩, hnil, ?_⟩
  rw [theorem_1_3 hnil]
  intro hsq
  have h := congrArg (fun z : TableA33 F ↦ z.val.2.1) (hsq ⟨(1, 0, 0)⟩)
  simp only [LinearMap.BilinAlg.mul_val, mulA33_apply, mul_one, LinearMap.BilinAlg.zero_val,
    Prod.snd_zero, Prod.fst_zero, one_ne_zero] at h

end Table2Nilpotent

/-! ### 4. Table 2 — Seven 1-Idempotent 3D Algebras (`𝒜₃⁴, 𝒜₃⁵, 𝒜₃⁶, 𝒜₃⁸, 𝒜₃⁹, 𝒜₃¹⁰, 𝒜₃¹¹`) -/

section Table2OneIdem

/-- Commuting lower-triangular idempotent `2 × 2` bimodule actions `(L, R)` of `e₁` on a
two-dimensional zero-square nilradical `N = F n₁ ⊕ F n₂`. -/
structure Bimodule2Data (F : Type*) [CommRing F] where
  /-- `(1, 1)`-entry of the left action `L` of `e₁`. -/
  l11 : F
  /-- `(2, 1)`-entry of the left action `L` of `e₁`. -/
  l21 : F
  /-- `(2, 2)`-entry of the left action `L` of `e₁`. -/
  l22 : F
  /-- `(1, 1)`-entry of the right action `R` of `e₁`. -/
  r11 : F
  /-- `(2, 1)`-entry of the right action `R` of `e₁`. -/
  r21 : F
  /-- `(2, 2)`-entry of the right action `R` of `e₁`. -/
  r22 : F
  /-- Idempotency `(L²)_{11} = L_{11}`. -/
  hl11 : l11 * l11 = l11
  /-- Idempotency `(L²)_{22} = L_{22}`. -/
  hl22 : l22 * l22 = l22
  /-- Idempotency `(L²)_{21} = L_{21}`. -/
  hl21 : l21 * l11 + l22 * l21 = l21
  /-- Idempotency `(R²)_{11} = R_{11}`. -/
  hr11 : r11 * r11 = r11
  /-- Idempotency `(R²)_{22} = R_{22}`. -/
  hr22 : r22 * r22 = r22
  /-- Idempotency `(R²)_{21} = R_{21}`. -/
  hr21 : r21 * r11 + r22 * r21 = r21
  /-- Commutativity `(L R)_{21} = (R L)_{21}`. -/
  hcomm : l21 * r11 + l22 * r21 = r21 * l11 + r22 * l21

attribute [nolint defsWithUnderscore] Bimodule2Data.l11 Bimodule2Data.l21 Bimodule2Data.l22
  Bimodule2Data.r11 Bimodule2Data.r21 Bimodule2Data.r22

/-- Bilinear multiplication map for the 3D 1-idempotent bimodule algebra `TableOneIdem3D D`. -/
@[nolint defsWithUnderscore]
def mulOneIdem3D {F : Type*} [CommRing F] (D : Bimodule2Data F) :
    (F × F × F) →ₗ[F] (F × F × F) →ₗ[F] (F × F × F) where
  toFun x :=
    { toFun := fun y ↦
        (x.1 * y.1,
         D.l11 * x.1 * y.2.1 + D.r11 * x.2.1 * y.1,
         (D.l21 * y.2.1 + D.l22 * y.2.2) * x.1 + (D.r21 * x.2.1 + D.r22 * x.2.2) * y.1)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulOneIdem3D D`. -/
@[simp, grind =] theorem mulOneIdem3D_apply {F : Type*} [CommRing F] {D : Bimodule2Data F}
    (x y : F × F × F) :
    mulOneIdem3D D x y =
      (x.1 * y.1,
       D.l11 * x.1 * y.2.1 + D.r11 * x.2.1 * y.1,
       (D.l21 * y.2.1 + D.l22 * y.2.2) * x.1 + (D.r21 * x.2.1 + D.r22 * x.2.2) * y.1) := by
  rfl

/-- Associativity of `mulOneIdem3D D`. -/
theorem mulOneIdem3D_isAssociative {F : Type*} [CommRing F] (D : Bimodule2Data F) :
    LinearMap.IsAssociative (mulOneIdem3D D) := by
  intro a b c
  ext
  · simp [mul_assoc]
  · change D.l11 * (a.1 * b.1) * c.2.1 +
        D.r11 * (D.l11 * a.1 * b.2.1 + D.r11 * a.2.1 * b.1) * c.1 =
      D.l11 * a.1 * (D.l11 * b.1 * c.2.1 + D.r11 * b.2.1 * c.1) +
        D.r11 * a.2.1 * (b.1 * c.1)
    linear_combination (a.1 * b.1 * c.2.1) * (-D.hl11) + (a.2.1 * b.1 * c.1) * D.hr11
  · change (D.l21 * c.2.1 + D.l22 * c.2.2) * (a.1 * b.1) +
        (D.r21 * (D.l11 * a.1 * b.2.1 + D.r11 * a.2.1 * b.1) +
          D.r22 * ((D.l21 * b.2.1 + D.l22 * b.2.2) * a.1 +
            (D.r21 * a.2.1 + D.r22 * a.2.2) * b.1)) * c.1 =
      (D.l21 * (D.l11 * b.1 * c.2.1 + D.r11 * b.2.1 * c.1) +
        D.l22 * ((D.l21 * c.2.1 + D.l22 * c.2.2) * b.1 +
          (D.r21 * b.2.1 + D.r22 * b.2.2) * c.1)) * a.1 +
        (D.r21 * a.2.1 + D.r22 * a.2.2) * (b.1 * c.1)
    linear_combination
      (a.2.1 * b.1 * c.1) * D.hr21 + (a.2.2 * b.1 * c.1) * D.hr22 +
      (a.1 * b.2.1 * c.1) * (-D.hcomm) +
      (a.1 * b.1 * c.2.1) * (-D.hl21) + (a.1 * b.1 * c.2.2) * (-D.hl22)

/-- Unified 3D 1-idempotent algebra `F e₁ ⊕ (F n₁ ⊕ F n₂)` covering `𝒜₃⁴`, `𝒜₃⁵`, `𝒜₃⁶`, `𝒜₃⁸`,
`𝒜₃⁹`, `𝒜₃¹⁰`, and `𝒜₃¹¹`. -/
@[nolint defsWithUnderscore]
abbrev TableOneIdem3D {F : Type*} [CommRing F] (D : Bimodule2Data F) :=
  LinearMap.BilinAlg (mulOneIdem3D D)

/-- Associative ring structure on `TableOneIdem3D D`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableOneIdem3D {F : Type*} [CommRing F] {D : Bimodule2Data F} :
    NonUnitalRing (TableOneIdem3D D) :=
  LinearMap.BilinAlg.nonUnitalRing (mulOneIdem3D_isAssociative D)

/-- Semisimple subalgebra `F e₁` of `TableOneIdem3D D`. -/
@[nolint defsWithUnderscore]
def oneIdem3DSemisimple {F : Type*} [CommRing F] (D : Bimodule2Data F) :
    NonUnitalSubalgebra F (TableOneIdem3D D) where
  carrier := {x | x.val.2.1 = 0 ∧ x.val.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
    by change _ + _ = 0; rw [ha.2, hb.2, add_zero]⟩
  smul_mem' _ _ hx := ⟨by change _ * _ = 0; rw [hx.1, mul_zero],
    by change _ * _ = 0; rw [hx.2, mul_zero]⟩
  mul_mem' ha hb :=
    ⟨by change (_ * _ : TableOneIdem3D D).val.2.1 = 0; simp [ha.1, hb.1],
     by change (_ * _ : TableOneIdem3D D).val.2.2 = 0; simp [ha.1, ha.2, hb.1, hb.2]⟩

/-- Nilpotent ideal `F n₁ ⊕ F n₂` of `TableOneIdem3D D`. -/
@[nolint defsWithUnderscore]
def oneIdem3DNil {F : Type*} [CommRing F] (D : Bimodule2Data F) :
    NonUnitalSubalgebra F (TableOneIdem3D D) where
  carrier := {x | x.val.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' _ _ hx := by change _ * _ = 0; rw [hx, mul_zero]
  mul_mem' ha _ := by change _ * _ = 0; rw [ha, zero_mul]

/-- Membership characterization for `oneIdem3DSemisimple`. -/
@[simp, grind =] theorem mem_oneIdem3DSemisimple_iff {F : Type*} [CommRing F]
    {D : Bimodule2Data F} {x : TableOneIdem3D D} :
    x ∈ oneIdem3DSemisimple D ↔ x.val.2.1 = 0 ∧ x.val.2.2 = 0 := Iff.rfl

/-- Membership characterization for `oneIdem3DNil`. -/
@[simp, grind =] theorem mem_oneIdem3DNil_iff {F : Type*} [CommRing F]
    {D : Bimodule2Data F} {x : TableOneIdem3D D} :
    x ∈ oneIdem3DNil D ↔ x.val.1 = 0 := Iff.rfl

/-- Every `TableOneIdem3D D` over a field `F` has dimension `3`, decomposes as `S ⊕ N` with
`S = F e₁` one-dimensional simple and `N = F n₁ ⊕ F n₂` a commutative two-sided zero-square
nilpotent ideal, and satisfies existential Condition (B) and Condition (A) (`+`). -/
theorem tableOneIdem3D_properties {F : Type*} [Field F] (D : Bimodule2Data F) :
    Module.finrank F (TableOneIdem3D D) = 3 ∧
      IsCompl (oneIdem3DSemisimple D).toSubmodule (oneIdem3DNil D).toSubmodule ∧
      IsSimpleOneDimAlg F (oneIdem3DSemisimple D) ∧
      IsTwoSided (oneIdem3DNil D) ∧
      IsCommSubalg (oneIdem3DNil D) ∧
      IsNilpotentSubalg (oneIdem3DNil D) ∧
      SatisfiesExistentialConditionB (oneIdem3DSemisimple D) (oneIdem3DNil D) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple D) (oneIdem3DNil D) := by
  have hcompl := isCompl_of_decomp (S := oneIdem3DSemisimple D) (N := oneIdem3DNil D)
    (fun x hS hN ↦ by
      rw [mem_oneIdem3DSemisimple_iff] at hS; rw [mem_oneIdem3DNil_iff] at hN
      ext <;> simp [hS.1, hS.2, hN])
    (fun x ↦ ⟨⟨(x.val.1, 0, 0)⟩, ⟨rfl, rfl⟩, ⟨(0, x.val.2.1, x.val.2.2)⟩, rfl, by ext <;> simp⟩)
  let eS : oneIdem3DSemisimple D ≃ₗ[F] F :=
    { toFun := fun x ↦ x.1.val.1, invFun := fun c ↦ ⟨⟨(c, 0, 0)⟩, ⟨rfl, rfl⟩⟩,
      left_inv := fun x ↦ Subtype.ext (by
        have h := mem_oneIdem3DSemisimple_iff.mp x.2; ext <;> simp [h.1, h.2]),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS : IsSimpleOneDimAlg F (oneIdem3DSemisimple D) := by
    rw [isSimpleOneDimAlg_iff]
    refine ⟨by rw [eS.finrank_eq, Module.finrank_self], ⟨⟨(1, 0, 0)⟩, ⟨rfl, rfl⟩⟩,
      ⟨⟨(1, 0, 0)⟩, ⟨rfl, rfl⟩⟩, fun h ↦ ?_⟩
    have h1 : (((⟨(1, 0, 0)⟩ : TableOneIdem3D D) * ⟨(1, 0, 0)⟩).val.1) = 0 :=
      congrArg (fun z : oneIdem3DSemisimple D ↦ z.1.val.1) h
    simp only [LinearMap.BilinAlg.mul_val, mulOneIdem3D_apply, mul_one, one_ne_zero] at h1
  have hN2 : IsTwoSided (oneIdem3DNil D) := by
    rw [isTwoSided_iff]; intro a x hx; rw [mem_oneIdem3DNil_iff] at hx ⊢
    exact ⟨by simp [hx], by simp [hx]⟩
  have hNmul0 : ∀ x ∈ oneIdem3DNil D, ∀ y ∈ oneIdem3DNil D, x * y = 0 := fun x hx y hy ↦ by
    rw [mem_oneIdem3DNil_iff] at hx hy; ext <;> simp [hx, hy]
  have hNcomm : IsCommSubalg (oneIdem3DNil D) := by
    rw [isCommSubalg_iff]; intro x hx y hy; rw [hNmul0 x hx y hy, hNmul0 y hy x hx]
  have hNnil : IsNilpotentSubalg (oneIdem3DNil D) := by
    rw [isNilpotentSubalg_iff]
    refine ⟨1, fun f hf ↦ ?_⟩
    rw [prodPow_succ, prodPow_zero]
    exact hNmul0 (f 0) (hf 0) (f 1) (hf 1)
  have hsq : sqSet (oneIdem3DSemisimple D : Set (TableOneIdem3D D)) ∪
      sqSet (oneIdem3DNil D : Set (TableOneIdem3D D)) =
      {y : TableOneIdem3D D | ∃ c : F, y = (c * c) • (⟨(1, 0, 0)⟩ : TableOneIdem3D D)} := by
    ext y
    simp only [Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_oneIdem3DSemisimple_iff,
      mem_oneIdem3DNil_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a.val.1, by ext <;> simp [ha.1, ha.2]⟩
      · exact ⟨0, by ext <;> simp [ha]⟩
    · rintro ⟨c, rfl⟩
      exact Or.inl ⟨⟨(c, 0, 0)⟩, ⟨rfl, rfl⟩, by ext <;> simp⟩
  have hEB : SatisfiesExistentialConditionB (oneIdem3DSemisimple D) (oneIdem3DNil D) :=
    satisfiesExistentialConditionB_oneIdem ⟨(1, 0, 0)⟩ (fun x ↦ x.val.1) ⟨rfl, rfl⟩
      (by rw [isIdempotentElem_iff]; ext <;> simp) hsq
      (fun x hx c ↦ by ext <;> simp [hx])
      (fun x c ↦ by simp) rfl
  exact ⟨by rw [(LinearMap.ofBilinAlg (mulOneIdem3D D)).finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self],
    hcompl, hS, hN2, hNcomm, hNnil, hEB, hEB.isAlmostInnerRickart⟩

/-- Bimodule data for `𝒜₃⁴` (`n₁ e₁ = n₂`, `n₂ e₁ = n₂`). -/
@[expose, nolint defsWithUnderscore] def dataA34 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨0, 0, 0, 0, 1, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Bimodule data for `𝒜₃⁵` (`e₁ n₁ = n₁`, `n₂ e₁ = n₂`). -/
@[expose, nolint defsWithUnderscore] def dataA35 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨1, 0, 0, 0, 0, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Bimodule data for `𝒜₃⁶` (`e₁ n₁ = n₂`, `e₁ n₂ = n₂`). -/
@[expose, nolint defsWithUnderscore] def dataA36 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨0, 1, 1, 0, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Bimodule data for `𝒜₃⁸` (`n₁ e₁ = n₁`, `n₂ e₁ = n₂`, `e₁ n₁ = n₁`). -/
@[expose, nolint defsWithUnderscore] def dataA38 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨1, 0, 0, 1, 0, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Bimodule data for `𝒜₃⁹` (`n₂ e₁ = n₂`, `e₁ n₁ = n₁`, `e₁ n₂ = n₂`). -/
@[expose, nolint defsWithUnderscore] def dataA39 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨1, 0, 1, 0, 0, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Bimodule data for `𝒜₃¹⁰` (`n₁ e₁ = n₁`, `n₂ e₁ = n₂`, `e₁ n₁ = n₁`, `e₁ n₂ = n₂`). -/
@[expose, nolint defsWithUnderscore] def dataA310 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨1, 0, 1, 1, 0, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Bimodule data for `𝒜₃¹¹` (`n₁ e₁ = n₂`, `n₂ e₁ = n₂`, `e₁ n₁ = n₂`, `e₁ n₂ = n₂`). -/
@[expose, nolint defsWithUnderscore] def dataA311 (F : Type*) [CommRing F] : Bimodule2Data F :=
  ⟨0, 1, 1, 0, 1, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Three-dimensional algebra `𝒜₃⁴`. -/
@[nolint defsWithUnderscore]
abbrev TableA34 (F : Type*) [CommRing F] := TableOneIdem3D (dataA34 F)
/-- Three-dimensional algebra `𝒜₃⁵`. -/
@[nolint defsWithUnderscore]
abbrev TableA35 (F : Type*) [CommRing F] := TableOneIdem3D (dataA35 F)
/-- Three-dimensional algebra `𝒜₃⁶`. -/
@[nolint defsWithUnderscore]
abbrev TableA36 (F : Type*) [CommRing F] := TableOneIdem3D (dataA36 F)
/-- Three-dimensional algebra `𝒜₃⁸`. -/
@[nolint defsWithUnderscore]
abbrev TableA38 (F : Type*) [CommRing F] := TableOneIdem3D (dataA38 F)
/-- Three-dimensional algebra `𝒜₃⁹`. -/
@[nolint defsWithUnderscore]
abbrev TableA39 (F : Type*) [CommRing F] := TableOneIdem3D (dataA39 F)
/-- Three-dimensional algebra `𝒜₃¹⁰`. -/
@[nolint defsWithUnderscore]
abbrev TableA310 (F : Type*) [CommRing F] := TableOneIdem3D (dataA310 F)
/-- Three-dimensional algebra `𝒜₃¹¹`. -/
@[nolint defsWithUnderscore]
abbrev TableA311 (F : Type*) [CommRing F] := TableOneIdem3D (dataA311 F)

/-- Explicit basis multiplication tables for `𝒜₃⁴`, `𝒜₃⁵`, `𝒜₃⁶`, `𝒜₃⁸`, `𝒜₃⁹`, `𝒜₃¹⁰`, and
`𝒜₃¹¹`. -/
theorem table2_oneIdem_basis_mul (F : Type*) [CommRing F] :
    ((⟨(0, 1, 0)⟩ : TableA34 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(0, 0, 1)⟩ : TableA34 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA34 F) * ⟨(0, 1, 0)⟩ = 0 ∧
      (⟨(1, 0, 0)⟩ : TableA34 F) * ⟨(0, 0, 1)⟩ = 0) ∧
    ((⟨(1, 0, 0)⟩ : TableA35 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
      (⟨(0, 0, 1)⟩ : TableA35 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(0, 1, 0)⟩ : TableA35 F) * ⟨(1, 0, 0)⟩ = 0 ∧
      (⟨(1, 0, 0)⟩ : TableA35 F) * ⟨(0, 0, 1)⟩ = 0) ∧
    ((⟨(1, 0, 0)⟩ : TableA36 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA36 F) * ⟨(0, 0, 1)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(0, 1, 0)⟩ : TableA36 F) * ⟨(1, 0, 0)⟩ = 0 ∧
      (⟨(0, 0, 1)⟩ : TableA36 F) * ⟨(1, 0, 0)⟩ = 0) ∧
    ((⟨(0, 1, 0)⟩ : TableA38 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
      (⟨(0, 0, 1)⟩ : TableA38 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA38 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA38 F) * ⟨(0, 0, 1)⟩ = 0) ∧
    ((⟨(0, 0, 1)⟩ : TableA39 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA39 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA39 F) * ⟨(0, 0, 1)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(0, 1, 0)⟩ : TableA39 F) * ⟨(1, 0, 0)⟩ = 0) ∧
    ((⟨(0, 1, 0)⟩ : TableA310 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
      (⟨(0, 0, 1)⟩ : TableA310 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA310 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA310 F) * ⟨(0, 0, 1)⟩ = ⟨(0, 0, 1)⟩) ∧
    ((⟨(0, 1, 0)⟩ : TableA311 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(0, 0, 1)⟩ : TableA311 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA311 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
      (⟨(1, 0, 0)⟩ : TableA311 F) * ⟨(0, 0, 1)⟩ = ⟨(0, 0, 1)⟩) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    ext <;> simp only [LinearMap.BilinAlg.mul_val, mulOneIdem3D_apply, LinearMap.BilinAlg.zero_val,
      Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add, mul_one] <;>
    simp [dataA34, dataA35, dataA36, dataA38, dataA39, dataA310, dataA311]

end Table2OneIdem

/-! ### 5. Table 2 — Remaining 3D Algebras (`𝒜₃⁷` and `𝒜₃¹²`) -/

section Table2A37AndA312

/-- Bilinear multiplication map for the 3D upper-triangular algebra `𝒜₃⁷`
(`e₁² = e₁`, `e₂² = e₂`, `n₁ e₁ = n₁`, `e₂ n₁ = n₁`). -/
@[nolint defsWithUnderscore]
def mulA37 (F : Type*) [CommRing F] :
    (F × F × F) →ₗ[F] (F × F × F) →ₗ[F] (F × F × F) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.1, x.2.1 * y.2.1, x.2.2 * y.1 + x.2.1 * y.2.2)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulA37 F`. -/
@[simp, grind =] theorem mulA37_apply {F : Type*} [CommRing F] (x y : F × F × F) :
    mulA37 F x y = (x.1 * y.1, x.2.1 * y.2.1, x.2.2 * y.1 + x.2.1 * y.2.2) := by rfl

/-- Associativity of `mulA37 F`. -/
theorem mulA37_isAssociative (F : Type*) [CommRing F] : LinearMap.IsAssociative (mulA37 F) := by
  intro _ _ _; ext <;> simp only [mulA37_apply] <;> ring

/-- Three-dimensional upper-triangular algebra `𝒜₃⁷`. -/
@[nolint defsWithUnderscore]
abbrev TableA37 (F : Type*) [CommRing F] := LinearMap.BilinAlg (mulA37 F)

/-- Associative ring structure on `TableA37 F`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableA37 {F : Type*} [CommRing F] : NonUnitalRing (TableA37 F) :=
  LinearMap.BilinAlg.nonUnitalRing (mulA37_isAssociative F)

/-- Semisimple subalgebra `F e₁ ⊕ F e₂` of `TableA37 F`. -/
@[nolint defsWithUnderscore]
def tableA37Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableA37 F) where
  carrier := {x | x.val.2.2 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' _ _ hx := by change _ * _ = 0; rw [hx, mul_zero]
  mul_mem' ha hb := by
    change (_ * _ : TableA37 F).val.2.2 = 0
    have ha' : (_ : TableA37 F).val.2.2 = 0 := ha
    have hb' : (_ : TableA37 F).val.2.2 = 0 := hb
    simp [ha', hb']

/-- Nilpotent ideal `F n₁` of `TableA37 F`. -/
@[nolint defsWithUnderscore]
def tableA37Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableA37 F) where
  carrier := {x | x.val.1 = 0 ∧ x.val.2.1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
    by change _ + _ = 0; rw [ha.2, hb.2, add_zero]⟩
  smul_mem' _ _ hx := ⟨by change _ * _ = 0; rw [hx.1, mul_zero],
    by change _ * _ = 0; rw [hx.2, mul_zero]⟩
  mul_mem' ha _ := ⟨by change _ * _ = 0; rw [ha.1, zero_mul],
    by change _ * _ = 0; rw [ha.2, zero_mul]⟩

/-- Membership characterization for `tableA37Semisimple`. -/
@[simp, grind =] theorem mem_tableA37Semisimple_iff {F : Type*} [CommRing F] {x : TableA37 F} :
    x ∈ tableA37Semisimple F ↔ x.val.2.2 = 0 := Iff.rfl

/-- Membership characterization for `tableA37Nil`. -/
@[simp, grind =] theorem mem_tableA37Nil_iff {F : Type*} [CommRing F] {x : TableA37 F} :
    x ∈ tableA37Nil F ↔ x.val.1 = 0 ∧ x.val.2.1 = 0 := Iff.rfl

/-- `TableA37 F` (`𝒜₃⁷`) has dimension `3`, satisfies `e₁² = e₁, e₂² = e₂, n₁ e₁ = n₁, e₂ n₁ = n₁`,
decomposes as `S ⊕ N` with `N` commutative two-sided nilpotent (`N² = 0`), satisfies existential
Condition (B) and Condition (A) (`+`), and satisfies both `IsPeirce2Case1Basis` and
`IsPeirce2Case2Basis` on `n₁` relative to `e₁, e₂`. -/
theorem tableA37_properties (F : Type*) [Field F] :
    Module.finrank F (TableA37 F) = 3 ∧
      ((⟨(1, 0, 0)⟩ : TableA37 F) * ⟨(1, 0, 0)⟩ = ⟨(1, 0, 0)⟩ ∧
        (⟨(0, 1, 0)⟩ : TableA37 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
        (⟨(0, 0, 1)⟩ : TableA37 F) * ⟨(1, 0, 0)⟩ = ⟨(0, 0, 1)⟩ ∧
        (⟨(0, 1, 0)⟩ : TableA37 F) * ⟨(0, 0, 1)⟩ = ⟨(0, 0, 1)⟩) ∧
      IsCompl (tableA37Semisimple F).toSubmodule (tableA37Nil F).toSubmodule ∧
      IsTwoSided (tableA37Nil F) ∧
      IsCommSubalg (tableA37Nil F) ∧
      IsNilpotentSubalg (tableA37Nil F) ∧
      SatisfiesExistentialConditionB (tableA37Semisimple F) (tableA37Nil F) ∧
      IsAlmostInnerRickart (tableA37Semisimple F) (tableA37Nil F) ∧
      IsPeirce2Case1Basis (tableA37Nil F) (⟨(1, 0, 0)⟩ : TableA37 F) ⟨(0, 1, 0)⟩
        (fun _ : Fin 1 ↦ ⟨(0, 0, 1)⟩) ∧
      IsPeirce2Case2Basis (tableA37Nil F) (⟨(1, 0, 0)⟩ : TableA37 F) ⟨(0, 1, 0)⟩
        (fun _ : Fin 1 ↦ ⟨(0, 0, 1)⟩) := by
  have hcompl := isCompl_of_decomp (S := tableA37Semisimple F) (N := tableA37Nil F)
    (fun x hS hN ↦ by
      rw [mem_tableA37Semisimple_iff] at hS; rw [mem_tableA37Nil_iff] at hN
      ext <;> simp [hS, hN.1, hN.2])
    (fun x ↦ ⟨⟨(x.val.1, x.val.2.1, 0)⟩, rfl, ⟨(0, 0, x.val.2.2)⟩, ⟨rfl, rfl⟩, by ext <;> simp⟩)
  have hN2 : IsTwoSided (tableA37Nil F) := by
    rw [isTwoSided_iff]; intro a x hx; rw [mem_tableA37Nil_iff] at hx ⊢
    exact ⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp [hx.1], by simp [hx.2]⟩⟩
  have hNmul0 : ∀ x ∈ tableA37Nil F, ∀ y ∈ tableA37Nil F, x * y = 0 := fun x hx y hy ↦ by
    rw [mem_tableA37Nil_iff] at hx hy; ext <;> simp [hx.1, hx.2, hy.1, hy.2]
  have hNcomm : IsCommSubalg (tableA37Nil F) := by
    rw [isCommSubalg_iff]; intro x hx y hy; rw [hNmul0 x hx y hy, hNmul0 y hy x hx]
  have hNnil : IsNilpotentSubalg (tableA37Nil F) := by
    rw [isNilpotentSubalg_iff]
    refine ⟨1, fun f hf ↦ ?_⟩
    rw [prodPow_succ, prodPow_zero]
    exact hNmul0 (f 0) (hf 0) (f 1) (hf 1)
  have hsq : sqSet (tableA37Semisimple F : Set (TableA37 F)) ∪
      sqSet (tableA37Nil F : Set (TableA37 F)) =
      {y : TableA37 F | ∃ c₁ c₂ : F, y = ⟨(c₁ * c₁, c₂ * c₂, 0)⟩} := by
    ext y
    simp only [Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_tableA37Semisimple_iff,
      mem_tableA37Nil_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a.val.1, a.val.2.1, by ext <;> simp [ha]⟩
      · exact ⟨0, 0, by ext <;> simp [ha.1, ha.2]⟩
    · rintro ⟨c₁, c₂, rfl⟩
      exact Or.inl ⟨⟨(c₁, c₂, 0)⟩, rfl, by ext <;> simp⟩
  have hEB : SatisfiesExistentialConditionB (tableA37Semisimple F) (tableA37Nil F) :=
    satisfiesExistentialConditionB_twoIdem
      (fun c₁ c₂ ↦ (⟨(c₁, c₂, 0)⟩ : TableA37 F)) (fun x ↦ x.val.1) (fun x ↦ x.val.2.1)
      ⟨rfl, rfl⟩ (fun _ _ ↦ rfl)
      (fun _ _ h1 h2 ↦ by rw [isIdempotentElem_iff]; ext <;> simp [h1, h2])
      hsq (fun _ _ _ ↦ ⟨by simp, by simp⟩) (fun _ _ _ _ ↦ by ext <;> simp)
      (fun x d₁ d₂ a h1 h2 ↦ by
        ext <;> simp only [LinearMap.BilinAlg.mul_val, mulA37_apply, LinearMap.BilinAlg.zero_val,
          Prod.fst_zero, Prod.snd_zero]
        · linear_combination a.val.1 * d₁ * x.val.1 * h1
        · linear_combination a.val.2.1 * d₂ * x.val.2.1 * h2
        · linear_combination
            (x.val.2.2 * d₁ * a.val.1 + x.val.2.1 * d₂ * a.val.2.2) * h1 +
            (a.val.2.1 * d₂ * x.val.2.2) * h2)
  have hpeirce := peirce2_both_cases_of_mul_eq_zero (p₁ := (⟨(1, 0, 0)⟩ : TableA37 F))
    (p₂ := ⟨(0, 1, 0)⟩) (b := fun _ : Fin 1 ↦ ⟨(0, 0, 1)⟩) hN2 hNmul0 (fun _ ↦ ⟨rfl, rfl⟩)
  exact ⟨by rw [(LinearMap.ofBilinAlg (mulA37 F)).finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self],
    ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp, by ext <;> simp⟩,
    hcompl, hN2, hNcomm, hNnil, hEB, hEB.isAlmostInnerRickart, hpeirce.1, hpeirce.2⟩

/-- `TableA37 F` (`𝒜₃⁷`) fails universal Condition (B), witnessed at `x = e₁ + e₂` and
idempotent `e = e₁ + n₁ ∉ tableA37Semisimple F`. -/
theorem not_satisfiesConditionB_tableA37 (F : Type*) [Field F] :
    ¬ SatisfiesConditionB (tableA37Semisimple F) (tableA37Nil F) := by
  rw [satisfiesConditionB_iff]
  intro hB
  have hid : IsIdempotentElem (⟨(1, 0, 1)⟩ : TableA37 F) := by
    rw [isIdempotentElem_iff]; ext <;> simp
  have heq :
      innerQuadAnn ({(⟨(1, 1, 0)⟩ : TableA37 F)} : Set (TableA37 F)) ∩
        (sqSet (tableA37Semisimple F : Set (TableA37 F)) ∪
          sqSet (tableA37Nil F : Set (TableA37 F))) =
      peirceCorner (⟨(1, 0, 1)⟩ : TableA37 F) ∩
        (sqSet (tableA37Semisimple F : Set (TableA37 F)) ∪
          sqSet (tableA37Nil F : Set (TableA37 F))) := by
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff_mul_eq hid,
      Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_tableA37Semisimple_iff,
      mem_tableA37Nil_iff]
    constructor
    · rintro ⟨hx, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa using congrArg (fun z : TableA37 F ↦ z.val.1) hx)
        have ha2 : a.val.2.1 = 0 := mul_self_eq_zero.mp (by
          simpa using congrArg (fun z : TableA37 F ↦ z.val.2.1) hx)
        have ha0 : a = 0 := by ext <;> simp [ha, ha1, ha2]
        subst ha0; exact ⟨⟨by simp, by simp⟩, Or.inl ⟨0, rfl, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha.1, ha.2]
        rw [ha0]; exact ⟨⟨by simp, by simp⟩, Or.inr ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
    · rintro ⟨⟨hyl, hyr⟩, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa [ha] using congrArg (fun z : TableA37 F ↦ z.val.2.2) hyl)
        have ha2 : a.val.2.1 = 0 := mul_self_eq_zero.mp (by
          simpa [ha] using congrArg (fun z : TableA37 F ↦ z.val.2.1) hyr)
        have ha0 : a = 0 := by ext <;> simp [ha, ha1, ha2]
        subst ha0; exact ⟨by simp, Or.inl ⟨0, rfl, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha.1, ha.2]
        rw [ha0]; exact ⟨by simp, Or.inr ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
  have hmem := hB ⟨(1, 1, 0)⟩ ⟨(1, 0, 1)⟩ hid heq
  rw [mem_tableA37Semisimple_iff] at hmem
  exact one_ne_zero hmem

/-- Bilinear multiplication map for the 3D commutative local algebra `𝒜₃¹² ≃ F[x]/(x³)`
(`e₁² = e₁`, `e₁ nᵢ = nᵢ e₁ = nᵢ`, `n₁² = n₂`). -/
@[nolint defsWithUnderscore]
def mulA312 (F : Type*) [CommRing F] :
    (F × F × F) →ₗ[F] (F × F × F) →ₗ[F] (F × F × F) where
  toFun x :=
    { toFun := fun y ↦
        (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2 + x.2.2 * y.1 + x.2.1 * y.2.1)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulA312 F`. -/
@[simp, grind =] theorem mulA312_apply {F : Type*} [CommRing F] (x y : F × F × F) :
    mulA312 F x y =
      (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2 + x.2.2 * y.1 + x.2.1 * y.2.1) := by
  rfl

/-- Associativity of `mulA312 F`. -/
theorem mulA312_isAssociative (F : Type*) [CommRing F] : LinearMap.IsAssociative (mulA312 F) := by
  intro _ _ _; ext <;> simp only [mulA312_apply] <;> ring

/-- Three-dimensional commutative local algebra `𝒜₃¹² ≃ F[x]/(x³)`. -/
@[nolint defsWithUnderscore]
abbrev TableA312 (F : Type*) [CommRing F] := LinearMap.BilinAlg (mulA312 F)

/-- Associative ring structure on `TableA312 F`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableA312 {F : Type*} [CommRing F] : NonUnitalRing (TableA312 F) :=
  LinearMap.BilinAlg.nonUnitalRing (mulA312_isAssociative F)

/-- Semisimple subalgebra `F e₁` of `TableA312 F`. -/
@[nolint defsWithUnderscore]
def tableA312Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableA312 F) where
  carrier := {x | x.val.2.1 = 0 ∧ x.val.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
    by change _ + _ = 0; rw [ha.2, hb.2, add_zero]⟩
  smul_mem' _ _ hx := ⟨by change _ * _ = 0; rw [hx.1, mul_zero],
    by change _ * _ = 0; rw [hx.2, mul_zero]⟩
  mul_mem' ha hb :=
    ⟨by change (_ * _ : TableA312 F).val.2.1 = 0; simp [ha.1, hb.1],
     by change (_ * _ : TableA312 F).val.2.2 = 0; simp [ha.1, ha.2, hb.1, hb.2]⟩

/-- Nilpotent ideal `F n₁ ⊕ F n₂` of `TableA312 F`. -/
@[nolint defsWithUnderscore]
def tableA312Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableA312 F) where
  carrier := {x | x.val.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' _ _ hx := by change _ * _ = 0; rw [hx, mul_zero]
  mul_mem' ha _ := by change _ * _ = 0; rw [ha, zero_mul]

/-- Membership characterization for `tableA312Semisimple`. -/
@[simp, grind =] theorem mem_tableA312Semisimple_iff {F : Type*} [CommRing F] {x : TableA312 F} :
    x ∈ tableA312Semisimple F ↔ x.val.2.1 = 0 ∧ x.val.2.2 = 0 := Iff.rfl

/-- Membership characterization for `tableA312Nil`. -/
@[simp, grind =] theorem mem_tableA312Nil_iff {F : Type*} [CommRing F] {x : TableA312 F} :
    x ∈ tableA312Nil F ↔ x.val.1 = 0 := Iff.rfl

/-- Over any field `F`, the only idempotents of `TableA312 F` (`F[x]/(x³)`) are `0` and `e₁`. -/
theorem tableA312_idempotent_eq_zero_or_e1 {F : Type*} [Field F] {e : TableA312 F}
    (he : IsIdempotentElem e) : e = 0 ∨ e = ⟨(1, 0, 0)⟩ := by
  have h0 : e.val.1 * e.val.1 = e.val.1 := by
    simpa using congrArg (fun z : TableA312 F ↦ z.val.1) he.eq
  have h1 : e.val.1 * e.val.2.1 + e.val.2.1 * e.val.1 = e.val.2.1 := by
    simpa using congrArg (fun z : TableA312 F ↦ z.val.2.1) he.eq
  have h2 : e.val.1 * e.val.2.2 + e.val.2.2 * e.val.1 + e.val.2.1 * e.val.2.1 = e.val.2.2 := by
    simpa using congrArg (fun z : TableA312 F ↦ z.val.2.2) he.eq
  rcases mul_eq_zero.mp (show e.val.1 * (e.val.1 - 1) = 0 by linear_combination h0) with hr | hr
  · left
    have hn1 : e.val.2.1 = 0 := by simpa [hr] using h1.symm
    have hn2 : e.val.2.2 = 0 := by simpa [hr, hn1] using h2.symm
    ext <;> simp [hr, hn1, hn2]
  · right
    have hr1 : e.val.1 = 1 := sub_eq_zero.mp hr
    have hn1 : e.val.2.1 = 0 := by linear_combination h1 - hr1 * (2 * e.val.2.1)
    have hn2 : e.val.2.2 = 0 := by linear_combination h2 - hr1 * (2 * e.val.2.2) - hn1 * e.val.2.1
    ext <;> simp [hr1, hn1, hn2]

/-- `TableA312 F` (`𝒜₃¹²`) has dimension `3`, satisfies `e₁² = e₁, e₁ nᵢ = nᵢ e₁ = nᵢ, n₁² = n₂`,
decomposes as `S ⊕ N` with `S` one-dimensional simple and `N` a commutative two-sided nilpotent
ideal (`m = 2`), and is NOT almost inner Rickart (`-`) over any field `F`. -/
theorem tableA312_properties (F : Type*) [Field F] :
    Module.finrank F (TableA312 F) = 3 ∧
      ((⟨(1, 0, 0)⟩ : TableA312 F) * ⟨(1, 0, 0)⟩ = ⟨(1, 0, 0)⟩ ∧
        (⟨(1, 0, 0)⟩ : TableA312 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 1, 0)⟩ ∧
        (⟨(1, 0, 0)⟩ : TableA312 F) * ⟨(0, 0, 1)⟩ = ⟨(0, 0, 1)⟩ ∧
        (⟨(0, 1, 0)⟩ : TableA312 F) * ⟨(0, 1, 0)⟩ = ⟨(0, 0, 1)⟩) ∧
      IsCompl (tableA312Semisimple F).toSubmodule (tableA312Nil F).toSubmodule ∧
      IsSimpleOneDimAlg F (tableA312Semisimple F) ∧
      IsTwoSided (tableA312Nil F) ∧
      IsCommSubalg (tableA312Nil F) ∧
      IsNilpotentSubalg (tableA312Nil F) ∧
      ¬ IsAlmostInnerRickart (tableA312Semisimple F) (tableA312Nil F) := by
  have hcompl := isCompl_of_decomp (S := tableA312Semisimple F) (N := tableA312Nil F)
    (fun x hS hN ↦ by
      rw [mem_tableA312Semisimple_iff] at hS; rw [mem_tableA312Nil_iff] at hN
      ext <;> simp [hS.1, hS.2, hN])
    (fun x ↦ ⟨⟨(x.val.1, 0, 0)⟩, ⟨rfl, rfl⟩, ⟨(0, x.val.2.1, x.val.2.2)⟩, rfl, by ext <;> simp⟩)
  let eS : tableA312Semisimple F ≃ₗ[F] F :=
    { toFun := fun x ↦ x.1.val.1, invFun := fun c ↦ ⟨⟨(c, 0, 0)⟩, ⟨rfl, rfl⟩⟩,
      left_inv := fun x ↦ Subtype.ext (by
        have h := mem_tableA312Semisimple_iff.mp x.2; ext <;> simp [h.1, h.2]),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS : IsSimpleOneDimAlg F (tableA312Semisimple F) := by
    rw [isSimpleOneDimAlg_iff]
    refine ⟨by rw [eS.finrank_eq, Module.finrank_self], ⟨⟨(1, 0, 0)⟩, ⟨rfl, rfl⟩⟩,
      ⟨⟨(1, 0, 0)⟩, ⟨rfl, rfl⟩⟩, fun h ↦ ?_⟩
    have h1 : (((⟨(1, 0, 0)⟩ : TableA312 F) * ⟨(1, 0, 0)⟩).val.1) = 0 :=
      congrArg (fun z : tableA312Semisimple F ↦ z.1.val.1) h
    simp only [LinearMap.BilinAlg.mul_val, mulA312_apply, mul_one, one_ne_zero] at h1
  have hN2 : IsTwoSided (tableA312Nil F) := by
    rw [isTwoSided_iff]; intro a x hx; rw [mem_tableA312Nil_iff] at hx ⊢
    exact ⟨by simp [hx], by simp [hx]⟩
  have hNcomm : IsCommSubalg (tableA312Nil F) := by
    rw [isCommSubalg_iff]; intro x _ y _; ext <;> simp [mul_comm, add_comm]
  have hNnil : IsNilpotentSubalg (tableA312Nil F) := by
    rw [isNilpotentSubalg_iff]
    refine ⟨2, fun f hf ↦ ?_⟩
    rw [prodPow_succ, prodPow_succ, prodPow_zero]
    ext <;> simp [mem_tableA312Nil_iff.mp (hf 0), mem_tableA312Nil_iff.mp (hf 1),
      mem_tableA312Nil_iff.mp (hf 2)]
  have hnotA : ¬ IsAlmostInnerRickart (tableA312Semisimple F) (tableA312Nil F) := by
    intro hA
    obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA ⟨(0, 1, 0)⟩
    rcases tableA312_idempotent_eq_zero_or_e1 he_id with rfl | rfl
    · have hn2 : (⟨(0, 0, 1)⟩ : TableA312 F) ∈ peirceCorner (0 : TableA312 F) := by
        have hm : (⟨(0, 0, 1)⟩ : TableA312 F) ∈ peirceCorner (0 : TableA312 F) ∩
            (sqSet (tableA312Semisimple F : Set (TableA312 F)) ∪
              sqSet (tableA312Nil F : Set (TableA312 F))) := by
          rw [← heq]
          exact ⟨by rw [mem_innerQuadAnn_singleton_iff]; ext <;> simp,
            Set.mem_union_right _
              (mem_sqSet_iff.mpr ⟨⟨(0, 1, 0)⟩, rfl, by ext <;> simp⟩)⟩
        exact hm.1
      obtain ⟨_, ha⟩ := mem_peirceCorner_iff.mp hn2
      have h01 := congrArg (fun z : TableA312 F ↦ z.val.2.2) ha
      simp only [zero_mul, LinearMap.BilinAlg.zero_val, Prod.snd_zero, zero_ne_one] at h01
    · have he1 : (⟨(1, 0, 0)⟩ : TableA312 F) ∈
          innerQuadAnn ({(⟨(0, 1, 0)⟩ : TableA312 F)} : Set (TableA312 F)) := by
        have hm : (⟨(1, 0, 0)⟩ : TableA312 F) ∈
            innerQuadAnn ({(⟨(0, 1, 0)⟩ : TableA312 F)} : Set (TableA312 F)) ∩
              (sqSet (tableA312Semisimple F : Set (TableA312 F)) ∪
                sqSet (tableA312Nil F : Set (TableA312 F))) := by
          rw [heq]
          exact ⟨mem_peirceCorner_iff.mpr ⟨⟨(1, 0, 0)⟩, by ext <;> simp⟩,
            Set.mem_union_left _
              (mem_sqSet_iff.mpr ⟨⟨(1, 0, 0)⟩, ⟨rfl, rfl⟩, by ext <;> simp⟩)⟩
        exact hm.1
      have h01 := congrArg (fun z : TableA312 F ↦ z.val.2.2)
        (mem_innerQuadAnn_singleton_iff.mp he1)
      simp only [LinearMap.BilinAlg.mul_val, mulA312_apply, mul_zero, add_zero, mul_one,
        LinearMap.BilinAlg.zero_val, Prod.snd_zero, zero_add] at h01
      exact one_ne_zero h01
  exact ⟨by rw [(LinearMap.ofBilinAlg (mulA312 F)).finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self],
    ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp, by ext <;> simp⟩,
    hcompl, hS, hN2, hNcomm, hNnil, hnotA⟩

/-- Complete complex verdicts for all rows of the three-dimensional classification table
(`𝒜₃¹`, `𝒜₃²(α)` for `α ≠ -1`, `𝒜₃²(-1)`, `𝒜₃³`, `𝒜₃⁴`, `𝒜₃⁵`, `𝒜₃⁶`, `𝒜₃⁷`, `𝒜₃⁸`, `𝒜₃⁹`,
`𝒜₃¹⁰`, `𝒜₃¹¹`, and `𝒜₃¹²`). -/
theorem table2_complex :
    (¬ IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℂ (TableA3NilParam (1 : ℂ))) ⊤) ∧
      (∀ α : ℂ, α ≠ -1 →
        ¬ IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℂ (TableA3NilParam α)) ⊤) ∧
      IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℂ (TableA3NilParam (-1 : ℂ))) ⊤ ∧
      (¬ IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℂ (TableA33 ℂ)) ⊤) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA34 ℂ)) (oneIdem3DNil (dataA34 ℂ)) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA35 ℂ)) (oneIdem3DNil (dataA35 ℂ)) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA36 ℂ)) (oneIdem3DNil (dataA36 ℂ)) ∧
      IsAlmostInnerRickart (tableA37Semisimple ℂ) (tableA37Nil ℂ) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA38 ℂ)) (oneIdem3DNil (dataA38 ℂ)) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA39 ℂ)) (oneIdem3DNil (dataA39 ℂ)) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA310 ℂ)) (oneIdem3DNil (dataA310 ℂ)) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA311 ℂ)) (oneIdem3DNil (dataA311 ℂ)) ∧
      ¬ IsAlmostInnerRickart (tableA312Semisimple ℂ) (tableA312Nil ℂ) := by
  refine ⟨?_, fun α hα ↦ ?_, (tableA3NilParam_properties (-1 : ℂ)).2.2.2.mpr rfl,
    (tableA33_properties ℂ).2.2.2,
    (tableOneIdem3D_properties (dataA34 ℂ)).2.2.2.2.2.2.2,
    (tableOneIdem3D_properties (dataA35 ℂ)).2.2.2.2.2.2.2,
    (tableOneIdem3D_properties (dataA36 ℂ)).2.2.2.2.2.2.2,
    (tableA37_properties ℂ).2.2.2.2.2.2.2.1,
    (tableOneIdem3D_properties (dataA38 ℂ)).2.2.2.2.2.2.2,
    (tableOneIdem3D_properties (dataA39 ℂ)).2.2.2.2.2.2.2,
    (tableOneIdem3D_properties (dataA310 ℂ)).2.2.2.2.2.2.2,
    (tableOneIdem3D_properties (dataA311 ℂ)).2.2.2.2.2.2.2,
    (tableA312_properties ℂ).2.2.2.2.2.2.2⟩
  · rw [(tableA3NilParam_properties (1 : ℂ)).2.2.2]; norm_num
  · rwa [(tableA3NilParam_properties α).2.2.2]

end Table2A37AndA312

/-! ### 6. Concrete Non-Isomorphic Almost Inner Rickart Pairs (`As₄¹⁹` & Jordan Pairs) -/

section ConcreteJordanPairs

/-- Explicit `F`-linear Jordan algebra isomorphism between `𝒜₂²` and `𝒜₂³`. -/
@[nolint defsWithUnderscore]
def tableA22A23JordanEquiv (F : Type*) [CommRing F] [Invertible (2 : F)] :
    NormSymAlg F (TableA22 F) ≃ₙₐ[F] NormSymAlg F (TableA23 F) where
  toFun x := NormSymAlg.toNormSym F ⟨(NormSymAlg.ofNormSym x).val⟩
  invFun y := NormSymAlg.toNormSym F ⟨(NormSymAlg.ofNormSym y).val⟩
  left_inv x := by apply NormSymAlg.ext; ext <;> simp
  right_inv y := by apply NormSymAlg.ext; ext <;> simp
  map_mul' x y := by
    apply NormSymAlg.ext
    simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_mul]
    ext <;> simp only [LinearMap.BilinAlg.smul_val, LinearMap.BilinAlg.add_val,
      LinearMap.BilinAlg.mul_val, mulOneIdem2D_apply, boolCoeff_true, boolCoeff_false,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
  map_add' _ _ := by apply NormSymAlg.ext; ext <;> simp
  map_smul' _ _ := by apply NormSymAlg.ext; ext <;> simp

/-- `𝒜₂²` and `𝒜₂³` are non-isomorphic almost inner Rickart associative algebras whose symmetrized
Jordan algebras are isomorphic. -/
theorem tableA22_tableA23_jordan_pair (F : Type*) [Field F] [Invertible (2 : F)] :
    IsAlmostInnerRickart (oneIdem2DSemisimple F true false) (oneIdem2DNil F true false) ∧
      IsAlmostInnerRickart (oneIdem2DSemisimple F false true) (oneIdem2DNil F false true) ∧
      ¬ Nonempty (TableA22 F ≃ₙₐ[F] TableA23 F) ∧
      Nonempty (NormSymAlg F (TableA22 F) ≃ₙₐ[F] NormSymAlg F (TableA23 F)) := by
  refine ⟨(tableOneIdem2D_properties F true false).2.2.2.2.2.2,
    (tableOneIdem2D_properties F false true).2.2.2.2.2.2, ?_, ⟨tableA22A23JordanEquiv F⟩⟩
  rintro ⟨φ⟩
  have hsq : ∀ x : TableA22 F, x * x = 0 → ∀ z : TableA22 F, x * z = 0 := by
    intro x hx z
    have hx1 : x.val.1 = 0 := mul_self_eq_zero.mp (by
      simpa using congrArg (fun w : TableA22 F ↦ w.val.1) hx)
    ext <;> simp [hx1]
  have hn1_sq : (⟨(0, 1)⟩ : TableA23 F) * ⟨(0, 1)⟩ = 0 := by ext <;> simp
  have hpre_sq : φ.symm ⟨(0, 1)⟩ * φ.symm ⟨(0, 1)⟩ = 0 := by
    rw [← map_mul, hn1_sq, map_zero]
  have hprod0 := hsq (φ.symm ⟨(0, 1)⟩) hpre_sq (φ.symm ⟨(1, 0)⟩)
  have himg : (⟨(0, 1)⟩ : TableA23 F) * ⟨(1, 0)⟩ = 0 := by
    have := congrArg φ hprod0
    simpa [map_mul, map_zero] using this
  have h10 := congrArg (fun w : TableA23 F ↦ w.val.2) himg
  simp only [LinearMap.BilinAlg.mul_val, mulOneIdem2D_apply, boolCoeff_false, boolCoeff_true,
    zero_mul, mul_zero, one_mul, zero_add, LinearMap.BilinAlg.zero_val, Prod.snd_zero,
    one_ne_zero] at h10

/-- Explicit `F`-linear Jordan algebra isomorphism between `𝒜₃⁴` and `𝒜₃⁶`. -/
@[nolint defsWithUnderscore]
def tableA34A36JordanEquiv (F : Type*) [CommRing F] [Invertible (2 : F)] :
    NormSymAlg F (TableA34 F) ≃ₙₐ[F] NormSymAlg F (TableA36 F) where
  toFun x := NormSymAlg.toNormSym F ⟨(NormSymAlg.ofNormSym x).val⟩
  invFun y := NormSymAlg.toNormSym F ⟨(NormSymAlg.ofNormSym y).val⟩
  left_inv x := by apply NormSymAlg.ext; ext <;> simp
  right_inv y := by apply NormSymAlg.ext; ext <;> simp
  map_mul' x y := by
    apply NormSymAlg.ext
    simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_mul]
    ext <;> simp only [LinearMap.BilinAlg.smul_val, LinearMap.BilinAlg.add_val,
      LinearMap.BilinAlg.mul_val, mulOneIdem3D_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] <;> simp [dataA34, dataA36]; ring
  map_add' _ _ := by apply NormSymAlg.ext; ext <;> simp
  map_smul' _ _ := by apply NormSymAlg.ext; ext <;> simp

/-- `𝒜₃⁴` and `𝒜₃⁶` are non-isomorphic almost inner Rickart associative algebras whose symmetrized
Jordan algebras are isomorphic. -/
theorem tableA34_tableA36_jordan_pair (F : Type*) [Field F] [Invertible (2 : F)] :
    IsAlmostInnerRickart (oneIdem3DSemisimple (dataA34 F)) (oneIdem3DNil (dataA34 F)) ∧
      IsAlmostInnerRickart (oneIdem3DSemisimple (dataA36 F)) (oneIdem3DNil (dataA36 F)) ∧
      ¬ Nonempty (TableA34 F ≃ₙₐ[F] TableA36 F) ∧
      Nonempty (NormSymAlg F (TableA34 F) ≃ₙₐ[F] NormSymAlg F (TableA36 F)) := by
  refine ⟨(tableOneIdem3D_properties (dataA34 F)).2.2.2.2.2.2.2,
    (tableOneIdem3D_properties (dataA36 F)).2.2.2.2.2.2.2, ?_, ⟨tableA34A36JordanEquiv F⟩⟩
  rintro ⟨φ⟩
  have hsq : ∀ x : TableA34 F, x * x = 0 → ∀ z : TableA34 F, z * x = 0 := by
    intro x hx z
    have hx1 : x.val.1 = 0 := mul_self_eq_zero.mp (by
      simpa using congrArg (fun w : TableA34 F ↦ w.val.1) hx)
    ext <;> simp only [LinearMap.BilinAlg.mul_val, mulOneIdem3D_apply, LinearMap.BilinAlg.zero_val,
      Prod.fst_zero, Prod.snd_zero, hx1, mul_zero, add_zero] <;> simp [dataA34]
  have hn1_sq : (⟨(0, 1, 0)⟩ : TableA36 F) * ⟨(0, 1, 0)⟩ = 0 := by
    ext <;> simp [LinearMap.BilinAlg.mul_val, mulOneIdem3D_apply]
  have hpre_sq : φ.symm ⟨(0, 1, 0)⟩ * φ.symm ⟨(0, 1, 0)⟩ = 0 := by
    rw [← map_mul, hn1_sq, map_zero]
  have hprod0 := hsq (φ.symm ⟨(0, 1, 0)⟩) hpre_sq (φ.symm ⟨(1, 0, 0)⟩)
  have himg : (⟨(1, 0, 0)⟩ : TableA36 F) * ⟨(0, 1, 0)⟩ = 0 := by
    have := congrArg φ hprod0
    simpa [map_mul, map_zero] using this
  have h10 : ((⟨(1, 0, 0)⟩ : TableA36 F) * ⟨(0, 1, 0)⟩).val.2.2 = (0 : F) :=
    congrArg (fun w : TableA36 F ↦ w.val.2.2) himg
  rw [LinearMap.BilinAlg.mul_val, mulOneIdem3D_apply] at h10
  have h10' : ((dataA36 F).l21 * 1 + (dataA36 F).l22 * 0) * 1 +
      ((dataA36 F).r21 * 0 + (dataA36 F).r22 * 0) * 0 = (0 : F) := h10
  simp only [dataA36, mul_one, mul_zero, add_zero] at h10'
  exact one_ne_zero h10'

/-- Bilinear multiplication map for the 4D associative algebra `As₄¹⁹`
(`e₁² = e₁`, `e₂² = e₂`, `n₁ e₁ = n₁`, `e₂ n₁ = n₁`, `n₂ e₁ = n₂`). -/
@[nolint defsWithUnderscore]
def mulAs419 (F : Type*) [CommRing F] :
    (F × F × F × F) →ₗ[F] (F × F × F × F) →ₗ[F] (F × F × F × F) where
  toFun x :=
    { toFun := fun y ↦
        (x.1 * y.1, x.2.1 * y.2.1, x.2.2.1 * y.1 + x.2.1 * y.2.2.1, x.2.2.2 * y.1)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulAs419 F`. -/
@[simp, grind =] theorem mulAs419_apply {F : Type*} [CommRing F] (x y : F × F × F × F) :
    mulAs419 F x y =
      (x.1 * y.1, x.2.1 * y.2.1, x.2.2.1 * y.1 + x.2.1 * y.2.2.1, x.2.2.2 * y.1) := by rfl

/-- Associativity of `mulAs419 F`. -/
theorem mulAs419_isAssociative (F : Type*) [CommRing F] :
    LinearMap.IsAssociative (mulAs419 F) := by
  intro _ _ _; ext <;> simp only [mulAs419_apply] <;> ring

/-- Four-dimensional associative algebra `As₄¹⁹` (`𝒜₂` in the 4D Remark, whose opposite realizes
`As₄²⁰`). -/
@[nolint defsWithUnderscore]
abbrev TableAs419 (F : Type*) [CommRing F] := LinearMap.BilinAlg (mulAs419 F)

/-- Associative ring structure on `TableAs419 F`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingTableAs419 {F : Type*} [CommRing F] : NonUnitalRing (TableAs419 F) :=
  LinearMap.BilinAlg.nonUnitalRing (mulAs419_isAssociative F)

/-- Semisimple subalgebra `F e₁ ⊕ F e₂` of `TableAs419 F`. -/
@[nolint defsWithUnderscore]
def tableAs419Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableAs419 F) where
  carrier := {x | x.val.2.2.1 = 0 ∧ x.val.2.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
    by change _ + _ = 0; rw [ha.2, hb.2, add_zero]⟩
  smul_mem' _ _ hx := ⟨by change _ * _ = 0; rw [hx.1, mul_zero],
    by change _ * _ = 0; rw [hx.2, mul_zero]⟩
  mul_mem' ha hb :=
    ⟨by change (_ * _ : TableAs419 F).val.2.2.1 = 0; simp [ha.1, hb.1],
     by change (_ * _ : TableAs419 F).val.2.2.2 = 0; simp [ha.2]⟩

/-- Nilpotent ideal `F n₁ ⊕ F n₂` of `TableAs419 F`. -/
@[nolint defsWithUnderscore]
def tableAs419Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableAs419 F) where
  carrier := {x | x.val.1 = 0 ∧ x.val.2.1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
    by change _ + _ = 0; rw [ha.2, hb.2, add_zero]⟩
  smul_mem' _ _ hx := ⟨by change _ * _ = 0; rw [hx.1, mul_zero],
    by change _ * _ = 0; rw [hx.2, mul_zero]⟩
  mul_mem' ha _ := ⟨by change _ * _ = 0; rw [ha.1, zero_mul],
    by change _ * _ = 0; rw [ha.2, zero_mul]⟩

/-- Membership characterization for `tableAs419Semisimple`. -/
@[simp, grind =] theorem mem_tableAs419Semisimple_iff {F : Type*} [CommRing F]
    {x : TableAs419 F} : x ∈ tableAs419Semisimple F ↔ x.val.2.2.1 = 0 ∧ x.val.2.2.2 = 0 :=
  Iff.rfl

/-- Membership characterization for `tableAs419Nil`. -/
@[simp, grind =] theorem mem_tableAs419Nil_iff {F : Type*} [CommRing F] {x : TableAs419 F} :
    x ∈ tableAs419Nil F ↔ x.val.1 = 0 ∧ x.val.2.1 = 0 := Iff.rfl

/-- `As₄¹⁹` and its opposite algebra `(As₄¹⁹)ᵐᵒᵖ` (`As₄²⁰`) are non-isomorphic four-dimensional
almost inner Rickart associative algebras whose symmetrized Jordan algebras are isomorphic. -/
theorem tableAs419_opposite_jordan_pair (F : Type*) [Field F] [Invertible (2 : F)] :
    IsAlmostInnerRickart (tableAs419Semisimple F) (tableAs419Nil F) ∧
      IsAlmostInnerRickart (nonUnitalOpSubalgebra (tableAs419Semisimple F))
        (nonUnitalOpSubalgebra (tableAs419Nil F)) ∧
      ¬ Nonempty (TableAs419 F ≃ₙₐ[F] (TableAs419 F)ᵐᵒᵖ) ∧
      Nonempty (NormSymAlg F (TableAs419 F) ≃ₙₐ[F] NormSymAlg F (TableAs419 F)ᵐᵒᵖ) := by
  have hsq : sqSet (tableAs419Semisimple F : Set (TableAs419 F)) ∪
      sqSet (tableAs419Nil F : Set (TableAs419 F)) =
      {y : TableAs419 F | ∃ c₁ c₂ : F, y = ⟨(c₁ * c₁, c₂ * c₂, 0, 0)⟩} := by
    ext y
    simp only [Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_tableAs419Semisimple_iff,
      mem_tableAs419Nil_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a.val.1, a.val.2.1, by ext <;> simp [ha.1, ha.2]⟩
      · exact ⟨0, 0, by ext <;> simp [ha.1, ha.2]⟩
    · rintro ⟨c₁, c₂, rfl⟩
      exact Or.inl ⟨⟨(c₁, c₂, 0, 0)⟩, ⟨rfl, rfl⟩, by ext <;> simp⟩
  have hEB : SatisfiesExistentialConditionB (tableAs419Semisimple F) (tableAs419Nil F) :=
    satisfiesExistentialConditionB_twoIdem
      (fun c₁ c₂ ↦ (⟨(c₁, c₂, 0, 0)⟩ : TableAs419 F)) (fun x ↦ x.val.1) (fun x ↦ x.val.2.1)
      ⟨rfl, rfl⟩ (fun _ _ ↦ ⟨rfl, rfl⟩)
      (fun _ _ h1 h2 ↦ by rw [isIdempotentElem_iff]; ext <;> simp [h1, h2])
      hsq (fun _ _ _ ↦ ⟨by simp, by simp⟩) (fun _ _ _ _ ↦ by ext <;> simp)
      (fun x d₁ d₂ a h1 h2 ↦ by
        ext <;> simp only [LinearMap.BilinAlg.mul_val, mulAs419_apply,
          LinearMap.BilinAlg.zero_val, Prod.fst_zero, Prod.snd_zero]
        · linear_combination a.val.1 * d₁ * x.val.1 * h1
        · linear_combination a.val.2.1 * d₂ * x.val.2.1 * h2
        · linear_combination
            (x.val.2.2.1 * d₁ * a.val.1 + x.val.2.1 * d₂ * a.val.2.2.1) * h1 +
            (a.val.2.1 * d₂ * x.val.2.2.1) * h2
        · linear_combination (x.val.2.2.2 * d₁ * a.val.1) * h1)
  have hA := hEB.isAlmostInnerRickart
  have hAop := (isAlmostInnerRickart_nonUnital_mulOpposite_iff
    (tableAs419Semisimple F) (tableAs419Nil F)).mpr hA
  refine ⟨hA, hAop, ?_, ⟨normSymMulOppositeEquiv F (TableAs419 F)⟩⟩
  rintro ⟨φ⟩
  have hright : ∀ x : TableAs419 F, x * ⟨(1, 1, 0, 0)⟩ = x := fun x ↦ by ext <;> simp
  let u : TableAs419 F := MulOpposite.unop (φ ⟨(1, 1, 0, 0)⟩)
  have hleft_u : ∀ y : TableAs419 F, u * y = y := by
    intro y
    have hmul : φ (φ.symm (MulOpposite.op y) * ⟨(1, 1, 0, 0)⟩) = MulOpposite.op y := by
      rw [hright, φ.apply_symm_apply]
    rw [map_mul, φ.apply_symm_apply] at hmul
    simpa [u, MulOpposite.unop_mul] using congrArg MulOpposite.unop hmul
  have h01 := congrArg (fun z : TableAs419 F ↦ z.val.2.2.2) (hleft_u ⟨(0, 0, 0, 1)⟩)
  simp only [LinearMap.BilinAlg.mul_val, mulAs419_apply, mul_zero] at h01
  exact one_ne_zero h01.symm

/-- Complex specialization of all three concrete Jordan-isomorphic non-isomorphic pairs:
`(𝒜₂², 𝒜₂³)`, `(𝒜₃⁴, 𝒜₃⁶)`, and `(As₄¹⁹, (As₄¹⁹)ᵐᵒᵖ)`. -/
theorem example4_complex_pairs :
    (¬ Nonempty (TableA22 ℂ ≃ₙₐ[ℂ] TableA23 ℂ) ∧
      Nonempty (NormSymAlg ℂ (TableA22 ℂ) ≃ₙₐ[ℂ] NormSymAlg ℂ (TableA23 ℂ))) ∧
    (¬ Nonempty (TableA34 ℂ ≃ₙₐ[ℂ] TableA36 ℂ) ∧
      Nonempty (NormSymAlg ℂ (TableA34 ℂ) ≃ₙₐ[ℂ] NormSymAlg ℂ (TableA36 ℂ))) ∧
    (¬ Nonempty (TableAs419 ℂ ≃ₙₐ[ℂ] (TableAs419 ℂ)ᵐᵒᵖ) ∧
      Nonempty (NormSymAlg ℂ (TableAs419 ℂ) ≃ₙₐ[ℂ] NormSymAlg ℂ (TableAs419 ℂ)ᵐᵒᵖ)) :=
  ⟨⟨(tableA22_tableA23_jordan_pair ℂ).2.2.1, (tableA22_tableA23_jordan_pair ℂ).2.2.2⟩,
    ⟨(tableA34_tableA36_jordan_pair ℂ).2.2.1, (tableA34_tableA36_jordan_pair ℂ).2.2.2⟩,
    ⟨(tableAs419_opposite_jordan_pair ℂ).2.2.1, (tableAs419_opposite_jordan_pair ℂ).2.2.2⟩⟩

end ConcreteJordanPairs

end Papers.arxiv_2310_11519
