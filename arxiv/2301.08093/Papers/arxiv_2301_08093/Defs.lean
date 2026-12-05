module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Aziz, Arindam Ghosh, Om Prakash, "Some
   generalized Jordan maps on triangular rings force additivity", arXiv:2301.08093,
   https://arxiv.org/abs/2301.08093. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.TriangularRing.JordanDerivation

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 1: Introduction, Triangular Rings, and Functional Equations on Rings

This module formalizes Section 1 (Introduction and Definition 1.1) of Sk Aziz, Arindam Ghosh,
and Om Prakash, *"Some generalized Jordan maps on triangular rings force additivity"*
(`arXiv:2301.08093`):

- **Additive maps and ring maps (`IsAdditiveMap`, `IsJordanDerivationMap`,
  `IsGeneralizedJordanDerivationWith`, `IsGeneralizedJordanDerivation`, `IsLeftCentralizerMap`,
  `IsRightCentralizerMap`, `IsTwoSidedCentralizerMap`, `IsMNDerivation`)**: functional equations
  from Section 1 (lines 69–116) together with bridges to `AddMonoidHom` and the canonical
  `PaperLib` predicates `Ring.IsDerivation`, `Ring.IsJordanDerivation`,
  `Ring.IsLeftCentralizer`, `Ring.IsRightCentralizer`, and `Ring.IsCentralizer`, including the
  paper's remark (line 90) that an `(1, 1)`-derivation on a `2`-torsion-free ring is a derivation.
- **`n`-torsion-freeness (`IsNTorsionFree`)**: definition (line 92), equivalence with
  `IsTwoTorsionFree` at `n = 2`, divisor inheritance, and the arithmetic parity lemma showing that
  `m * n * (m + n)` is always even and therefore any `m * n * (m + n)`-torsion-free additive group
  is automatically `2`-, `m`-, `n`-, `(m + n)`-, `(2 * m)`-, and `(2 * n)`-torsion-free.
- **Prime and semi-prime rings (`IsElementwisePrimeRing`, `IsElementwiseSemiprimeRing`)**:
  elementwise definitions (line 105), equivalence with `IsSemiprimeRing`, proof that every prime
  ring is semi-prime (`IsElementwisePrimeRing.isElementwiseSemiprimeRing`), and proof that the
  converse fails (`isElementwiseSemiprimeRing_prod_int`, `not_isElementwisePrimeRing_prod_int`).
- **Triangular rings and Peirce corners (`IsTriangularBimodule`, `IsRightFaithfulRing`,
  `IsLeftFaithfulRing`, `T11`, `T12`, `T22`)**: Definition 1.1 (`\label{def1}`, lines 122–151) on
  the canonical carrier `FormalTriangular A B M`, equivalence with `FaithfulSMul` and
  `IsNondegenerateSMul`, Peirce corner subsets $\mathcal{T}_{11}, \mathcal{T}_{12},
  \mathcal{T}_{22}$ and their orthogonality relations $t_{ij} t_{kl} = 0$ ($j \ne k$), and
  coordinate-annihilation criteria used across Sections 2–4.
- **Non-unital integer-multiple rings (`MultiplesInt`, `EvenInt`, `ThreeInt`)**: the concrete
  non-unital rings $2\mathbb{Z}$ and $3\mathbb{Z}$ and the $(2\mathbb{Z}, 3\mathbb{Z})$-bimodule
  $\mathbb{Z}$ underlying $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ in Example 2.7 and
  Example 3.8.

## Main declarations

- `Papers.arxiv_2301_08093.IsAdditiveMap`,
  `Papers.arxiv_2301_08093.IsJordanDerivationMap`,
  `Papers.arxiv_2301_08093.IsGeneralizedJordanDerivationWith`,
  `Papers.arxiv_2301_08093.IsGeneralizedJordanDerivation`.
- `Papers.arxiv_2301_08093.IsLeftCentralizerMap`,
  `Papers.arxiv_2301_08093.IsRightCentralizerMap`,
  `Papers.arxiv_2301_08093.IsTwoSidedCentralizerMap`,
  `Papers.arxiv_2301_08093.IsMNDerivation`,
  `Papers.arxiv_2301_08093.isMNDerivation_one_one_iff_isDerivation`.
- `Papers.arxiv_2301_08093.IsNTorsionFree`,
  `Papers.arxiv_2301_08093.IsElementwisePrimeRing`,
  `Papers.arxiv_2301_08093.IsElementwiseSemiprimeRing`.
- `Papers.arxiv_2301_08093.IsTriangularBimodule`,
  `Papers.arxiv_2301_08093.IsRightFaithfulRing`,
  `Papers.arxiv_2301_08093.IsLeftFaithfulRing`,
  `Papers.arxiv_2301_08093.T11`, `Papers.arxiv_2301_08093.T12`,
  `Papers.arxiv_2301_08093.T22`.
- `Papers.arxiv_2301_08093.MultiplesInt`,
  `Papers.arxiv_2301_08093.EvenInt`,
  `Papers.arxiv_2301_08093.ThreeInt`.
-/

public section

namespace Papers.arxiv_2301_08093

open MulOpposite PaperLib _root_.FormalTriangular PaperLib.FormalTriangular

/-! ### 1. Additive maps, Jordan derivations, centralizers, and `(m, n)`-derivations -/

/-- A map `f : R → S` is *additive* (`main.tex` lines 69–73) if `f (a + b) = f a + f b` for all
`a, b : R`. -/
def IsAdditiveMap {R S : Type*} [Add R] [Add S] (f : R → S) : Prop :=
  ∀ a b : R, f (a + b) = f a + f b

/-- Definitional unfolding of `IsAdditiveMap`. -/
theorem isAdditiveMap_def {R S : Type*} [Add R] [Add S] (f : R → S) :
    IsAdditiveMap f = ∀ a b : R, f (a + b) = f a + f b := by rfl

/-- Characterization of `IsAdditiveMap`. -/
@[simp, grind =]
theorem isAdditiveMap_iff {R S : Type*} [Add R] [Add S] {f : R → S} :
    IsAdditiveMap f ↔ ∀ a b : R, f (a + b) = f a + f b := by rfl

/-- Every additive map into a left-cancellative additive monoid sends `0` to `0`. -/
theorem IsAdditiveMap.map_zero {R S : Type*} [AddZeroClass R] [AddLeftCancelMonoid S]
    {f : R → S} (hf : IsAdditiveMap f) : f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)

/-- Bundle an additive map `f : R → S` into an `AddMonoidHom` `R →+ S`. -/
def IsAdditiveMap.toAddMonoidHom {R S : Type*} [AddZeroClass R] [AddLeftCancelMonoid S]
    (f : R → S) (hf : IsAdditiveMap f) : R →+ S where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf

@[simp, grind =]
theorem IsAdditiveMap.toAddMonoidHom_apply {R S : Type*} [AddZeroClass R] [AddLeftCancelMonoid S]
    (f : R → S) (hf : IsAdditiveMap f) (x : R) :
    (hf.toAddMonoidHom f) x = f x := by rfl

/-- Every `AddMonoidHom` is an additive map. -/
theorem AddMonoidHom.isAdditiveMap {R S : Type*} [AddZeroClass R] [AddZeroClass S]
    (f : R →+ S) : IsAdditiveMap f :=
  f.map_add

/-- An additive map `τ : R → R` is a *Jordan derivation* (`main.tex` lines 73–77, Herstein 1957)
if `τ (a * a) = τ a * a + a * τ a` for all `a : R`. -/
def IsJordanDerivationMap {R : Type*} [NonUnitalNonAssocRing R] (τ : R → R) : Prop :=
  IsAdditiveMap τ ∧ ∀ a : R, τ (a * a) = τ a * a + a * τ a

/-- Definitional unfolding of `IsJordanDerivationMap`. -/
theorem isJordanDerivationMap_def {R : Type*} [NonUnitalNonAssocRing R] (τ : R → R) :
    IsJordanDerivationMap τ =
      (IsAdditiveMap τ ∧ ∀ a : R, τ (a * a) = τ a * a + a * τ a) := by rfl

@[simp, grind =]
theorem isJordanDerivationMap_iff {R : Type*} [NonUnitalNonAssocRing R] {τ : R → R} :
    IsJordanDerivationMap τ ↔
      IsAdditiveMap τ ∧ ∀ a : R, τ (a * a) = τ a * a + a * τ a := by rfl

/-- Bridge between `IsJordanDerivationMap` on an `AddMonoidHom` and
`PaperLib.AddMonoidHom.IsJordanDerivation`. -/
theorem isJordanDerivationMap_coe_iff {R : Type*} [NonUnitalNonAssocRing R] (τ : R →+ R) :
    IsJordanDerivationMap (τ : R → R) ↔ PaperLib.AddMonoidHom.IsJordanDerivation τ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨τ.map_add, h⟩⟩

/-- Extract additivity from `IsJordanDerivationMap`. -/
theorem IsJordanDerivationMap.isAdditiveMap {R : Type*} [NonUnitalNonAssocRing R]
    {τ : R → R} (hτ : IsJordanDerivationMap τ) : IsAdditiveMap τ :=
  hτ.1

/-- Convert `hτ : IsJordanDerivationMap τ` into `PaperLib.AddMonoidHom.IsJordanDerivation`. -/
theorem IsJordanDerivationMap.toIsJordanDerivation {R : Type*} [NonUnitalNonAssocRing R]
    {τ : R → R} (hτ : IsJordanDerivationMap τ) :
    PaperLib.AddMonoidHom.IsJordanDerivation (hτ.isAdditiveMap.toAddMonoidHom τ) :=
  hτ.2

/-- An additive map `δ : R → R` is a *generalized Jordan derivation* associated with a Jordan
derivation `τ : R → R` (`main.tex` lines 77–81, Jing–Lu 2003) if `δ (a * a) = δ a * a + a * τ a`
for all `a : R`. -/
def IsGeneralizedJordanDerivationWith {R : Type*} [NonUnitalNonAssocRing R]
    (δ τ : R → R) : Prop :=
  IsAdditiveMap δ ∧ IsJordanDerivationMap τ ∧ ∀ a : R, δ (a * a) = δ a * a + a * τ a

/-- Definitional unfolding of `IsGeneralizedJordanDerivationWith`. -/
theorem isGeneralizedJordanDerivationWith_def {R : Type*} [NonUnitalNonAssocRing R]
    (δ τ : R → R) :
    IsGeneralizedJordanDerivationWith δ τ =
      (IsAdditiveMap δ ∧ IsJordanDerivationMap τ ∧
        ∀ a : R, δ (a * a) = δ a * a + a * τ a) := by rfl

@[simp, grind =]
theorem isGeneralizedJordanDerivationWith_iff {R : Type*} [NonUnitalNonAssocRing R]
    {δ τ : R → R} :
    IsGeneralizedJordanDerivationWith δ τ ↔
      IsAdditiveMap δ ∧ IsJordanDerivationMap τ ∧
        ∀ a : R, δ (a * a) = δ a * a + a * τ a := by rfl

/-- An additive map `δ : R → R` is a *generalized Jordan derivation* (`main.tex` lines 77–81) if
it is a generalized Jordan derivation associated with some Jordan derivation `τ : R → R`. -/
def IsGeneralizedJordanDerivation {R : Type*} [NonUnitalNonAssocRing R] (δ : R → R) : Prop :=
  ∃ τ : R → R, IsGeneralizedJordanDerivationWith δ τ

/-- Definitional unfolding of `IsGeneralizedJordanDerivation`. -/
theorem isGeneralizedJordanDerivation_def {R : Type*} [NonUnitalNonAssocRing R] (δ : R → R) :
    IsGeneralizedJordanDerivation δ =
      ∃ τ : R → R, IsGeneralizedJordanDerivationWith δ τ := by rfl

@[simp, grind =]
theorem isGeneralizedJordanDerivation_iff {R : Type*} [NonUnitalNonAssocRing R] {δ : R → R} :
    IsGeneralizedJordanDerivation δ ↔
      ∃ τ : R → R, IsGeneralizedJordanDerivationWith δ τ := by rfl

/-- An additive map `T : R → R` is a *left centralizer* (`main.tex` lines 81–85, Wendel 1952) if
`T (a * b) = T a * b` for all `a, b : R`. -/
def IsLeftCentralizerMap {R : Type*} [NonUnitalNonAssocRing R] (T : R → R) : Prop :=
  IsAdditiveMap T ∧ ∀ a b : R, T (a * b) = T a * b

/-- Definitional unfolding of `IsLeftCentralizerMap`. -/
theorem isLeftCentralizerMap_def {R : Type*} [NonUnitalNonAssocRing R] (T : R → R) :
    IsLeftCentralizerMap T = (IsAdditiveMap T ∧ ∀ a b : R, T (a * b) = T a * b) := by rfl

@[simp, grind =]
theorem isLeftCentralizerMap_iff {R : Type*} [NonUnitalNonAssocRing R] {T : R → R} :
    IsLeftCentralizerMap T ↔ IsAdditiveMap T ∧ ∀ a b : R, T (a * b) = T a * b := by rfl

/-- An additive map `T : R → R` is a *right centralizer* (`main.tex` line 85) if
`T (a * b) = a * T b` for all `a, b : R`. -/
def IsRightCentralizerMap {R : Type*} [NonUnitalNonAssocRing R] (T : R → R) : Prop :=
  IsAdditiveMap T ∧ ∀ a b : R, T (a * b) = a * T b

/-- Definitional unfolding of `IsRightCentralizerMap`. -/
theorem isRightCentralizerMap_def {R : Type*} [NonUnitalNonAssocRing R] (T : R → R) :
    IsRightCentralizerMap T = (IsAdditiveMap T ∧ ∀ a b : R, T (a * b) = a * T b) := by rfl

@[simp, grind =]
theorem isRightCentralizerMap_iff {R : Type*} [NonUnitalNonAssocRing R] {T : R → R} :
    IsRightCentralizerMap T ↔ IsAdditiveMap T ∧ ∀ a b : R, T (a * b) = a * T b := by rfl

/-- An additive map `T : R → R` is a *two-sided centralizer* (`main.tex` line 85) if it is both a
left centralizer and a right centralizer. -/
def IsTwoSidedCentralizerMap {R : Type*} [NonUnitalNonAssocRing R] (T : R → R) : Prop :=
  IsLeftCentralizerMap T ∧ IsRightCentralizerMap T

/-- Definitional unfolding of `IsTwoSidedCentralizerMap`. -/
theorem isTwoSidedCentralizerMap_def {R : Type*} [NonUnitalNonAssocRing R] (T : R → R) :
    IsTwoSidedCentralizerMap T = (IsLeftCentralizerMap T ∧ IsRightCentralizerMap T) := by rfl

@[simp, grind =]
theorem isTwoSidedCentralizerMap_iff {R : Type*} [NonUnitalNonAssocRing R] {T : R → R} :
    IsTwoSidedCentralizerMap T ↔ IsLeftCentralizerMap T ∧ IsRightCentralizerMap T := by rfl

/-- Extract additivity from `IsTwoSidedCentralizerMap`. -/
theorem IsTwoSidedCentralizerMap.isAdditiveMap {R : Type*} [NonUnitalNonAssocRing R]
    {T : R → R} (hT : IsTwoSidedCentralizerMap T) : IsAdditiveMap T :=
  hT.1.1

/-- Bridge between `IsTwoSidedCentralizerMap` and `Ring.IsCentralizer`. -/
theorem IsTwoSidedCentralizerMap.toIsCentralizer {R : Type*} [NonUnitalNonAssocRing R]
    {T : R → R} (hT : IsTwoSidedCentralizerMap T) :
    Ring.IsCentralizer (hT.isAdditiveMap.toAddMonoidHom T) :=
  ⟨hT.1.2, hT.2.2⟩

/-- An additive map `D : R → R` is an *(m, n)-derivation* (`main.tex` lines 86–90, Ali–Fošner 2014)
if `(m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)` for all `a, b : R`. -/
def IsMNDerivation {R : Type*} [NonUnitalNonAssocRing R] (m n : ℤ) (D : R → R) : Prop :=
  IsAdditiveMap D ∧
    ∀ a b : R, (m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)

/-- Definitional unfolding of `IsMNDerivation`. -/
theorem isMNDerivation_def {R : Type*} [NonUnitalNonAssocRing R] (m n : ℤ) (D : R → R) :
    IsMNDerivation m n D =
      (IsAdditiveMap D ∧
        ∀ a b : R, (m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b)) := by rfl

@[simp, grind =]
theorem isMNDerivation_iff {R : Type*} [NonUnitalNonAssocRing R] {m n : ℤ} {D : R → R} :
    IsMNDerivation m n D ↔
      IsAdditiveMap D ∧
        ∀ a b : R, (m + n) • D (a * b) = (2 * m) • (D a * b) + (2 * n) • (a * D b) := by rfl

/-- Remark in Section 1 (`main.tex` line 90): for `m = 1` and `n = 1`, an `(m, n)`-derivation on a
`2`-torsion-free ring `R` is a normal derivation `PaperLib.AddMonoidHom.IsRingDerivation`. -/
theorem isMNDerivation_one_one_iff_isDerivation {R : Type*} [NonUnitalNonAssocRing R]
    [IsTwoTorsionFree R] (D : R →+ R) :
    IsMNDerivation 1 1 (D : R → R) ↔ PaperLib.AddMonoidHom.IsRingDerivation D := by
  rw [isMNDerivation_iff]
  refine ⟨fun ⟨_, hD⟩ a b ↦ ?_, fun hD ↦ ⟨D.map_add, fun a b ↦ ?_⟩⟩
  · apply eq_of_two_nsmul_eq
    have hab := hD a b
    have hnorm : ((1 : ℤ) + 1) • D (a * b) = 2 • D (a * b) := by
      change (2 : ℤ) • D (a * b) = (2 : ℕ) • D (a * b)
      exact natCast_zsmul (D (a * b)) 2
    have hrhs : (2 * (1 : ℤ)) • (D a * b) + (2 * (1 : ℤ)) • (a * D b) =
        2 • (D a * b + a * D b) := by
      rw [mul_one, ← smul_add]
      exact natCast_zsmul (D a * b + a * D b) 2
    rw [← hnorm, hab, hrhs]
  · have hnorm : ((1 : ℤ) + 1) • D (a * b) = (2 : ℤ) • (D a * b + a * D b) := by
      rw [hD a b]
      rfl
    rw [hnorm, mul_one, smul_add]

/-! ### 2. `n`-torsion-freeness and arithmetic cancellation for `m * n * (m + n)` -/

/-- A ring or additive group `M` is *`n`-torsion-free* (`main.tex` line 92) if `n • a = 0`
implies `a = 0` for all `a : M`. -/
def IsNTorsionFree (n : ℤ) (M : Type*) [AddCommGroup M] : Prop :=
  ∀ a : M, n • a = 0 → a = 0

/-- Definitional unfolding of `IsNTorsionFree`. -/
theorem isNTorsionFree_def (n : ℤ) (M : Type*) [AddCommGroup M] :
    IsNTorsionFree n M = ∀ a : M, n • a = 0 → a = 0 := by rfl

@[simp, grind =]
theorem isNTorsionFree_iff {n : ℤ} {M : Type*} [AddCommGroup M] :
    IsNTorsionFree n M ↔ ∀ a : M, n • a = 0 → a = 0 := by rfl

/-- Equivalence between `IsNTorsionFree 2 M` and `IsTwoTorsionFree M`. -/
theorem isNTorsionFree_two_iff_isTwoTorsionFree {M : Type*} [AddCommGroup M] :
    IsNTorsionFree 2 M ↔ IsTwoTorsionFree M := by
  rw [isNTorsionFree_iff, isTwoTorsionFree_iff]
  refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h x ?_⟩
  · rwa [show (2 : ℤ) • x = (2 : ℕ) • x from natCast_zsmul x 2]
  · rwa [← show (2 : ℤ) • x = (2 : ℕ) • x from natCast_zsmul x 2]

/-- In an `n`-torsion-free additive group, `n • a = n • b` implies `a = b`. -/
theorem IsNTorsionFree.eq_of_zsmul_eq {n : ℤ} {M : Type*} [AddCommGroup M]
    (hn : IsNTorsionFree n M) {a b : M} (h : n • a = n • b) : a = b := by
  apply sub_eq_zero.mp
  apply hn
  rw [zsmul_sub, h, sub_self]

/-- Componentwise `n`-torsion-freeness of `FormalTriangular A B M`. -/
theorem FormalTriangular.isNTorsionFree {n : ℤ} {A B M : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (hA : IsNTorsionFree n A) (hB : IsNTorsionFree n B) (hM : IsNTorsionFree n M) :
    IsNTorsionFree n (FormalTriangular A B M) := by
  intro x hx
  ext
  · exact hA x.fst (by simpa using congrArg fst hx)
  · exact hM x.offDiag (by simpa using congrArg offDiag hx)
  · exact hB x.snd (by simpa using congrArg snd hx)

/-- If `d ∣ n` and `M` is `n`-torsion-free, then `M` is `d`-torsion-free. -/
theorem IsNTorsionFree.of_dvd {d n : ℤ} {M : Type*} [AddCommGroup M]
    (hdvd : d ∣ n) (hn : IsNTorsionFree n M) : IsNTorsionFree d M := by
  rcases hdvd with ⟨k, rfl⟩
  intro a ha
  apply hn
  rw [mul_comm, mul_zsmul, ha, smul_zero]

/-- If `M` is `a`-torsion-free and `b`-torsion-free, then `M` is `(a * b)`-torsion-free. -/
theorem IsNTorsionFree.mul {a b : ℤ} {M : Type*} [AddCommGroup M]
    (ha : IsNTorsionFree a M) (hb : IsNTorsionFree b M) : IsNTorsionFree (a * b) M := by
  intro x hx
  rw [mul_zsmul] at hx
  exact hb x (ha (b • x) hx)

/-- For any integers `m, n : ℤ`, `2` divides `m * n * (m + n)`. -/
theorem two_dvd_mul_mul_add (m n : ℤ) : (2 : ℤ) ∣ m * n * (m + n) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k * n * (k + k + n), ?_⟩
    ring
  · rcases Int.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨(2 * k + 1) * l * (2 * k + 1 + (l + l)), ?_⟩
      ring
    · refine ⟨(2 * k + 1) * (2 * l + 1) * (k + l + 1), ?_⟩
      ring

/-- Any `m * n * (m + n)`-torsion-free additive group is `2`-torsion-free. -/
theorem IsNTorsionFree.two_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsNTorsionFree 2 M :=
  h.of_dvd (two_dvd_mul_mul_add m n)

/-- Any `m * n * (m + n)`-torsion-free additive group satisfies `IsTwoTorsionFree`. -/
theorem IsNTorsionFree.isTwoTorsionFree_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsTwoTorsionFree M :=
  isNTorsionFree_two_iff_isTwoTorsionFree.mp h.two_of_mul_mul_add

/-- Any `m * n * (m + n)`-torsion-free additive group is `m`-torsion-free. -/
theorem IsNTorsionFree.left_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsNTorsionFree m M :=
  h.of_dvd ⟨n * (m + n), by ring⟩

/-- Any `m * n * (m + n)`-torsion-free additive group is `n`-torsion-free. -/
theorem IsNTorsionFree.right_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsNTorsionFree n M :=
  h.of_dvd ⟨m * (m + n), by ring⟩

/-- Any `m * n * (m + n)`-torsion-free additive group is `(m + n)`-torsion-free. -/
theorem IsNTorsionFree.add_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsNTorsionFree (m + n) M :=
  h.of_dvd ⟨m * n, by ring⟩

/-- Any `m * n * (m + n)`-torsion-free additive group is `(2 * m)`-torsion-free. -/
theorem IsNTorsionFree.two_mul_left_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsNTorsionFree (2 * m) M :=
  h.two_of_mul_mul_add.mul h.left_of_mul_mul_add

/-- Any `m * n * (m + n)`-torsion-free additive group is `(2 * n)`-torsion-free. -/
theorem IsNTorsionFree.two_mul_right_of_mul_mul_add {m n : ℤ} {M : Type*} [AddCommGroup M]
    (h : IsNTorsionFree (m * n * (m + n)) M) : IsNTorsionFree (2 * n) M :=
  h.two_of_mul_mul_add.mul h.right_of_mul_mul_add

/-! ### 3. Prime and semi-prime rings (`main.tex` line 105) -/

/-- A ring `R` is a *prime ring* in the elementwise sense of `main.tex` line 105 if
`a * r * b = 0` for all `r : R` implies `a = 0 ∨ b = 0`. -/
def IsElementwisePrimeRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0

/-- Definitional unfolding of `IsElementwisePrimeRing`. -/
theorem isElementwisePrimeRing_def (R : Type*) [NonUnitalRing R] :
    IsElementwisePrimeRing R = ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := by rfl

@[simp, grind =]
theorem isElementwisePrimeRing_iff {R : Type*} [NonUnitalRing R] :
    IsElementwisePrimeRing R ↔ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := by rfl

/-- A ring `R` is a *semi-prime ring* in the elementwise sense of `main.tex` line 105 if
`a * r * a = 0` for all `r : R` implies `a = 0`. -/
def IsElementwiseSemiprimeRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0

/-- Definitional unfolding of `IsElementwiseSemiprimeRing`. -/
theorem isElementwiseSemiprimeRing_def (R : Type*) [NonUnitalRing R] :
    IsElementwiseSemiprimeRing R = ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by rfl

@[simp, grind =]
theorem isElementwiseSemiprimeRing_iff {R : Type*} [NonUnitalRing R] :
    IsElementwiseSemiprimeRing R ↔ ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by rfl

/-- Equivalence between `IsElementwiseSemiprimeRing R` and `IsSemiprimeRing R`. -/
theorem isElementwiseSemiprimeRing_iff_isSemiprimeRing {R : Type*} [NonUnitalRing R] :
    IsElementwiseSemiprimeRing R ↔ IsSemiprimeRing R :=
  nonUnital_isSemiprimeRing_iff_forall_mul_mul_eq_zero.symm

/-- Every prime ring is semi-prime (`main.tex` line 105: *"Thus, every prime ring is
semi-prime"*). -/
theorem IsElementwisePrimeRing.isElementwiseSemiprimeRing {R : Type*} [NonUnitalRing R]
    (h : IsElementwisePrimeRing R) : IsElementwiseSemiprimeRing R :=
  fun a ha ↦ (h a a ha).elim id id

/-- The converse fails (`main.tex` line 105: *"but the converse is not true"*): `ℤ × ℤ` is a
semi-prime ring that is not a prime ring. -/
theorem isElementwiseSemiprimeRing_prod_int : IsElementwiseSemiprimeRing (ℤ × ℤ) := by
  rintro ⟨a₁, a₂⟩ h
  have h1 := h (1, 1)
  simp only [Prod.mul_def, mul_one, Prod.mk_eq_zero] at h1
  exact Prod.ext (mul_self_eq_zero.mp h1.1) (mul_self_eq_zero.mp h1.2)

/-- `ℤ × ℤ` is not a prime ring. -/
theorem not_isElementwisePrimeRing_prod_int : ¬ IsElementwisePrimeRing (ℤ × ℤ) := by
  intro h
  have h0 := h (1, 0) (0, 1) fun ⟨r₁, r₂⟩ ↦ by
    ext <;> simp
  rcases h0 with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

/-! ### 4. Definition 1.1: Triangular rings and Peirce corners -/

/-- **Definition 1.1 (`\label{def1}`, `main.tex` lines 122–138)**: `M` is a triangular-ring
`(A, B)`-bimodule if:
- (a) `M` is faithful as a left `A`-module and as a right `B`-module;
- (b) if `m ∈ M` satisfies `a • (op b • m) = 0` for all `a ∈ A` and `b ∈ B` ($A m B = 0$), then
  `m = 0`. -/
class IsTriangularBimodule (A B M : Type*) [NonUnitalRing A] [NonUnitalRing B]
    [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] : Prop where
  /-- Condition (a), left faithfulness: `a M = 0 → a = 0`. -/
  eq_zero_of_forall_left_smul : ∀ {a : A}, (∀ m : M, a • m = 0) → a = 0
  /-- Condition (a), right faithfulness: `M b = 0 → b = 0`. -/
  eq_zero_of_forall_right_smul : ∀ {b : B}, (∀ m : M, op b • m = 0) → b = 0
  /-- Condition (b): `A m B = 0 → m = 0`. -/
  eq_zero_of_forall_bi_smul : ∀ {m : M}, (∀ (a : A) (b : B), a • (op b • m) = 0) → m = 0

section TriangularBimoduleAPI

variable {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B]
  [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]

/-- From Definition 1.1(b) ($A m B = 0 \implies m = 0$), if $m B = 0$, then $m = 0$. -/
theorem IsTriangularBimodule.eq_zero_of_forall_op_smul [IsTriangularBimodule A B M] {m : M}
    (hm : ∀ b : B, op b • m = 0) : m = 0 :=
  IsTriangularBimodule.eq_zero_of_forall_bi_smul (A := A) (B := B) fun a b ↦ by
    rw [hm b, IsNonUnitalModule.smul_zero]

/-- From Definition 1.1(b) ($A m B = 0 \implies m = 0$), if $A m = 0$, then $m = 0$. -/
theorem IsTriangularBimodule.eq_zero_of_forall_smul [IsTriangularBimodule A B M] {m : M}
    (hm : ∀ a : A, a • m = 0) : m = 0 :=
  IsTriangularBimodule.eq_zero_of_forall_bi_smul (A := A) (B := B) fun a b ↦ by
    rw [smul_comm, hm a, IsNonUnitalModule.smul_zero]

/-- Equivalence between `IsTriangularBimodule A B M` and the conjunction of `FaithfulSMul` and
`IsNondegenerateSMul` on both sides. -/
theorem isTriangularBimodule_iff :
    IsTriangularBimodule A B M ↔
      FaithfulSMul A M ∧ FaithfulSMul Bᵐᵒᵖ M ∧
        IsNondegenerateSMul A M ∧ IsNondegenerateSMul Bᵐᵒᵖ M := by
  rw [faithfulSMul_iff_forall_smul_eq_zero (R := A) (M := M),
    faithfulSMul_iff_forall_smul_eq_zero (R := Bᵐᵒᵖ) (M := M),
    isNondegenerateSMul_iff (A := A) (M := M),
    isNondegenerateSMul_iff (A := Bᵐᵒᵖ) (M := M)]
  constructor
  · intro h
    refine ⟨fun a ha ↦ h.eq_zero_of_forall_left_smul ha,
      fun b hb ↦ ?_,
      fun m hm ↦ h.eq_zero_of_forall_smul hm,
      fun m hm ↦ h.eq_zero_of_forall_op_smul fun b ↦ hm (op b)⟩
    obtain ⟨b, rfl⟩ := op_surjective b
    exact congrArg op (h.eq_zero_of_forall_right_smul hb)
  · rintro ⟨hFA, hFB, hNA, hNB⟩
    refine ⟨fun ha ↦ hFA _ ha, fun {b} hb ↦ ?_, fun {m} hm ↦ ?_⟩
    · apply op_injective
      refine hFB (op b) fun m ↦ ?_
      exact hb m
    · refine hNB m fun b ↦ ?_
      obtain ⟨b, rfl⟩ := op_surjective b
      exact hNA (op b • m) fun a ↦ hm a b

end TriangularBimoduleAPI

/-- Every faithful unital `(A, B)`-bimodule satisfies Definition 1.1 (`IsTriangularBimodule`). -/
instance (priority := 100) IsTriangularBimodule.ofModule {A B M : Type*} [Ring A] [Ring B]
    [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [FaithfulSMul A M] [FaithfulSMul Bᵐᵒᵖ M] : IsTriangularBimodule A B M :=
  isTriangularBimodule_iff.mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Conversely, when `A` and `B` are unital rings, Definition 1.1(b) (`A m B = 0 → m = 0`) forces
any non-unital left `A`-action in an `IsTriangularBimodule A B M` to be unital: `(1 : A) • m = m`.
-/
theorem IsTriangularBimodule.one_smul {A B M : Type*} [Ring A] [Ring B]
    [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] [IsTriangularBimodule A B M] (m : M) : (1 : A) • m = m := by
  apply sub_eq_zero.mp
  refine IsTriangularBimodule.eq_zero_of_forall_smul (A := A) (B := B) fun a ↦ ?_
  rw [sub_eq_add_neg, IsNonUnitalModule.smul_add, smul_neg_nu, ← IsNonUnitalModule.mul_smul,
    mul_one, add_neg_cancel]

/-- When `A` and `B` are unital rings, Definition 1.1(b) (`A m B = 0 → m = 0`) also forces any
non-unital right `B`-action in an `IsTriangularBimodule A B M` to be unital:
`op (1 : B) • m = m`. -/
theorem IsTriangularBimodule.op_one_smul {A B M : Type*} [Ring A] [Ring B]
    [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] [IsTriangularBimodule A B M] (m : M) :
    op (1 : B) • m = m := by
  apply sub_eq_zero.mp
  refine IsTriangularBimodule.eq_zero_of_forall_op_smul (A := A) (B := B) fun b ↦ ?_
  rw [sub_eq_add_neg, IsNonUnitalModule.smul_add, smul_neg_nu, ← IsNonUnitalModule.mul_smul,
    ← op_mul, one_mul, add_neg_cancel]

/-- Right-faithfulness condition on a ring `R`: `a R = 0 → a = 0`
(Conditions (i)/(ii) of Theorem 2.1, Conditions (ii)/(iii) of Theorem 3.1, and Conditions (i)/(ii)
of Theorem 4.1). -/
class IsRightFaithfulRing (R : Type*) [NonUnitalRing R] : Prop where
  /-- If `a * x = 0` for all `x : R`, then `a = 0`. -/
  eq_zero_of_forall_mul_eq_zero : ∀ {a : R}, (∀ x : R, a * x = 0) → a = 0

/-- Characterization of `IsRightFaithfulRing R`. -/
@[simp, grind =]
theorem isRightFaithfulRing_iff {R : Type*} [NonUnitalRing R] :
    IsRightFaithfulRing R ↔ ∀ a : R, (∀ x : R, a * x = 0) → a = 0 :=
  ⟨fun h _ ha ↦ h.eq_zero_of_forall_mul_eq_zero ha, fun h ↦ ⟨@h⟩⟩

/-- Left-faithfulness condition on a ring `R`: `R a = 0 → a = 0`
(Condition (i) of Theorem 3.1 and Condition (iii) of Theorem 4.1). -/
class IsLeftFaithfulRing (R : Type*) [NonUnitalRing R] : Prop where
  /-- If `x * a = 0` for all `x : R`, then `a = 0`. -/
  eq_zero_of_forall_mul_left_eq_zero : ∀ {a : R}, (∀ x : R, x * a = 0) → a = 0

/-- Characterization of `IsLeftFaithfulRing R`. -/
@[simp, grind =]
theorem isLeftFaithfulRing_iff {R : Type*} [NonUnitalRing R] :
    IsLeftFaithfulRing R ↔ ∀ a : R, (∀ x : R, x * a = 0) → a = 0 :=
  ⟨fun h _ ha ↦ h.eq_zero_of_forall_mul_left_eq_zero ha, fun h ↦ ⟨@h⟩⟩

/-- Every unital ring is right-faithful (`a * 1 = 0 → a = 0`). -/
instance (priority := 100) IsRightFaithfulRing.ofRing (R : Type*) [Ring R] :
    IsRightFaithfulRing R where
  eq_zero_of_forall_mul_eq_zero ha := by simpa using ha 1

/-- Every unital ring is left-faithful (`1 * a = 0 → a = 0`). -/
instance (priority := 100) IsLeftFaithfulRing.ofRing (R : Type*) [Ring R] :
    IsLeftFaithfulRing R where
  eq_zero_of_forall_mul_left_eq_zero ha := by simpa using ha 1

section PeirceCornerSubsets

variable (A B M : Type*)

/-- The top-left Peirce corner subset $\mathcal{T}_{11}$ (`main.tex` line 140). -/
def T11 [Zero B] [Zero M] : Set (FormalTriangular A B M) :=
  Set.range (diagLeft A B M)

/-- The off-diagonal Peirce corner subset $\mathcal{T}_{12}$ (`main.tex` line 142). -/
def T12 [Zero A] [Zero B] : Set (FormalTriangular A B M) :=
  Set.range (offDiagMk A B M)

/-- The bottom-right Peirce corner subset $\mathcal{T}_{22}$ (`main.tex` line 146). -/
def T22 [Zero A] [Zero M] : Set (FormalTriangular A B M) :=
  Set.range (diagRight A B M)

variable {A B M}

/-- Definitional unfolding of `T11`. -/
theorem T11_def [Zero B] [Zero M] :
    T11 A B M = Set.range (diagLeft A B M) := by rfl

/-- Definitional unfolding of `T12`. -/
theorem T12_def [Zero A] [Zero B] :
    T12 A B M = Set.range (offDiagMk A B M) := by rfl

/-- Definitional unfolding of `T22`. -/
theorem T22_def [Zero A] [Zero M] :
    T22 A B M = Set.range (diagRight A B M) := by rfl

@[simp, grind =]
theorem mem_T11_iff [Zero B] [Zero M] {x : FormalTriangular A B M} :
    x ∈ T11 A B M ↔ x.offDiag = 0 ∧ x.snd = 0 := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨x.fst, by ext <;> simp [h1, h2]⟩⟩
  rintro ⟨a, rfl⟩
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem mem_T12_iff [Zero A] [Zero B] {x : FormalTriangular A B M} :
    x ∈ T12 A B M ↔ x.fst = 0 ∧ x.snd = 0 := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨x.offDiag, by ext <;> simp [h1, h2]⟩⟩
  rintro ⟨m, rfl⟩
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem mem_T22_iff [Zero A] [Zero M] {x : FormalTriangular A B M} :
    x ∈ T22 A B M ↔ x.fst = 0 ∧ x.offDiag = 0 := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨x.snd, by ext <;> simp [h1, h2]⟩⟩
  rintro ⟨b, rfl⟩
  exact ⟨rfl, rfl⟩

end PeirceCornerSubsets

section CornerAnnihilationCriteria

variable {A B M : Type*} [NonUnitalRing A] [NonUnitalRing B]
  [AddCommGroup M] [SMul A M] [SMul Bᵐᵒᵖ M] [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]

/-- If `x * diagRight b = 0` for all `b : B`, then `x.offDiag = 0` (by Definition 1.1(b)) and
`x.snd = 0` (by right faithfulness of `B`). -/
theorem offDiag_and_snd_eq_zero_of_mul_diagRight [IsTriangularBimodule A B M]
    [IsRightFaithfulRing B] {x : FormalTriangular A B M}
    (h : ∀ b : B, x * diagRight A B M b = 0) :
    x.offDiag = 0 ∧ x.snd = 0 := by
  refine ⟨IsTriangularBimodule.eq_zero_of_forall_op_smul (A := A) (B := B) fun b ↦ ?_,
    IsRightFaithfulRing.eq_zero_of_forall_mul_eq_zero fun b ↦ ?_⟩
  · have hb := congrArg offDiag (h b)
    simpa [IsNonUnitalModule.smul_zero] using hb
  · exact congrArg snd (h b)

/-- If `x * offDiagMk m = 0` for all `m : M`, then `x.fst = 0` (by left faithfulness of `M`). -/
theorem fst_eq_zero_of_mul_offDiagMk [IsTriangularBimodule A B M]
    {x : FormalTriangular A B M} (h : ∀ m : M, x * offDiagMk A B M m = 0) :
    x.fst = 0 := by
  refine IsTriangularBimodule.eq_zero_of_forall_left_smul (B := B) (M := M) fun m ↦ ?_
  have hm := congrArg offDiag (h m)
  simpa [IsNonUnitalModule.zero_smul] using hm

omit [IsNonUnitalModule A M] [IsNonUnitalModule Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] in
/-- If `x * diagLeft a = 0` for all `a : A`, then `x.fst = 0` (by right faithfulness of `A`). -/
theorem fst_eq_zero_of_mul_diagLeft [IsRightFaithfulRing A]
    {x : FormalTriangular A B M} (h : ∀ a : A, x * diagLeft A B M a = 0) :
    x.fst = 0 :=
  IsRightFaithfulRing.eq_zero_of_forall_mul_eq_zero fun a ↦ congrArg fst (h a)

/-- If `diagLeft a * x = 0` for all `a : A`, then `x.fst = 0` (by left faithfulness of `A`) and
`x.offDiag = 0` (by Definition 1.1(b)). -/
theorem fst_and_offDiag_eq_zero_of_diagLeft_mul [IsTriangularBimodule A B M]
    [IsLeftFaithfulRing A] {x : FormalTriangular A B M}
    (h : ∀ a : A, diagLeft A B M a * x = 0) :
    x.fst = 0 ∧ x.offDiag = 0 := by
  refine ⟨IsLeftFaithfulRing.eq_zero_of_forall_mul_left_eq_zero fun a ↦ congrArg fst (h a),
    IsTriangularBimodule.eq_zero_of_forall_smul (A := A) (B := B) fun a ↦ ?_⟩
  have ha := congrArg offDiag (h a)
  simpa [IsNonUnitalModule.smul_zero] using ha

/-- If `offDiagMk m * x = 0` for all `m : M`, then `x.snd = 0` (by right faithfulness of `M`). -/
theorem snd_eq_zero_of_offDiagMk_mul [IsTriangularBimodule A B M]
    {x : FormalTriangular A B M} (h : ∀ m : M, offDiagMk A B M m * x = 0) :
    x.snd = 0 := by
  refine IsTriangularBimodule.eq_zero_of_forall_right_smul (A := A) (M := M) fun m ↦ ?_
  have hm := congrArg offDiag (h m)
  simpa [IsNonUnitalModule.zero_smul] using hm

/-- Combined elimination criterion: `x = 0` if `x * diagRight b = 0` for all `b : B` and
`x * offDiagMk m = 0` for all `m : M`. -/
theorem eq_zero_of_mul_diagRight_and_mul_offDiagMk [IsTriangularBimodule A B M]
    [IsRightFaithfulRing B] {x : FormalTriangular A B M}
    (hR : ∀ b : B, x * diagRight A B M b = 0)
    (hM : ∀ m : M, x * offDiagMk A B M m = 0) : x = 0 := by
  obtain ⟨hoff, hsnd⟩ := offDiag_and_snd_eq_zero_of_mul_diagRight hR
  exact FormalTriangular.ext (fst_eq_zero_of_mul_offDiagMk hM) hoff hsnd

/-- Combined elimination criterion: `x = 0` if `diagLeft a * x = 0` for all `a : A` and
`offDiagMk m * x = 0` for all `m : M`. -/
theorem eq_zero_of_diagLeft_mul_and_offDiagMk_mul [IsTriangularBimodule A B M]
    [IsLeftFaithfulRing A] {x : FormalTriangular A B M}
    (hL : ∀ a : A, diagLeft A B M a * x = 0)
    (hM : ∀ m : M, offDiagMk A B M m * x = 0) : x = 0 := by
  obtain ⟨hfst, hoff⟩ := fst_and_offDiag_eq_zero_of_diagLeft_mul hL
  exact FormalTriangular.ext hfst hoff (snd_eq_zero_of_offDiagMk_mul hM)

/-- Combined elimination criterion: `x = 0` if `x * diagRight b = 0` for all `b : B` and
`x * diagLeft a = 0` for all `a : A`. -/
theorem eq_zero_of_mul_diagRight_and_mul_diagLeft [IsTriangularBimodule A B M]
    [IsRightFaithfulRing A] [IsRightFaithfulRing B] {x : FormalTriangular A B M}
    (hR : ∀ b : B, x * diagRight A B M b = 0)
    (hL : ∀ a : A, x * diagLeft A B M a = 0) : x = 0 := by
  obtain ⟨hoff, hsnd⟩ := offDiag_and_snd_eq_zero_of_mul_diagRight hR
  exact FormalTriangular.ext (fst_eq_zero_of_mul_diagLeft hL) hoff hsnd

/-- Combined elimination criterion: `x = 0` if `x * diagLeft a = 0` for all `a : A`,
`(diagLeft a * x).offDiag = 0` for all `a : A`, and `offDiagMk m * x = 0` for all `m : M`. -/
theorem eq_zero_of_mul_diagLeft_and_offDiagMk_mul [IsTriangularBimodule A B M]
    [IsRightFaithfulRing A] {x : FormalTriangular A B M}
    (hL : ∀ a : A, x * diagLeft A B M a = 0)
    (hoff : ∀ a : A, (diagLeft A B M a * x).offDiag = 0)
    (hM : ∀ m : M, offDiagMk A B M m * x = 0) : x = 0 := by
  have h1 : x.fst = 0 := fst_eq_zero_of_mul_diagLeft hL
  have h2 : x.offDiag = 0 :=
    IsTriangularBimodule.eq_zero_of_forall_smul (A := A) (B := B) fun a ↦ by
      simpa [IsNonUnitalModule.smul_zero] using hoff a
  have h3 : x.snd = 0 := snd_eq_zero_of_offDiagMk_mul hM
  exact FormalTriangular.ext h1 h2 h3

end CornerAnnihilationCriteria

/-! ### 5. The non-unital rings `kℤ` (`EvenInt = 2ℤ`, `ThreeInt = 3ℤ`) and `Tri(2ℤ, ℤ, 3ℤ)` -/

/-- The non-unital ring `kℤ = { z ∈ ℤ | k ∣ z }` of integer multiples of `k : ℤ`, used to model
`2ℤ` and `3ℤ` in $\mathrm{Tri}(2\mathbb{Z}, \mathbb{Z}, 3\mathbb{Z})$ (Examples 2.7 and 3.8). -/
@[ext]
structure MultiplesInt (k : ℤ) where
  /-- Underlying integer value. -/
  val : ℤ
  /-- Divisibility witness `k ∣ val`. -/
  dvd : k ∣ val

namespace MultiplesInt

variable {k : ℤ}

instance instZero : Zero (MultiplesInt k) := ⟨⟨0, dvd_zero k⟩⟩
instance instInhabited : Inhabited (MultiplesInt k) := ⟨0⟩
instance instAdd : Add (MultiplesInt k) := ⟨fun x y ↦ ⟨x.val + y.val, dvd_add x.dvd y.dvd⟩⟩
instance instNeg : Neg (MultiplesInt k) := ⟨fun x ↦ ⟨-x.val, dvd_neg.mpr x.dvd⟩⟩
instance instSub : Sub (MultiplesInt k) := ⟨fun x y ↦ ⟨x.val - y.val, dvd_sub x.dvd y.dvd⟩⟩
instance instMul : Mul (MultiplesInt k) :=
  ⟨fun x y ↦ ⟨x.val * y.val, dvd_mul_of_dvd_left x.dvd y.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : MultiplesInt k).val = 0 := by rfl
@[simp, grind =] theorem add_val (x y : MultiplesInt k) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem neg_val (x : MultiplesInt k) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem sub_val (x y : MultiplesInt k) : (x - y).val = x.val - y.val := by rfl
@[simp, grind =] theorem mul_val (x y : MultiplesInt k) : (x * y).val = x.val * y.val := by rfl

instance instAddCommGroup : AddCommGroup (MultiplesInt k) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨n • x.val, by rw [nsmul_eq_mul]; exact dvd_mul_of_dvd_right x.dvd n⟩
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ n _ := by ext; exact succ_nsmul _ n
  zsmul n x := ⟨n • x.val, by rw [zsmul_eq_mul]; exact dvd_mul_of_dvd_right x.dvd n⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n _ := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

@[simp, grind =]
theorem nsmul_val (n : ℕ) (x : MultiplesInt k) : (n • x).val = n • x.val := by rfl

@[simp, grind =]
theorem zsmul_val (n : ℤ) (x : MultiplesInt k) : (n • x).val = n • x.val := by rfl

instance instNonUnitalCommRing : NonUnitalCommRing (MultiplesInt k) where
  __ := instAddCommGroup
  mul := (· * ·)
  left_distrib _ _ _ := by ext; exact mul_add _ _ _
  right_distrib _ _ _ := by ext; exact add_mul _ _ _
  zero_mul _ := by ext; exact zero_mul _
  mul_zero _ := by ext; exact mul_zero _
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  mul_comm _ _ := by ext; exact mul_comm _ _

instance instIsTwoTorsionFree : IsTwoTorsionFree (MultiplesInt k) where
  eq_zero_of_two_nsmul_eq_zero {x} hx := by
    ext
    exact eq_zero_of_two_nsmul_eq_zero (congrArg val hx)

/-- `MultiplesInt k` is `n`-torsion-free for every nonzero integer `n`. -/
theorem isNTorsionFree {n : ℤ} (hn : n ≠ 0) : IsNTorsionFree n (MultiplesInt k) := by
  intro x hx
  ext
  have h : n * x.val = 0 := by simpa [zsmul_eq_mul] using congrArg val hx
  exact (mul_eq_zero.mp h).resolve_left hn

/-- Constructor `ofMul k z = ⟨k * z, dvd_mul_right k z⟩` for `MultiplesInt k`. -/
def ofMul (k z : ℤ) : MultiplesInt k := ⟨k * z, dvd_mul_right k z⟩

/-- Definitional unfolding of `ofMul`. -/
theorem ofMul_def (k z : ℤ) : ofMul k z = ⟨k * z, dvd_mul_right k z⟩ := by rfl

@[simp, grind =]
theorem ofMul_val (k z : ℤ) : (ofMul k z).val = k * z := by rfl

/-- Left scalar action of `MultiplesInt k` on `ℤ` via `a • m = a.val * m`. -/
instance instSMulInt : SMul (MultiplesInt k) ℤ := ⟨fun a m ↦ a.val * m⟩

@[simp, grind =]
theorem smul_int_apply (a : MultiplesInt k) (m : ℤ) : a • m = a.val * m := by rfl

/-- Right scalar action of `MultiplesInt k` on `ℤ` via `op b • m = m * b.val`. -/
instance instSMulOpInt : SMul (MultiplesInt k)ᵐᵒᵖ ℤ := ⟨fun b m ↦ m * b.unop.val⟩

@[simp, grind =]
theorem smul_op_int_apply (b : (MultiplesInt k)ᵐᵒᵖ) (m : ℤ) :
    b • m = m * b.unop.val := by rfl

instance instIsNonUnitalModuleInt : IsNonUnitalModule (MultiplesInt k) ℤ where
  add_smul _ _ _ := add_mul _ _ _
  zero_smul _ := zero_mul _
  smul_add _ _ _ := mul_add _ _ _
  smul_zero _ := mul_zero _
  mul_smul _ _ _ := mul_assoc _ _ _

instance instIsNonUnitalModuleOpInt : IsNonUnitalModule (MultiplesInt k)ᵐᵒᵖ ℤ where
  add_smul _ _ _ := mul_add _ _ _
  zero_smul _ := mul_zero _
  smul_add _ _ _ := add_mul _ _ _
  smul_zero _ := zero_mul _
  mul_smul b₁ b₂ m := by
    change m * (b₂.unop.val * b₁.unop.val) = (m * b₂.unop.val) * b₁.unop.val
    exact (mul_assoc _ _ _).symm

instance instSMulCommClassInt (k₁ k₂ : ℤ) :
    SMulCommClass (MultiplesInt k₁) (MultiplesInt k₂)ᵐᵒᵖ ℤ where
  smul_comm a b m := by
    change a.val * (m * b.unop.val) = (a.val * m) * b.unop.val
    exact (mul_assoc _ _ _).symm

/-- For `k ≠ 0`, `MultiplesInt k` is a right-faithful ring (`a * x = 0 → a = 0`). -/
theorem isRightFaithfulRing (hk : k ≠ 0) : IsRightFaithfulRing (MultiplesInt k) where
  eq_zero_of_forall_mul_eq_zero {a} ha := by
    ext
    have h := congrArg val (ha (ofMul k 1))
    simp only [mul_val, ofMul_val, mul_one, zero_val, mul_eq_zero] at h
    exact h.resolve_right hk

/-- For `k ≠ 0`, `MultiplesInt k` is a left-faithful ring (`x * a = 0 → a = 0`). -/
theorem isLeftFaithfulRing (hk : k ≠ 0) : IsLeftFaithfulRing (MultiplesInt k) where
  eq_zero_of_forall_mul_left_eq_zero {a} ha := by
    ext
    have h := congrArg val (ha (ofMul k 1))
    simp only [mul_val, ofMul_val, mul_one, zero_val, mul_eq_zero] at h
    exact h.resolve_left hk

/-- For `k < -1` or `1 < k`, `MultiplesInt k` has no multiplicative identity (`main.tex` line 472:
*"Note that $2\mathbb{Z}$ and $3\mathbb{Z}$ are rings without identity"*). -/
theorem not_exists_mul_one (hk : 1 < k) :
    ¬ ∃ e : MultiplesInt k, ∀ x : MultiplesInt k, e * x = x := by
  rintro ⟨e, he⟩
  have h1 := congrArg val (he (ofMul k 1))
  simp only [mul_val, ofMul_val, mul_one] at h1
  have hk0 : k ≠ 0 := by omega
  have he1 : e.val = 1 := mul_right_cancel₀ hk0 (h1.trans (one_mul k).symm)
  rcases e.dvd with ⟨c, hc⟩
  rw [he1] at hc
  have hle : k ≤ 1 := Int.le_of_dvd zero_lt_one ⟨c, hc⟩
  omega

end MultiplesInt

/-- The ring `2ℤ` of even integers (`main.tex` line 471). -/
abbrev EvenInt : Type := MultiplesInt 2

/-- The ring `3ℤ` of integer multiples of `3` (`main.tex` line 471). -/
abbrev ThreeInt : Type := MultiplesInt 3

instance instIsRightFaithfulRingEvenInt : IsRightFaithfulRing EvenInt :=
  MultiplesInt.isRightFaithfulRing (by decide)

instance instIsLeftFaithfulRingEvenInt : IsLeftFaithfulRing EvenInt :=
  MultiplesInt.isLeftFaithfulRing (by decide)

instance instIsRightFaithfulRingThreeInt : IsRightFaithfulRing ThreeInt :=
  MultiplesInt.isRightFaithfulRing (by decide)

instance instIsLeftFaithfulRingThreeInt : IsLeftFaithfulRing ThreeInt :=
  MultiplesInt.isLeftFaithfulRing (by decide)

/-- `ℤ` is a faithful nondegenerate `(2ℤ, 3ℤ)`-bimodule satisfying Definition 1.1
(`IsTriangularBimodule EvenInt ThreeInt ℤ`). -/
instance instIsTriangularBimoduleEvenThreeInt :
    IsTriangularBimodule EvenInt ThreeInt ℤ where
  eq_zero_of_forall_left_smul {a} ha := by
    ext
    simpa using ha 1
  eq_zero_of_forall_right_smul {b} hb := by
    ext
    simpa using hb 1
  eq_zero_of_forall_bi_smul {m} hm := by
    have h := hm (MultiplesInt.ofMul 2 1) (MultiplesInt.ofMul 3 1)
    simp only [MultiplesInt.smul_int_apply, MultiplesInt.smul_op_int_apply, unop_op,
      MultiplesInt.ofMul_val, mul_one] at h
    omega

/-- `2ℤ` has no multiplicative identity (`main.tex` line 472). -/
theorem evenInt_not_exists_identity :
    ¬ ∃ e : EvenInt, ∀ x : EvenInt, e * x = x :=
  MultiplesInt.not_exists_mul_one (by decide)

/-- `3ℤ` has no multiplicative identity (`main.tex` line 472). -/
theorem threeInt_not_exists_identity :
    ¬ ∃ e : ThreeInt, ∀ x : ThreeInt, e * x = x :=
  MultiplesInt.not_exists_mul_one (by decide)

end Papers.arxiv_2301_08093
