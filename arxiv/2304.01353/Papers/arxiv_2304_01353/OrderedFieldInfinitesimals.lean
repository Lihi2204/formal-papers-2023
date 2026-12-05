module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Tactic.TFAE

import Mathlib.Algebra.Order.CompleteField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered Field Infinitesimals, Archimedean Axioms, and Dedekind Completeness

This module formalizes Sections 5.1–5.3 (and the introductory infinite-fraction remarks)
of Piotr Błaszczyk and Anna Petiurenko, *"Euler's Series for Sine and Cosine. An Interpretation in
Nonstandard Analysis"* (`arXiv:2304.01353v1`), developing the rational subfield embedding, the
arithmetic of finite, assignable, infinitesimal, and infinite elements in an ordered field,
equivalences of the Archimedean axiom and Dedekind completeness, uniqueness of Dedekind-complete
ordered fields up to order-ring isomorphism, embeddings of Archimedean ordered fields into `ℝ`,
and bridges to `ArchimedeanClass` and `ArchimedeanClass.stdPart`.

## Main declarations

### Ordered field subsets and the infinitely-close relation (Sections 5.1–5.2)
* Rational subfield embedding: `ratCastOrderRingHom`, `ratCastOrderRingHom_def`,
  `ratCastOrderRingHom_apply`, `ratCastOrderRingHom_strictMono`, `ratCastOrderRingHom_unique`,
  and `ratCast_orderRingHom_injective`.
* `finiteSet` ($\mathbb{L}$), `assignableSet` ($\mathbb{A}$), `infiniteSet` ($\Psi$),
  `infinitesimalSet` ($\Omega$), `nonzeroInfinitesimalSet` ($\Omega_0$), and
  `infinitelyClose` ($x \approx y$).
* Definitional and simp characterizations: `finiteSet_def`, `assignableSet_def`,
  `infiniteSet_def`, `infinitesimalSet_def`, `nonzeroInfinitesimalSet_def`,
  `infinitelyClose_def`, `mem_finiteSet_iff`, `mem_assignableSet_iff`, `mem_infiniteSet_iff`,
  `mem_infinitesimalSet_iff`, `mem_nonzeroInfinitesimalSet_iff`,
  `mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet`, and `infinitelyClose_iff`.
* Membership, negation, absolute value, and inclusion properties: `zero_mem_infinitesimalSet`,
  `zero_mem_finiteSet`, `zero_notMem_assignableSet`, `zero_notMem_infiniteSet`,
  `one_mem_assignableSet`, `one_mem_finiteSet`, `natCast_mem_finiteSet`,
  `pos_natCast_mem_assignableSet`, `ratCast_mem_finiteSet`, `ratCast_mem_assignableSet`,
  `neg_mem_finiteSet`, `neg_mem_assignableSet`, `neg_mem_infiniteSet`, `neg_mem_infinitesimalSet`,
  `neg_mem_nonzeroInfinitesimalSet`, `abs_mem_finiteSet`, `abs_mem_assignableSet`,
  `abs_mem_infiniteSet`, `abs_mem_infinitesimalSet`, `abs_mem_nonzeroInfinitesimalSet`,
  `assignableSet_subset_finiteSet`, `infinitesimalSet_subset_finiteSet`,
  `nonzeroInfinitesimalSet_subset_infinitesimalSet`, `ne_zero_of_mem_assignableSet`,
  `ne_zero_of_mem_infiniteSet`, `ne_zero_of_mem_nonzeroInfinitesimalSet`, and
  `sub_one_div_closer_of_lt`.
* Bridges to `ArchimedeanClass` and `ArchimedeanClass.stdPart`:
  `mem_finiteSet_iff_archimedeanClass_nonneg`, `mem_infinitesimalSet_iff_archimedeanClass_pos`,
  `mem_infiniteSet_iff_archimedeanClass_neg`, `mem_assignableSet_iff_archimedeanClass_eq_zero`,
  `infinitelyClose_stdPart_of_mem_finiteSet`, and `stdPart_eq_of_infinitelyClose_real`.
* Characterizations via assignable elements and trichotomy:
  `mem_infinitesimalSet_iff_forall_assignable`, `mem_infiniteSet_iff_forall_assignable`,
  `pos_mem_infiniteSet_iff_forall_assignable`,
  `mem_nonzeroInfinitesimalSet_iff_forall_assignable`,
  `assignableSet_eq_finiteSet_sdiff_infinitesimalSet`,
  `finiteSet_eq_assignableSet_union_infinitesimalSet`, and `trichotomy_orderedField`.
* $\Omega\Psi$ arithmetic rules and `infinitelyClose` calculus: `infinitesimalSet_add_mem`,
  `infinitesimalSet_sub_mem`, `infinitesimalSet_mul_mem`, `infinitesimalSet_mul_assignable_mem`,
  `infinitesimalSet_mul_finite_mem`, `infiniteSet_mul_assignable_mem`, `finiteSet_add_mem`,
  `finiteSet_sub_mem`, `finiteSet_mul_mem`, `assignableSet_mul_mem`, `assignableSet_inv_mem`,
  `inv_mem_infiniteSet_iff`, `inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet`,
  `inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet`, `exists_infinitesimal_mul_eq_assignable`,
  `exists_infinitesimal_mul_eq_finite`, `equivalence_infinitelyClose`, `infinitelyClose_refl`,
  `infinitelyClose_symm`, `infinitelyClose_trans`, `infinitelyClose_add`, `infinitelyClose_sub`,
  `infinitelyClose_neg`, `infinitelyClose_mul_of_finite`, `infinitelyClose_div_of_assignable`,
  `sub_div_infinitelyClose_one`, and `sub_div_mul_infinitelyClose_inv`.

### Archimedean axioms and Dedekind completeness (Sections 5.2–5.3)
* `ArchimedeanComparisonProp`, `ArchimedeanComparisonProp_def`, `archimedeanComparisonProp_iff`.
* `ArchimedeanNatAboveProp`, `ArchimedeanNatAboveProp_def`, `archimedeanNatAboveProp_iff`.
* `InfinitesimalTrivialProp`, `InfinitesimalTrivialProp_def`, `infinitesimalTrivialProp_iff`.
* `archimedean_tfae`, `exists_nonzeroInfinitesimal_of_not_archimedean`,
  `exists_infinite_of_not_archimedean`, and `nonArchimedean_infinitesimal_scales`.
* `DedekindCompleteProp`, `DedekindCompleteProp_def`, `dedekindCompleteProp_iff`,
  `archimedean_of_dedekindComplete`, `dedekindComplete_real`,
  `dedekindComplete_orderRingIso_real`, `dedekindComplete_orderRingIso`,
  `archimedean_orderRingHom_real_injective`, `not_archimedean_of_strict_real_extension`, and
  `strict_real_extension_nonArchimedean_witnesses`.

## Source correspondence

* `sub_one_div_closer_of_lt`, `sub_div_infinitelyClose_one`, `sub_div_mul_infinitelyClose_inv`:
  Section 1.1 and Section 5 (`euler.tex:138-148, 550`).
* `ratCastOrderRingHom`, `ratCastOrderRingHom_strictMono`, `ratCastOrderRingHom_unique`,
  `ratCast_orderRingHom_injective`, `ratCast_mem_finiteSet`, `ratCast_mem_assignableSet`:
  Section 5.1 (`euler.tex:561`).
* `finiteSet`, `assignableSet`, `infiniteSet`, `infinitesimalSet`:
  Section 5.1 (`euler.tex:572-580`).
* `mem_infinitesimalSet_iff_forall_assignable`, `mem_infiniteSet_iff_forall_assignable`: Section 5.1
  equations (1)–(2) (`euler.tex:583-584`).
* $\Omega\Psi$ rules (3)–(7): `infinitesimalSet_add_mem`, `infinitesimalSet_mul_mem`,
  `infinitesimalSet_mul_assignable_mem`, `assignableSet_inv_mem`, `inv_mem_infiniteSet_iff`,
  `exists_infinitesimal_mul_eq_assignable` (`euler.tex:591-599`).
* `infinitelyClose`, `equivalence_infinitelyClose`: Section 5.1 (`euler.tex:605-608`).
* `ArchimedeanComparisonProp`, `ArchimedeanNatAboveProp`, `InfinitesimalTrivialProp`,
  `archimedean_tfae`, `nonArchimedean_infinitesimal_scales`, `nonzeroInfinitesimalSet`:
  Section 5.2 (`euler.tex:613-628`).
* `DedekindCompleteProp`, `archimedean_of_dedekindComplete`, `dedekindComplete_real`,
  `dedekindComplete_orderRingIso_real`, `dedekindComplete_orderRingIso`,
  `archimedean_orderRingHom_real_injective`, `not_archimedean_of_strict_real_extension`,
  `strict_real_extension_nonArchimedean_witnesses`: Section 5.3 (`euler.tex:630-639`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

/-- The set $\mathbb{L}$ of finite elements in an ordered field `F`. -/
def finiteSet (F : Type*) [Field F] [LinearOrder F] : Set F :=
  {x | ∃ n : ℕ, |x| < (n : F)}

/-- The set $\mathbb{A}$ of assignable elements in an ordered field `F`. -/
def assignableSet (F : Type*) [Field F] [LinearOrder F] : Set F :=
  {x | ∃ n : ℕ, 0 < n ∧ (n : F)⁻¹ < |x| ∧ |x| < (n : F)}

/-- The set $\Psi$ of infinitely large (infinite) elements in an ordered field `F`. -/
def infiniteSet (F : Type*) [Field F] [LinearOrder F] : Set F :=
  {x | ∀ n : ℕ, (n : F) < |x|}

/-- The set $\Omega$ of infinitely small (infinitesimal) elements in an ordered field `F`. -/
def infinitesimalSet (F : Type*) [Field F] [LinearOrder F] : Set F :=
  {x | ∀ n : ℕ, 0 < n → |x| < (n : F)⁻¹}

/-- The set $\Omega_0 = \Omega \setminus \{0\}$ of nonzero infinitesimals in `F`. -/
def nonzeroInfinitesimalSet (F : Type*) [Field F] [LinearOrder F] : Set F :=
  infinitesimalSet F \ {0}

/-- Two elements `x, y : F` are infinitely close (`x ≈ y`) when `x - y` is infinitesimal. -/
def infinitelyClose {F : Type*} [Field F] [LinearOrder F] (x y : F) : Prop :=
  x - y ∈ infinitesimalSet F

section ExplicitSubsetProps

variable (F : Type*) [Field F] [LinearOrder F]

theorem finiteSet_def : finiteSet F = {x | ∃ n : ℕ, |x| < (n : F)} := rfl

theorem assignableSet_def :
    assignableSet F = {x | ∃ n : ℕ, 0 < n ∧ (n : F)⁻¹ < |x| ∧ |x| < (n : F)} := rfl

theorem infiniteSet_def : infiniteSet F = {x | ∀ n : ℕ, (n : F) < |x|} := rfl

theorem infinitesimalSet_def :
    infinitesimalSet F = {x | ∀ n : ℕ, 0 < n → |x| < (n : F)⁻¹} := rfl

theorem nonzeroInfinitesimalSet_def :
    nonzeroInfinitesimalSet F = infinitesimalSet F \ {0} := rfl

/-- Every assignable element is finite ($\mathbb{A} \subseteq \mathbb{L}$). -/
theorem assignableSet_subset_finiteSet : assignableSet F ⊆ finiteSet F := by
  rintro x ⟨n, _, _, hn⟩
  exact ⟨n, hn⟩

/-- Every infinitesimal element is finite ($\Omega \subseteq \mathbb{L}$). -/
theorem infinitesimalSet_subset_finiteSet : infinitesimalSet F ⊆ finiteSet F := by
  intro x hx
  exact ⟨1, by simpa using hx 1 Nat.one_pos⟩

/-- Every nonzero infinitesimal is infinitesimal ($\Omega_0 \subseteq \Omega$). -/
theorem nonzeroInfinitesimalSet_subset_infinitesimalSet :
    nonzeroInfinitesimalSet F ⊆ infinitesimalSet F :=
  Set.sdiff_subset

variable [IsStrictOrderedRing F]

/-- Zero is infinitesimal. -/
theorem zero_mem_infinitesimalSet : (0 : F) ∈ infinitesimalSet F := by
  intro n hn
  rw [abs_zero]
  positivity

/-- Zero is finite. -/
theorem zero_mem_finiteSet : (0 : F) ∈ finiteSet F :=
  ⟨1, by simp⟩

/-- Zero is not assignable. -/
theorem zero_notMem_assignableSet : (0 : F) ∉ assignableSet F := by
  rintro ⟨n, hn, hlt, _⟩
  rw [abs_zero] at hlt
  exact hlt.not_ge (by positivity)

/-- Zero is not infinitely large. -/
theorem zero_notMem_infiniteSet : (0 : F) ∉ infiniteSet F := by
  intro h
  have h0 := h 0
  simp at h0

/-- One is assignable. -/
theorem one_mem_assignableSet : (1 : F) ∈ assignableSet F := by
  refine ⟨2, by omega, ?_, ?_⟩ <;> norm_num

/-- One is finite. -/
theorem one_mem_finiteSet : (1 : F) ∈ finiteSet F :=
  ⟨2, by norm_num⟩

/-- Every natural number cast into `F` is finite. -/
theorem natCast_mem_finiteSet (n : ℕ) : (n : F) ∈ finiteSet F :=
  ⟨n + 1, by rw [abs_of_nonneg (Nat.cast_nonneg n)]; exact_mod_cast Nat.lt_succ_self n⟩

/-- Every positive natural number cast into `F` is assignable. -/
theorem pos_natCast_mem_assignableSet {n : ℕ} (hn : 0 < n) : (n : F) ∈ assignableSet F := by
  refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have h2 : (1 : F) ≤ (n : F) := by exact_mod_cast hn
    exact lt_of_le_of_lt' h2 (by
      rw [inv_lt_one_iff₀]
      right
      exact_mod_cast Nat.succ_lt_succ hn)
  · rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast Nat.lt_succ_self n

end ExplicitSubsetProps

section RationalSubfield

/-- The canonical order-preserving ring homomorphism `ℚ →+*o F` into any ordered field `F`
(`euler.tex:561`). -/
def ratCastOrderRingHom (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ℚ →+*o F :=
  ⟨Rat.castHom F, Rat.cast_mono⟩

theorem ratCastOrderRingHom_def (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ratCastOrderRingHom F = ⟨Rat.castHom F, Rat.cast_mono⟩ := rfl

@[simp, grind =]
theorem ratCastOrderRingHom_apply (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : ℚ) : ratCastOrderRingHom F q = (q : F) := rfl

/-- The rational embedding `ratCastOrderRingHom F : ℚ →+*o F` is strictly monotone
(`euler.tex:561`). -/
theorem ratCastOrderRingHom_strictMono (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : StrictMono (ratCastOrderRingHom F) :=
  Rat.cast_strictMono

/-- Any order-preserving ring homomorphism `ℚ →+*o F` coincides with `ratCastOrderRingHom F`,
making `ℚ` the smallest ordered field (`euler.tex:561`). -/
theorem ratCastOrderRingHom_unique (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℚ →+*o F) : f = ratCastOrderRingHom F := by
  ext q
  have h := map_ratCast f q
  rw [Rat.cast_id] at h
  exact h

/-- Every ordered field admits an injective order-preserving ring homomorphism from `ℚ`
(`euler.tex:561`). -/
theorem ratCast_orderRingHom_injective (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ f : ℚ →+*o F, Function.Injective f :=
  ⟨ratCastOrderRingHom F, (ratCastOrderRingHom_strictMono F).injective⟩

/-- Every rational number cast into `F` is finite (`euler.tex:561`). -/
theorem ratCast_mem_finiteSet (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : ℚ) : (q : F) ∈ finiteSet F := by
  obtain ⟨n, hn⟩ := exists_nat_gt |q|
  refine ⟨n, ?_⟩
  have hlt : ((|q| : ℚ) : F) < ((n : ℚ) : F) := Rat.cast_strictMono hn
  rw [Rat.cast_abs, Rat.cast_natCast] at hlt
  exact hlt

/-- Every nonzero rational number cast into `F` is assignable (`euler.tex:561`). -/
theorem ratCast_mem_assignableSet {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {q : ℚ} (hq : q ≠ 0) : (q : F) ∈ assignableSet F := by
  have hq_pos : 0 < |q| := abs_pos.mpr hq
  obtain ⟨n, hn⟩ := exists_nat_gt (max |q| |q|⁻¹)
  have hn_pos : 0 < n := by
    rw [← Nat.cast_pos (α := ℚ)]
    exact (lt_max_iff.mpr (Or.inl hq_pos)).trans hn
  have hlow : (n : ℚ)⁻¹ < |q| := by
    have hinv : |q|⁻¹ < (n : ℚ) := (le_max_right |q| |q|⁻¹).trans_lt hn
    have h := inv_strictAnti₀ (inv_pos.mpr hq_pos) hinv
    rwa [inv_inv] at h
  have hhigh : |q| < (n : ℚ) := (le_max_left |q| |q|⁻¹).trans_lt hn
  refine ⟨n, hn_pos, ?_, ?_⟩
  · have hlowF : (((n : ℚ)⁻¹ : ℚ) : F) < ((|q| : ℚ) : F) := Rat.cast_strictMono hlow
    rw [Rat.cast_inv, Rat.cast_natCast, Rat.cast_abs] at hlowF
    exact hlowF
  · have hhighF : ((|q| : ℚ) : F) < ((n : ℚ) : F) := Rat.cast_strictMono hhigh
    rw [Rat.cast_abs, Rat.cast_natCast] at hhighF
    exact hhighF

end RationalSubfield

section MembershipAndBasic

variable {F : Type*} [Field F] [LinearOrder F]

theorem infinitelyClose_def (x y : F) :
    infinitelyClose x y ↔ x - y ∈ infinitesimalSet F := Iff.rfl

@[simp, grind =]
theorem mem_finiteSet_iff {x : F} : x ∈ finiteSet F ↔ ∃ n : ℕ, |x| < (n : F) := Iff.rfl

@[simp, grind =]
theorem mem_assignableSet_iff {x : F} :
    x ∈ assignableSet F ↔ ∃ n : ℕ, 0 < n ∧ (n : F)⁻¹ < |x| ∧ |x| < (n : F) := Iff.rfl

@[simp, grind =]
theorem mem_infiniteSet_iff {x : F} : x ∈ infiniteSet F ↔ ∀ n : ℕ, (n : F) < |x| := Iff.rfl

@[simp, grind =]
theorem mem_infinitesimalSet_iff {x : F} :
    x ∈ infinitesimalSet F ↔ ∀ n : ℕ, 0 < n → |x| < (n : F)⁻¹ := Iff.rfl

/-- Characterization of nonzero infinitesimals as infinitesimals not equal to `0`. -/
theorem mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet {x : F} :
    x ∈ nonzeroInfinitesimalSet F ↔ x ∈ infinitesimalSet F ∧ x ≠ 0 := Iff.rfl

@[simp, grind =]
theorem mem_nonzeroInfinitesimalSet_iff {x : F} :
    x ∈ nonzeroInfinitesimalSet F ↔ (∀ n : ℕ, 0 < n → |x| < (n : F)⁻¹) ∧ x ≠ 0 := Iff.rfl

@[simp, grind =]
theorem infinitelyClose_iff {x y : F} :
    infinitelyClose x y ↔ ∀ n : ℕ, 0 < n → |x - y| < (n : F)⁻¹ := Iff.rfl

/-- Every nonzero infinitesimal is nonzero. -/
theorem ne_zero_of_mem_nonzeroInfinitesimalSet {x : F} (hx : x ∈ nonzeroInfinitesimalSet F) :
    x ≠ 0 :=
  hx.2

/-- Negation preserves finite elements. -/
theorem neg_mem_finiteSet {x : F} (hx : x ∈ finiteSet F) : -x ∈ finiteSet F := by
  simpa [abs_neg] using hx

/-- Negation preserves assignable elements. -/
theorem neg_mem_assignableSet {x : F} (hx : x ∈ assignableSet F) : -x ∈ assignableSet F := by
  simpa [abs_neg] using hx

/-- Negation preserves infinitely large elements. -/
theorem neg_mem_infiniteSet {x : F} (hx : x ∈ infiniteSet F) : -x ∈ infiniteSet F := by
  simpa [abs_neg] using hx

/-- Negation preserves infinitesimals. -/
theorem neg_mem_infinitesimalSet {x : F} (hx : x ∈ infinitesimalSet F) :
    -x ∈ infinitesimalSet F := by
  simpa [abs_neg] using hx

/-- Negation preserves nonzero infinitesimals. -/
theorem neg_mem_nonzeroInfinitesimalSet {x : F} (hx : x ∈ nonzeroInfinitesimalSet F) :
    -x ∈ nonzeroInfinitesimalSet F := by
  simpa [abs_neg] using hx

variable [IsStrictOrderedRing F]

/-- Absolute value preserves finite elements. -/
theorem abs_mem_finiteSet {x : F} (hx : x ∈ finiteSet F) : |x| ∈ finiteSet F := by
  simpa [abs_abs] using hx

/-- Absolute value preserves assignable elements. -/
theorem abs_mem_assignableSet {x : F} (hx : x ∈ assignableSet F) : |x| ∈ assignableSet F := by
  simpa [abs_abs] using hx

/-- Absolute value preserves infinitely large elements. -/
theorem abs_mem_infiniteSet {x : F} (hx : x ∈ infiniteSet F) : |x| ∈ infiniteSet F := by
  simpa [abs_abs] using hx

/-- Absolute value preserves infinitesimals. -/
theorem abs_mem_infinitesimalSet {x : F} (hx : x ∈ infinitesimalSet F) :
    |x| ∈ infinitesimalSet F := by
  simpa [abs_abs] using hx

/-- Absolute value preserves nonzero infinitesimals. -/
theorem abs_mem_nonzeroInfinitesimalSet {x : F} (hx : x ∈ nonzeroInfinitesimalSet F) :
    |x| ∈ nonzeroInfinitesimalSet F := by
  simpa [abs_abs] using hx

/-- Every assignable element is nonzero. -/
theorem ne_zero_of_mem_assignableSet {x : F} (hx : x ∈ assignableSet F) : x ≠ 0 := by
  rintro rfl
  exact zero_notMem_assignableSet F hx

/-- Every infinitely large element is nonzero. -/
theorem ne_zero_of_mem_infiniteSet {x : F} (hx : x ∈ infiniteSet F) : x ≠ 0 := by
  rintro rfl
  exact zero_notMem_infiniteSet F hx

end MembershipAndBasic

section ArchimedeanClassBridge

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- An element `x : F` is finite if and only if its `ArchimedeanClass` is non-negative. -/
theorem mem_finiteSet_iff_archimedeanClass_nonneg {x : F} :
    x ∈ finiteSet F ↔ 0 ≤ ArchimedeanClass.mk x := by
  change (∃ n : ℕ, |x| < (n : F)) ↔ ArchimedeanClass.mk (1 : F) ≤ ArchimedeanClass.mk x
  rw [ArchimedeanClass.mk_le_mk]
  simp only [abs_one, nsmul_eq_mul, mul_one]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, hn.le⟩, fun ⟨n, hn⟩ => ⟨n + 1, hn.trans_lt ?_⟩⟩
  exact_mod_cast Nat.lt_succ_self n

/-- An element `x : F` is infinitesimal if and only if its `ArchimedeanClass` is positive. -/
theorem mem_infinitesimalSet_iff_archimedeanClass_pos {x : F} :
    x ∈ infinitesimalSet F ↔ 0 < ArchimedeanClass.mk x := by
  change (∀ n : ℕ, 0 < n → |x| < (n : F)⁻¹) ↔ ArchimedeanClass.mk (1 : F) < ArchimedeanClass.mk x
  rw [ArchimedeanClass.mk_lt_mk]
  simp only [abs_one, nsmul_eq_mul]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
      have h1 := h n hn
      rw [← one_div, lt_div_iff₀ hnF, mul_comm] at h1
      exact h1
  · intro h n hn
    have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
    rw [← one_div, lt_div_iff₀ hnF, mul_comm]
    exact h n

/-- An element `x : F` is infinitely large if and only if its `ArchimedeanClass` is negative. -/
theorem mem_infiniteSet_iff_archimedeanClass_neg {x : F} :
    x ∈ infiniteSet F ↔ ArchimedeanClass.mk x < 0 := by
  change (∀ n : ℕ, (n : F) < |x|) ↔ ArchimedeanClass.mk x < ArchimedeanClass.mk (1 : F)
  rw [ArchimedeanClass.mk_lt_mk]
  simp

/-- An element `x : F` is assignable if and only if its `ArchimedeanClass` is `0`. -/
theorem mem_assignableSet_iff_archimedeanClass_eq_zero {x : F} :
    x ∈ assignableSet F ↔ ArchimedeanClass.mk x = 0 := by
  rw [eq_comm, eq_iff_le_not_lt, ← mem_finiteSet_iff_archimedeanClass_nonneg,
    ← mem_infinitesimalSet_iff_archimedeanClass_pos]
  constructor
  · rintro ⟨n, hn, hlow, hhigh⟩
    refine ⟨⟨n, hhigh⟩, fun hinf => ?_⟩
    exact hlow.not_gt (hinf n hn)
  · rintro ⟨⟨n₁, hn₁⟩, hninf⟩
    rw [mem_infinitesimalSet_iff] at hninf
    push Not at hninf
    obtain ⟨n₂, hn₂, hlow⟩ := hninf
    refine ⟨max n₁ n₂ + 1, Nat.succ_pos _, ?_, ?_⟩
    · have hlt : (n₂ : F) < ((max n₁ n₂ + 1 : ℕ) : F) := by
        exact_mod_cast Nat.lt_succ_of_le (le_max_right n₁ n₂)
      have hn₂pos : (0 : F) < (n₂ : F) := Nat.cast_pos.mpr hn₂
      exact lt_of_lt_of_le (inv_strictAnti₀ hn₂pos hlt) hlow
    · have hlt : (n₁ : F) < ((max n₁ n₂ + 1 : ℕ) : F) := by
        exact_mod_cast Nat.lt_succ_of_le (le_max_left n₁ n₂)
      exact hn₁.trans hlt

/-- Every finite element is infinitely close to the image of its standard part under an
order-preserving ring homomorphism `f : ℝ →+*o F`. -/
theorem infinitelyClose_stdPart_of_mem_finiteSet (f : ℝ →+*o F) {x : F}
    (hx : x ∈ finiteSet F) :
    infinitelyClose x (f (ArchimedeanClass.stdPart x)) := by
  rw [infinitelyClose_def, mem_infinitesimalSet_iff_archimedeanClass_pos]
  exact ArchimedeanClass.mk_sub_stdPart_pos f (mem_finiteSet_iff_archimedeanClass_nonneg.1 hx)

/-- If `x` is infinitely close to `f r` for `r : ℝ`, then `ArchimedeanClass.stdPart x = r`. -/
theorem stdPart_eq_of_infinitelyClose_real (f : ℝ →+*o F) {x : F} (r : ℝ)
    (h : infinitelyClose x (f r)) :
    ArchimedeanClass.stdPart x = r := by
  rw [infinitelyClose_def, mem_infinitesimalSet_iff_archimedeanClass_pos] at h
  have hfr : 0 ≤ ArchimedeanClass.mk (f r) :=
    ArchimedeanClass.mk_map_nonneg_of_archimedean f r
  have hx : 0 ≤ ArchimedeanClass.mk x := by
    have hmin := (le_min h.le hfr).trans (ArchimedeanClass.min_le_mk_add (x - f r) (f r))
    simpa [sub_add_cancel] using hmin
  exact (ArchimedeanClass.mk_sub_pos_iff f hx).1 h

end ArchimedeanClassBridge

section AssignableCharacterizations

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Characterization of infinitesimals via assignable elements (`euler.tex:583`). -/
theorem mem_infinitesimalSet_iff_forall_assignable {x : F} :
    x ∈ infinitesimalSet F ↔ ∀ a ∈ assignableSet F, |x| < |a| := by
  constructor
  · rintro hx a ⟨n, hn, hlow, _⟩
    exact (hx n hn).trans hlow
  · intro h n hn
    have hnonneg : (0 : F) ≤ (n : F)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hinv : (n : F)⁻¹ ∈ assignableSet F := by
      refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
      · rw [abs_of_nonneg hnonneg]
        exact inv_strictAnti₀ (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.lt_succ_self n)
      · rw [abs_of_nonneg hnonneg]
        have h1 : (n : F)⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]
          right
          exact_mod_cast hn
        exact h1.trans_lt (by exact_mod_cast Nat.succ_lt_succ hn)
    have hlt := h (n : F)⁻¹ hinv
    rwa [abs_of_nonneg hnonneg] at hlt

/-- Characterization of infinite elements via assignable elements (`euler.tex:584`). -/
theorem mem_infiniteSet_iff_forall_assignable {x : F} :
    x ∈ infiniteSet F ↔ ∀ a ∈ assignableSet F, |a| < |x| := by
  constructor
  · rintro hx a ⟨n, _, _, hhigh⟩
    exact hhigh.trans (hx n)
  · intro h n
    have hm : ((max n 1 : ℕ) : F) ∈ assignableSet F :=
      pos_natCast_mem_assignableSet F (lt_of_lt_of_le Nat.one_pos (le_max_right n 1))
    have hlt := h ((max n 1 : ℕ) : F) hm
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hlt
    exact lt_of_le_of_lt (by exact_mod_cast le_max_left n 1) hlt

/-- Positive infinite elements are those greater than every assignable element (`euler.tex:818`). -/
theorem pos_mem_infiniteSet_iff_forall_assignable {x : F} (hx : 0 ≤ x) :
    x ∈ infiniteSet F ↔ ∀ a ∈ assignableSet F, a < x := by
  rw [mem_infiniteSet_iff_forall_assignable, abs_of_nonneg hx]
  refine ⟨fun h a ha => (le_abs_self a).trans_lt (h a ha), fun h a ha => ?_⟩
  exact h |a| (abs_mem_assignableSet ha)

/-- Characterization of nonzero infinitesimals via assignable elements (`euler.tex:851`). -/
theorem mem_nonzeroInfinitesimalSet_iff_forall_assignable {x : F} :
    x ∈ nonzeroInfinitesimalSet F ↔ ∀ a ∈ assignableSet F, 0 < |x| ∧ |x| < |a| := by
  rw [mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet,
    mem_infinitesimalSet_iff_forall_assignable, abs_pos, and_comm]
  exact ⟨fun ⟨hx0, hx⟩ a ha => ⟨hx0, hx a ha⟩,
    fun h => ⟨(h 1 (one_mem_assignableSet F)).1, fun a ha => (h a ha).2⟩⟩

end AssignableCharacterizations

section Partitions

variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Assignable elements are precisely finite non-infinitesimal elements (`euler.tex:962`). -/
theorem assignableSet_eq_finiteSet_sdiff_infinitesimalSet :
    assignableSet F = finiteSet F \ infinitesimalSet F := by
  ext x
  rw [Set.mem_sdiff, mem_assignableSet_iff_archimedeanClass_eq_zero,
    mem_finiteSet_iff_archimedeanClass_nonneg, mem_infinitesimalSet_iff_archimedeanClass_pos,
    eq_comm, eq_iff_le_not_lt]

/-- Finite elements partition into assignable elements and infinitesimals. -/
theorem finiteSet_eq_assignableSet_union_infinitesimalSet :
    finiteSet F = assignableSet F ∪ infinitesimalSet F := by
  ext x
  rw [Set.mem_union, mem_finiteSet_iff_archimedeanClass_nonneg,
    mem_assignableSet_iff_archimedeanClass_eq_zero, mem_infinitesimalSet_iff_archimedeanClass_pos,
    le_iff_eq_or_lt, eq_comm]

end Partitions

/-- Trichotomy of an ordered field into infinitesimal, assignable, and infinite elements. -/
theorem trichotomy_orderedField {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) :
    x ∈ infinitesimalSet F ∨ x ∈ assignableSet F ∨ x ∈ infiniteSet F := by
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos, mem_assignableSet_iff_archimedeanClass_eq_zero,
    mem_infiniteSet_iff_archimedeanClass_neg]
  rcases lt_trichotomy (ArchimedeanClass.mk x) 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

section OmegaPsiRules

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The product of an infinitely large element and an assignable element is infinitely large. -/
theorem infiniteSet_mul_assignable_mem {x y : F} (hx : x ∈ infiniteSet F)
    (hy : y ∈ assignableSet F) : x * y ∈ infiniteSet F := by
  rw [mem_infiniteSet_iff_archimedeanClass_neg] at hx ⊢
  rw [mem_assignableSet_iff_archimedeanClass_eq_zero] at hy
  rw [ArchimedeanClass.mk_mul, hy, add_zero]
  exact hx

/-- The sum of two infinitesimals is infinitesimal ($\Omega_1$). -/
theorem infinitesimalSet_add_mem {x y : F} (hx : x ∈ infinitesimalSet F)
    (hy : y ∈ infinitesimalSet F) : x + y ∈ infinitesimalSet F := by
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos] at hx hy ⊢
  exact (lt_min hx hy).trans_le (ArchimedeanClass.min_le_mk_add x y)

/-- The difference of two infinitesimals is infinitesimal. -/
theorem infinitesimalSet_sub_mem {x y : F} (hx : x ∈ infinitesimalSet F)
    (hy : y ∈ infinitesimalSet F) : x - y ∈ infinitesimalSet F := by
  rw [sub_eq_add_neg]
  exact infinitesimalSet_add_mem hx (neg_mem_infinitesimalSet hy)

/-- The product of two infinitesimals is infinitesimal ($\Omega_1$). -/
theorem infinitesimalSet_mul_mem {x y : F} (hx : x ∈ infinitesimalSet F)
    (hy : y ∈ infinitesimalSet F) : x * y ∈ infinitesimalSet F := by
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos] at hx hy ⊢
  rw [ArchimedeanClass.mk_mul]
  exact hx.trans_le (le_add_of_nonneg_right hy.le)

/-- The product of an infinitesimal and an assignable element is infinitesimal ($\Omega_2$). -/
theorem infinitesimalSet_mul_assignable_mem {x y : F} (hx : x ∈ infinitesimalSet F)
    (hy : y ∈ assignableSet F) : x * y ∈ infinitesimalSet F := by
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos] at hx ⊢
  rw [mem_assignableSet_iff_archimedeanClass_eq_zero] at hy
  rw [ArchimedeanClass.mk_mul, hy, add_zero]
  exact hx

/-- The product of an infinitesimal and a finite element is infinitesimal. -/
theorem infinitesimalSet_mul_finite_mem {x y : F} (hx : x ∈ infinitesimalSet F)
    (hy : y ∈ finiteSet F) : x * y ∈ infinitesimalSet F := by
  obtain ⟨m, hm⟩ := hy
  have hmpos : 0 < m := by
    by_contra hmle
    have hmz : m = 0 := Nat.eq_zero_of_not_pos hmle
    subst hmz
    rw [Nat.cast_zero] at hm
    exact (abs_nonneg y).not_gt hm
  intro n hn
  rw [abs_mul]
  have hmul := mul_lt_mul'' (hx (n * m) (Nat.mul_pos hn hmpos)) hm (abs_nonneg x) (abs_nonneg y)
  have hn_ne : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have heq : ((n * m : ℕ) : F)⁻¹ * (m : F) = (n : F)⁻¹ := by
    push_cast
    field_simp
  rwa [heq] at hmul

/-- The sum of two finite elements is finite. -/
theorem finiteSet_add_mem {x y : F} (hx : x ∈ finiteSet F) (hy : y ∈ finiteSet F) :
    x + y ∈ finiteSet F := by
  rw [mem_finiteSet_iff_archimedeanClass_nonneg] at hx hy ⊢
  exact (le_min hx hy).trans (ArchimedeanClass.min_le_mk_add x y)

/-- The difference of two finite elements is finite. -/
theorem finiteSet_sub_mem {x y : F} (hx : x ∈ finiteSet F) (hy : y ∈ finiteSet F) :
    x - y ∈ finiteSet F := by
  rw [sub_eq_add_neg]
  exact finiteSet_add_mem hx (neg_mem_finiteSet hy)

/-- The product of two finite elements is finite. -/
theorem finiteSet_mul_mem {x y : F} (hx : x ∈ finiteSet F) (hy : y ∈ finiteSet F) :
    x * y ∈ finiteSet F := by
  rw [mem_finiteSet_iff_archimedeanClass_nonneg] at hx hy ⊢
  rw [ArchimedeanClass.mk_mul]
  exact add_nonneg hx hy

/-- The product of two assignable elements is assignable. -/
theorem assignableSet_mul_mem {x y : F} (hx : x ∈ assignableSet F) (hy : y ∈ assignableSet F) :
    x * y ∈ assignableSet F := by
  rw [mem_assignableSet_iff_archimedeanClass_eq_zero] at hx hy ⊢
  simp [ArchimedeanClass.mk_mul, hx, hy]

/-- The reciprocal of an assignable element is assignable ($\Omega_3$). -/
theorem assignableSet_inv_mem {x : F} (hx : x ∈ assignableSet F) : x⁻¹ ∈ assignableSet F := by
  rw [mem_assignableSet_iff_archimedeanClass_eq_zero] at hx ⊢
  simp [ArchimedeanClass.mk_inv, hx]

/-- For nonzero `x`, `x` is infinitesimal if and only if `x⁻¹` is infinitely large ($\Omega_4$). -/
theorem inv_mem_infiniteSet_iff {x : F} (hx : x ≠ 0) :
    x ∈ infinitesimalSet F ↔ x⁻¹ ∈ infiniteSet F := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  rw [mem_infinitesimalSet_iff, mem_infiniteSet_iff]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using inv_pos.mpr hxpos
    · rw [abs_inv]
      exact (lt_inv_comm₀ hxpos (Nat.cast_pos.mpr hn)).1 (h n hn)
  · intro h n hn
    rw [lt_inv_comm₀ hxpos (Nat.cast_pos.mpr hn), ← abs_inv]
    exact h n

/-- The reciprocal of an infinitely large element is a nonzero infinitesimal. -/
theorem inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet {x : F} (hx : x ∈ infiniteSet F) :
    x⁻¹ ∈ nonzeroInfinitesimalSet F := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_infiniteSet hx
  refine ⟨?_, inv_ne_zero hx0⟩
  rw [inv_mem_infiniteSet_iff (inv_ne_zero hx0), inv_inv]
  exact hx

/-- The reciprocal of a nonzero infinitesimal is infinitely large. -/
theorem inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet {x : F}
    (hx : x ∈ nonzeroInfinitesimalSet F) : x⁻¹ ∈ infiniteSet F :=
  (inv_mem_infiniteSet_iff hx.2).1 hx.1

/-- For `x ∈ Ψ` and `y ∈ A`, there exists `z ∈ Ω` such that `x * z = y` ($\Omega_5$). -/
theorem exists_infinitesimal_mul_eq_assignable {x y : F} (hx : x ∈ infiniteSet F)
    (hy : y ∈ assignableSet F) : ∃ z ∈ infinitesimalSet F, x * z = y := by
  refine ⟨y / x, ?_, mul_div_cancel₀ y (ne_zero_of_mem_infiniteSet hx)⟩
  rw [div_eq_mul_inv, mul_comm]
  exact infinitesimalSet_mul_assignable_mem
    (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hx).1 hy

/-- For `x ∈ Ψ` and `y ∈ L`, there exists `z ∈ Ω` such that `x * z = y`. -/
theorem exists_infinitesimal_mul_eq_finite {x y : F} (hx : x ∈ infiniteSet F)
    (hy : y ∈ finiteSet F) : ∃ z ∈ infinitesimalSet F, x * z = y := by
  refine ⟨y / x, ?_, mul_div_cancel₀ y (ne_zero_of_mem_infiniteSet hx)⟩
  rw [div_eq_mul_inv, mul_comm]
  exact infinitesimalSet_mul_finite_mem
    (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hx).1 hy

/-- Reflexivity of `infinitelyClose`. -/
theorem infinitelyClose_refl (x : F) : infinitelyClose x x := by
  rw [infinitelyClose_def, sub_self]
  exact zero_mem_infinitesimalSet F

/-- Transitivity of `infinitelyClose`. -/
theorem infinitelyClose_trans {x y z : F} (hxy : infinitelyClose x y)
    (hyz : infinitelyClose y z) : infinitelyClose x z := by
  rw [infinitelyClose_def]
  have hsub : x - z = (x - y) + (y - z) := by ring
  rw [hsub]
  exact infinitesimalSet_add_mem hxy hyz

end OmegaPsiRules

/-- Symmetry of `infinitelyClose`. -/
theorem infinitelyClose_symm {F : Type*} [Field F] [LinearOrder F] {x y : F}
    (h : infinitelyClose x y) : infinitelyClose y x := by
  rw [infinitelyClose_def, ← neg_sub]
  exact neg_mem_infinitesimalSet h

/-- The relation `infinitelyClose` (`≈`) is an equivalence relation on `F`. -/
theorem equivalence_infinitelyClose (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : Equivalence (infinitelyClose (F := F)) where
  refl := infinitelyClose_refl
  symm := infinitelyClose_symm
  trans := infinitelyClose_trans

section InfinitelyCloseOperations

variable {F : Type*} [Field F] [LinearOrder F]

/-- Negation preserves `infinitelyClose`. -/
theorem infinitelyClose_neg {x y : F} (h : infinitelyClose x y) : infinitelyClose (-x) (-y) := by
  rw [infinitelyClose_def]
  have hsub : -x - -y = -(x - y) := by ring
  rw [hsub]
  exact neg_mem_infinitesimalSet h

variable [IsStrictOrderedRing F]

/-- Addition preserves `infinitelyClose`. -/
theorem infinitelyClose_add {x₁ y₁ x₂ y₂ : F} (h₁ : infinitelyClose x₁ y₁)
    (h₂ : infinitelyClose x₂ y₂) : infinitelyClose (x₁ + x₂) (y₁ + y₂) := by
  rw [infinitelyClose_def]
  have hsub : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by ring
  rw [hsub]
  exact infinitesimalSet_add_mem h₁ h₂

/-- Subtraction preserves `infinitelyClose`. -/
theorem infinitelyClose_sub {x₁ y₁ x₂ y₂ : F} (h₁ : infinitelyClose x₁ y₁)
    (h₂ : infinitelyClose x₂ y₂) : infinitelyClose (x₁ - x₂) (y₁ - y₂) := by
  rw [infinitelyClose_def]
  have hsub : (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) := by ring
  rw [hsub]
  exact infinitesimalSet_sub_mem h₁ h₂

/-- Multiplication preserves `infinitelyClose` on finite elements. -/
theorem infinitelyClose_mul_of_finite {x₁ y₁ x₂ y₂ : F} (h₁ : infinitelyClose x₁ y₁)
    (h₂ : infinitelyClose x₂ y₂) (hx₁ : x₁ ∈ finiteSet F) (hx₂ : x₂ ∈ finiteSet F) :
    infinitelyClose (x₁ * x₂) (y₁ * y₂) := by
  have hy₂ : y₂ ∈ finiteSet F := by
    have heq : y₂ = x₂ - (x₂ - y₂) := by ring
    rw [heq]
    exact finiteSet_sub_mem hx₂ (infinitesimalSet_subset_finiteSet F h₂)
  rw [infinitelyClose_def]
  have hsub : x₁ * x₂ - y₁ * y₂ = (x₁ - y₁) * y₂ + (x₂ - y₂) * x₁ := by ring
  rw [hsub]
  exact infinitesimalSet_add_mem
    (infinitesimalSet_mul_finite_mem h₁ hy₂) (infinitesimalSet_mul_finite_mem h₂ hx₁)

/-- Division preserves `infinitelyClose` for finite numerators and assignable denominators. -/
theorem infinitelyClose_div_of_assignable {x₁ y₁ x₂ y₂ : F} (h₁ : infinitelyClose x₁ y₁)
    (h₂ : infinitelyClose x₂ y₂) (hx₁ : x₁ ∈ finiteSet F) (hx₂ : x₂ ∈ assignableSet F) :
    infinitelyClose (x₁ / x₂) (y₁ / y₂) := by
  have hy₂ : y₂ ∈ assignableSet F := by
    rw [mem_assignableSet_iff_archimedeanClass_eq_zero] at hx₂ ⊢
    rw [infinitelyClose_def, mem_infinitesimalSet_iff_archimedeanClass_pos] at h₂
    have heq : y₂ = x₂ - (x₂ - y₂) := by ring
    rw [heq, ArchimedeanClass.mk_sub_eq_mk_left (hx₂.trans_lt h₂), hx₂]
  have hy₁ : y₁ ∈ finiteSet F := by
    have heq : y₁ = x₁ - (x₁ - y₁) := by ring
    rw [heq]
    exact finiteSet_sub_mem hx₁ (infinitesimalSet_subset_finiteSet F h₁)
  have hx₂_ne : x₂ ≠ 0 := ne_zero_of_mem_assignableSet hx₂
  have hy₂_ne : y₂ ≠ 0 := ne_zero_of_mem_assignableSet hy₂
  rw [infinitelyClose_def]
  have hsub : x₁ / x₂ - y₁ / y₂ = (x₁ - y₁) * x₂⁻¹ + (y₂ - x₂) * (y₁ * (x₂⁻¹ * y₂⁻¹)) := by
    field_simp
    ring
  rw [hsub]
  refine infinitesimalSet_add_mem
    (infinitesimalSet_mul_assignable_mem h₁ (assignableSet_inv_mem hx₂))
    (infinitesimalSet_mul_finite_mem (infinitelyClose_symm h₂) (finiteSet_mul_mem hy₁ ?_))
  exact assignableSet_subset_finiteSet F
    (assignableSet_mul_mem (assignableSet_inv_mem hx₂) (assignableSet_inv_mem hy₂))

end InfinitelyCloseOperations

section ArchimedeanAndCompleteness

/-- Archimedean axiom `(A1)` (`euler.tex:615`): for `0 < x < y`, some natural multiple
`(n : F) * x` exceeds `y`. -/
def ArchimedeanComparisonProp (F : Type*) [Field F] [LinearOrder F] : Prop :=
  ∀ x y : F, 0 < x → x < y → ∃ n : ℕ, (n : F) * x > y

/-- Archimedean axiom `(A2)` (`euler.tex:616`): every element `x : F` is exceeded by some
natural number `(n : F)`. -/
def ArchimedeanNatAboveProp (F : Type*) [Field F] [LinearOrder F] : Prop :=
  ∀ x : F, ∃ n : ℕ, (n : F) > x

/-- Archimedean axiom `(A3)` (`euler.tex:620`): `0` is the only infinitesimal in `F`. -/
def InfinitesimalTrivialProp (F : Type*) [Field F] [LinearOrder F] : Prop :=
  infinitesimalSet F = {0}

/-- Dedekind cut completeness axiom `(CA)` (`euler.tex:633`). -/
def DedekindCompleteProp (F : Type*) [LinearOrder F] : Prop :=
  ∀ L U : Set F, L.Nonempty → U.Nonempty → (∀ x, x ∈ L ∨ x ∈ U) →
    (∀ y ∈ L, ∀ z ∈ U, y < z) → ∃ x : F, ∀ y ∈ L, ∀ z ∈ U, y ≤ x ∧ x ≤ z

theorem DedekindCompleteProp_def (F : Type*) [LinearOrder F] :
    DedekindCompleteProp F ↔
      ∀ L U : Set F, L.Nonempty → U.Nonempty → (∀ x, x ∈ L ∨ x ∈ U) →
        (∀ y ∈ L, ∀ z ∈ U, y < z) → ∃ x : F, ∀ y ∈ L, ∀ z ∈ U, y ≤ x ∧ x ≤ z :=
  Iff.rfl

@[simp, grind =]
theorem dedekindCompleteProp_iff (F : Type*) [LinearOrder F] :
    DedekindCompleteProp F ↔
      ∀ L U : Set F, L.Nonempty → U.Nonempty → (∀ x, x ∈ L ∨ x ∈ U) →
        (∀ y ∈ L, ∀ z ∈ U, y < z) → ∃ x : F, ∀ y ∈ L, ∀ z ∈ U, y ≤ x ∧ x ≤ z :=
  Iff.rfl

variable (F : Type*) [Field F] [LinearOrder F]

theorem ArchimedeanComparisonProp_def :
    ArchimedeanComparisonProp F ↔ ∀ x y : F, 0 < x → x < y → ∃ n : ℕ, (n : F) * x > y :=
  Iff.rfl

@[simp, grind =]
theorem archimedeanComparisonProp_iff :
    ArchimedeanComparisonProp F ↔ ∀ x y : F, 0 < x → x < y → ∃ n : ℕ, (n : F) * x > y :=
  Iff.rfl

theorem ArchimedeanNatAboveProp_def :
    ArchimedeanNatAboveProp F ↔ ∀ x : F, ∃ n : ℕ, (n : F) > x :=
  Iff.rfl

@[simp, grind =]
theorem archimedeanNatAboveProp_iff :
    ArchimedeanNatAboveProp F ↔ ∀ x : F, ∃ n : ℕ, (n : F) > x :=
  Iff.rfl

theorem InfinitesimalTrivialProp_def :
    InfinitesimalTrivialProp F ↔ infinitesimalSet F = {0} :=
  Iff.rfl

@[simp, grind =]
theorem infinitesimalTrivialProp_iff :
    InfinitesimalTrivialProp F ↔ infinitesimalSet F = {0} :=
  Iff.rfl

variable [IsStrictOrderedRing F]

/-- Equivalence of Mathlib's `Archimedean F` with `(A1)`, `(A2)`, and `(A3)`
(`euler.tex:613-621`). -/
theorem archimedean_tfae :
    List.TFAE
      [Archimedean F, ArchimedeanComparisonProp F, ArchimedeanNatAboveProp F,
        InfinitesimalTrivialProp F] := by
  tfae_have 1 → 2 := by
    intro _ x y hx _
    obtain ⟨n, hn⟩ := Archimedean.arch y hx
    rw [nsmul_eq_mul] at hn
    refine ⟨n + 1, hn.trans_lt ?_⟩
    push_cast
    linarith
  tfae_have 2 → 3 := by
    intro hcomp x
    rcases le_or_gt x 1 with hx | hx
    · exact ⟨2, lt_of_le_of_lt hx (by norm_num)⟩
    · obtain ⟨n, hn⟩ := hcomp 1 x one_pos hx
      exact ⟨n, by simpa using hn⟩
  tfae_have 3 → 4 := by
    intro hnat
    ext x
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, ?_⟩
    · by_contra hx0
      have habs : 0 < |x|⁻¹ := inv_pos.mpr (abs_pos.mpr hx0)
      obtain ⟨n, hn⟩ := hnat |x|⁻¹
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [Nat.cast_zero] at hn
        exact habs.not_gt hn
      · have hinv := inv_strictAnti₀ habs hn
        rw [inv_inv] at hinv
        exact (hx n hn0).not_gt hinv
    · rintro rfl
      exact zero_mem_infinitesimalSet F
  tfae_have 4 → 1 := by
    intro htriv
    refine ⟨fun x y hy => ?_⟩
    by_contra hnot
    push Not at hnot
    have hxpos : 0 < x := by
      have h0 := hnot 0
      simp only [zero_nsmul] at h0
      exact h0
    have hyx : y / x ∈ infinitesimalSet F := by
      intro n hn
      rw [abs_of_pos (div_pos hy hxpos), ← one_div, lt_div_iff₀ (Nat.cast_pos.mpr hn),
        div_mul_eq_mul_div, div_lt_one hxpos, mul_comm]
      have hn_mul := hnot n
      rw [nsmul_eq_mul] at hn_mul
      exact hn_mul
    rw [htriv, Set.mem_singleton_iff, div_eq_zero_iff] at hyx
    rcases hyx with rfl | rfl
    · exact lt_irrefl 0 hy
    · exact lt_irrefl 0 hxpos
  tfae_finish

variable {F}

/-- Every non-Archimedean ordered field contains a nonzero infinitesimal (`euler.tex:624-627`). -/
theorem exists_nonzeroInfinitesimal_of_not_archimedean (h : ¬ Archimedean F) :
    (nonzeroInfinitesimalSet F).Nonempty := by
  by_contra hnot
  apply h
  have hiff := (archimedean_tfae F).out 1 4
  rw [hiff]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_infinitesimalSet F, fun x hx => ?_⟩
  by_contra hx0
  exact hnot ⟨x, hx, hx0⟩

/-- Every non-Archimedean ordered field contains an infinitely large element. -/
theorem exists_infinite_of_not_archimedean (h : ¬ Archimedean F) :
    (infiniteSet F).Nonempty := by
  obtain ⟨ε, hε⟩ := exists_nonzeroInfinitesimal_of_not_archimedean h
  exact ⟨ε⁻¹, inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet hε⟩

/-- Scaling a nonzero infinitesimal `ε ∈ Ω₀` by a positive natural number `n` (`euler.tex:624`). -/
theorem nonArchimedean_infinitesimal_scales {ε : F} (hε : ε ∈ nonzeroInfinitesimalSet F)
    {n : ℕ} (hn : 0 < n) :
    ε / (n : F) ∈ nonzeroInfinitesimalSet F ∧
    (n : F) * ε ∈ nonzeroInfinitesimalSet F ∧
    (n : F) / ε ∈ infiniteSet F ∧
    ((n : F) * ε)⁻¹ ∈ infiniteSet F := by
  have hnA : (n : F) ∈ assignableSet F := pos_natCast_mem_assignableSet F hn
  have hn_ne : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : (n : F) * ε ∈ nonzeroInfinitesimalSet F := by
    refine ⟨?_, mul_ne_zero hn_ne hε.2⟩
    rw [mul_comm]
    exact infinitesimalSet_mul_assignable_mem hε.1 hnA
  refine ⟨?_, hmul, ?_, inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet hmul⟩
  · refine ⟨?_, div_ne_zero hε.2 hn_ne⟩
    rw [div_eq_mul_inv]
    exact infinitesimalSet_mul_assignable_mem hε.1 (assignableSet_inv_mem hnA)
  · rw [div_eq_mul_inv, mul_comm]
    exact infiniteSet_mul_assignable_mem
      (inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet hε) hnA

/-- Every Dedekind-complete ordered field is Archimedean (`euler.tex:638`). -/
theorem archimedean_of_dedekindComplete (h : DedekindCompleteProp F) : Archimedean F := by
  have hiff := (archimedean_tfae F).out 1 3
  rw [hiff, archimedeanNatAboveProp_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  let L : Set F := {y | ∃ n : ℕ, y ≤ (n : F)}
  let U : Set F := {z | ∀ n : ℕ, (n : F) < z}
  have hL : L.Nonempty := ⟨0, ⟨0, Nat.cast_zero.ge⟩⟩
  have hU : U.Nonempty := ⟨x + 1, fun n => lt_of_le_of_lt (hx n) (lt_add_one x)⟩
  have hLU : ∀ w, w ∈ L ∨ w ∈ U := by
    intro w
    by_cases hw : ∃ n : ℕ, w ≤ (n : F)
    · exact Or.inl hw
    · push Not at hw
      exact Or.inr hw
  have hlt : ∀ y ∈ L, ∀ z ∈ U, y < z := by
    rintro y ⟨n, hn⟩ z hz
    exact lt_of_le_of_lt hn (hz n)
  obtain ⟨c, hc⟩ := h L U hL hU hLU hlt
  have h0L : (0 : F) ∈ L := ⟨0, Nat.cast_zero.ge⟩
  have hxU : x + 1 ∈ U := fun n => lt_of_le_of_lt (hx n) (lt_add_one x)
  have hc_in_U : c ∈ U := by
    intro n
    have hsucc : ((n + 1 : ℕ) : F) ≤ c :=
      (hc ((n + 1 : ℕ) : F) ⟨n + 1, le_rfl⟩ (x + 1) hxU).1
    push_cast at hsucc
    linarith
  have hc1_in_U : c - 1 ∈ U := by
    intro n
    have hsucc := hc_in_U (n + 1)
    push_cast at hsucc
    linarith
  have hle : c ≤ c - 1 := (hc 0 h0L (c - 1) hc1_in_U).2
  linarith

/-- The field `ℝ` of real numbers satisfies Dedekind completeness (`euler.tex:631-633`). -/
theorem dedekindComplete_real : DedekindCompleteProp ℝ := by
  intro L U hL hU _ hlt
  obtain ⟨z₀, hz₀⟩ := hU
  have hbdd : BddAbove L := ⟨z₀, fun y hy => (hlt y hy z₀ hz₀).le⟩
  exact ⟨sSup L, fun y hy z hz => ⟨le_csSup hbdd hy, csSup_le hL fun w hw => (hlt w hw z hz).le⟩⟩

end ArchimedeanAndCompleteness

/-- Any Dedekind-complete ordered field is order-ring isomorphic to `ℝ` (`euler.tex:638`). -/
theorem dedekindComplete_orderRingIso_real {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (h : DedekindCompleteProp F) : Nonempty (F ≃+*o ℝ) := by
  classical
  let cutProof : ∀ S : Set F, S.Nonempty → BddAbove S →
      ∃ x : F, ∀ y ∈ (upperBounds S)ᶜ, ∀ z ∈ upperBounds S, y ≤ x ∧ x ≤ z := fun S hne hbdd =>
    h (upperBounds S)ᶜ (upperBounds S)
      ⟨hne.some - 1, fun hub => (sub_lt_self hne.some zero_lt_one).not_ge (hub hne.some_mem)⟩
      hbdd (fun x => (em (x ∈ upperBounds S)).symm)
      (fun y hy z hz => lt_of_not_ge fun hzy => hy fun s hs => (hz hs).trans hzy)
  let sSupFn : Set F → F := fun S =>
    if hS : S.Nonempty ∧ BddAbove S then Classical.choose (cutProof S hS.1 hS.2) else 0
  have hsSup_lub : ∀ S : Set F, BddAbove S → S.Nonempty → IsLUB S (sSupFn S) := by
    intro S hbdd hne
    have hsSup_eq : sSupFn S = Classical.choose (cutProof S hne hbdd) := by
      dsimp only [sSupFn]
      exact dite_eq_left ⟨hne, hbdd⟩
    rw [hsSup_eq]
    set c := Classical.choose (cutProof S hne hbdd)
    have hspec := Classical.choose_spec (cutProof S hne hbdd)
    have hy₀ : hne.some - 1 ∈ (upperBounds S)ᶜ := fun hub =>
      (sub_lt_self hne.some zero_lt_one).not_ge (hub hne.some_mem)
    refine ⟨?_, fun z hz => (hspec _ hy₀ z hz).2⟩
    by_contra hc_not_ub
    rw [upperBounds, Set.mem_ofPred_eq] at hc_not_ub
    push Not at hc_not_ub
    obtain ⟨s, hs, hcs⟩ := hc_not_ub
    let m : F := (c + s) / 2
    have hcm : c < m := left_lt_add_div_two.mpr hcs
    have hms : m < s := add_div_two_lt_right.mpr hcs
    have hm_not_ub : m ∈ (upperBounds S)ᶜ := fun hub => hms.not_ge (hub hs)
    obtain ⟨z₀, hz₀⟩ := hbdd
    exact hcm.not_ge (hspec m hm_not_ub z₀ hz₀).1
  let instSup : SupSet F := ⟨sSupFn⟩
  let ccl : ConditionallyCompleteLattice F :=
    @conditionallyCompleteLatticeOfLatticeOfsSup F _ instSup hsSup_lub
  let cclo : ConditionallyCompleteLinearOrder F :=
    { ccl, ‹LinearOrder F› with
      csSup_of_not_bddAbove := fun S hnb => by
        change sSupFn S = sSupFn ∅
        dsimp only [sSupFn]
        rw [dite_eq_right (fun ⟨_, hb⟩ => hnb hb),
          dite_eq_right (fun ⟨hne, _⟩ => by simp at hne)]
      csInf_of_not_bddBelow := fun S hnb => by
        change sSupFn (lowerBounds S) = sSupFn (lowerBounds ∅)
        have h1 : ¬ (lowerBounds S).Nonempty := fun ⟨x, hx⟩ => hnb ⟨x, hx⟩
        have h2 : ¬ BddAbove (lowerBounds (∅ : Set F)) := by
          rw [lowerBounds_empty]
          exact fun ⟨x, hx⟩ => (lt_add_one x).not_ge (hx (Set.mem_univ (x + 1)))
        dsimp only [sSupFn]
        rw [dite_eq_right (fun ⟨hne, _⟩ => h1 hne),
          dite_eq_right (fun ⟨_, hb⟩ => h2 hb)] }
  exact ⟨@ConditionallyCompleteLinearOrderedField.inducedOrderRingIso F ℝ _ cclo _ _ _ _⟩

/-- Any two Dedekind-complete ordered fields are order-ring isomorphic (`euler.tex:638`). -/
theorem dedekindComplete_orderRingIso {F G : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Field G] [LinearOrder G] [IsStrictOrderedRing G]
    (hF : DedekindCompleteProp F) (hG : DedekindCompleteProp G) : Nonempty (F ≃+*o G) := by
  obtain ⟨eF⟩ := dedekindComplete_orderRingIso_real hF
  obtain ⟨eG⟩ := dedekindComplete_orderRingIso_real hG
  exact ⟨eF.trans eG.symm⟩

/-- Every Archimedean ordered field embeds into `ℝ` via an injective order-ring homomorphism
(`euler.tex:638`). -/
theorem archimedean_orderRingHom_real_injective (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F] :
    ∃ f : F →+*o ℝ, Function.Injective f := by
  let f : F →+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ
  have hlt : ∀ {a b : F}, a < b → f a < f b := by
    intro a b hab
    rw [lt_iff_le_and_ne]
    refine ⟨OrderHomClass.mono f hab.le, fun heq => ?_⟩
    have h1 : f ((b - a)⁻¹) * f (b - a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), map_one]
    rw [map_sub, heq, sub_self, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨f, fun x y hxy => ?_⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact (hlt h).ne hxy |>.elim
  · rfl
  · exact (hlt h).ne hxy.symm |>.elim

/-- Any strict ordered-field extension of `ℝ` is non-Archimedean (`euler.tex:638-639`). -/
theorem not_archimedean_of_strict_real_extension {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (f : ℝ →+*o F)
    (hf : ¬ Function.Surjective f) : ¬ Archimedean F := by
  intro harch
  apply hf
  intro x
  have hnat : ArchimedeanNatAboveProp F := (archimedean_tfae F).out 1 3 |>.1 harch
  have hxfin : x ∈ finiteSet F := by
    obtain ⟨n₁, hn₁⟩ := hnat x
    obtain ⟨n₂, hn₂⟩ := hnat (-x)
    refine ⟨max n₁ n₂ + 1, ?_⟩
    rw [abs_lt]
    have h1 : (n₁ : F) < ((max n₁ n₂ + 1 : ℕ) : F) := by
      exact_mod_cast Nat.lt_succ_of_le (le_max_left n₁ n₂)
    have h2 : (n₂ : F) < ((max n₁ n₂ + 1 : ℕ) : F) := by
      exact_mod_cast Nat.lt_succ_of_le (le_max_right n₁ n₂)
    exact ⟨by linarith, by linarith⟩
  have hclose := infinitelyClose_stdPart_of_mem_finiteSet f hxfin
  have htriv : InfinitesimalTrivialProp F := (archimedean_tfae F).out 1 4 |>.1 harch
  rw [infinitelyClose_def, htriv, Set.mem_singleton_iff, sub_eq_zero] at hclose
  exact ⟨ArchimedeanClass.stdPart x, hclose.symm⟩

/-- Any strict ordered-field extension of `ℝ` is non-Archimedean and contains both nonzero
infinitesimals and infinitely large elements (`euler.tex:638-639`). -/
theorem strict_real_extension_nonArchimedean_witnesses {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (f : ℝ →+*o F) (hf : ¬ Function.Surjective f) :
    ¬ Archimedean F ∧ (nonzeroInfinitesimalSet F).Nonempty ∧ (infiniteSet F).Nonempty := by
  have hna := not_archimedean_of_strict_real_extension f hf
  exact ⟨hna, exists_nonzeroInfinitesimal_of_not_archimedean hna,
    exists_infinite_of_not_archimedean hna⟩

/-- For `j₁ > j₂ > 0`, `(j₁ - 1) / j₁` is strictly closer to `1` than `(j₂ - 1) / j₂`
(`euler.tex:146-148`). -/
theorem sub_one_div_closer_of_lt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {j₁ j₂ : F} (hj₂ : 0 < j₂) (h : j₂ < j₁) :
    |(j₁ - 1) / j₁ - 1| < |(j₂ - 1) / j₂ - 1| := by
  have hj₁ : 0 < j₁ := hj₂.trans h
  have h1 : (j₁ - 1) / j₁ - 1 = -j₁⁻¹ := by
    field_simp
    ring
  have h2 : (j₂ - 1) / j₂ - 1 = -j₂⁻¹ := by
    field_simp
    ring
  rw [h1, h2, abs_neg, abs_neg, abs_of_pos (inv_pos.mpr hj₁), abs_of_pos (inv_pos.mpr hj₂)]
  exact inv_strictAnti₀ hj₂ h

/-- For an infinite element `j ∈ Ψ` and a finite element `m ∈ L`, `(j - m) / j ≈ 1`
(`euler.tex:138-143`, `550`). -/
theorem sub_div_infinitelyClose_one {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {j m : F} (hj : j ∈ infiniteSet F) (hm : m ∈ finiteSet F) :
    infinitelyClose ((j - m) / j) 1 := by
  have hj_ne : j ≠ 0 := ne_zero_of_mem_infiniteSet hj
  rw [infinitelyClose_def, show (j - m) / j - 1 = -(j⁻¹ * m) by field_simp; ring]
  exact neg_mem_infinitesimalSet
    (infinitesimalSet_mul_finite_mem (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hj).1 hm)

/-- For an infinite element `j ∈ Ψ` and an assignable element `m ∈ A`,
`(j - m) / (m * j) ≈ m⁻¹` (`euler.tex:142-143`, `550`). -/
theorem sub_div_mul_infinitelyClose_inv {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {j m : F} (hj : j ∈ infiniteSet F) (hm : m ∈ assignableSet F) :
    infinitelyClose ((j - m) / (m * j)) m⁻¹ := by
  have hj_ne : j ≠ 0 := ne_zero_of_mem_infiniteSet hj
  have hm_ne : m ≠ 0 := ne_zero_of_mem_assignableSet hm
  rw [infinitelyClose_def, show (j - m) / (m * j) - m⁻¹ = -j⁻¹ by field_simp; ring]
  exact neg_mem_infinitesimalSet (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hj).1

end Papers.arxiv_2304_01353
