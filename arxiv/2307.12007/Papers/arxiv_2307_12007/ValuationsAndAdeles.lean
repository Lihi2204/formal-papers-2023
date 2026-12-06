module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v1),
   https://arxiv.org/abs/2307.12007v1, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Data.Fintype.EquivFin
import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Valuations, Ostrowski's Theorem, and Adeles and Ideles of Number Fields

This module formalizes Sections 1.4 and 1.5 of Subham De, *Meromorphic Continuation Of Global
Zeta Function For Number Fields* (`arXiv:2307.12007v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_12007.FieldAbsoluteValue`, `Papers.arxiv_2307_12007.AdditiveValuation`,
  `Papers.arxiv_2307_12007.IsNonarchimedeanAbsValue`,
  `Papers.arxiv_2307_12007.IsArchimedeanAbsValue`,
  `Papers.arxiv_2307_12007.IsNonarchimedeanValuation`,
  `Papers.arxiv_2307_12007.IsArchimedeanValuation`: real-valued field absolute values,
  additive valuations taking values in $\mathbb{R} \cup \{\infty\}$, and the non-archimedean /
  archimedean dichotomy.
* `Papers.arxiv_2307_12007.valuationOfAbsValue`,
  `Papers.arxiv_2307_12007.valuationOfAbsValueBase`,
  `Papers.arxiv_2307_12007.ratPadicAbsValue`, `Papers.arxiv_2307_12007.ratPadicValuation`,
  `Papers.arxiv_2307_12007.ostrowski_rat`: logarithmic correspondence between non-archimedean
  absolute values and additive valuations, rational $p$-adic absolute values and valuations, and
  Ostrowski's classification of nontrivial absolute values on $\mathbb{Q}$.
* `Papers.arxiv_2307_12007.localValuationRing`,
  `Papers.arxiv_2307_12007.locallyCompactSpace_infiniteCompletion`,
  `Papers.arxiv_2307_12007.locallyCompactSpace_finiteCompletion`,
  `Papers.arxiv_2307_12007.infiniteCompletion_isometryEquiv_real_or_complex`,
  `Papers.arxiv_2307_12007.finiteCompletion_isFinitePadicExtension`: local valuation rings
  $\mathcal{O}_\nu$, local compactness of completions, and classification of completions of a
  number field $K$ as $\mathbb{R}$, $\mathbb{C}$, or finite extensions of $\mathbb{Q}_p$.
* `Papers.arxiv_2307_12007.NumberFieldAdeleRing`,
  `Papers.arxiv_2307_12007.NumberFieldIdeleGroup`,
  `Papers.arxiv_2307_12007.principalAdeleRingHom`,
  `Papers.arxiv_2307_12007.principalIdeleHom`,
  `Papers.arxiv_2307_12007.not_isInducing_ideleGroup_val`,
  `Papers.arxiv_2307_12007.discreteTopology_principalAdeleSubgroup`,
  `Papers.arxiv_2307_12007.compactSpace_adeleQuotientPrincipal`: adele ring $\mathbb{A}_K$,
  idele group $\mathbb{I}_K \cong \mathbb{A}_K^\times$ with strictly finer restricted-product
  topology, diagonal embeddings of $K$ and $K^\times$, and discreteness and cocompactness of
  $K$ in $\mathbb{A}_K$.
* `Papers.arxiv_2307_12007.NumberFieldIdeleClassGroup`,
  `Papers.arxiv_2307_12007.localNormalizedAbsValueInfinite`,
  `Papers.arxiv_2307_12007.localNormalizedAbsValueFinite`,
  `Papers.arxiv_2307_12007.adeleAbsValue`, `Papers.arxiv_2307_12007.ideleAbsValue`,
  `Papers.arxiv_2307_12007.noncompactSpace_ideleClassGroup`,
  `Papers.arxiv_2307_12007.normOneIdeleGroup`,
  `Papers.arxiv_2307_12007.normOneIdeleClassGroup`,
  `Papers.arxiv_2307_12007.artin_product_formula`,
  `Papers.arxiv_2307_12007.isCompact_normOneIdeleClassGroup`: idele class group
  $\mathcal{C}_K$, normalized local and adelic absolute values, non-compactness of
  $\mathcal{C}_K$, norm-$1$ subgroups $\mathbb{I}_K^1$ and $\mathcal{C}_K^1$, Artin's product
  formula $K^\times \le \mathbb{I}_K^1$, and compactness of $\mathcal{C}_K^1$.
* `Papers.arxiv_2307_12007.exists_archimedeanAbsValue_nat_unbounded`,
  `Papers.arxiv_2307_12007.exists_idele_adelicNorm_ne_one`: counterexamples refuting the
  source's boundedness typo for archimedean absolute values and the claim that every idele has
  adelic norm $1$.

## Source correspondence

* Section 1.4 (`arXiv:2307.12007v1`, lines 291–328): Definition 1.4.1 → `FieldAbsoluteValue`;
  Definition 1.4.2 → `AdditiveValuation`; Definition 1.4.3 → `IsNonarchimedeanAbsValue`,
  `IsNonarchimedeanValuation`; Definition 1.4.4 → `IsArchimedeanAbsValue`,
  `IsArchimedeanValuation`; logarithmic correspondence → `valuationOfAbsValue`,
  `valuationOfAbsValueBase`; Example 1.4.1 → `ratPadicAbsValue`, `ratPadicValuation`;
  Proposition 1.4.2 → `ostrowski_rat`.
* Section 1.5 (`arXiv:2307.12007v1`, lines 331–447): Definition 1.5.1 → `localValuationRing`;
  Remark 1.5.1 → `locallyCompactSpace_infiniteCompletion`,
  `locallyCompactSpace_finiteCompletion`; Example 1.5.2 →
  `infiniteCompletion_isometryEquiv_real_or_complex`, `finiteCompletion_isFinitePadicExtension`;
  Definitions 1.5.2 & 1.5.4 → `NumberFieldAdeleRing`,
  `adeleRing_finite_eventually_mem_localValuationRing`; Definitions 1.5.3 & 1.5.5 →
  `NumberFieldIdeleGroup`, `ideleGroupRestrictedProductEquiv`,
  `ideleGroup_finite_eventually_norm_eq_one`; Remark 1.5.3 → `principalAdeleRingHom`;
  Remark 1.5.4 → `principalIdeleHom`; Remark 1.5.5 → `ideleGroupMulEquivAdeleUnits`,
  `not_isInducing_ideleGroup_val`; Remark 1.5.6 → `discreteTopology_principalAdeleSubgroup`,
  `compactSpace_adeleQuotientPrincipal`; Definition 1.5.6 (idele class group,
  `main.tex:400–405`) → `NumberFieldIdeleClassGroup`; Definition 1.5.7 →
  `localNormalizedAbsValueInfinite`, `localNormalizedAbsValueFinite`; Definition 1.5.8
  (normalized adelic absolute value, `main.tex:418–423`) → `adeleAbsValue`, `ideleAbsValue`;
  Remark 1.5.8 → `noncompactSpace_ideleClassGroup`;
  Definition 1.5.9 → `normOneIdeleGroup`, `normOneIdeleClassGroup`; Remark 1.5.9 →
  `artin_product_formula`, `principalIdeleHom_mem_normOneIdeleGroup`; Remark 1.5.10 →
  `isCompact_normOneIdeleClassGroup`.

## Formalization notes

* In `arXiv:2307.12007v1`, Definition 1.4.4 (line 314) duplicates the boundedness condition from
  Definition 1.4.3 (`"|.| is defined to be the Archimedean absolute value on K, if, |n| is bounded
  for every n ∈ ℕ on K"`), whereas an archimedean absolute value is precisely one for which
  `{|n| : n ∈ ℕ}` is *unbounded*. `IsArchimedeanAbsValue` uses `¬ BddAbove (Set.range fun n : ℕ
  ↦ v n)`, and `exists_archimedeanAbsValue_nat_unbounded` exhibits the standard absolute value on
  $\mathbb{R}$.
* In Definition 1.5.4 (lines 389–390) and Definition 1.5.5 (lines 396–397), the membership
  condition writes `"for infinitely many \nu"` where restricted direct products require `"for all
  but finitely many \nu"` (`Filter.cofinite`).
* In Remark 1.5.7 (line 425), the text claims `"for every x ∈ 𝕀_K, we have, |x|_{𝔸_K} = 1"`.
  In fact $|x|_{\mathbb{A}_K} = 1$ defines the norm-$1$ idele subgroup $\mathbb{I}_K^1$, while
  `ideleAbsValue : 𝕀_K →* ℝ≥0ˣ` is surjective;
  `exists_idele_adelicNorm_ne_one` constructs an explicit idele with $|x|_{\mathbb{A}_K} \ne 1$.
-/

public section

noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology
open scoped NNReal NumberField.AdeleRing Pointwise RestrictedProduct WithZero

namespace Papers.arxiv_2307_12007

/-! ### Section 1.4: Absolute Values, Valuations, and Ostrowski's Theorem on `ℚ` -/

section Valuations

/-- An **absolute value** on a field `K`: a map `K → ℝ` satisfying
nonnegativity with zero-characterization, multiplicativity, and the triangle inequality. -/
@[nolint defsWithUnderscore]
abbrev FieldAbsoluteValue (K : Type*) [Field K] : Type _ := AbsoluteValue K ℝ

section FieldAbsoluteValueAPI

variable {K : Type*} [Field K]

/-- Axiom (i) of Definition 1.4.1: `|x| ≥ 0` for all `x ∈ K`. -/
theorem fieldAbsoluteValue_nonneg (v : FieldAbsoluteValue K) (x : K) : 0 ≤ v x :=
  v.nonneg x

/-- Axiom (i) of Definition 1.4.1: `|x| = 0 ↔ x = 0`. -/
theorem fieldAbsoluteValue_eq_zero_iff (v : FieldAbsoluteValue K) (x : K) : v x = 0 ↔ x = 0 :=
  v.eq_zero

/-- Axiom (ii) of Definition 1.4.1: `|x * y| = |x| * |y|`. -/
theorem fieldAbsoluteValue_mul (v : FieldAbsoluteValue K) (x y : K) :
    v (x * y) = v x * v y :=
  v.map_mul x y

/-- Axiom (iii) of Definition 1.4.1: `|x + y| ≤ |x| + |y|`. -/
theorem fieldAbsoluteValue_add_le (v : FieldAbsoluteValue K) (x y : K) :
    v (x + y) ≤ v x + v y :=
  v.add_le x y

/-- Strict positivity on nonzero elements of `K`. -/
theorem fieldAbsoluteValue_pos_of_ne_zero (v : FieldAbsoluteValue K) {x : K} (hx : x ≠ 0) :
    0 < v x :=
  v.pos hx

end FieldAbsoluteValueAPI

/-- An **additive valuation** on a field `K`: a map `v : K → ℝ ∪ {∞}`
(`WithTop ℝ`) satisfying `v(x) = ∞ ↔ x = 0`, `v(xy) = v(x) + v(y)`, and the ultrametric
inequality `v(x + y) ≥ min(v(x), v(y))`. -/
structure AdditiveValuation (K : Type*) [Field K] where
  /-- The underlying map `K → WithTop ℝ`. -/
  toFun : K → WithTop ℝ
  /-- Axiom (i): `v(x) = ∞ ↔ x = 0`. -/
  eq_top_iff' : ∀ x : K, toFun x = ⊤ ↔ x = 0
  /-- Axiom (ii): `v(xy) = v(x) + v(y)`. -/
  map_mul' : ∀ x y : K, toFun (x * y) = toFun x + toFun y
  /-- Axiom (iii): `v(x + y) ≥ min(v(x), v(y))`. -/
  min_le_add' : ∀ x y : K, min (toFun x) (toFun y) ≤ toFun (x + y)

attribute [nolint defsWithUnderscore] AdditiveValuation.toFun

namespace AdditiveValuation

variable {K : Type*} [Field K]

@[nolint defsWithUnderscore]
instance : FunLike (AdditiveValuation K) K (WithTop ℝ) where
  coe v := v.toFun
  coe_injective := by
    rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ rfl
    rfl

@[ext]
theorem ext {v w : AdditiveValuation K} (h : ∀ x : K, v x = w x) : v = w :=
  DFunLike.ext v w h

@[simp]
theorem eq_top_iff (v : AdditiveValuation K) (x : K) : v x = ⊤ ↔ x = 0 :=
  v.eq_top_iff' x

@[simp]
theorem map_zero (v : AdditiveValuation K) : v 0 = ⊤ :=
  (v.eq_top_iff 0).mpr rfl

@[simp]
theorem map_mul (v : AdditiveValuation K) (x y : K) : v (x * y) = v x + v y :=
  v.map_mul' x y

theorem min_le_add (v : AdditiveValuation K) (x y : K) : min (v x) (v y) ≤ v (x + y) :=
  v.min_le_add' x y

@[simp]
theorem map_one (v : AdditiveValuation K) : v 1 = 0 := by
  have h1 : v 1 ≠ ⊤ := by simp
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h1
  have hmul : v (1 * 1) = v 1 + v 1 := v.map_mul 1 1
  rw [mul_one, ← hr, ← WithTop.coe_add, WithTop.coe_inj] at hmul
  have hr0 : r = 0 := by linarith
  rw [← hr, hr0, WithTop.coe_zero]

/-- Reinterpret an `AdditiveValuation K` as a Mathlib `AddValuation K (WithTop ℝ)`. -/
@[nolint defsWithUnderscore]
def toAddValuation (v : AdditiveValuation K) : AddValuation K (WithTop ℝ) where
  toFun := v
  map_zero' := v.map_zero
  map_one' := v.map_one
  map_mul' := v.map_mul
  map_add_le_max' := v.min_le_add

@[simp]
theorem toAddValuation_apply (v : AdditiveValuation K) (x : K) :
    v.toAddValuation x = v x := by
  dsimp [toAddValuation]
  exact (rfl : v x = v x)

end AdditiveValuation

section ArchimedeanDichotomy

variable {K : Type*} [Field K]

/-- A real-valued absolute value `v` on `K` is **non-archimedean** when
`{|n| : n ∈ ℕ}` is bounded above. -/
@[nolint defsWithUnderscore]
def IsNonarchimedeanAbsValue (v : FieldAbsoluteValue K) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ v n)

/-- A real-valued absolute value `v` on `K` is **archimedean** (Definition 1.4.4, corrected from
the source's boundedness typo) when `{|n| : n ∈ ℕ}` is unbounded above. -/
@[nolint defsWithUnderscore]
def IsArchimedeanAbsValue (v : FieldAbsoluteValue K) : Prop :=
  ¬ BddAbove (Set.range fun n : ℕ ↦ v n)

/-- Non-archimedean and archimedean absolute values are complementary. -/
theorem isNonarchimedeanAbsValue_iff_not_isArchimedeanAbsValue (v : FieldAbsoluteValue K) :
    IsNonarchimedeanAbsValue v ↔ ¬ IsArchimedeanAbsValue v := by
  simp [IsNonarchimedeanAbsValue, IsArchimedeanAbsValue]

/-- Boundedness on `ℕ` is equivalent to the ultrametric inequality `|x + y| ≤ max(|x|, |y|)`. -/
theorem isNonarchimedeanAbsValue_iff_isNonarchimedean (v : FieldAbsoluteValue K) :
    IsNonarchimedeanAbsValue v ↔ IsNonarchimedean v := by
  rw [AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one]
  refine ⟨fun hbdd n ↦ ?_, fun hle ↦ ⟨1, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hbdd
    by_contra! hgt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 1) hgt
    have hpow : v n ^ k ≤ C := by
      rw [← v.map_pow, ← Nat.cast_pow]
      exact hC ⟨n ^ k, rfl⟩
    linarith [le_max_left C 1]
  · rintro _ ⟨n, rfl⟩
    exact hle n

/-- A map `v : K → WithTop ℝ` is a **non-archimedean valuation** when it
satisfies all three axioms of Definition 1.4.2. -/
@[nolint defsWithUnderscore]
def IsNonarchimedeanValuation (v : K → WithTop ℝ) : Prop :=
  (∀ x : K, v x = ⊤ ↔ x = 0) ∧
    (∀ x y : K, v (x * y) = v x + v y) ∧
    (∀ x y : K, min (v x) (v y) ≤ v (x + y))

/-- A map `v : K → WithTop ℝ` is an **archimedean valuation** when it
satisfies axioms (i) and (ii) of Definition 1.4.2 but fails the ultrametric inequality (iii). -/
@[nolint defsWithUnderscore]
def IsArchimedeanValuation (v : K → WithTop ℝ) : Prop :=
  (∀ x : K, v x = ⊤ ↔ x = 0) ∧
    (∀ x y : K, v (x * y) = v x + v y) ∧
    ¬ (∀ x y : K, min (v x) (v y) ≤ v (x + y))

/-- For any map satisfying axioms (i) and (ii) of Definition 1.4.2, being non-archimedean is
equivalent to not being archimedean. -/
theorem isNonarchimedeanValuation_iff_not_isArchimedeanValuation (v : K → WithTop ℝ)
    (h1 : ∀ x : K, v x = ⊤ ↔ x = 0) (h2 : ∀ x y : K, v (x * y) = v x + v y) :
    IsNonarchimedeanValuation v ↔ ¬ IsArchimedeanValuation v := by
  simp only [IsNonarchimedeanValuation, IsArchimedeanValuation, h1, h2]
  tauto

end ArchimedeanDichotomy

/-- The usual archimedean absolute value on `ℝ`. -/
@[nolint defsWithUnderscore]
def realArchimedeanAbsValue : FieldAbsoluteValue ℝ := AbsoluteValue.abs

@[simp]
theorem realArchimedeanAbsValue_apply (x : ℝ) : realArchimedeanAbsValue x = |x| := by
  dsimp [realArchimedeanAbsValue]
  rfl

/-- The usual absolute value on `ℝ` is archimedean (`|n| = n` is unbounded on `ℕ`). -/
theorem isArchimedeanAbsValue_realArchimedeanAbsValue :
    IsArchimedeanAbsValue realArchimedeanAbsValue := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : realArchimedeanAbsValue n ≤ C := hC ⟨n, rfl⟩
  simp only [realArchimedeanAbsValue_apply, Nat.abs_cast] at hmem
  linarith

/-- **Formalization note counterexample for Definition 1.4.4**: the archimedean absolute value on
`ℝ` has unbounded image on `ℕ`, refuting the source's copy-paste statement that `|n|` is bounded
for every `n ∈ ℕ`. -/
theorem exists_archimedeanAbsValue_nat_unbounded :
    ∃ (K : Type) (_ : Field K) (v : FieldAbsoluteValue K),
      IsArchimedeanAbsValue v ∧ ¬ BddAbove (Set.range fun n : ℕ ↦ v n) :=
  ⟨ℝ, inferInstance, realArchimedeanAbsValue,
    isArchimedeanAbsValue_realArchimedeanAbsValue,
    isArchimedeanAbsValue_realArchimedeanAbsValue⟩

section LogCorrespondence

variable {K : Type*} [Field K]

/-- The raw logarithmic map `v(x) = -log |x|` (with `v(0) = ∞`) associated to a
`FieldAbsoluteValue K`. -/
@[nolint defsWithUnderscore]
def valuationOfAbsValueFun (v : FieldAbsoluteValue K) (x : K) : WithTop ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) ⊤ ((-Real.log (v x) : ℝ) : WithTop ℝ)

@[simp]
theorem valuationOfAbsValueFun_zero (v : FieldAbsoluteValue K) :
    valuationOfAbsValueFun v 0 = ⊤ := by
  dsimp only [valuationOfAbsValueFun]
  simp

@[simp]
theorem valuationOfAbsValueFun_of_ne_zero (v : FieldAbsoluteValue K) {x : K} (hx : x ≠ 0) :
    valuationOfAbsValueFun v x = ((-Real.log (v x) : ℝ) : WithTop ℝ) := by
  dsimp only [valuationOfAbsValueFun]
  simp [hx]

@[simp]
theorem valuationOfAbsValueFun_eq_top_iff (v : FieldAbsoluteValue K) (x : K) :
    valuationOfAbsValueFun v x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [hx]

theorem valuationOfAbsValueFun_mul (v : FieldAbsoluteValue K) (x y : K) :
    valuationOfAbsValueFun v (x * y) =
      valuationOfAbsValueFun v x + valuationOfAbsValueFun v y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [valuationOfAbsValueFun_of_ne_zero v hx, valuationOfAbsValueFun_of_ne_zero v hy,
    valuationOfAbsValueFun_of_ne_zero v hxy, ← WithTop.coe_add, WithTop.coe_inj,
    v.map_mul, Real.log_mul (v.pos hx).ne' (v.pos hy).ne']
  ring

theorem min_le_add_valuationOfAbsValueFun_of_isNonarchimedean
    (v : FieldAbsoluteValue K) (hv : IsNonarchimedeanAbsValue v) (x y : K) :
    min (valuationOfAbsValueFun v x) (valuationOfAbsValueFun v y) ≤
      valuationOfAbsValueFun v (x + y) := by
  have hna : IsNonarchimedean v := (isNonarchimedeanAbsValue_iff_isNonarchimedean v).mp hv
  by_cases hxy : x + y = 0
  · simp [hxy]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [valuationOfAbsValueFun_of_ne_zero v hx, valuationOfAbsValueFun_of_ne_zero v hy,
    valuationOfAbsValueFun_of_ne_zero v hxy, ← WithTop.coe_min, WithTop.coe_le_coe,
    min_le_iff, neg_le_neg_iff, neg_le_neg_iff]
  rcases le_total (v x) (v y) with hle | hle
  · right
    have hmax : v (x + y) ≤ v y := (hna x y).trans (max_le hle le_rfl)
    exact Real.log_le_log (v.pos hxy) hmax
  · left
    have hmax : v (x + y) ≤ v x := (hna x y).trans (max_le le_rfl hle)
    exact Real.log_le_log (v.pos hxy) hmax

/-- The natural-logarithm `AdditiveValuation K` associated to a non-archimedean
`FieldAbsoluteValue K` via `v(x) = -Real.log |x|` for `x ≠ 0`. -/
@[nolint defsWithUnderscore]
def valuationOfAbsValue (v : FieldAbsoluteValue K) (hv : IsNonarchimedeanAbsValue v) :
    AdditiveValuation K where
  toFun := valuationOfAbsValueFun v
  eq_top_iff' := valuationOfAbsValueFun_eq_top_iff v
  map_mul' := valuationOfAbsValueFun_mul v
  min_le_add' := min_le_add_valuationOfAbsValueFun_of_isNonarchimedean v hv

@[simp]
theorem valuationOfAbsValue_apply (v : FieldAbsoluteValue K) (hv : IsNonarchimedeanAbsValue v)
    (x : K) : valuationOfAbsValue v hv x = valuationOfAbsValueFun v x := by
  dsimp [valuationOfAbsValue]
  rfl

/-- The base-`b` logarithmic `AdditiveValuation K` (`b > 1`) defined by `v(x) = -log_b |x|` for
`x ≠ 0`, used in Section 1.4 for `p`-adic valuations with base `b = p`. -/
@[nolint defsWithUnderscore]
def valuationOfAbsValueBase (b : ℝ) (hb : 1 < b) (v : FieldAbsoluteValue K)
    (hv : IsNonarchimedeanAbsValue v) : AdditiveValuation K where
  toFun x :=
    @ite _ (x = 0) (Classical.propDecidable _) ⊤ ((-Real.logb b (v x) : ℝ) : WithTop ℝ)
  eq_top_iff' x := by by_cases hx : x = 0 <;> simp [hx]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_inj]
    rw [v.map_mul, Real.logb_mul (v.pos hx).ne' (v.pos hy).ne']
    ring
  min_le_add' x y := by
    have hlogb : 0 < Real.log b := Real.log_pos hb
    have hbase := min_le_add_valuationOfAbsValueFun_of_isNonarchimedean v hv x y
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hx : x = 0
    · simp_all
    by_cases hy : y = 0
    · simp_all
    rw [valuationOfAbsValueFun_of_ne_zero v hx, valuationOfAbsValueFun_of_ne_zero v hy,
      valuationOfAbsValueFun_of_ne_zero v hxy, ← WithTop.coe_min, WithTop.coe_le_coe] at hbase
    simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe, Real.logb]
    rw [← neg_div, ← neg_div, ← neg_div]
    exact min_le_iff.mpr ((min_le_iff.mp hbase).imp
      (fun h ↦ div_le_div_of_nonneg_right h hlogb.le)
      (fun h ↦ div_le_div_of_nonneg_right h hlogb.le))

@[simp]
theorem valuationOfAbsValueBase_apply_of_ne_zero (b : ℝ) (hb : 1 < b)
    (v : FieldAbsoluteValue K) (hv : IsNonarchimedeanAbsValue v) {x : K} (hx : x ≠ 0) :
    valuationOfAbsValueBase b hb v hv x = ((-Real.logb b (v x) : ℝ) : WithTop ℝ) := by
  change @ite _ (x = 0) (Classical.propDecidable _) ⊤ ((-Real.logb b (v x) : ℝ) : WithTop ℝ) = _
  simp [hx]

end LogCorrespondence

/-- The usual archimedean absolute value `|·|_∞` on `ℚ`. -/
@[nolint defsWithUnderscore]
def ratRealAbsValue : FieldAbsoluteValue ℚ := Rat.AbsoluteValue.real

@[simp]
theorem ratRealAbsValue_apply (q : ℚ) : ratRealAbsValue q = |q| :=
  Rat.AbsoluteValue.real_eq_abs q

/-- The usual absolute value on `ℚ` is archimedean. -/
theorem isArchimedeanAbsValue_ratRealAbsValue : IsArchimedeanAbsValue ratRealAbsValue := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : ratRealAbsValue n ≤ C := hC ⟨n, rfl⟩
  rw [ratRealAbsValue_apply, abs_of_nonneg (Nat.cast_nonneg n)] at hmem
  exact_mod_cast not_le_of_gt hn hmem

/-- The `p`-adic absolute value `|·|_p` on `ℚ`. -/
@[nolint defsWithUnderscore]
def ratPadicAbsValue (p : ℕ) [Fact p.Prime] : FieldAbsoluteValue ℚ :=
  Rat.AbsoluteValue.padic p

theorem ratPadicAbsValue_eq_padicNorm (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ratPadicAbsValue p q = padicNorm p q :=
  Rat.AbsoluteValue.padic_eq_padicNorm p q

/-- The `p`-adic absolute value on `ℚ` is non-archimedean. -/
theorem isNonarchimedeanAbsValue_ratPadicAbsValue (p : ℕ) [Fact p.Prime] :
    IsNonarchimedeanAbsValue (ratPadicAbsValue p) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact Rat.AbsoluteValue.padic_le_one p (n : ℤ)

/-- The `p`-adic additive valuation `v_p(x) = -log_p |x|_p` on `ℚ`. -/
@[nolint defsWithUnderscore]
def ratPadicValuation (p : ℕ) [Fact p.Prime] : AdditiveValuation ℚ :=
  valuationOfAbsValueBase (p : ℝ) (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
    (ratPadicAbsValue p) (isNonarchimedeanAbsValue_ratPadicAbsValue p)

/-- The `p`-adic valuation sends the prime `p` to `1`. -/
@[simp]
theorem ratPadicValuation_prime (p : ℕ) [Fact p.Prime] :
    ratPadicValuation p (p : ℚ) = (1 : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  simp only [ratPadicValuation, valuationOfAbsValueBase_apply_of_ne_zero _ _ _ _ hp_ne,
    WithTop.coe_inj]
  rw [ratPadicAbsValue_eq_padicNorm, padicNorm.padicNorm_p hp.one_lt, Rat.cast_inv,
    Rat.cast_natCast, Real.logb_inv, Real.logb_self_eq_one hp_gt, neg_neg]

/-- On `ℤ`, the `p`-adic valuation is nonnegative. -/
theorem ratPadicValuation_int_nonneg (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (0 : WithTop ℝ) ≤ ratPadicValuation p (n : ℚ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hp : p.Prime := Fact.out
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  simp only [ratPadicValuation, valuationOfAbsValueBase_apply_of_ne_zero _ _ _ _ hq,
    ← WithTop.coe_zero, WithTop.coe_le_coe, Left.nonneg_neg_iff]
  exact Real.logb_nonpos hp_gt ((ratPadicAbsValue p).pos hq).le
    (Rat.AbsoluteValue.padic_le_one p n)

/-- **Ostrowski's theorem on `ℚ`**: every nontrivial real-valued absolute value
on `ℚ` is equivalent either to the usual archimedean absolute value `|·|_∞` or to the `p`-adic
absolute value `|·|_p` for a unique prime `p`. -/
theorem ostrowski_rat (f : FieldAbsoluteValue ℚ) (hf : f.IsNontrivial) :
    f.IsEquiv ratRealAbsValue ∨
      ∃! p : ℕ, ∃ (_ : Fact p.Prime), f.IsEquiv (ratPadicAbsValue p) :=
  Rat.AbsoluteValue.equiv_real_or_padic f hf

/-- The archimedean absolute value on `ℚ` is never equivalent to a `p`-adic absolute value. -/
theorem not_ratRealAbsValue_isEquiv_ratPadicAbsValue (p : ℕ) [Fact p.Prime] :
    ¬ ratRealAbsValue.IsEquiv (ratPadicAbsValue p) :=
  Rat.AbsoluteValue.not_real_isEquiv_padic p

/-- Exclusive dichotomy form of Ostrowski's theorem on `ℚ`. -/
theorem ostrowski_rat_xor (f : FieldAbsoluteValue ℚ) (hf : f.IsNontrivial) :
    Xor (f.IsEquiv ratRealAbsValue)
      (∃! p : ℕ, ∃ (_ : Fact p.Prime), f.IsEquiv (ratPadicAbsValue p)) := by
  rcases ostrowski_rat f hf with hreal | hpadic
  · refine Or.inl ⟨hreal, ?_⟩
    rintro ⟨p, ⟨hp, hfp⟩, _⟩
    exact not_ratRealAbsValue_isEquiv_ratPadicAbsValue p (hreal.symm.trans hfp)
  · refine Or.inr ⟨hpadic, fun hreal ↦ ?_⟩
    rcases hpadic with ⟨p, ⟨hp, hfp⟩, _⟩
    exact not_ratRealAbsValue_isEquiv_ratPadicAbsValue p (hreal.symm.trans hfp)

end Valuations

/-! ### Section 1.5: Local Completions, Adeles, and Ideles of a Number Field -/

section AdelesAndIdeles

variable (K : Type*) [Field K] [NumberField K]

/-- The **local valuation ring** $\mathcal{O}_\nu = \{x_\nu \in K_\nu : |x_\nu|_\nu \le 1\}$
at a non-archimedean place $\nu$ of a number field $K$. -/
@[nolint defsWithUnderscore]
abbrev localValuationRing (v : HeightOneSpectrum (𝓞 K)) :=
  v.adicCompletionIntegers K

section LocalCompletions

variable {K}

/-- Membership in $\mathcal{O}_\nu$ is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_localValuationRing_iff_norm_le_one (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    x ∈ localValuationRing (K := K) v ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v, FinitePlace.norm_def,
    NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm

/-- Membership in $\mathcal{O}_\nu$ is equivalent to `Valued.v x ≤ 1`. -/
theorem mem_localValuationRing_iff_valued_le_one (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    x ∈ localValuationRing (K := K) v ↔ Valued.v x ≤ 1 :=
  HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v

omit [NumberField K] in
/-- At an archimedean place `w`, the completion `K_w` is locally compact. -/
theorem locallyCompactSpace_infiniteCompletion (w : InfinitePlace K) :
    LocallyCompactSpace w.Completion :=
  inferInstance

/-- At a non-archimedean place `v`, the completion `K_v` is locally compact. -/
theorem locallyCompactSpace_finiteCompletion (v : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace (v.adicCompletion K) :=
  inferInstance

/-- The local valuation ring $\mathcal{O}_\nu$ is compact (Definition 1.5.2 preamble). -/
theorem compactSpace_localValuationRing (v : HeightOneSpectrum (𝓞 K)) :
    CompactSpace (localValuationRing (K := K) v) :=
  inferInstance

/-- The local valuation ring $\mathcal{O}_\nu$ is open in $K_\nu$ (Definition 1.5.2 preamble). -/
theorem isOpen_localValuationRing (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (localValuationRing (K := K) v : Set (v.adicCompletion K)) :=
  Valued.isOpen_integer (v.adicCompletion K)

omit [NumberField K] in
/-- **Classification at archimedean places**: the completion `K_w` at an
infinite place `w` is isometrically ring-isomorphic either to `ℝ` or to `ℂ`. -/
theorem infiniteCompletion_isometryEquiv_real_or_complex (w : InfinitePlace K) :
    (∃ e : w.Completion ≃+* ℝ, Isometry e) ∨ (∃ e : w.Completion ≃+* ℂ, Isometry e) := by
  rcases w.isReal_or_isComplex with hr | hc
  · exact Or.inl ⟨InfinitePlace.Completion.ringEquivRealOfIsReal hr,
      InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hr⟩
  · exact Or.inr ⟨InfinitePlace.Completion.ringEquivComplexOfIsComplex hc,
      InfinitePlace.Completion.isometry_extensionEmbedding w⟩

open scoped AdicCompletionExtension in
/-- **Classification at non-archimedean places**: the completion `K_v` at a
finite place `v` is a finite field extension of `ℚ_[p]` for the rational prime `p` below `v`. -/
theorem finiteCompletion_isFinitePadicExtension (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ_[p] (v.adicCompletion K)),
      Module.Finite ℚ_[p] (v.adicCompletion K) := by
  let v₀ : HeightOneSpectrum ℤ := HeightOneSpectrum.under ℤ v
  have _ : v.asIdeal.LiesOver v₀.asIdeal :=
    (HeightOneSpectrum.under_eq_iff_liesOver (v := v₀) (w := v)).mp rfl
  let p_pr : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v₀
  have hp : Fact p_pr.1.Prime := ⟨p_pr.2⟩
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v₀
  let _ : Algebra ℚ (v₀.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v₀
  let e_inv : ℚ_[p_pr.1] ≃+* v₀.adicCompletion ℚ := e.toRingEquiv.symm
  let alg : Algebra ℚ_[p_pr.1] (v.adicCompletion K) :=
    RingHom.toAlgebra
      ((algebraMap (v₀.adicCompletion ℚ) (v.adicCompletion K)).comp e_inv.toRingHom)
  refine ⟨p_pr.1, hp, alg, ?_⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := v₀.adicCompletion ℚ) (M := v.adicCompletion K)
  let _ : Algebra ℚ_[p_pr.1] (v.adicCompletion K) := alg
  refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  let M : Submodule (v₀.adicCompletion ℚ) (v.adicCompletion K) :=
    { carrier := (Submodule.span ℚ_[p_pr.1] (s : Set (v.adicCompletion K)) : Set _)
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun c {y} hy ↦ by
        have hsmul : c • y = (e c) • y := by
          rw [Algebra.smul_def, Algebra.smul_def]
          change algebraMap (v₀.adicCompletion ℚ) (v.adicCompletion K) c * y =
            algebraMap (v₀.adicCompletion ℚ) (v.adicCompletion K) (e_inv (e c)) * y
          have hcancel : e_inv (e c) = c := e.toRingEquiv.symm_apply_apply c
          rw [hcancel]
        rw [hsmul]
        exact Submodule.smul_mem _ (e c) hy }
  have hle : Submodule.span (v₀.adicCompletion ℚ) (s : Set (v.adicCompletion K)) ≤ M :=
    Submodule.span_le.mpr fun y hy ↦ Submodule.subset_span hy
  have hx : x ∈ Submodule.span (v₀.adicCompletion ℚ) (s : Set (v.adicCompletion K)) := by
    rw [hs]; trivial
  exact hle hx

end LocalCompletions

/-- The **adele ring** $\mathbb{A}_K$ of a number field $K$:
the restricted direct product of the completions $K_\nu$ over all places $\nu$ with respect
to the local valuation rings $\mathcal{O}_\nu$ at finite places. -/
@[nolint defsWithUnderscore]
abbrev NumberFieldAdeleRing : Type _ := 𝔸[K]

/-- The **idele group** $\mathbb{I}_K$ of a number field $K$:
the unit group $\mathbb{A}_K^\times$ of the adele ring, isomorphic as a topological group to the
restricted direct product of $K_\nu^\times$ with respect to $\mathcal{O}_\nu^\times$. -/
@[nolint defsWithUnderscore]
abbrev NumberFieldIdeleGroup : Type _ := NumberField.IdeleGroup (𝓞 K) K

/-- **Adele membership characterization**: at finite places, an adele lies in
$\mathcal{O}_\nu$ (equivalently $|x_\nu|_\nu \le 1$) for all but finitely many $\nu$. -/
theorem adeleRing_finite_eventually_mem_localValuationRing (a : NumberFieldAdeleRing K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      a.2 v ∈ localValuationRing (K := K) v :=
  a.2.2

/-- **Norm-bound form of adele membership**. -/
theorem adeleRing_finite_eventually_norm_le_one (a : NumberFieldAdeleRing K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, ‖a.2 v‖ ≤ 1 :=
  a.2.2.mono fun v hv ↦ (mem_localValuationRing_iff_norm_le_one v (a.2 v)).mp hv

/-- **Restricted direct product presentation of $\mathbb{I}_K$**. -/
@[nolint defsWithUnderscore]
def ideleGroupRestrictedProductEquiv :
    NumberFieldIdeleGroup K ≃ₜ*
      (∀ w : InfinitePlace K, w.Completionˣ) ×
        Πʳ v : HeightOneSpectrum (𝓞 K),
          [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units] :=
  NumberField.IdeleGroup.localUnitsEquiv (𝓞 K) K

/-- **Idele membership characterization**: at finite places, an idele has
$|x_\nu|_\nu = 1$ for all but finitely many $\nu$. -/
theorem ideleGroup_finite_eventually_norm_eq_one (x : NumberFieldIdeleGroup K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ = 1 :=
  TauCeti.GlobalNumberFields.eventually_norm_ideleFiniteCoord_eq_one x

/-- **Diagonal embedding $K \hookrightarrow \mathbb{A}_K$**. -/
@[nolint defsWithUnderscore]
def principalAdeleRingHom : K →+* NumberFieldAdeleRing K :=
  algebraMap K 𝔸[K]

theorem injective_principalAdeleRingHom : Function.Injective (principalAdeleRingHom K) :=
  NumberField.AdeleRing.algebraMap_injective (𝓞 K) K

@[simp]
theorem principalAdeleRingHom_infinite_apply (x : K) (w : InfinitePlace K) :
    (principalAdeleRingHom K x).1 w = x :=
  NumberField.AdeleRing.algebraMap_fst_apply (𝓞 K) K x w

@[simp]
theorem principalAdeleRingHom_finite_apply (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    (principalAdeleRingHom K x).2 v = x :=
  NumberField.AdeleRing.algebraMap_snd_apply (𝓞 K) K x v

/-- **Diagonal embedding $K^\times \hookrightarrow \mathbb{I}_K$**. -/
@[nolint defsWithUnderscore]
def principalIdeleHom : Kˣ →* NumberFieldIdeleGroup K :=
  NumberField.IdeleGroup.unitEmbedding (𝓞 K) K

theorem injective_principalIdeleHom : Function.Injective (principalIdeleHom K) :=
  fun _ _ h ↦ Units.ext
    (NumberField.AdeleRing.algebraMap_injective (𝓞 K) K (congrArg Units.val h))

@[simp]
theorem coe_principalIdeleHom (x : Kˣ) :
    (principalIdeleHom K x : NumberFieldAdeleRing K) = principalAdeleRingHom K (x : K) := by
  dsimp [principalIdeleHom, principalAdeleRingHom]
  rfl

/-- **Algebraic isomorphism $\mathbb{I}_K \cong \mathbb{A}_K^\times$**. -/
@[nolint defsWithUnderscore]
def ideleGroupMulEquivAdeleUnits : NumberFieldIdeleGroup K ≃* (NumberFieldAdeleRing K)ˣ :=
  MulEquiv.refl _

/-- **Strictly finer topology on $\mathbb{I}_K$**: the inclusion
$\mathbb{I}_K \hookrightarrow \mathbb{A}_K$ is not a topological embedding because the subspace
topology induced from $\mathbb{A}_K$ is strictly coarser than the restricted-product topology on
$\mathbb{I}_K$. -/
theorem not_isInducing_ideleGroup_val :
    ¬ IsInducing ((↑) : NumberFieldIdeleGroup K → NumberFieldAdeleRing K) := by
  intro hind
  let peq : HeightOneSpectrum ℤ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  have hinf_v₀ : Infinite (HeightOneSpectrum ℤ) :=
    Infinite.of_surjective peq peq.surjective
  have hinf_v : Infinite (HeightOneSpectrum (𝓞 K)) :=
    Infinite.of_surjective (HeightOneSpectrum.under ℤ)
      (HeightOneSpectrum.under_surjective ℤ (𝓞 K))
  let v_seq : ℕ → HeightOneSpectrum (𝓞 K) := Infinite.natEmbedding (HeightOneSpectrum (𝓞 K))
  have hv_inj : Function.Injective v_seq := (Infinite.natEmbedding _).injective
  choose π hπ using fun n : ℕ ↦ TauCeti.exists_isUniformizer ((v_seq n).adicCompletion K)
  let x : ℕ → NumberFieldIdeleGroup K :=
    fun n ↦ NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K (v_seq n) (π n)
  have hval_le : ∀ n : ℕ, Valued.v ((π n : (v_seq n).adicCompletion K)) ≤ 1 := by
    intro n
    have hv := (HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one (v_seq n)).mp (hπ n)
    rw [hv]
    exact WithZero.exp_le_exp.mpr (by omega)
  let y : ℕ → ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K := fun n v ↦
    @dite _ (v = v_seq n) (Classical.propDecidable _)
      (fun h ↦ h ▸ ⟨(π n : (v_seq n).adicCompletion K),
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K (v_seq n)).mpr (hval_le n)⟩)
      (fun _ ↦ 1)
  have hy_tendsto : Tendsto y atTop (𝓝 1) := by
    rw [tendsto_pi_nhds]
    intro v
    by_cases hex : ∃ m : ℕ, v = v_seq m
    · obtain ⟨m, rfl⟩ := hex
      refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun n hn ↦ ?_
      have hne : v_seq m ≠ v_seq n := fun h ↦ by have := hv_inj h; omega
      simp [y, hne]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hne : v ≠ v_seq n := fun h ↦ hex ⟨n, h⟩
      simp [y, hne]
  have hx_fin : ∀ n : ℕ,
      ((x n : NumberFieldAdeleRing K)).2 = FiniteAdeleRing.integralEmbedding (y n) := by
    intro n
    ext v
    rw [FiniteAdeleRing.integralEmbedding_apply,
      ← HeightOneSpectrum.coe_ideleFiniteCoord (R := 𝓞 K) (K := K) v (x n)]
    by_cases hv : v = v_seq n
    · subst hv
      simp [x, y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
    · simp [x, y, hv, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne]
  have hx_inf : ∀ n : ℕ, ((x n : NumberFieldAdeleRing K)).1 = 1 := by
    intro n
    funext w
    rw [← InfinitePlace.coe_ideleInfiniteCoord (R := 𝓞 K) (K := K) w (x n)]
    simp [x, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion]
    rfl
  have hx_val_tendsto : Tendsto (fun n ↦ (x n : NumberFieldAdeleRing K)) atTop (𝓝 1) := by
    rw [Prod.tendsto_iff]
    refine ⟨?_, ?_⟩
    · simp only [hx_inf, Prod.fst_one]
      exact tendsto_const_nhds
    · simp only [hx_fin, Prod.snd_one]
      have hcomp :=
        FiniteAdeleRing.integralEmbedding.continuous.continuousAt.tendsto.comp hy_tendsto
      rwa [map_one] at hcomp
  have hx_tendsto : Tendsto x atTop (𝓝 1) := by
    rw [hind.tendsto_nhds_iff]
    exact hx_val_tendsto
  have hx_inv_tendsto :
      Tendsto (fun n ↦ (((x n)⁻¹ : NumberFieldIdeleGroup K) : NumberFieldAdeleRing K).2)
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ x n ^ (-1 : ℤ)) atTop
        (𝓝 ((1 : NumberFieldIdeleGroup K) ^ (-1 : ℤ))) :=
      (continuous_zpow (-1)).continuousAt.tendsto.comp hx_tendsto
    simp only [zpow_neg_one] at h1
    have h2 : Tendsto (fun n ↦ (((x n)⁻¹ : NumberFieldIdeleGroup K) : NumberFieldAdeleRing K))
        atTop (𝓝 1) := by
      have h2' := Units.continuous_val.continuousAt.tendsto.comp h1
      rw [inv_one, Units.val_one] at h2'
      exact h2'
    exact continuous_snd.continuousAt.tendsto.comp h2
  have hopen : (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) ∈
      𝓝 (1 : FiniteAdeleRing (𝓞 K) K) :=
    (FiniteAdeleRing.isOpen_integralAdeles (R := 𝓞 K) (K := K)).mem_nhds (one_mem _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_inv_tendsto.eventually hopen)
  have hmemN := FiniteAdeleRing.mem_integralAdeles.mp (hN N le_rfl) (v_seq N)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K (v_seq N),
    ← HeightOneSpectrum.coe_ideleFiniteCoord (R := 𝓞 K) (K := K) (v_seq N) (x N)⁻¹] at hmemN
  have hcoord : (v_seq N).ideleFiniteCoord (x N)⁻¹ = (π N)⁻¹ := by
    simp [x, map_inv, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
  rw [hcoord, Units.val_inv_eq_inv_val, map_inv₀,
    (HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one (v_seq N)).mp (hπ N),
    ← WithZero.exp_neg, neg_neg] at hmemN
  have hlt : (1 : ℤᵐ⁰) < WithZero.exp 1 := WithZero.exp_lt_exp.mpr (by omega)
  exact not_le_of_gt hlt hmemN

/-- **Discreteness of $K$ in $\mathbb{A}_K$**: the diagonal copy of $K$ carries
the discrete topology inside the adele ring $\mathbb{A}_K$. -/
theorem discreteTopology_principalAdeleSubgroup :
    DiscreteTopology (NumberField.AdeleRing.principalSubgroup (𝓞 K) K) :=
  inferInstance

/-- The diagonal copy of $K$ is closed in $\mathbb{A}_K$. -/
theorem isClosed_principalAdeleSubgroup :
    IsClosed (NumberField.AdeleRing.principalSubgroup (𝓞 K) K : Set (NumberFieldAdeleRing K)) :=
  TauCeti.GlobalNumberFields.isClosed_principalSubgroup K

/-- **Cocompactness of $K$ in $\mathbb{A}_K$**: the additive quotient
$\mathbb{A}_K / K$ is compact. -/
theorem compactSpace_adeleQuotientPrincipal :
    CompactSpace (NumberFieldAdeleRing K ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 K) K) :=
  TauCeti.GlobalNumberFields.compactSpace_quotient_principalSubgroup K

/-- The **idele class group** $\mathcal{C}_K := \mathbb{I}_K / K^\times$ of a number field $K$
(Section 1.5, unlabelled Definition 1.5.6 (main.tex:400–405)). -/
@[nolint defsWithUnderscore]
abbrev NumberFieldIdeleClassGroup : Type _ := NumberField.IdeleClassGroup (𝓞 K) K

/-- The idele class group $\mathcal{C}_K$ is locally compact. -/
theorem locallyCompactSpace_ideleClassGroup :
    LocallyCompactSpace (NumberFieldIdeleClassGroup K) :=
  inferInstance

/-- The idele class group $\mathcal{C}_K$ is Hausdorff and regular. -/
theorem t3Space_ideleClassGroup : T3Space (NumberFieldIdeleClassGroup K) :=
  inferInstance

section NormalizedAbsValues

variable {K}

omit [NumberField K] in
/-- The **normalized local absolute value** $|\cdot|_w$ at an archimedean place `w`: equal to the
usual norm `‖x‖` at a real place and `‖x‖^2` at a complex place. -/
@[nolint defsWithUnderscore]
def localNormalizedAbsValueInfinite (w : InfinitePlace K) : w.Completion →*₀ ℝ :=
  InfinitePlace.completionNormalizedAbsValue w

omit [NumberField K] in
@[simp]
theorem localNormalizedAbsValueInfinite_apply (w : InfinitePlace K) (x : w.Completion) :
    localNormalizedAbsValueInfinite w x = ‖x‖ ^ w.mult :=
  InfinitePlace.completionNormalizedAbsValue_apply w x

omit [NumberField K] in
/-- First bullet of Definition 1.5.7: at a real place, `|x|_w = ‖x‖`. -/
theorem localNormalizedAbsValueInfinite_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    (x : w.Completion) : localNormalizedAbsValueInfinite w x = ‖x‖ :=
  InfinitePlace.completionNormalizedAbsValue_of_isReal w hw x

omit [NumberField K] in
/-- Second bullet of Definition 1.5.7: at a complex place, `|z|_w = ‖z‖^2` (`z * conj z`). -/
theorem localNormalizedAbsValueInfinite_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (x : w.Completion) : localNormalizedAbsValueInfinite w x = ‖x‖ ^ 2 :=
  InfinitePlace.completionNormalizedAbsValue_of_isComplex w hw x

/-- The **normalized local absolute value** $|\cdot|_v$ at a non-archimedean place `v`. -/
@[nolint defsWithUnderscore]
def localNormalizedAbsValueFinite (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) : ℝ :=
  ‖x‖

@[simp]
theorem localNormalizedAbsValueFinite_apply (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    localNormalizedAbsValueFinite v x = ‖x‖ := by
  dsimp [localNormalizedAbsValueFinite]

/-- Third bullet of Definition 1.5.7: for a uniformizer $\pi$ of $K_v$ (`Valued.v π = exp (-1)`),
$|\pi|_v = q^{-1}$ where $q = |\mathcal{O}_v / \pi \mathcal{O}_v| = \mathrm{N}(v)$. -/
theorem localNormalizedAbsValueFinite_uniformizer (v : HeightOneSpectrum (𝓞 K))
    {π : (v.adicCompletion K)ˣ}
    (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1)) :
    localNormalizedAbsValueFinite v (π : v.adicCompletion K) = (v.asIdeal.absNorm : ℝ)⁻¹ := by
  rw [localNormalizedAbsValueFinite_apply,
    ← TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion v π,
    TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hπ]

end NormalizedAbsValues

/-- The **normalized adelic absolute value** $|x|_{\mathbb{A}_K}$ on $\mathbb{A}_K$
(Section 1.5, Definition 1.5.8 (`main.tex:418–423`)): equals $\prod_\nu |x_\nu|_\nu$ on
units and `0` on non-units. -/
@[nolint defsWithUnderscore]
def adeleAbsValue (x : NumberFieldAdeleRing K) : ℝ := ‖x‖

theorem adeleAbsValue_def (x : NumberFieldAdeleRing K) : adeleAbsValue K x = ‖x‖ := by
  dsimp [adeleAbsValue]

/-- Formula eq. (1.16) of Definition 1.5.8 (`main.tex:420`) on invertible adeles:
$|x|_{\mathbb{A}_K} = \prod_w |x_w|_w \cdot \prod_v |x_v|_v$. -/
theorem adeleAbsValue_of_isUnit {x : NumberFieldAdeleRing K} (hx : IsUnit x) :
    adeleAbsValue K x =
      (∏ w : InfinitePlace K, localNormalizedAbsValueInfinite w (x.1 w)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), localNormalizedAbsValueFinite v (x.2 v) := by
  simpa [adeleAbsValue_def] using NumberField.AdeleRing.norm_apply_of_isUnit hx

/-- On non-invertible adeles, $|x|_{\mathbb{A}_K} = 0$. -/
theorem adeleAbsValue_eq_zero_of_not_isUnit {x : NumberFieldAdeleRing K} (hx : ¬ IsUnit x) :
    adeleAbsValue K x = 0 :=
  NumberField.AdeleRing.norm_eq_zero_of_not_isUnit hx

/-- The **normalized idele norm** $|x|_{\mathbb{A}_K} : \mathbb{I}_K \to^\times \mathbb{R}_{>0}$
(Section 1.5, Definition 1.5.8 (`main.tex:418–423`)). -/
@[nolint defsWithUnderscore]
def ideleAbsValue : NumberFieldIdeleGroup K →* ℝ≥0ˣ :=
  TauCeti.GlobalNumberFields.ideleNorm

/-- Product formula eq. (1.16) (`main.tex:420`) for the idele norm on $\mathbb{I}_K$. -/
theorem ideleAbsValue_apply (x : NumberFieldIdeleGroup K) :
    ((ideleAbsValue K x : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace K, localNormalizedAbsValueInfinite w (w.ideleInfiniteCoord x)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), localNormalizedAbsValueFinite v (v.ideleFiniteCoord x) :=
  TauCeti.GlobalNumberFields.coe_ideleNorm x

/-- Compatibility between `ideleAbsValue` on $\mathbb{I}_K$ and `adeleAbsValue` on
$\mathbb{A}_K$. -/
theorem adeleAbsValue_coe_idele (x : NumberFieldIdeleGroup K) :
    adeleAbsValue K (x : NumberFieldAdeleRing K) = ((ideleAbsValue K x : ℝ≥0) : ℝ) := by
  rw [adeleAbsValue_of_isUnit (K := K) x.isUnit, ideleAbsValue_apply]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [InfinitePlace.coe_ideleInfiniteCoord]
  · refine finprod_congr fun v ↦ ?_
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]

/-- **Formalization note counterexample for Remark 1.5.7**: there exists an idele
$x \in \mathbb{I}_K$ with $|x|_{\mathbb{A}_K} \ne 1$, refuting the source's claim that
$|x|_{\mathbb{A}_K} = 1$ for every $x \in \mathbb{I}_K$. -/
theorem exists_idele_adelicNorm_ne_one :
    ∃ x : NumberFieldIdeleGroup K, ((ideleAbsValue K x : ℝ≥0) : ℝ) ≠ 1 := by
  obtain ⟨x, hx⟩ := TauCeti.GlobalNumberFields.ideleNorm_surjective (K := K)
    (Units.mk0 (2 : ℝ≥0) (by norm_num))
  refine ⟨x, ?_⟩
  change ((TauCeti.GlobalNumberFields.ideleNorm x : ℝ≥0) : ℝ) ≠ 1
  rw [hx]
  norm_num

/-- **Non-compactness of the idele class group**: $\mathcal{C}_K$ is not
compact. -/
theorem noncompactSpace_ideleClassGroup :
    NoncompactSpace (NumberFieldIdeleClassGroup K) :=
  TauCeti.GlobalNumberFields.IdeleClassGroup.noncompactSpace K

theorem not_compactSpace_ideleClassGroup :
    ¬ CompactSpace (NumberFieldIdeleClassGroup K) :=
  not_compactSpace_iff.mpr (noncompactSpace_ideleClassGroup K)

/-- The **norm-$1$ idele group** $\mathbb{I}_K^1 := \ker(| \cdot |_{\mathbb{A}_K})$. -/
@[nolint defsWithUnderscore]
def normOneIdeleGroup : Subgroup (NumberFieldIdeleGroup K) :=
  (ideleAbsValue K).ker

@[simp]
theorem mem_normOneIdeleGroup_iff {x : NumberFieldIdeleGroup K} :
    x ∈ normOneIdeleGroup K ↔ ideleAbsValue K x = 1 :=
  MonoidHom.mem_ker

/-- The **norm-$1$ idele class group** $\mathcal{C}_K^1 := \mathbb{I}_K^1 / K^\times$. -/
@[nolint defsWithUnderscore]
abbrev normOneIdeleClassGroup : Subgroup (NumberFieldIdeleClassGroup K) :=
  TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K

theorem mem_normOneIdeleClassGroup_iff {c : NumberFieldIdeleClassGroup K} :
    c ∈ normOneIdeleClassGroup K ↔ TauCeti.GlobalNumberFields.ideleClassNorm c = 1 :=
  TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff

/-- **Artin's product formula**: for every $x \in K^\times$,
$\prod_w |x|_w^{n_w} \cdot \prod_v |x|_v = 1$. -/
theorem artin_product_formula {x : K} (hx : x ≠ 0) :
    (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ᶠ v : FinitePlace K, v x = 1 :=
  NumberField.prod_abs_eq_one hx

/-- Every principal idele lies in the norm-$1$ idele group $\mathbb{I}_K^1$. -/
theorem principalIdeleHom_mem_normOneIdeleGroup (x : Kˣ) :
    principalIdeleHom K x ∈ normOneIdeleGroup K := by
  rw [mem_normOneIdeleGroup_iff]
  exact TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding x

/-- The principal idele subgroup is contained in $\mathbb{I}_K^1$. -/
theorem principalSubgroup_le_normOneIdeleGroup :
    NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ≤ normOneIdeleGroup K :=
  TauCeti.GlobalNumberFields.principalSubgroup_le_ker_ideleNorm (K := K)

/-- **Compactness of $\mathcal{C}_K^1$**: the norm-$1$ idele class group is
compact as a subset of $\mathcal{C}_K$. -/
theorem isCompact_normOneIdeleClassGroup :
    IsCompact (normOneIdeleClassGroup K : Set (NumberFieldIdeleClassGroup K)) :=
  TauCeti.GlobalNumberFields.IdeleClassGroup.isCompact_normOne K

/-- **Compactness of $\mathcal{C}_K^1$**: $\mathcal{C}_K^1$ is a compact
topological group. -/
theorem compactSpace_normOneIdeleClassGroup :
    CompactSpace (normOneIdeleClassGroup K) :=
  TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_normOne K

end AdelesAndIdeles

end Papers.arxiv_2307_12007
