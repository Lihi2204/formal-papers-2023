module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira M. Gessel, "Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees",
arXiv:2305.03157 (v1), https://arxiv.org/abs/2305.03157. Original paper copyright (c) 2023
Ira M. Gessel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import Mathlib.Topology.Instances.Rat

/-!
# Weights, Generating Functions, Multisets, and the Exponential Derivative Recurrence

Formalization of the enumerative generating-function framework for size-weighted sets and
multisets, symmetric-function power-series operators $h_2[f]$ and $h[f]$, Euler product and
plethystic exponential formulas for multiset generating series, worked dice enumeration examples,
and the formal exponential derivative coefficient recurrence from Ira M. Gessel,
*Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees* (`arXiv:2305.03157v1`).

## Main declarations
- `Papers.arxiv_2305_03157.HasFiniteSizeFibers`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_congr_equiv`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_sum`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_prod`,
  `Papers.arxiv_2305_03157.hasSum_sizeGeneratingSeries`:
  finite-fiber condition and formal generating series $A(x) = \sum_{a \in \mathcal{A}} x^{s(a)}$
  for size-weighted sets, with bijection invariance and disjoint-union / Cartesian-product laws.
- `Papers.arxiv_2305_03157.multisetSize`,
  `Papers.arxiv_2305_03157.hasFiniteSizeFibers_multiset_card`,
  `Papers.arxiv_2305_03157.hasFiniteSizeFibers_multisetSize_iff`: additive multiset size and
  sharp characterizations of fiber finiteness for fixed-cardinality and unrestricted multisets.
- `Papers.arxiv_2305_03157.homogSymmTwo`, `Papers.arxiv_2305_03157.homogSymmTotal`,
  `Papers.arxiv_2305_03157.summable_inv_smul_expand`,
  `Papers.arxiv_2305_03157.tsum_inv_smul_expand_eq_divisorTransform`,
  `Papers.arxiv_2305_03157.homogSymmTotal_eq_plethysticExp`: symmetric power-series operators
  $h_2[f] = \frac{1}{2}(f(x)^2 + f(x^2))$ and
  $h[f] = \exp\!\left(\sum_{k=1}^\infty \frac{f(x^k)}{k}\right)$ over
  $\mathbb{Q}\llbracket X \rrbracket$, together with their convergence and bridge to
  `PowerSeries.divisorTransform` and `PowerSeries.plethysticExp`.
- `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_zero`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_one`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_two`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo`: generating
  series for $0$-, $1$-, and $2$-element multisets (requiring no positivity assumption on sizes).
- `Papers.arxiv_2305_03157.multisetSizeCount_eq_weightedPartitionCount`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_weightedPartitionSeries`,
  `Papers.arxiv_2305_03157.hasProd_sizeGeneratingSeries_multiset`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_tprod`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_exp_tsum`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_homogSymmTotal`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_exp_tsum_of_finite_multiset`,
  `Papers.arxiv_2305_03157.hasSum_sizeGeneratingSeries_multiset_card`: colored-partition bridge,
  infinite Euler product $\prod_{a \in \mathcal{A}} (1 - x^{s(a)})^{-1}$, plethystic exponential
  formula for all multisets, and cardinality-stratified infinite sum
  $h[A(x)] = \sum_{n=0}^\infty h_n[A(x)]$.
- `Papers.arxiv_2305_03157.mul_coeff_succ_eq_sum_of_eq_subst_exp`: formal logarithmic-derivative
  recurrence $(n + 1) g_{n + 1} = \sum_{k = 0}^n (k + 1) f_{k + 1} g_{n - k}$ for
  $g(x) = \exp(f(x))$.
- `Papers.arxiv_2305_03157.dieFaceSize`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_dieFaceSize`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_two_dice`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_any_dice_eq_exp_tsum`,
  `Papers.arxiv_2305_03157.coeff_sizeGeneratingSeries_any_dice`: worked generating functions for
  one die, two indistinguishable dice, and an arbitrary multiset of dice.

## Source correspondence
Source file: `hunting-5-2-23-for_arXiv.tex` (`arXiv:2305.03157v1`):
- Section 3, lines 295–316 (weights, generating functions, and multiset sizes):
  `Papers.arxiv_2305_03157.HasFiniteSizeFibers`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries`,
  `Papers.arxiv_2305_03157.hasSum_sizeGeneratingSeries`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_congr_equiv`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_sum`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_prod`,
  `Papers.arxiv_2305_03157.multisetSize`,
  `Papers.arxiv_2305_03157.hasFiniteSizeFibers_multiset_card`,
  `Papers.arxiv_2305_03157.hasFiniteSizeFibers_multisetSize_iff`,
  `Papers.arxiv_2305_03157.homogSymmTwo`,
  `Papers.arxiv_2305_03157.homogSymmTotal`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_zero`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_one`,
  `Papers.arxiv_2305_03157.hasSum_sizeGeneratingSeries_multiset_card`,
  `Papers.arxiv_2305_03157.tsum_sizeGeneratingSeries_multiset_card`.
- Lemma 3.1 (`\label{l-h2}`, lines 318–330):
  `Papers.arxiv_2305_03157.two_mul_natCard_multiset_card_two`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_two`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo`.
- Equation (1) (`\label{e-msetgf1}`, line 349) and Lemma 3.2 (`\label{l-h}`, lines 333–360):
  `Papers.arxiv_2305_03157.summable_inv_smul_expand`,
  `Papers.arxiv_2305_03157.tsum_inv_smul_expand_eq_divisorTransform`,
  `Papers.arxiv_2305_03157.homogSymmTotal_eq_plethysticExp`,
  `Papers.arxiv_2305_03157.multisetSizeCount_eq_weightedPartitionCount`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_weightedPartitionSeries`,
  `Papers.arxiv_2305_03157.hasProd_sizeGeneratingSeries_multiset`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_tprod`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_exp_tsum`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_homogSymmTotal`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_multiset_eq_exp_tsum_of_finite_multiset`.
- Section 3 worked dice examples (lines 362–372):
  `Papers.arxiv_2305_03157.dieFaceSize`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_dieFaceSize`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_two_dice`,
  `Papers.arxiv_2305_03157.sizeGeneratingSeries_any_dice_eq_exp_tsum`,
  `Papers.arxiv_2305_03157.coeff_sizeGeneratingSeries_any_dice`.
- Equation (3) (`\label{e-exprec}`, lines 401–407):
  `Papers.arxiv_2305_03157.mul_coeff_succ_eq_sum_of_eq_subst_exp`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03157

open Combinatorics PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Size-weighted sets and formal generating series -/

section SizeGeneratingSeries

/-- A size function $s : A \to \mathbb{N}$ has **finite size fibers** if for every
$n \in \mathbb{N}$ there are only finitely many elements $a \in A$ with $s(a) = n$. -/
def HasFiniteSizeFibers {A : Type*} (s : A → ℕ) : Prop :=
  ∀ n : ℕ, {a : A | s a = n}.Finite
/-- Definitional unfolding of `Papers.arxiv_2305_03157.HasFiniteSizeFibers`. -/
theorem hasFiniteSizeFibers_def {A : Type*} (s : A → ℕ) :
    HasFiniteSizeFibers s = ∀ n : ℕ, {a : A | s a = n}.Finite := rfl
@[simp, grind =] theorem hasFiniteSizeFibers_iff {A : Type*} {s : A → ℕ} :
    HasFiniteSizeFibers s ↔ ∀ n : ℕ, {a : A | s a = n}.Finite := Iff.rfl
/-- Every size function on a finite type has finite size fibers. -/
theorem hasFiniteSizeFibers_of_finite {A : Type*} [Finite A] (s : A → ℕ) :
    HasFiniteSizeFibers s := fun _ ↦ Set.toFinite _
/-- If $s : A \to \mathbb{N}$ has finite size fibers, then for every bound $n \in \mathbb{N}$ the
sublevel set $\{a \in A \mid s(a) \le n\}$ is finite. -/
theorem HasFiniteSizeFibers.finite_le {A : Type*} {s : A → ℕ} (hs : HasFiniteSizeFibers s)
    (n : ℕ) : {a : A | s a ≤ n}.Finite := by
  refine ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦ hs k).subset fun a ha ↦ ?_
  exact Set.mem_iUnion₂.mpr ⟨s a, Finset.mem_range.mpr (Nat.lt_succ_of_le ha), rfl⟩
/-- Transfer of `HasFiniteSizeFibers` along a size-preserving equivalence. -/
theorem HasFiniteSizeFibers.congr_equiv {A B : Type*} {sA : A → ℕ} {sB : B → ℕ}
    (e : A ≃ B) (he : ∀ a, sB (e a) = sA a) :
    HasFiniteSizeFibers sA ↔ HasFiniteSizeFibers sB := by
  refine ⟨fun hA n ↦ ?_, fun hB n ↦ ?_⟩
  · refine ((hA n).image e).subset fun b hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    change sA (e.symm b) = n; rw [← he (e.symm b), e.apply_symm_apply]; exact hb
  · refine ((hB n).image e.symm).subset fun a ha ↦ ⟨e a, ?_, e.symm_apply_apply a⟩
    change sB (e a) = n; rw [he a]; exact ha

/-- The **size generating series** $\sum_{n=0}^\infty |\{a \in A \mid s(a) = n\}|\, X^n \in
R\llbracket X \rrbracket$ of a size-weighted carrier $(A, s)$ over a semiring $R$. -/
noncomputable def sizeGeneratingSeries (R : Type*) [Semiring R] {A : Type*} (s : A → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.card {a : A // s a = n} : R)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.sizeGeneratingSeries`. -/
theorem sizeGeneratingSeries_def (R : Type*) [Semiring R] {A : Type*} (s : A → ℕ) :
    sizeGeneratingSeries R s = PowerSeries.mk fun n ↦ (Nat.card {a : A // s a = n} : R) := rfl
@[simp, grind =] theorem coeff_sizeGeneratingSeries (R : Type*) [Semiring R] {A : Type*}
    (s : A → ℕ) (n : ℕ) :
    PowerSeries.coeff n (sizeGeneratingSeries R s) = (Nat.card {a : A // s a = n} : R) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_sizeGeneratingSeries (R : Type*) [Semiring R] {A : Type*}
    (s : A → ℕ) :
    PowerSeries.constantCoeff (sizeGeneratingSeries R s) = (Nat.card {a : A // s a = 0} : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sizeGeneratingSeries]
/-- When every element of $A$ has positive size, the constant coefficient of
`sizeGeneratingSeries R s` vanishes. -/
theorem constantCoeff_sizeGeneratingSeries_eq_zero_of_pos (R : Type*) [Semiring R] {A : Type*}
    {s : A → ℕ} (hpos : ∀ a : A, 0 < s a) :
    PowerSeries.constantCoeff (sizeGeneratingSeries R s) = 0 := by
  have : IsEmpty {a : A // s a = 0} := ⟨fun ⟨a, ha⟩ ↦ (hpos a).ne' ha⟩
  rw [constantCoeff_sizeGeneratingSeries, Nat.card_of_isEmpty, Nat.cast_zero]
@[simp] theorem map_sizeGeneratingSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {A : Type*} (s : A → ℕ) :
    PowerSeries.map φ (sizeGeneratingSeries R s) = sizeGeneratingSeries S s := by ext n; simp
/-- Bijection invariance of `sizeGeneratingSeries` under any size-preserving equivalence
$e : A \simeq B$. -/
theorem sizeGeneratingSeries_congr_equiv (R : Type*) [Semiring R] {A B : Type*}
    {sA : A → ℕ} {sB : B → ℕ} (e : A ≃ B) (he : ∀ a, sB (e a) = sA a) :
    sizeGeneratingSeries R sA = sizeGeneratingSeries R sB := by
  ext n; simp only [coeff_sizeGeneratingSeries]; congr 1
  exact Nat.card_congr (Equiv.subtypeEquiv e fun a ↦ by rw [he a])

/-- Coefficientwise infinite-sum representation $A(X) = \sum_{a \in A} X^{s(a)}$ in
`PowerSeries.WithPiTopology` for any carrier $(A, s)$ with finite size fibers. -/
theorem hasSum_sizeGeneratingSeries (R : Type*) [Semiring R] [TopologicalSpace R] {A : Type*}
    {s : A → ℕ} (hs : HasFiniteSizeFibers s) :
    HasSum (fun a : A ↦ (PowerSeries.X : R⟦X⟧) ^ s a) (sizeGeneratingSeries R s) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_sizeGeneratingSeries]
  let F : Finset A := (hs n).toFinset
  have hzero : ∀ a ∉ F, PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ s a) = 0 := by
    intro a ha
    have hne : n ≠ s a := fun h ↦ ha ((hs n).mem_toFinset.mpr h.symm)
    rw [PowerSeries.coeff_X_pow, ite_eq_right hne]
  have hsum : ∑ a ∈ F, PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ s a) =
      (Nat.card {a : A // s a = n} : R) := by
    have h1 : ∀ a ∈ F, PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ s a) = 1 := by
      intro a ha
      have heq : n = s a := ((hs n).mem_toFinset.mp ha).symm
      rw [PowerSeries.coeff_X_pow, ite_eq_left heq]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]; congr 1
    rw [← Nat.card_eq_finsetCard F]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ (hs n).mem_toFinset)
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hzero
/-- Disjoint union `A ⊕ B` preserves `HasFiniteSizeFibers`. -/
theorem hasFiniteSizeFibers_sum {A B : Type*} {sA : A → ℕ} {sB : B → ℕ}
    (hA : HasFiniteSizeFibers sA) (hB : HasFiniteSizeFibers sB) :
    HasFiniteSizeFibers (Sum.elim sA sB) := by
  intro n; refine (((hA n).image Sum.inl).union ((hB n).image Sum.inr)).subset ?_
  rintro (a | b) h
  · exact Set.mem_union_left _ ⟨a, h, rfl⟩
  · exact Set.mem_union_right _ ⟨b, h, rfl⟩
/-- Generating series of a disjoint union `A ⊕ B` with finite size fibers equals the sum of the
generating series. -/
theorem sizeGeneratingSeries_sum (R : Type*) [Semiring R] {A B : Type*}
    {sA : A → ℕ} {sB : B → ℕ} (hA : HasFiniteSizeFibers sA) (hB : HasFiniteSizeFibers sB) :
    sizeGeneratingSeries R (Sum.elim sA sB) =
      sizeGeneratingSeries R sA + sizeGeneratingSeries R sB := by
  ext n; simp only [coeff_sizeGeneratingSeries, map_add]
  have : Finite {a : A // sA a = n} := hA n
  have : Finite {b : B // sB b = n} := hB n
  have heq : Nat.card {x : A ⊕ B // Sum.elim sA sB x = n} =
      Nat.card ({a : A // sA a = n} ⊕ {b : B // sB b = n}) :=
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | Sum.inl a, ha => Sum.inl ⟨a, ha⟩
          | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
        invFun := fun | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
        left_inv := by rintro ⟨a | b, h⟩ <;> rfl
        right_inv := by rintro (⟨a, ha⟩ | ⟨b, hb⟩) <;> rfl }
  rw [heq, Nat.card_sum, Nat.cast_add]
/-- Cartesian product `A × B` with additive size `(a, b) ↦ sA a + sB b` preserves
`HasFiniteSizeFibers`. -/
theorem hasFiniteSizeFibers_prod {A B : Type*} {sA : A → ℕ} {sB : B → ℕ}
    (hA : HasFiniteSizeFibers sA) (hB : HasFiniteSizeFibers sB) :
    HasFiniteSizeFibers (fun p : A × B ↦ sA p.1 + sB p.2) := by
  intro n; refine ((hA.finite_le n).prod (hB.finite_le n)).subset ?_
  rintro ⟨a, b⟩ (h : sA a + sB b = n); exact ⟨by dsimp; omega, by dsimp; omega⟩
/-- Generating series of a Cartesian product `A × B` with additive size `(a, b) ↦ sA a + sB b`
and finite size fibers equals the Cauchy product of the factor generating series. -/
theorem sizeGeneratingSeries_prod (R : Type*) [Semiring R] {A B : Type*}
    {sA : A → ℕ} {sB : B → ℕ} (hA : HasFiniteSizeFibers sA) (hB : HasFiniteSizeFibers sB) :
    sizeGeneratingSeries R (fun p : A × B ↦ sA p.1 + sB p.2) =
      sizeGeneratingSeries R sA * sizeGeneratingSeries R sB := by
  classical
  ext n; rw [coeff_sizeGeneratingSeries, PowerSeries.coeff_mul]
  simp only [coeff_sizeGeneratingSeries]
  have hcard : Nat.card {p : A × B // sA p.1 + sB p.2 = n} =
      ∑ ij ∈ Finset.antidiagonal n,
        Nat.card {a : A // sA a = ij.1} * Nat.card {b : B // sB b = ij.2} := by
    let e : {p : A × B // sA p.1 + sB p.2 = n} ≃
        Σ ij : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
          {a : A // sA a = ij.1.1} × {b : B // sB b = ij.1.2} :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ ↦
          ⟨⟨(sA a, sB b), Finset.mem_antidiagonal.mpr h⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
        invFun := fun ⟨⟨_, hij⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
          ⟨(a, b), by rw [ha, hb]; exact Finset.mem_antidiagonal.mp hij⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := by
          rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩; dsimp at ha hb ⊢; subst ha hb; rfl }
    have hfinA : ∀ k, Fintype {a : A // sA a = k} :=
      fun k ↦ @Fintype.ofFinite {a : A // sA a = k} (hA k)
    have hfinB : ∀ k, Fintype {b : B // sB b = k} :=
      fun k ↦ @Fintype.ofFinite {b : B // sB b = k} (hB k)
    let _ : ∀ ij : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
        Fintype ({a : A // sA a = ij.1.1} × {b : B // sB b = ij.1.2}) :=
      fun ij ↦ @instFintypeProd _ _ (hfinA ij.1.1) (hfinB ij.1.2)
    let _ : Fintype {p : A × B // sA p.1 + sB p.2 = n} := Fintype.ofEquiv _ e.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.antidiagonal n)
        (fun ij ↦ Nat.card {a : A // sA a = ij.1} * Nat.card {b : B // sB b = ij.2})]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [@Fintype.card_prod _ _ (hfinA ij.1.1) (hfinB ij.1.2),
      @Nat.card_eq_fintype_card _ (hfinA ij.1.1), @Nat.card_eq_fintype_card _ (hfinB ij.1.2)]
  rw [hcard, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_mul _ _
/-- Expanding `sizeGeneratingSeries R s` by $X \mapsto X^k$ ($k \neq 0$) corresponds to scaling
every element's size by $k$. -/
theorem expand_sizeGeneratingSeries (R : Type*) [CommRing R] {A : Type*} (s : A → ℕ)
    (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.expand k hk (sizeGeneratingSeries R s) =
      sizeGeneratingSeries R (fun a : A ↦ k * s a) := by
  ext n; rw [PowerSeries.coeff_expand, coeff_sizeGeneratingSeries]
  by_cases hkn : k ∣ n
  · obtain ⟨m, rfl⟩ := hkn
    rw [ite_eq_left (dvd_mul_right k m), coeff_sizeGeneratingSeries,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hk)]
    congr 1; exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦
      ⟨fun h ↦ by subst h; rfl, fun h ↦ Nat.mul_left_cancel (Nat.pos_of_ne_zero hk) h⟩)
  · rw [ite_eq_right hkn, coeff_sizeGeneratingSeries]
    have : IsEmpty {a : A // k * s a = n} := ⟨fun ⟨a, ha⟩ ↦ hkn ⟨s a, ha.symm⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
end SizeGeneratingSeries

/-! ### Multiset size and fiber finiteness characterizations -/

section MultisetSize

/-- The additive **multiset size** $\sum_{a \in m} s(a)$ induced on `Multiset A` by a size function
$s : A \to \mathbb{N}$. -/
def multisetSize {A : Type*} (s : A → ℕ) (m : Multiset A) : ℕ := (m.map s).sum
/-- Definitional unfolding of `Papers.arxiv_2305_03157.multisetSize`. -/
theorem multisetSize_def {A : Type*} (s : A → ℕ) (m : Multiset A) :
    multisetSize s m = (m.map s).sum := rfl
@[simp, grind =] theorem multisetSize_zero {A : Type*} (s : A → ℕ) :
    multisetSize s 0 = 0 := by simp [multisetSize]
@[simp, grind =] theorem multisetSize_cons {A : Type*} (s : A → ℕ) (a : A) (m : Multiset A) :
    multisetSize s (a ::ₘ m) = s a + multisetSize s m := by simp [multisetSize]
@[simp, grind =] theorem multisetSize_singleton {A : Type*} (s : A → ℕ) (a : A) :
    multisetSize s {a} = s a := by simp [multisetSize]
@[simp, grind =] theorem multisetSize_add {A : Type*} (s : A → ℕ) (m₁ m₂ : Multiset A) :
    multisetSize s (m₁ + m₂) = multisetSize s m₁ + multisetSize s m₂ := by simp [multisetSize]
@[simp, grind =] theorem multisetSize_replicate {A : Type*} (s : A → ℕ) (k : ℕ) (a : A) :
    multisetSize s (Multiset.replicate k a) = k * s a := by simp [multisetSize]
/-- Every member of a multiset $m$ has size bounded above by `multisetSize s m`. -/
theorem le_multisetSize_of_mem {A : Type*} {s : A → ℕ} {a : A} {m : Multiset A} (ha : a ∈ m) :
    s a ≤ multisetSize s m :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem s ha)
/-- When all element sizes are positive, the cardinality of every multiset is bounded above by its
total `multisetSize`. -/
theorem card_le_multisetSize {A : Type*} {s : A → ℕ} (hpos : ∀ a : A, 0 < s a) (m : Multiset A) :
    m.card ≤ multisetSize s m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.card_cons, multisetSize_cons]; have := hpos a; omega

/-- For every fixed cardinality $k \in \mathbb{N}$, if $s : A \to \mathbb{N}$ has finite size
fibers then `multisetSize s` restricted to $k$-element multisets has finite size fibers (even when
elements of size $0$ exist in $A$). -/
theorem hasFiniteSizeFibers_multiset_card {A : Type*} {s : A → ℕ} (hs : HasFiniteSizeFibers s)
    (k : ℕ) :
    HasFiniteSizeFibers (fun m : {m : Multiset A // m.card = k} ↦ multisetSize s m.1) := by
  intro n
  let S := {a : A | s a ≤ n}
  have : Finite S := hs.finite_le n
  let Ψ : (Fin k → S) → {m : Multiset A // m.card = k} :=
    fun f ↦ ⟨↑(List.ofFn fun i ↦ (f i).1), by simp⟩
  refine (Set.finite_range Ψ).subset ?_
  rintro ⟨m, hm_card⟩ (hm_size : multisetSize s m = n)
  obtain ⟨l, rfl⟩ : ∃ l : List A, (l : Multiset A) = m := Quot.exists_rep m
  have hlen : l.length = k := by simpa using hm_card
  let f : Fin k → S := fun i ↦
    ⟨l[i.1]'((i.2).trans_eq hlen.symm), by
      change s _ ≤ n
      rw [← hm_size]
      exact le_multisetSize_of_mem (Multiset.mem_coe.mpr (List.getElem_mem _))⟩
  refine ⟨f, Subtype.ext ?_⟩
  change (↑(List.ofFn fun i : Fin k ↦ l[i.1]'((i.2).trans_eq hlen.symm)) : Multiset A) = ↑l
  congr 1
  exact List.ext_getElem (by simp [hlen]) (fun i _ _ ↦ by simp)

/-- **Exact finiteness characterization for unrestricted multisets**: `multisetSize s` has finite
size fibers on `Multiset A` if and only if $s$ has finite size fibers on $A$ and every element of
$A$ has strictly positive size. -/
theorem hasFiniteSizeFibers_multisetSize_iff {A : Type*} {s : A → ℕ} :
    HasFiniteSizeFibers (multisetSize s) ↔ HasFiniteSizeFibers s ∧ ∀ a : A, 0 < s a := by
  refine ⟨fun hm ↦ ⟨fun n ↦ ?_, fun a ↦ ?_⟩, fun ⟨hs, hpos⟩ n ↦ ?_⟩
  · refine ((hm n).preimage (fun _ _ _ _ h ↦ Multiset.singleton_inj.mp h)).subset ?_
    intro a (ha : s a = n)
    change multisetSize s {a} = n
    rwa [multisetSize_singleton]
  · by_contra hle
    have hsa : s a = 0 := Nat.eq_zero_of_not_pos hle
    have hinj : Function.Injective (fun k : ℕ ↦ Multiset.replicate k a) := fun k₁ k₂ h ↦ by
      simpa using congrArg Multiset.card h
    have hsub : Set.range (fun k : ℕ ↦ Multiset.replicate k a) ⊆
        {m : Multiset A | multisetSize s m = 0} := by
      rintro _ ⟨k, rfl⟩
      change multisetSize s (Multiset.replicate k a) = 0
      rw [multisetSize_replicate, hsa, mul_zero]
    exact Set.infinite_range_of_injective hinj ((hm 0).subset hsub)
  · refine (((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦
        (hasFiniteSizeFibers_multiset_card hs k n).image Subtype.val)).subset ?_
    intro m (hm : multisetSize s m = n)
    have hcard : m.card < n + 1 := Nat.lt_succ_of_le (hm ▸ card_le_multisetSize hpos m)
    exact Set.mem_iUnion₂.mpr
      ⟨m.card, Finset.mem_range.mpr hcard, ⟨⟨m, rfl⟩, hm, rfl⟩⟩

end MultisetSize

/-! ### Symmetric power-series operators $h_2[f]$ and $h[f]$ -/

/-- The degree-$2$ complete homogeneous symmetric operator
$h_2[f] := \frac{1}{2}\bigl(f(X)^2 + f(X^2)\bigr)$ on $\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def homogSymmTwo (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (1 / 2 : ℚ) • (f ^ 2 + PowerSeries.expand 2 two_ne_zero f)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.homogSymmTwo`. -/
theorem homogSymmTwo_def (f : ℚ⟦X⟧) :
    homogSymmTwo f = (1 / 2 : ℚ) • (f ^ 2 + PowerSeries.expand 2 two_ne_zero f) := rfl
@[simp, grind =] theorem coeff_homogSymmTwo (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (homogSymmTwo f) =
      (1 / 2 : ℚ) * (coeff n (f ^ 2) + if 2 ∣ n then coeff (n / 2) f else 0) := by
  simp only [homogSymmTwo, map_smul, map_add, coeff_expand, smul_eq_mul]
@[simp] theorem constantCoeff_homogSymmTwo (f : ℚ⟦X⟧) :
    constantCoeff (homogSymmTwo f) =
      (1 / 2 : ℚ) * (constantCoeff f ^ 2 + constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_homogSymmTwo]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div, coeff_zero_eq_constantCoeff_apply, map_pow]

/-- The total complete homogeneous symmetric operator
$h[f] := \exp\!\left(\sum_{k=1}^\infty \frac{f(X^k)}{k}\right)$ on
$\mathbb{Q}\llbracket X \rrbracket$, evaluated via substitution into `PowerSeries.exp ℚ` and a
topological `tsum` in `PowerSeries.WithPiTopology`. -/
noncomputable def homogSymmTotal (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (PowerSeries.exp ℚ).subst (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero f)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.homogSymmTotal`. -/
theorem homogSymmTotal_def (f : ℚ⟦X⟧) :
    homogSymmTotal f =
      (PowerSeries.exp ℚ).subst
        (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero f) := rfl

/-- When $f \in \mathbb{Q}\llbracket X \rrbracket$ has zero constant coefficient, the family
$k \mapsto \frac{1}{k} f(X^k)$ ($k \in \mathbb{N}_+$) has coefficientwise infinite sum equal to
`PowerSeries.divisorTransform f`. -/
theorem hasSum_inv_smul_expand_divisorTransform {f : ℚ⟦X⟧} (hf : f.constantCoeff = 0) :
    HasSum (fun k : ℕ+ ↦ ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero f)
      (divisorTransform f) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (fun k : ℕ+ ↦ coeff 0 (((k : ℚ)⁻¹) • expand (k : ℕ) k.ne_zero f)) = 0 := by
      ext1 k
      simp [coeff_zero_eq_constantCoeff, hf]
    rw [h0, coeff_divisorTransform, ite_eq_left rfl]
    exact hasSum_zero
  · classical
    let toPNat : {d // d ∈ n.divisors} → ℕ+ := fun d ↦ ⟨d.1, Nat.pos_of_mem_divisors d.2⟩
    let F : Finset ℕ+ := n.divisors.attach.image toPNat
    have hzero : ∀ k ∉ F, coeff n (((k : ℚ)⁻¹) • expand (k : ℕ) k.ne_zero f) = 0 := by
      intro k hk
      have hnot_dvd : ¬ (k : ℕ) ∣ n := by
        intro hdvd
        have hmem : (k : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, hn⟩
        have hkF : k ∈ F := by
          have heq : toPNat ⟨(k : ℕ), hmem⟩ = k := Subtype.ext rfl
          exact heq ▸ Finset.mem_image_of_mem toPNat (Finset.mem_attach _ _)
        exact hk hkF
      simp [coeff_expand, hnot_dvd]
    have hsum : (∑ k ∈ F, coeff n (((k : ℚ)⁻¹) • expand (k : ℕ) k.ne_zero f)) =
        coeff n (divisorTransform f) := by
      have hinj : ∀ a ∈ n.divisors.attach, ∀ b ∈ n.divisors.attach,
          toPNat a = toPNat b → a = b :=
        fun _ _ _ _ h ↦ Subtype.ext (congrArg PNat.val h)
      rw [coeff_divisorTransform, ite_eq_right hn, Finset.sum_image hinj,
        ← Finset.sum_attach n.divisors
          (fun d ↦ algebraMap ℚ ℚ (1 / (d : ℚ)) * coeff (n / d) f)]
      refine Finset.sum_congr rfl fun ⟨d, hd⟩ _ ↦ ?_
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      change coeff n (((d : ℚ)⁻¹) • expand d (Nat.pos_of_mem_divisors hd).ne' f) = _
      simp [coeff_expand, hdvd, one_div]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hzero

/-- When $f \in \mathbb{Q}\llbracket X \rrbracket$ has zero constant coefficient, the series
$\sum_{k \in \mathbb{N}_+} \frac{1}{k} f(X^k)$ is summable in `PowerSeries.WithPiTopology`. -/
theorem summable_inv_smul_expand {f : ℚ⟦X⟧} (hf : f.constantCoeff = 0) :
    Summable (fun k : ℕ+ ↦ ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero f) :=
  (hasSum_inv_smul_expand_divisorTransform hf).summable

/-- When $f \in \mathbb{Q}\llbracket X \rrbracket$ has zero constant coefficient, the topological
sum $\sum_{k \in \mathbb{N}_+} \frac{1}{k} f(X^k)$ equals `PowerSeries.divisorTransform f`. -/
theorem tsum_inv_smul_expand_eq_divisorTransform {f : ℚ⟦X⟧} (hf : f.constantCoeff = 0) :
    (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero f) = divisorTransform f :=
  (hasSum_inv_smul_expand_divisorTransform hf).tsum_eq

/-- For every $f \in \mathbb{Q}\llbracket X \rrbracket$ with `f.constantCoeff = 0`,
`homogSymmTotal f` agrees with `plethysticExp f`. -/
theorem homogSymmTotal_eq_plethysticExp {f : ℚ⟦X⟧} (hf : f.constantCoeff = 0) :
    homogSymmTotal f = plethysticExp f := by
  rw [homogSymmTotal_def, tsum_inv_smul_expand_eq_divisorTransform hf, ← plethysticExp_def]

/-! ### Generating series for $0$-, $1$-, and $2$-element multisets -/

/-- The generating series for $0$-element multisets over any carrier $(A, s)$ equals $1$. -/
@[simp] theorem sizeGeneratingSeries_multiset_card_zero (R : Type*) [Semiring R] {A : Type*}
    (s : A → ℕ) :
    sizeGeneratingSeries R (fun m : {m : Multiset A // m.card = 0} ↦ multisetSize s m.1) = 1 := by
  ext n; rw [coeff_sizeGeneratingSeries, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left rfl]
    have : Unique {m : {m : Multiset A // m.card = 0} // multisetSize s m.1 = 0} :=
      { default := ⟨⟨0, Multiset.card_zero⟩, multisetSize_zero s⟩
        uniq := fun ⟨⟨m, hm⟩, _⟩ ↦ by obtain rfl := Multiset.card_eq_zero.mp hm; rfl }
    rw [Nat.card_unique, Nat.cast_one]
  · rw [ite_eq_right hn]
    have : IsEmpty {m : {m : Multiset A // m.card = 0} // multisetSize s m.1 = n} :=
      ⟨fun ⟨⟨m, hm⟩, hsize⟩ ↦ by
        obtain rfl := Multiset.card_eq_zero.mp hm
        exact hn (hsize.symm.trans (multisetSize_zero s))⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
/-- The generating series for $1$-element multisets over $(A, s)$ equals
`sizeGeneratingSeries R s`. -/
@[simp] theorem sizeGeneratingSeries_multiset_card_one (R : Type*) [Semiring R] {A : Type*}
    (s : A → ℕ) :
    sizeGeneratingSeries R (fun m : {m : Multiset A // m.card = 1} ↦ multisetSize s m.1) =
      sizeGeneratingSeries R s := by
  symm
  refine sizeGeneratingSeries_congr_equiv R
    { toFun := fun a ↦ ⟨{a}, Multiset.card_singleton a⟩
      invFun := fun m ↦ (Sym.oneEquiv (α := A)).symm m
      left_inv := fun a ↦ (Sym.oneEquiv (α := A)).symm_apply_apply a
      right_inv := fun m ↦ (Sym.oneEquiv (α := A)).apply_symm_apply m }
    (fun a ↦ multisetSize_singleton s a)

private noncomputable def sym2EquivOrdPair {A : Type*} [LinearOrder A] :
    Sym2 A ≃ {p : A × A // p.1 ≤ p.2} where
  toFun := Sym2.lift
    ⟨fun a b ↦ ⟨(min a b, max a b), min_le_max⟩,
      fun a b ↦ Subtype.ext (Prod.ext (min_comm a b) (max_comm a b))⟩
  invFun p := s(p.1.1, p.1.2)
  left_inv := Sym2.ind fun a b ↦ by
    dsimp; rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]
  right_inv := by rintro ⟨⟨a, b⟩, h⟩; ext <;> simp [h]

private lemma multisetSize_equivMultiset_eq_ordPair {A : Type*} [LinearOrder A] (s : A → ℕ)
    (z : Sym2 A) :
    multisetSize s (Sym2.equivMultiset A z).1 =
      s (sym2EquivOrdPair z).1.1 + s (sym2EquivOrdPair z).1.2 := by
  induction z using Sym2.ind with
  | _ a b =>
    have hm : (Sym2.equivMultiset A s(a, b)).1 = {a, b} := rfl
    rw [hm, Multiset.insert_eq_cons, multisetSize_cons, multisetSize_singleton]
    dsimp [sym2EquivOrdPair]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]

private noncomputable def doubleOrdPairEquiv {A : Type*} [LinearOrder A] :
    Bool × {p : A × A // p.1 ≤ p.2} ≃ (A × A) ⊕ A where
  toFun
    | (false, ⟨(a, b), _⟩) => Sum.inl (a, b)
    | (true, ⟨(a, b), _⟩) => if a = b then Sum.inr a else Sum.inl (b, a)
  invFun
    | Sum.inl (x, y) =>
        if h : x ≤ y then (false, ⟨(x, y), h⟩) else (true, ⟨(y, x), le_of_not_ge h⟩)
    | Sum.inr a => (true, ⟨(a, a), le_rfl⟩)
  left_inv := by
    rintro ⟨(_ | _), ⟨⟨a, b⟩, h⟩⟩
    · dsimp; rw [dite_eq_left h]
    · dsimp; by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab]; dsimp
        rw [dite_eq_right (fun hba ↦ hab (le_antisymm h hba))]
  right_inv := by
    rintro (⟨x, y⟩ | a)
    · dsimp; by_cases h : x ≤ y
      · rw [dite_eq_left h]
      · rw [dite_eq_right h]; dsimp; rw [ite_eq_right (fun heq : y = x ↦ h (heq ▸ le_rfl))]
    · simp

/-- Combinatorial double-counting identity for $2$-element multisets of total size $n$:
$2\,|\{m \in M_2(A) \mid s(m) = n\}| = |\{(a, b) \in A^2 \mid s(a) + s(b) = n\}| +
|\{a \in A \mid 2 s(a) = n\}|$ for any size function $s : A \to \mathbb{N}$ with finite fibers. -/
theorem two_mul_natCard_multiset_card_two {A : Type*} {s : A → ℕ} (hs : HasFiniteSizeFibers s)
    (n : ℕ) :
    2 * Nat.card {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n} =
      Nat.card {p : A × A // s p.1 + s p.2 = n} + Nat.card {a : A // 2 * s a = n} := by
  classical
  let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
  have hfinM : Finite {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n} :=
    hasFiniteSizeFibers_multiset_card hs 2 n
  have hfinP : Finite {p : A × A // s p.1 + s p.2 = n} := hasFiniteSizeFibers_prod hs hs n
  have hfinD : Finite {a : A // 2 * s a = n} := by
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      have hsub : {a : A | 2 * s a = 2 * k} ⊆ {a : A | s a = k} :=
        fun a ha ↦ by dsimp at ha ⊢; omega
      exact (hs k).subset hsub
    · have : IsEmpty {a : A // 2 * s a = n} := ⟨fun ⟨a, ha⟩ ↦ h2 ⟨s a, ha.symm⟩⟩
      infer_instance
  let e₁ : {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n} ≃
      {q : {p : A × A // p.1 ≤ p.2} // s q.1.1 + s q.1.2 = n} :=
    Equiv.subtypeEquiv ((Sym2.equivMultiset A).symm.trans sym2EquivOrdPair) fun m ↦ by
      have h := multisetSize_equivMultiset_eq_ordPair s ((Sym2.equivMultiset A).symm m)
      rw [Equiv.apply_symm_apply] at h; dsimp; rw [← h]
  let wR : (A × A) ⊕ A → ℕ := Sum.elim (fun q ↦ s q.1 + s q.2) (fun a ↦ 2 * s a)
  have hw : ∀ bp : Bool × {p : A × A // p.1 ≤ p.2},
      bp.2.1.1 |> fun a ↦ s a + s bp.2.1.2 = wR (doubleOrdPairEquiv bp) := by
    rintro ⟨(_ | _), ⟨⟨a, b⟩, _⟩⟩
    · rfl
    · dsimp [doubleOrdPairEquiv]; split_ifs with hab
      · subst hab; dsimp [wR]; omega
      · exact add_comm (s a) (s b)
  let e₂ : (Bool × {q : {p : A × A // p.1 ≤ p.2} // s q.1.1 + s q.1.2 = n}) ≃
      {x : (A × A) ⊕ A // wR x = n} :=
    { toFun := fun ⟨b, ⟨q, hq⟩⟩ ↦ ⟨doubleOrdPairEquiv (b, q), by rw [← hw (b, q)]; exact hq⟩
      invFun := fun ⟨x, hx⟩ ↦
        let bp := doubleOrdPairEquiv.symm x
        (bp.1, ⟨bp.2, by
          have hwx := hw bp; rw [doubleOrdPairEquiv.apply_symm_apply] at hwx; exact hwx.trans hx⟩)
      left_inv := fun ⟨b, ⟨q, _⟩⟩ ↦ by dsimp; simp only [doubleOrdPairEquiv.symm_apply_apply]
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (doubleOrdPairEquiv.apply_symm_apply x) }
  let e₃ : {x : (A × A) ⊕ A // wR x = n} ≃
      {p : A × A // s p.1 + s p.2 = n} ⊕ {a : A // 2 * s a = n} :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | Sum.inl p, hp => Sum.inl ⟨p, hp⟩
        | Sum.inr a, ha => Sum.inr ⟨a, ha⟩
      invFun := fun | Sum.inl ⟨p, hp⟩ => ⟨Sum.inl p, hp⟩ | Sum.inr ⟨a, ha⟩ => ⟨Sum.inr a, ha⟩
      left_inv := by rintro ⟨p | a, h⟩ <;> rfl
      right_inv := by rintro (⟨p, hp⟩ | ⟨a, ha⟩) <;> rfl }
  calc 2 * Nat.card {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n}
      = Nat.card Bool *
          Nat.card {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n} := by simp
    _ = Nat.card (Bool × {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n}) :=
        (Nat.card_prod _ _).symm
    _ = Nat.card ({p : A × A // s p.1 + s p.2 = n} ⊕ {a : A // 2 * s a = n}) :=
        Nat.card_congr (((Equiv.prodCongr (Equiv.refl Bool) e₁).trans e₂).trans e₃)
    _ = Nat.card {p : A × A // s p.1 + s p.2 = n} + Nat.card {a : A // 2 * s a = n} :=
        Nat.card_sum

/-- **Generating series for $2$-element multisets**: for any carrier $(A, s)$ with finite size
fibers (with no positivity restriction on $s$),
$$h_2[A(X)] = \frac{1}{2}\bigl(A(X)^2 + A(X^2)\bigr)$$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem sizeGeneratingSeries_multiset_card_two {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) :
    sizeGeneratingSeries ℚ (fun m : {m : Multiset A // m.card = 2} ↦ multisetSize s m.1) =
      (1 / 2 : ℚ) • (sizeGeneratingSeries ℚ s ^ 2 +
        PowerSeries.expand 2 two_ne_zero (sizeGeneratingSeries ℚ s)) := by
  ext n
  rw [coeff_sizeGeneratingSeries, sq, ← sizeGeneratingSeries_prod ℚ hs hs,
    expand_sizeGeneratingSeries ℚ s 2 two_ne_zero, map_smul, map_add,
    coeff_sizeGeneratingSeries, coeff_sizeGeneratingSeries, smul_eq_mul]
  have hcard : (2 : ℚ) *
      (Nat.card {m : {m : Multiset A // m.card = 2} // multisetSize s m.1 = n} : ℚ) =
      (Nat.card {p : A × A // s p.1 + s p.2 = n} : ℚ) +
        (Nat.card {a : A // 2 * s a = n} : ℚ) := by
    exact_mod_cast two_mul_natCard_multiset_card_two hs n
  linarith

/-- Operator form of `sizeGeneratingSeries_multiset_card_two` via `homogSymmTwo`. -/
theorem sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) :
    sizeGeneratingSeries ℚ (fun m : {m : Multiset A // m.card = 2} ↦ multisetSize s m.1) =
      homogSymmTwo (sizeGeneratingSeries ℚ s) :=
  sizeGeneratingSeries_multiset_card_two hs

/-! ### Euler product, weighted-partition bridge, and exponential formula for all multisets -/

private lemma multisetSize_toMultiset_eq_sum {A : Type*} (s : A → ℕ) (l : A →₀ ℕ) :
    multisetSize s (Finsupp.toMultiset l) = l.sum fun a c ↦ s a * c := by
  refine Finsupp.induction l ?_ ?_
  · simp [Finsupp.toMultiset_zero]
  · intro a c f ha _ ih
    rw [Finsupp.toMultiset_add, multisetSize_add, Finsupp.toMultiset_single,
      Multiset.nsmul_singleton, multisetSize_replicate, ih,
      Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
      Finsupp.sum_single_index (mul_zero _), mul_comm]

private lemma natCard_multisetSize_eq_card_weightedFinsuppAntidiag {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) (n : ℕ) :
    Nat.card {m : Multiset A // multisetSize s m = n} =
      #((hs.finite_le n).toFinset.weightedFinsuppAntidiag (fun a ↦ ⟨s a, hpos a⟩) n) := by
  classical
  let F : Finset A := (hs.finite_le n).toFinset
  let m_wt : A → ℕ+ := fun a ↦ ⟨s a, hpos a⟩
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquiv Multiset.toFinsupp.toEquiv fun m ↦ ?_)
  change multisetSize s m = n ↔ Multiset.toFinsupp m ∈ F.weightedFinsuppAntidiag m_wt n
  rw [Finset.mem_weightedFinsuppAntidiag]
  have hsum_eq : ∀ hsupp : (Multiset.toFinsupp m).support ⊆ F,
      (∑ a ∈ F, (m_wt a : ℕ) * Multiset.toFinsupp m a) = multisetSize s m := fun hsupp ↦ by
    have hfs := (Finsupp.sum_of_support_subset (Multiset.toFinsupp m) hsupp
      (fun a c ↦ s a * c) (fun _ _ ↦ mul_zero _)).symm
    rw [← multisetSize_toMultiset_eq_sum s (Multiset.toFinsupp m),
      Multiset.toFinsupp_toMultiset] at hfs
    exact hfs
  refine ⟨fun hm ↦ ?_, fun ⟨hsupp, hsum⟩ ↦ (hsum_eq hsupp).symm.trans hsum⟩
  have hsupp : (Multiset.toFinsupp m).support ⊆ F := fun a ha ↦ by
    rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at ha
    exact (hs.finite_le n).mem_toFinset.mpr (hm ▸ le_multisetSize_of_mem ha)
  exact ⟨hsupp, (hsum_eq hsupp).trans hm⟩

/-- **Bridge between multisets and sequence-weighted colored partitions**: when
$s : A \to \mathbb{N}$ has finite fibers and positive values, the number of multisets of total size
$n$ equals `weightedPartitionCount (fun k ↦ Nat.card {a : A // s a = k}) n`. -/
theorem multisetSizeCount_eq_weightedPartitionCount {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) (n : ℕ) :
    Nat.card {m : Multiset A // multisetSize s m = n} =
      weightedPartitionCount (fun k ↦ Nat.card {a : A // s a = k}) n := by
  classical
  let α : ℕ → ℕ := fun k ↦ Nat.card {a : A // s a = k}
  let F : Finset A := (hs.finite_le n).toFinset
  let m_wt : A → ℕ+ := fun a ↦ ⟨s a, hpos a⟩
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCard_multisetSize_eq_card_weightedFinsuppAntidiag hs hpos n,
    ← PowerSeries.coeff_prod_expand_mk_one (R := ℤ) F m_wt n,
    ← PowerSeries.coeff_weightedPartitionSeries ℤ α n,
    PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod α le_rfl]
  congr 1
  have hmaps : ∀ a ∈ F, s a - 1 ∈ Finset.range n := fun a ha ↦ by
    have hle : s a ≤ n := (hs.finite_le n).mem_toFinset.mp ha
    have hp := hpos a
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hfilter : {a ∈ F | s a - 1 = k} = (hs (k + 1)).toFinset := by
    ext a
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, F]
    change (s a ≤ n ∧ s a - 1 = k) ↔ s a = k + 1
    have hp := hpos a
    omega
  have hfactor : ∀ a ∈ (hs (k + 1)).toFinset,
      PowerSeries.expand (m_wt a) (m_wt a).ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧) =
        (((PowerSeries.oneSubXPowUnit ℤ (k + 1) k.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    intro a ha
    have hsa : s a = k + 1 := (hs (k + 1)).mem_toFinset.mp ha
    rw [PowerSeries.val_inv_oneSubXPowUnit]
    have hexp : ∀ (p : ℕ) (hp : p ≠ 0), p = k + 1 →
        PowerSeries.expand p hp (PowerSeries.mk 1 : ℤ⟦X⟧) =
          PowerSeries.expand (k + 1) k.succ_ne_zero (PowerSeries.mk 1 : ℤ⟦X⟧) := by
      rintro _ _ rfl; rfl
    exact hexp (s a) (m_wt a).ne_zero hsa
  have hcard : #((hs (k + 1)).toFinset) = α (k + 1) := by
    rw [← Nat.card_eq_finsetCard ((hs (k + 1)).toFinset)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ (hs (k + 1)).mem_toFinset)
  rw [hfilter, Finset.prod_congr rfl hfactor, Finset.prod_const, hcard, Units.val_pow_eq_pow_val]
/-- Series-level bridge: for a positively weighted carrier $(A, s)$ with finite size fibers,
`sizeGeneratingSeries R (multisetSize s)` equals
`PowerSeries.weightedPartitionSeries R (fun k ↦ Nat.card {a : A // s a = k})`. -/
theorem sizeGeneratingSeries_multiset_eq_weightedPartitionSeries (R : Type*) [Semiring R]
    {A : Type*} {s : A → ℕ} (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    sizeGeneratingSeries R (multisetSize s) =
      PowerSeries.weightedPartitionSeries R (fun k ↦ Nat.card {a : A // s a = k}) := by
  ext n; simp [multisetSizeCount_eq_weightedPartitionCount hs hpos n]
/-- **Euler infinite product for multiset generating series (`HasProd` form)** over any
topological commutative ring $R$ in `PowerSeries.WithPiTopology`. -/
theorem hasProd_sizeGeneratingSeries_multiset_of_commRing (R : Type*) [CommRing R]
    [TopologicalSpace R] {A : Type*} {s : A → ℕ} (hs : HasFiniteSizeFibers s)
    (hpos : ∀ a : A, 0 < s a) :
    HasProd
      (fun a : A ↦ (((PowerSeries.oneSubXPowUnit R (s a) (hpos a).ne')⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      (sizeGeneratingSeries R (multisetSize s)) := by
  let m_wt : A → ℕ+ := fun a ↦ ⟨s a, hpos a⟩
  have hm : ∀ n : ℕ, {a : A | (m_wt a : ℕ) ≤ n}.Finite := hs.finite_le
  have hp := PowerSeries.hasProd_expand (R := R) hm
    (f := fun _ : A ↦ (PowerSeries.mk 1 : R⟦X⟧)) (fun _ ↦ by simp)
  have hfun : (fun a : A ↦ PowerSeries.expand (m_wt a) (m_wt a).ne_zero (PowerSeries.mk 1 : R⟦X⟧)) =
      fun a : A ↦ (((PowerSeries.oneSubXPowUnit R (s a) (hpos a).ne')⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
    funext fun a ↦ (PowerSeries.val_inv_oneSubXPowUnit (s a) (hpos a).ne').symm
  have hlim : (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ a ∈ (hm n).toFinset,
      PowerSeries.expand (m_wt a) (m_wt a).ne_zero (PowerSeries.mk 1 : R⟦X⟧))) =
      sizeGeneratingSeries R (multisetSize s) := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod_expand_mk_one,
      coeff_sizeGeneratingSeries, natCard_multisetSize_eq_card_weightedFinsuppAntidiag hs hpos n]
    rfl
  rw [hlim, hfun] at hp; exact hp
/-- **Euler infinite product for multiset generating series over $\mathbb{Q}$ (`HasProd` form)**:
for a positively weighted carrier $(A, s)$ with finite size fibers,
$$\prod_{a \in A} \frac{1}{1 - X^{s(a)}} = \sum_{m \in M(A)} X^{s(m)}.$$ -/
theorem hasProd_sizeGeneratingSeries_multiset {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    HasProd
      (fun a : A ↦ (((PowerSeries.oneSubXPowUnit ℚ (s a) (hpos a).ne')⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧))
      (sizeGeneratingSeries ℚ (multisetSize s)) :=
  hasProd_sizeGeneratingSeries_multiset_of_commRing ℚ hs hpos
/-- **Euler infinite product for multiset generating series over $\mathbb{Q}$ (`tprod` form)**. -/
theorem sizeGeneratingSeries_multiset_eq_tprod {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    sizeGeneratingSeries ℚ (multisetSize s) =
      ∏' a : A, (((PowerSeries.oneSubXPowUnit ℚ (s a) (hpos a).ne')⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) :=
  (hasProd_sizeGeneratingSeries_multiset hs hpos).tprod_eq.symm
/-- **Plethystic exponential formula for the generating series of all multisets**: for any carrier
$(A, s)$ with finite size fibers and strictly positive element sizes,
$$h[A(X)] = \exp\!\left(\sum_{k=1}^\infty \frac{A(X^k)}{k}\right)$$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem sizeGeneratingSeries_multiset_eq_exp_tsum {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    sizeGeneratingSeries ℚ (multisetSize s) =
      (PowerSeries.exp ℚ).subst
        (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero
          (sizeGeneratingSeries ℚ s)) := by
  rw [sizeGeneratingSeries_multiset_eq_weightedPartitionSeries ℚ hs hpos,
    PowerSeries.weightedPartitionSeries_eq_plethysticExp]
  have hmk : (PowerSeries.mk fun m ↦
      if m = 0 then (0 : ℚ) else (Nat.card {a : A // s a = m} : ℚ)) =
      sizeGeneratingSeries ℚ s := by
    ext m
    rw [PowerSeries.coeff_mk, coeff_sizeGeneratingSeries]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [ite_eq_left rfl]
      have : IsEmpty {a : A // s a = 0} := ⟨fun ⟨a, ha⟩ ↦ (hpos a).ne' ha⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
    · rw [ite_eq_right hm]
  rw [hmk, ← homogSymmTotal_eq_plethysticExp
    (constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ hpos), homogSymmTotal_def]
/-- Operator form of `sizeGeneratingSeries_multiset_eq_exp_tsum` via `homogSymmTotal`. -/
theorem sizeGeneratingSeries_multiset_eq_homogSymmTotal {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    sizeGeneratingSeries ℚ (multisetSize s) =
      homogSymmTotal (sizeGeneratingSeries ℚ s) :=
  sizeGeneratingSeries_multiset_eq_exp_tsum hs hpos
/-- Companion form of `sizeGeneratingSeries_multiset_eq_exp_tsum` assuming directly that
`multisetSize s` has finite size fibers on `Multiset A`. -/
theorem sizeGeneratingSeries_multiset_eq_exp_tsum_of_finite_multiset {A : Type*} {s : A → ℕ}
    (hm : HasFiniteSizeFibers (multisetSize s)) :
    sizeGeneratingSeries ℚ (multisetSize s) =
      (PowerSeries.exp ℚ).subst
        (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero
          (sizeGeneratingSeries ℚ s)) := by
  obtain ⟨hs, hpos⟩ := hasFiniteSizeFibers_multisetSize_iff.mp hm
  exact sizeGeneratingSeries_multiset_eq_exp_tsum hs hpos

/-- **Cardinality decomposition of the multiset generating series (`HasSum` form)**: for a
positively weighted carrier $(A, s)$ with finite size fibers,
$$h[A(X)] = \sum_{n=0}^\infty h_n[A(X)]$$
in `PowerSeries.WithPiTopology`. -/
theorem hasSum_sizeGeneratingSeries_multiset_card {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    HasSum
      (fun n : ℕ ↦
        sizeGeneratingSeries ℚ (fun m : {m : Multiset A // m.card = n} ↦ multisetSize s m.1))
      (sizeGeneratingSeries ℚ (multisetSize s)) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [coeff_sizeGeneratingSeries]
  have hzero : ∀ n ∉ Finset.range (d + 1),
      (Nat.card {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d} : ℚ) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have : IsEmpty {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d} :=
      ⟨fun ⟨⟨m, hm_card⟩, hm_size⟩ ↦ by
        dsimp at hm_size
        have hle := card_le_multisetSize hpos m
        omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have hsum_nat :
      (∑ n ∈ Finset.range (d + 1),
          Nat.card {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d}) =
        Nat.card {m : Multiset A // multisetSize s m = d} := by
    let e : {m : Multiset A // multisetSize s m = d} ≃
        Σ n : {n : ℕ // n ∈ Finset.range (d + 1)},
          {m : {m : Multiset A // m.card = n.1} // multisetSize s m.1 = d} :=
      { toFun := fun ⟨m, hm⟩ ↦
          ⟨⟨m.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hm ▸ card_le_multisetSize hpos m))⟩,
            ⟨⟨m, rfl⟩, hm⟩⟩
        invFun := fun ⟨_, ⟨⟨m, _⟩, hm⟩⟩ ↦ ⟨m, hm⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := by
          rintro ⟨⟨n, hn⟩, ⟨⟨m, hm_card⟩, hm_size⟩⟩
          dsimp at hm_card ⊢
          subst hm_card
          rfl }
    let hfin : ∀ n : ℕ, Fintype {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d} :=
      fun n ↦
        @Fintype.ofFinite {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d}
          (hasFiniteSizeFibers_multiset_card hs n d)
    let _ : ∀ n : {n : ℕ // n ∈ Finset.range (d + 1)},
        Fintype {m : {m : Multiset A // m.card = n.1} // multisetSize s m.1 = d} :=
      fun n ↦ hfin n.1
    let _ : Fintype {m : Multiset A // multisetSize s m = d} := Fintype.ofEquiv _ e.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.range (d + 1))
        (fun n ↦ Nat.card {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d})]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact @Nat.card_eq_fintype_card _ (hfin n.1)
  have hsum :
      (∑ n ∈ Finset.range (d + 1),
          (Nat.card {m : {m : Multiset A // m.card = n} // multisetSize s m.1 = d} : ℚ)) =
        (Nat.card {m : Multiset A // multisetSize s m = d} : ℚ) := by
    exact_mod_cast hsum_nat
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- **Cardinality decomposition of the multiset generating series (`tsum` form)**:
$h[A(X)] = \sum_{n=0}^\infty h_n[A(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem tsum_sizeGeneratingSeries_multiset_card {A : Type*} {s : A → ℕ}
    (hs : HasFiniteSizeFibers s) (hpos : ∀ a : A, 0 < s a) :
    (∑' n : ℕ,
        sizeGeneratingSeries ℚ (fun m : {m : Multiset A // m.card = n} ↦ multisetSize s m.1)) =
      sizeGeneratingSeries ℚ (multisetSize s) :=
  (hasSum_sizeGeneratingSeries_multiset_card hs hpos).tsum_eq

/-! ### Exponential derivative recurrence -/

/-- **Formal exponential derivative recurrence**: if $f, g \in \mathbb{Q}\llbracket X \rrbracket$
satisfy $f(0) = 0$ and $g(X) = \exp(f(X))$, then for every $n \in \mathbb{N}$,
$$(n + 1)\, [X^{n+1}] g = \sum_{k=0}^n (k + 1)\, [X^{k+1}] f \cdot [X^{n-k}] g.$$ -/
theorem mul_coeff_succ_eq_sum_of_eq_subst_exp {f g : ℚ⟦X⟧}
    (hf : f.constantCoeff = 0) (hg : g = (PowerSeries.exp ℚ).subst f) (n : ℕ) :
    ((n + 1 : ℚ) * PowerSeries.coeff (n + 1) g) =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℚ) * PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g) := by
  have hsub : HasSubst f := .of_constantCoeff_zero' hf
  have hderiv : d⁄dX g = d⁄dX f * g := by rw [hg, derivative_subst hsub, derivative_exp, mul_comm]
  have hcoeff := congrArg (coeff n) hderiv
  rw [coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (d⁄dX f) * coeff j g)] at hcoeff
  calc ((n + 1 : ℚ) * coeff (n + 1) g)
      = coeff (n + 1) g * ((n : ℚ) + 1) := by ring
    _ = ∑ k ∈ Finset.range (n + 1), coeff k (d⁄dX f) * coeff (n - k) g := hcoeff
    _ = ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℚ) * coeff (k + 1) f * coeff (n - k) g) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [coeff_derivative]; ring
/-! ### Worked dice enumeration examples -/

section DiceExamples
/-- Face value $i + 1 \in \{1, 2, 3, 4, 5, 6\}$ of a standard six-sided die indexed by `Fin 6`. -/
def dieFaceSize : Fin 6 → ℕ := fun i ↦ i.1 + 1
/-- Definitional unfolding of `Papers.arxiv_2305_03157.dieFaceSize`. -/
theorem dieFaceSize_def : dieFaceSize = fun i : Fin 6 ↦ i.1 + 1 := rfl
@[simp, grind =] theorem dieFaceSize_apply (i : Fin 6) : dieFaceSize i = i.1 + 1 := rfl
/-- `dieFaceSize` has finite size fibers. -/
theorem hasFiniteSizeFibers_dieFaceSize : HasFiniteSizeFibers dieFaceSize :=
  hasFiniteSizeFibers_of_finite _
/-- Every face of a standard six-sided die has strictly positive size. -/
theorem dieFaceSize_pos (i : Fin 6) : 0 < dieFaceSize i := Nat.succ_pos i.1
private lemma natCard_dieFaceSize_eq (n : ℕ) :
    Nat.card {i : Fin 6 // dieFaceSize i = n} = if 1 ≤ n ∧ n ≤ 6 then 1 else 0 := by
  by_cases h : 1 ≤ n ∧ n ≤ 6
  · rw [ite_eq_left h]
    have : Unique {i : Fin 6 // dieFaceSize i = n} :=
      { default := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
        uniq := fun ⟨⟨k, hk⟩, hval⟩ ↦ by ext; dsimp at hval ⊢; omega }
    exact Nat.card_unique
  · rw [ite_eq_right h]
    have : IsEmpty {i : Fin 6 // dieFaceSize i = n} :=
      ⟨fun ⟨⟨k, hk⟩, hval⟩ ↦ h ⟨by dsimp at hval; omega, by dsimp at hval; omega⟩⟩
    exact Nat.card_of_isEmpty
/-- The generating series for the face values of a single six-sided die equals
$X + X^2 + X^3 + X^4 + X^5 + X^6$. -/
theorem sizeGeneratingSeries_dieFaceSize :
    sizeGeneratingSeries ℚ dieFaceSize = X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
  ext n; rw [coeff_sizeGeneratingSeries, natCard_dieFaceSize_eq]
  by_cases hn : n ≤ 6
  · simp only [map_add, coeff_X, coeff_X_pow]; interval_cases n <;> norm_num
  · have hnot : ¬ (1 ≤ n ∧ n ≤ 6) := fun h ↦ hn h.2
    rw [ite_eq_right hnot, Nat.cast_zero]
    simp only [map_add, coeff_X, coeff_X_pow, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega,
      ↓reduceIte, add_zero]
/-- The generating series for the sum obtained when rolling two indistinguishable six-sided dice
equals
$X^2 + X^3 + 2 X^4 + 2 X^5 + 3 X^6 + 3 X^7 + 3 X^8 + 2 X^9 + 2 X^{10} + X^{11} + X^{12}$. -/
theorem sizeGeneratingSeries_two_dice :
    sizeGeneratingSeries ℚ
        (fun m : {m : Multiset (Fin 6) // m.card = 2} ↦ multisetSize dieFaceSize m.1) =
      X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 3 * X ^ 8 +
        2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12 := by
  rw [sizeGeneratingSeries_multiset_card_two hasFiniteSizeFibers_dieFaceSize,
    sizeGeneratingSeries_dieFaceSize]
  set P : ℚ⟦X⟧ := X ^ 2 + X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7 + 3 * X ^ 8 +
    2 * X ^ 9 + 2 * X ^ 10 + X ^ 11 + X ^ 12
  have hexp :
      expand 2 two_ne_zero (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 : ℚ⟦X⟧) =
        X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12 := by
    simp only [map_add, map_pow, expand_X]; ring
  have hmul :
      ((X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 : ℚ⟦X⟧) ^ 2 +
          (X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 10 + X ^ 12)) = (2 : ℚ) • P := by
    rw [Algebra.smul_def, map_ofNat]; dsimp only [P]; ring
  rw [hexp, hmul, smul_smul]; norm_num

/-- Exponential generating-function representation for the sum obtained when rolling an arbitrary
multiset of indistinguishable six-sided dice:
$\exp\!\left(\sum_{k=1}^\infty \frac{1}{k}(X^k + X^{2k} + \dots + X^{6k})\right)$. -/
theorem sizeGeneratingSeries_any_dice_eq_exp_tsum :
    sizeGeneratingSeries ℚ (multisetSize dieFaceSize) =
      (PowerSeries.exp ℚ).subst
        (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero
          (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6)) := by
  rw [sizeGeneratingSeries_multiset_eq_exp_tsum hasFiniteSizeFibers_dieFaceSize dieFaceSize_pos,
    sizeGeneratingSeries_dieFaceSize]

/-- The first ten coefficients ($n = 0, \dots, 9$) of the generating series for rolling any number
of indistinguishable six-sided dice equal `[1, 1, 2, 3, 5, 7, 11, 14, 20, 26]`. -/
theorem coeff_sizeGeneratingSeries_any_dice :
    List.ofFn
        (fun i : Fin 10 ↦
          PowerSeries.coeff i.1 (sizeGeneratingSeries ℚ (multisetSize dieFaceSize))) =
      [1, 1, 2, 3, 5, 7, 11, 14, 20, 26] := by
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n (sizeGeneratingSeries ℚ (multisetSize dieFaceSize)) =
        (weightedPartitionCompute (fun k ↦ if k ≤ 6 then 1 else 0) n : ℚ) := fun n ↦ by
    rw [coeff_sizeGeneratingSeries,
      multisetSizeCount_eq_weightedPartitionCount hasFiniteSizeFibers_dieFaceSize dieFaceSize_pos n,
      weightedPartitionCount_congr (β := fun k ↦ if k ≤ 6 then 1 else 0) (fun m hm1 _ ↦ by
        rw [natCard_dieFaceSize_eq]; by_cases hm6 : m ≤ 6 <;> simp [hm1, hm6]),
      ← weightedPartitionCompute_eq]
  simp only [hcoeff]; decide

end DiceExamples

end Papers.arxiv_2305_03157

end
