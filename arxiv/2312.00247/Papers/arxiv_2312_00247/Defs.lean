module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ecem Acar, Sevilay Kirci Serenbay, Saleem
   Yaseen Majeed Al Khalidy, "Note on approximation of truncated Baskakov operators by Fuzzy
   numbers", arXiv:2312.00247 (v1), https://arxiv.org/abs/2312.00247v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Logic.ManyValued.FuzzyNumber
public import PaperLib.Logic.ManyValued.FuzzySet

/-!
# Truncated Max-Product Baskakov Operators and Fuzzy Number Definitions

Core definitions from Sections 1–3 of Ecem Acar, Sevilay K\i rc\i\ Serenbay, and Saleem Yaseen
Majeed Al Khalidy, *Note on approximation of truncated Baskakov operators by Fuzzy numbers*
(`arXiv:2312.00247v1`):

- Linear and max-product truncated Baskakov basis weights `baskakovWeight` and operators
  `linearBaskakov`, `truncatedBaskakov`, `truncatedBaskakovMaxProd`, and
  `extendedTruncatedBaskakovMaxProd` on compact intervals `[a, b]`.
- Fuzzy numbers on `ℝ` (`IsFuzzyNumber`), their topological support `fuzzySupp`, core `fuzzyCore`,
  $\alpha$-cut endpoint functions `fuzzyLowerCut` and `fuzzyUpperCut`, expected interval
  `expectedInterval`, expected value `expectedValue`, width `fuzzyWidth`, and reduction-weighted
  value and ambiguity `fuzzyValue`, `fuzzyAmbiguity`, `fuzzyValuePow`, `fuzzyAmbiguityPow`.

## Main declarations
- `Papers.arxiv_2312_00247.baskakovWeight`,
  `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd`,
  `Papers.arxiv_2312_00247.extendedTruncatedBaskakovMaxProd`.
- `Papers.arxiv_2312_00247.IsFuzzyNumber`, `Papers.arxiv_2312_00247.fuzzySupp`,
  `Papers.arxiv_2312_00247.fuzzyCore`, `Papers.arxiv_2312_00247.fuzzyLowerCut`,
  `Papers.arxiv_2312_00247.fuzzyUpperCut`, `Papers.arxiv_2312_00247.expectedInterval`,
  `Papers.arxiv_2312_00247.expectedValue`, `Papers.arxiv_2312_00247.fuzzyWidth`,
  `Papers.arxiv_2312_00247.fuzzyValue`, `Papers.arxiv_2312_00247.fuzzyAmbiguity`.

## Source correspondence
- `main.tex`: Section 1 (`V_n`, `U_n`, `U_n^{(M)}`),
  Section 2 (Definition 1, $\alpha$-cut representation, `EI`, `EV`, `wid`, `Val_s`, `Amb_s`,
  `Val_r`, `Amb_r`), Section 3 (`\label{f7}`, `\widetilde{U}_n^{(M)}`).

## Formalization Notes
None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2312_00247

open Set Finset
open scoped Interval

section BaskakovOperators

/-- The Baskakov basis weight
`b_{n,k}(x) = Nat.choose (n + k - 1) k * ((x - a) / (b - a)) ^ k *
((b - 2 * a + x) / (b - a)) ^ (-(n + k))` on `[a, b]`. -/
noncomputable def baskakovWeight (a b : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose (n + k - 1) k : ℝ) * ((x - a) / (b - a)) ^ k *
    (((b - 2 * a + x) / (b - a)) ^ (n + k))⁻¹

/-- Definitional equation for `baskakovWeight`. -/
lemma baskakovWeight_def (a b : ℝ) (n k : ℕ) (x : ℝ) :
    baskakovWeight a b n k x = (Nat.choose (n + k - 1) k : ℝ) * ((x - a) / (b - a)) ^ k *
      (((b - 2 * a + x) / (b - a)) ^ (n + k))⁻¹ := rfl

/-- The linear Baskakov operator `V_n(f)(x)` on `[0, ∞)`. -/
noncomputable def linearBaskakov (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 + x)⁻¹ ^ n * ∑' k : ℕ, (Nat.choose (n + k - 1) k : ℝ) * x ^ k * (1 + x)⁻¹ ^ k *
    f ((k : ℝ) / n)

/-- Definitional equation for `linearBaskakov`. -/
lemma linearBaskakov_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    linearBaskakov f n x = (1 + x)⁻¹ ^ n * ∑' k : ℕ, (Nat.choose (n + k - 1) k : ℝ) * x ^ k *
      (1 + x)⁻¹ ^ k * f ((k : ℝ) / n) := rfl

/-- The linear truncated Baskakov operator `U_n(f)(x)` on `[0, 1]`. -/
noncomputable def truncatedBaskakov (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 + x)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + k - 1) k : ℝ) * x ^ k *
    (1 + x)⁻¹ ^ k * f ((k : ℝ) / n)

/-- Definitional equation for `truncatedBaskakov`. -/
lemma truncatedBaskakov_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    truncatedBaskakov f n x = (1 + x)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (n + k - 1) k : ℝ) * x ^ k * (1 + x)⁻¹ ^ k * f ((k : ℝ) / n) := rfl

/-- The truncated Baskakov operator of max-product kind `U_n^{(M)}(f; [a, b])(x)` on `[a, b]`. -/
noncomputable def truncatedBaskakovMaxProd (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
      baskakovWeight a b n k x * f (a + (b - a) * ((k : ℝ) / n))) /
    ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
      baskakovWeight a b n k x)

/-- Definitional equation for `truncatedBaskakovMaxProd`. -/
lemma truncatedBaskakovMaxProd_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) :
    truncatedBaskakovMaxProd f a b n x =
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
          baskakovWeight a b n k x * f (a + (b - a) * ((k : ℝ) / n))) /
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
          baskakovWeight a b n k x) := rfl

/-- The zero-extended truncated Baskakov operator of max-product kind
`\widetilde{U}_n^{(M)}(u; [a, b])(x)` on `ℝ`, vanishing outside `Set.Icc a b`. -/
noncomputable def extendedTruncatedBaskakovMaxProd (u : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  by classical exact if x ∈ Set.Icc a b then truncatedBaskakovMaxProd u a b n x else 0

/-- Evaluation of `extendedTruncatedBaskakovMaxProd` for `x ∈ Set.Icc a b`. -/
lemma extendedTruncatedBaskakovMaxProd_of_mem {u : ℝ → ℝ} {a b : ℝ} (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    extendedTruncatedBaskakovMaxProd u a b n x = truncatedBaskakovMaxProd u a b n x := by
  simp [extendedTruncatedBaskakovMaxProd, hx]

/-- Evaluation of `extendedTruncatedBaskakovMaxProd` for `x ∉ Set.Icc a b`. -/
lemma extendedTruncatedBaskakovMaxProd_of_not_mem {u : ℝ → ℝ} {a b : ℝ} (n : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc a b) :
    extendedTruncatedBaskakovMaxProd u a b n x = 0 := by
  simp [extendedTruncatedBaskakovMaxProd, hx]

end BaskakovOperators

section FuzzyNumbers

/-- A real membership function `μ : ℝ → ℝ` is a fuzzy number (Definition 1) if it is
unit-interval-valued on `ℝ`, normal (`∃ x₀, μ x₀ = 1`), fuzzy convex (`IsConvexFuzzySet μ univ`),
upper semicontinuous on `ℝ`, and has compact support `alphaCut μ univ 0`. -/
structure IsFuzzyNumber (μ : ℝ → ℝ) : Prop extends FuzzySet.IsUnitIntervalValued μ Set.univ where
  /-- Normality: there exists `x₀ : ℝ` with `μ x₀ = 1`. -/
  normal : ∃ x₀ : ℝ, μ x₀ = 1
  /-- Fuzzy convexity: `min (μ x) (μ y) ≤ μ (t * x + (1 - t) * y)` for `t ∈ [0, 1]`. -/
  fuzzy_convex : FuzzySet.IsConvexFuzzySet μ Set.univ
  /-- Upper semicontinuity of the membership function `μ` on `ℝ`. -/
  upper_semicontinuous : UpperSemicontinuous μ
  /-- Compactness of the topological support `closure {x | 0 < μ x}`. -/
  compact_support : IsCompact (FuzzySet.alphaCut μ Set.univ 0)

/-- The topological support `supp(u) = cl {x ∈ ℝ | 0 < u x}` of a fuzzy number `u`. -/
noncomputable def fuzzySupp (u : ℝ → ℝ) : Set ℝ :=
  FuzzySet.alphaCut u Set.univ 0

/-- Definitional equation for `fuzzySupp`. -/
lemma fuzzySupp_def (u : ℝ → ℝ) : fuzzySupp u = FuzzySet.alphaCut u Set.univ 0 := rfl

/-- The core `core(u) = {x ∈ ℝ | 1 ≤ u x}` of a fuzzy number `u`. -/
noncomputable def fuzzyCore (u : ℝ → ℝ) : Set ℝ :=
  FuzzySet.alphaCut u Set.univ 1

/-- Definitional equation for `fuzzyCore`. -/
lemma fuzzyCore_def (u : ℝ → ℝ) : fuzzyCore u = FuzzySet.alphaCut u Set.univ 1 := rfl

/-- Membership characterization for `fuzzyCore u`. -/
@[simp, grind =] lemma mem_fuzzyCore {u : ℝ → ℝ} {x : ℝ} : x ∈ fuzzyCore u ↔ 1 ≤ u x := by
  simp [fuzzyCore_def, FuzzySet.mem_alphaCut_of_pos one_pos]

/-- Every fuzzy number `u` with support contained in `Set.Icc a b` is an admissible fuzzy set on
`Set.Icc a b` in the sense of `FuzzySet.IsAdmissibleFuzzySet`. -/
theorem IsFuzzyNumber.isAdmissibleFuzzySet_Icc {u : ℝ → ℝ} (hu : IsFuzzyNumber u) {a b : ℝ}
    (hsupp : fuzzySupp u ⊆ Set.Icc a b) :
    FuzzySet.IsAdmissibleFuzzySet u (Set.Icc a b) where
  mem_Icc _ _ := hu.mem_Icc (Set.mem_univ _)
  domain_nonempty := by
    obtain ⟨x₀, hx₀⟩ := hu.normal
    have hx₀_supp : x₀ ∈ fuzzySupp u :=
      FuzzySet.fuzzySupport_subset_alphaCut_zero u Set.univ ⟨Set.mem_univ x₀, by linarith⟩
    exact ⟨x₀, hsupp hx₀_supp⟩
  domain_isClosed := isClosed_Icc
  domain_isCompact := isCompact_Icc
  domain_convex := convex_Icc a b
  isClosed_superlevel r _ := isClosed_Icc.inter (hu.upper_semicontinuous.isClosed_preimage r)
  convex_fuzzy x _ y _ t ht0 ht1 := hu.fuzzy_convex (Set.mem_univ x) (Set.mem_univ y) ht0 ht1
  exists_eq_one := by
    obtain ⟨x₀, hx₀⟩ := hu.normal
    have hx₀_supp : x₀ ∈ fuzzySupp u :=
      FuzzySet.fuzzySupport_subset_alphaCut_zero u Set.univ ⟨Set.mem_univ x₀, by linarith⟩
    exact ⟨x₀, hsupp hx₀_supp, hx₀⟩

/-- Lower endpoint `u⁻(α) = sInf (alphaCut u univ α)` of the `α`-cut of `u`. -/
noncomputable def fuzzyLowerCut (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf (FuzzySet.alphaCut u Set.univ α)

/-- Upper endpoint `u⁺(α) = sSup (alphaCut u univ α)` of the `α`-cut of `u`. -/
noncomputable def fuzzyUpperCut (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  sSup (FuzzySet.alphaCut u Set.univ α)

/-- Expected interval `EI(u) = [∫₀¹ u⁻(α) dα, ∫₀¹ u⁺(α) dα]` of a fuzzy number `u`. -/
noncomputable def expectedInterval (u : ℝ → ℝ) : Set ℝ :=
  Set.Icc (∫ α in (0 : ℝ)..1, fuzzyLowerCut u α) (∫ α in (0 : ℝ)..1, fuzzyUpperCut u α)

/-- Definitional equation for `expectedInterval`. -/
lemma expectedInterval_def (u : ℝ → ℝ) :
    expectedInterval u =
      Set.Icc (∫ α in (0 : ℝ)..1, fuzzyLowerCut u α) (∫ α in (0 : ℝ)..1, fuzzyUpperCut u α) := rfl

/-- Expected value `EV(u) = (1 / 2) * ∫₀¹ (u⁻(α) + u⁺(α)) dα` of a fuzzy number `u`. -/
noncomputable def expectedValue (u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, (fuzzyLowerCut u α + fuzzyUpperCut u α)

/-- Definitional equation for `expectedValue`. -/
lemma expectedValue_def (u : ℝ → ℝ) :
    expectedValue u =
      (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, (fuzzyLowerCut u α + fuzzyUpperCut u α) := rfl

/-- Width `wid(u) = ∫₀¹ (u⁺(α) - u⁻(α)) dα` of a fuzzy number `u`. -/
noncomputable def fuzzyWidth (u : ℝ → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, (fuzzyUpperCut u α - fuzzyLowerCut u α)

/-- Definitional equation for `fuzzyWidth`. -/
lemma fuzzyWidth_def (u : ℝ → ℝ) :
    fuzzyWidth u = ∫ α in (0 : ℝ)..1, (fuzzyUpperCut u α - fuzzyLowerCut u α) := rfl

/-- Value `Val_s(u) = ∫₀¹ s(α) * (u⁻(α) + u⁺(α)) dα` with respect to a reduction function `s`. -/
noncomputable def fuzzyValue (s : ℝ → ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, s α * (fuzzyLowerCut u α + fuzzyUpperCut u α)

/-- Definitional equation for `fuzzyValue`. -/
lemma fuzzyValue_def (s : ℝ → ℝ) (u : ℝ → ℝ) :
    fuzzyValue s u = ∫ α in (0 : ℝ)..1, s α * (fuzzyLowerCut u α + fuzzyUpperCut u α) := rfl

/-- Ambiguity `Amb_s(u) = ∫₀¹ s(α) * (u⁺(α) - u⁻(α)) dα` for a reduction function `s`. -/
noncomputable def fuzzyAmbiguity (s : ℝ → ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, s α * (fuzzyUpperCut u α - fuzzyLowerCut u α)

/-- Definitional equation for `fuzzyAmbiguity`. -/
lemma fuzzyAmbiguity_def (s : ℝ → ℝ) (u : ℝ → ℝ) :
    fuzzyAmbiguity s u = ∫ α in (0 : ℝ)..1, s α * (fuzzyUpperCut u α - fuzzyLowerCut u α) := rfl

/-- Power-weighted value `Val_r(u) = Val_{α ↦ α ^ r}(u)` for `r : ℕ`. -/
noncomputable def fuzzyValuePow (r : ℕ) (u : ℝ → ℝ) : ℝ :=
  fuzzyValue (fun α ↦ α ^ r) u

/-- Definitional equation for `fuzzyValuePow`. -/
lemma fuzzyValuePow_def (r : ℕ) (u : ℝ → ℝ) :
    fuzzyValuePow r u = fuzzyValue (fun α ↦ α ^ r) u := rfl

/-- Power-weighted ambiguity `Amb_r(u) = Amb_{α ↦ α ^ r}(u)` for `r : ℕ`. -/
noncomputable def fuzzyAmbiguityPow (r : ℕ) (u : ℝ → ℝ) : ℝ :=
  fuzzyAmbiguity (fun α ↦ α ^ r) u

/-- Definitional equation for `fuzzyAmbiguityPow`. -/
lemma fuzzyAmbiguityPow_def (r : ℕ) (u : ℝ → ℝ) :
    fuzzyAmbiguityPow r u = fuzzyAmbiguity (fun α ↦ α ^ r) u := rfl

end FuzzyNumbers

end Papers.arxiv_2312_00247
