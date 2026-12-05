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

public import Papers.arxiv_2312_00247.Defs

/-!
# Fuzzy Number Parametric Representation and Numerical Characteristics

Formalization of Section 2 (`LU` parametric representation, $\alpha$-cuts, expected interval,
expected value, width, and ambiguity) of Ecem Acar, Sevilay K\i rc\i\ Serenbay, and Saleem
Yaseen Majeed Al Khalidy, *Note on approximation of truncated Baskakov operators by Fuzzy numbers*
(`arXiv:2312.00247v1`), proved under standard Lean axioms:

- $\alpha$-cut interval representation `IsFuzzyNumber.alphaCut_eq_Icc_fuzzyLowerCut_fuzzyUpperCut`,
  `IsFuzzyNumber.fuzzySupp_eq_Icc`, and `IsFuzzyNumber.fuzzyCore_eq_Icc`.
- Endpoint monotonicity `IsFuzzyNumber.monotoneOn_fuzzyLowerCut`,
  `IsFuzzyNumber.antitoneOn_fuzzyUpperCut`, and ordering
  `IsFuzzyNumber.fuzzyLowerCut_le_fuzzyUpperCut`.
- Interval integrability `IsFuzzyNumber.intervalIntegrable_fuzzyLowerCut` and
  `IsFuzzyNumber.intervalIntegrable_fuzzyUpperCut`, containment
  `IsFuzzyNumber.expectedValue_mem_expectedInterval`, and nonnegativity
  `IsFuzzyNumber.fuzzyWidth_nonneg`, `IsFuzzyNumber.fuzzyAmbiguity_nonneg`,
  `IsFuzzyNumber.fuzzyAmbiguityPow_nonneg`.

## Main declarations
- `Papers.arxiv_2312_00247.IsFuzzyNumber.alphaCut_eq_Icc_fuzzyLowerCut_fuzzyUpperCut`,
  `Papers.arxiv_2312_00247.IsFuzzyNumber.fuzzySupp_eq_Icc`,
  `Papers.arxiv_2312_00247.IsFuzzyNumber.fuzzyCore_eq_Icc`,
  `Papers.arxiv_2312_00247.IsFuzzyNumber.monotoneOn_fuzzyLowerCut`,
  `Papers.arxiv_2312_00247.IsFuzzyNumber.antitoneOn_fuzzyUpperCut`,
  `Papers.arxiv_2312_00247.IsFuzzyNumber.expectedValue_mem_expectedInterval`.

## Source correspondence
- `main.tex`: Section 2 (`main.tex:242-357`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_00247

open Set MeasureTheory
open scoped Interval

section FuzzyNumberParametric

private lemma IsFuzzyNumber.exists_supp_subset_Icc {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    ∃ a b : ℝ, fuzzySupp u ⊆ Set.Icc a b := by
  obtain ⟨r, hr⟩ := hu.compact_support.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨-r, r, fun x hx ↦ ?_⟩
  have hdist : dist x 0 ≤ r := Metric.mem_closedBall.mp (hr hx)
  rw [Real.dist_eq, sub_zero, abs_le] at hdist
  exact hdist

private lemma alphaCut_subset_supp {u : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    FuzzySet.alphaCut u Set.univ α ⊆ fuzzySupp u := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact le_rfl
  · intro x hx
    rw [FuzzySet.alphaCut_of_pos hpos] at hx
    exact FuzzySet.fuzzySupport_subset_alphaCut_zero u Set.univ
      ⟨Set.mem_univ x, hpos.trans_le hx.2⟩

private lemma IsFuzzyNumber.isCompact_alphaCut_univ {u : ℝ → ℝ} (hu : IsFuzzyNumber u) {α : ℝ}
    (hα : 0 ≤ α) : IsCompact (FuzzySet.alphaCut u Set.univ α) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact hu.compact_support
  · refine hu.compact_support.of_isClosed_subset ?_ (alphaCut_subset_supp hα)
    rw [FuzzySet.alphaCut_of_pos hpos]
    exact isClosed_univ.inter (hu.upper_semicontinuous.isClosed_preimage α)

private lemma IsFuzzyNumber.nonempty_alphaCut_univ {u : ℝ → ℝ} (hu : IsFuzzyNumber u) {α : ℝ}
    (hα1 : α ≤ 1) : (FuzzySet.alphaCut u Set.univ α).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hu.normal
  rcases le_or_gt α 0 with hα0 | hpos
  · rw [FuzzySet.alphaCut_of_nonpos hα0]
    exact ⟨x₀, subset_closure ⟨Set.mem_univ x₀, by linarith⟩⟩
  · rw [FuzzySet.alphaCut_of_pos hpos]
    exact ⟨x₀, Set.mem_univ x₀, hx₀ ▸ hα1⟩

private lemma IsFuzzyNumber.convex_alphaCut_univ {u : ℝ → ℝ} (hu : IsFuzzyNumber u) (α : ℝ) :
    Convex ℝ (FuzzySet.alphaCut u Set.univ α) := by
  obtain ⟨a, b, hsupp⟩ := hu.exists_supp_subset_Icc
  have hadm := hu.isAdmissibleFuzzySet_Icc hsupp
  rcases le_or_gt α 0 with hα0 | hpos
  · have hcut_eq : FuzzySet.alphaCut u Set.univ α = FuzzySet.alphaCut u (Set.Icc a b) α := by
      rw [FuzzySet.alphaCut_of_nonpos hα0, FuzzySet.alphaCut_of_nonpos hα0]
      congr 1
      ext x
      simp only [FuzzySet.mem_fuzzySupport, Set.mem_univ, true_and]
      exact iff_and_self.mpr fun hux ↦
        hsupp (FuzzySet.fuzzySupport_subset_alphaCut_zero u Set.univ ⟨Set.mem_univ x, hux⟩)
    rw [hcut_eq]
    exact hadm.convex_alphaCut α
  · have hcut_eq : FuzzySet.alphaCut u Set.univ α = FuzzySet.alphaCut u (Set.Icc a b) α := by
      rw [FuzzySet.alphaCut_of_pos hpos, FuzzySet.alphaCut_of_pos hpos]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      exact iff_and_self.mpr fun hux ↦
        hsupp (FuzzySet.fuzzySupport_subset_alphaCut_zero u Set.univ
          ⟨Set.mem_univ x, hpos.trans_le hux⟩)
    rw [hcut_eq]
    exact hadm.convex_alphaCut α

/-- **Section 2 (`LU` $\alpha$-cut representation, `main.tex:283-286`)**: for a fuzzy number `u`
and `α ∈ [0, 1]`, the $\alpha$-cut `FuzzySet.alphaCut u univ α` equals the closed interval
`Set.Icc (fuzzyLowerCut u α) (fuzzyUpperCut u α)`. -/
theorem IsFuzzyNumber.alphaCut_eq_Icc_fuzzyLowerCut_fuzzyUpperCut {u : ℝ → ℝ}
    (hu : IsFuzzyNumber u) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    FuzzySet.alphaCut u Set.univ α = Set.Icc (fuzzyLowerCut u α) (fuzzyUpperCut u α) := by
  have hcomp := hu.isCompact_alphaCut_univ hα0
  have hne := hu.nonempty_alphaCut_univ hα1
  have hconv := hu.convex_alphaCut_univ α
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  · intro x hx
    have hinf_mem : fuzzyLowerCut u α ∈ FuzzySet.alphaCut u Set.univ α := hcomp.sInf_mem hne
    have hsup_mem : fuzzyUpperCut u α ∈ FuzzySet.alphaCut u Set.univ α := hcomp.sSup_mem hne
    exact hconv.ordConnected.out hinf_mem hsup_mem hx

/-- **Section 2 (`main.tex:256`)**:
`fuzzySupp u = Set.Icc (fuzzyLowerCut u 0) (fuzzyUpperCut u 0)`. -/
theorem IsFuzzyNumber.fuzzySupp_eq_Icc {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    fuzzySupp u = Set.Icc (fuzzyLowerCut u 0) (fuzzyUpperCut u 0) :=
  hu.alphaCut_eq_Icc_fuzzyLowerCut_fuzzyUpperCut le_rfl zero_le_one

/-- **Section 2 (`main.tex:255`)**:
`fuzzyCore u = Set.Icc (fuzzyLowerCut u 1) (fuzzyUpperCut u 1)`. -/
theorem IsFuzzyNumber.fuzzyCore_eq_Icc {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    fuzzyCore u = Set.Icc (fuzzyLowerCut u 1) (fuzzyUpperCut u 1) :=
  hu.alphaCut_eq_Icc_fuzzyLowerCut_fuzzyUpperCut zero_le_one le_rfl

/-- **Section 2 (`main.tex:252`)**: `fuzzyLowerCut u α ≤ fuzzyUpperCut u α` for `α ∈ [0, 1]`. -/
theorem IsFuzzyNumber.fuzzyLowerCut_le_fuzzyUpperCut {u : ℝ → ℝ} (hu : IsFuzzyNumber u) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fuzzyLowerCut u α ≤ fuzzyUpperCut u α := by
  have hcomp := hu.isCompact_alphaCut_univ hα0
  obtain ⟨x, hx⟩ := hu.nonempty_alphaCut_univ hα1
  exact (csInf_le hcomp.bddBelow hx).trans (le_csSup hcomp.bddAbove hx)

private lemma alphaCut_anti {u : ℝ → ℝ} {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) :
    FuzzySet.alphaCut u Set.univ β ⊆ FuzzySet.alphaCut u Set.univ α := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · exact alphaCut_subset_supp hαβ
  · have hβ_pos : 0 < β := hα_pos.trans_le hαβ
    rw [FuzzySet.alphaCut_of_pos hα_pos, FuzzySet.alphaCut_of_pos hβ_pos]
    intro x hx
    exact ⟨Set.mem_univ x, hαβ.trans hx.2⟩

/-- **Section 2 (`main.tex:248`)**: `fuzzyLowerCut u` is nondecreasing on `Set.Icc 0 1`. -/
theorem IsFuzzyNumber.monotoneOn_fuzzyLowerCut {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    MonotoneOn (fuzzyLowerCut u) (Set.Icc 0 1) := by
  intro α hα β hβ hαβ
  exact csInf_le_csInf (hu.isCompact_alphaCut_univ hα.1).bddBelow
    (hu.nonempty_alphaCut_univ hβ.2) (alphaCut_anti hα.1 hαβ)

/-- **Section 2 (`main.tex:250`)**: `fuzzyUpperCut u` is nonincreasing on `Set.Icc 0 1`. -/
theorem IsFuzzyNumber.antitoneOn_fuzzyUpperCut {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    AntitoneOn (fuzzyUpperCut u) (Set.Icc 0 1) := by
  intro α hα β hβ hαβ
  exact csSup_le_csSup (hu.isCompact_alphaCut_univ hα.1).bddAbove
    (hu.nonempty_alphaCut_univ hβ.2) (alphaCut_anti hα.1 hαβ)

/-- Interval integrability of `fuzzyLowerCut u` on `[0, 1]`. -/
theorem IsFuzzyNumber.intervalIntegrable_fuzzyLowerCut {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    IntervalIntegrable (fuzzyLowerCut u) volume 0 1 := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hm : MonotoneOn (fuzzyLowerCut u) (Set.uIcc 0 1) := huIcc ▸ hu.monotoneOn_fuzzyLowerCut
  exact hm.intervalIntegrable

/-- Interval integrability of `fuzzyUpperCut u` on `[0, 1]`. -/
theorem IsFuzzyNumber.intervalIntegrable_fuzzyUpperCut {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    IntervalIntegrable (fuzzyUpperCut u) volume 0 1 := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have ha : AntitoneOn (fuzzyUpperCut u) (Set.uIcc 0 1) := huIcc ▸ hu.antitoneOn_fuzzyUpperCut
  exact ha.intervalIntegrable

/-- **Section 2 (`main.tex:302-311`)**: the expected value `expectedValue u` belongs to the
expected interval `expectedInterval u`. -/
theorem IsFuzzyNumber.expectedValue_mem_expectedInterval {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    expectedValue u ∈ expectedInterval u := by
  have hint_l := hu.intervalIntegrable_fuzzyLowerCut
  have hint_u := hu.intervalIntegrable_fuzzyUpperCut
  have hle : ∫ α in (0 : ℝ)..1, fuzzyLowerCut u α ≤ ∫ α in (0 : ℝ)..1, fuzzyUpperCut u α :=
    intervalIntegral.integral_mono_on zero_le_one hint_l hint_u fun α hα ↦
      hu.fuzzyLowerCut_le_fuzzyUpperCut hα.1 hα.2
  have hadd : ∫ α in (0 : ℝ)..1, (fuzzyLowerCut u α + fuzzyUpperCut u α) =
      (∫ α in (0 : ℝ)..1, fuzzyLowerCut u α) + (∫ α in (0 : ℝ)..1, fuzzyUpperCut u α) :=
    intervalIntegral.integral_add hint_l hint_u
  rw [expectedValue_def, expectedInterval_def, Set.mem_Icc, hadd]
  constructor <;> linarith

/-- **Section 2 (`main.tex:318`)**: `0 ≤ fuzzyWidth u` for any fuzzy number `u`. -/
theorem IsFuzzyNumber.fuzzyWidth_nonneg {u : ℝ → ℝ} (hu : IsFuzzyNumber u) :
    0 ≤ fuzzyWidth u := by
  rw [fuzzyWidth_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun α hα ↦ ?_
  exact sub_nonneg.mpr (hu.fuzzyLowerCut_le_fuzzyUpperCut hα.1 hα.2)

/-- **Section 2 (`main.tex:335`)**: `0 ≤ fuzzyAmbiguity s u` for any nonnegative reduction
function `s` on `[0, 1]`. -/
theorem IsFuzzyNumber.fuzzyAmbiguity_nonneg {u : ℝ → ℝ} (hu : IsFuzzyNumber u) {s : ℝ → ℝ}
    (hs : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s α) :
    0 ≤ fuzzyAmbiguity s u := by
  rw [fuzzyAmbiguity_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun α hα ↦ ?_
  exact mul_nonneg (hs α hα) (sub_nonneg.mpr (hu.fuzzyLowerCut_le_fuzzyUpperCut hα.1 hα.2))

/-- **Section 2 (`main.tex:355`)**: `0 ≤ fuzzyAmbiguityPow r u` for any `r : ℕ`. -/
theorem IsFuzzyNumber.fuzzyAmbiguityPow_nonneg {u : ℝ → ℝ} (hu : IsFuzzyNumber u) (r : ℕ) :
    0 ≤ fuzzyAmbiguityPow r u :=
  hu.fuzzyAmbiguity_nonneg fun _ hα ↦ pow_nonneg hα.1 r

end FuzzyNumberParametric

end Papers.arxiv_2312_00247
