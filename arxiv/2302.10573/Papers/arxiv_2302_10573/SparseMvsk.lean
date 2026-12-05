module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2302_10573.ConvexRegions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sparse MVSK Domains, Support Decomposition, and Sparse Convexity

Formalization of sparse MVSK (`\label{SMVSK}`, `MVSK.tex:442-468`) and Section 3.2
(`\label{sub_sec_spar_scal}`, `MVSK.tex:666-732`) as well as cardinality-constrained
decomposition (`\label{def_U_prob}`, `MVSK.tex:819-830`) of Andries Steenkamp, *Convex
scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1`.

## Main declarations

- **Sparse domains & correlation (`MVSK.tex:442-468,717-719`)**: `sparseSet`, `sparseSimplexSet`,
  `sparseCubeSet`, `portfolioSupport`, `prod_eq_zero_iff_not_subset_support`, `cardEqSets`,
  `cardGtSets`, `mem_sparseSet_cardEqSets_iff`, `mem_sparseSet_cardGtSets_iff`,
  `corrThresholdSets`, `mem_sparseSet_corrThresholdSets_iff`,
  `sparsePareto_not_densePareto_counterexample`, `sparseSimplexSet_not_convex_witness`.
- **Maximal `C`-free decomposition (Lemma 10)**:
  `liftSub`, `restrictSub`, `subSimplex`, `subCube`, `scalarizedMvskSub`, `IsCFreeMaximal`,
  `exists_isCFreeMaximal_superset`, `sInf_sparseSimplexSet_eq_sInf_subSimplex`,
  `exists_isMinOn_sparseSimplexSet_iff`, `isCFreeMaximal_cardGtSets_iff`,
  `setOf_isCFreeMaximal_cardGtSets`, `ncard_isCFreeMaximal_cardGtSets`,
  `isCFreeMaximal_cardEqSets_succ_iff`, `ncard_isCFreeMaximal_cardEqSets_succ`,
  `sInf_sparseSimplexSet_cardLe_eq`, `sInf_sparseCubeSet_eq_sInf_subCube`.
- **Sparse convexity & monotonicity (`MVSK.tex:714-730`)**:
  `convexOn_subSimplex_of_posCoefCond_sub`, `convexOn_subSimplex_of_posCoefCond`,
  `subSimplex_bounds_subset_simplex_bounds`, `inner_liftSub_mem_Icc_subSimplex`,
  `posCoefCond_mono_Icc`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_10573

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Sparse MVSK Domains, Support, Cardinality, and Correlation -/

section SparseDomains

/-- Sparse domain `{w ∈ S | ∀ C ∈ Cset, ∏ i ∈ C, w i = 0}` (`\label{SMVSK}`, `MVSK.tex:449`). -/
@[expose] def sparseSet {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (Cset : Set (Finset (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ S | ∀ C ∈ Cset, ∏ i ∈ C, w i = 0}

/-- Definitional equality for `sparseSet`. -/
theorem sparseSet_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (Cset : Set (Finset (Fin n))) :
    sparseSet S Cset = {w ∈ S | ∀ C ∈ Cset, ∏ i ∈ C, w i = 0} := rfl

/-- Membership characterization for `sparseSet`. -/
@[simp]
theorem mem_sparseSet_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {Cset : Set (Finset (Fin n))} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ sparseSet S Cset ↔ w ∈ S ∧ ∀ C ∈ Cset, ∏ i ∈ C, w i = 0 := Iff.rfl

/-- Sparse portfolio simplex `Δ^n_C` (`\label{def_spar_delta}`, `MVSK.tex:717`). -/
@[expose] def sparseSimplexSet (n : ℕ) (Cset : Set (Finset (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  sparseSet (portfolioSimplex n) Cset

/-- Definitional equality for `sparseSimplexSet`. -/
theorem sparseSimplexSet_def (n : ℕ) (Cset : Set (Finset (Fin n))) :
    sparseSimplexSet n Cset = sparseSet (portfolioSimplex n) Cset := rfl

/-- Membership characterization for `sparseSimplexSet`. -/
@[simp]
theorem mem_sparseSimplexSet_iff {n : ℕ} {Cset : Set (Finset (Fin n))}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ sparseSimplexSet n Cset ↔
      w ∈ portfolioSimplex n ∧ ∀ C ∈ Cset, ∏ i ∈ C, w i = 0 := Iff.rfl

/-- Inclusion of `sparseSimplexSet n Cset` in `portfolioSimplex n`. -/
theorem sparseSimplexSet_subset_portfolioSimplex (n : ℕ) (Cset : Set (Finset (Fin n))) :
    sparseSimplexSet n Cset ⊆ portfolioSimplex n := fun _ hw ↦ hw.1

/-- Sparse portfolio cube `[-1, 1]^n_C` (`MVSK.tex:972`). -/
@[expose] def sparseCubeSet (n : ℕ) (Cset : Set (Finset (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  sparseSet (portfolioCube n) Cset

/-- Definitional equality for `sparseCubeSet`. -/
theorem sparseCubeSet_def (n : ℕ) (Cset : Set (Finset (Fin n))) :
    sparseCubeSet n Cset = sparseSet (portfolioCube n) Cset := rfl

/-- Membership characterization for `sparseCubeSet`. -/
@[simp]
theorem mem_sparseCubeSet_iff {n : ℕ} {Cset : Set (Finset (Fin n))}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ sparseCubeSet n Cset ↔
      w ∈ portfolioCube n ∧ ∀ C ∈ Cset, ∏ i ∈ C, w i = 0 := Iff.rfl

/-- Inclusion of `sparseCubeSet n Cset` in `portfolioCube n`. -/
theorem sparseCubeSet_subset_portfolioCube (n : ℕ) (Cset : Set (Finset (Fin n))) :
    sparseCubeSet n Cset ⊆ portfolioCube n := fun _ hw ↦ hw.1

private lemma isClosed_zeroProdSets {n : ℕ} (Cset : Set (Finset (Fin n))) :
    IsClosed {w : EuclideanSpace ℝ (Fin n) | ∀ C ∈ Cset, ∏ i ∈ C, w i = 0} := by
  have heq : {w : EuclideanSpace ℝ (Fin n) | ∀ C ∈ Cset, ∏ i ∈ C, w i = 0} =
      ⋂ C ∈ Cset, (fun w : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ C, w i) ⁻¹' {(0 : ℝ)} := by
    ext w; simp
  rw [heq]
  refine isClosed_biInter fun C _ ↦ isClosed_singleton.preimage ?_
  simp_rw [Finset.prod_eq_multiset_prod]
  exact continuous_multiset_prod C.1 fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Compactness of `sparseSimplexSet n Cset`. -/
theorem isCompact_sparseSimplexSet (n : ℕ) (Cset : Set (Finset (Fin n))) :
    IsCompact (sparseSimplexSet n Cset) :=
  (isCompact_portfolioSimplex n).inter_right (isClosed_zeroProdSets Cset)

/-- Compactness of `sparseCubeSet n Cset`. -/
theorem isCompact_sparseCubeSet (n : ℕ) (Cset : Set (Finset (Fin n))) :
    IsCompact (sparseCubeSet n Cset) :=
  (isCompact_portfolioCube n).inter_right (isClosed_zeroProdSets Cset)

/-- Portfolio support `supp(w) = {i : Fin n | w i ≠ 0}` (`MVSK.tex:459`). -/
@[expose] noncomputable def portfolioSupport {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ w i ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional equality for `portfolioSupport`. -/
theorem portfolioSupport_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    portfolioSupport w =
      @Finset.filter (Fin n) (fun i ↦ w i ≠ 0) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `portfolioSupport`. -/
@[simp]
theorem mem_portfolioSupport_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ portfolioSupport w ↔ w i ≠ 0 := by
  simp [portfolioSupport]

/-- `∏ i ∈ C, w i = 0` iff `¬ C ⊆ portfolioSupport w`. -/
theorem prod_eq_zero_iff_not_subset_support {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n)) : (∏ i ∈ C, w i = 0) ↔ ¬ C ⊆ portfolioSupport w := by
  rw [Finset.prod_eq_zero_iff, Finset.not_subset]
  simp [mem_portfolioSupport_iff]

/-- Collection `{C : Finset (Fin n) | C.card = k}` (`MVSK.tex:457`). -/
@[expose] def cardEqSets (n k : ℕ) : Set (Finset (Fin n)) := {C | C.card = k}

/-- Definitional equality for `cardEqSets`. -/
theorem cardEqSets_def (n k : ℕ) : cardEqSets n k = {C : Finset (Fin n) | C.card = k} := rfl

/-- Membership characterization for `cardEqSets`. -/
@[simp]
theorem mem_cardEqSets_iff {n k : ℕ} {C : Finset (Fin n)} :
    C ∈ cardEqSets n k ↔ C.card = k := Iff.rfl

/-- Collection `{C : Finset (Fin n) | k < C.card}` (`MVSK.tex:819`). -/
@[expose] def cardGtSets (n k : ℕ) : Set (Finset (Fin n)) := {C | k < C.card}

/-- Definitional equality for `cardGtSets`. -/
theorem cardGtSets_def (n k : ℕ) : cardGtSets n k = {C : Finset (Fin n) | k < C.card} := rfl

/-- Membership characterization for `cardGtSets`. -/
@[simp]
theorem mem_cardGtSets_iff {n k : ℕ} {C : Finset (Fin n)} :
    C ∈ cardGtSets n k ↔ k < C.card := Iff.rfl

/-- For `1 ≤ k`, `w ∈ sparseSet S (cardEqSets n k) ↔ w ∈ S ∧ |supp(w)| ≤ k - 1`
(`MVSK.tex:457-459`). -/
theorem mem_sparseSet_cardEqSets_iff {n k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ sparseSet S (cardEqSets n k) ↔ w ∈ S ∧ (portfolioSupport w).card ≤ k - 1 := by
  simp only [mem_sparseSet_iff, mem_cardEqSets_iff, prod_eq_zero_iff_not_subset_support]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h C hC hsub ↦ ?_⟩
  · by_contra hgt
    obtain ⟨C, hC_sub, hC_card⟩ :=
      Finset.exists_subset_card_eq (by omega : k ≤ (portfolioSupport w).card)
    exact h C hC_card hC_sub
  · have := Finset.card_le_card hsub; omega

/-- For any `k : ℕ`, `w ∈ sparseSet S (cardGtSets n k) ↔ w ∈ S ∧ |supp(w)| ≤ k`
(`MVSK.tex:819`). -/
theorem mem_sparseSet_cardGtSets_iff {n k : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ sparseSet S (cardGtSets n k) ↔ w ∈ S ∧ (portfolioSupport w).card ≤ k := by
  simp only [mem_sparseSet_iff, mem_cardGtSets_iff, prod_eq_zero_iff_not_subset_support]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h C hC hsub ↦ ?_⟩
  · by_contra hgt; exact h (portfolioSupport w) (by omega) Finset.Subset.rfl
  · have := Finset.card_le_card hsub; omega

/-- High-correlation asset pairs `{{i, j} | i ≠ j, γ ≤ |corr(R_i, R_j)|}` (`MVSK.tex:463`). -/
@[expose] def corrThresholdSets {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (γ : ℝ) : Set (Finset (Fin n)) :=
  {C | ∃ i j : Fin n, i ≠ j ∧ C = {i, j} ∧
    γ ≤ |ProbabilityTheory.pearsonCorr (fun ω ↦ R ω i) (fun ω ↦ R ω j) μ|}

/-- Definitional equality for `corrThresholdSets`. -/
theorem corrThresholdSets_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (γ : ℝ) :
    corrThresholdSets R μ γ = {C | ∃ i j : Fin n, i ≠ j ∧ C = {i, j} ∧
      γ ≤ |ProbabilityTheory.pearsonCorr (fun ω ↦ R ω i) (fun ω ↦ R ω j) μ|} := rfl

/-- Pairwise vanishing characterization for `sparseSet S (corrThresholdSets R μ γ)`. -/
theorem mem_sparseSet_corrThresholdSets_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {γ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ sparseSet S (corrThresholdSets R μ γ) ↔
      w ∈ S ∧ ∀ i j : Fin n, i ≠ j →
        γ ≤ |ProbabilityTheory.pearsonCorr (fun ω ↦ R ω i) (fun ω ↦ R ω j) μ| →
        w i = 0 ∨ w j = 0 := by
  simp only [mem_sparseSet_iff, corrThresholdSets, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij hγ ↦ ?_, fun h C ⟨i, j, hij, hC, hγ⟩ ↦ ?_⟩
  · simpa [Finset.prod_pair hij, mul_eq_zero] using h {i, j} ⟨i, j, hij, rfl, hγ⟩
  · rw [hC, Finset.prod_pair hij, mul_eq_zero]; exact h i j hij hγ

/-- **Sparse vs. dense Pareto counterexample (`MVSK.tex:467`)**: `(1, 0)` is Pareto optimal on
`sparseSimplexSet 2 {{1}}` yet dominated by `(0, 1)` on `portfolioSimplex 2`. -/
theorem sparsePareto_not_densePareto_counterexample :
    let μ : Measure Bool := fairBoolMeasure
    let R : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ WithLp.toLp 2 ![rademacherBool b, 0]
    let M : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let Cset : Set (Finset (Fin 2)) := {({1} : Finset (Fin 2))}
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    v ∈ sparseSimplexSet 2 Cset ∧
      MvskParetoOptimal (sparseSimplexSet 2 Cset) M R μ v ∧
      ¬ MvskParetoOptimal (portfolioSimplex 2) M R μ v := by
  intro μ R M Cset v
  have hv_simp : v ∈ portfolioSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [v], by simp [v, Fin.sum_univ_two]⟩
  have hv_sp : v ∈ sparseSimplexSet 2 Cset := ⟨hv_simp, fun C hC ↦ by
    rcases Set.mem_singleton_iff.mp hC with rfl; simp [v]⟩
  refine ⟨hv_sp, ⟨hv_sp, fun w hw hlt ↦ ?_⟩, fun hpar ↦ ?_⟩
  · have hw1 : w 1 = 0 := by simpa using hw.2 {1} rfl
    have hw0 : w 0 = 1 := by
      have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.1.2
      linarith
    exact hlt.ne (congrArg (mvskMinObj M R μ) (by ext i; fin_cases i <;> simp [v, hw0, hw1]))
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁ : e₁ ∈ portfolioSimplex 2 :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [e₁], by simp [e₁, Fin.sum_univ_two]⟩
    have hin_v : ∀ b, ⟪R b, v⟫ = rademacherBool b := fun b ↦ by
      simp [PiLp.inner_apply, Fin.sum_univ_two, R, v]
    have hin_e₁ : ∀ b, ⟪R b, e₁⟫ = 0 := fun b ↦ by
      simp [PiLp.inner_apply, Fin.sum_univ_two, R, e₁]
    have hmean_v : meanObj M v = 1 := by
      rw [meanObj_eq_sum, Fin.sum_univ_two]; norm_num [M, v]
    have hmean_e₁ : meanObj M e₁ = 2 := by
      rw [meanObj_eq_sum, Fin.sum_univ_two]; norm_num [M, e₁]
    have hmom_v2 : momentObj R μ 2 v = 1 := by
      rw [momentObj_eq_integral]; simp_rw [hin_v]
      rw [integral_fairBoolMeasure, rademacherBool_false, rademacherBool_true]; norm_num
    have hmom_v3 : momentObj R μ 3 v = 0 := by
      rw [momentObj_eq_integral]; simp_rw [hin_v]
      rw [integral_fairBoolMeasure, rademacherBool_false, rademacherBool_true]; norm_num
    have hmom_v4 : momentObj R μ 4 v = 1 := by
      rw [momentObj_eq_integral]; simp_rw [hin_v]
      rw [integral_fairBoolMeasure, rademacherBool_false, rademacherBool_true]; norm_num
    have hmom_e₁ : ∀ k ≥ 1, momentObj R μ k e₁ = 0 := fun k hk ↦ by
      rw [momentObj_eq_integral]; simp_rw [hin_e₁, zero_pow (by omega : k ≠ 0), integral_zero]
    have hlt : mvskMinObj M R μ e₁ < mvskMinObj M R μ v := by
      refine Pi.lt_def.mpr ⟨fun i ↦ ?_, ⟨0, ?_⟩⟩
      · fin_cases i
        · exact show mvskMinObj M R μ e₁ 0 ≤ mvskMinObj M R μ v 0 by
            rw [mvskMinObj_zero, mvskMinObj_zero, hmean_v, hmean_e₁]; norm_num
        · exact show mvskMinObj M R μ e₁ 1 ≤ mvskMinObj M R μ v 1 by
            rw [mvskMinObj_one, mvskMinObj_one, hmom_v2, hmom_e₁ 2 (by decide)]; norm_num
        · exact show mvskMinObj M R μ e₁ 2 ≤ mvskMinObj M R μ v 2 by
            rw [mvskMinObj_two, mvskMinObj_two, hmom_v3, hmom_e₁ 3 (by decide)]
        · exact show mvskMinObj M R μ e₁ 3 ≤ mvskMinObj M R μ v 3 by
            rw [mvskMinObj_three, mvskMinObj_three, hmom_v4, hmom_e₁ 4 (by decide)]; norm_num
      · rw [mvskMinObj_zero, mvskMinObj_zero, hmean_v, hmean_e₁]; norm_num
    exact hpar.2 e₁ he₁ hlt

/-- **Non-convexity of `sparseSimplexSet` (`MVSK.tex:719`)**: `sparseSimplexSet 2 {{0, 1}}` is
not convex. -/
theorem sparseSimplexSet_not_convex_witness :
    ¬ Convex ℝ (sparseSimplexSet 2 {({0, 1} : Finset (Fin 2))}) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀ : e₀ ∈ sparseSimplexSet 2 {({0, 1} : Finset (Fin 2))} :=
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num [e₀], by simp [e₀, Fin.sum_univ_two]⟩,
      fun C hC ↦ by rcases Set.mem_singleton_iff.mp hC with rfl; simp [e₀]⟩
  have he₁ : e₁ ∈ sparseSimplexSet 2 {({0, 1} : Finset (Fin 2))} :=
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num [e₁], by simp [e₁, Fin.sum_univ_two]⟩,
      fun C hC ↦ by rcases Set.mem_singleton_iff.mp hC with rfl; simp [e₁]⟩
  have hp := (hconv he₀ he₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2 {0, 1} rfl
  rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁] at hp
  norm_num at hp

end SparseDomains

/-! ### 2. Lifting, Restriction, and Maximal `C`-Free Decomposition -/

section MaximalCFreeDecomposition

/-- Zero-padded lifting `x(0, U) ∈ ℝ^n` of `x ∈ ℝ^U` (`MVSK.tex:679-684`). -/
@[expose] def liftSub {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ U) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if hi : i ∈ U then x ⟨i, hi⟩ else 0

/-- Definitional equality for `liftSub`. -/
theorem liftSub_def {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ U) :
    liftSub U x = WithLp.toLp 2 fun i ↦ if hi : i ∈ U then x ⟨i, hi⟩ else 0 := rfl

/-- Coordinate evaluation of `liftSub` on `i ∈ U`. -/
@[simp]
theorem liftSub_apply_mem {n : ℕ} {U : Finset (Fin n)} (x : EuclideanSpace ℝ U) {i : Fin n}
    (hi : i ∈ U) : liftSub U x i = x ⟨i, hi⟩ := by
  simp [liftSub, hi]

/-- Coordinate evaluation of `liftSub` on `i ∉ U`. -/
@[simp]
theorem liftSub_apply_notMem {n : ℕ} {U : Finset (Fin n)} (x : EuclideanSpace ℝ U) {i : Fin n}
    (hi : i ∉ U) : liftSub U x i = 0 := by
  simp [liftSub, hi]

/-- Linear-map bundling of `liftSub U`. -/
@[expose] def liftSubLinear {n : ℕ} (U : Finset (Fin n)) :
    EuclideanSpace ℝ U →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := liftSub U
  map_add' x y := by ext i; by_cases hi : i ∈ U <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i ∈ U <;> simp [hi]

/-- Evaluation of `liftSubLinear`. -/
@[simp]
theorem liftSubLinear_apply {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ U) :
    liftSubLinear U x = liftSub U x := rfl

/-- Restriction `x|_U = (x_i)_{i ∈ U} ∈ ℝ^U` of `x ∈ ℝ^n` (`MVSK.tex:686`). -/
@[expose] def restrictSub {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ U :=
  WithLp.toLp 2 fun i : U ↦ x i.1

/-- Definitional equality for `restrictSub`. -/
theorem restrictSub_def {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictSub U x = WithLp.toLp 2 fun i : U ↦ x i.1 := rfl

/-- Coordinate evaluation of `restrictSub`. -/
@[simp]
theorem restrictSub_apply {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : U) :
    restrictSub U x i = x i.1 := rfl

/-- Left inverse identity `restrictSub U (liftSub U x) = x`. -/
@[simp]
theorem restrictSub_liftSub {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ U) :
    restrictSub U (liftSub U x) = x := by
  ext i; simp [restrictSub_apply, i.2]

/-- Injectivity of `liftSub U`. -/
theorem liftSub_injective {n : ℕ} (U : Finset (Fin n)) :
    Function.Injective (liftSub U) := fun _ _ h ↦ by
  have := congrArg (restrictSub U) h; simpa using this

/-- Sum over `Fin n` reduces to `U` when `g` vanishes outside `U`. -/
lemma sum_liftSub_eq {n : ℕ} (U : Finset (Fin n)) (g : Fin n → ℝ)
    (h0 : ∀ i ∉ U, g i = 0) : ∑ i : Fin n, g i = ∑ i : U, g i.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
  have hzero : ∑ i ∈ Finset.univ.filter (· ∉ U), g i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ h0 i (Finset.mem_filter.mp hi).2
  rw [hzero, add_zero, show Finset.univ.filter (· ∈ U) = U by ext i; simp]
  exact Finset.sum_subtype U (p := (· ∈ U)) (fun _ ↦ Iff.rfl) g

/-- Norm contraction `‖restrictSub U x‖ ≤ ‖x‖`. -/
theorem norm_restrictSub_le {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖restrictSub U x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  have hsub : ∑ i : U, ‖restrictSub U x i‖ ^ 2 = ∑ i ∈ U, ‖x i‖ ^ 2 :=
    (Finset.sum_subtype U (p := (· ∈ U)) (fun _ ↦ Iff.rfl) (fun i ↦ ‖x i‖ ^ 2)).symm
  rw [hsub]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ by positivity

/-- Linear-map bundling of `restrictSub U`. -/
@[expose] def restrictSubLM {n : ℕ} (U : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ U where
  toFun := restrictSub U
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- Evaluation of `restrictSubLM`. -/
@[simp]
theorem restrictSubLM_apply {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictSubLM U x = restrictSub U x := rfl

/-- Continuous linear map bundling of `restrictSub U`. -/
@[expose] noncomputable def restrictSubCLM {n : ℕ} (U : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ U :=
  (restrictSubLM U).mkContinuous 1 fun x ↦ by
    rw [restrictSubLM_apply, one_mul]; exact norm_restrictSub_le U x

/-- Evaluation of `restrictSubCLM`. -/
@[simp]
theorem restrictSubCLM_apply {n : ℕ} (U : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictSubCLM U x = restrictSub U x := rfl

/-- Restricted standard simplex `Δ^U` in `EuclideanSpace ℝ U` (`MVSK.tex:696`). -/
@[expose] def subSimplex {n : ℕ} (U : Finset (Fin n)) : Set (EuclideanSpace ℝ U) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : U, x i = 1}

/-- Definitional equality for `subSimplex`. -/
theorem subSimplex_def {n : ℕ} (U : Finset (Fin n)) :
    subSimplex U = {x : EuclideanSpace ℝ U | (∀ i, 0 ≤ x i) ∧ ∑ i : U, x i = 1} := rfl

/-- Membership characterization for `subSimplex`. -/
@[simp]
theorem mem_subSimplex_iff {n : ℕ} {U : Finset (Fin n)} {x : EuclideanSpace ℝ U} :
    x ∈ subSimplex U ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : U, x i = 1 := Iff.rfl

/-- Convexity of `subSimplex U`. -/
theorem convex_subSimplex {n : ℕ} (U : Finset (Fin n)) : Convex ℝ (subSimplex U) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Closedness of `subSimplex U`. -/
theorem isClosed_subSimplex {n : ℕ} (U : Finset (Fin n)) : IsClosed (subSimplex U) := by
  have heq : subSimplex U =
      (⋂ i : U, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ici 0) ∩
        ((fun x : EuclideanSpace ℝ U ↦ ∑ i : U, x i) ⁻¹' {1}) := by
    ext x; simp [subSimplex]
  rw [heq]
  refine (isClosed_iInter fun i ↦ isClosed_Ici.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter (isClosed_singleton.preimage ?_)
  simp_rw [Finset.sum_eq_multiset_sum]
  exact continuous_multiset_sum Finset.univ.1 fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Compactness of `subSimplex U`. -/
theorem isCompact_subSimplex {n : ℕ} (U : Finset (Fin n)) : IsCompact (subSimplex U) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ U) 1).of_isClosed_subset
    (isClosed_subSimplex U) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, one_pow]
    have hle : ∀ i : U, ‖x i‖ ^ 2 ≤ x i := fun i ↦ by
      have hi0 := hx.1 i
      have hi1 := (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans_eq hx.2
      rw [Real.norm_of_nonneg hi0]; nlinarith
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq hx.2
  exact le_of_sq_le_sq hsq zero_le_one

/-- `subSimplex U` is nonempty iff `U.Nonempty`. -/
theorem subSimplex_nonempty_iff {n : ℕ} {U : Finset (Fin n)} :
    (subSimplex U).Nonempty ↔ U.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hU ↦ ?_⟩
  · by_contra hne
    have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hU0; have := hx.2; simp at this
  · have hpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
    refine ⟨WithLp.toLp 2 fun _ : U ↦ (1 : ℝ) / U.card, fun _ ↦ by positivity, ?_⟩
    change ∑ _ : U, (1 : ℝ) / U.card = 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [hpos.ne']

/-- Restricted unit cube `[-1, 1]^U` in `EuclideanSpace ℝ U`. -/
@[expose] def subCube {n : ℕ} (U : Finset (Fin n)) : Set (EuclideanSpace ℝ U) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional equality for `subCube`. -/
theorem subCube_def {n : ℕ} (U : Finset (Fin n)) :
    subCube U = {x : EuclideanSpace ℝ U | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `subCube`. -/
@[simp]
theorem mem_subCube_iff {n : ℕ} {U : Finset (Fin n)} {x : EuclideanSpace ℝ U} :
    x ∈ subCube U ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Convexity of `subCube U`. -/
theorem convex_subCube {n : ℕ} (U : Finset (Fin n)) : Convex ℝ (subCube U) := by
  intro x hx y hy a b ha hb hab i
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = a * (-1) + b * (-1) := by linarith
      _ ≤ a * x i + b * y i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc a * x i + b * y i
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = 1 := by linarith

/-- Closedness of `subCube U`. -/
theorem isClosed_subCube {n : ℕ} (U : Finset (Fin n)) : IsClosed (subCube U) := by
  have heq : subCube U = ⋂ i : U, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-1) 1 := by
    ext x; simp [subCube]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Compactness of `subCube U`. -/
theorem isCompact_subCube {n : ℕ} (U : Finset (Fin n)) : IsCompact (subCube U) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ U) ((U.card : ℝ) + 1)).of_isClosed_subset
    (isClosed_subCube U) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ ((U.card : ℝ) + 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ∀ i : U, ‖x i‖ ^ 2 ≤ (1 : ℝ) := fun i ↦ by
      have hab : |x i| ≤ 1 := abs_le.mpr (hx i)
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i)]
    have hsum : ∑ i : U, ‖x i‖ ^ 2 ≤ (U.card : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
    nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Nonemptiness of `subCube U` (`0 ∈ subCube U`). -/
theorem subCube_nonempty {n : ℕ} (U : Finset (Fin n)) : (subCube U).Nonempty :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `liftSub U x ∈ portfolioSimplex n ↔ x ∈ subSimplex U`. -/
theorem liftSub_mem_portfolioSimplex_iff {n : ℕ} {U : Finset (Fin n)}
    {x : EuclideanSpace ℝ U} : liftSub U x ∈ portfolioSimplex n ↔ x ∈ subSimplex U := by
  have hsum : ∑ i : Fin n, liftSub U x i = ∑ i : U, x i := by
    rw [sum_liftSub_eq U (fun i ↦ liftSub U x i) fun i hi ↦ liftSub_apply_notMem x hi]
    exact Finset.sum_congr rfl fun i _ ↦ liftSub_apply_mem x i.2
  refine ⟨fun ⟨hnn, hs⟩ ↦ ⟨fun i ↦ by simpa [i.2] using hnn i.1, hsum ▸ hs⟩,
    fun ⟨hnn, hs⟩ ↦ ⟨fun i ↦ ?_, hsum.symm ▸ hs⟩⟩
  by_cases hi : i ∈ U
  · simp only [liftSub_apply_mem _ hi]; exact hnn ⟨i, hi⟩
  · simp only [liftSub_apply_notMem _ hi, le_rfl]

/-- `liftSub U x ∈ portfolioCube n ↔ x ∈ subCube U`. -/
theorem liftSub_mem_portfolioCube_iff {n : ℕ} {U : Finset (Fin n)}
    {x : EuclideanSpace ℝ U} : liftSub U x ∈ portfolioCube n ↔ x ∈ subCube U := by
  refine ⟨fun h i ↦ by simpa [i.2] using h i.1, fun h i ↦ ?_⟩
  by_cases hi : i ∈ U
  · simp only [liftSub_apply_mem _ hi]; exact h ⟨i, hi⟩
  · simp only [liftSub_apply_notMem _ hi]; norm_num

/-- Inner-product adjointness `⟪r, liftSub U x⟫ = ⟪restrictSub U r, x⟫` (`MVSK.tex:686`). -/
theorem inner_liftSub_eq {n : ℕ} (U : Finset (Fin n)) (r : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ U) : ⟪r, liftSub U x⟫ = ⟪restrictSub U r, x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_liftSub_eq U (fun i ↦ liftSub U x i * r i)
    fun i hi ↦ by simp [liftSub_apply_notMem x hi]]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [restrictSub_apply]

/-- Restricted MVSK scalarization `F_{λ|_U}(x) = F_λ(x(0, U))` (`MVSK.tex:686,696`). -/
@[expose] noncomputable def scalarizedMvskSub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (U : Finset (Fin n)) (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) : ℝ :=
  -(lam 0 * ⟪restrictSub U M, x⟫) +
    lam 1 * ∫ ω, ⟪restrictSub U (R ω), x⟫ ^ 2 ∂μ -
    lam 2 * ∫ ω, ⟪restrictSub U (R ω), x⟫ ^ 3 ∂μ +
    lam 3 * ∫ ω, ⟪restrictSub U (R ω), x⟫ ^ 4 ∂μ

/-- Definitional equality for `scalarizedMvskSub`. -/
theorem scalarizedMvskSub_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (U : Finset (Fin n))
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) :
    scalarizedMvskSub U M R μ lam x =
      -(lam 0 * ⟪restrictSub U M, x⟫) +
        lam 1 * ∫ ω, ⟪restrictSub U (R ω), x⟫ ^ 2 ∂μ -
        lam 2 * ∫ ω, ⟪restrictSub U (R ω), x⟫ ^ 3 ∂μ +
        lam 3 * ∫ ω, ⟪restrictSub U (R ω), x⟫ ^ 4 ∂μ := rfl

/-- Restriction identity `scalarizedMvsk M R μ lam (liftSub U x) = scalarizedMvskSub ...`
(`MVSK.tex:686`). -/
theorem scalarizedMvsk_liftSub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (U : Finset (Fin n))
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) :
    scalarizedMvsk M R μ lam (liftSub U x) = scalarizedMvskSub U M R μ lam x := by
  simp only [scalarizedMvsk_apply, meanObj_def, momentObj_eq_integral, inner_liftSub_eq,
    scalarizedMvskSub_def]

/-- Bridge identifying `scalarizedMvskSub` with `scalarizedMvsk` on `Fin U.card`. -/
theorem scalarizedMvskSub_eq_scalarizedMvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (U : Finset (Fin n)) (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) :
    let e := U.orderIsoOfFin rfl
    let restrictFin (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin U.card) :=
      WithLp.toLp 2 fun j ↦ v (e j).1
    let xFin : EuclideanSpace ℝ (Fin U.card) := WithLp.toLp 2 fun j ↦ x (e j)
    scalarizedMvskSub U M R μ lam x =
      scalarizedMvsk (restrictFin M) (fun ω ↦ restrictFin (R ω)) μ lam xFin := by
  intro e restrictFin xFin
  have hinner : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪restrictSub U v, x⟫ = ⟪restrictFin v, xFin⟫ := fun v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictSub_apply]
    exact (Fintype.sum_equiv e.toEquiv (fun j ↦ xFin j * restrictFin v j)
      (fun u : U ↦ x u * v u.1) fun _ ↦ rfl).symm
  simp only [scalarizedMvskSub_def, scalarizedMvsk_apply, meanObj_def,
    momentObj_eq_integral, hinner]

/-- A subset `U` is maximal `C`-free iff it contains no `C ∈ Cset` and every strict superset
contains some `C ∈ Cset` (`MVSK.tex:690`). -/
@[expose] def IsCFreeMaximal {n : ℕ} (Cset : Set (Finset (Fin n))) (U : Finset (Fin n)) :
    Prop :=
  (∀ C ∈ Cset, ¬ C ⊆ U) ∧ ∀ V : Finset (Fin n), U ⊂ V → ∃ C ∈ Cset, C ⊆ V

/-- Definitional equality for `IsCFreeMaximal`. -/
theorem isCFreeMaximal_def {n : ℕ} (Cset : Set (Finset (Fin n))) (U : Finset (Fin n)) :
    IsCFreeMaximal Cset U =
      ((∀ C ∈ Cset, ¬ C ⊆ U) ∧ ∀ V : Finset (Fin n), U ⊂ V → ∃ C ∈ Cset, C ⊆ V) := rfl

/-- Characterization of `IsCFreeMaximal`. -/
@[simp]
theorem isCFreeMaximal_iff {n : ℕ} {Cset : Set (Finset (Fin n))} {U : Finset (Fin n)} :
    IsCFreeMaximal Cset U ↔
      (∀ C ∈ Cset, ¬ C ⊆ U) ∧ ∀ V : Finset (Fin n), U ⊂ V → ∃ C ∈ Cset, C ⊆ V := Iff.rfl

/-- Every `C`-free subset `U₀` extends to a maximal `C`-free subset `U`. -/
theorem exists_isCFreeMaximal_superset {n : ℕ} {Cset : Set (Finset (Fin n))}
    {U₀ : Finset (Fin n)} (h₀ : ∀ C ∈ Cset, ¬ C ⊆ U₀) :
    ∃ U : Finset (Fin n), U₀ ⊆ U ∧ IsCFreeMaximal Cset U := by
  classical
  let cands := Finset.univ.filter fun V : Finset (Fin n) ↦ U₀ ⊆ V ∧ ∀ C ∈ Cset, ¬ C ⊆ V
  have hne : cands.Nonempty := ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, h₀⟩⟩
  obtain ⟨U, hU_mem, hU_max⟩ := cands.exists_max_image Finset.card hne
  obtain ⟨-, hsub, hfree⟩ := Finset.mem_filter.mp hU_mem
  refine ⟨U, hsub, hfree, fun V hUV ↦ ?_⟩
  by_contra hnone; push Not at hnone
  exact (Finset.card_lt_card hUV).not_ge
    (hU_max V (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans hUV.subset, hnone⟩))

private lemma liftSub_mem_sparseSet_of_cFree {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {Cset : Set (Finset (Fin n))} {U : Finset (Fin n)} (hfree : ∀ C ∈ Cset, ¬ C ⊆ U)
    {x : EuclideanSpace ℝ U} (hx : liftSub U x ∈ S) : liftSub U x ∈ sparseSet S Cset := by
  refine ⟨hx, fun C hC ↦ (prod_eq_zero_iff_not_subset_support _ C).mpr fun hsub ↦ ?_⟩
  refine hfree C hC (hsub.trans fun i hi ↦ ?_)
  by_contra hiU
  exact (mem_portfolioSupport_iff.mp hi) (liftSub_apply_notMem x hiU)

private lemma exists_isCFreeMaximal_liftSub_of_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {Cset : Set (Finset (Fin n))} {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ sparseSet S Cset) :
    ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ liftSub U (restrictSub U w) = w := by
  have h₀ : ∀ C ∈ Cset, ¬ C ⊆ portfolioSupport w := fun C hC ↦
    (prod_eq_zero_iff_not_subset_support w C).mp (hw.2 C hC)
  obtain ⟨U, hsub, hU⟩ := exists_isCFreeMaximal_superset h₀
  refine ⟨U, hU, ?_⟩
  ext i
  by_cases hi : i ∈ U
  · simp [liftSub_apply_mem, hi]
  · have hni : i ∉ portfolioSupport w := fun hm ↦ hi (hsub hm)
    rw [liftSub_apply_notMem _ hi]
    exact (not_ne_iff.mp (mt mem_portfolioSupport_iff.mpr hni)).symm

private lemma image_scalarizedMvsk_sparseSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) {S : Set (EuclideanSpace ℝ (Fin n))}
    {SU : ∀ U : Finset (Fin n), Set (EuclideanSpace ℝ U)}
    (hiff : ∀ U x, liftSub U x ∈ S ↔ x ∈ SU U) (Cset : Set (Finset (Fin n))) :
    scalarizedMvsk M R μ lam '' sparseSet S Cset =
      {val | ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ x ∈ SU U,
        scalarizedMvskSub U M R μ lam x = val} := by
  ext val; refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨U, hU, hlift⟩ := exists_isCFreeMaximal_liftSub_of_mem hw
    exact ⟨U, hU, restrictSub U w, (hiff U _).mp (hlift.symm ▸ hw.1),
      by rw [← scalarizedMvsk_liftSub, hlift]⟩
  · rintro ⟨U, hU, x, hx, rfl⟩
    exact ⟨liftSub U x, liftSub_mem_sparseSet_of_cFree hU.1 ((hiff U x).mpr hx),
      scalarizedMvsk_liftSub U M R μ lam x⟩

/-- Lifting from a `C`-free sub-simplex lands in `sparseSimplexSet n Cset`. -/
theorem liftSub_mem_sparseSimplexSet_of_cFree {n : ℕ} {Cset : Set (Finset (Fin n))}
    {U : Finset (Fin n)} (hfree : ∀ C ∈ Cset, ¬ C ⊆ U) {x : EuclideanSpace ℝ U}
    (hx : x ∈ subSimplex U) : liftSub U x ∈ sparseSimplexSet n Cset :=
  liftSub_mem_sparseSet_of_cFree hfree (liftSub_mem_portfolioSimplex_iff.mpr hx)

/-- Lifting from a maximal `C`-free sub-simplex lands in `sparseSimplexSet n Cset`. -/
theorem liftSub_mem_sparseSimplexSet_of_isCFreeMaximal {n : ℕ} {Cset : Set (Finset (Fin n))}
    {U : Finset (Fin n)} (hU : IsCFreeMaximal Cset U) {x : EuclideanSpace ℝ U}
    (hx : x ∈ subSimplex U) : liftSub U x ∈ sparseSimplexSet n Cset :=
  liftSub_mem_sparseSimplexSet_of_cFree hU.1 hx

/-- Any `w ∈ sparseSimplexSet n Cset` lifts from some maximal `C`-free sub-simplex. -/
theorem exists_isCFreeMaximal_liftSub_eq {n : ℕ} {Cset : Set (Finset (Fin n))}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ sparseSimplexSet n Cset) :
    ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ x ∈ subSimplex U, liftSub U x = w := by
  obtain ⟨U, hU, hlift⟩ := exists_isCFreeMaximal_liftSub_of_mem hw
  exact ⟨U, hU, restrictSub U w, liftSub_mem_portfolioSimplex_iff.mp (hlift.symm ▸ hw.1), hlift⟩

/-- Image identity for **Lemma 10 (`\label{spar_poly_lem}`, `MVSK.tex:689-705`)**. -/
theorem image_scalarizedMvsk_sparseSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (Cset : Set (Finset (Fin n))) :
    scalarizedMvsk M R μ lam '' sparseSimplexSet n Cset =
      {val | ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ x ∈ subSimplex U,
        scalarizedMvskSub U M R μ lam x = val} :=
  image_scalarizedMvsk_sparseSet M R μ lam (fun _ _ ↦ liftSub_mem_portfolioSimplex_iff) Cset

/-- **Lemma 10 (`\label{spar_poly_lem}`, `MVSK.tex:689-705`)**: optimal value
equality between `sparseSimplexSet n Cset` and maximal `C`-free sub-simplices. -/
theorem sInf_sparseSimplexSet_eq_sInf_subSimplex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (Cset : Set (Finset (Fin n))) :
    sInf (scalarizedMvsk M R μ lam '' sparseSimplexSet n Cset) =
      sInf {val | ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ x ∈ subSimplex U,
        scalarizedMvskSub U M R μ lam x = val} :=
  congr_arg sInf (image_scalarizedMvsk_sparseSimplexSet M R μ lam Cset)

/-- Global minimizer equivalence for **Lemma 10 (`\label{spar_poly_lem}`, `MVSK.tex:689-705`)**.
-/
theorem exists_isMinOn_sparseSimplexSet_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (Cset : Set (Finset (Fin n))) :
    (∃ wStar ∈ sparseSimplexSet n Cset,
        IsMinOn (scalarizedMvsk M R μ lam) (sparseSimplexSet n Cset) wStar) ↔
      ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ xStar ∈ subSimplex U,
        ∀ V : Finset (Fin n), IsCFreeMaximal Cset V → ∀ y ∈ subSimplex V,
          scalarizedMvskSub U M R μ lam xStar ≤ scalarizedMvskSub V M R μ lam y := by
  refine ⟨fun ⟨wStar, hwStar, hmin⟩ ↦ ?_, fun ⟨U, hU, xStar, hxStar, hmin⟩ ↦ ?_⟩
  · obtain ⟨U, hU, xStar, hxStar, rfl⟩ := exists_isCFreeMaximal_liftSub_eq hwStar
    refine ⟨U, hU, xStar, hxStar, fun V hV y hy ↦ ?_⟩
    rw [← scalarizedMvsk_liftSub U, ← scalarizedMvsk_liftSub V]
    exact hmin (liftSub_mem_sparseSimplexSet_of_isCFreeMaximal hV hy)
  · refine ⟨liftSub U xStar, liftSub_mem_sparseSimplexSet_of_isCFreeMaximal hU hxStar, ?_⟩
    intro w hw
    obtain ⟨V, hV, y, hy, rfl⟩ := exists_isCFreeMaximal_liftSub_eq hw
    change scalarizedMvsk M R μ lam (liftSub U xStar) ≤ scalarizedMvsk M R μ lam (liftSub V y)
    rw [scalarizedMvsk_liftSub U, scalarizedMvsk_liftSub V]
    exact hmin V hV y hy

/-- Maximal `(cardGtSets n k)`-free subsets for `k ≤ n` (`MVSK.tex:820-823`). -/
theorem isCFreeMaximal_cardGtSets_iff {n k : ℕ} (hk : k ≤ n) (U : Finset (Fin n)) :
    IsCFreeMaximal (cardGtSets n k) U ↔ U.card = k := by
  simp only [isCFreeMaximal_iff, mem_cardGtSets_iff]
  refine ⟨fun ⟨hfree, hmax⟩ ↦ ?_, fun hcard ↦ ⟨fun C hC hsub ↦ ?_, fun V hUV ↦ ?_⟩⟩
  · have hle : U.card ≤ k := by by_contra hlt; exact hfree U (by omega) Finset.Subset.rfl
    by_contra hne
    have hne_univ : U ≠ Finset.univ := fun heq ↦ by
      have := congrArg Finset.card heq; simp only [Finset.card_fin] at this; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ U := by
      by_contra hall; push Not at hall; exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨C, hC, hCV⟩ := hmax (insert i U) (Finset.ssubset_insert hi)
    have := Finset.card_insert_of_notMem hi; have := Finset.card_le_card hCV; omega
  · have := Finset.card_le_card hsub; omega
  · exact ⟨V, hcard ▸ Finset.card_lt_card hUV, Finset.Subset.rfl⟩

/-- Characterization of maximal `(cardGtSets n k)`-free subsets as `powersetCard k`. -/
theorem setOf_isCFreeMaximal_cardGtSets {n k : ℕ} (hk : k ≤ n) :
    {U : Finset (Fin n) | IsCFreeMaximal (cardGtSets n k) U} =
      (((Finset.univ : Finset (Fin n)).powersetCard k : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
  ext U
  rw [Set.mem_ofPred_eq, isCFreeMaximal_cardGtSets_iff hk]
  simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Count of maximal `(cardGtSets n k)`-free subsets `|U^k| = C(n, k)` (`MVSK.tex:731,842`). -/
theorem ncard_isCFreeMaximal_cardGtSets {n k : ℕ} (hk : k ≤ n) :
    {U : Finset (Fin n) | IsCFreeMaximal (cardGtSets n k) U}.ncard = n.choose k := by
  rw [setOf_isCFreeMaximal_cardGtSets hk, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Maximal `(cardEqSets n (k + 1))`-free subsets for `k ≤ n` (`MVSK.tex:731`). -/
theorem isCFreeMaximal_cardEqSets_succ_iff {n k : ℕ} (hk : k ≤ n) (U : Finset (Fin n)) :
    IsCFreeMaximal (cardEqSets n (k + 1)) U ↔ U.card = k := by
  rw [← isCFreeMaximal_cardGtSets_iff hk]
  simp only [isCFreeMaximal_iff, mem_cardEqSets_iff, mem_cardGtSets_iff]
  refine ⟨fun ⟨hfree, hmax⟩ ↦ ⟨fun C hC hsub ↦ ?_, fun V hUV ↦ ?_⟩,
    fun ⟨hfree, hmax⟩ ↦ ⟨fun C hC hsub ↦ ?_, fun V hUV ↦ ?_⟩⟩
  · obtain ⟨D, hDC, hDcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ C.card)
    exact hfree D hDcard (hDC.trans hsub)
  · obtain ⟨C, hC, hCV⟩ := hmax V hUV
    exact ⟨C, by omega, hCV⟩
  · exact hfree C (by omega) hsub
  · obtain ⟨C, hC, hCV⟩ := hmax V hUV
    obtain ⟨D, hDC, hDcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ C.card)
    exact ⟨D, hDcard, hDC.trans hCV⟩

/-- Count of maximal `(cardEqSets n (k + 1))`-free subsets (`MVSK.tex:731`). -/
theorem ncard_isCFreeMaximal_cardEqSets_succ {n k : ℕ} (hk : k ≤ n) :
    {U : Finset (Fin n) | IsCFreeMaximal (cardEqSets n (k + 1)) U}.ncard = n.choose k := by
  simp_rw [isCFreeMaximal_cardEqSets_succ_iff hk, ← isCFreeMaximal_cardGtSets_iff hk]
  exact ncard_isCFreeMaximal_cardGtSets hk

/-- Number of `k`-subsets of `portfolioSupport w` is at most `C(n, k)` (`MVSK.tex:842`). -/
theorem card_powersetCard_portfolioSupport_le {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ((portfolioSupport w).powersetCard k).card ≤ n.choose k := by
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose k (by simpa using Finset.card_le_univ (portfolioSupport w))

/-- Cardinality-constrained decomposition (`\label{def_U_prob}`, `MVSK.tex:827-828`). -/
theorem sInf_sparseSimplexSet_cardLe_eq {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} (hk : k ≤ n)
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) :
    sInf (scalarizedMvsk M R μ lam ''
        {w ∈ portfolioSimplex n | (portfolioSupport w).card ≤ k}) =
      sInf {val | ∃ U : Finset (Fin n), U.card = k ∧ ∃ x ∈ subSimplex U,
        scalarizedMvskSub U M R μ lam x = val} := by
  have hdom : {w ∈ portfolioSimplex n | (portfolioSupport w).card ≤ k} =
      sparseSimplexSet n (cardGtSets n k) := by
    ext w; exact (mem_sparseSet_cardGtSets_iff).symm
  rw [hdom, sInf_sparseSimplexSet_eq_sInf_subSimplex]
  congr 1; ext val; simp only [Set.mem_ofPred_eq, isCFreeMaximal_cardGtSets_iff hk]

/-- Lifting from a `C`-free sub-cube lands in `sparseCubeSet n Cset`. -/
theorem liftSub_mem_sparseCubeSet_of_cFree {n : ℕ} {Cset : Set (Finset (Fin n))}
    {U : Finset (Fin n)} (hfree : ∀ C ∈ Cset, ¬ C ⊆ U) {x : EuclideanSpace ℝ U}
    (hx : x ∈ subCube U) : liftSub U x ∈ sparseCubeSet n Cset :=
  liftSub_mem_sparseSet_of_cFree hfree (liftSub_mem_portfolioCube_iff.mpr hx)

/-- Any `w ∈ sparseCubeSet n Cset` lifts from some maximal `C`-free sub-cube. -/
theorem exists_isCFreeMaximal_liftSub_cube_eq {n : ℕ} {Cset : Set (Finset (Fin n))}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ sparseCubeSet n Cset) :
    ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ x ∈ subCube U, liftSub U x = w := by
  obtain ⟨U, hU, hlift⟩ := exists_isCFreeMaximal_liftSub_of_mem hw
  exact ⟨U, hU, restrictSub U w, liftSub_mem_portfolioCube_iff.mp (hlift.symm ▸ hw.1), hlift⟩

/-- Cube analog of Lemma 10: optimal value equality on `sparseCubeSet n Cset`. -/
theorem sInf_sparseCubeSet_eq_sInf_subCube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (Cset : Set (Finset (Fin n))) :
    sInf (scalarizedMvsk M R μ lam '' sparseCubeSet n Cset) =
      sInf {val | ∃ U : Finset (Fin n), IsCFreeMaximal Cset U ∧ ∃ x ∈ subCube U,
        scalarizedMvskSub U M R μ lam x = val} :=
  congr_arg sInf
    (image_scalarizedMvsk_sparseSet M R μ lam (fun _ _ ↦ liftSub_mem_portfolioCube_iff) Cset)

end MaximalCFreeDecomposition

/-! ### 3. Sparse Convexity and Bound Monotonicity (`MVSK.tex:714-730`) -/

section SparseConvexityAndMonotonicity

/-- **Restricted subproblem convexity (`MVSK.tex:720-725`)**: `posCoefCond lam a b` with a.e.
sub-simplex bounds `⟪R ω, liftSub U x⟫ ∈ [a, b]` implies convexity of `scalarizedMvskSub U ...`
on `subSimplex U`. -/
theorem convexOn_subSimplex_of_posCoefCond_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n))
    (U : Finset (Fin n)) {lam : Fin 4 → ℝ} {a b : ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2)
    (h3 : 0 ≤ lam 3) (hab : a ≤ b) (hcond : posCoefCond lam a b)
    (hbnd : ∀ x ∈ subSimplex U, ∀ᵐ ω ∂μ, ⟪R ω, liftSub U x⟫ ∈ Set.Icc a b) :
    ConvexOn ℝ (subSimplex U) (scalarizedMvskSub U M R μ lam) := by
  let L := liftSubLinear U
  have hconv_img : ConvexOn ℝ (L '' subSimplex U) (scalarizedMvsk M R μ lam) :=
    convexOn_scalarizedMvsk_of_posCoefCond hR2 hR3 hR4 M
      ((convex_subSimplex U).linear_image L) h1 h2 h3 hab hcond
      fun w ⟨x, hx, hwx⟩ ↦ hwx ▸ hbnd x hx
  have hcomp : ConvexOn ℝ (subSimplex U) (scalarizedMvsk M R μ lam ∘ L) := by
    rw [← (liftSub_injective U).preimage_image (subSimplex U)]
    exact hconv_img.comp_linearMap L
  convert hcomp using 1
  ext x; exact (scalarizedMvsk_liftSub U M R μ lam x).symm

/-- **Transfer of simplex convexity to sub-simplices (`MVSK.tex:714-725`)**. -/
theorem convexOn_subSimplex_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n))
    (U : Finset (Fin n)) {lam : Fin 4 → ℝ} {a b : ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2)
    (h3 : 0 ≤ lam 3) (hab : a ≤ b) (hcond : posCoefCond lam a b)
    (hbnd : ∀ w ∈ portfolioSimplex n, ∀ᵐ ω ∂μ, ⟪R ω, w⟫ ∈ Set.Icc a b) :
    ConvexOn ℝ (subSimplex U) (scalarizedMvskSub U M R μ lam) :=
  convexOn_subSimplex_of_posCoefCond_sub hR2 hR3 hR4 M U h1 h2 h3 hab hcond
    fun x hx ↦ hbnd (liftSub U x) (liftSub_mem_portfolioSimplex_iff.mpr hx)

/-- Monotonicity of deterministic inner-product bounds over sub-simplices (`MVSK.tex:728`). -/
theorem subSimplex_bounds_subset_simplex_bounds {n : ℕ} {U : Finset (Fin n)} (hU : U.Nonempty)
    (r : EuclideanSpace ℝ (Fin n)) :
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      let ⟨i, _⟩ := hU; ⟨i, Finset.mem_univ i⟩
    Finset.univ.inf' hne r ≤ U.inf' hU r ∧ U.inf' hU r ≤ U.sup' hU r ∧
      U.sup' hU r ≤ Finset.univ.sup' hne r := by
  have ⟨i₀, hi₀⟩ := hU
  refine ⟨Finset.le_inf' hU r fun i _ ↦ Finset.inf'_le r (Finset.mem_univ i),
    (Finset.inf'_le r hi₀).trans (Finset.le_sup' r hi₀),
    Finset.sup'_le hU r fun i _ ↦ Finset.le_sup' r (Finset.mem_univ i)⟩

/-- Sub-simplex inner-product containment (`MVSK.tex:726`). -/
theorem inner_liftSub_mem_Icc_subSimplex {n : ℕ} {U : Finset (Fin n)} (hU : U.Nonempty)
    (r : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ U} (hx : x ∈ subSimplex U) :
    ⟪r, liftSub U x⟫ ∈ Set.Icc (U.inf' hU r) (U.sup' hU r) := by
  rw [inner_liftSub_eq]
  have hsum : ⟪restrictSub U r, x⟫ = ∑ i : U, r i.1 * x i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictSub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]
  refine ⟨?_, ?_⟩
  · calc U.inf' hU r = U.inf' hU r * ∑ i : U, x i := by rw [hx.2, mul_one]
      _ = ∑ i : U, U.inf' hU r * x i := Finset.mul_sum ..
      _ ≤ ∑ i : U, r i.1 * x i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le r i.2) (hx.1 i)
  · calc ∑ i : U, r i.1 * x i ≤ ∑ i : U, U.sup' hU r * x i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' r i.2) (hx.1 i)
      _ = U.sup' hU r * ∑ i : U, x i := (Finset.mul_sum ..).symm
      _ = U.sup' hU r := by rw [hx.2, mul_one]

/-- Interval monotonicity of `posCoefCond` (`MVSK.tex:729`). -/
theorem posCoefCond_mono_Icc {lam : Fin 4 → ℝ} {a a' b' b : ℝ} (h1 : 0 ≤ lam 1)
    (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b)
    (hcond : posCoefCond lam a b) : posCoefCond lam a' b' := by
  rw [← psiPoly_nonnegOn_Icc_iff h1 h2 h3 hab']
  intro y hy
  exact (psiPoly_nonnegOn_Icc_iff h1 h2 h3 (ha.trans (hab'.trans hb))).mpr hcond y
    ⟨ha.trans hy.1, hy.2.trans hb⟩

end SparseConvexityAndMonotonicity

end Papers.arxiv_2302_10573

end
