module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipankar Das, "A Model of Competitive
   Assortment Planning Algorithm", arXiv:2307.09479 (v1), https://arxiv.org/abs/2307.09479.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2307_09479.Defs
public import Papers.arxiv_2307_09479.Shortlisting
public import Papers.arxiv_2307_09479.CascadeRevenue
public import Papers.arxiv_2307_09479.CollusiveRanking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Concrete 10-Product E-Commerce Benchmark (Tables 1 and 2, Figure 4)

This module formalizes and verifies all empirical calculations on the 10-product e-commerce
dataset (Products A–J) from Section 2, Figure 4, Table 1, and Table 2 of Dipankar Das, *A Model
of Competitive Assortment Planning Algorithm* (`arXiv:2307.09479v1`), together with the joint
intended-domain non-vacuity witness across shortlisting, `iterativeStageTwoSelect`, Proposition 2,
and Proposition 3, under standard Lean axioms.

## Main declarations

* `prodA`..`prodJ` and `table1Catalog`: The 10-product benchmark catalog from Table 1.
* `table2_col6_prodC_exact`, `table2_col6_values`, `table2_col7_values`, `table1_sum_avgRating`,
  `table1_sum_avgRating_mul_reviewCount`: Exact arithmetic verification of Table 2 columns (6)–(7).
* `table1_stageOneThreshold`, `table1_prodC_fails_stageOneThreshold_both_variants`,
  `table1_stageOneShortlist`, `table1_isStageOneRanked`: Stage 1 cutoff
  $\tilde{n} = 558289.5 / 40 = 13957.2375$, shortlist $\{A, B, F\}$, and ranking `[F, A, B]`.
* `table1_stageTwoThreshold_step1`, `table1_stageTwoShortlist_step1`,
  `table1_stageTwoThreshold_step2`, `table1_stageTwoShortlist_step2`,
  `table1_stageTwoThreshold_step3`, `table1_stageTwoShortlist_step3`,
  `table1_iterativeStageTwoSelect`: Step-by-step iterative Stage 2 peeling via
  `iterativeStageTwoSelect` producing the competitive list `[prodA, prodB, prodF]`.
* `competitiveRankingABF`, `collusiveRankingADF`, `table1_slotPurchaseProb_ABF_two`,
  `table1_slotPurchaseProb_ADF_two`, `table1_slotPurchaseProb_ABF_lt_ADF`,
  `table1_expectedSlotRevenue_prodD`, `table1_expectedSlotRevenue_prodB`,
  `table1_expectedSlotRevenue_prodD_lt_prodB`, `table1_expectedRevenueFixed_ABF`,
  `table1_expectedRevenueFixed_ADF`, `table1_expectedRevenueFixed_ADF_lt_ABF`,
  `table1_collusive_proposition3`: Purchase probability comparison ($0.005625 < 0.03375$),
  slot-2 revenue comparison ($22.9\,\omega < 595\,\omega$), and total three-slot revenue comparison
  ($608.78625\,\omega < 628.981875\,\omega$).
* `table1_joint_nonvacuity`: Joint non-vacuity witness simultaneously verifying all Table 1
  parameter bounds, Stage 1 and iterative Stage 2 selection, and Propositions 2 and 3.

## Source correspondence

* Section 2, Tables 1 and 2, and Figure 4 (`manuscript.tex:71–119, 123, 130, 283, 290, 357`):
  all declarations in this module.

## Formalization Notes

* In Table 2 (`\label{tab:title continue}`, `manuscript.tex:109`), row 3 (Product C, with
  $n_C = 2858$ and $\bar{q}_C = 3.5$) prints Column (6) $= (2) \times (3)$ as `100003`, whereas
  $2858 \times 3.5 = 10003$ (`table2_col6_prodC_exact`). Theorem
  `table1_prodC_fails_stageOneThreshold_both_variants` proves that Product C ($n_C = 2858$) fails
  the Stage 1 threshold under both the exact value ($\tilde{n} = 13957.2375$) and the printed
  value ($648289.5 / 40 = 16207.2375$), leaving $\{A, B, F\}$ and all subsequent steps unchanged.
-/

public section

namespace Papers.arxiv_2307_09479

/-- Product A (`0 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodA : Fin 10 := 0

/-- Product B (`1 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodB : Fin 10 := 1

/-- Product C (`2 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodC : Fin 10 := 2

/-- Product D (`3 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodD : Fin 10 := 3

/-- Product E (`4 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodE : Fin 10 := 4

/-- Product F (`5 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodF : Fin 10 := 5

/-- Product G (`6 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodG : Fin 10 := 6

/-- Product H (`7 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodH : Fin 10 := 7

/-- Product I (`8 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodI : Fin 10 := 8

/-- Product J (`9 : Fin 10`) in the 10-product e-commerce benchmark catalog. -/
def prodJ : Fin 10 := 9

/-- The 10-product e-commerce catalog from Section 2 parameterized by the uniform platform
commission share $\omega$:
* Review counts $n_k$: `![61806, 30002, 2858, 95, 4064, 14385, 8613, 1179, 1210, 12412]`
* Average review ratings $\bar{q}_k$: `![4, 4, 7/2, 9/2, 4, 5, 4, 4, 3, 4]`
* Retail prices $p_k$: `![629, 700, 360, 229, 587, 299, 520, 209, 314, 399]`
* Conditional purchase probabilities $\lambda_k$:
  `![95/100, 85/100, 40/100, 10/100, 55/100, 75/100, 65/100, 20/100, 15/100, 72/100]`. -/
noncomputable def table1Catalog (ω : ℝ) : ProductCatalog 10 where
  reviewCount := ![61806, 30002, 2858, 95, 4064, 14385, 8613, 1179, 1210, 12412]
  avgRating := ![4, 4, 7 / 2, 9 / 2, 4, 5, 4, 4, 3, 4]
  price := ![629, 700, 360, 229, 587, 299, 520, 209, 314, 399]
  purchaseProb :=
    ![95 / 100, 85 / 100, 40 / 100, 10 / 100, 55 / 100,
      75 / 100, 65 / 100, 20 / 100, 15 / 100, 72 / 100]
  commissionShare := fun _ ↦ ω

/-- Helper expansion of a sum over `Fin 10` into its 10 explicit terms. -/
private theorem sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have huniv :
      (Finset.univ : Finset (Fin 10)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
    decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- Every product in `table1Catalog 1` has a strictly positive number of customer reviews. -/
theorem table1Catalog_reviewCount_pos (k : Fin 10) :
    0 < (table1Catalog 1).reviewCount k := by
  fin_cases k <;> norm_num [table1Catalog]

/-- Every product in `table1Catalog 1` has average review rating in $[3, 5]$. -/
theorem table1Catalog_avgRating_bounds (k : Fin 10) :
    3 ≤ (table1Catalog 1).avgRating k ∧ (table1Catalog 1).avgRating k ≤ 5 := by
  fin_cases k <;> norm_num [table1Catalog]

/-- Every product in `table1Catalog 1` has retail price in $[209, 700]$. -/
theorem table1Catalog_price_bounds (k : Fin 10) :
    209 ≤ (table1Catalog 1).price k ∧ (table1Catalog 1).price k ≤ 700 := by
  fin_cases k <;> norm_num [table1Catalog]

/-- Every product in `table1Catalog 1` has conditional purchase probability in $(0, 1)$. -/
theorem table1Catalog_purchaseProb_bounds (k : Fin 10) :
    0 < (table1Catalog 1).purchaseProb k ∧ (table1Catalog 1).purchaseProb k < 1 := by
  fin_cases k <;> norm_num [table1Catalog]

/-- Exact product $n_C \bar{q}_C = 2858 \times (7/2) = 10003$ for Product C in `table1Catalog`. -/
theorem table2_col6_prodC_exact :
    ((table1Catalog 1).reviewCount prodC : ℝ) * (table1Catalog 1).avgRating prodC = 10003 := by
  norm_num [table1Catalog, prodC]

/-- Exact values of $n_k \bar{q}_k$ (Table 2 Column 6) for all 10 products A–J. -/
theorem table2_col6_values :
    ((table1Catalog 1).reviewCount prodA : ℝ) * (table1Catalog 1).avgRating prodA = 247224 ∧
    ((table1Catalog 1).reviewCount prodB : ℝ) * (table1Catalog 1).avgRating prodB = 120008 ∧
    ((table1Catalog 1).reviewCount prodC : ℝ) * (table1Catalog 1).avgRating prodC = 10003 ∧
    ((table1Catalog 1).reviewCount prodD : ℝ) * (table1Catalog 1).avgRating prodD = 855 / 2 ∧
    ((table1Catalog 1).reviewCount prodE : ℝ) * (table1Catalog 1).avgRating prodE = 16256 ∧
    ((table1Catalog 1).reviewCount prodF : ℝ) * (table1Catalog 1).avgRating prodF = 71925 ∧
    ((table1Catalog 1).reviewCount prodG : ℝ) * (table1Catalog 1).avgRating prodG = 34452 ∧
    ((table1Catalog 1).reviewCount prodH : ℝ) * (table1Catalog 1).avgRating prodH = 4716 ∧
    ((table1Catalog 1).reviewCount prodI : ℝ) * (table1Catalog 1).avgRating prodI = 3630 ∧
    ((table1Catalog 1).reviewCount prodJ : ℝ) * (table1Catalog 1).avgRating prodJ = 49648 := by
  norm_num [table1Catalog, prodA, prodB, prodC, prodD, prodE, prodF, prodG, prodH, prodI, prodJ]

/-- Exact values of $n_k p_k$ (Table 2 Column 7) for all 10 products A–J. -/
theorem table2_col7_values :
    ((table1Catalog 1).reviewCount prodA : ℝ) * (table1Catalog 1).price prodA = 38875974 ∧
    ((table1Catalog 1).reviewCount prodB : ℝ) * (table1Catalog 1).price prodB = 21001400 ∧
    ((table1Catalog 1).reviewCount prodC : ℝ) * (table1Catalog 1).price prodC = 1028880 ∧
    ((table1Catalog 1).reviewCount prodD : ℝ) * (table1Catalog 1).price prodD = 21755 ∧
    ((table1Catalog 1).reviewCount prodE : ℝ) * (table1Catalog 1).price prodE = 2385568 ∧
    ((table1Catalog 1).reviewCount prodF : ℝ) * (table1Catalog 1).price prodF = 4301115 ∧
    ((table1Catalog 1).reviewCount prodG : ℝ) * (table1Catalog 1).price prodG = 4478760 ∧
    ((table1Catalog 1).reviewCount prodH : ℝ) * (table1Catalog 1).price prodH = 246411 ∧
    ((table1Catalog 1).reviewCount prodI : ℝ) * (table1Catalog 1).price prodI = 379940 ∧
    ((table1Catalog 1).reviewCount prodJ : ℝ) * (table1Catalog 1).price prodJ = 4952388 := by
  norm_num [table1Catalog, prodA, prodB, prodC, prodD, prodE, prodF, prodG, prodH, prodI, prodJ]

/-- The sum of average review ratings across all 10 products in `table1Catalog` is $40$. -/
theorem table1_sum_avgRating :
    ∑ k : Fin 10, (table1Catalog 1).avgRating k = 40 := by
  rw [sum_fin_ten]
  norm_num [table1Catalog]

/-- The sum of quality-weighted review counts $\sum_{k=1}^{10} \bar{q}_k n_k$ in `table1Catalog`
equals $1116579 / 2 = 558289.5$. -/
theorem table1_sum_avgRating_mul_reviewCount :
    ∑ k : Fin 10, (table1Catalog 1).avgRating k * ((table1Catalog 1).reviewCount k : ℝ) =
      1116579 / 2 := by
  rw [sum_fin_ten]
  norm_num [table1Catalog]

/-- The Stage 1 quality-weighted review threshold on `table1Catalog` equals
$\tilde{n} = 1116579 / 80 = 13957.2375$. -/
theorem table1_stageOneThreshold :
    (table1Catalog 1).stageOneThreshold Finset.univ = 1116579 / 80 := by
  rw [ProductCatalog.stageOneThreshold_def, stageOneThreshold_def,
    table1_sum_avgRating_mul_reviewCount, table1_sum_avgRating]
  norm_num

/-- Product C ($n_C = 2858$) fails the Stage 1 review threshold both under the exact product
$n_C \bar{q}_C = 10003$ ($\tilde{n} = 13957.2375$) and under the printed entry `100003`
($648289.5 / 40 = 16207.2375$). -/
theorem table1_prodC_fails_stageOneThreshold_both_variants :
    ((table1Catalog 1).reviewCount prodC : ℝ) <
        (table1Catalog 1).stageOneThreshold Finset.univ ∧
      ((table1Catalog 1).reviewCount prodC : ℝ) < (648289.5 : ℝ) / 40 := by
  rw [table1_stageOneThreshold]
  norm_num [table1Catalog, prodC]

/-- The Stage 1 shortlist of all 10 products in `table1Catalog` consists of exactly Products A, B,
and F ($\{A, B, F\}$). -/
theorem table1_stageOneShortlist :
    (table1Catalog 1).stageOneShortlist Finset.univ = {prodA, prodB, prodF} := by
  ext k
  rw [ProductCatalog.mem_stageOneShortlist, table1_stageOneThreshold]
  fin_cases k <;>
    norm_num [table1Catalog, prodA, prodB, prodC, prodD, prodE, prodF, prodG, prodH, prodI, prodJ]

/-- The list `[prodF, prodA, prodB]` is Stage 1 ranked on `table1Catalog`: it covers the exact
Stage 1 shortlist $\{A, B, F\}$, has no duplicates, and is ordered in descending order of average
review rating ($\bar{q}_F = 5 \ge \bar{q}_A = 4 \ge \bar{q}_B = 4$). -/
theorem table1_isStageOneRanked :
    IsStageOneRanked Finset.univ (table1Catalog 1).avgRating (table1Catalog 1).reviewCount
      [prodF, prodA, prodB] := by
  rw [isStageOneRanked_def, ← ProductCatalog.stageOneShortlist_def, table1_stageOneShortlist]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · decide
  · norm_num [table1Catalog, prodF, prodA, prodB]

/-- In the first step of Stage 2 on the Stage 1 shortlist $\{A, B, F\}$, the price-weighted review
threshold equals $\breve{n}_1 = 64178489 / 1628 \approx 39421.68$. -/
theorem table1_stageTwoThreshold_step1 :
    (table1Catalog 1).stageTwoThreshold {prodA, prodB, prodF} = 64178489 / 1628 := by
  rw [ProductCatalog.stageTwoThreshold_def, stageTwoThreshold_def]
  have hAB : prodA ∉ ({prodB, prodF} : Finset (Fin 10)) := by decide
  have hBF : prodB ∉ ({prodF} : Finset (Fin 10)) := by decide
  rw [Finset.sum_insert hAB, Finset.sum_insert hBF, Finset.sum_singleton,
    Finset.sum_insert hAB, Finset.sum_insert hBF, Finset.sum_singleton]
  norm_num [table1Catalog, prodA, prodB, prodF]

/-- Only Product A ($n_A = 61806$) meets the first Stage 2 threshold on $\{A, B, F\}$, selecting
Product A for Rank 1. -/
theorem table1_stageTwoShortlist_step1 :
    (table1Catalog 1).stageTwoShortlist {prodA, prodB, prodF} = {prodA} := by
  ext k
  rw [ProductCatalog.mem_stageTwoShortlist, table1_stageTwoThreshold_step1]
  fin_cases k <;>
    norm_num [table1Catalog, prodA, prodB, prodC, prodD, prodE, prodF, prodG, prodH, prodI, prodJ]

/-- After eliminating Product A, the Stage 2 price-weighted review threshold on the remaining
shortlist $\{B, F\}$ equals $\breve{n}_2 = 25302515 / 999 \approx 25327.84$. -/
theorem table1_stageTwoThreshold_step2 :
    (table1Catalog 1).stageTwoThreshold {prodB, prodF} = 25302515 / 999 := by
  rw [ProductCatalog.stageTwoThreshold_def, stageTwoThreshold_def]
  have hBF : prodB ∉ ({prodF} : Finset (Fin 10)) := by decide
  rw [Finset.sum_insert hBF, Finset.sum_singleton, Finset.sum_insert hBF, Finset.sum_singleton]
  norm_num [table1Catalog, prodB, prodF]

/-- Only Product B ($n_B = 30002$) meets the Stage 2 threshold on $\{B, F\}$, selecting Product B
for Rank 2. -/
theorem table1_stageTwoShortlist_step2 :
    (table1Catalog 1).stageTwoShortlist {prodB, prodF} = {prodB} := by
  ext k
  rw [ProductCatalog.mem_stageTwoShortlist, table1_stageTwoThreshold_step2]
  fin_cases k <;>
    norm_num [table1Catalog, prodA, prodB, prodC, prodD, prodE, prodF, prodG, prodH, prodI, prodJ]

/-- On the remaining singleton $\{F\}$, the Stage 2 review threshold equals $n_F = 14385$. -/
theorem table1_stageTwoThreshold_step3 :
    (table1Catalog 1).stageTwoThreshold {prodF} = 14385 := by
  rw [ProductCatalog.stageTwoThreshold_def, stageTwoThreshold_def,
    Finset.sum_singleton, Finset.sum_singleton]
  norm_num [table1Catalog, prodF]

/-- Product F is selected for Rank 3 on the remaining singleton $\{F\}$. -/
theorem table1_stageTwoShortlist_step3 :
    (table1Catalog 1).stageTwoShortlist {prodF} = {prodF} := by
  ext k
  rw [ProductCatalog.mem_stageTwoShortlist, table1_stageTwoThreshold_step3]
  fin_cases k <;>
    norm_num [table1Catalog, prodA, prodB, prodC, prodD, prodE, prodF, prodG, prodH, prodI, prodJ]

/-- Running the general `iterativeStageTwoSelect` algorithm from `Shortlisting` on the Table 1
Stage 1 shortlist $\{A, B, F\}$ produces the exact Section 2 ranking `[prodA, prodB, prodF]`. -/
theorem table1_iterativeStageTwoSelect :
    let C := table1Catalog 1
    iterativeStageTwoSelect {prodA, prodB, prodF} C.price C.purchaseProb C.reviewCount =
      [prodA, prodB, prodF] := by
  intro C
  have hs1 : ({prodA, prodB, prodF} : Finset (Fin 10)) \ {prodA} = {prodB, prodF} := by decide
  have hs2 : ({prodB, prodF} : Finset (Fin 10)) \ {prodB} = {prodF} := by decide
  have hs3 : ({prodF} : Finset (Fin 10)) \ {prodF} = ∅ := by decide
  have h1 : stageTwoShortlist ({prodA, prodB, prodF} : Finset (Fin 10)) C.price C.reviewCount =
      {prodA} := by
    rw [← ProductCatalog.stageTwoShortlist_def]
    exact table1_stageTwoShortlist_step1
  have h2 : stageTwoShortlist ({prodB, prodF} : Finset (Fin 10)) C.price C.reviewCount =
      {prodB} := by
    rw [← ProductCatalog.stageTwoShortlist_def]
    exact table1_stageTwoShortlist_step2
  have h3 : stageTwoShortlist ({prodF} : Finset (Fin 10)) C.price C.reviewCount =
      {prodF} := by
    rw [← ProductCatalog.stageTwoShortlist_def]
    exact table1_stageTwoShortlist_step3
  rw [iterativeStageTwoSelect_singleton_shortlist h1, hs1,
    iterativeStageTwoSelect_singleton_shortlist h2, hs2,
    iterativeStageTwoSelect_singleton_shortlist h3, hs3,
    iterativeStageTwoSelect_empty]

/-- The competitive three-slot ranking `A-B-F` derived by the two-stage assortment algorithm. -/
def competitiveRankingABF : ℕ → Fin 10
  | 0 => prodA
  | 1 => prodB
  | _ => prodF

/-- The collusive three-slot ranking `A-D-F` obtained by replacing Product B in the middle slot
with the low-ranked Product D ($n_D = 95$, $p_D = 229$, $\lambda_D = 0.10$). -/
def collusiveRankingADF : ℕ → Fin 10
  | 0 => prodA
  | 1 => prodD
  | _ => prodF

/-- Under the competitive ranking `A-B-F`, the unconditional purchase probability of Product F in
the third slot (0-indexed slot `2`) equals $(1 - 0.95)(1 - 0.85) \times 0.75 = 9 / 1600 =
0.005625$. -/
theorem table1_slotPurchaseProb_ABF_two :
    (table1Catalog 1).slotPurchaseProb competitiveRankingABF 2 = 9 / 1600 := by
  rw [ProductCatalog.slotPurchaseProb_def, slotPurchaseProb_two]
  norm_num [table1Catalog, competitiveRankingABF, prodA, prodB, prodF]

/-- Under the collusive ranking `A-D-F`, the unconditional purchase probability of Product F in the
third slot (0-indexed slot `2`) equals $(1 - 0.95)(1 - 0.10) \times 0.75 = 27 / 800 = 0.03375$. -/
theorem table1_slotPurchaseProb_ADF_two :
    (table1Catalog 1).slotPurchaseProb collusiveRankingADF 2 = 27 / 800 := by
  rw [ProductCatalog.slotPurchaseProb_def, slotPurchaseProb_two]
  norm_num [table1Catalog, collusiveRankingADF, prodA, prodD, prodF]

/-- Replacing Product B by Product D in the middle slot increases the purchase probability of
Product F in the third slot by a factor of six ($0.005625 < 0.03375$). -/
theorem table1_slotPurchaseProb_ABF_lt_ADF :
    (table1Catalog 1).slotPurchaseProb competitiveRankingABF 2 <
      (table1Catalog 1).slotPurchaseProb collusiveRankingADF 2 := by
  rw [table1_slotPurchaseProb_ABF_two, table1_slotPurchaseProb_ADF_two]
  norm_num

/-- Single-slot expected revenue $\lambda_D p_D \omega = 22.9\,\omega$ of Product D in
`table1Catalog ω`. -/
theorem table1_expectedSlotRevenue_prodD (ω : ℝ) :
    (table1Catalog ω).expectedSlotRevenue prodD = (229 / 10) * ω := by
  rw [ProductCatalog.expectedSlotRevenue_def]
  norm_num [table1Catalog, prodD]

/-- Single-slot expected revenue $\lambda_B p_B \omega = 595\,\omega$ of Product B in
`table1Catalog ω`. -/
theorem table1_expectedSlotRevenue_prodB (ω : ℝ) :
    (table1Catalog ω).expectedSlotRevenue prodB = 595 * ω := by
  rw [ProductCatalog.expectedSlotRevenue_def]
  norm_num [table1Catalog, prodB]

/-- Under any positive uniform commission share $\omega > 0$, Product D has strictly smaller
single-slot expected platform revenue than Product B ($22.9\,\omega < 595\,\omega$). -/
theorem table1_expectedSlotRevenue_prodD_lt_prodB {ω : ℝ} (hω : 0 < ω) :
    (table1Catalog ω).expectedSlotRevenue prodD <
      (table1Catalog ω).expectedSlotRevenue prodB := by
  rw [table1_expectedSlotRevenue_prodD, table1_expectedSlotRevenue_prodB]
  linarith

/-- Total three-slot expected platform revenue under the competitive ranking `A-B-F` with fixed
attention span $y = 3$ equals $(1006371 / 1600)\,\omega = 628.981875\,\omega$. -/
theorem table1_expectedRevenueFixed_ABF (ω : ℝ) :
    (table1Catalog ω).expectedRevenueFixed competitiveRankingABF 3 3 =
      (1006371 / 1600) * ω := by
  rw [ProductCatalog.expectedRevenueFixed_three_eq_threeSlotRevenue _ _ (rfl : min 3 3 = 3),
    threeSlotRevenue_def]
  norm_num [table1Catalog, competitiveRankingABF, prodA, prodB, prodF]
  ring

/-- Total three-slot expected platform revenue under the collusive ranking `A-D-F` with fixed
attention span $y = 3$ equals $(487029 / 800)\,\omega = 608.78625\,\omega$. -/
theorem table1_expectedRevenueFixed_ADF (ω : ℝ) :
    (table1Catalog ω).expectedRevenueFixed collusiveRankingADF 3 3 =
      (487029 / 800) * ω := by
  rw [ProductCatalog.expectedRevenueFixed_three_eq_threeSlotRevenue _ _ (rfl : min 3 3 = 3),
    threeSlotRevenue_def]
  norm_num [table1Catalog, collusiveRankingADF, prodA, prodD, prodF]
  ring

/-- For every positive uniform commission share $\omega > 0$, the collusive ranking `A-D-F` earns
strictly lower total expected platform revenue ($608.78625\,\omega$) than the competitive ranking
`A-B-F` ($628.981875\,\omega$). -/
theorem table1_expectedRevenueFixed_ADF_lt_ABF {ω : ℝ} (hω : 0 < ω) :
    (table1Catalog ω).expectedRevenueFixed collusiveRankingADF 3 3 <
      (table1Catalog ω).expectedRevenueFixed competitiveRankingABF 3 3 := by
  rw [table1_expectedRevenueFixed_ADF, table1_expectedRevenueFixed_ABF]
  linarith

/-- Direct instantiation of `ProductCatalog.proposition3_collusive_revenue_lt_of_equal_commission`
on `table1Catalog ω`, confirming that `competitiveRankingABF` vs. `collusiveRankingADF` meets all
general hypotheses of Propositions 2 and 3. -/
theorem table1_collusive_proposition3 {ω : ℝ} (hω : 0 < ω) :
    (table1Catalog ω).slotPurchaseProb competitiveRankingABF 2 <
        (table1Catalog ω).slotPurchaseProb collusiveRankingADF 2 ∧
      (table1Catalog ω).expectedRevenueFixed collusiveRankingADF 3 3 <
        (table1Catalog ω).expectedRevenueFixed competitiveRankingABF 3 3 := by
  refine (table1Catalog ω).proposition3_collusive_revenue_lt_of_equal_commission
    competitiveRankingABF collusiveRankingADF (rfl : min 3 3 = 3) rfl rfl hω (fun _ ↦ rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [table1Catalog, competitiveRankingABF, collusiveRankingADF,
    prodA, prodB, prodD, prodF]

/-- Joint intended-domain non-vacuity witness on the 10-product e-commerce dataset
`table1Catalog 1`: all standing parameter bounds ($n_k > 0$, $\bar{q}_k \in [3, 5]$,
$p_k \in [209, 700]$, $\lambda_k \in (0, 1)$, $\omega_k = 1$), the Stage 1 shortlist
$\{A, B, F\}$ and Stage 1 ranking `[F, A, B]`, the iterative Stage 2 shortlists and
`iterativeStageTwoSelect` execution yielding `[prodA, prodB, prodF]`, the six-fold third-slot
purchase probability boost for Product F under `A-D-F`, and the strict expected revenue loss under
`A-D-F` hold simultaneously. -/
theorem table1_joint_nonvacuity :
    let C := table1Catalog 1
    (∀ k : Fin 10,
      0 < C.reviewCount k ∧
        3 ≤ C.avgRating k ∧ C.avgRating k ≤ 5 ∧
        209 ≤ C.price k ∧ C.price k ≤ 700 ∧
        0 < C.purchaseProb k ∧ C.purchaseProb k < 1 ∧
        C.commissionShare k = 1) ∧
    C.stageOneShortlist Finset.univ = {prodA, prodB, prodF} ∧
    IsStageOneRanked Finset.univ C.avgRating C.reviewCount [prodF, prodA, prodB] ∧
    C.stageTwoShortlist {prodA, prodB, prodF} = {prodA} ∧
    C.stageTwoShortlist {prodB, prodF} = {prodB} ∧
    C.stageTwoShortlist {prodF} = {prodF} ∧
    iterativeStageTwoSelect {prodA, prodB, prodF} C.price C.purchaseProb C.reviewCount =
      [prodA, prodB, prodF] ∧
    (0 < C.purchaseProb prodD ∧
      C.purchaseProb prodD < C.purchaseProb prodF ∧
      C.purchaseProb prodF < C.purchaseProb prodB ∧
      C.purchaseProb prodB < C.purchaseProb prodA ∧
      C.purchaseProb prodA < 1) ∧
    C.slotPurchaseProb competitiveRankingABF 2 <
      C.slotPurchaseProb collusiveRankingADF 2 ∧
    C.expectedSlotRevenue prodD < C.expectedSlotRevenue prodB ∧
    C.expectedRevenueFixed collusiveRankingADF 3 3 <
      C.expectedRevenueFixed competitiveRankingABF 3 3 := by
  refine ⟨?_, table1_stageOneShortlist, table1_isStageOneRanked,
    table1_stageTwoShortlist_step1, table1_stageTwoShortlist_step2,
    table1_stageTwoShortlist_step3, table1_iterativeStageTwoSelect, ?_,
    table1_slotPurchaseProb_ABF_lt_ADF,
    table1_expectedSlotRevenue_prodD_lt_prodB zero_lt_one,
    table1_expectedRevenueFixed_ADF_lt_ABF zero_lt_one⟩
  · intro k
    refine ⟨table1Catalog_reviewCount_pos k,
      (table1Catalog_avgRating_bounds k).1, (table1Catalog_avgRating_bounds k).2,
      (table1Catalog_price_bounds k).1, (table1Catalog_price_bounds k).2,
      (table1Catalog_purchaseProb_bounds k).1, (table1Catalog_purchaseProb_bounds k).2, rfl⟩
  · norm_num [table1Catalog, prodA, prodB, prodD, prodF]

end Papers.arxiv_2307_09479
