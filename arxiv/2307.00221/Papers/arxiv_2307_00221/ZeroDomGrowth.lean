module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.BitPairInterleave

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential Growth of $0$-$m$-Dominant Sequences and Table I Refutation

This module formalizes the exact linear recurrence, characteristic polynomial, growth base
$\mu_3$, asymptotic rates, and general exponential upper bounds for $0$-$m$-dominant binary
sequences $S_0(m, n)$ (and $S_{\mathrm{TC}}(m, n)$) from Section III (`\label{sec-3}`, Table I
`\label{tm}`, lines 158–181) of `main.tex` using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_00221.zeroDomThreeCharPoly`,
  `Papers.arxiv_2307_00221.zeroDomThreeGrowthBase`,
  `Papers.arxiv_2307_00221.zeroDomThreeGrowthBase_bounds`,
  `Papers.arxiv_2307_00221.one_add_logb_zeroDomThreeGrowthBase_bounds`
* `Papers.arxiv_2307_00221.card_zeroDominantSet_three_rec`,
  `Papers.arxiv_2307_00221.card_zeroDominantSet_three_bounds`,
  `Papers.arxiv_2307_00221.tendsto_logb_card_zeroDominantSet_three`,
  `Papers.arxiv_2307_00221.tendsto_logb_card_tcDominantSet_three`
* `Papers.arxiv_2307_00221.card_zeroDominantSet_five_le`,
  `Papers.arxiv_2307_00221.card_zeroDominantSet_seven_le`,
  `Papers.arxiv_2307_00221.card_zeroDominantSet_nine_le`,
  `Papers.arxiv_2307_00221.card_zeroDominantSet_eleven_le`
* `Papers.arxiv_2307_00221.card_zeroDominantSet_three_lt_tableI`,
  `Papers.arxiv_2307_00221.tableI_three_refuted`,
  `Papers.arxiv_2307_00221.tableI_five_refuted`,
  `Papers.arxiv_2307_00221.tableI_seven_refuted`,
  `Papers.arxiv_2307_00221.tableI_nine_refuted`,
  `Papers.arxiv_2307_00221.tableI_eleven_refuted`

## Source correspondence

* Section III (`\label{TC-3}`, Table I `\label{tm}`, lines 158–181): exact growth base $\mu_3$,
  $m = 3$ recurrence, asymptotic rates for $S_0(3, n)$ and $S_{\mathrm{TC}}(3, n)$, and upper
  bounds refuting the Table I claims $|S_0(m, n)| \approx \rho_m^n$ for $m \in \{3, 5, 7, 9, 11\}$.

## Formalization Notes

* `main.tex:167–181` (Lemma 2 `\label{TC-3}` and Table I `\label{tm}`): claims $|S_0(m, n)|$
  grows like $\rho_m^n$ for $\rho_m \in \{1.5515, 1.6980, 1.7698, 1.8131, 1.8423\}$ ($m = 3, 5, 7,
  9, 11$). Those values approximate $1 + \log_2 \mu_m$ (the rate of $S_{\mathrm{TC}}(m, n)$), not
  $\mu_m$; for each $m$, $|S_0(m, n)| / \rho_m^n \to 0$
  (`tableI_three_refuted`–`tableI_eleven_refuted`).
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Part 1: Characteristic Polynomial, Root $\mu_3$, and Numerical Brackets -/

/-- Characteristic polynomial $x^3 - x^2 - 1$ governing the growth of $|S_0(3, n)|$. -/
def zeroDomThreeCharPoly (x : ℝ) : ℝ := x ^ 3 - x ^ 2 - 1

theorem zeroDomThreeCharPoly_def (x : ℝ) :
    zeroDomThreeCharPoly x = x ^ 3 - x ^ 2 - 1 := by rfl

/-- On $[0, 1]$, `zeroDomThreeCharPoly` is strictly negative. -/
theorem zeroDomThreeCharPoly_neg_of_nonneg_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    zeroDomThreeCharPoly x < 0 := by
  rw [zeroDomThreeCharPoly_def]
  linarith [pow_le_pow_of_le_one hx0 hx1 (by omega : 2 ≤ 3)]

private lemma zeroDomThreeCharPoly_div_pow_eq {x : ℝ} (hx : x ≠ 0) :
    zeroDomThreeCharPoly x / x ^ 3 = 1 - x⁻¹ - (x⁻¹) ^ 3 := by
  rw [zeroDomThreeCharPoly_def]
  field_simp

/-- The normalized characteristic function $x \mapsto (x^3 - x^2 - 1) / x^3 = 1 - x^{-1} - x^{-3}$
is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_zeroDomThreeCharPoly_div_pow :
    StrictMonoOn (fun x : ℝ ↦ zeroDomThreeCharPoly x / x ^ 3) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  rw [zeroDomThreeCharPoly_div_pow_eq hx0.ne', zeroDomThreeCharPoly_div_pow_eq hy0.ne']
  have hinv : y⁻¹ < x⁻¹ := (inv_lt_inv₀ hy0 hx0).mpr hxy
  have hinv3 : (y⁻¹) ^ 3 < (x⁻¹) ^ 3 :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr hy0.le) (by norm_num)
  linarith

private lemma exists_root_zeroDomThreeCharPoly :
    ∃ μ : ℝ, 1 < μ ∧ μ < 2 ∧ zeroDomThreeCharPoly μ = 0 := by
  have hcont : ContinuousOn zeroDomThreeCharPoly (Set.Icc 1 2) :=
    (((continuous_pow 3).sub (continuous_pow 2)).sub continuous_const).continuousOn
  have h1 : zeroDomThreeCharPoly 1 < 0 := by rw [zeroDomThreeCharPoly_def]; norm_num
  have h2 : 0 < zeroDomThreeCharPoly 2 := by rw [zeroDomThreeCharPoly_def]; norm_num
  obtain ⟨μ, ⟨hμ1, hμ2⟩, hμ0⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h1, h2⟩
  exact ⟨μ, hμ1, hμ2, hμ0⟩

/-- `zeroDomThreeCharPoly` has a unique positive real root. -/
theorem existsUnique_pos_root_zeroDomThreeCharPoly :
    ∃! μ : ℝ, 0 < μ ∧ zeroDomThreeCharPoly μ = 0 := by
  obtain ⟨μ, hμ1, _, hμ0⟩ := exists_root_zeroDomThreeCharPoly
  refine ⟨μ, ⟨by linarith, hμ0⟩, fun y ⟨hy0, hy_root⟩ ↦ ?_⟩
  have heq : zeroDomThreeCharPoly y / y ^ 3 = zeroDomThreeCharPoly μ / μ ^ 3 := by
    rw [hy_root, hμ0, zero_div, zero_div]
  exact strictMonoOn_zeroDomThreeCharPoly_div_pow.injOn hy0 (by change (0 : ℝ) < μ; linarith) heq

/-- The unique positive real root $\mu_3 \in (1, 2)$ of $x^3 - x^2 - 1$. -/
noncomputable def zeroDomThreeGrowthBase : ℝ :=
  Classical.choose exists_root_zeroDomThreeCharPoly

/-- Specification of `zeroDomThreeGrowthBase`: $1 < \mu_3 < 2$ and $\mu_3^3 - \mu_3^2 - 1 = 0$. -/
theorem zeroDomThreeGrowthBase_spec :
    1 < zeroDomThreeGrowthBase ∧ zeroDomThreeGrowthBase < 2 ∧
      zeroDomThreeCharPoly zeroDomThreeGrowthBase = 0 :=
  Classical.choose_spec exists_root_zeroDomThreeCharPoly

/-- `zeroDomThreeGrowthBase` is the largest real root of `zeroDomThreeCharPoly`. -/
theorem isGreatest_zeroDomThreeGrowthBase :
    IsGreatest {r : ℝ | zeroDomThreeCharPoly r = 0} zeroDomThreeGrowthBase := by
  obtain ⟨hμ1, _, hμ0⟩ := zeroDomThreeGrowthBase_spec
  refine ⟨hμ0, fun r hr ↦ ?_⟩
  by_cases hr0 : 0 < r
  · obtain ⟨_, _, huniq⟩ := existsUnique_pos_root_zeroDomThreeCharPoly
    rw [huniq r ⟨hr0, hr⟩, huniq zeroDomThreeGrowthBase ⟨by linarith, hμ0⟩]
  · linarith [not_lt.mp hr0]

private lemma zeroDomThreeGrowthBase_pow_three :
    zeroDomThreeGrowthBase ^ 3 = zeroDomThreeGrowthBase ^ 2 + 1 := by
  have hroot := zeroDomThreeGrowthBase_spec.2.2
  rw [zeroDomThreeCharPoly_def] at hroot
  linarith

/-- Rational bracket $1.46555 < \mu_3 < 1.4656$ for $\mu_3 \approx 1.465571231877$. -/
theorem zeroDomThreeGrowthBase_bounds :
    (1.46555 : ℝ) < zeroDomThreeGrowthBase ∧ zeroDomThreeGrowthBase < 1.4656 := by
  have hspec := zeroDomThreeGrowthBase_spec
  have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith
  have hmono := strictMonoOn_zeroDomThreeCharPoly_div_pow
  have hfμ : zeroDomThreeCharPoly zeroDomThreeGrowthBase / zeroDomThreeGrowthBase ^ 3 = 0 := by
    rw [hspec.2.2, zero_div]
  have hneg : zeroDomThreeCharPoly 1.46555 < 0 := by rw [zeroDomThreeCharPoly_def]; norm_num
  have hpos : 0 < zeroDomThreeCharPoly 1.4656 := by rw [zeroDomThreeCharPoly_def]; norm_num
  constructor
  · by_contra hle
    have hdiv : zeroDomThreeCharPoly zeroDomThreeGrowthBase / zeroDomThreeGrowthBase ^ 3 ≤
        zeroDomThreeCharPoly 1.46555 / (1.46555 : ℝ) ^ 3 :=
      (hmono.le_iff_le hμ_pos (by norm_num : (0 : ℝ) < 1.46555)).mpr (not_lt.mp hle)
    rw [hfμ] at hdiv
    linarith [div_neg_of_neg_of_pos hneg (by positivity : (0 : ℝ) < (1.46555 : ℝ) ^ 3)]
  · by_contra hle
    have hdiv : zeroDomThreeCharPoly 1.4656 / (1.4656 : ℝ) ^ 3 ≤
        zeroDomThreeCharPoly zeroDomThreeGrowthBase / zeroDomThreeGrowthBase ^ 3 :=
      (hmono.le_iff_le (by norm_num : (0 : ℝ) < 1.4656) hμ_pos).mpr (not_lt.mp hle)
    rw [hfμ] at hdiv
    linarith [div_pos hpos (by positivity : (0 : ℝ) < (1.4656 : ℝ) ^ 3)]

/-- Rational bracket $1.5514 < 1 + \log_2 \mu_3 < 1.5515$, showing that the Table I value
`1.5515` approximates $1 + \log_2 \mu_3$ (the asymptotic rate of $S_{\mathrm{TC}}(3, n)$). -/
theorem one_add_logb_zeroDomThreeGrowthBase_bounds :
    (1.5514 : ℝ) < 1 + Real.logb 2 zeroDomThreeGrowthBase ∧
      1 + Real.logb 2 zeroDomThreeGrowthBase < 1.5515 := by
  obtain ⟨hlo, hhi⟩ := zeroDomThreeGrowthBase_bounds
  have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_lo : (2 : ℝ) ^ 59 < zeroDomThreeGrowthBase ^ 107 :=
    (by norm_num : (2 : ℝ) ^ 59 < (1.46555 : ℝ) ^ 107).trans
      (pow_lt_pow_left₀ hlo (by norm_num) (by norm_num))
  have hpow_hi : zeroDomThreeGrowthBase ^ 301 < (2 : ℝ) ^ 166 := by
    have hnum : (1.4656 : ℝ) ^ 200 * (1.4656 : ℝ) ^ 101 < (2 : ℝ) ^ 166 := by norm_num
    rw [← pow_add] at hnum
    exact (pow_lt_pow_left₀ hhi hμ_pos.le (by norm_num)).trans hnum
  have hlog_lo : 59 * Real.log 2 < 107 * Real.log zeroDomThreeGrowthBase := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow_lo
  have hlog_hi : 301 * Real.log zeroDomThreeGrowthBase < 166 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow_hi
  have hlogb_lo : (0.5514 : ℝ) < Real.logb 2 zeroDomThreeGrowthBase := by
    rw [Real.logb, lt_div_iff₀ hlog2]; linarith
  have hlogb_hi : Real.logb 2 zeroDomThreeGrowthBase < (0.5515 : ℝ) := by
    rw [Real.logb, div_lt_iff₀ hlog2]; linarith
  exact ⟨by linarith, by linarith⟩

/-! ### Exact $m = 3$ Counts, Linear Recurrence, and Asymptotics -/

private lemma zeroWeight_fin_three_gt_iff (w : Fin 3 → ZMod 2) :
    3 < 2 * zeroWeight w ↔
      (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 2 = 0) ∨ (w 1 = 0 ∧ w 2 = 0) := by
  rw [zeroWeight_eq_sum, Fin.sum_univ_three]
  have h : ∀ a b c : ZMod 2,
      3 < 2 * ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
        (if c = 0 then 1 else 0)) ↔
        (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by decide
  exact h (w 0) (w 1) (w 2)

private lemma isZeroDominant_three_iff {n : ℕ} (x : Fin n → ZMod 2) :
    IsZeroDominant 3 x ↔
      ∀ (p : ℕ) (hp : p + 3 ≤ n),
        (x ⟨p, by omega⟩ = 0 ∧ x ⟨p + 1, by omega⟩ = 0) ∨
        (x ⟨p, by omega⟩ = 0 ∧ x ⟨p + 2, by omega⟩ = 0) ∨
        (x ⟨p + 1, by omega⟩ = 0 ∧ x ⟨p + 2, by omega⟩ = 0) := by
  rw [isZeroDominant_iff_mul]
  refine forall₂_congr fun p hp ↦ ?_
  rw [zeroWeight_fin_three_gt_iff]
  have h0 : (0 : Fin 3).val = 0 := rfl
  have h1 : (1 : Fin 3).val = 1 := rfl
  have h2 : (2 : Fin 3).val = 2 := rfl
  simp only [subword_apply, h0, h1, h2, add_zero]

private def computableZeroDomThreeCard (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦
    ∀ p : Fin (n + 1), if hp : p.val + 3 ≤ n then
      (x ⟨p.val, by omega⟩ = 0 ∧ x ⟨p.val + 1, by omega⟩ = 0) ∨
      (x ⟨p.val, by omega⟩ = 0 ∧ x ⟨p.val + 2, by omega⟩ = 0) ∨
      (x ⟨p.val + 1, by omega⟩ = 0 ∧ x ⟨p.val + 2, by omega⟩ = 0)
    else True)).card

private lemma card_zeroDominantSet_three_eq_computable (n : ℕ) :
    (zeroDominantSet 3 n).card = computableZeroDomThreeCard n := by
  rw [computableZeroDomThreeCard]
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroDominantSet,
    isZeroDominant_three_iff]
  exact ⟨fun h p ↦ by split_ifs with hp; exact h p.val hp,
    fun h p hp ↦ by simpa [hp] using h ⟨p, by omega⟩⟩

/-- Base value $|S_0(3, 0)| = 1$. -/
theorem card_zeroDominantSet_three_zero : (zeroDominantSet 3 0).card = 1 := by
  rw [card_zeroDominantSet_three_eq_computable]; decide

/-- Base value $|S_0(3, 1)| = 2$. -/
theorem card_zeroDominantSet_three_one : (zeroDominantSet 3 1).card = 2 := by
  rw [card_zeroDominantSet_three_eq_computable]; decide

/-- Base value $|S_0(3, 2)| = 4$. -/
theorem card_zeroDominantSet_three_two : (zeroDominantSet 3 2).card = 4 := by
  rw [card_zeroDominantSet_three_eq_computable]; decide

/-- Base value $|S_0(3, 3)| = 4$. -/
theorem card_zeroDominantSet_three_three : (zeroDominantSet 3 3).card = 4 := by
  rw [card_zeroDominantSet_three_eq_computable]; decide

/-- Base value $|S_0(3, 4)| = 6$. -/
theorem card_zeroDominantSet_three_four : (zeroDominantSet 3 4).card = 6 := by
  rw [card_zeroDominantSet_three_eq_computable]; decide

/-- Base value $|S_0(3, 5)| = 9$. -/
theorem card_zeroDominantSet_three_five : (zeroDominantSet 3 5).card = 9 := by
  rw [card_zeroDominantSet_three_eq_computable]; decide

private noncomputable def zeroDomThreeEnd (n : ℕ) (a b : ZMod 2) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact (zeroDominantSet 3 n).filter fun x ↦
    if h : 2 ≤ n then x ⟨n - 2, by omega⟩ = a ∧ x ⟨n - 1, by omega⟩ = b else False

private lemma mem_zeroDomThreeEnd {n : ℕ} (hn : 2 ≤ n) {a b : ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ zeroDomThreeEnd n a b ↔
      IsZeroDominant 3 x ∧ x ⟨n - 2, by omega⟩ = a ∧ x ⟨n - 1, by omega⟩ = b := by
  classical simp [zeroDomThreeEnd, hn, mem_zeroDominantSet]

private lemma card_zeroDominantSet_three_eq_sum_end {n : ℕ} (hn : 2 ≤ n) :
    (zeroDominantSet 3 n).card =
      (zeroDomThreeEnd n 0 0).card + (zeroDomThreeEnd n 0 1).card +
        (zeroDomThreeEnd n 1 0).card + (zeroDomThreeEnd n 1 1).card := by
  let f : (Fin n → ZMod 2) → ZMod 2 × ZMod 2 :=
    fun x ↦ (x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := zeroDominantSet 3 n)
    (t := (Finset.univ : Finset (ZMod 2 × ZMod 2))) (f := f) (fun _ _ ↦ Finset.mem_univ _)
  have hfilt : ∀ p : ZMod 2 × ZMod 2,
      (zeroDominantSet 3 n).filter (fun x ↦ f x = p) = zeroDomThreeEnd n p.1 p.2 := fun p ↦ by
    ext x; simp [mem_zeroDomThreeEnd hn, mem_zeroDominantSet, f, Prod.ext_iff]
  simp_rw [hfilt] at hsum
  rw [hsum, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  simp_rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  ring

private def dropLast {m : ℕ} (x : Fin (m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ x ⟨i.val, by omega⟩

private def appendBit {m : ℕ} (y : Fin m → ZMod 2) (c : ZMod 2) : Fin (m + 1) → ZMod 2 :=
  fun i ↦ if hi : i.val < m then y ⟨i.val, hi⟩ else c

private lemma dropLast_appendBit {m : ℕ} (y : Fin m → ZMod 2) (c : ZMod 2) :
    dropLast (appendBit y c) = y := by
  funext i; simp [dropLast, appendBit, i.isLt]

private lemma appendBit_dropLast {m : ℕ} (x : Fin (m + 1) → ZMod 2) :
    appendBit (dropLast x) (x ⟨m, by omega⟩) = x := by
  funext i
  have hi_lt := i.isLt
  by_cases hi : i.val < m
  · simp [appendBit, dropLast, hi]
  · simp only [appendBit, hi, ↓reduceDIte]
    exact congrArg x (Fin.ext (by dsimp; omega))

private lemma card_zeroDomThreeEnd_succ {m : ℕ} (hm : 2 ≤ m) (b c : ZMod 2)
    (S : Finset (ZMod 2))
    (hS : ∀ a : ZMod 2, a ∈ S ↔ (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0)) :
    (zeroDomThreeEnd (m + 1) b c).card = ∑ a ∈ S, (zeroDomThreeEnd m a b).card := by
  let T : Finset (Fin m → ZMod 2) := S.biUnion fun a ↦ zeroDomThreeEnd m a b
  have hT_card : T.card = ∑ a ∈ S, (zeroDomThreeEnd m a b).card := by
    refine Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ ?_
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [mem_zeroDomThreeEnd hm] at hy1 hy2
    exact hne (hy1.2.1.symm.trans hy2.2.1)
  rw [← hT_card]
  refine Finset.card_bij (fun x _ ↦ dropLast x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun y hy ↦ ?_)
  · rw [mem_zeroDomThreeEnd (by omega)] at hx
    let a : ZMod 2 := x ⟨m - 2, by omega⟩
    have hwin := (isZeroDominant_three_iff x).mp hx.1 (m - 2) (by omega)
    have hm1 : x ⟨m - 2 + 1, by omega⟩ = b :=
      (congrArg x (Fin.ext (by dsimp; omega))).trans hx.2.1
    have hm2 : x ⟨m - 2 + 2, by omega⟩ = c :=
      (congrArg x (Fin.ext (by dsimp; omega))).trans hx.2.2
    rw [hm1, hm2] at hwin
    refine Finset.mem_biUnion.mpr ⟨a, (hS a).mpr hwin, ?_⟩
    rw [mem_zeroDomThreeEnd hm]
    refine ⟨(isZeroDominant_three_iff _).mpr fun p hp ↦ ?_, rfl, ?_⟩
    · simpa [dropLast] using (isZeroDominant_three_iff x).mp hx.1 p (by omega)
    · exact (congrArg x (Fin.ext (by dsimp; omega))).trans hx.2.1
  · rw [mem_zeroDomThreeEnd (by omega)] at hx₁ hx₂
    have hm1 : x₁ ⟨m, by omega⟩ = c := (congrArg x₁ (Fin.ext (by dsimp))).trans hx₁.2.2
    have hm2 : x₂ ⟨m, by omega⟩ = c := (congrArg x₂ (Fin.ext (by dsimp))).trans hx₂.2.2
    rw [← appendBit_dropLast x₁, ← appendBit_dropLast x₂, heq, hm1, hm2]
  · obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hy
    rw [mem_zeroDomThreeEnd hm] at hmem
    refine ⟨appendBit y c, ?_, dropLast_appendBit y c⟩
    rw [mem_zeroDomThreeEnd (by omega)]
    refine ⟨(isZeroDominant_three_iff _).mpr fun p hp ↦ ?_, ?_, by simp [appendBit]⟩
    · by_cases hpm : p + 3 ≤ m
      · have hsub : ∀ (r : ℕ) (hr : r < 3),
            appendBit y c ⟨p + r, by omega⟩ = y ⟨p + r, by omega⟩ := fun r hr ↦ by
          simp [appendBit, show p + r < m by omega]
        have h0 := hsub 0 (by omega); simp only [add_zero] at h0
        rw [h0, hsub 1 (by omega), hsub 2 (by omega)]
        exact (isZeroDominant_three_iff y).mp hmem.1 p hpm
      · have hp_eq : p = m - 2 := by omega
        subst hp_eq
        have h0 : appendBit y c ⟨m - 2, by omega⟩ = a := by
          simp only [appendBit, show m - 2 < m by omega, ↓reduceDIte]; exact hmem.2.1
        have h1 : appendBit y c ⟨m - 2 + 1, by omega⟩ = b := by
          simp only [appendBit, show m - 2 + 1 < m by omega, ↓reduceDIte]
          exact (congrArg y (Fin.ext (by dsimp; omega))).trans hmem.2.2
        have h2 : appendBit y c ⟨m - 2 + 2, by omega⟩ = c := by
          simp [appendBit, show ¬ (m - 2 + 2 < m) by omega]
        rw [h0, h1, h2]
        exact (hS a).mp ha
    · simp only [appendBit, show m + 1 - 2 < m by omega, ↓reduceDIte]
      exact (congrArg y (Fin.ext (by dsimp; omega))).trans hmem.2.2

/-- Exact linear recurrence for $0$-$3$-dominant binary sequences: for every $n \ge 6$,
$|S_0(3, n)| = |S_0(3, n - 1)| + |S_0(3, n - 3)|$. -/
theorem card_zeroDominantSet_three_rec {n : ℕ} (hn : 6 ≤ n) :
    (zeroDominantSet 3 n).card =
      (zeroDominantSet 3 (n - 1)).card + (zeroDominantSet 3 (n - 3)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 3 = k + 3 by omega]
  have hsum6 := card_zeroDominantSet_three_eq_sum_end (n := k + 6) (by omega)
  have hsum5 := card_zeroDominantSet_three_eq_sum_end (n := k + 5) (by omega)
  have hsum3 := card_zeroDominantSet_three_eq_sum_end (n := k + 3) (by omega)
  have h11 : ∀ m, 2 ≤ m → (zeroDomThreeEnd (m + 1) 1 1).card = 0 := fun m hm ↦ by
    rw [card_zeroDomThreeEnd_succ hm 1 1 ∅ (by intro a; revert a; decide), Finset.sum_empty]
  have h00 : ∀ m, 2 ≤ m → (zeroDomThreeEnd (m + 1) 0 0).card =
      (zeroDomThreeEnd m 0 0).card + (zeroDomThreeEnd m 1 0).card := fun m hm ↦ by
    rw [card_zeroDomThreeEnd_succ hm 0 0 {0, 1} (by intro a; revert a; decide),
      Finset.sum_pair (by decide)]
  have h01 : ∀ m, 2 ≤ m → (zeroDomThreeEnd (m + 1) 0 1).card =
      (zeroDomThreeEnd m 0 0).card := fun m hm ↦ by
    rw [card_zeroDomThreeEnd_succ hm 0 1 {0} (by intro a; revert a; decide),
      Finset.sum_singleton]
  have h10 : ∀ m, 2 ≤ m → (zeroDomThreeEnd (m + 1) 1 0).card =
      (zeroDomThreeEnd m 0 1).card := fun m hm ↦ by
    rw [card_zeroDomThreeEnd_succ hm 1 0 {0} (by intro a; revert a; decide),
      Finset.sum_singleton]
  have hn11 := h11 (k + 5) (by omega)
  have hm11 := h11 (k + 4) (by omega)
  have hk11 := h11 (k + 2) (by omega)
  have hn00 := h00 (k + 5) (by omega)
  have hn01 := h01 (k + 5) (by omega)
  have hn10 := h10 (k + 5) (by omega)
  have hm00 := h00 (k + 4) (by omega)
  have hk00 := h00 (k + 3) (by omega)
  have hk10 := h10 (k + 3) (by omega)
  rw [show k + 5 + 1 = k + 6 by omega] at hn11 hn00 hn01 hn10
  rw [show k + 4 + 1 = k + 5 by omega] at hm11 hm00
  rw [show k + 3 + 1 = k + 4 by omega] at hk00 hk10
  rw [show k + 2 + 1 = k + 3 by omega] at hk11
  omega

/-- Exact failure of the linear recurrence at $n = 5$: $|S_0(3, 5)| = 9 \ne 6 + 4$. -/
theorem card_zeroDominantSet_three_five_ne_rec :
    (zeroDominantSet 3 5).card ≠
      (zeroDominantSet 3 4).card + (zeroDominantSet 3 2).card := by
  rw [card_zeroDominantSet_three_five, card_zeroDominantSet_three_four,
    card_zeroDominantSet_three_two]
  decide

/-- Exact cardinality $|S_0(3, 6)| = 13$. -/
theorem card_zeroDominantSet_three_six : (zeroDominantSet 3 6).card = 13 := by
  rw [card_zeroDominantSet_three_rec (by omega), card_zeroDominantSet_three_five,
    card_zeroDominantSet_three_three]

/-- Global exponential envelope $\frac{6}{5} \mu_3^n \le |S_0(3, n)| \le \frac{7}{5} \mu_3^n$
for all $n \ge 3$. -/
theorem card_zeroDominantSet_three_bounds {n : ℕ} (hn : 3 ≤ n) :
    (6 / 5 : ℝ) * zeroDomThreeGrowthBase ^ n ≤ ((zeroDominantSet 3 n).card : ℝ) ∧
      ((zeroDominantSet 3 n).card : ℝ) ≤ (7 / 5 : ℝ) * zeroDomThreeGrowthBase ^ n := by
  obtain ⟨hlo, hhi⟩ := zeroDomThreeGrowthBase_bounds
  have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | rfl | h6
    · rw [card_zeroDominantSet_three_three]; push_cast
      have hp1 := pow_le_pow_left₀ hμ_pos.le hhi.le 3
      have hp2 := pow_le_pow_left₀ (by norm_num) hlo.le 3
      exact ⟨by linarith [(by norm_num : (6 / 5 : ℝ) * (1.4656 : ℝ) ^ 3 ≤ 4)],
        by linarith [(by norm_num : (4 : ℝ) ≤ (7 / 5 : ℝ) * (1.46555 : ℝ) ^ 3)]⟩
    · rw [card_zeroDominantSet_three_four]; push_cast
      have hp1 := pow_le_pow_left₀ hμ_pos.le hhi.le 4
      have hp2 := pow_le_pow_left₀ (by norm_num) hlo.le 4
      exact ⟨by linarith [(by norm_num : (6 / 5 : ℝ) * (1.4656 : ℝ) ^ 4 ≤ 6)],
        by linarith [(by norm_num : (6 : ℝ) ≤ (7 / 5 : ℝ) * (1.46555 : ℝ) ^ 4)]⟩
    · rw [card_zeroDominantSet_three_five]; push_cast
      have hp1 := pow_le_pow_left₀ hμ_pos.le hhi.le 5
      have hp2 := pow_le_pow_left₀ (by norm_num) hlo.le 5
      exact ⟨by linarith [(by norm_num : (6 / 5 : ℝ) * (1.4656 : ℝ) ^ 5 ≤ 9)],
        by linarith [(by norm_num : (9 : ℝ) ≤ (7 / 5 : ℝ) * (1.46555 : ℝ) ^ 5)]⟩
    · have ih1 := ih (n - 1) (by omega) (by omega)
      have ih3 := ih (n - 3) (by omega) (by omega)
      have hrec : ((zeroDominantSet 3 n).card : ℝ) =
          ((zeroDominantSet 3 (n - 1)).card : ℝ) + ((zeroDominantSet 3 (n - 3)).card : ℝ) := by
        exact_mod_cast card_zeroDominantSet_three_rec h6
      have hpow : zeroDomThreeGrowthBase ^ (n - 1) + zeroDomThreeGrowthBase ^ (n - 3) =
          zeroDomThreeGrowthBase ^ n := by
        have hm : (n - 3) + 3 = n := by omega
        rw [show n - 1 = (n - 3) + 2 by omega, pow_add, ← mul_add_one,
          ← zeroDomThreeGrowthBase_pow_three, ← pow_add, hm]
      rw [hrec, ← hpow, mul_add, mul_add]
      exact ⟨by linarith [ih1.1, ih3.1], by linarith [ih1.2, ih3.2]⟩

/-- Exact asymptotic binary entropy rate $\lim_{n \to \infty} \frac{\log_2 |S_0(3, n)|}{n} =
\log_2 \mu_3$. -/
theorem tendsto_logb_card_zeroDominantSet_three :
    Filter.Tendsto (fun n ↦ Real.logb 2 ((zeroDominantSet 3 n).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.logb 2 zeroDomThreeGrowthBase)) := by
  have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith [zeroDomThreeGrowthBase_bounds.1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_mul : ∀ (c : ℝ) (hc : 0 < c) (n : ℕ),
      Real.logb 2 (c * zeroDomThreeGrowthBase ^ n) =
        Real.logb 2 c + (n : ℝ) * Real.logb 2 zeroDomThreeGrowthBase := fun c hc n ↦ by
    rw [Real.logb, Real.log_mul hc.ne' (pow_ne_zero n hμ_pos.ne'), Real.log_pow, Real.logb,
      Real.logb, add_div, mul_div_assoc]
  have hlo_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (6 / 5 : ℝ) / (n : ℝ) + Real.logb 2 zeroDomThreeGrowthBase ≤
        Real.logb 2 ((zeroDominantSet 3 n).card : ℝ) / (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_le := Real.log_le_log (by positivity) (card_zeroDominantSet_three_bounds hn).1
    have hdiv : Real.logb 2 ((6 / 5 : ℝ) * zeroDomThreeGrowthBase ^ n) / (n : ℝ) ≤
        Real.logb 2 ((zeroDominantSet 3 n).card : ℝ) / (n : ℝ) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog_le hlog2.le) hn_pos.le
    rw [hlogb_mul (6 / 5) (by norm_num) n, add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    exact hdiv
  have hhi_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((zeroDominantSet 3 n).card : ℝ) / (n : ℝ) ≤
        Real.logb 2 (7 / 5 : ℝ) / (n : ℝ) + Real.logb 2 zeroDomThreeGrowthBase := by
    refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbds := card_zeroDominantSet_three_bounds hn
    have hc_pos : 0 < ((zeroDominantSet 3 n).card : ℝ) := by
      linarith [(by positivity : (0 : ℝ) < (6 / 5 : ℝ) * zeroDomThreeGrowthBase ^ n), hbds.1]
    have hdiv : Real.logb 2 ((zeroDominantSet 3 n).card : ℝ) / (n : ℝ) ≤
        Real.logb 2 ((7 / 5 : ℝ) * zeroDomThreeGrowthBase ^ n) / (n : ℝ) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.log_le_log hc_pos hbds.2) hlog2.le) hn_pos.le
    rw [hlogb_mul (7 / 5) (by norm_num) n, add_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    exact hdiv
  have hlim : ∀ c : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ c / (n : ℝ) + Real.logb 2 zeroDomThreeGrowthBase)
      Filter.atTop (nhds (Real.logb 2 zeroDomThreeGrowthBase)) := fun c ↦ by
    simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds (x := Real.logb 2 zeroDomThreeGrowthBase))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim (Real.logb 2 (6 / 5))) (hlim (Real.logb 2 (7 / 5))) hlo_ev hhi_ev

/-- Exact asymptotic binary entropy rate $\lim_{n \to \infty} \frac{\log_2 |S_{\mathrm{TC}}(3, n)|}
{n} = 1 + \log_2 \mu_3$. -/
theorem tendsto_logb_card_tcDominantSet_three :
    Filter.Tendsto (fun n ↦ Real.logb 2 ((tcDominantSet 3 n).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 + Real.logb 2 zeroDomThreeGrowthBase)) := by
  have hsum : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((zeroDominantSet 3 n).card : ℝ) / (n : ℝ) + 1)
      Filter.atTop (nhds (Real.logb 2 zeroDomThreeGrowthBase + 1)) :=
    tendsto_logb_card_zeroDominantSet_three.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [add_comm (Real.logb 2 zeroDomThreeGrowthBase) 1] at hsum
  refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcard_pos : (0 : ℝ) < ((zeroDominantSet 3 n).card : ℝ) := by
    exact_mod_cast card_zeroDominantSet_pos (m := 3) (n := n) (by omega)
  have htc : ((tcDominantSet 3 n).card : ℝ) = ((zeroDominantSet 3 n).card : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast card_tcDominantSet_eq 3 n
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [htc, Real.logb, Real.logb, Real.log_mul hcard_pos.ne' (pow_ne_zero n (by norm_num)),
    Real.log_pow, add_div, mul_div_assoc, div_self hlog2, mul_one, add_div,
    div_self hn_pos.ne']

/-! ### Part 2: 3-Chunk Transfer-Matrix Upper Bounds and Table I Refutation -/

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma card_zeroDominantSet_add_le (m N rem : ℕ) :
    (zeroDominantSet m (N + rem)).card ≤ 2 ^ rem * (zeroDominantSet m N).card := by
  let split : (Fin (N + rem) → ZMod 2) → (Fin N → ZMod 2) × (Fin rem → ZMod 2) :=
    fun x ↦ (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨N + j.val, by omega⟩)
  have hsplit_inj : Function.Injective split := by
    intro x y hxy
    funext k
    by_cases hk : k.val < N
    · simpa [split] using congrFun (congrArg Prod.fst hxy) ⟨k.val, hk⟩
    · have h := congrFun (congrArg Prod.snd hxy) ⟨k.val - N, by omega⟩
      simp only [split] at h
      exact (congrArg x (Fin.ext (by dsimp; omega))).symm.trans
        (h.trans (congrArg y (Fin.ext (by dsimp; omega))))
  have himg_sub : (zeroDominantSet m (N + rem)).image split ⊆
      zeroDominantSet m N ×ˢ (Finset.univ : Finset (Fin rem → ZMod 2)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    rw [Finset.mem_product, mem_zeroDominantSet]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_zeroDominantSet, isZeroDominant_iff_mul] at hx
    rw [isZeroDominant_iff_mul]
    intro i hi
    have hsub : subword (fun j : Fin N ↦ x ⟨j.val, by omega⟩) i m hi =
        subword x i m (by omega) := by funext r; simp [subword_apply]
    rw [hsub]; exact hx i (by omega)
  calc (zeroDominantSet m (N + rem)).card
    _ = ((zeroDominantSet m (N + rem)).image split).card :=
        (Finset.card_image_of_injective _ hsplit_inj).symm
    _ ≤ (zeroDominantSet m N ×ˢ (Finset.univ : Finset (Fin rem → ZMod 2))).card :=
        Finset.card_le_card himg_sub
    _ = 2 ^ rem * (zeroDominantSet m N).card := by
        simp [Finset.card_product, Fintype.card_pi, Fintype.card_fin, ZMod.card, mul_comm]

private lemma card_filter_zeroWeight_eq_choose (d c : ℕ) :
    (Finset.univ.filter (fun u : Fin d → ZMod 2 ↦ zeroWeight u = c)).card = Nat.choose d c := by
  conv_rhs =>
    rw [← show (Finset.univ : Finset (Fin d)).card = d from Finset.card_fin d,
      ← Finset.card_powersetCard]
  refine Finset.card_bij (fun u _ ↦ Finset.univ.filter (fun i : Fin d ↦ u i = 0))
    (fun u hu ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_) (fun s hs ↦ ?_)
  · rw [Finset.mem_filter] at hu
    rw [Finset.mem_powersetCard, ← zeroWeight_def]
    exact ⟨Finset.subset_univ _, hu.2⟩
  · funext i
    have hi : u₁ i = 0 ↔ u₂ i = 0 := by simpa using Finset.ext_iff.mp heq i
    rcases zmod2_eq_zero_or_one (u₁ i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (u₂ i) with h2 | h2
    · exact h1.trans h2.symm
    · exact False.elim (one_ne_zero (h2.symm.trans (hi.mp h1)))
    · exact False.elim (one_ne_zero (h1.symm.trans (hi.mpr h2)))
    · exact h1.trans h2.symm
  · rw [Finset.mem_powersetCard] at hs
    let u : Fin d → ZMod 2 := fun i ↦ if i ∈ s then 0 else 1
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ u i = 0) = s := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
      split_ifs with his <;> simp [his, one_ne_zero]
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [zeroWeight_def, hfilt, hs.2]⟩,
      hfilt⟩

private lemma sum_fn_zeroWeight (d : ℕ) (f : ℕ → ℕ) :
    (∑ u : Fin d → ZMod 2, f (zeroWeight u)) =
      ∑ c : Fin (d + 1), Nat.choose d c.val * f c.val := by
  let g : (Fin d → ZMod 2) → Fin (d + 1) :=
    fun u ↦ ⟨zeroWeight u, Nat.lt_succ_of_le (zeroWeight_le d u)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _) (fun u ↦ f (zeroWeight u))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfilt : Finset.univ.filter (fun u : Fin d → ZMod 2 ↦ g u = c) =
      Finset.univ.filter (fun u : Fin d → ZMod 2 ↦ zeroWeight u = c.val) := by
    ext u; simp [g, Fin.ext_iff]
  rw [hfilt]
  have hconst : ∑ u ∈ Finset.univ.filter (fun u : Fin d → ZMod 2 ↦ zeroWeight u = c.val),
      f (zeroWeight u) =
      ∑ _u ∈ Finset.univ.filter (fun u : Fin d → ZMod 2 ↦ zeroWeight u = c.val), f c.val :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_zeroWeight_eq_choose]

private lemma zeroWeight_subword_congr {n : ℕ} (w : Fin n → ZMod 2) {i₁ i₂ l₁ l₂ : ℕ}
    (h1 : i₁ + l₁ ≤ n) (h2 : i₂ + l₂ ≤ n) (hi : i₁ = i₂) (hl : l₁ = l₂) :
    zeroWeight (subword w i₁ l₁ h1) = zeroWeight (subword w i₂ l₂ h2) := by
  subst hi hl; rfl

private lemma zeroWeight_subword_add {n : ℕ} (x : Fin n → ZMod 2) (i a b : ℕ)
    (h : i + (a + b) ≤ n) :
    zeroWeight (subword x i (a + b) h) =
      zeroWeight (subword x i a (by omega)) + zeroWeight (subword x (i + a) b (by omega)) := by
  simp_rw [zeroWeight_eq_sum]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by simp [subword_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [subword_apply, Fin.val_natAdd]
    exact congrArg (fun idx ↦ if x idx = 0 then 1 else 0) (Fin.ext (by dsimp; ring))

private lemma zeroWeight_subword_three {n : ℕ} (x : Fin n → ZMod 2) (i a b c : ℕ)
    (h : i + (a + b + c) ≤ n) :
    zeroWeight (subword x i (a + b + c) h) =
      zeroWeight (subword x i a (by omega)) +
      zeroWeight (subword x (i + a) b (by omega)) +
      zeroWeight (subword x (i + a + b) c (by omega)) := by
  rw [zeroWeight_subword_add x i (a + b) c h, zeroWeight_subword_add x i a b (by omega),
    zeroWeight_subword_congr x (i₁ := i + (a + b)) (i₂ := i + a + b) (l₁ := c) (l₂ := c)
      (by omega) (by omega) (by ring) rfl]

private def sumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i ↦ f i.castSucc) + f (Fin.last n)

private lemma sumFin_eq_sum (n : ℕ) (f : Fin n → ℕ) :
    sumFin n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

private def stepSum (d₁ d₂ d₃ h : ℕ) (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ) (a b : ℕ) : ℕ :=
  sumFin (d₁ + 1) fun c₁ ↦
    sumFin (d₂ + 1) fun c₂ ↦
      sumFin (d₃ + 1) fun c₃ ↦
        if h ≤ a + b + c₁.val ∧ h ≤ b + c₁.val + c₂.val ∧ h ≤ c₁.val + c₂.val + c₃.val then
          Nat.choose d₁ c₁.val * Nat.choose d₂ c₂.val * Nat.choose d₃ c₃.val * v (c₂, c₃)
        else 0

private lemma stepSum_eq_sum (d₁ d₂ d₃ h : ℕ) (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ) (a b : ℕ) :
    stepSum d₁ d₂ d₃ h v a b =
      ∑ c₁ : Fin (d₁ + 1), ∑ c₂ : Fin (d₂ + 1), ∑ c₃ : Fin (d₃ + 1),
        if h ≤ a + b + c₁.val ∧ h ≤ b + c₁.val + c₂.val ∧ h ≤ c₁.val + c₂.val + c₃.val then
          Nat.choose d₁ c₁.val * Nat.choose d₂ c₂.val * Nat.choose d₃ c₃.val * v (c₂, c₃)
        else 0 := by
  rw [stepSum, sumFin_eq_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [sumFin_eq_sum]
  exact Finset.sum_congr rfl fun c₂ _ ↦ sumFin_eq_sum _ _

private def chunkC1 (d₁ d₂ d₃ k t : ℕ) (ht : t < k)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  zeroWeight (subword w (t * (d₁ + d₂ + d₃)) d₁ (by have := Nat.succ_le_of_lt ht; nlinarith))

private def chunkC2 (d₁ d₂ d₃ k t : ℕ) (ht : t < k)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  zeroWeight (subword w (t * (d₁ + d₂ + d₃) + d₁) d₂
    (by have := Nat.succ_le_of_lt ht; nlinarith))

private def chunkC3 (d₁ d₂ d₃ k t : ℕ) (ht : t < k)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  zeroWeight (subword w (t * (d₁ + d₂ + d₃) + d₁ + d₂) d₃
    (by have := Nat.succ_le_of_lt ht; nlinarith))

private lemma chunkC1_eq {d₁ d₂ d₃ k t : ℕ} (ht : t < k)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) {i : ℕ} (hi : i + d₁ ≤ k * (d₁ + d₂ + d₃))
    (hij : i = t * (d₁ + d₂ + d₃)) :
    zeroWeight (subword w i d₁ hi) = chunkC1 d₁ d₂ d₃ k t ht w := by subst hij; rfl

private lemma chunkC2_eq {d₁ d₂ d₃ k t : ℕ} (ht : t < k)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) {i : ℕ} (hi : i + d₂ ≤ k * (d₁ + d₂ + d₃))
    (hij : i = t * (d₁ + d₂ + d₃) + d₁) :
    zeroWeight (subword w i d₂ hi) = chunkC2 d₁ d₂ d₃ k t ht w := by subst hij; rfl

private lemma chunkC3_eq {d₁ d₂ d₃ k t : ℕ} (ht : t < k)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) {i : ℕ} (hi : i + d₃ ≤ k * (d₁ + d₂ + d₃))
    (hij : i = t * (d₁ + d₂ + d₃) + d₁ + d₂) :
    zeroWeight (subword w i d₃ hi) = chunkC3 d₁ d₂ d₃ k t ht w := by subst hij; rfl

private def prev2 (d₁ d₂ d₃ k t : ℕ) (ht : t < k) (a : ℕ)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  match t with
  | 0 => a
  | t' + 1 => chunkC2 d₁ d₂ d₃ k t' (by omega) w

private def prev3 (d₁ d₂ d₃ k t : ℕ) (ht : t < k) (b : ℕ)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  match t with
  | 0 => b
  | t' + 1 => chunkC3 d₁ d₂ d₃ k t' (by omega) w

private def last2 (d₁ d₂ d₃ k a : ℕ) (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  match k with
  | 0 => a
  | k' + 1 => chunkC2 d₁ d₂ d₃ (k' + 1) k' (by omega) w

private def last3 (d₁ d₂ d₃ k b : ℕ) (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : ℕ :=
  match k with
  | 0 => b
  | k' + 1 => chunkC3 d₁ d₂ d₃ (k' + 1) k' (by omega) w

private def IsValidChain (d₁ d₂ d₃ h k a b : ℕ)
    (w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) : Prop :=
  ∀ t (ht : t < k),
    h ≤ prev2 d₁ d₂ d₃ k t ht a w + prev3 d₁ d₂ d₃ k t ht b w + chunkC1 d₁ d₂ d₃ k t ht w ∧
    h ≤ prev3 d₁ d₂ d₃ k t ht b w + chunkC1 d₁ d₂ d₃ k t ht w + chunkC2 d₁ d₂ d₃ k t ht w ∧
    h ≤ chunkC1 d₁ d₂ d₃ k t ht w + chunkC2 d₁ d₂ d₃ k t ht w + chunkC3 d₁ d₂ d₃ k t ht w

private lemma isValidChain_of_mem_zeroDominantSet {d₁ d₂ d₃ h k : ℕ}
    (hm_odd : Odd (d₁ + d₂ + d₃)) (hh : h = (d₁ + d₂ + d₃ + 1) / 2)
    {w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2} (hw : w ∈ zeroDominantSet (d₁ + d₂ + d₃) _) :
    IsValidChain d₁ d₂ d₃ h k d₂ d₃ w := by
  rw [mem_zeroDominantSet, isZeroDominant_iff_mul] at hw
  have hge_h : ∀ (i : ℕ) (hi : i + (d₁ + d₂ + d₃) ≤ k * (d₁ + d₂ + d₃)),
      h ≤ zeroWeight (subword w i (d₁ + d₂ + d₃) hi) := fun i hi ↦ by
    have hlt := hw i hi
    rcases hm_odd with ⟨q, hq⟩
    omega
  intro t ht
  have ht1 : t + 1 ≤ k := Nat.succ_le_of_lt ht
  have hblock : h ≤ chunkC1 d₁ d₂ d₃ k t ht w + chunkC2 d₁ d₂ d₃ k t ht w +
      chunkC3 d₁ d₂ d₃ k t ht w := by
    have hwin := hge_h (t * (d₁ + d₂ + d₃)) (by nlinarith)
    rwa [zeroWeight_subword_three w (t * (d₁ + d₂ + d₃)) d₁ d₂ d₃ (by nlinarith),
      chunkC1_eq ht w _ rfl, chunkC2_eq ht w _ rfl, chunkC3_eq ht w _ rfl] at hwin
  rcases t with _ | t'
  · have hc2 : chunkC2 d₁ d₂ d₃ k 0 ht w ≤ d₂ := zeroWeight_le d₂ _
    have hc3 : chunkC3 d₁ d₂ d₃ k 0 ht w ≤ d₃ := zeroWeight_le d₃ _
    exact ⟨by dsimp [prev2, prev3]; omega, by dsimp [prev3]; omega, hblock⟩
  · have ht2 : t' + 2 ≤ k := Nat.succ_le_of_lt ht
    have hwin1 : h ≤ chunkC2 d₁ d₂ d₃ k t' (by omega) w + chunkC3 d₁ d₂ d₃ k t' (by omega) w +
        chunkC1 d₁ d₂ d₃ k (t' + 1) ht w := by
      have hsub := hge_h (t' * (d₁ + d₂ + d₃) + d₁) (by nlinarith)
      rw [zeroWeight_subword_congr w (i₁ := t' * (d₁ + d₂ + d₃) + d₁)
        (i₂ := t' * (d₁ + d₂ + d₃) + d₁) (l₁ := d₁ + d₂ + d₃) (l₂ := d₂ + d₃ + d₁)
        (by nlinarith) (by nlinarith) rfl (by ring),
        zeroWeight_subword_three w (t' * (d₁ + d₂ + d₃) + d₁) d₂ d₃ d₁ (by nlinarith),
        chunkC2_eq (t := t') (by omega) w _ rfl, chunkC3_eq (t := t') (by omega) w _ (by ring),
        chunkC1_eq (t := t' + 1) ht w _ (by ring)] at hsub
      exact hsub
    have hwin2 : h ≤ chunkC3 d₁ d₂ d₃ k t' (by omega) w + chunkC1 d₁ d₂ d₃ k (t' + 1) ht w +
        chunkC2 d₁ d₂ d₃ k (t' + 1) ht w := by
      have hsub := hge_h (t' * (d₁ + d₂ + d₃) + d₁ + d₂) (by nlinarith)
      rw [zeroWeight_subword_congr w (i₁ := t' * (d₁ + d₂ + d₃) + d₁ + d₂)
        (i₂ := t' * (d₁ + d₂ + d₃) + d₁ + d₂) (l₁ := d₁ + d₂ + d₃) (l₂ := d₃ + d₁ + d₂)
        (by nlinarith) (by nlinarith) rfl (by ring),
        zeroWeight_subword_three w (t' * (d₁ + d₂ + d₃) + d₁ + d₂) d₃ d₁ d₂ (by nlinarith),
        chunkC3_eq (t := t') (by omega) w _ rfl, chunkC1_eq (t := t' + 1) ht w _ (by ring),
        chunkC2_eq (t := t' + 1) ht w _ (by ring)] at hsub
      exact hsub
    exact ⟨hwin1, hwin2, hblock⟩

private def splitBlockEquiv (d₁ d₂ d₃ k : ℕ) :
    (Fin ((k + 1) * (d₁ + d₂ + d₃)) → ZMod 2) ≃
      (Fin d₁ → ZMod 2) × (Fin d₂ → ZMod 2) × (Fin d₃ → ZMod 2) ×
        (Fin (k * (d₁ + d₂ + d₃)) → ZMod 2) where
  toFun w :=
    (subword w 0 d₁ (by rw [Nat.succ_mul]; omega),
     subword w d₁ d₂ (by rw [Nat.succ_mul]; omega),
     subword w (d₁ + d₂) d₃ (by rw [Nat.succ_mul]; omega),
     subword w (d₁ + d₂ + d₃) (k * (d₁ + d₂ + d₃)) (by rw [Nat.succ_mul]; omega))
  invFun p i :=
    if h1 : i.val < d₁ then p.1 ⟨i.val, h1⟩
    else if h2 : i.val < d₁ + d₂ then p.2.1 ⟨i.val - d₁, by omega⟩
    else if h3 : i.val < d₁ + d₂ + d₃ then p.2.2.1 ⟨i.val - (d₁ + d₂), by omega⟩
    else p.2.2.2 ⟨i.val - (d₁ + d₂ + d₃), by
      have hi : i.val < k * (d₁ + d₂ + d₃) + (d₁ + d₂ + d₃) := by
        simpa [Nat.succ_mul] using i.isLt
      omega⟩
  left_inv w := by
    funext i
    dsimp only
    split_ifs <;> simp only [subword_apply] <;> exact congrArg w (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨u₁, u₂, u₃, w'⟩
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · simp [subword_apply, i.isLt]
    · have hi := i.isLt
      simp [subword_apply, show ¬ (d₁ + i.val < d₁) by omega, show d₁ + i.val < d₁ + d₂ by omega]
    · have hi := i.isLt
      simp [subword_apply, show ¬ (d₁ + d₂ + i.val < d₁) by omega,
        show ¬ (d₁ + d₂ + i.val < d₁ + d₂) by omega, show d₁ + d₂ + i.val < d₁ + d₂ + d₃ by omega]
    · simp [subword_apply, show ¬ (d₁ + d₂ + d₃ + i.val < d₁) by omega,
        show ¬ (d₁ + d₂ + d₃ + i.val < d₁ + d₂) by omega,
        show ¬ (d₁ + d₂ + d₃ + i.val < d₁ + d₂ + d₃) by omega]

private lemma chunk_shift_splitBlock {d₁ d₂ d₃ k : ℕ}
    (w : Fin ((k + 1) * (d₁ + d₂ + d₃)) → ZMod 2) :
    let p := splitBlockEquiv d₁ d₂ d₃ k w
    (chunkC1 d₁ d₂ d₃ (k + 1) 0 (by omega) w = zeroWeight p.1 ∧
     chunkC2 d₁ d₂ d₃ (k + 1) 0 (by omega) w = zeroWeight p.2.1 ∧
     chunkC3 d₁ d₂ d₃ (k + 1) 0 (by omega) w = zeroWeight p.2.2.1) ∧
    (∀ (t : ℕ) (ht : t < k),
      chunkC1 d₁ d₂ d₃ (k + 1) (t + 1) (by omega) w = chunkC1 d₁ d₂ d₃ k t ht p.2.2.2 ∧
      chunkC2 d₁ d₂ d₃ (k + 1) (t + 1) (by omega) w = chunkC2 d₁ d₂ d₃ k t ht p.2.2.2 ∧
      chunkC3 d₁ d₂ d₃ (k + 1) (t + 1) (by omega) w = chunkC3 d₁ d₂ d₃ k t ht p.2.2.2) := by
  refine ⟨⟨(chunkC1_eq (by omega) w _ (by simp)).symm, (chunkC2_eq (by omega) w _ (by simp)).symm,
    (chunkC3_eq (by omega) w _ (by simp)).symm⟩, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [chunkC1, splitBlockEquiv, Equiv.coe_fn_mk, subword_subword]
    exact zeroWeight_subword_congr _ _ _ (by ring) rfl
  · simp only [chunkC2, splitBlockEquiv, Equiv.coe_fn_mk, subword_subword]
    exact zeroWeight_subword_congr _ _ _ (by ring) rfl
  · simp only [chunkC3, splitBlockEquiv, Equiv.coe_fn_mk, subword_subword]
    exact zeroWeight_subword_congr _ _ _ (by ring) rfl

private lemma isValidChain_succ_iff {d₁ d₂ d₃ h k a b : ℕ}
    (w : Fin ((k + 1) * (d₁ + d₂ + d₃)) → ZMod 2) :
    IsValidChain d₁ d₂ d₃ h (k + 1) a b w ↔
      (h ≤ a + b + zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).1 ∧
       h ≤ b + zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).1 +
         zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.1 ∧
       h ≤ zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).1 +
         zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.1 +
         zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.2.1) ∧
      IsValidChain d₁ d₂ d₃ h k (zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.1)
        (zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.2.1)
        (splitBlockEquiv d₁ d₂ d₃ k w).2.2.2 := by
  obtain ⟨⟨hc1_0, hc2_0, hc3_0⟩, hshift⟩ := chunk_shift_splitBlock w
  constructor
  · intro hvalid
    refine ⟨by simpa [prev2, prev3, hc1_0, hc2_0, hc3_0] using hvalid 0 (by omega), fun t ht ↦ ?_⟩
    obtain ⟨hs1, hs2, hs3⟩ := hshift t ht
    rcases t with _ | t'
    · simpa [prev2, prev3, hc2_0, hc3_0, hs1, hs2, hs3] using hvalid 1 (by omega)
    · obtain ⟨_, ps2, ps3⟩ := hshift t' (by omega)
      simpa [prev2, prev3, ps2, ps3, hs1, hs2, hs3] using hvalid (t' + 2) (by omega)
  · rintro ⟨h0, hrest⟩ t ht
    rcases t with _ | t'
    · simpa [prev2, prev3, hc1_0, hc2_0, hc3_0] using h0
    · obtain ⟨hs1, hs2, hs3⟩ := hshift t' (by omega)
      rcases t' with _ | t''
      · simpa [prev2, prev3, hc2_0, hc3_0, hs1, hs2, hs3] using hrest 0 (by omega)
      · obtain ⟨_, ps2, ps3⟩ := hshift t'' (by omega)
        simpa [prev2, prev3, ps2, ps3, hs1, hs2, hs3] using hrest (t'' + 1) (by omega)

private lemma last_succ_eq {d₁ d₂ d₃ k a b : ℕ}
    (w : Fin ((k + 1) * (d₁ + d₂ + d₃)) → ZMod 2) :
    last2 d₁ d₂ d₃ (k + 1) a w =
        last2 d₁ d₂ d₃ k (zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.1)
          (splitBlockEquiv d₁ d₂ d₃ k w).2.2.2 ∧
      last3 d₁ d₂ d₃ (k + 1) b w =
        last3 d₁ d₂ d₃ k (zeroWeight (splitBlockEquiv d₁ d₂ d₃ k w).2.2.1)
          (splitBlockEquiv d₁ d₂ d₃ k w).2.2.2 := by
  obtain ⟨⟨_, hc2_0, hc3_0⟩, hshift⟩ := chunk_shift_splitBlock w
  rcases k with _ | k'
  · exact ⟨by simpa [last2] using hc2_0, by simpa [last3] using hc3_0⟩
  · obtain ⟨_, hs2, hs3⟩ := hshift k' (by omega)
    exact ⟨by simpa [last2] using hs2, by simpa [last3] using hs3⟩

private lemma last_bounds_of_isValidChain {d₁ d₂ d₃ h k a b : ℕ}
    (ha : a ≤ d₂) (hb : b ≤ d₃) (hab : h ≤ a + b + d₁)
    {w : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2} (hw : IsValidChain d₁ d₂ d₃ h k a b w) :
    last2 d₁ d₂ d₃ k a w ≤ d₂ ∧ last3 d₁ d₂ d₃ k b w ≤ d₃ ∧
      h ≤ last2 d₁ d₂ d₃ k a w + last3 d₁ d₂ d₃ k b w + d₁ := by
  rcases k with _ | k'
  · exact ⟨ha, hb, hab⟩
  · have hk := (hw k' (by omega)).2.2
    have h1 : chunkC1 d₁ d₂ d₃ (k' + 1) k' (by omega) w ≤ d₁ := zeroWeight_le d₁ _
    have h2 : chunkC2 d₁ d₂ d₃ (k' + 1) k' (by omega) w ≤ d₂ := zeroWeight_le d₂ _
    have h3 : chunkC3 d₁ d₂ d₃ (k' + 1) k' (by omega) w ≤ d₃ := zeroWeight_le d₃ _
    exact ⟨by simpa [last2] using h2, by simpa [last3] using h3,
      by dsimp [last2, last3]; omega⟩

private def vNat (d₂ d₃ : ℕ) (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ) (a b : ℕ) : ℕ :=
  if ha : a ≤ d₂ then if hb : b ≤ d₃ then v (⟨a, by omega⟩, ⟨b, by omega⟩) else 0 else 0

private lemma vNat_eq {d₂ d₃ : ℕ} (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ) {a b : ℕ}
    (ha : a ≤ d₂) (hb : b ≤ d₃) :
    vNat d₂ d₃ v a b = v (⟨a, by omega⟩, ⟨b, by omega⟩) := by
  simp [vNat, ha, hb]

private noncomputable def weightedChainSum (d₁ d₂ d₃ h : ℕ)
    (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ) (k a b : ℕ) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (IsValidChain d₁ d₂ d₃ h k a b),
    vNat d₂ d₃ v (last2 d₁ d₂ d₃ k a w) (last3 d₁ d₂ d₃ k b w)

private lemma weightedChainSum_zero {d₁ d₂ d₃ h : ℕ} (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ)
    {a b : ℕ} (ha : a ≤ d₂) (hb : b ≤ d₃) :
    weightedChainSum d₁ d₂ d₃ h v 0 a b = v (⟨a, by omega⟩, ⟨b, by omega⟩) := by
  classical
  rw [weightedChainSum, Finset.sum_filter]
  let w₀ : Fin (0 * (d₁ + d₂ + d₃)) → ZMod 2 := fun _ ↦ 0
  have huniq : (Finset.univ : Finset (Fin (0 * (d₁ + d₂ + d₃)) → ZMod 2)) = {w₀} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact absurd i.isLt (by simp)
  have hvalid : IsValidChain d₁ d₂ d₃ h 0 a b w₀ := fun _ ht ↦ by omega
  simp [huniq, hvalid, last2, last3, vNat_eq v ha hb]

private lemma weightedChainSum_succ (d₁ d₂ d₃ h : ℕ) (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ)
    (k a b : ℕ) :
    weightedChainSum d₁ d₂ d₃ h v (k + 1) a b =
      ∑ c₁ : Fin (d₁ + 1), ∑ c₂ : Fin (d₂ + 1), ∑ c₃ : Fin (d₃ + 1),
        if h ≤ a + b + c₁.val ∧ h ≤ b + c₁.val + c₂.val ∧ h ≤ c₁.val + c₂.val + c₃.val then
          Nat.choose d₁ c₁.val * Nat.choose d₂ c₂.val * Nat.choose d₃ c₃.val *
            weightedChainSum d₁ d₂ d₃ h v k c₂.val c₃.val
        else 0 := by
  classical
  rw [weightedChainSum, Finset.sum_filter]
  let e := splitBlockEquiv d₁ d₂ d₃ k
  rw [Fintype.sum_equiv e _ (fun p ↦
    if (h ≤ a + b + zeroWeight p.1 ∧ h ≤ b + zeroWeight p.1 + zeroWeight p.2.1 ∧
        h ≤ zeroWeight p.1 + zeroWeight p.2.1 + zeroWeight p.2.2.1) ∧
        IsValidChain d₁ d₂ d₃ h k (zeroWeight p.2.1) (zeroWeight p.2.2.1) p.2.2.2 then
      vNat d₂ d₃ v (last2 d₁ d₂ d₃ k (zeroWeight p.2.1) p.2.2.2)
        (last3 d₁ d₂ d₃ k (zeroWeight p.2.2.1) p.2.2.2)
    else 0) (fun w ↦ by
      have hl := last_succ_eq (a := a) (b := b) w
      dsimp only [e]
      rw [isValidChain_succ_iff w, hl.1, hl.2]
      congr 1)]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (u₁ : Fin d₁ → ZMod 2) (u₂ : Fin d₂ → ZMod 2) (u₃ : Fin d₃ → ZMod 2),
      (∑ w' : Fin (k * (d₁ + d₂ + d₃)) → ZMod 2,
        if (h ≤ a + b + zeroWeight u₁ ∧ h ≤ b + zeroWeight u₁ + zeroWeight u₂ ∧
            h ≤ zeroWeight u₁ + zeroWeight u₂ + zeroWeight u₃) ∧
            IsValidChain d₁ d₂ d₃ h k (zeroWeight u₂) (zeroWeight u₃) w' then
          vNat d₂ d₃ v (last2 d₁ d₂ d₃ k (zeroWeight u₂) w')
            (last3 d₁ d₂ d₃ k (zeroWeight u₃) w')
        else 0) =
      if h ≤ a + b + zeroWeight u₁ ∧ h ≤ b + zeroWeight u₁ + zeroWeight u₂ ∧
          h ≤ zeroWeight u₁ + zeroWeight u₂ + zeroWeight u₃ then
        weightedChainSum d₁ d₂ d₃ h v k (zeroWeight u₂) (zeroWeight u₃)
      else 0 := fun u₁ u₂ u₃ ↦ by
    by_cases hc : h ≤ a + b + zeroWeight u₁ ∧ h ≤ b + zeroWeight u₁ + zeroWeight u₂ ∧
        h ≤ zeroWeight u₁ + zeroWeight u₂ + zeroWeight u₃
    · simp only [hc, true_and, ↓reduceIte, weightedChainSum, Finset.sum_filter]
    · simp [hc]
  simp_rw [hinner]
  rw [sum_fn_zeroWeight d₁ fun c₁ ↦ ∑ u₂ : Fin d₂ → ZMod 2, ∑ u₃ : Fin d₃ → ZMod 2,
    if h ≤ a + b + c₁ ∧ h ≤ b + c₁ + zeroWeight u₂ ∧
        h ≤ c₁ + zeroWeight u₂ + zeroWeight u₃ then
      weightedChainSum d₁ d₂ d₃ h v k (zeroWeight u₂) (zeroWeight u₃)
    else 0]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [sum_fn_zeroWeight d₂ fun c₂ ↦ ∑ u₃ : Fin d₃ → ZMod 2,
    if h ≤ a + b + c₁.val ∧ h ≤ b + c₁.val + c₂ ∧
        h ≤ c₁.val + c₂ + zeroWeight u₃ then
      weightedChainSum d₁ d₂ d₃ h v k c₂ (zeroWeight u₃)
    else 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [sum_fn_zeroWeight d₃ fun c₃ ↦
    if h ≤ a + b + c₁.val ∧ h ≤ b + c₁.val + c₂.val ∧
        h ≤ c₁.val + c₂.val + c₃ then
      weightedChainSum d₁ d₂ d₃ h v k c₂.val c₃
    else 0, Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₃ _ ↦ ?_
  split_ifs <;> ring

private lemma mul_tripleSum_ite (k d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → Prop)
    [∀ c₁ c₂ c₃, Decidable (P c₁ c₂ c₃)]
    (f : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℕ) :
    k * (∑ c₁, ∑ c₂, ∑ c₃, if P c₁ c₂ c₃ then f c₁ c₂ c₃ else 0) =
      ∑ c₁, ∑ c₂, ∑ c₃, if P c₁ c₂ c₃ then k * f c₁ c₂ c₃ else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₃ _ ↦ ?_
  split_ifs <;> simp

private lemma weightedChainSum_le_pow {d₁ d₂ d₃ h rNum rDen : ℕ}
    {v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ}
    (hstep : ∀ (a : Fin (d₂ + 1)) (b : Fin (d₃ + 1)), h ≤ a.val + b.val + d₁ →
      rDen ^ (d₁ + d₂ + d₃) * stepSum d₁ d₂ d₃ h v a.val b.val ≤ rNum ^ (d₁ + d₂ + d₃) * v (a, b))
    (k : ℕ) :
    ∀ (a : Fin (d₂ + 1)) (b : Fin (d₃ + 1)), h ≤ a.val + b.val + d₁ →
      rDen ^ (k * (d₁ + d₂ + d₃)) * weightedChainSum d₁ d₂ d₃ h v k a.val b.val ≤
        rNum ^ (k * (d₁ + d₂ + d₃)) * v (a, b) := by
  let m := d₁ + d₂ + d₃
  induction k with
  | zero =>
    intro a b _
    simp only [Nat.zero_mul, pow_zero, one_mul]
    exact (weightedChainSum_zero v (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt)).le
  | succ k ih =>
    intro a b hab
    rw [weightedChainSum_succ, Nat.succ_mul]
    have hpowD : rDen ^ (k * m + m) = rDen ^ m * rDen ^ (k * m) := by rw [pow_add, mul_comm]
    have hpowN : rNum ^ (k * m + m) = rNum ^ (k * m) * rNum ^ m := pow_add _ _ _
    rw [hpowD, hpowN, mul_assoc]
    let P (c₁ : Fin (d₁ + 1)) (c₂ : Fin (d₂ + 1)) (c₃ : Fin (d₃ + 1)) : Prop :=
      h ≤ a.val + b.val + c₁.val ∧ h ≤ b.val + c₁.val + c₂.val ∧ h ≤ c₁.val + c₂.val + c₃.val
    have h1 : rDen ^ (k * m) * (∑ c₁, ∑ c₂, ∑ c₃, if P c₁ c₂ c₃ then
          Nat.choose d₁ c₁.val * Nat.choose d₂ c₂.val * Nat.choose d₃ c₃.val *
            weightedChainSum d₁ d₂ d₃ h v k c₂.val c₃.val else 0) ≤
        rNum ^ (k * m) * stepSum d₁ d₂ d₃ h v a.val b.val := by
      rw [mul_tripleSum_ite, stepSum_eq_sum, mul_tripleSum_ite]
      refine Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        Finset.sum_le_sum fun c₃ _ ↦ ?_
      split_ifs with hc
      · have hc_sum : h ≤ c₂.val + c₃.val + d₁ := by
          have := Nat.lt_succ_iff.mp c₁.isLt; omega
        have hih := ih c₂ c₃ hc_sum
        have hmul := Nat.mul_le_mul_left
          (Nat.choose d₁ c₁.val * Nat.choose d₂ c₂.val * Nat.choose d₃ c₃.val) hih
        linarith
      · exact le_rfl
    calc rDen ^ m * (rDen ^ (k * m) * _)
      _ ≤ rDen ^ m * (rNum ^ (k * m) * stepSum d₁ d₂ d₃ h v a.val b.val) :=
          Nat.mul_le_mul_left _ h1
      _ = rNum ^ (k * m) * (rDen ^ m * stepSum d₁ d₂ d₃ h v a.val b.val) := by ring
      _ ≤ rNum ^ (k * m) * (rNum ^ m * v (a, b)) := Nat.mul_le_mul_left _ (hstep a b hab)
      _ = rNum ^ (k * m) * rNum ^ m * v (a, b) := by ring

private lemma card_zeroDominantSet_le_of_threeChunk {d₁ d₂ d₃ rNum rDen : ℕ}
    (hm_odd : Odd (d₁ + d₂ + d₃)) (hr_pos : 0 < rDen) (hr_le : rDen ≤ rNum)
    (v : Fin (d₂ + 1) × Fin (d₃ + 1) → ℕ)
    (hv_pos : ∀ ab : Fin (d₂ + 1) × Fin (d₃ + 1),
      (d₁ + d₂ + d₃ + 1) / 2 ≤ ab.1.val + ab.2.val + d₁ → 0 < v ab)
    (hstep : ∀ (a : Fin (d₂ + 1)) (b : Fin (d₃ + 1)),
      (d₁ + d₂ + d₃ + 1) / 2 ≤ a.val + b.val + d₁ →
      rDen ^ (d₁ + d₂ + d₃) * stepSum d₁ d₂ d₃ ((d₁ + d₂ + d₃ + 1) / 2) v a.val b.val ≤
        rNum ^ (d₁ + d₂ + d₃) * v (a, b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((zeroDominantSet (d₁ + d₂ + d₃) n).card : ℝ) ≤ C * ((rNum : ℝ) / (rDen : ℝ)) ^ n := by
  let m := d₁ + d₂ + d₃
  let h := (m + 1) / 2
  have hm_pos : 0 < m := hm_odd.pos
  have hh_top : h ≤ d₂ + d₃ + d₁ := by rcases hm_odd with ⟨q, hq⟩; change m = 2 * q + 1 at hq; omega
  let a₀ : Fin (d₂ + 1) := ⟨d₂, by omega⟩
  let b₀ : Fin (d₃ + 1) := ⟨d₃, by omega⟩
  have hv_top_pos : 0 < v (a₀, b₀) := hv_pos (a₀, b₀) hh_top
  refine ⟨((2 ^ m * v (a₀, b₀) : ℕ) : ℝ), by positivity, fun n ↦ ?_⟩
  let k := n / m
  let rem := n % m
  have hn_eq : n = k * m + rem := by rw [mul_comm]; exact (Nat.div_add_mod n m).symm
  have hrem_lt : rem < m := Nat.mod_lt n hm_pos
  have hpref : (zeroDominantSet m n).card ≤ 2 ^ rem * (zeroDominantSet m (k * m)).card := by
    rw [hn_eq]; exact card_zeroDominantSet_add_le m (k * m) rem
  have hchain_sub : (zeroDominantSet m (k * m)).card ≤
      weightedChainSum d₁ d₂ d₃ h v k d₂ d₃ := by
    classical
    have hsub : zeroDominantSet m (k * m) ⊆
        Finset.univ.filter (IsValidChain d₁ d₂ d₃ h k d₂ d₃) := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidChain_of_mem_zeroDominantSet hm_odd rfl hw⟩
    calc (zeroDominantSet m (k * m)).card
      _ ≤ (Finset.univ.filter (IsValidChain d₁ d₂ d₃ h k d₂ d₃)).card := Finset.card_le_card hsub
      _ = ∑ _w ∈ Finset.univ.filter (IsValidChain d₁ d₂ d₃ h k d₂ d₃), 1 := by simp
      _ ≤ weightedChainSum d₁ d₂ d₃ h v k d₂ d₃ := Finset.sum_le_sum fun w hw ↦ by
          obtain ⟨hl2, hl3, hlh⟩ :=
            last_bounds_of_isValidChain le_rfl le_rfl hh_top (Finset.mem_filter.mp hw).2
          rw [vNat_eq v hl2 hl3]
          exact hv_pos _ hlh
  have hnat_bd : rDen ^ (k * m) * (zeroDominantSet m (k * m)).card ≤
      rNum ^ (k * m) * v (a₀, b₀) :=
    (Nat.mul_le_mul_left _ hchain_sub).trans (weightedChainSum_le_pow hstep k a₀ b₀ hh_top)
  have hrDen_pos : (0 : ℝ) < (rDen : ℝ) := by positivity
  have hratio_ge1 : (1 : ℝ) ≤ (rNum : ℝ) / (rDen : ℝ) := by
    rw [le_div_iff₀ hrDen_pos, one_mul]; exact_mod_cast hr_le
  have hpow_mono : ((rNum : ℝ) / (rDen : ℝ)) ^ (k * m) ≤ ((rNum : ℝ) / (rDen : ℝ)) ^ n := by
    rw [hn_eq]; exact pow_le_pow_right₀ hratio_ge1 (Nat.le_add_right _ _)
  have hreal_km : ((zeroDominantSet m (k * m)).card : ℝ) ≤
      (v (a₀, b₀) : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ^ (k * m) := by
    have hcast : (rDen : ℝ) ^ (k * m) * ((zeroDominantSet m (k * m)).card : ℝ) ≤
        (rNum : ℝ) ^ (k * m) * (v (a₀, b₀) : ℝ) := by exact_mod_cast hnat_bd
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hrDen_pos _)]
    linarith
  have h2_le : ((2 ^ rem : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hrem_lt.le
  calc ((zeroDominantSet m n).card : ℝ)
    _ ≤ ((2 ^ rem : ℕ) : ℝ) * ((zeroDominantSet m (k * m)).card : ℝ) := by exact_mod_cast hpref
    _ ≤ ((2 ^ m : ℕ) : ℝ) * ((v (a₀, b₀) : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ^ (k * m)) :=
        mul_le_mul h2_le hreal_km (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ((2 ^ m * v (a₀, b₀) : ℕ) : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ^ n := by
        push_cast
        linarith [mul_le_mul_of_nonneg_left hpow_mono
          (by positivity : (0 : ℝ) ≤ 2 ^ m * v (a₀, b₀))]

private lemma tendsto_div_pow_and_eventually_lt {S : ℕ → ℕ} {C r t : ℝ}
    (hr0 : 0 ≤ r) (hrt : r < t) (hbound : ∀ n : ℕ, (S n : ℝ) ≤ C * r ^ n) :
    Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) / t ^ n) Filter.atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, (S n : ℝ) < t ^ n := by
  have ht0 : 0 < t := lt_of_le_of_lt hr0 hrt
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ C * (r / t) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 ht0.le)
      ((div_lt_one ht0).mpr hrt)).const_mul C
  have hdiv_tendsto : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) / t ^ n) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hpow0
    rw [div_pow, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hbound n) (pow_nonneg ht0.le n)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdiv_tendsto.eventually (gt_mem_nhds one_pos))
  exact ⟨hdiv_tendsto, N₀, fun n hn ↦ (div_lt_one (pow_pos ht0 n)).mp (hN₀ n hn)⟩

private def vecM5 (ab : Fin 3 × Fin 3) : ℕ :=
  match ab.1.val, ab.2.val with
  | 2, 2 => 5 | 2, 1 => 4 | 2, 0 => 2
  | 1, 2 => 5 | 1, 1 => 3 | 0, 2 => 4
  | _, _ => 0

private def vecM7 (ab : Fin 3 × Fin 4) : ℕ :=
  match ab.1.val, ab.2.val with
  | 2, 3 => 37 | 2, 2 => 34 | 2, 1 => 20 | 2, 0 => 6
  | 1, 3 => 37 | 1, 2 => 32 | 1, 1 => 12
  | 0, 3 => 33 | 0, 2 => 13 | _, _ => 0

private def vecM9 (ab : Fin 4 × Fin 4) : ℕ :=
  match ab.1.val, ab.2.val with
  | 3, 3 => 20 | 3, 2 => 18 | 3, 1 => 12 | 3, 0 => 4
  | 2, 3 => 20 | 2, 2 => 18 | 2, 1 => 10 | 2, 0 => 3
  | 1, 3 => 19 | 1, 2 => 13 | 1, 1 => 4
  | 0, 3 => 13 | 0, 2 => 4 | _, _ => 0

private def vecM11 (ab : Fin 5 × Fin 5) : ℕ :=
  match ab.1.val, ab.2.val with
  | 4, 4 => 5 | 4, 3 => 5 | 4, 2 => 4 | 4, 1 => 3 | 4, 0 => 1
  | 3, 4 => 5 | 3, 3 => 5 | 3, 2 => 4 | 3, 1 => 2 | 3, 0 => 1
  | 2, 4 => 5 | 2, 3 => 5 | 2, 2 => 3 | 2, 1 => 1
  | 1, 4 => 5 | 1, 3 => 4 | 1, 2 => 2
  | 0, 4 => 4 | 0, 3 => 2 | _, _ => 0

/-- Exponential upper bound $|S_0(5, n)| \le C \cdot (5 / 3)^n$ for all $n$. -/
theorem card_zeroDominantSet_five_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((zeroDominantSet 5 n).card : ℝ) ≤ C * (5 / 3 : ℝ) ^ n := by
  simpa using card_zeroDominantSet_le_of_threeChunk (d₁ := 1) (d₂ := 2) (d₃ := 2) (rNum := 5)
    (rDen := 3) (by decide) (by omega) (by omega) vecM5 (by decide) (by decide)

/-- Exponential upper bound $|S_0(7, n)| \le C \cdot (7 / 4)^n$ for all $n$. -/
theorem card_zeroDominantSet_seven_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((zeroDominantSet 7 n).card : ℝ) ≤ C * (7 / 4 : ℝ) ^ n := by
  simpa using card_zeroDominantSet_le_of_threeChunk (d₁ := 2) (d₂ := 2) (d₃ := 3) (rNum := 7)
    (rDen := 4) (by decide) (by omega) (by omega) vecM7 (by decide) (by decide)

/-- Exponential upper bound $|S_0(9, n)| \le C \cdot (9 / 5)^n$ for all $n$. -/
theorem card_zeroDominantSet_nine_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((zeroDominantSet 9 n).card : ℝ) ≤ C * (9 / 5 : ℝ) ^ n := by
  simpa using card_zeroDominantSet_le_of_threeChunk (d₁ := 3) (d₂ := 3) (d₃ := 3) (rNum := 9)
    (rDen := 5) (by decide) (by omega) (by omega) vecM9 (by decide) (by decide)

/-- Exponential upper bound $|S_0(11, n)| \le C \cdot (46 / 25)^n$ for all $n$. -/
theorem card_zeroDominantSet_eleven_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((zeroDominantSet 11 n).card : ℝ) ≤ C * (46 / 25 : ℝ) ^ n := by
  simpa using card_zeroDominantSet_le_of_threeChunk (d₁ := 3) (d₂ := 4) (d₃ := 4) (rNum := 46)
    (rDen := 25) (by decide) (by omega) (by omega) vecM11 (by decide) (by decide)

/-- Explicit bound $|S_0(3, n)| < 1.5515^n$ for every $n \ge 6$ (with $|S_0(3, 6)| = 13$). -/
theorem card_zeroDominantSet_three_lt_tableI {n : ℕ} (hn : 6 ≤ n) :
    ((zeroDominantSet 3 n).card : ℝ) < (1.5515 : ℝ) ^ n := by
  have hbd := (card_zeroDominantSet_three_bounds (by omega : 3 ≤ n)).2
  have hhi : zeroDomThreeGrowthBase < 1.4656 := zeroDomThreeGrowthBase_bounds.2
  have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith [zeroDomThreeGrowthBase_bounds.1]
  have hpow_le : zeroDomThreeGrowthBase ^ n ≤ (1.4656 : ℝ) ^ n :=
    pow_le_pow_left₀ hμ_pos.le hhi.le n
  have h6 : (7 / 5 : ℝ) * (1.4656 : ℝ) ^ 6 < (1.5515 : ℝ) ^ 6 := by norm_num
  have hsplit : n = 6 + (n - 6) := by omega
  have htail : (1.4656 : ℝ) ^ (n - 6) ≤ (1.5515 : ℝ) ^ (n - 6) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 6)
  have hmain : (7 / 5 : ℝ) * (1.4656 : ℝ) ^ n < (1.5515 : ℝ) ^ n := by
    conv_lhs => rw [hsplit, pow_add]
    conv_rhs => rw [hsplit, pow_add]
    calc (7 / 5 : ℝ) * ((1.4656 : ℝ) ^ 6 * (1.4656 : ℝ) ^ (n - 6))
      _ = ((7 / 5 : ℝ) * (1.4656 : ℝ) ^ 6) * (1.4656 : ℝ) ^ (n - 6) := by ring
      _ < (1.5515 : ℝ) ^ 6 * (1.4656 : ℝ) ^ (n - 6) := mul_lt_mul_of_pos_right h6 (by positivity)
      _ ≤ (1.5515 : ℝ) ^ 6 * (1.5515 : ℝ) ^ (n - 6) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
  linarith

/-- Refutation of Table I at $m = 3$: $|S_0(3, n)| / 1.5515^n \to 0$ and
$|S_0(3, n)| < 1.5515^n$ for all $n \ge 6$. -/
theorem tableI_three_refuted :
    Filter.Tendsto (fun n : ℕ ↦ ((zeroDominantSet 3 n).card : ℝ) / (1.5515 : ℝ) ^ n)
      Filter.atTop (nhds 0) ∧
      ∀ {n : ℕ}, 6 ≤ n → ((zeroDominantSet 3 n).card : ℝ) < (1.5515 : ℝ) ^ n := by
  refine ⟨?_, fun hn ↦ card_zeroDominantSet_three_lt_tableI hn⟩
  have hhi : zeroDomThreeGrowthBase < 1.4656 := zeroDomThreeGrowthBase_bounds.2
  have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith [zeroDomThreeGrowthBase_bounds.1]
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (7 / 5 : ℝ) * ((1.4656 : ℝ) / 1.5515) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1.4656 / 1.5515)
      (by norm_num : (1.4656 : ℝ) / 1.5515 < 1)).const_mul (7 / 5 : ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_ hpow0
  refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
  have hle : zeroDomThreeGrowthBase ^ n ≤ (1.4656 : ℝ) ^ n := pow_le_pow_left₀ hμ_pos.le hhi.le n
  rw [div_pow, mul_div_assoc']
  exact div_le_div_of_nonneg_right
    ((card_zeroDominantSet_three_bounds hn).2.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
    (by positivity)

/-- Refutation of Table I at $m = 5$: $|S_0(5, n)| / 1.6980^n \to 0$ and
$|S_0(5, n)| < 1.6980^n$ for all sufficiently large $n$. -/
theorem tableI_five_refuted :
    Filter.Tendsto (fun n : ℕ ↦ ((zeroDominantSet 5 n).card : ℝ) / (1.6980 : ℝ) ^ n)
      Filter.atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ((zeroDominantSet 5 n).card : ℝ) < (1.6980 : ℝ) ^ n := by
  obtain ⟨C, _, hC⟩ := card_zeroDominantSet_five_le
  exact tendsto_div_pow_and_eventually_lt (by norm_num) (by norm_num) hC

/-- Refutation of Table I at $m = 7$: $|S_0(7, n)| / 1.7698^n \to 0$ and
$|S_0(7, n)| < 1.7698^n$ for all sufficiently large $n$. -/
theorem tableI_seven_refuted :
    Filter.Tendsto (fun n : ℕ ↦ ((zeroDominantSet 7 n).card : ℝ) / (1.7698 : ℝ) ^ n)
      Filter.atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ((zeroDominantSet 7 n).card : ℝ) < (1.7698 : ℝ) ^ n := by
  obtain ⟨C, _, hC⟩ := card_zeroDominantSet_seven_le
  exact tendsto_div_pow_and_eventually_lt (by norm_num) (by norm_num) hC

/-- Refutation of Table I at $m = 9$: $|S_0(9, n)| / 1.8131^n \to 0$ and
$|S_0(9, n)| < 1.8131^n$ for all sufficiently large $n$. -/
theorem tableI_nine_refuted :
    Filter.Tendsto (fun n : ℕ ↦ ((zeroDominantSet 9 n).card : ℝ) / (1.8131 : ℝ) ^ n)
      Filter.atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ((zeroDominantSet 9 n).card : ℝ) < (1.8131 : ℝ) ^ n := by
  obtain ⟨C, _, hC⟩ := card_zeroDominantSet_nine_le
  exact tendsto_div_pow_and_eventually_lt (by norm_num) (by norm_num) hC

/-- Refutation of Table I at $m = 11$: $|S_0(11, n)| / 1.8423^n \to 0$ and
$|S_0(11, n)| < 1.8423^n$ for all sufficiently large $n$. -/
theorem tableI_eleven_refuted :
    Filter.Tendsto (fun n : ℕ ↦ ((zeroDominantSet 11 n).card : ℝ) / (1.8423 : ℝ) ^ n)
      Filter.atTop (nhds 0) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ((zeroDominantSet 11 n).card : ℝ) < (1.8423 : ℝ) ^ n := by
  obtain ⟨C, _, hC⟩ := card_zeroDominantSet_eleven_le
  exact tendsto_div_pow_and_eventually_lt (by norm_num) (by norm_num) hC

end Papers.arxiv_2307_00221
