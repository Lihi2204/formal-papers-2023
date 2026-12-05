module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2306_06886.LurothBasics

import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

/-!
# Łuczak-Type Hausdorff Dimension Theorem for Lüroth Series

This module formalizes the Łuczak-type dimension formula for doubly exponential Lüroth digit
growth sets in Section 4 of Brown-Sarre, González Robert, and Hussain (`arXiv:2306.06886v1`),
proved under standard Lean axioms:

* **Łuczak-type theorem for Lüroth series** (Shen–Fang): for all $a > 1$ and $b > 1$, both
  $E(a, b) = \{x \in (0, 1] \mid \forall n \ge 1,\, a^{b^n} \le d_n(x)\}$ and
  $\widetilde{E}(a, b) = \{x \in (0, 1] \mid a^{b^n} \le d_n(x) \text{ i.o.}\}$ have Hausdorff
  dimension $\frac{1}{b + 1}$.

## Main declarations

* `Papers.arxiv_2306_06886.luczakAllSet`, `Papers.arxiv_2306_06886.luczakInfOftenSet`:
  doubly exponential Lüroth growth sets $E(a, b)$ and $\widetilde{E}(a, b)$.
* `Papers.arxiv_2306_06886.le_dimH_of_lurothDigitRangeTree`: Cantor-tree Hausdorff dimension
  lower bound for digit-range sets $A_j \le d_{j + 1}(x) < 2 A_j$.
* `Papers.arxiv_2306_06886.dimH_luczakAllSet`,
  `Papers.arxiv_2306_06886.dimH_luczakInfOftenSet`: Hausdorff dimension $\frac{1}{b + 1}$ of
  $E(a, b)$ and $\widetilde{E}(a, b)$ for $a > 1$, $b > 1$.

## Source correspondence

* Section 4 (`\label{LEM:LUC-LUROTH}`, lines 695–713): Łuczak-type sets and dimension formulas
  (`luczakAllSet`, `luczakInfOftenSet`, `dimH_luczakAllSet`, `dimH_luczakInfOftenSet`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Łuczak-Type Lüroth Sets $E(a, b)$ and $\widetilde{E}(a, b)$ -/

/-- The doubly exponential all-time Lüroth growth set
$E(a, b) = \{x \in (0, 1] \mid \forall n \ge 1,\, a^{b^n} \le d_n(x)\}$. -/
def luczakAllSet (a b : ℝ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 | ∀ n : ℕ, 1 ≤ n → a ^ (b ^ n) ≤ (lurothDigit n x : ℝ)}
theorem luczakAllSet_def (a b : ℝ) :
    luczakAllSet a b =
      {x ∈ Set.Ioc 0 1 | ∀ n : ℕ, 1 ≤ n → a ^ (b ^ n) ≤ (lurothDigit n x : ℝ)} := by rfl
@[simp, grind =] theorem mem_luczakAllSet_iff {a b x : ℝ} :
    x ∈ luczakAllSet a b ↔
      x ∈ Set.Ioc 0 1 ∧ ∀ n : ℕ, 1 ≤ n → a ^ (b ^ n) ≤ (lurothDigit n x : ℝ) := by rfl

/-- The doubly exponential infinitely-often Lüroth growth set
$\widetilde{E}(a, b) = \{x \in (0, 1] \mid a^{b^n} \le d_n(x) \text{ for infinitely many }
n \ge 1\}$. -/
def luczakInfOftenSet (a b : ℝ) : Set ℝ :=
  {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ a ^ (b ^ n) ≤ (lurothDigit n x : ℝ)}.Infinite}
theorem luczakInfOftenSet_def (a b : ℝ) :
    luczakInfOftenSet a b =
      {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ a ^ (b ^ n) ≤ (lurothDigit n x : ℝ)}.Infinite} := by rfl
@[simp, grind =] theorem mem_luczakInfOftenSet_iff {a b x : ℝ} :
    x ∈ luczakInfOftenSet a b ↔
      x ∈ Set.Ioc 0 1 ∧ {n : ℕ | 1 ≤ n ∧ a ^ (b ^ n) ≤ (lurothDigit n x : ℝ)}.Infinite := by rfl

/-- $\widetilde{E}(a, b)$ coincides with the Lüroth limsup set $\mathcal{E}(n \mapsto a^{b^n})$. -/
theorem luczakInfOftenSet_eq_lurothLimsupSet (a b : ℝ) :
    luczakInfOftenSet a b = lurothLimsupSet (fun n ↦ a ^ (b ^ n)) := by
  ext x; simp [mem_luczakInfOftenSet_iff, mem_lurothLimsupSet_iff]

/-- Every element of $E(a, b)$ belongs to $\widetilde{E}(a, b)$. -/
theorem luczakAllSet_subset_luczakInfOftenSet (a b : ℝ) :
    luczakAllSet a b ⊆ luczakInfOftenSet a b := by
  intro x hx
  rw [mem_luczakAllSet_iff] at hx
  rw [mem_luczakInfOftenSet_iff]
  exact ⟨hx.1, (Set.Ici_infinite 1).mono fun n hn ↦ ⟨hn, hx.2 n hn⟩⟩

/-! ### 2. Proof of the Łuczak-Type Theorem for Lüroth Series -/

/-- Cantor-subinterval lower bound helper for digit-range trees $A_j \le d_{j+1}(x) < 2 A_j$:
gives $\mathrm{ofReal}\bigl(\liminf_{k \to \infty} \frac{\log \prod_{j < k} A_j}
{2 \log \prod_{j < k} A_j + \log A_k + k \log 4 + \log 8}\bigr) \le \dim_{\mathrm{H}} S$. -/
theorem le_dimH_of_lurothDigitRangeTree (A : ℕ → ℕ) (hA4 : ∀ k, 4 ≤ A k) :
    ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (A j : ℝ)) /
        (2 * Real.log (∏ j ∈ Finset.range k, (A j : ℝ)) +
          Real.log (A k : ℝ) + (k : ℝ) * Real.log 4 + Real.log 8)) atTop) ≤
      dimH {x ∈ Set.Ioc 0 1 | ∀ n : ℕ, 1 ≤ n →
        A (n - 1) ≤ lurothDigit n x ∧ lurothDigit n x < 2 * A (n - 1)} := by
  have hm : ∀ k, 2 ≤ A k := fun k ↦ le_trans (by norm_num) (hA4 k)
  let word (k : ℕ) (ω : ∀ j : ℕ, Fin (A j)) : Fin k → ℕ := fun j ↦ A j.1 + (ω j.1).1
  have hword_ge2 : ∀ k ω j, 2 ≤ word k ω j := fun k ω j ↦ by dsimp [word]; have := hm j.1; omega
  have hword_snoc : ∀ k ω, word (k + 1) ω = Fin.snoc (word k ω) (A k + (ω k).1) := fun k ω ↦ by
    ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [word]
  let α (k : ℕ) (ω : ∀ j : ℕ, Fin (A j)) : ℝ :=
    lurothConvergent (word k ω) + lurothCylinderLength (word k ω) / (2 * (A k : ℝ) - 1)
  let β (k : ℕ) (ω : ∀ j : ℕ, Fin (A j)) : ℝ :=
    lurothConvergent (word k ω) + lurothCylinderLength (word k ω) / ((A k : ℝ) - 1)
  let ε (k : ℕ) : ℝ := (1 / 2 : ℝ) * ∏ j ∈ Finset.range (k + 1), (1 / (4 * (A j : ℝ) ^ 2))
  have hle : ∀ k ω, α k ω ≤ β k ω := fun k ω ↦ by
    have hA_real : (4 : ℝ) ≤ (A k : ℝ) := by exact_mod_cast hA4 k
    have hL : 0 ≤ lurothCylinderLength (word k ω) := (lurothCylinderLength_pos (hword_ge2 k ω)).le
    exact add_le_add_right (div_le_div_of_nonneg_left hL (by linarith) (by linarith)) _
  have ha_mono : ∀ k ω, α k ω ≤ α (k + 1) ω := fun k ω ↦ by
    dsimp [α]; rw [hword_snoc, lurothConvergent_snoc]
    let d : ℕ := A k + (ω k).1
    have hd_le : (d : ℝ) ≤ 2 * (A k : ℝ) - 1 := by
      have hcast : ((A k + ((ω k).1 + 1) : ℕ) : ℝ) ≤ 2 * (A k : ℝ) := by
        exact_mod_cast (by have := (ω k).2; omega : A k + ((ω k).1 + 1) ≤ 2 * A k)
      push_cast at hcast; dsimp [d]; push_cast; linarith
    have hd_pos : 0 < (d : ℝ) := by have := hA4 k; exact_mod_cast (by omega : 0 < d)
    have hL_pos := lurothCylinderLength_pos (hword_ge2 k ω)
    have hL_next : 0 < lurothCylinderLength (Fin.snoc (word k ω) d) := by
      rw [← hword_snoc]; exact lurothCylinderLength_pos (hword_ge2 (k + 1) ω)
    have hA_next : (4 : ℝ) ≤ (A (k + 1) : ℝ) := by exact_mod_cast hA4 (k + 1)
    have hdiv : lurothCylinderLength (word k ω) / (2 * (A k : ℝ) - 1) ≤
        lurothCylinderLength (word k ω) / ((A k + (ω k).1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hL_pos.le hd_pos hd_le
    have hpos_next : 0 < lurothCylinderLength (Fin.snoc (word k ω) (A k + (ω k).1)) /
        (2 * (A (k + 1) : ℝ) - 1) := div_pos hL_next (by linarith)
    linarith
  have hb_step_le_up : ∀ k ω,
      β (k + 1) ω ≤ lurothConvergent (word k ω) +
        lurothCylinderLength (word k ω) / (((A k + (ω k).1 : ℕ) : ℝ) - 1) -
        (1 / 2 : ℝ) * lurothCylinderLength (word (k + 1) ω) := fun k ω ↦ by
    dsimp [β]; let d : ℕ := A k + (ω k).1
    have hd4 : (4 : ℝ) ≤ (d : ℝ) := by have := hA4 k; exact_mod_cast (by omega : 4 ≤ d)
    have hA_next : (4 : ℝ) ≤ (A (k + 1) : ℝ) := by exact_mod_cast hA4 (k + 1)
    have hL_next_pos := lurothCylinderLength_pos (hword_ge2 (k + 1) ω)
    have hdiv_half : lurothCylinderLength (word (k + 1) ω) / ((A (k + 1) : ℝ) - 1) ≤
        (1 / 2 : ℝ) * lurothCylinderLength (word (k + 1) ω) := by
      rw [div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)) hL_next_pos.le
    have hident : lurothConvergent (word (k + 1) ω) + lurothCylinderLength (word (k + 1) ω) =
        lurothConvergent (word k ω) + lurothCylinderLength (word k ω) / ((d : ℝ) - 1) := by
      rw [hword_snoc, lurothConvergent_snoc, lurothCylinderLength_snoc]
      change lurothConvergent (word k ω) + lurothCylinderLength (word k ω) / (d : ℝ) +
          lurothCylinderLength (word k ω) * (1 / ((d : ℝ) * ((d : ℝ) - 1))) =
        lurothConvergent (word k ω) + lurothCylinderLength (word k ω) / ((d : ℝ) - 1)
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hb_anti : ∀ k ω, β (k + 1) ω ≤ β k ω := fun k ω ↦ by
    have h1 := hb_step_le_up k ω
    have hL_next_pos := lurothCylinderLength_pos (hword_ge2 (k + 1) ω)
    have hL_pos := lurothCylinderLength_pos (hword_ge2 k ω)
    have hA4_real : (4 : ℝ) ≤ (A k : ℝ) := by exact_mod_cast hA4 k
    have hd_ge : (A k : ℝ) - 1 ≤ ((A k + (ω k).1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    dsimp [β]; linarith [div_le_div_of_nonneg_left hL_pos.le (by linarith) hd_ge]
  have hword_congr : ∀ k ω ω', (∀ j < k, ω j = ω' j) → word k ω = word k ω' := fun k ω ω' h ↦ by
    ext j; simp [word, h j.1 j.2]
  have ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → α k ω = α k ω' := fun k ω ω' h ↦ by
    dsimp [α]; rw [hword_congr k ω ω' h]
  have hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → β k ω = β k ω' := fun k ω ω' h ↦ by
    dsimp [β]; rw [hword_congr k ω ω' h]
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ mul_pos (by norm_num) <| Finset.prod_pos fun j _ ↦ by
    have : (4 : ℝ) ≤ (A j : ℝ) := by exact_mod_cast hA4 j
    positivity
  have hε_anti : ∀ k, ε (k + 1) ≤ ε k := fun k ↦ by
    dsimp [ε]; rw [Finset.prod_range_succ, ← mul_assoc]
    refine mul_le_of_le_one_right (hε_pos k).le ?_
    have : (4 : ℝ) ≤ (A (k + 1) : ℝ) := by exact_mod_cast hA4 (k + 1)
    rw [div_le_one (by positivity)]; nlinarith
  have hL_ge : ∀ k ω,
      (∏ j ∈ Finset.range k, (1 / (4 * (A j : ℝ) ^ 2))) ≤ lurothCylinderLength (word k ω) := by
    intro k ω; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, hword_snoc, lurothCylinderLength_snoc]
      refine mul_le_mul ih ?_ (by positivity) (lurothCylinderLength_pos (hword_ge2 k ω)).le
      let d : ℕ := A k + (ω k).1
      have hd_real : (d : ℝ) ≤ 2 * (A k : ℝ) := by
        exact_mod_cast (by have := (ω k).2; omega : d ≤ 2 * A k)
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by have := hA4 k; exact_mod_cast (by omega : 4 ≤ d)
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have hsep_lt : ∀ k ω ω', (∀ j < k, ω j = ω' j) → (ω k).1 < (ω' k).1 →
      ∀ x ∈ Set.Icc (α (k + 1) ω) (β (k + 1) ω),
      ∀ y ∈ Set.Icc (α (k + 1) ω') (β (k + 1) ω'), ε k ≤ x - y := by
    intro k ω ω' hpre hlt x hx y hy
    let d : ℕ := A k + (ω k).1; let d' : ℕ := A k + (ω' k).1
    have hdd' : (d : ℝ) ≤ (d' : ℝ) - 1 := by
      have hcast : ((d + 1 : ℕ) : ℝ) ≤ (d' : ℝ) := by
        exact_mod_cast (by dsimp [d, d']; omega : d + 1 ≤ d')
      push_cast at hcast; linarith
    have hd_pos : 0 < (d : ℝ) := by have := hA4 k; exact_mod_cast (by omega : 0 < d)
    have hL_pos := lurothCylinderLength_pos (hword_ge2 k ω)
    have hx_low : lurothConvergent (word k ω) +
        lurothCylinderLength (word k ω) / ((d' : ℝ) - 1) ≤ x := by
      have hα : lurothConvergent (word k ω) + lurothCylinderLength (word k ω) / (d : ℝ) ≤
          α (k + 1) ω := by
        dsimp [α]; rw [hword_snoc, lurothConvergent_snoc]
        have hL1 := lurothCylinderLength_pos (hword_ge2 (k + 1) ω)
        have hA1 : (4 : ℝ) ≤ (A (k + 1) : ℝ) := by exact_mod_cast hA4 (k + 1)
        have hpos : 0 < lurothCylinderLength (word (k + 1) ω) / (2 * (A (k + 1) : ℝ) - 1) :=
          div_pos hL1 (by linarith)
        rw [hword_snoc] at hpos; linarith
      linarith [hx.1, div_le_div_of_nonneg_left hL_pos.le hd_pos hdd']
    have hy_up := hb_step_le_up k ω'
    rw [← hword_congr k ω ω' hpre] at hy_up
    exact (mul_le_mul_of_nonneg_left (hL_ge (k + 1) ω') (by norm_num)).trans (by linarith [hy.2])
  have hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (α (k + 1) ω) (β (k + 1) ω),
      ∀ y ∈ Set.Icc (α (k + 1) ω') (β (k + 1) ω'), ε k ≤ |x - y| := by
    intro k ω ω' hpre hne x hx y hy
    rcases lt_trichotomy (ω k).1 (ω' k).1 with hlt | heq | hgt
    · exact (hsep_lt k ω ω' hpre hlt x hx y hy).trans (le_abs_self _)
    · exact absurd (Fin.ext heq) hne
    · rw [abs_sub_comm]
      exact (hsep_lt k ω' ω (fun j hj ↦ (hpre j hj).symm) hgt y hy x hx).trans (le_abs_self _)
  have hsub_cyl : ∀ k ω, Set.Icc (α (k + 1) ω) (β (k + 1) ω) ⊆ lurothCylinder (word (k + 1) ω) := by
    intro k ω x hx
    rw [lurothCylinder_eq_Ioc (Nat.succ_pos k) (hword_ge2 (k + 1) ω), Set.mem_Ioc]
    have hL1 := lurothCylinderLength_pos (hword_ge2 (k + 1) ω)
    have hA1 : (4 : ℝ) ≤ (A (k + 1) : ℝ) := by exact_mod_cast hA4 (k + 1)
    have hpos : 0 < lurothCylinderLength (word (k + 1) ω) / (2 * (A (k + 1) : ℝ) - 1) :=
      div_pos hL1 (by linarith)
    have hhigh : β (k + 1) ω ≤ lurothUpperEndpoint (word (k + 1) ω) := by
      have hstep := hb_step_le_up k ω; rw [hword_snoc, lurothUpperEndpoint_snoc]; linarith
    exact ⟨lt_of_lt_of_le (by dsimp [α]; linarith) hx.1, hx.2.trans hhigh⟩
  have hmem : ∀ ω x, (∀ k, x ∈ Set.Icc (α k ω) (β k ω)) →
      x ∈ {x ∈ Set.Ioc 0 1 | ∀ n : ℕ, 1 ≤ n →
        A (n - 1) ≤ lurothDigit n x ∧ lurothDigit n x < 2 * A (n - 1)} := by
    intro ω x hx
    refine ⟨lurothCylinder_subset_Ioc _ (hsub_cyl 0 ω (hx 1)), fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hcyl := (mem_lurothCylinder_iff.mp (hsub_cyl k ω (hx (k + 1)))).2 ⟨k, Nat.lt_succ_self k⟩
    dsimp [word] at hcyl; rw [hcyl, Nat.add_sub_cancel]
    exact ⟨Nat.le_add_right _ _, by have := (ω k).2; omega⟩
  have hcantor := MeasureTheory.liminf_le_dimH_of_cantor_tree_gaps hm hle ha_mono hb_anti
    ha_dep hb_dep hε_pos hε_anti hsep hmem
  have hD_eq : ∀ k : ℕ, -Real.log ((A k : ℝ) * ε k) =
      2 * Real.log (∏ j ∈ Finset.range k, (A j : ℝ)) +
        Real.log (A k : ℝ) + (k : ℝ) * Real.log 4 + Real.log 8 := fun k ↦ by
    have hAk_pos : 0 < (A k : ℝ) := by have := hA4 k; exact_mod_cast (by omega : 0 < A k)
    have hprod_pos : 0 < ∏ j ∈ Finset.range k, (1 / (4 * (A j : ℝ) ^ 2)) :=
      Finset.prod_pos fun j _ ↦ by
        have hAj : (0 : ℝ) < (A j : ℝ) := by have := hA4 j; exact_mod_cast (by omega : 0 < A j)
        positivity
    have hSimpl : (A k : ℝ) * ε k =
        (1 / 8 : ℝ) * (1 / (A k : ℝ)) * ∏ j ∈ Finset.range k, (1 / (4 * (A j : ℝ) ^ 2)) := by
      dsimp [ε]; rw [Finset.prod_range_succ]; field_simp [hAk_pos.ne']; ring
    rw [hSimpl, Real.log_mul (by positivity) hprod_pos.ne',
      Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, one_div, Real.log_inv,
      Real.log_prod (fun j _ ↦ by
        have hAj : (0 : ℝ) < (A j : ℝ) := by have := hA4 j; exact_mod_cast (by omega : 0 < A j)
        positivity),
      Real.log_prod (fun j _ ↦ by exact_mod_cast (by have := hA4 j; omega : A j ≠ 0))]
    have hterm : ∀ j : ℕ, Real.log (1 / (4 * (A j : ℝ) ^ 2)) =
        -(2 * Real.log (A j : ℝ) + Real.log 4) := fun j ↦ by
      have hAj : 0 < (A j : ℝ) := by have := hA4 j; exact_mod_cast (by omega : 0 < A j)
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num; ring
  simpa only [hD_eq] using hcantor

private lemma le_dimH_luczakAllSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ENNReal.ofReal (1 / (b + 1)) ≤ dimH (luczakAllSet a b) := by
  let A : ℕ → ℕ := fun k ↦ max 4 ⌈a ^ (b ^ (k + 1))⌉₊
  have hA4 : ∀ k, 4 ≤ A k := fun k ↦ le_max_left 4 _
  have hsub : {x ∈ Set.Ioc 0 1 | ∀ n : ℕ, 1 ≤ n →
      A (n - 1) ≤ lurothDigit n x ∧ lurothDigit n x < 2 * A (n - 1)} ⊆ luczakAllSet a b := by
    intro x hx; rw [mem_luczakAllSet_iff]
    refine ⟨hx.1, fun n hn ↦ ?_⟩
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc
      a ^ (b ^ n) ≤ (⌈a ^ (b ^ n)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (A (n - 1) : ℝ) := by dsimp [A]; rw [hn_eq]; exact_mod_cast le_max_right 4 _
      _ ≤ (lurothDigit n x : ℝ) := by exact_mod_cast (hx.2 n hn).1
  have htree := (le_dimH_of_lurothDigitRangeTree A hA4).trans (dimH_mono hsub)
  have hlogA_bounds : ∀ j : ℕ,
      b ^ (j + 1) * Real.log a ≤ Real.log (A j : ℝ) ∧
        Real.log (A j : ℝ) ≤ b ^ (j + 1) * Real.log a + Real.log 4 := by
    intro j
    let u : ℝ := a ^ (b ^ (j + 1))
    have hu1 : 1 < u := Real.one_lt_rpow ha (pow_pos (zero_lt_one.trans hb) _)
    have hlog_u : Real.log u = b ^ (j + 1) * Real.log a := Real.log_rpow (zero_lt_one.trans ha) _
    have hlow : u ≤ (A j : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast le_max_right 4 ⌈u⌉₊)
    have hhigh : (A j : ℝ) ≤ 4 * u := by
      have hcast : (A j : ℝ) = max (4 : ℝ) (⌈u⌉₊ : ℝ) := by
        dsimp [A, u]; rw [Nat.cast_max, Nat.cast_ofNat]
      rw [hcast]
      exact max_le (by linarith) (by linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hu1.le)).le])
    refine ⟨hlog_u ▸ Real.log_le_log (zero_lt_one.trans hu1) hlow, ?_⟩
    calc Real.log (A j : ℝ) ≤ Real.log (4 * u) := Real.log_le_log (by linarith) hhigh
      _ = b ^ (j + 1) * Real.log a + Real.log 4 := by
        rw [Real.log_mul (by norm_num) (zero_lt_one.trans hu1).ne', hlog_u, add_comm]
  have hk_div_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) / b ^ (k + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (1 : ℕ) / b ^ k) * (1 / b)) atTop (𝓝 (0 * (1 / b))) :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).mul_const (1 / b)
    rw [zero_mul] at h1
    exact h1.congr fun k ↦ by rw [pow_one, pow_succ]; ring
  have hconst_div_tend : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ c / b ^ (k + 1)) atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1))
  let N : ℕ → ℝ := fun k ↦ Real.log (∏ j ∈ Finset.range k, (A j : ℝ))
  have hN_eq : ∀ k : ℕ, N k = ∑ j ∈ Finset.range k, Real.log (A j : ℝ) := fun k ↦
    Real.log_prod fun j _ ↦ by exact_mod_cast (by have := hA4 j; omega : A j ≠ 0)
  have hS_tend : Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range k, b ^ (j + 1)) / b ^ (k + 1))
      atTop (𝓝 (1 / (b - 1))) := by
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, b ^ (j + 1)) / b ^ (k + 1) =
        (1 - (1 / b) ^ k) / (b - 1) := fun k ↦ by
      have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
      have hb1 : b - 1 ≠ 0 := (sub_pos.mpr hb).ne'
      have hsum : ∑ j ∈ Finset.range k, b ^ (j + 1) = b * ((b ^ k - 1) / (b - 1)) := by
        simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hb.ne']
      rw [hsum, pow_succ', one_div_pow]; field_simp [hb0, hb1]
    simp_rw [hgeom]
    have hnum : Tendsto (fun k : ℕ ↦ 1 - (1 / b) ^ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (zero_lt_one.trans hb)).mpr hb))
    rw [sub_zero] at hnum; exact hnum.div_const (b - 1)
  have hN_tend : Tendsto (fun k : ℕ ↦ N k / b ^ (k + 1)) atTop (𝓝 (Real.log a / (b - 1))) := by
    have hlow_t := hS_tend.mul_const (Real.log a)
    have hhigh_t := hlow_t.add (hk_div_tend.const_mul (Real.log 4))
    rw [mul_zero, add_zero, one_div_mul_eq_div] at hhigh_t
    rw [one_div_mul_eq_div] at hlow_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hhigh_t (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hN_eq, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (zero_lt_one.trans hb).le _)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ (hlogA_bounds j).1
    · rw [hN_eq]
      have hle_sum : ∑ j ∈ Finset.range k, Real.log (A j : ℝ) ≤
          (∑ j ∈ Finset.range k, b ^ (j + 1)) * Real.log a + (k : ℝ) * Real.log 4 := by
        calc ∑ j ∈ Finset.range k, Real.log (A j : ℝ)
            ≤ ∑ j ∈ Finset.range k, (b ^ (j + 1) * Real.log a + Real.log 4) :=
              Finset.sum_le_sum fun j _ ↦ (hlogA_bounds j).2
          _ = (∑ j ∈ Finset.range k, b ^ (j + 1)) * Real.log a + (k : ℝ) * Real.log 4 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
      exact (div_le_div_of_nonneg_right hle_sum (pow_nonneg (zero_lt_one.trans hb).le _)).trans_eq
        (by ring)
  have hlogA_tend : Tendsto (fun k : ℕ ↦ Real.log (A k : ℝ) / b ^ (k + 1)) atTop
      (𝓝 (Real.log a)) := by
    have hhigh_t : Tendsto (fun k : ℕ ↦ Real.log a + Real.log 4 / b ^ (k + 1)) atTop
        (𝓝 (Real.log a + 0)) := tendsto_const_nhds.add (hconst_div_tend (Real.log 4))
    rw [add_zero] at hhigh_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh_t
      (fun k ↦ (le_div_iff₀' (pow_pos (zero_lt_one.trans hb) _)).mpr (hlogA_bounds k).1) fun k ↦ ?_
    have hpos : 0 < b ^ (k + 1) := pow_pos (zero_lt_one.trans hb) _
    rw [← mul_div_cancel_left₀ (Real.log a) hpos.ne', ← add_div]
    exact div_le_div_of_nonneg_right (hlogA_bounds k).2 hpos.le
  have hD_tend : Tendsto (fun k : ℕ ↦
      (2 * N k + Real.log (A k : ℝ) + (k : ℝ) * Real.log 4 + Real.log 8) / b ^ (k + 1)) atTop
      (𝓝 (Real.log a * (b + 1) / (b - 1))) := by
    have hsum_t := (((hN_tend.const_mul 2).add hlogA_tend).add
      (hk_div_tend.const_mul (Real.log 4))).add (hconst_div_tend (Real.log 8))
    have hlim_eq : 2 * (Real.log a / (b - 1)) + Real.log a + Real.log 4 * 0 + 0 =
        Real.log a * (b + 1) / (b - 1) := by
      have hb1 : b - 1 ≠ 0 := (sub_pos.mpr hb).ne'; field_simp [hb1]; ring
    rw [hlim_eq] at hsum_t
    exact hsum_t.congr fun k ↦ by ring
  have hratio_tend : Tendsto (fun k : ℕ ↦
      N k / (2 * N k + Real.log (A k : ℝ) + (k : ℝ) * Real.log 4 + Real.log 8))
      atTop (𝓝 (1 / (b + 1))) := by
    have hden_pos : 0 < Real.log a * (b + 1) / (b - 1) :=
      div_pos (mul_pos (Real.log_pos ha) (by linarith)) (sub_pos.mpr hb)
    have hdiv := hN_tend.div hD_tend hden_pos.ne'
    have hlim_eq : (Real.log a / (b - 1)) / (Real.log a * (b + 1) / (b - 1)) = 1 / (b + 1) := by
      have hloga := (Real.log_pos ha).ne'; have hb1 := (sub_pos.mpr hb).ne'
      have hb_add : b + 1 ≠ 0 := by linarith
      field_simp [hloga, hb1, hb_add]
    rw [hlim_eq] at hdiv
    exact hdiv.congr fun k ↦ div_div_div_cancel_right₀ (pow_pos (zero_lt_one.trans hb) _).ne' _ _
  rwa [hratio_tend.liminf_eq] at htree

private lemma sum_Icc_rpow_neg_two_mul_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (B : ℕ) :
    ∑ k ∈ Finset.Icc 2 B, (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s ≤
      (2 / (1 - 2 * s)) * (max 1 (B : ℝ)) ^ (1 - 2 * s) := by
  let α : ℝ := 1 - 2 * s
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  by_cases hB : B < 2
  · have hmt : Finset.Icc 2 B = ∅ := Finset.Icc_eq_empty_of_lt hB
    rw [hmt, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  · have hmax : max 1 (B : ℝ) = (B : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ B))
    rw [hmax]
    have hstep : ∀ m : ℕ, 1 ≤ m →
        ((m + 1 : ℕ) : ℝ) ^ (-2 * s) ≤ (1 / α) * (((m + 1 : ℕ) : ℝ) ^ α - (m : ℝ) ^ α) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm_lt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
        (Real.continuous_rpow_const hα0.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t := fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (hm_pos.trans ht.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
        (fun t ↦ α * t ^ (α - 1)) hm_lt hcont hderiv
      have hsub_one : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hsub_one, div_one] at hslope
      have hα_sub : α - 1 = -2 * s := by dsimp [α]; ring
      have hξ_ge : ((m + 1 : ℕ) : ℝ) ^ (α - 1) ≤ ξ ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (hm_pos.trans hξ.1) hξ.2.le (by rw [hα_sub]; linarith)
      have hmul : α * ((m + 1 : ℕ) : ℝ) ^ (-2 * s) ≤ ((m + 1 : ℕ) : ℝ) ^ α - (m : ℝ) ^ α := by
        rw [← hslope, ← hα_sub]; exact mul_le_mul_of_nonneg_left hξ_ge hα0.le
      exact ((le_div_iff₀' hα0).mpr hmul).trans_eq (one_div_mul_eq_div _ _).symm
    have hterm_le : ∀ k ∈ Finset.Icc 2 B,
        (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s ≤ (2 : ℝ) * (k : ℝ) ^ (-2 * s) := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hk_prod : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      have hbase : 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 / (k : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hk_prod (by positivity)]; nlinarith
      have h2s : (2 : ℝ) ^ s ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : s ≤ 1)).trans_eq
          (Real.rpow_one 2)
      calc
        (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s
          ≤ (2 / (k : ℝ) ^ 2) ^ s := Real.rpow_le_rpow (by positivity) hbase hs0.le
        _ = (2 : ℝ) ^ s * (k : ℝ) ^ (-2 * s) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
            ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (by linarith)]
          congr 2; push_cast; ring
        _ ≤ 2 * (k : ℝ) ^ (-2 * s) := mul_le_mul_of_nonneg_right h2s (by positivity)
    have hreindex : ∑ k ∈ Finset.Icc 2 B, (k : ℝ) ^ (-2 * s) =
        ∑ m ∈ Finset.Ico 1 B, ((m + 1 : ℕ) : ℝ) ^ (-2 * s) := by
      have hmap : Finset.Icc 2 B = (Finset.Ico 1 B).map (addRightEmbedding 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico, addRightEmbedding_apply]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨m, ⟨h1, h2⟩, hm⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hmap, Finset.sum_map]; rfl
    calc
      ∑ k ∈ Finset.Icc 2 B, (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s
        ≤ ∑ k ∈ Finset.Icc 2 B, (2 : ℝ) * (k : ℝ) ^ (-2 * s) := Finset.sum_le_sum hterm_le
      _ = 2 * ∑ m ∈ Finset.Ico 1 B, ((m + 1 : ℕ) : ℝ) ^ (-2 * s) := by
        rw [← Finset.mul_sum, hreindex]
      _ ≤ 2 * ∑ m ∈ Finset.Ico 1 B, (1 / α) * (((m + 1 : ℕ) : ℝ) ^ α - (m : ℝ) ^ α) := by
        gcongr with m hm; exact hstep m (Finset.mem_Ico.mp hm).1
      _ = (2 / α) * ((B : ℝ) ^ α - (1 : ℝ) ^ α) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun m : ℕ ↦ (m : ℝ) ^ α) (by omega), Nat.cast_one]
        ring
      _ ≤ (2 / α) * (B : ℝ) ^ α := by
        rw [Real.one_rpow]; have : 0 ≤ 2 / α := by positivity
        nlinarith

private lemma dimH_luczakInfOftenSet_le_of_lt {a b c s : ℝ} (ha : 1 < a) (hc1 : 1 < c)
    (hcb : c < b) (hs_low : 1 / (c + 1) < s) (hs_high : s < 1 / 2) :
    dimH (luczakInfOftenSet a b) ≤ ENNReal.ofReal s := by
  have hs0 : 0 < s := lt_trans (by positivity) hs_low
  let α : ℝ := 1 - 2 * s
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let η : ℝ := (s * (c + 1) - 1) / (c - 1)
  have hη_pos : 0 < η := div_pos
    (by have := (div_lt_iff₀ (by linarith : 0 < c + 1)).mp hs_low; linarith) (sub_pos.mpr hc1)
  let C₀ : ℝ := max 1 (2 / α)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Bnd (n r j : ℕ) : ℕ := ⌊((2 : ℝ) ^ (r + 1)) ^ (c ^ (j + 1) / c ^ n)⌋₊
  let Adm (n r : ℕ) : Finset (Fin (n - 1) → ℕ) :=
    Fintype.piFinset fun j : Fin (n - 1) ↦ Finset.Icc 2 (Bnd n r j.1)
  let Idx (M : ℕ) : Type :=
    Σ (n : {n : ℕ // M + 1 ≤ n})
      (r : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)}),
      {d : Fin (n.1 - 1) → ℕ // d ∈ Adm n.1 r.1}
  let coverSet (M : ℕ) (i : Idx M) : Set ℝ :=
    Set.Icc (lurothConvergent i.2.2.1)
      (lurothConvergent i.2.2.1 + lurothCylinderLength i.2.2.1 * (4 / (2 : ℝ) ^ (i.2.1.1 + 1)))
  have hd_ge2 : ∀ {n r : ℕ} {d : Fin (n - 1) → ℕ}, d ∈ Adm n r → ∀ j, 2 ≤ d j := fun hd j ↦
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hd) j)).1
  have hL_le_half : ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ j, 2 ≤ d j) →
      lurothCylinderLength d ≤ (1 / 2 : ℝ) ^ m := by
    intro m d hd
    rw [lurothCylinderLength_def]
    calc
      ∏ j : Fin m, 1 / ((d j : ℝ) * ((d j : ℝ) - 1))
        ≤ ∏ _j : Fin m, (1 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro j _
            have hj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd j
            have : 0 < (d j : ℝ) * ((d j : ℝ) - 1) := by nlinarith
            positivity
          · intro j _
            have hj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd j
            exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by nlinarith)
      _ = (1 / 2 : ℝ) ^ m := by simp
  have hediam_eq : ∀ M (i : Idx M), Metric.ediam (coverSet M i) =
      ENNReal.ofReal (lurothCylinderLength i.2.2.1 * (4 / (2 : ℝ) ^ (i.2.1.1 + 1))) := by
    intro M i
    have hL : 0 ≤ lurothCylinderLength i.2.2.1 := (lurothCylinderLength_pos (hd_ge2 i.2.2.2)).le
    dsimp [coverSet]; rw [Real.ediam_Icc]; congr 1; ring
  have hediam_le : ∀ M (i : Idx M),
      Metric.ediam (coverSet M i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := by
    intro M i
    rw [hediam_eq M i]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr4 : 4 / (2 : ℝ) ^ (i.2.1.1 + 1) ≤ 1 := (div_le_one (by positivity)).mpr <| by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (i.2.1.1 + 1) :=
          pow_le_pow_right₀ (by norm_num) (by have := i.2.1.2.1; omega)
    calc
      lurothCylinderLength i.2.2.1 * (4 / (2 : ℝ) ^ (i.2.1.1 + 1))
        ≤ lurothCylinderLength i.2.2.1 * 1 :=
          mul_le_mul_of_nonneg_left hr4 (lurothCylinderLength_pos (hd_ge2 i.2.2.2)).le
      _ ≤ (1 / 2 : ℝ) ^ (i.1.1 - 1) := by rw [mul_one]; exact hL_le_half (hd_ge2 i.2.2.2)
      _ ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := i.1.2; omega)
  have hr_tend : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hcov : ∀ M : ℕ, luczakInfOftenSet a b ⊆ ⋃ i : Idx M, coverSet M i := by
    classical
    intro M x hx
    rw [mem_luczakInfOftenSet_iff] at hx
    let w : ℕ → ℝ := fun k ↦ Real.log (lurothDigit k x : ℝ) / c ^ k
    have h0_mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    let R : ℝ := max 1 ((Finset.range (M + 1)).sup' ⟨0, h0_mem⟩ w)
    have hex : ∃ k : ℕ, M + 1 ≤ k ∧ R < w k := by
      have hdiv_gt : 1 < b / c := (one_lt_div (zero_lt_one.trans hc1)).mpr hcb
      have htend : Tendsto (fun k : ℕ ↦ Real.log a * (b / c) ^ k) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hdiv_gt).const_mul_atTop (Real.log_pos ha)
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually_gt_atTop R)
      obtain ⟨k, hk_ge, hk_mem⟩ :=
        Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hx.2) (max (M + 1) K₀)
      refine ⟨k, le_trans (le_max_left _ _) hk_ge, ?_⟩
      have hlt_R : R < Real.log a * (b / c) ^ k := hK₀ k (le_trans (le_max_right _ _) hk_ge)
      have hlog_le : b ^ k * Real.log a ≤ Real.log (lurothDigit k x : ℝ) := by
        rw [← Real.log_rpow (zero_lt_one.trans ha)]
        exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans ha) _) hk_mem.2
      have hwk : Real.log a * (b / c) ^ k ≤ w k := by
        dsimp [w]
        rw [div_pow, show Real.log a * (b ^ k / c ^ k) = (b ^ k * Real.log a) / c ^ k by ring]
        exact div_le_div_of_nonneg_right hlog_le (pow_nonneg (zero_lt_one.trans hc1).le k)
      exact hlt_R.trans_le hwk
    let n : ℕ := Nat.find hex
    obtain ⟨hn_ge, hn_gt⟩ := Nat.find_spec hex
    have hn1 : 1 ≤ n := by omega
    have hw_max : ∀ j : ℕ, 1 ≤ j → j < n → w j ≤ w n := by
      intro j _ hjn
      rcases lt_or_ge j (M + 1) with hjM | hjM
      · exact ((Finset.le_sup' w (Finset.mem_range.mpr hjM)).trans (le_max_right 1 _)).trans
          hn_gt.le
      · exact (not_lt.mp fun h ↦ Nat.find_min hex hjn ⟨hjM, h⟩).trans hn_gt.le
    have hexp_lt : Real.exp (c ^ n) < (lurothDigit n x : ℝ) := by
      have h1 : 1 < w n := lt_of_le_of_lt (le_max_left _ _) hn_gt
      have hlog_gt : c ^ n < Real.log (lurothDigit n x : ℝ) := by
        have := (one_lt_div (pow_pos (zero_lt_one.trans hc1) n)).mp h1; linarith
      have hd_pos : 0 < (lurothDigit n x : ℝ) := by have := two_le_lurothDigit hx.1 hn1; positivity
      simpa [Real.exp_log hd_pos] using Real.exp_strictMono hlog_gt
    let dn : ℕ := lurothDigit n x
    have hdn2 : 2 ≤ dn := two_le_lurothDigit hx.1 hn1
    let r : ℕ := Nat.log 2 dn
    have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by simpa using hdn2)
    have hr_low : 2 ^ r ≤ dn := Nat.pow_log_le_self 2 (by omega)
    have hr_high : dn < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) dn
    have hr_exp : Real.exp (c ^ n) < (2 : ℝ) ^ (r + 1) := hexp_lt.trans (by exact_mod_cast hr_high)
    let d : Fin (n - 1) → ℕ := fun j ↦ lurothDigit (j.1 + 1) x
    have hd_adm : d ∈ Adm n r := by
      rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
      refine ⟨two_le_lurothDigit hx.1 (Nat.succ_pos j.1), Nat.le_floor ?_⟩
      have hj_pos : 0 < (d j : ℝ) := by
        have := two_le_lurothDigit hx.1 (Nat.succ_pos j.1); dsimp [d]; positivity
      have hdn_pos : 0 < (dn : ℝ) := by positivity
      have hw_le := hw_max (j.1 + 1) (Nat.succ_pos j.1) (by omega)
      have hlog_le : Real.log (d j : ℝ) ≤ Real.log (dn : ℝ) * (c ^ (j.1 + 1) / c ^ n) := by
        have hc_pos : 0 < c ^ (j.1 + 1) := pow_pos (zero_lt_one.trans hc1) _
        have := (div_le_iff₀ hc_pos).mp hw_le
        dsimp [w, d, dn] at this ⊢
        linarith [show Real.log (dn : ℝ) / c ^ n * c ^ (j.1 + 1) =
          Real.log (dn : ℝ) * (c ^ (j.1 + 1) / c ^ n) by ring]
      calc
        (d j : ℝ) = Real.exp (Real.log (d j : ℝ)) := (Real.exp_log hj_pos).symm
        _ ≤ Real.exp (Real.log (dn : ℝ) * (c ^ (j.1 + 1) / c ^ n)) := Real.exp_monotone hlog_le
        _ = (dn : ℝ) ^ (c ^ (j.1 + 1) / c ^ n) := (Real.rpow_def_of_pos hdn_pos _).symm
        _ ≤ ((2 : ℝ) ^ (r + 1)) ^ (c ^ (j.1 + 1) / c ^ n) :=
          Real.rpow_le_rpow hdn_pos.le (by exact_mod_cast hr_high.le)
            (div_nonneg (pow_nonneg (zero_lt_one.trans hc1).le _)
              (pow_nonneg (zero_lt_one.trans hc1).le _))
    refine Set.mem_iUnion.mpr ⟨⟨⟨n, hn_ge⟩, ⟨r, hr1, hr_exp⟩, ⟨d, hd_adm⟩⟩, ?_⟩
    have hx_cyl : x ∈ lurothCylinder (Fin.snoc (α := fun _ ↦ ℕ) d dn) := by
      rw [mem_lurothCylinder_iff]
      refine ⟨hx.1, fun i ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp [d]
      · simp [dn, show n - 1 + 1 = n by omega]
    have hsnoc_ge2 : ∀ i, 2 ≤ Fin.snoc (α := fun _ ↦ ℕ) d dn i := fun i ↦ by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using (hd_ge2 hd_adm) j
      · simpa using hdn2
    have hIoc := lurothCylinder_eq_Ioc (Nat.succ_pos (n - 1)) hsnoc_ge2
    rw [hIoc, lurothConvergent_snoc, lurothUpperEndpoint_snoc, Set.mem_Ioc] at hx_cyl
    have hL_pos : 0 < lurothCylinderLength d := lurothCylinderLength_pos (hd_ge2 hd_adm)
    have hdn_ge_pow : (2 : ℝ) ^ r ≤ (dn : ℝ) := by exact_mod_cast hr_low
    have h2r_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
    have hdiv_le : 1 / ((dn : ℝ) - 1) ≤ 4 / (2 : ℝ) ^ (r + 1) := by
      rw [pow_succ, div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    dsimp [coverSet]; rw [Set.mem_Icc]
    refine ⟨by linarith [hx_cyl.1, div_pos hL_pos (by linarith : (0 : ℝ) < dn)], ?_⟩
    have : lurothCylinderLength d / ((dn : ℝ) - 1) ≤
        lurothCylinderLength d * (4 / (2 : ℝ) ^ (r + 1)) := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hdiv_le hL_pos.le
    linarith [hx_cyl.2]
  have hinner_sum : ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r →
      (∑ d ∈ Adm n r, (lurothCylinderLength d * (4 / (2 : ℝ) ^ (r + 1))) ^ s) ≤
        (4 : ℝ) ^ s * C₀ ^ (n - 1) * ((2 : ℝ) ^ (r + 1)) ^ (-η) := by
    intro n r hn1 _
    let factor : ℝ := (4 / (2 : ℝ) ^ (r + 1)) ^ s
    have hterm_eq : ∀ d ∈ Adm n r,
        (lurothCylinderLength d * (4 / (2 : ℝ) ^ (r + 1))) ^ s =
          factor * ∏ j : Fin (n - 1), (1 / ((d j : ℝ) * ((d j : ℝ) - 1))) ^ s := by
      intro d hd
      have hL_pos := (lurothCylinderLength_pos (hd_ge2 hd)).le
      rw [Real.mul_rpow hL_pos (by positivity), mul_comm _ factor, lurothCylinderLength_def,
        ← Real.finsetProd_rpow _ _ fun j _ ↦ by
          have hj : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast (hd_ge2 hd) j
          have : 0 < (d j : ℝ) * ((d j : ℝ) - 1) := by nlinarith
          positivity]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    have hprod_sum :
        (∑ d ∈ Adm n r, ∏ j : Fin (n - 1), (1 / ((d j : ℝ) * ((d j : ℝ) - 1))) ^ s) =
          ∏ j : Fin (n - 1),
            ∑ k ∈ Finset.Icc 2 (Bnd n r j.1), (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s :=
      (Finset.prod_univ_sum (fun j : Fin (n - 1) ↦ Finset.Icc 2 (Bnd n r j.1))
        fun _ k ↦ (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s).symm
    rw [hprod_sum]
    let u : ℝ := (2 : ℝ) ^ (r + 1)
    have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
    have hu_pos : 0 < u := by positivity
    have hj_bound : ∀ j : Fin (n - 1),
        (∑ k ∈ Finset.Icc 2 (Bnd n r j.1), (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s) ≤
          C₀ * u ^ (α * (c ^ (j.1 + 1) / c ^ n)) := by
      intro j
      have hexp_pos : 0 ≤ c ^ (j.1 + 1) / c ^ n :=
        div_nonneg (pow_nonneg (zero_lt_one.trans hc1).le _)
          (pow_nonneg (zero_lt_one.trans hc1).le _)
      have hmax_le : max 1 (Bnd n r j.1 : ℝ) ≤ u ^ (c ^ (j.1 + 1) / c ^ n) :=
        max_le (Real.one_le_rpow hu1 hexp_pos) (Nat.floor_le (by positivity))
      calc
        ∑ k ∈ Finset.Icc 2 (Bnd n r j.1), (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s
          ≤ (2 / α) * (max 1 (Bnd n r j.1 : ℝ)) ^ α := sum_Icc_rpow_neg_two_mul_le hs0 hs_high _
        _ ≤ C₀ * (u ^ (c ^ (j.1 + 1) / c ^ n)) ^ α :=
          mul_le_mul (le_max_right 1 _)
            (Real.rpow_le_rpow (by positivity) hmax_le hα_pos.le) (by positivity) hC₀_pos.le
        _ = C₀ * u ^ (α * (c ^ (j.1 + 1) / c ^ n)) := by
          rw [← Real.rpow_mul hu_pos.le, mul_comm _ α]
    have hprod_le :
        (∏ j : Fin (n - 1),
          ∑ k ∈ Finset.Icc 2 (Bnd n r j.1), (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s) ≤
          C₀ ^ (n - 1) * u ^ (∑ j ∈ Finset.range (n - 1), α * (c ^ (j + 1) / c ^ n)) := by
      calc
        (∏ j : Fin (n - 1),
          ∑ k ∈ Finset.Icc 2 (Bnd n r j.1), (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s)
          ≤ ∏ j : Fin (n - 1), C₀ * u ^ (α * (c ^ (j.1 + 1) / c ^ n)) := by
            refine Finset.prod_le_prod₀ ?_ fun j _ ↦ hj_bound j
            intro j _; refine Finset.sum_nonneg fun k hk ↦ ?_
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
            positivity
        _ = C₀ ^ (n - 1) * ∏ j ∈ Finset.range (n - 1), u ^ (α * (c ^ (j + 1) / c ^ n)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Fin.prod_univ_eq_prod_range (fun j ↦ u ^ (α * (c ^ (j + 1) / c ^ n)))]
        _ = C₀ ^ (n - 1) * u ^ (∑ j ∈ Finset.range (n - 1), α * (c ^ (j + 1) / c ^ n)) := by
          rw [Real.rpow_sum_of_pos hu_pos]
    have hexp_sum_le : (∑ j ∈ Finset.range (n - 1), α * (c ^ (j + 1) / c ^ n)) ≤ α / (c - 1) := by
      have hc0 : 0 < c ^ n := pow_pos (zero_lt_one.trans hc1) n
      have hc_sub : 0 < c - 1 := sub_pos.mpr hc1
      have hgeom : ∑ j ∈ Finset.range (n - 1), c ^ (j + 1) =
          c * (c ^ (n - 1) - 1) / (c - 1) := by
        simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hc1.ne', mul_div_assoc]
      have hle_cn : c * (c ^ (n - 1) - 1) ≤ c ^ n := by
        calc c * (c ^ (n - 1) - 1) = c * c ^ (n - 1) - c := by ring
          _ = c ^ n - c := by rw [← pow_succ', show n - 1 + 1 = n by omega]
          _ ≤ c ^ n := by linarith
      calc
        ∑ j ∈ Finset.range (n - 1), α * (c ^ (j + 1) / c ^ n)
          = (α / c ^ n) * ∑ j ∈ Finset.range (n - 1), c ^ (j + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (α * (c * (c ^ (n - 1) - 1))) / (c ^ n * (c - 1)) := by
          rw [hgeom]; field_simp [hc0.ne', hc_sub.ne']
        _ ≤ (α * c ^ n) / (c ^ n * (c - 1)) := by gcongr
        _ = α / (c - 1) := by field_simp [hc0.ne', hc_sub.ne']
    have hfactor_eq : factor = (4 : ℝ) ^ s * u ^ (-s) := by
      dsimp [factor, u]
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hu_pos.le,
        ← Real.rpow_neg hu_pos.le]
    have hη_eq : -s + α / (c - 1) = -η := by
      dsimp [α, η]; have hc_ne : c - 1 ≠ 0 := (sub_pos.mpr hc1).ne'; field_simp [hc_ne]; ring
    calc
      factor * ∏ j : Fin (n - 1),
          ∑ k ∈ Finset.Icc 2 (Bnd n r j.1), (1 / ((k : ℝ) * ((k : ℝ) - 1))) ^ s
        ≤ ((4 : ℝ) ^ s * u ^ (-s)) *
            (C₀ ^ (n - 1) * u ^ (∑ j ∈ Finset.range (n - 1), α * (c ^ (j + 1) / c ^ n))) := by
          rw [← hfactor_eq]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ ≤ ((4 : ℝ) ^ s * u ^ (-s)) * (C₀ ^ (n - 1) * u ^ (α / (c - 1))) := by gcongr
      _ = (4 : ℝ) ^ s * C₀ ^ (n - 1) * u ^ (-η) := by
        rw [show ((4 : ℝ) ^ s * u ^ (-s)) * (C₀ ^ (n - 1) * u ^ (α / (c - 1))) =
          (4 : ℝ) ^ s * C₀ ^ (n - 1) * (u ^ (-s) * u ^ (α / (c - 1))) by ring,
          ← Real.rpow_add hu_pos, hη_eq]
  let q : ℝ := (2 : ℝ) ^ (-η)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have houter_summable : Summable (fun n : ℕ ↦
      (4 : ℝ) ^ s * C₀ ^ n * Real.exp (-η * c ^ n) * (1 / (1 - q))) := by
    have hlim : Tendsto (fun n : ℕ ↦ η * c ^ n - n * (Real.log C₀ + Real.log 2)) atTop atTop := by
      have hdiv : Tendsto (fun n : ℕ ↦
          (Real.log C₀ + Real.log 2) * ((n : ℝ) ^ (1 : ℕ) / c ^ n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_const_div_const_pow_of_one_lt 1 hc1).const_mul (Real.log C₀ + Real.log 2)
      have hcoef : Tendsto (fun n : ℕ ↦
          η - (Real.log C₀ + Real.log 2) * ((n : ℝ) ^ (1 : ℕ) / c ^ n)) atTop (𝓝 (η - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at hcoef
      have hmul := (tendsto_pow_atTop_atTop_of_one_lt hc1).atTop_mul_pos hη_pos hcoef
      refine hmul.congr fun n ↦ ?_
      have hc_ne : c ^ n ≠ 0 := (pow_pos (zero_lt_one.trans hc1) n).ne'
      rw [pow_one]; field_simp [hc_ne]
    have hev : ∀ᶠ n : ℕ in atTop, ‖C₀ ^ n * Real.exp (-η * c ^ n)‖ ≤ (1 / 2 : ℝ) ^ n := by
      filter_upwards [hlim.eventually_ge_atTop 0] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      have hlog : Real.log (C₀ ^ n * Real.exp (-η * c ^ n)) ≤ Real.log ((1 / 2 : ℝ) ^ n) := by
        rw [Real.log_mul (pow_pos hC₀_pos n).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
          Real.log_pow, one_div, Real.log_inv]
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hbase : Summable (fun n : ℕ ↦ C₀ ^ n * Real.exp (-η * c ^ n)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_norm_bounded_eventually_nat hev
    simpa only [mul_assoc] using (hbase.mul_right (1 / (1 - q))).mul_left ((4 : ℝ) ^ s)
  let M_tot : ℝ≥0∞ := ENNReal.ofReal
    (∑' n : ℕ, (4 : ℝ) ^ s * C₀ ^ n * Real.exp (-η * c ^ n) * (1 / (1 - q)))
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum (M := M_tot) hs0.le hr_tend coverSet
    ENNReal.ofReal_ne_top hediam_le hcov fun M ↦ ?_
  rw [tsum_sigma']
  have hn_bound : ∀ n : {n : ℕ // M + 1 ≤ n},
      (∑' sigma_r : Σ (r : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)}),
        {d : Fin (n.1 - 1) → ℕ // d ∈ Adm n.1 r.1},
          Metric.ediam (coverSet M ⟨n, sigma_r.1, sigma_r.2⟩) ^ s) ≤
        ENNReal.ofReal ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * (1 / (1 - q))) := by
    intro n
    rw [tsum_sigma']
    have hex_r : ∃ r : ℕ, 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1) := by
      obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop (Real.exp (c ^ n.1))).exists
      exact ⟨max 1 r, le_max_left 1 r, hr.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    classical
    let r₀ : ℕ := Nat.find hex_r
    obtain ⟨_, hr₀_exp⟩ := Nat.find_spec hex_r
    have hr_term : ∀ r : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)},
        (∑' d : {d : Fin (n.1 - 1) → ℕ // d ∈ Adm n.1 r.1},
          Metric.ediam (coverSet M ⟨n, r, d⟩) ^ s) ≤
          ENNReal.ofReal ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * q ^ (r.1 - r₀)) := by
      intro r
      have hr_ge : r₀ ≤ r.1 := Nat.find_min' hex_r r.2
      rw [tsum_fintype]
      have hcast_sum :
          (∑ d : {d : Fin (n.1 - 1) → ℕ // d ∈ Adm n.1 r.1},
            Metric.ediam (coverSet M ⟨n, r, d⟩) ^ s) =
            ENNReal.ofReal (∑ d ∈ Adm n.1 r.1,
              (lurothCylinderLength d * (4 / (2 : ℝ) ^ (r.1 + 1))) ^ s) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun d hd ↦ Real.rpow_nonneg
            (mul_nonneg (lurothCylinderLength_pos (hd_ge2 hd)).le (by positivity)) s,
          ← Finset.sum_coe_sort (Adm n.1 r.1)]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hediam_eq M ⟨n, r, d⟩, ENNReal.ofReal_rpow_of_pos
          (mul_pos (lurothCylinderLength_pos (hd_ge2 d.2)) (by positivity))]
      rw [hcast_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC_le : C₀ ^ (n.1 - 1) ≤ C₀ ^ n.1 :=
        pow_le_pow_right₀ (le_max_left 1 _) (Nat.sub_le n.1 1)
      have hu_ge : Real.exp (c ^ n.1) * (2 : ℝ) ^ (r.1 - r₀) ≤ (2 : ℝ) ^ (r.1 + 1) := by
        have hpow : (2 : ℝ) ^ (r₀ + 1) * (2 : ℝ) ^ (r.1 - r₀) = (2 : ℝ) ^ (r.1 + 1) := by
          rw [← pow_add, show r₀ + 1 + (r.1 - r₀) = r.1 + 1 by omega]
        rw [← hpow]; exact mul_le_mul_of_nonneg_right hr₀_exp.le (by positivity)
      have hrpow_le : ((2 : ℝ) ^ (r.1 + 1)) ^ (-η) ≤
          Real.exp (-η * c ^ n.1) * q ^ (r.1 - r₀) := by
        calc
          ((2 : ℝ) ^ (r.1 + 1)) ^ (-η)
            ≤ (Real.exp (c ^ n.1) * (2 : ℝ) ^ (r.1 - r₀)) ^ (-η) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith)
          _ = Real.exp (-η * c ^ n.1) * q ^ (r.1 - r₀) := by
            rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
              mul_comm (c ^ n.1), ← Real.rpow_natCast 2, ← Real.rpow_mul (by norm_num),
              mul_comm ((r.1 - r₀ : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      calc
        ∑ d ∈ Adm n.1 r.1, (lurothCylinderLength d * (4 / (2 : ℝ) ^ (r.1 + 1))) ^ s
          ≤ (4 : ℝ) ^ s * C₀ ^ (n.1 - 1) * ((2 : ℝ) ^ (r.1 + 1)) ^ (-η) :=
            hinner_sum n.1 r.1 (by have := n.2; omega) r.2.1
        _ ≤ (4 : ℝ) ^ s * C₀ ^ n.1 * (Real.exp (-η * c ^ n.1) * q ^ (r.1 - r₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC_le (by positivity)) hrpow_le
            (by positivity) (by positivity)
        _ = (4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * q ^ (r.1 - r₀) := by ring
    let injR : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)} → ℕ := fun r ↦ r.1 - r₀
    have hinjR : Function.Injective injR := fun r₁ r₂ h ↦ by
      have h1 := Nat.find_min' hex_r r₁.2; have h2 := Nat.find_min' hex_r r₂.2
      exact Subtype.ext (by dsimp [injR] at h; omega)
    calc
      (∑' r : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)},
        ∑' d : {d : Fin (n.1 - 1) → ℕ // d ∈ Adm n.1 r.1},
          Metric.ediam (coverSet M ⟨n, r, d⟩) ^ s)
        ≤ ∑' r : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)},
            ENNReal.ofReal
              ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * q ^ (injR r)) :=
          tsum_le_tsum hr_term
      _ ≤ ∑' m : ℕ, ENNReal.ofReal
            ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * q ^ m) :=
          tsum_comp_le_tsum_of_injective hinjR
            (fun m ↦ ENNReal.ofReal ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * q ^ m))
      _ = ENNReal.ofReal
            ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * (1 / (1 - q))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1, one_div]
  calc
    (∑' n : {n : ℕ // M + 1 ≤ n},
      ∑' sigma_r : Σ (r : {r : ℕ // 1 ≤ r ∧ Real.exp (c ^ n.1) < (2 : ℝ) ^ (r + 1)}),
        {d : Fin (n.1 - 1) → ℕ // d ∈ Adm n.1 r.1},
          Metric.ediam (coverSet M ⟨n, sigma_r.1, sigma_r.2⟩) ^ s)
      ≤ ∑' n : {n : ℕ // M + 1 ≤ n},
          ENNReal.ofReal ((4 : ℝ) ^ s * C₀ ^ n.1 * Real.exp (-η * c ^ n.1) * (1 / (1 - q))) :=
        tsum_le_tsum hn_bound
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ s * C₀ ^ n * Real.exp (-η * c ^ n) * (1 / (1 - q))) :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun n ↦ ENNReal.ofReal ((4 : ℝ) ^ s * C₀ ^ n * Real.exp (-η * c ^ n) * (1 / (1 - q))))
    _ = M_tot := (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) houter_summable).symm

private lemma dimH_luczakInfOftenSet_le {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (luczakInfOftenSet a b) ≤ ENNReal.ofReal (1 / (b + 1)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact le_top
  · have hy_pos : 0 < 1 / (b + 1) := by positivity
    have hlt_real : 1 / (b + 1) < y.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hy_pos.le hy_top).mp hy
    have hhalf : 1 / (b + 1) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    let s : ℝ := min ((1 / (b + 1) + 1 / 2) / 2) y.toReal
    have hs_gt : 1 / (b + 1) < s := lt_min (by linarith) hlt_real
    have hs_lt_half : s < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs_le_y : s ≤ y.toReal := min_le_right _ _
    have hs_pos : 0 < s := hy_pos.trans hs_gt
    have h1s_b : 1 / s - 1 < b := by
      have := (one_div_lt hs_pos (by linarith : 0 < b + 1)).mpr hs_gt; linarith
    let c : ℝ := max ((1 + b) / 2) ((1 / s - 1 + b) / 2)
    have hc_gt1 : 1 < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hc_lt_b : c < b := max_lt (by linarith) (by linarith)
    have hs_gt_c : 1 / (c + 1) < s := by
      have : 1 / s - 1 < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact (one_div_lt (by linarith) hs_pos).mpr (by linarith)
    calc
      dimH (luczakInfOftenSet a b) ≤ ENNReal.ofReal s :=
        dimH_luczakInfOftenSet_le_of_lt ha hc_gt1 hc_lt_b hs_gt_c hs_lt_half
      _ ≤ ENNReal.ofReal y.toReal := ENNReal.ofReal_le_ofReal hs_le_y
      _ = y := ENNReal.ofReal_toReal hy_top

/-- **Łuczak-type theorem for Lüroth series (all-time set)**: for all $a > 1$ and $b > 1$,
$\dim_{\mathrm{H}} E(a, b) = \frac{1}{b + 1}$. -/
theorem dimH_luczakAllSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (luczakAllSet a b) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm
    ((dimH_mono (luczakAllSet_subset_luczakInfOftenSet a b)).trans
      (dimH_luczakInfOftenSet_le ha hb))
    (le_dimH_luczakAllSet ha hb)

/-- **Łuczak-type theorem for Lüroth series (limsup set)**: for all $a > 1$ and $b > 1$,
$\dim_{\mathrm{H}} \widetilde{E}(a, b) = \frac{1}{b + 1}$. -/
theorem dimH_luczakInfOftenSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (luczakInfOftenSet a b) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm (dimH_luczakInfOftenSet_le ha hb)
    ((le_dimH_luczakAllSet ha hb).trans (dimH_mono (luczakAllSet_subset_luczakInfOftenSet a b)))


end Papers.arxiv_2306_06886
end
