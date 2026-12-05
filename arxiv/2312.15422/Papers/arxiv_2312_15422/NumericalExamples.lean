module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Sekitani, Yu Zhao, "Closest
   targets in Russell graph measure of strongly monotonic efficiency for an extended facet
   production possibility set", arXiv:2312.15422v1, https://arxiv.org/abs/2312.15422. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15422.Comparisons

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Examples, Hybrid Frontier Counterexample, and Source Discrepancy Witnesses

This module formalizes all concrete numerical examples, the hybrid frontier DEA model $M$, its
5-DMU strong-monotonicity counterexample, and compiling witnesses for the four source-level
mathematical discrepancies under standard Lean axioms:

1. **Two-FDEF numerical example and airline/3-FDEF free-lunch examples**:
   - `table1X`, `table1Y`, `table1V`, `table1U`, `table1Psi`, `table1_vrsPPS_frontiers_and_fdefs`,
     and `table1_exfaPPS_freeLunch`.
   - `table2_efficient_DMUs`, `table2_sbmMeasure_D_and_E`, `table2_rmMeasure_values`,
     `table2_maxRM_values_and_mono`, `table2_maxSBM_values`, and `table2_optimal_projections`.
   - `table3_airline_freeLunch` and `section52_threeFDEF_freeLunch`.
2. **Hybrid strongly-efficient-frontier model $M$ and monotonicity failure**:
   - `hybridModelM` ($M(\bm{x}, \bm{y})$), `appendixAX`, `appendixAY`,
     `appendixA_fdef_and_efficient_DMUs`, `appendixA_aux_antitone_max`,
     `appendixA_hybridModelM_counterexample`, and `appendixA_supporting_hyperplane`.
3. **Compiling source discrepancy witnesses**:
   - `errata_table3_airline_subscript_sep`, `errata_decrease_sign_counterexample`,
     `errata_table2_E_projection_not_mem`, and `errata_appendixA_hyperplane_const`.

## Main declarations

- `table1X`, `table1Y`, `table1V`, `table1U`, `table1Psi`, `table1_vrsPPS_frontiers_and_fdefs`,
  `table1_exfaPPS_freeLunch`
- `table2_efficient_DMUs`, `table2_sbmMeasure_D_and_E`, `table2_rmMeasure_values`,
  `table2_maxRM_values_and_mono`, `table2_maxSBM_values`, `table2_optimal_projections`
- `table3_airline_freeLunch`, `section52_threeFDEF_freeLunch`
- `hybridModelM`, `appendixAX`, `appendixAY`, `appendixA_fdef_and_efficient_DMUs`,
  `appendixA_aux_antitone_max`, `appendixA_hybridModelM_counterexample`,
  `appendixA_supporting_hyperplane`
- `errata_table3_airline_subscript_sep`, `errata_decrease_sign_counterexample`,
  `errata_table2_E_projection_not_mem`, `errata_appendixA_hyperplane_const`

## Source correspondence

- Source: Kazuyuki Sekitani and Yu Zhao, `arXiv:2312.15422v1` (`JORS_checked2.tex`)
- `\label{tab51}`, `\label{fig01}`: `table1X`, `table1Y`, `table1V`, `table1U`, `table1Psi`,
  `table1_vrsPPS_frontiers_and_fdefs`, `table1_exfaPPS_freeLunch`
- `\label{Tab3}`: `table3_airline_freeLunch`
- `\label{RM'}`, `\label{tab2}`: `table2_efficient_DMUs`, `table2_sbmMeasure_D_and_E`,
  `table2_rmMeasure_values`, `table2_maxRM_values_and_mono`, `table2_maxSBM_values`,
  `table2_optimal_projections`, `section52_threeFDEF_freeLunch`
- `\label{addapendix2}`, `\label{am01}`--`\label{maxAlpha}`: `hybridModelM`, `appendixAX`,
  `appendixAY`, `appendixA_fdef_and_efficient_DMUs`, `appendixA_aux_antitone_max`,
  `appendixA_hybridModelM_counterexample`, `appendixA_supporting_hyperplane`

## Formalization Notes

- `\label{Tab3}` display: `errata_table3_airline_subscript_sep`
- `\label{decrease}`: `errata_decrease_sign_counterexample`
- `\label{tab2}` row $E$: `errata_table2_E_projection_not_mem`
- `\label{addapendix2}` hyperplane: `errata_appendixA_hyperplane_const`
-/

@[expose] public section

namespace Papers.arxiv_2312_15422

/-! ### 1. Numerical Examples: Two-FDEF Example, Airline FDEF, and Three-FDEF Free Lunch -/

section NumericalExamples

@[simp]
private lemma vec1_apply' {α : Type*} (a : α) (i : Fin 1) : vec1 a i = a := rfl

@[simp]
private lemma vec2_zero' {α : Type*} (a b : α) : vec2 a b 0 = a := rfl

@[simp]
private lemma vec2_one' {α : Type*} (a b : α) : vec2 a b 1 = b := rfl

@[simp]
private lemma vec3_zero' {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl

@[simp]
private lemma vec3_one' {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl

@[simp]
private lemma vec3_two' {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl

@[simp]
private lemma vec4_zero' (a b c d : ℝ) : vec4 a b c d 0 = a := rfl

@[simp]
private lemma vec4_one' (a b c d : ℝ) : vec4 a b c d 1 = b := rfl

@[simp]
private lemma vec4_two' (a b c d : ℝ) : vec4 a b c d 2 = c := rfl

@[simp]
private lemma vec4_three' (a b c d : ℝ) : vec4 a b c d 3 = d := rfl

private def vec5 (a b c d e : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

@[simp]
private lemma vec5_zero (a b c d e : ℝ) : vec5 a b c d e 0 = a := rfl

@[simp]
private lemma vec5_one (a b c d e : ℝ) : vec5 a b c d e 1 = b := rfl

@[simp]
private lemma vec5_two (a b c d e : ℝ) : vec5 a b c d e 2 = c := rfl

@[simp]
private lemma vec5_three (a b c d e : ℝ) : vec5 a b c d e 3 = d := rfl

@[simp]
private lemma vec5_four (a b c d e : ℝ) : vec5 a b c d e 4 = e := rfl

private def vec6 (a b c d e f : ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e
  | ⟨5, _⟩ => f

@[simp] private lemma vec6_0 (a b c d e f : ℝ) : vec6 a b c d e f 0 = a := rfl
@[simp] private lemma vec6_1 (a b c d e f : ℝ) : vec6 a b c d e f 1 = b := rfl
@[simp] private lemma vec6_2 (a b c d e f : ℝ) : vec6 a b c d e f 2 = c := rfl
@[simp] private lemma vec6_3 (a b c d e f : ℝ) : vec6 a b c d e f 3 = d := rfl
@[simp] private lemma vec6_4 (a b c d e f : ℝ) : vec6 a b c d e f 4 = e := rfl
@[simp] private lemma vec6_5 (a b c d e f : ℝ) : vec6 a b c d e f 5 = f := rfl

/-- Observed inputs of the six DMUs $A=(1,4)$, $B=(2,5)$, $C=(5,6)$, $D=(1,2)$, $E=(3/2,2)$,
$F=(20,2)$ in the single-input, single-output numerical example. -/
noncomputable def table1X : Fin 6 → Fin 1 → ℝ
  | ⟨0, _⟩ => vec1 1
  | ⟨1, _⟩ => vec1 2
  | ⟨2, _⟩ => vec1 5
  | ⟨3, _⟩ => vec1 1
  | ⟨4, _⟩ => vec1 (3 / 2)
  | ⟨5, _⟩ => vec1 20

/-- Observed outputs of the six DMUs $A=(1,4)$, $B=(2,5)$, $C=(5,6)$, $D=(1,2)$, $E=(3/2,2)$,
$F=(20,2)$ in the single-input, single-output numerical example. -/
def table1Y : Fin 6 → Fin 1 → ℝ
  | ⟨0, _⟩ => vec1 4
  | ⟨1, _⟩ => vec1 5
  | ⟨2, _⟩ => vec1 6
  | ⟨3, _⟩ => vec1 2
  | ⟨4, _⟩ => vec1 2
  | ⟨5, _⟩ => vec1 2

/-- Input normal matrix for the two-FDEF numerical example. -/
def table1V : Fin 2 → Fin 1 → ℝ
  | ⟨0, _⟩ => vec1 1
  | ⟨1, _⟩ => vec1 1

/-- Output normal matrix for the two-FDEF numerical example. -/
def table1U : Fin 2 → Fin 1 → ℝ
  | ⟨0, _⟩ => vec1 1
  | ⟨1, _⟩ => vec1 3

/-- Right-hand side vector for the two-FDEF numerical example. -/
def table1Psi : Fin 2 → ℝ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 13

private lemma table1V_pos : ∀ k i, 0 < table1V k i := fun k i ↦ by
  fin_cases k <;> fin_cases i <;> norm_num [table1V]

private lemma table1U_pos : ∀ k r, 0 < table1U k r := fun k r ↦ by
  fin_cases k <;> fin_cases r <;> norm_num [table1U]

private lemma mem_table1VRS_iff (x y : Fin 1 → ℝ) :
    (x, y) ∈ vrsPPS table1X table1Y ↔
      1 ≤ x 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ x 0 + 3 ∧ 3 * y 0 ≤ x 0 + 13 ∧ y 0 ≤ 6 := by
  constructor
  · rintro ⟨_, hy0, lam, hlam0, hlam1, hx, hy⟩
    have hsum1 : lam 0 + lam 1 + lam 2 + lam 3 + lam 4 + lam 5 = 1 := by
      simpa [Fin.sum_univ_six, add_assoc] using hlam1
    have hx0 := hx 0; have hy0' := hy 0
    simp only [Fin.sum_univ_six, table1X, table1Y, vec1_apply'] at hx0 hy0'
    refine ⟨?_, hy0 0, ?_, ?_, ?_⟩ <;>
      linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4, hlam0 5]
  · rintro ⟨hx1, hy0, hseg1, hseg2, hy6⟩
    refine ⟨fun i ↦ by fin_cases i; dsimp; linarith, fun r ↦ by fin_cases r; exact hy0, ?_⟩
    rcases le_or_gt (x 0) 2 with hx2 | hx2
    · refine ⟨vec6 (2 - x 0) (x 0 - 1) 0 0 0 0,
        fun j ↦ by fin_cases j <;> simp <;> linarith,
        by simp [Fin.sum_univ_six]; ring,
        fun i ↦ by fin_cases i; simp [Fin.sum_univ_six, table1X]; linarith,
        fun r ↦ by fin_cases r; simp [Fin.sum_univ_six, table1Y]; linarith⟩
    · rcases le_or_gt (x 0) 5 with hx5 | hx5
      · refine ⟨vec6 0 ((5 - x 0) / 3) ((x 0 - 2) / 3) 0 0 0,
          fun j ↦ by fin_cases j <;> simp <;> linarith,
          by simp [Fin.sum_univ_six]; ring,
          fun i ↦ by fin_cases i; simp [Fin.sum_univ_six, table1X]; linarith,
          fun r ↦ by fin_cases r; simp [Fin.sum_univ_six, table1Y]; linarith⟩
      · refine ⟨vec6 0 0 1 0 0 0,
          fun j ↦ by fin_cases j <;> norm_num,
          by simp [Fin.sum_univ_six],
          fun i ↦ by fin_cases i; simp [Fin.sum_univ_six, table1X]; linarith,
          fun r ↦ by fin_cases r; simp [Fin.sum_univ_six, table1Y]; linarith⟩

private lemma mem_table1Exfa_iff (x : Fin 1 → ℝ) (y : Fin 1 → ℝ) :
    (x, y) ∈ exfaPPS table1V table1U table1Psi ↔
      0 ≤ x 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ x 0 + 3 ∧ 3 * y 0 ≤ x 0 + 13 := by
  rw [mem_exfaPPS_iff]
  simp only [Fin.forall_fin_one, Fin.forall_fin_two, dotProduct, Fin.sum_univ_one]
  dsimp [table1V, table1U, table1Psi]
  constructor
  · rintro ⟨hx, hy, h0, h1⟩; exact ⟨hx, hy, by linarith, by linarith⟩
  · rintro ⟨hx, hy, h0, h1⟩; exact ⟨hx, hy, by linarith, by linarith⟩

private lemma mem_table1Strong_iff (x : Fin 1 → ℝ) (y : Fin 1 → ℝ) :
    (x, y) ∈ stronglyEfficientFrontier (exfaPPS table1V table1U table1Psi) ↔
      (x, y) ∈ exfaPPS table1V table1U table1Psi ∧
        (y 0 = x 0 + 3 ∨ 3 * y 0 = x 0 + 13) := by
  rw [mem_stronglyEfficientFrontier_exfaPPS_iff (by norm_num) (by norm_num)
    table1V_pos table1U_pos, Fin.exists_fin_two]
  simp only [dotProduct, Fin.sum_univ_one]
  dsimp [table1V, table1U, table1Psi]
  constructor
  · rintro ⟨hp, h | h⟩
    · exact ⟨hp, Or.inl (by linarith)⟩
    · exact ⟨hp, Or.inr (by linarith)⟩
  · rintro ⟨hp, h | h⟩
    · exact ⟨hp, Or.inl (by linarith)⟩
    · exact ⟨hp, Or.inr (by linarith)⟩

private lemma dim_one_of_two_distinct_points {F : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))}
    {v u : Fin 1 → ℝ} {psi : ℝ} (hu : u 0 ≠ 0)
    (hFeq : ∀ p ∈ F, -(v ⬝ᵥ p.1) + u ⬝ᵥ p.2 - psi = 0)
    {p₀ p₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ)} (hp₀ : p₀ ∈ F) (hp₁ : p₁ ∈ F) (hne : p₁.1 0 ≠ p₀.1 0) :
    Module.finrank ℝ (vectorSpan ℝ F) = 1 := by
  let ell : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ -(v ⬝ᵥ z.1) + u ⬝ᵥ z.2
      map_add' := fun a b ↦ by simp [dotProduct]; ring
      map_smul' := fun c a ↦ by simp [dotProduct]; ring }
  have hle_ker : vectorSpan ℝ F ≤ LinearMap.ker ell := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
    rintro _ ⟨p, hpF, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h1 := sub_eq_zero.mp (hFeq p hpF)
    have h0 := sub_eq_zero.mp (hFeq p₀ hp₀)
    simp only [vsub_eq_sub, ell, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
      dotProduct_sub]
    linarith
  have hsurj : Function.Surjective ell := fun r ↦
    ⟨(0, vec1 (r / u 0)), by simp [ell, dotProduct, mul_div_cancel₀ _ hu]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker ell) = 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker ell
    have hrange : LinearMap.range ell = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hprod : Module.finrank ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) = 2 := by
      simp [Module.finrank_prod]
    rw [hrange, finrank_top, Module.finrank_self, hprod] at hrank
    omega
  have hupper : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1 :=
    (Submodule.finrank_mono hle_ker).trans_eq hker_dim
  have hw_mem : p₁ - p₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hp₁ hp₀
  have hw_ne : p₁ - p₀ ≠ 0 := fun h ↦ hne (sub_eq_zero.mp
    (congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) h))
  have hli : LinearIndependent ℝ ![p₁ - p₀] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    fin_cases idx
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hw_ne
  have hspan_le : Submodule.span ℝ (Set.range ![p₁ - p₀]) ≤ vectorSpan ℝ F := by
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    fin_cases idx; exact hw_mem
  have hlower : 1 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![p₁ - p₀])) = 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    linarith [Submodule.finrank_mono hspan_le]
  omega

/-- **Complete frontier and FDEF structure of the six-DMU numerical example**:
1. The VRS production possibility set $P$ generated by $A, B, C, D, E, F$ coincides with the VRS
   set generated by the three efficient DMUs $A=(1,4), B=(2,5), C=(5,6)$;
2. $\partial^s(P) = \{(x,y) \mid x - y + 3 = 0,\; 1 \le x \le 2\} \cup
   \{(x,y) \mid x - 3y + 13 = 0,\; 2 \le x \le 5\}$;
3. Both segments $AB$ and $BC$ are full-dimensional efficient facets (`IsFDEF`) of $P$;
4. $P$ does not allow free lunch;
5. $\partial^w(P_{\mathrm{EXFA}}) = \partial^s(P_{\mathrm{EXFA}}) \cup
   \{(0, y) \mid 0 \le y \le 3\}$. -/
theorem table1_vrsPPS_frontiers_and_fdefs :
    let P := vrsPPS table1X table1Y
    let Pabc := vrsPPS (vec3 (vec1 1) (vec1 2) (vec1 5)) (vec3 (vec1 4) (vec1 5) (vec1 6))
    let Q := exfaPPS table1V table1U table1Psi
    P = Pabc ∧
      (∀ x y : Fin 1 → ℝ, (x, y) ∈ stronglyEfficientFrontier P ↔
        (x 0 - y 0 + 3 = 0 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2) ∨
        (x 0 - 3 * y 0 + 13 = 0 ∧ 2 ≤ x 0 ∧ x 0 ≤ 5)) ∧
      (∀ k : Fin 2, IsFDEF P {p ∈ P | -(table1V k ⬝ᵥ p.1) + table1U k ⬝ᵥ p.2 - table1Psi k = 0}) ∧
      ¬ AllowsFreeLunch P ∧
      (∀ x y : Fin 1 → ℝ, (x, y) ∈ weaklyEfficientFrontier Q ↔
        (x, y) ∈ stronglyEfficientFrontier Q ∨ (x 0 = 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ 3)) := by
  intro P Pabc Q
  have hP_eq : P = Pabc := by
    ext ⟨x, y⟩
    rw [mem_table1VRS_iff]
    constructor
    · rintro ⟨hx1, hy0, hseg1, hseg2, hy6⟩
      refine ⟨fun i ↦ by fin_cases i; dsimp; linarith, fun r ↦ by fin_cases r; exact hy0, ?_⟩
      rcases le_or_gt (x 0) 2 with hx2 | hx2
      · exact ⟨vec3 (2 - x 0) (x 0 - 1) 0, fun j ↦ by fin_cases j <;> simp <;> linarith,
          by simp [Fin.sum_univ_three]; ring,
          fun i ↦ by fin_cases i; simp [Fin.sum_univ_three]; linarith,
          fun r ↦ by fin_cases r; simp [Fin.sum_univ_three]; linarith⟩
      · rcases le_or_gt (x 0) 5 with hx5 | hx5
        · exact ⟨vec3 0 ((5 - x 0) / 3) ((x 0 - 2) / 3),
            fun j ↦ by fin_cases j <;> simp <;> linarith,
            by simp [Fin.sum_univ_three]; ring,
            fun i ↦ by fin_cases i; simp [Fin.sum_univ_three]; linarith,
            fun r ↦ by fin_cases r; simp [Fin.sum_univ_three]; linarith⟩
        · exact ⟨vec3 0 0 1, fun j ↦ by fin_cases j <;> norm_num,
            by simp [Fin.sum_univ_three],
            fun i ↦ by fin_cases i; simp [Fin.sum_univ_three]; linarith,
            fun r ↦ by fin_cases r; simp [Fin.sum_univ_three]; linarith⟩
    · rintro ⟨_, hy0, lam, hlam0, hlam1, hx, hy⟩
      rw [Fin.sum_univ_three] at hlam1
      have hx0 := hx 0; have hy0' := hy 0
      simp only [Fin.sum_univ_three, vec3_zero', vec3_one', vec3_two', vec1_apply'] at hx0 hy0'
      exact ⟨by linarith [hlam0 0, hlam0 1, hlam0 2], hy0 0,
        by linarith [hlam0 0, hlam0 1, hlam0 2], by linarith [hlam0 0, hlam0 1, hlam0 2],
        by linarith [hlam0 0, hlam0 1, hlam0 2]⟩
  have hStrongP : ∀ x y : Fin 1 → ℝ, (x, y) ∈ stronglyEfficientFrontier P ↔
      (x 0 - y 0 + 3 = 0 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2) ∨
      (x 0 - 3 * y 0 + 13 = 0 ∧ 2 ≤ x 0 ∧ x 0 ≤ 5) := by
    intro x y
    constructor
    · rintro ⟨hp, hmax⟩
      rw [mem_table1VRS_iff] at hp
      obtain ⟨hx1, hy0, hseg1, hseg2, hy6⟩ := hp
      rcases le_or_gt (x 0) 2 with hx2 | hx2
      · left
        refine ⟨?_, hx1, hx2⟩
        by_contra hne
        have hlt : y 0 < x 0 + 3 := lt_of_le_of_ne hseg1 fun h ↦ hne (by linarith)
        have hqP : (x, vec1 (x 0 + 3)) ∈ P :=
          (mem_table1VRS_iff _ _).mpr
            ⟨hx1, by simp; linarith, by simp, by simp; linarith, by simp; linarith⟩
        refine hmax (x, vec1 (x 0 + 3)) (fun h ↦ ?_) le_rfl
          (fun r ↦ by fin_cases r; exact hlt.le) hqP
        exact hlt.ne' (congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0) h)
      · rcases le_or_gt (x 0) 5 with hx5 | hx5
        · right
          refine ⟨?_, hx2.le, hx5⟩
          by_contra hne
          have hlt : 3 * y 0 < x 0 + 13 := lt_of_le_of_ne hseg2 fun h ↦ hne (by linarith)
          have hqP : (x, vec1 ((x 0 + 13) / 3)) ∈ P :=
            (mem_table1VRS_iff _ _).mpr
              ⟨hx1, by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
          refine hmax (x, vec1 ((x 0 + 13) / 3)) (fun h ↦ ?_) le_rfl
            (fun r ↦ by fin_cases r; dsimp; linarith) hqP
          have hy_eq := congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0) h
          dsimp at hy_eq; linarith
        · exfalso
          have hqP : (vec1 5, vec1 6) ∈ P := (mem_table1VRS_iff _ _).mpr (by norm_num)
          refine hmax (vec1 5, vec1 6) (fun h ↦ ?_) (fun i ↦ by fin_cases i; exact hx5.le)
            (fun r ↦ by fin_cases r; exact hy6) hqP
          have hx_eq := congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) h
          dsimp at hx_eq; linarith
    · intro hcases
      have hp : (x, y) ∈ P := by
        rw [mem_table1VRS_iff]
        rcases hcases with ⟨heq, hx1, hx2⟩ | ⟨heq, hx2, hx5⟩ <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      refine ⟨hp, fun ⟨qx, qy⟩ hne hqx hqy hqP ↦ ?_⟩
      rw [mem_table1VRS_iff] at hqP
      have hqx0 := hqx 0; have hqy0 := hqy 0
      have eqx : qx 0 = x 0 := by rcases hcases with ⟨heq, _, _⟩ | ⟨heq, _, _⟩ <;> linarith
      have eqy : qy 0 = y 0 := by rcases hcases with ⟨heq, _, _⟩ | ⟨heq, _, _⟩ <;> linarith
      exact hne (Prod.ext (funext fun i ↦ by fin_cases i; exact eqx)
        (funext fun r ↦ by fin_cases r; exact eqy))
  have hSupp : ∀ k : Fin 2, ∀ p ∈ P, -(table1V k ⬝ᵥ p.1) + table1U k ⬝ᵥ p.2 - table1Psi k ≤ 0 := by
    intro k ⟨px, py⟩ hp
    rw [mem_table1VRS_iff] at hp
    fin_cases k <;> (simp [table1V, table1U, table1Psi, dotProduct]; linarith)
  have hFDEF : ∀ k : Fin 2,
      IsFDEF P {p ∈ P | -(table1V k ⬝ᵥ p.1) + table1U k ⬝ᵥ p.2 - table1Psi k = 0} := by
    intro k
    fin_cases k
    · let F₀ := {p ∈ P | -(table1V 0 ⬝ᵥ p.1) + table1U 0 ⬝ᵥ p.2 - table1Psi 0 = 0}
      have hA : (vec1 1, vec1 4) ∈ F₀ :=
        ⟨(mem_table1VRS_iff _ _).mpr (by norm_num),
          by simp [table1V, table1U, table1Psi, dotProduct]; norm_num⟩
      have hB : (vec1 2, vec1 5) ∈ F₀ :=
        ⟨(mem_table1VRS_iff _ _).mpr (by norm_num),
          by simp [table1V, table1U, table1Psi, dotProduct]; norm_num⟩
      have hFeff : F₀ ⊆ stronglyEfficientFrontier P := by
        rintro ⟨px, py⟩ ⟨hpP, hpeq⟩
        rw [hStrongP]; left
        have hp' := (mem_table1VRS_iff _ _).mp hpP
        simp only [table1V, table1U, table1Psi, dotProduct, Fin.sum_univ_one, vec1_apply'] at hpeq
        exact ⟨by linarith, hp'.1, by linarith⟩
      exact ⟨⟨⟨fun _ h ↦ h.1, table1V 0, table1U 0, table1Psi 0,
        fun i ↦ (table1V_pos 0 i).le, fun r ↦ (table1U_pos 0 r).le, hSupp 0, rfl⟩, hFeff⟩,
        ⟨_, hA⟩, by omega,
        dim_one_of_two_distinct_points (by norm_num [table1U]) (fun _ h ↦ h.2) hA hB (by norm_num)⟩
    · let F₁ := {p ∈ P | -(table1V 1 ⬝ᵥ p.1) + table1U 1 ⬝ᵥ p.2 - table1Psi 1 = 0}
      have hB : (vec1 2, vec1 5) ∈ F₁ :=
        ⟨(mem_table1VRS_iff _ _).mpr (by norm_num),
          by simp [table1V, table1U, table1Psi, dotProduct]; norm_num⟩
      have hC : (vec1 5, vec1 6) ∈ F₁ :=
        ⟨(mem_table1VRS_iff _ _).mpr (by norm_num),
          by simp [table1V, table1U, table1Psi, dotProduct]; norm_num⟩
      have hFeff : F₁ ⊆ stronglyEfficientFrontier P := by
        rintro ⟨px, py⟩ ⟨hpP, hpeq⟩
        rw [hStrongP]; right
        have hp' := (mem_table1VRS_iff _ _).mp hpP
        simp only [table1V, table1U, table1Psi, dotProduct, Fin.sum_univ_one, vec1_apply'] at hpeq
        exact ⟨by linarith, by linarith, by linarith⟩
      exact ⟨⟨⟨fun _ h ↦ h.1, table1V 1, table1U 1, table1Psi 1,
        fun i ↦ (table1V_pos 1 i).le, fun r ↦ (table1U_pos 1 r).le, hSupp 1, rfl⟩, hFeff⟩,
        ⟨_, hB⟩, by omega,
        dim_one_of_two_distinct_points (by norm_num [table1U]) (fun _ h ↦ h.2) hB hC (by norm_num)⟩
  have hnoFL : ¬ AllowsFreeLunch P := by
    rintro ⟨y, hmem, _, _, _⟩
    have h0 := ((mem_table1VRS_iff 0 y).mp hmem).1
    norm_num at h0
  have hWeakQ : ∀ x y : Fin 1 → ℝ, (x, y) ∈ weaklyEfficientFrontier Q ↔
      (x, y) ∈ stronglyEfficientFrontier Q ∨ (x 0 = 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ 3) := by
    intro x y
    rw [mem_weaklyEfficientFrontier_exfaPPS_iff (by norm_num) (by norm_num) (by norm_num)
      table1V_pos table1U_pos,
      mem_stronglyEfficientFrontier_exfaPPS_iff (by norm_num) (by norm_num) table1V_pos table1U_pos]
    constructor
    · rintro ⟨hp, ⟨i, hi⟩ | hk⟩
      · fin_cases i
        dsimp at hi
        have hp' := (mem_table1Exfa_iff x y).mp hp
        exact Or.inr ⟨hi, hp'.2.1, by linarith⟩
      · exact Or.inl ⟨hp, hk⟩
    · rintro (⟨hp, hk⟩ | ⟨hx0, hy0, hy3⟩)
      · exact ⟨hp, Or.inr hk⟩
      · refine ⟨(mem_table1Exfa_iff x y).mpr ⟨by linarith, hy0, by linarith, by linarith⟩,
          Or.inl ⟨0, hx0⟩⟩
  exact ⟨hP_eq, hStrongP, hFDEF, hnoFL, hWeakQ⟩

/-- **Free-lunch vectors in the two-FDEF numerical example**:
$(0, y)$ is a free-lunch vector for every $0 < y \le 3$, and $P_{\mathrm{EXFA}}$ allows free
lunch. -/
theorem table1_exfaPPS_freeLunch {y : ℝ} (hy0 : 0 < y) (hy3 : y ≤ 3) :
    IsFreeLunchPair (exfaPPS table1V table1U table1Psi) (0, vec1 y) ∧
      AllowsFreeLunch (exfaPPS table1V table1U table1Psi) := by
  have hmem : (0, vec1 y) ∈ exfaPPS table1V table1U table1Psi :=
    (mem_table1Exfa_iff 0 (vec1 y)).mpr
      ⟨le_rfl, hy0.le, by simp [hy3], by simp; linarith⟩
  have hfl : IsFreeLunchPair (exfaPPS table1V table1U table1Psi) (0, vec1 y) :=
    ⟨hmem, rfl, fun r ↦ by fin_cases r; exact hy0.le,
      fun heq ↦ hy0.ne' (congrFun heq 0)⟩
  exact ⟨hfl, vec1 y, hfl⟩

private lemma table2_isSBMOptimal_y2 (x : Fin 1 → ℝ) :
    IsSBMOptimal (exfaPPS table1V table1U table1Psi) x (vec1 2) (vec1 0) (vec1 (3 / 2)) :=
  ⟨⟨fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num,
      (mem_table1Exfa_iff _ _).mpr (by simp only [vec1_apply']; norm_num)⟩,
    fun _ _ hf ↦ by
      have h0 := sbmObj_nonneg_of_bounds (fun i ↦ (hf.1 i).1)
        (fun r ↦ zero_le_one.trans (hf.2.1 r))
      have heq0 : sbmObj (vec1 (0 : ℝ)) (vec1 (3 / 2 : ℝ)) = 0 := by rw [sbmObj_def]; norm_num
      rwa [heq0]⟩

private lemma table2_isRMOptimal_seg1 {x0 : ℝ} (hx32 : x0 ≤ 3 / 2) :
    IsRMOptimal (exfaPPS table1V table1U table1Psi)
      (vec1 x0) (vec1 2) (vec1 0) (vec1 (3 / 2)) := by
  refine ⟨⟨fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num,
      (mem_table1Exfa_iff _ _).mpr (by simp only [vec1_apply']; norm_num)⟩,
    fun t p ⟨ht, hp, hmem⟩ ↦ ?_⟩
  rw [mem_table1Exfa_iff] at hmem; simp only [vec1_apply'] at hmem
  have ht0 : 0 ≤ t 0 := (ht 0).1
  have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hp 0)
  have h2p : p 0 * 2 ≤ t 0 * (3 / 2) + 3 := by nlinarith [hmem.2.2.1]
  have hinv : 2 / 3 - t 0 ≤ (p 0)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hp0_pos]
    rcases le_total (t 0) (2 / 3) with hle | hge <;> nlinarith
  simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num; linarith

private lemma table2_isRMOptimal_F :
    IsRMOptimal (exfaPPS table1V table1U table1Psi)
      (vec1 20) (vec1 2) (vec1 (1 / 10)) (vec1 (5 / 2)) := by
  refine ⟨⟨fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num,
      (mem_table1Exfa_iff _ _).mpr (by norm_num)⟩, fun t p ⟨ht, hp, hmem⟩ ↦ ?_⟩
  rw [mem_table1Exfa_iff] at hmem; simp only [vec1_apply'] at hmem
  have ht0 : 0 ≤ t 0 := (ht 0).1
  have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hp 0)
  have h2p : p 0 * 2 ≤ t 0 * 20 + 3 := hmem.2.2.1
  have h6p : 3 * (p 0 * 2) ≤ t 0 * 20 + 13 := hmem.2.2.2
  have hinv : 1 / 2 - t 0 ≤ (p 0)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hp0_pos]
    rcases le_total (20 * t 0) 2 with hle | hge
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 4 * t 0) (by linarith : 0 ≤ 1 - 10 * t 0)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 10 * t 0 - 1) (by linarith : 0 ≤ 4 * t 0 + 1)]
  simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num; linarith

private lemma table2_seg1_feasible {x0 : ℝ} (hx1 : 1 ≤ x0) (hx2 : x0 ≤ 2) :
    IsMaxRMFeasible (exfaPPS table1V table1U table1Psi)
      (vec1 x0) (vec1 2) (vec1 1) (vec1 ((x0 + 3) / 2)) :=
  ⟨fun i ↦ by fin_cases i; exact ⟨zero_le_one, le_rfl⟩,
    fun r ↦ by simp only [vec1_apply']; linarith,
    (mem_table1Strong_iff _ _).mpr ⟨(mem_table1Exfa_iff _ _).mpr (by
      simp only [vec1_apply']; exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
      Or.inl (by simp only [vec1_apply']; linarith)⟩⟩

private lemma table2_seg1_eq {x0 : ℝ} (hx2 : x0 ≤ 2) {t p : Fin 1 → ℝ}
    (hfeas : IsMaxRMFeasible (exfaPPS table1V table1U table1Psi) (vec1 x0) (vec1 2) t p) :
    p 0 * 2 = t 0 * x0 + 3 := by
  obtain ⟨ht, _, hmem⟩ := hfeas
  rw [mem_table1Strong_iff, mem_table1Exfa_iff] at hmem
  simp only [vec1_apply'] at hmem
  have ht0_0 : 0 ≤ t 0 := (ht 0).1
  have ht0_1 : t 0 ≤ 1 := (ht 0).2
  rcases hmem.2 with h | h
  · exact h
  · have hle1 : p 0 * 2 ≤ t 0 * x0 + 3 := hmem.1.2.2.1
    have hxt : t 0 * x0 ≤ 2 := by nlinarith
    linarith

private lemma table2_isMaxRMOptimal_of_seg1 {x0 : ℝ} (hx1 : 1 ≤ x0) (hx2 : x0 ≤ 2) :
    IsMaxRMOptimal (exfaPPS table1V table1U table1Psi)
      (vec1 x0) (vec1 2) (vec1 1) (vec1 ((x0 + 3) / 2)) := by
  refine ⟨table2_seg1_feasible hx1 hx2, fun t p hf ↦ ?_⟩
  have h2p := table2_seg1_eq hx2 hf
  have ht0_0 : 0 ≤ t 0 := (hf.1 0).1
  have ht0_1 : t 0 ≤ 1 := (hf.1 0).2
  have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hf.2.1 0)
  have hx3_pos : 0 < x0 + 3 := by linarith
  have hinv : (p 0)⁻¹ ≤ ((x0 + 5) - (x0 + 3) * t 0) / (x0 + 3) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp0_pos hx3_pos]
    have hq : 0 ≤ (1 - t 0) * ((x0 + 3) * x0 * t 0 + x0 + 3) :=
      mul_nonneg (sub_nonneg.mpr ht0_1) (by nlinarith)
    nlinarith
  have hstar_inv : (((x0 + 3) / 2 : ℝ))⁻¹ = 2 / (x0 + 3) := by rw [inv_eq_one_div, one_div_div]
  simp only [russellObj_def, Fin.sum_univ_one, vec1_apply', hstar_inv]
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  have hdiff : t 0 + ((x0 + 5) - (x0 + 3) * t 0) / (x0 + 3) = 1 + 2 / (x0 + 3) := by
    field_simp; ring
  linarith

private lemma table2_isMaxRMOptimal_F :
    IsMaxRMOptimal (exfaPPS table1V table1U table1Psi)
      (vec1 20) (vec1 2) (vec1 1) (vec1 (11 / 2)) := by
  refine ⟨⟨fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num,
      (mem_table1Strong_iff _ _).mpr ⟨(mem_table1Exfa_iff _ _).mpr (by norm_num),
        Or.inr (by norm_num)⟩⟩, fun t p ⟨ht, hp, hmem⟩ ↦ ?_⟩
  rw [mem_table1Strong_iff, mem_table1Exfa_iff] at hmem
  simp only [vec1_apply'] at hmem
  have ht0_0 : 0 ≤ t 0 := (ht 0).1; have ht0_1 : t 0 ≤ 1 := (ht 0).2
  have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hp 0)
  have hquad : 0 ≤ t 0 * (1 - t 0) := mul_nonneg ht0_0 (sub_nonneg.mpr ht0_1)
  have hinv : (p 0)⁻¹ ≤ 13 / 11 - t 0 := by
    rw [inv_eq_one_div, div_le_iff₀ hp0_pos]; rcases hmem.2 with h | h <;> nlinarith
  simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num; linarith

private lemma table2_isMaxSBMOptimal_of_seg1 {x0 : ℝ} (hx1 : 1 ≤ x0) (hx2 : x0 ≤ 2) :
    IsMaxSBMOptimal (exfaPPS table1V table1U table1Psi)
      (vec1 x0) (vec1 2) (vec1 1) (vec1 ((x0 + 3) / 2)) := by
  refine ⟨table2_seg1_feasible hx1 hx2, fun t p hf ↦ ?_⟩
  have h2p := table2_seg1_eq hx2 hf
  have ht0_1 : t 0 ≤ 1 := (hf.1 0).2
  have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hf.2.1 0)
  have hx3_pos : 0 < x0 + 3 := by linarith
  simp only [sbmObj_def, Fin.sum_univ_one, vec1_apply', Nat.cast_one, div_one]
  rw [div_le_div_iff₀ hp0_pos (by positivity)]; nlinarith

private lemma table2_isMaxSBMOptimal_F :
    IsMaxSBMOptimal (exfaPPS table1V table1U table1Psi)
      (vec1 20) (vec1 2) (vec1 1) (vec1 (11 / 2)) := by
  refine ⟨⟨fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num,
      (mem_table1Strong_iff _ _).mpr ⟨(mem_table1Exfa_iff _ _).mpr (by norm_num),
        Or.inr (by norm_num)⟩⟩, fun t p ⟨ht, hp, hmem⟩ ↦ ?_⟩
  rw [mem_table1Strong_iff, mem_table1Exfa_iff] at hmem
  simp only [vec1_apply'] at hmem
  have ht0_1 : t 0 ≤ 1 := (ht 0).2
  have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hp 0)
  simp only [sbmObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  rw [div_le_div_iff₀ hp0_pos (by norm_num)]
  rcases hmem.2 with h | h <;> linarith

/-- **SBM non-monotonicity in the two-FDEF numerical example**: for $D = (1, 2)$ and
$E = (3/2, 2)$, $\gamma(1, 2) = 0 = \gamma(3/2, 2)$ (both achieved at the free-lunch vector
$(0, 3)$), so SBM violates strong monotonicity on $P_{\mathrm{EXFA}}$. -/
theorem table2_sbmMeasure_D_and_E :
    let Q := exfaPPS table1V table1U table1Psi
    sbmMeasure Q (vec1 1) (vec1 2) = 0 ∧
      sbmMeasure Q (vec1 (3 / 2)) (vec1 2) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(table2_isSBMOptimal_y2 (vec1 1)).sbmMeasure_eq, sbmObj_def]; norm_num
  · rw [(table2_isSBMOptimal_y2 (vec1 (3 / 2))).sbmMeasure_eq, sbmObj_def]; norm_num

/-- **RM values in the two-FDEF numerical example**: on $P_{\mathrm{EXFA}}$,
$f(1, 2) = 1/3$, $f(3/2, 2) = 1/3$, and $f(20, 2) = 1/4$ (with free-lunch projection $(0, 3)$
for $D$ and $E$ and projection $(2, 5)$ for $F$). -/
theorem table2_rmMeasure_values :
    let Q := exfaPPS table1V table1U table1Psi
    rmMeasure Q (vec1 1) (vec1 2) = 1 / 3 ∧
      rmMeasure Q (vec1 (3 / 2)) (vec1 2) = 1 / 3 ∧
      rmMeasure Q (vec1 20) (vec1 2) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(table2_isRMOptimal_seg1 (by norm_num)).rmMeasure_eq]
    simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  · rw [(table2_isRMOptimal_seg1 le_rfl).rmMeasure_eq]
    simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  · rw [table2_isRMOptimal_F.rmMeasure_eq]
    simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num

/-- **Max RM exact values and strong monotonicity in the two-FDEF numerical example**:
for $D = (1, 2)$, $E = (3/2, 2)$, $F = (20, 2)$, we have
$G(1, 2) = 3/4$ (projection $(1, 4)$), $G(3/2, 2) = 13/18$ (projection $(3/2, 9/2)$), and
$G(20, 2) = 13/22$ (projection $(20, 11)$), so $G(1, 2) > G(3/2, 2) > G(20, 2)$, and none of the
optimal projections is a free-lunch vector. -/
theorem table2_maxRM_values_and_mono :
    let Q := exfaPPS table1V table1U table1Psi
    maxRM Q (vec1 1) (vec1 2) = 3 / 4 ∧
      maxRM Q (vec1 (3 / 2)) (vec1 2) = 13 / 18 ∧
      maxRM Q (vec1 20) (vec1 2) = 13 / 22 ∧
      maxRM Q (vec1 1) (vec1 2) > maxRM Q (vec1 (3 / 2)) (vec1 2) ∧
      maxRM Q (vec1 (3 / 2)) (vec1 2) > maxRM Q (vec1 20) (vec1 2) ∧
      ¬ IsFreeLunchPair Q (vec1 1, vec1 4) ∧
      ¬ IsFreeLunchPair Q (vec1 (3 / 2), vec1 (9 / 2)) ∧
      ¬ IsFreeLunchPair Q (vec1 20, vec1 11) := by
  intro Q
  have hD : maxRM Q (vec1 1) (vec1 2) = 3 / 4 := by
    rw [(table2_isMaxRMOptimal_of_seg1 le_rfl (by norm_num)).maxRM_eq]
    simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  have hE : maxRM Q (vec1 (3 / 2)) (vec1 2) = 13 / 18 := by
    rw [(table2_isMaxRMOptimal_of_seg1 (by norm_num) (by norm_num)).maxRM_eq]
    simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  have hF : maxRM Q (vec1 20) (vec1 2) = 13 / 22 := by
    rw [table2_isMaxRMOptimal_F.maxRM_eq]
    simp only [russellObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  refine ⟨hD, hE, hF, by linarith, by linarith, ?_, ?_, ?_⟩
  · rintro ⟨_, hzero, _, _⟩; have h := congrFun hzero 0; norm_num at h
  · rintro ⟨_, hzero, _, _⟩; have h := congrFun hzero 0; norm_num at h
  · rintro ⟨_, hzero, _, _⟩; have h := congrFun hzero 0; norm_num at h

/-- **Max SBM exact values in the two-FDEF numerical example**:
$\Gamma(1, 2) = 1/2$, $\Gamma(3/2, 2) = 4/9$, and $\Gamma(20, 2) = 2/11$. -/
theorem table2_maxSBM_values :
    let Q := exfaPPS table1V table1U table1Psi
    maxSBM Q (vec1 1) (vec1 2) = 1 / 2 ∧
      maxSBM Q (vec1 (3 / 2)) (vec1 2) = 4 / 9 ∧
      maxSBM Q (vec1 20) (vec1 2) = 2 / 11 := by
  intro Q
  have hD : maxSBM Q (vec1 1) (vec1 2) = 1 / 2 := by
    rw [(table2_isMaxSBMOptimal_of_seg1 le_rfl (by norm_num)).maxSBM_eq]
    simp only [sbmObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  have hE : maxSBM Q (vec1 (3 / 2)) (vec1 2) = 4 / 9 := by
    rw [(table2_isMaxSBMOptimal_of_seg1 (by norm_num) (by norm_num)).maxSBM_eq]
    simp only [sbmObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  have hF : maxSBM Q (vec1 20) (vec1 2) = 2 / 11 := by
    rw [table2_isMaxSBMOptimal_F.maxSBM_eq]
    simp only [sbmObj_def, Fin.sum_univ_one, vec1_apply']; norm_num
  exact ⟨hD, hE, hF⟩

/-- **Airline dataset FDEF free-lunch example**:
for a unique FDEF supporting hyperplane of a 28-airline VRS dataset with
$\bm{v}^* = (0.407493, 5.69403, 10.8921, 1.28423)$, $\bm{u}^* = (0.959148, 7.22785)$, and
$\psi^* = 15201.7$, we have $u^*_1 + u^*_2 = 8.186998 < 15201.7 = \psi^*$, so
$(0, 0, 0, 0, 1, 1) \in P_{\mathrm{EXFA}}$ is a free-lunch vector and $P_{\mathrm{EXFA}}$
allows free lunch. -/
theorem table3_airline_freeLunch :
    let V₃ : Fin 1 → Fin 4 → ℝ := fun _ ↦ vec4 0.407493 5.69403 10.8921 1.28423
    let U₃ : Fin 1 → Fin 2 → ℝ := fun _ ↦ vec2 0.959148 7.22785
    let psi₃ : Fin 1 → ℝ := vec1 15201.7
    IsFreeLunchPair (exfaPPS V₃ U₃ psi₃) (0, vec2 1 1) ∧
      AllowsFreeLunch (exfaPPS V₃ U₃ psi₃) := by
  intro V₃ U₃ psi₃
  have hmem : (0, vec2 1 1) ∈ exfaPPS V₃ U₃ psi₃ := by
    rw [mem_exfaPPS_iff]
    refine ⟨fun _ ↦ le_rfl, fun r ↦ by fin_cases r <;> norm_num, fun k ↦ ?_⟩
    fin_cases k
    simp [V₃, U₃, psi₃, dotProduct]
    norm_num
  have hfl : IsFreeLunchPair (exfaPPS V₃ U₃ psi₃) (0, vec2 1 1) :=
    ⟨hmem, rfl, fun r ↦ by fin_cases r <;> norm_num,
      fun heq ↦ by have h := congrFun heq 0; norm_num at h⟩
  exact ⟨hfl, vec2 1 1, hfl⟩

private lemma efficient_dmu_measures_eq_one
    {Q : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))} {x y : Fin 1 → ℝ}
    (hstrong : (x, y) ∈ stronglyEfficientFrontier Q) (hx : 0 < x 0) (hy : 0 < y 0) :
    sbmMeasure Q x y = 1 ∧ maxSBM Q x y = 1 ∧ rmMeasure Q x y = 1 ∧ maxRM Q x y = 1 := by
  have huniq : ∀ t p : Fin 1 → ℝ, IsRMFeasible Q x y t p → t 0 = 1 ∧ p 0 = 1 := by
    rintro t p ⟨ht, hp, hmem⟩
    have hle_x : (fun i ↦ t i * x i) ≤ x := fun i ↦ by
      fin_cases i; exact mul_le_of_le_one_left hx.le (ht 0).2
    have hle_y : y ≤ (fun r ↦ p r * y r) := fun r ↦ by
      fin_cases r; exact le_mul_of_one_le_left hy.le (hp 0)
    have heq : (fun i ↦ t i * x i, fun r ↦ p r * y r) = (x, y) := by
      by_contra hne; exact hstrong.2 _ hne hle_x hle_y hmem
    have hx0 : t 0 * x 0 = x 0 := congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) heq
    have hy0 : p 0 * y 0 = y 0 := congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0) heq
    exact ⟨mul_right_cancel₀ hx.ne' (hx0.trans (one_mul _).symm),
      mul_right_cancel₀ hy.ne' (hy0.trans (one_mul _).symm)⟩
  have h1rm : IsRMFeasible Q x y (vec1 1) (vec1 1) :=
    ⟨fun i ↦ by fin_cases i; exact ⟨zero_le_one, le_rfl⟩, fun r ↦ by fin_cases r; exact le_rfl,
      by simpa using hstrong.1⟩
  have h1max : IsMaxRMFeasible Q x y (vec1 1) (vec1 1) :=
    ⟨h1rm.1, h1rm.2.1, by simpa using hstrong⟩
  have hsbm1 : sbmObj (vec1 (1 : ℝ)) (vec1 (1 : ℝ)) = 1 := by rw [sbmObj_def]; norm_num
  have hrm1 : russellObj (vec1 (1 : ℝ)) (vec1 (1 : ℝ)) = 1 := by rw [russellObj_def]; norm_num
  have hsbm_opt : IsSBMOptimal Q x y (vec1 1) (vec1 1) := ⟨h1rm, fun t p hf ↦ by
    obtain ⟨ht0, hp0⟩ := huniq t p hf
    rw [sbmObj_def, sbmObj_def]; simp [ht0, hp0]⟩
  have hmaxsbm_opt : IsMaxSBMOptimal Q x y (vec1 1) (vec1 1) := ⟨h1max, fun t p hf ↦ by
    obtain ⟨ht0, hp0⟩ := huniq t p ⟨hf.1, hf.2.1, hf.2.2.1⟩
    rw [sbmObj_def, sbmObj_def]; simp [ht0, hp0]⟩
  have hrm_opt : IsRMOptimal Q x y (vec1 1) (vec1 1) := ⟨h1rm, fun t p hf ↦ by
    obtain ⟨ht0, hp0⟩ := huniq t p hf
    rw [russellObj_def, russellObj_def]; simp [ht0, hp0]⟩
  have hmaxrm_opt : IsMaxRMOptimal Q x y (vec1 1) (vec1 1) := ⟨h1max, fun t p hf ↦ by
    obtain ⟨ht0, hp0⟩ := huniq t p ⟨hf.1, hf.2.1, hf.2.2.1⟩
    rw [russellObj_def, russellObj_def]; simp [ht0, hp0]⟩
  exact ⟨hsbm_opt.sbmMeasure_eq.trans hsbm1, hmaxsbm_opt.maxSBM_eq.trans hsbm1,
    hrm_opt.rmMeasure_eq.trans hrm1, hmaxrm_opt.maxRM_eq.trans hrm1⟩

/-- **Efficient DMUs in the two-FDEF numerical example**: for $A = (1, 4)$, $B = (2, 5)$, and
$C = (5, 6)$ in $P_{\mathrm{EXFA}}$, SBM ($\gamma$), max SBM ($\Gamma$), RM ($f$), and max RM
($G$) all equal $1$. -/
theorem table2_efficient_DMUs :
    let Q := exfaPPS table1V table1U table1Psi
    (sbmMeasure Q (vec1 1) (vec1 4) = 1 ∧ maxSBM Q (vec1 1) (vec1 4) = 1 ∧
      rmMeasure Q (vec1 1) (vec1 4) = 1 ∧ maxRM Q (vec1 1) (vec1 4) = 1) ∧
    (sbmMeasure Q (vec1 2) (vec1 5) = 1 ∧ maxSBM Q (vec1 2) (vec1 5) = 1 ∧
      rmMeasure Q (vec1 2) (vec1 5) = 1 ∧ maxRM Q (vec1 2) (vec1 5) = 1) ∧
    (sbmMeasure Q (vec1 5) (vec1 6) = 1 ∧ maxSBM Q (vec1 5) (vec1 6) = 1 ∧
      rmMeasure Q (vec1 5) (vec1 6) = 1 ∧ maxRM Q (vec1 5) (vec1 6) = 1) := by
  intro Q
  have hA : (vec1 1, vec1 4) ∈ stronglyEfficientFrontier Q :=
    (mem_table1Strong_iff _ _).mpr
      ⟨(mem_table1Exfa_iff _ _).mpr (by norm_num), Or.inl (by norm_num)⟩
  have hB : (vec1 2, vec1 5) ∈ stronglyEfficientFrontier Q :=
    (mem_table1Strong_iff _ _).mpr
      ⟨(mem_table1Exfa_iff _ _).mpr (by norm_num), Or.inl (by norm_num)⟩
  have hC : (vec1 5, vec1 6) ∈ stronglyEfficientFrontier Q :=
    (mem_table1Strong_iff _ _).mpr
      ⟨(mem_table1Exfa_iff _ _).mpr (by norm_num), Or.inr (by norm_num)⟩
  exact ⟨efficient_dmu_measures_eq_one hA (by norm_num) (by norm_num),
    efficient_dmu_measures_eq_one hB (by norm_num) (by norm_num),
    efficient_dmu_measures_eq_one hC (by norm_num) (by norm_num)⟩

private lemma table2_E_opt_unique {theta phi : Fin 1 → ℝ}
    (hopt : IsMaxRMOptimal (exfaPPS table1V table1U table1Psi) (vec1 (3 / 2)) (vec1 2) theta phi ∨
      IsMaxSBMOptimal (exfaPPS table1V table1U table1Psi) (vec1 (3 / 2)) (vec1 2) theta phi) :
    (fun i ↦ theta i * vec1 (3 / 2) i, fun r ↦ phi r * vec1 2 r) =
      (vec1 (3 / 2), vec1 (9 / 2)) := by
  have hfeas : IsMaxRMFeasible (exfaPPS table1V table1U table1Psi)
      (vec1 (3 / 2)) (vec1 2) theta phi :=
    hopt.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have h2p : phi 0 * 2 = theta 0 * (3 / 2) + 3 := table2_seg1_eq (by norm_num) hfeas
  have ht0_0 : 0 ≤ theta 0 := (hfeas.1 0).1
  have ht0_1 : theta 0 ≤ 1 := (hfeas.1 0).2
  have hp0_pos : 0 < phi 0 := lt_of_lt_of_le zero_lt_one (hfeas.2.1 0)
  have hfeas_ref : IsMaxRMFeasible (exfaPPS table1V table1U table1Psi)
      (vec1 (3 / 2)) (vec1 2) (vec1 1) (vec1 (9 / 4)) := by
    have hf := table2_seg1_feasible (x0 := 3 / 2) (by norm_num) (by norm_num)
    rw [show ((3 / 2 : ℝ) + 3) / 2 = 9 / 4 by norm_num] at hf
    exact hf
  have ht_eq : theta 0 = 1 := by
    rcases hopt with hrm | hsbm
    · have hle := hrm.2 (vec1 1) (vec1 (9 / 4)) hfeas_ref
      simp only [russellObj_def, Fin.sum_univ_one, vec1_apply'] at hle
      norm_num at hle
      have hmul : 13 * phi 0 ≤ 9 * theta 0 * phi 0 + 9 := by
        have h1 : (13 / 9) * phi 0 ≤ (theta 0 + (phi 0)⁻¹) * phi 0 :=
          mul_le_mul_of_nonneg_right (by linarith) hp0_pos.le
        rw [add_mul, inv_mul_cancel₀ hp0_pos.ne'] at h1
        linarith
      have hprod : (theta 0 - 1) * (9 * theta 0 + 14) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith
    · have hle := hsbm.2 (vec1 1) (vec1 (9 / 4)) hfeas_ref
      simp only [sbmObj_def, Fin.sum_univ_one, vec1_apply', Nat.cast_one, div_one] at hle
      rw [div_le_div_iff₀ (by norm_num) hp0_pos] at hle
      linarith
  have hp_eq : phi 0 = 9 / 4 := by linarith
  refine Prod.ext (funext fun i ↦ ?_) (funext fun r ↦ ?_)
  · fin_cases i; simp [ht_eq]
  · fin_cases r; simp [hp_eq]; norm_num

/-- **Optimal solutions and projections in the two-FDEF numerical example**:
verifies $\gamma(20, 2) = 0$ and explicit optimality (`IsSBMOptimal`, `IsRMOptimal`,
`IsMaxRMOptimal`, `IsMaxSBMOptimal`) for DMUs $D = (1, 2)$, $E = (3/2, 2)$ (with unique optimal
projection $(3/2, 9/2)$ under max RM and max SBM), and $F = (20, 2)$. -/
theorem table2_optimal_projections :
    let Q := exfaPPS table1V table1U table1Psi
    sbmMeasure Q (vec1 20) (vec1 2) = 0 ∧
      (IsSBMOptimal Q (vec1 1) (vec1 2) (vec1 0) (vec1 (3 / 2)) ∧
        IsRMOptimal Q (vec1 1) (vec1 2) (vec1 0) (vec1 (3 / 2)) ∧
        IsMaxRMOptimal Q (vec1 1) (vec1 2) (vec1 1) (vec1 2) ∧
        IsMaxSBMOptimal Q (vec1 1) (vec1 2) (vec1 1) (vec1 2)) ∧
      (IsSBMOptimal Q (vec1 (3 / 2)) (vec1 2) (vec1 0) (vec1 (3 / 2)) ∧
        IsRMOptimal Q (vec1 (3 / 2)) (vec1 2) (vec1 0) (vec1 (3 / 2)) ∧
        IsMaxRMOptimal Q (vec1 (3 / 2)) (vec1 2) (vec1 1) (vec1 (9 / 4)) ∧
        IsMaxSBMOptimal Q (vec1 (3 / 2)) (vec1 2) (vec1 1) (vec1 (9 / 4))) ∧
      (IsSBMOptimal Q (vec1 20) (vec1 2) (vec1 0) (vec1 (3 / 2)) ∧
        IsRMOptimal Q (vec1 20) (vec1 2) (vec1 (1 / 10)) (vec1 (5 / 2)) ∧
        IsMaxRMOptimal Q (vec1 20) (vec1 2) (vec1 1) (vec1 (11 / 2)) ∧
        IsMaxSBMOptimal Q (vec1 20) (vec1 2) (vec1 1) (vec1 (11 / 2))) := by
  intro Q
  have hsbmF := table2_isSBMOptimal_y2 (vec1 20)
  have hsbmF_val : sbmMeasure Q (vec1 20) (vec1 2) = 0 := by
    rw [hsbmF.sbmMeasure_eq, sbmObj_def]; norm_num
  have hD_rm := table2_isMaxRMOptimal_of_seg1 (x0 := 1) le_rfl (by norm_num)
  rw [show ((1 : ℝ) + 3) / 2 = 2 by norm_num] at hD_rm
  have hD_sbm := table2_isMaxSBMOptimal_of_seg1 (x0 := 1) le_rfl (by norm_num)
  rw [show ((1 : ℝ) + 3) / 2 = 2 by norm_num] at hD_sbm
  have hE_rm := table2_isMaxRMOptimal_of_seg1 (x0 := 3 / 2) (by norm_num) (by norm_num)
  rw [show ((3 / 2 : ℝ) + 3) / 2 = 9 / 4 by norm_num] at hE_rm
  have hE_sbm := table2_isMaxSBMOptimal_of_seg1 (x0 := 3 / 2) (by norm_num) (by norm_num)
  rw [show ((3 / 2 : ℝ) + 3) / 2 = 9 / 4 by norm_num] at hE_sbm
  exact ⟨hsbmF_val,
    ⟨table2_isSBMOptimal_y2 (vec1 1), table2_isRMOptimal_seg1 (by norm_num), hD_rm, hD_sbm⟩,
    ⟨table2_isSBMOptimal_y2 (vec1 (3 / 2)), table2_isRMOptimal_seg1 le_rfl, hE_rm, hE_sbm⟩,
    ⟨hsbmF, table2_isRMOptimal_F, table2_isMaxRMOptimal_F, table2_isMaxSBMOptimal_F⟩⟩

/-- **Three-FDEF extended facet free-lunch example**:
for the 3-input, 2-output extended facet production possibility set defined by
$-0.041 x_1 - 6.117 x_2 - 0.003 x_3 + 0.146 y_1 + 0.047 y_2 \le 14324.9$,
$-0.017 x_1 - 1.748 x_2 - 3.515 x_3 + 0.340 y_1 + 0.011 y_2 \le 35073.5$, and
$-0.025 x_1 - 0.402 x_2 - 3.812 x_3 + 0.391 y_1 + 0.006 y_2 \le 40520.3$,
all three intercept terms are strictly positive, $(0, 0, 0, 1, 1) \in P_{\mathrm{EXFA}}$ is a
free-lunch vector, and $P_{\mathrm{EXFA}}$ allows free lunch. -/
theorem section52_threeFDEF_freeLunch :
    let V₃ : Fin 3 → Fin 3 → ℝ :=
      vec3 (vec3 0.041 6.117 0.003) (vec3 0.017 1.748 3.515) (vec3 0.025 0.402 3.812)
    let U₃ : Fin 3 → Fin 2 → ℝ :=
      vec3 (vec2 0.146 0.047) (vec2 0.340 0.011) (vec2 0.391 0.006)
    let psi₃ : Fin 3 → ℝ := vec3 14324.9 35073.5 40520.3
    (∀ k, 0 < psi₃ k) ∧
      IsFreeLunchPair (exfaPPS V₃ U₃ psi₃) (0, vec2 1 1) ∧
      AllowsFreeLunch (exfaPPS V₃ U₃ psi₃) := by
  intro V₃ U₃ psi₃
  have hpsi : ∀ k, 0 < psi₃ k := fun k ↦ by fin_cases k <;> norm_num [psi₃]
  have hmem : (0, vec2 1 1) ∈ exfaPPS V₃ U₃ psi₃ := by
    rw [mem_exfaPPS_iff]
    refine ⟨fun _ ↦ le_rfl, fun r ↦ by fin_cases r <;> norm_num, fun k ↦ ?_⟩
    fin_cases k <;> (simp [V₃, U₃, psi₃, dotProduct]; norm_num)
  have hfl : IsFreeLunchPair (exfaPPS V₃ U₃ psi₃) (0, vec2 1 1) :=
    ⟨hmem, rfl, fun r ↦ by fin_cases r <;> norm_num,
      fun heq ↦ by have h := congrFun heq 0; norm_num at h⟩
  exact ⟨hpsi, hfl, vec2 1 1, hfl⟩

end NumericalExamples

/-! ### 2. Hybrid Strongly-Efficient-Frontier Model $M$ and Monotonicity Counterexample -/

section HybridFrontierModel

variable {m s : ℕ}

/-- The hybrid non-oriented DEA model $M(\bm{x}, \bm{y})$, which maximizes the Russell graph
objective subject to projection onto $\partial^s(P)$. -/
noncomputable def hybridModelM (P : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  maxRM P x y

/-- Definitional equality for `hybridModelM`. -/
lemma hybridModelM_def (P : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    hybridModelM P x y = maxRM P x y :=
  rfl

/-- Input matrix for the 5-DMU hybrid frontier model counterexample. -/
def appendixAX : Fin 5 → Fin 2 → ℝ
  | ⟨0, _⟩ => vec2 1 1
  | ⟨1, _⟩ => vec2 10 5
  | ⟨2, _⟩ => vec2 5 10
  | ⟨3, _⟩ => vec2 10 1
  | ⟨4, _⟩ => vec2 10 5

/-- Output vector for the 5-DMU hybrid frontier model counterexample. -/
def appendixAY : Fin 5 → Fin 1 → ℝ
  | ⟨0, _⟩ => vec1 8
  | ⟨1, _⟩ => vec1 10
  | ⟨2, _⟩ => vec1 10
  | ⟨3, _⟩ => vec1 8
  | ⟨4, _⟩ => vec1 8

private lemma appendixAX_nonneg : ∀ j i, 0 ≤ appendixAX j i := fun j i ↦ by
  fin_cases j <;> fin_cases i <;> norm_num [appendixAX]

private lemma appendixAY_nonneg : ∀ j r, 0 ≤ appendixAY j r := fun j r ↦ by
  fin_cases j <;> fin_cases r <;> norm_num [appendixAY]

private lemma appendixA_stronglyEfficient_iff (x : Fin 2 → ℝ) (y : Fin 1 → ℝ) :
    (x, y) ∈ stronglyEfficientFrontier (vrsPPS appendixAX appendixAY) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x 0 = a + 10 * b + 5 * c ∧ x 1 = a + 5 * b + 10 * c ∧
        y 0 = 8 * a + 10 * b + 10 * c := by
  let P := vrsPPS appendixAX appendixAY
  have hconv_mem : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      (vec2 (a + 10 * b + 5 * c) (a + 5 * b + 10 * c),
        vec1 (8 * a + 10 * b + 10 * c)) ∈ P := by
    intro a b c ha hb hc habc
    refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith,
      fun r ↦ by fin_cases r; dsimp; linarith,
      vec5 a b c 0 0, fun j ↦ by fin_cases j <;> simp [ha, hb, hc],
      by simp [Fin.sum_univ_five, habc],
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_five, appendixAX] <;> linarith,
      fun r ↦ by fin_cases r; simp [Fin.sum_univ_five, appendixAY]; linarith⟩
  constructor
  · rintro ⟨⟨_, _, lam, hlam0, hlam1, hlamX, hlamY⟩, hstrong⟩
    rw [Fin.sum_univ_five] at hlam1
    have hx0 := hlamX 0; have hx1 := hlamX 1; have hy0 := hlamY 0
    rw [Fin.sum_univ_five] at hx0 hx1 hy0
    dsimp [appendixAX, appendixAY] at hx0 hx1 hy0
    let a := lam 0 + lam 3 + lam 4
    let b := lam 1
    let c := lam 2
    have ha : 0 ≤ a := by linarith [hlam0 0, hlam0 3, hlam0 4]
    have hb : 0 ≤ b := hlam0 1
    have hc : 0 ≤ c := hlam0 2
    have habc : a + b + c = 1 := by linarith
    let q := (vec2 (a + 10 * b + 5 * c) (a + 5 * b + 10 * c),
      vec1 (8 * a + 10 * b + 10 * c))
    have hqP : q ∈ P := hconv_mem a b c ha hb hc habc
    have hqx : q.1 ≤ x := fun i ↦ by
      fin_cases i <;> dsimp [q] <;> linarith [hlam0 3, hlam0 4]
    have hqy : y ≤ q.2 := fun r ↦ by
      fin_cases r; dsimp [q]; linarith [hlam0 3, hlam0 4]
    have hqp : q = (x, y) := by
      by_contra hne; exact hstrong q hne hqx hqy hqP
    have eqx0 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) hqp
    have eqx1 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 1) hqp
    have eqy0 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0) hqp
    exact ⟨a, b, c, ha, hb, hc, habc, eqx0.symm, eqx1.symm, eqy0.symm⟩
  · rintro ⟨a, b, c, ha, hb, hc, habc, hx0, hx1, hy0⟩
    have hxy_eq : (x, y) = (vec2 (a + 10 * b + 5 * c) (a + 5 * b + 10 * c),
        vec1 (8 * a + 10 * b + 10 * c)) :=
      Prod.ext (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
        (funext fun r ↦ by fin_cases r; simp [hy0])
    refine ⟨hxy_eq ▸ hconv_mem a b c ha hb hc habc,
      fun ⟨qx, qy⟩ hne hqx hqy ⟨_, _, lam, hlam0, hlam1, hlamX, hlamY⟩ ↦ ?_⟩
    rw [Fin.sum_univ_five] at hlam1
    have hqx0 := hlamX 0; have hqx1 := hlamX 1; have hqy0 := hlamY 0
    rw [Fin.sum_univ_five] at hqx0 hqx1 hqy0
    dsimp [appendixAX, appendixAY] at hqx0 hqx1 hqy0
    have hplane_p : 2 * x 0 + 2 * x 1 - 13 * y 0 = -100 := by linarith
    have hplane_q : -100 ≤ 2 * qx 0 + 2 * qx 1 - 13 * qy 0 := by
      linarith [hqx 0, hqx 1, hqy 0, hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
    have hx0_le := hqx 0; have hx1_le := hqx 1; have hy0_le := hqy 0
    have eq0 : qx 0 = x 0 := by linarith
    have eq1 : qx 1 = x 1 := by linarith
    have eq2 : qy 0 = y 0 := by linarith
    exact hne (Prod.ext (funext fun i ↦ by fin_cases i <;> assumption)
      (funext fun r ↦ by fin_cases r; assumption))

/-- **Supporting hyperplane of the 5-DMU VRS technology**:
the hyperplane $-2x_1 - 2x_2 + 13y_1 = 100$ (equivalently $2x_1 + 2x_2 - 13y_1 = -100$)
supports $P$ on all of `vrsPPS appendixAX appendixAY` and passes through $\mathrm{DMU}_A$,
$\mathrm{DMU}_B$, and $\mathrm{DMU}_C$. -/
theorem appendixA_supporting_hyperplane :
    (∀ p ∈ vrsPPS appendixAX appendixAY, -(2 * p.1 0 + 2 * p.1 1) + 13 * p.2 0 ≤ 100) ∧
    (∀ j : Fin 3,
      -(2 * appendixAX j.castSucc.castSucc 0 + 2 * appendixAX j.castSucc.castSucc 1) +
        13 * appendixAY j.castSucc.castSucc 0 = 100) := by
  refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [appendixAX, appendixAY]⟩
  rintro ⟨px, py⟩ ⟨_, _, lam, hlam0, hlam1, hx, hy⟩
  rw [Fin.sum_univ_five] at hlam1
  have hx0 := hx 0; have hx1 := hx 1; have hy0 := hy 0
  rw [Fin.sum_univ_five] at hx0 hx1 hy0
  dsimp [appendixAX, appendixAY] at hx0 hx1 hy0
  linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]

/-- **Full-dimensional efficient facet and unit efficiency of $A, B, C$ in the 5-DMU technology**:
the hyperplane section $\{p \in P \mid -(2x_1 + 2x_2) + 13y_1 - 100 = 0\}$ equals
$\partial^s(P)$, is a full-dimensional efficient facet (`IsFDEF`) of $P$, and satisfies
$F(A)=F(B)=F(C)=1$ and $M(A)=M(B)=M(C)=1$. -/
theorem appendixA_fdef_and_efficient_DMUs :
    let P := vrsPPS appendixAX appendixAY
    let F := {p ∈ P | -(vec2 2 2 ⬝ᵥ p.1) + vec1 13 ⬝ᵥ p.2 - 100 = 0}
    F = stronglyEfficientFrontier P ∧
      IsFDEF P F ∧
      ∀ j : Fin 3,
        rmMeasure P (appendixAX j.castSucc.castSucc) (appendixAY j.castSucc.castSucc) = 1 ∧
        hybridModelM P (appendixAX j.castSucc.castSucc) (appendixAY j.castSucc.castSucc) = 1 := by
  intro P F
  have hSupp : ∀ p ∈ P, -(vec2 2 2 ⬝ᵥ p.1) + vec1 13 ⬝ᵥ p.2 - 100 ≤ 0 := by
    intro p hp
    have h := appendixA_supporting_hyperplane.1 p hp
    simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, vec2_zero', vec2_one', vec1_apply']
    linarith
  have hF_eq : F = stronglyEfficientFrontier P := by
    ext ⟨px, py⟩
    constructor
    · rintro ⟨hpP, hpeq⟩
      refine ⟨hpP, fun ⟨qx, qy⟩ hne hqx hqy hqP ↦ ?_⟩
      have hq := appendixA_supporting_hyperplane.1 (qx, qy) hqP
      simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, vec2_zero', vec2_one',
        vec1_apply'] at hpeq
      have hx0 := hqx 0; have hx1 := hqx 1; have hy0 := hqy 0
      have eq0 : qx 0 = px 0 := by linarith
      have eq1 : qx 1 = px 1 := by linarith
      have eq2 : qy 0 = py 0 := by linarith
      exact hne (Prod.ext (funext fun i ↦ by fin_cases i <;> assumption)
        (funext fun r ↦ by fin_cases r; assumption))
    · intro hstrong
      refine ⟨hstrong.1, ?_⟩
      obtain ⟨a, b, c, _, _, _, habc, hx0, hx1, hy0⟩ :=
        (appendixA_stronglyEfficient_iff px py).mp hstrong
      simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, vec2_zero', vec2_one', vec1_apply']
      linarith
  have hp₀ : (appendixAX 0, appendixAY 0) ∈ F :=
    ⟨mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 0,
      by simp [appendixAX, appendixAY, dotProduct]; norm_num⟩
  have hp₁ : (appendixAX 1, appendixAY 1) ∈ F :=
    ⟨mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 1,
      by simp [appendixAX, appendixAY, dotProduct]; norm_num⟩
  have hp₂ : (appendixAX 2, appendixAY 2) ∈ F :=
    ⟨mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 2,
      by simp [appendixAX, appendixAY, dotProduct]; norm_num⟩
  have hFDEF : IsFDEF P F := by
    refine ⟨⟨⟨fun _ h ↦ h.1, vec2 2 2, vec1 13, 100,
      fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num, hSupp, rfl⟩,
      hF_eq.le⟩, ⟨_, hp₀⟩, by omega, ?_⟩
    let ell : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ -(vec2 2 2 ⬝ᵥ z.1) + vec1 13 ⬝ᵥ z.2
        map_add' := fun a b ↦ by simp [dotProduct]; ring
        map_smul' := fun c a ↦ by simp [dotProduct]; ring }
    have hle_ker : vectorSpan ℝ F ≤ LinearMap.ker ell := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
      rintro _ ⟨p, hpF, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h1 := sub_eq_zero.mp hpF.2
      have h0 := sub_eq_zero.mp hp₀.2
      simp only [vsub_eq_sub, ell, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
        dotProduct_sub]
      linarith
    have hsurj : Function.Surjective ell := fun r ↦
      ⟨(0, vec1 (r / 13)), by simp [ell, dotProduct]; ring⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker ell) = 2 := by
      have hrank := LinearMap.finrank_range_add_finrank_ker ell
      have hrange : LinearMap.range ell = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hprod : Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 1 → ℝ)) = 3 := by
        simp [Module.finrank_prod]
      rw [hrange, finrank_top, Module.finrank_self, hprod] at hrank
      omega
    have hupper : Module.finrank ℝ (vectorSpan ℝ F) ≤ 2 :=
      (Submodule.finrank_mono hle_ker).trans_eq hker_dim
    let w₁ : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
      (appendixAX 1, appendixAY 1) - (appendixAX 0, appendixAY 0)
    let w₂ : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
      (appendixAX 2, appendixAY 2) - (appendixAX 0, appendixAY 0)
    have hli : LinearIndependent ℝ ![w₁, w₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) hc
      have h1 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 1) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply] at h0 h1
      change c 0 * (appendixAX 1 0 - appendixAX 0 0) + c 1 * (appendixAX 2 0 - appendixAX 0 0) = 0
        at h0
      change c 0 * (appendixAX 1 1 - appendixAX 0 1) + c 1 * (appendixAX 2 1 - appendixAX 0 1) = 0
        at h1
      dsimp [appendixAX] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro idx; fin_cases idx <;> assumption
    have hspan_le : Submodule.span ℝ (Set.range ![w₁, w₂]) ≤ vectorSpan ℝ F := by
      rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      fin_cases idx
      · exact vsub_mem_vectorSpan ℝ hp₁ hp₀
      · exact vsub_mem_vectorSpan ℝ hp₂ hp₀
    have hlower : 2 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![w₁, w₂])) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      linarith [Submodule.finrank_mono hspan_le]
    omega
  refine ⟨hF_eq, hFDEF, fun j ↦ ?_⟩
  let xj := appendixAX j.castSucc.castSucc
  let yj := appendixAY j.castSucc.castSucc
  have hstrong : (xj, yj) ∈ stronglyEfficientFrontier P := by
    rw [← hF_eq]
    fin_cases j
    · exact hp₀
    · exact hp₁
    · exact hp₂
  have hxj_pos : ∀ i, 0 < xj i := fun i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [xj, appendixAX]
  have hyj_pos : ∀ r, 0 < yj r := fun r ↦ by
    fin_cases j <;> fin_cases r <;> norm_num [yj, appendixAY]
  have huniq : ∀ t : Fin 2 → ℝ, ∀ p : Fin 1 → ℝ, IsRMFeasible P xj yj t p →
      (∀ i, t i = 1) ∧ ∀ r, p r = 1 := by
    rintro t p ⟨ht, hp, hmem⟩
    have hle_x : (fun i ↦ t i * xj i) ≤ xj := fun i ↦ mul_le_of_le_one_left (hxj_pos i).le (ht i).2
    have hle_y : yj ≤ (fun r ↦ p r * yj r) := fun r ↦ le_mul_of_one_le_left (hyj_pos r).le (hp r)
    have heq : (fun i ↦ t i * xj i, fun r ↦ p r * yj r) = (xj, yj) := by
      by_contra hne; exact hstrong.2 _ hne hle_x hle_y hmem
    refine ⟨fun i ↦ mul_right_cancel₀ (hxj_pos i).ne'
      ((congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 i) heq).trans (one_mul _).symm),
      fun r ↦ mul_right_cancel₀ (hyj_pos r).ne'
        ((congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.2 r) heq).trans (one_mul _).symm)⟩
  have hproj_eq : (fun i ↦ vec2 1 1 i * xj i, fun r ↦ vec1 1 r * yj r) = (xj, yj) :=
    Prod.ext (funext fun i ↦ by fin_cases i <;> simp) (funext fun r ↦ by fin_cases r; simp)
  have h1rm : IsRMFeasible P xj yj (vec2 1 1) (vec1 1) :=
    ⟨fun i ↦ by fin_cases i <;> exact ⟨zero_le_one, le_rfl⟩,
      fun r ↦ by fin_cases r; exact le_rfl, hproj_eq.symm ▸ hstrong.1⟩
  have h1max : IsMaxRMFeasible P xj yj (vec2 1 1) (vec1 1) :=
    ⟨h1rm.1, h1rm.2.1, hproj_eq.symm ▸ hstrong⟩
  have hrm1 : russellObj (vec2 (1 : ℝ) 1) (vec1 (1 : ℝ)) = 1 := by
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one, vec2_zero', vec2_one',
      vec1_apply']; norm_num
  have hrm_opt : IsRMOptimal P xj yj (vec2 1 1) (vec1 1) := ⟨h1rm, fun t p hf ↦ by
    obtain ⟨ht1, hp1⟩ := huniq t p hf
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one, ht1 0, ht1 1, hp1 0,
      vec2_zero', vec2_one', vec1_apply', le_rfl]⟩
  have hmax_opt : IsMaxRMOptimal P xj yj (vec2 1 1) (vec1 1) := ⟨h1max, fun t p hf ↦ by
    obtain ⟨ht1, hp1⟩ := huniq t p ⟨hf.1, hf.2.1, hf.2.2.1⟩
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one, ht1 0, ht1 1, hp1 0,
      vec2_zero', vec2_one', vec1_apply', le_rfl]⟩
  exact ⟨hrm_opt.rmMeasure_eq.trans hrm1, (hybridModelM_def P xj yj).trans
    (hmax_opt.maxRM_eq.trans hrm1)⟩

/-- **Auxiliary derivative bound, strict decrease, and left-endpoint maximization lemma**:
for $a, b > 0$ and $\alpha < \beta \le 1 < c$ with $b / a < (c - 1)^2$, for every $t \le \beta$
the derivative expression satisfies
$$b\left(-\frac{a}{b} + \frac{1}{(c - t)^2}\right)
  \le b\left(-\frac{a}{b} + \frac{1}{(c - \beta)^2}\right)
  \le b\left(-\frac{a}{b} + \frac{1}{(c - 1)^2}\right) < 0,$$
and $\phi(t) = -a t + b / (c - t)$ is strictly decreasing on $(-\infty, \beta]$ and attains its
maximum over $[\alpha, \beta]$ at $t = \alpha$. -/
theorem appendixA_aux_antitone_max {a b c alpha beta : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : alpha < beta) (hbeta1 : beta ≤ 1) (hc1 : 1 < c)
    (hba : b / a < (c - 1) ^ 2) :
    (∀ t ≤ beta,
      b * (-a / b + 1 / (c - t) ^ 2) ≤ b * (-a / b + 1 / (c - beta) ^ 2) ∧
      b * (-a / b + 1 / (c - beta) ^ 2) ≤ b * (-a / b + 1 / (c - 1) ^ 2) ∧
      b * (-a / b + 1 / (c - 1) ^ 2) < 0) ∧
    StrictAntiOn (fun t ↦ -a * t + b / (c - t)) (Set.Iic beta) ∧
      IsGreatest ((fun t ↦ -a * t + b / (c - t)) '' Set.Icc alpha beta)
        (-a * alpha + b / (c - alpha)) := by
  have hc1_pos : 0 < c - 1 := by linarith
  have hcβ_pos : 0 < c - beta := by linarith
  have hb_lt : b < (c - 1) ^ 2 * a := (div_lt_iff₀ ha).mp hba
  have hderiv : ∀ t ≤ beta,
      b * (-a / b + 1 / (c - t) ^ 2) ≤ b * (-a / b + 1 / (c - beta) ^ 2) ∧
      b * (-a / b + 1 / (c - beta) ^ 2) ≤ b * (-a / b + 1 / (c - 1) ^ 2) ∧
      b * (-a / b + 1 / (c - 1) ^ 2) < 0 := by
    intro t ht
    have hct_pos : 0 < c - t := by linarith
    have hsq1 : (c - beta) ^ 2 ≤ (c - t) ^ 2 := by nlinarith
    have hsq2 : (c - 1) ^ 2 ≤ (c - beta) ^ 2 := by nlinarith
    have hdiv1 : 1 / (c - t) ^ 2 ≤ 1 / (c - beta) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hcβ_pos) hsq1
    have hdiv2 : 1 / (c - beta) ^ 2 ≤ 1 / (c - 1) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hc1_pos) hsq2
    have hdiv3 : 1 / (c - 1) ^ 2 < a / b := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hc1_pos) hb]
      linarith
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hb.le,
      mul_le_mul_of_nonneg_left (by linarith) hb.le,
      mul_neg_of_pos_of_neg hb (by linarith [neg_div b a])⟩
  have hanti : StrictAntiOn (fun t ↦ -a * t + b / (c - t)) (Set.Iic beta) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    rw [Set.mem_Iic] at ht₁ ht₂
    have hc_t₂ : 0 < c - t₂ := by linarith
    have hc_t₁ : 0 < c - t₁ := by linarith
    have hprod_gt : (c - 1) ^ 2 < (c - t₁) * (c - t₂) := by
      have h1 : c - 1 ≤ c - t₂ := by linarith
      have h2 : c - 1 < c - t₁ := by linarith
      nlinarith
    have hfrac_lt : b / ((c - t₁) * (c - t₂)) < a := by
      rw [div_lt_iff₀ (mul_pos hc_t₁ hc_t₂)]
      nlinarith
    have hdiff : (-a * t₂ + b / (c - t₂)) - (-a * t₁ + b / (c - t₁)) =
        (t₂ - t₁) * (-a + b / ((c - t₁) * (c - t₂))) := by
      have hne1 : c - t₁ ≠ 0 := hc_t₁.ne'
      have hne2 : c - t₂ ≠ 0 := hc_t₂.ne'
      field_simp; ring
    have hneg : (t₂ - t₁) * (-a + b / ((c - t₁) * (c - t₂))) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith)
    linarith
  refine ⟨hderiv, hanti, ⟨alpha, ⟨le_rfl, hab.le⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ⟨htα, htβ⟩, rfl⟩
  rcases htα.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hanti (hab.le : alpha ≤ beta) htβ hlt).le

/-- **Strong-monotonicity counterexample for the hybrid frontier model**:
for the 5-DMU VRS technology $P$ with $A = (1, 1; 8)$, $B = (10, 5; 10)$, $C = (5, 10; 10)$,
$D = (10, 1; 8)$, $E = (10, 5; 8)$:
- $D, E \in P \cap \mathbb{R}^{2+1}_{++}$ and $D$ strictly dominates $E$ ($x_2^D = 1 < 5 = x_2^E$
  with equal $x_1 = 10$ and $y_1 = 8$);
- the hybrid model $M$ satisfies $M(D) = 7/10$ and $M(E) = 14/15$, so
  $M(D) < M(E)$, demonstrating that $M$ violates strong monotonicity on
  $P \cap \mathbb{R}^{m+s}_{++}$;
- by contrast, the RM measure satisfies $F(D) = 7/10 > 13/30 = F(E)$. -/
theorem appendixA_hybridModelM_counterexample :
    let xD := vec2 10 1
    let yD := vec1 8
    let xE := vec2 10 5
    let yE := vec1 8
    (xD, yD) ∈ vrsPPS appendixAX appendixAY ∧
      (xE, yE) ∈ vrsPPS appendixAX appendixAY ∧
      (∀ i, 0 < xD i) ∧ (∀ r, 0 < yD r) ∧
      (∀ i, 0 < xE i) ∧ (∀ r, 0 < yE r) ∧
      xD ≤ xE ∧ yE ≤ yD ∧ (xD, yD) ≠ (xE, yE) ∧
      hybridModelM (vrsPPS appendixAX appendixAY) xD yD = 7 / 10 ∧
      hybridModelM (vrsPPS appendixAX appendixAY) xE yE = 14 / 15 ∧
      hybridModelM (vrsPPS appendixAX appendixAY) xD yD <
        hybridModelM (vrsPPS appendixAX appendixAY) xE yE ∧
      rmMeasure (vrsPPS appendixAX appendixAY) xD yD = 7 / 10 ∧
      rmMeasure (vrsPPS appendixAX appendixAY) xE yE = 13 / 30 := by
  intro xD yD xE yE
  let P := vrsPPS appendixAX appendixAY
  have hDP : (xD, yD) ∈ P := mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 3
  have hEP : (xE, yE) ∈ P := mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 4
  have hMD : hybridModelM P xD yD = 7 / 10 := by
    have hfeas : IsMaxRMFeasible P xD yD (vec2 (1 / 10) 1) (vec1 1) :=
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
        (appendixA_stronglyEfficient_iff _ _).mpr
          ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
            by norm_num [xD], by norm_num [xD], by norm_num [yD]⟩⟩
    have hopt : IsMaxRMOptimal P xD yD (vec2 (1 / 10) 1) (vec1 1) := by
      refine ⟨hfeas, fun t p ⟨ht, _, hmem⟩ ↦ ?_⟩
      change (fun i ↦ t i * xD i, fun r ↦ p r * yD r) ∈
        stronglyEfficientFrontier (vrsPPS appendixAX appendixAY) at hmem
      rw [appendixA_stronglyEfficient_iff] at hmem
      obtain ⟨a, b, c, ha, hb, hc, habc, hx0, hx1, hy0⟩ := hmem
      have ht1 : t 1 ≤ 1 := (ht 1).2
      have hxD0 : xD 0 = 10 := rfl; have hxD1 : xD 1 = 1 := rfl; have hyD0 : yD 0 = 8 := rfl
      rw [hxD0] at hx0; rw [hxD1, mul_one] at hx1; rw [hyD0] at hy0
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha1 : a = 1 := by linarith
      have ht0_eq : t 0 = 1 / 10 := by linarith
      have hp0_eq : p 0 = 1 := by linarith
      have ht1_eq : t 1 = 1 := by linarith
      simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
        ht0_eq, ht1_eq, hp0_eq, vec2_zero', vec2_one', vec1_apply', le_rfl]
    rw [hybridModelM_def, hopt.maxRM_eq]
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
      vec2_zero', vec2_one', vec1_apply']
    norm_num
  have hME : hybridModelM P xE yE = 14 / 15 := by
    have hfeas : IsMaxRMFeasible P xE yE (vec2 1 1) (vec1 (5 / 4)) :=
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
        (appendixA_stronglyEfficient_iff _ _).mpr
          ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
            by norm_num [xE], by norm_num [xE], by norm_num [yE]⟩⟩
    have hopt : IsMaxRMOptimal P xE yE (vec2 1 1) (vec1 (5 / 4)) := by
      refine ⟨hfeas, fun t p ⟨ht, _, hmem⟩ ↦ ?_⟩
      change (fun i ↦ t i * xE i, fun r ↦ p r * yE r) ∈
        stronglyEfficientFrontier (vrsPPS appendixAX appendixAY) at hmem
      rw [appendixA_stronglyEfficient_iff] at hmem
      obtain ⟨a, b, c, ha, hb, hc, habc, hx0, hx1, hy0⟩ := hmem
      have ht1 : t 1 ≤ 1 := (ht 1).2
      have hxE0 : xE 0 = 10 := rfl; have hxE1 : xE 1 = 5 := rfl; have hyE0 : yE 0 = 8 := rfl
      rw [hxE0] at hx0; rw [hxE1] at hx1; rw [hyE0] at hy0
      have ha1 : a ≤ 1 := by linarith
      have hp0_eq : 8 * p 0 = 10 - 2 * a := by linarith
      have hp0_pos : 0 < p 0 := by linarith
      have hsum_t : t 0 + t 1 ≤ 2 - 13 / 10 * a := by linarith
      have hinv : (p 0)⁻¹ ≤ 4 / 5 + 13 / 10 * a := by
        rw [inv_eq_one_div, div_le_iff₀ hp0_pos]
        nlinarith [mul_nonneg ha (by linarith : 0 ≤ 57 - 13 * a)]
      simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
        vec2_zero', vec2_one', vec1_apply']
      norm_num; linarith
    rw [hybridModelM_def, hopt.maxRM_eq]
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
      vec2_zero', vec2_one', vec1_apply']
    norm_num
  have hFD : rmMeasure P xD yD = 7 / 10 := by
    have hprojD : (fun i ↦ vec2 (1 / 10) 1 i * xD i, fun r ↦ vec1 1 r * yD r) =
        (appendixAX 0, appendixAY 0) :=
      Prod.ext (funext fun i ↦ by fin_cases i <;> norm_num [xD, appendixAX])
        (funext fun r ↦ by fin_cases r; norm_num [yD, appendixAY])
    have hfeas : IsRMFeasible P xD yD (vec2 (1 / 10) 1) (vec1 1) :=
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
        hprojD ▸ mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 0⟩
    have hopt : IsRMOptimal P xD yD (vec2 (1 / 10) 1) (vec1 1) := by
      refine ⟨hfeas, fun t p ⟨ht, hp, _, _, lam, hlam0, hlam1, hlamX, hlamY⟩ ↦ ?_⟩
      rw [Fin.sum_univ_five] at hlam1
      have hx0 := hlamX 0; have hx1 := hlamX 1; have hy0 := hlamY 0
      rw [Fin.sum_univ_five] at hx0 hx1 hy0
      dsimp [appendixAX, appendixAY, xD, yD] at hx0 hx1 hy0
      have ht1 : t 1 ≤ 1 := (ht 1).2
      have hlam1_0 : lam 1 = 0 := by linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      have hlam2_0 : lam 2 = 0 := by linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      have hlam4_0 : lam 4 = 0 := by linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      have ht0_ge : 1 / 10 ≤ t 0 := by linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      have ht1_eq : t 1 = 1 := by linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      have hp0_le : p 0 ≤ 1 := by linarith
      have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hp 0)
      have hinv : 1 ≤ (p 0)⁻¹ := by
        rw [inv_eq_one_div]; exact (one_le_div hp0_pos).mpr hp0_le
      simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
        vec2_zero', vec2_one', vec1_apply']
      norm_num; linarith
    rw [hopt.rmMeasure_eq]
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
      vec2_zero', vec2_one', vec1_apply']
    norm_num
  have hFE : rmMeasure P xE yE = 13 / 30 := by
    have hprojE : (fun i ↦ vec2 (1 / 10) (1 / 5) i * xE i, fun r ↦ vec1 1 r * yE r) =
        (appendixAX 0, appendixAY 0) :=
      Prod.ext (funext fun i ↦ by fin_cases i <;> norm_num [xE, appendixAX])
        (funext fun r ↦ by fin_cases r; norm_num [yE, appendixAY])
    have hfeas : IsRMFeasible P xE yE (vec2 (1 / 10) (1 / 5)) (vec1 1) :=
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
        hprojE ▸ mem_vrsPPS_self appendixAX_nonneg appendixAY_nonneg 0⟩
    have hopt : IsRMOptimal P xE yE (vec2 (1 / 10) (1 / 5)) (vec1 1) := by
      refine ⟨hfeas, fun t p ⟨_, hp, _, _, lam, hlam0, hlam1, hlamX, hlamY⟩ ↦ ?_⟩
      rw [Fin.sum_univ_five] at hlam1
      have hx0 := hlamX 0; have hx1 := hlamX 1; have hy0 := hlamY 0
      rw [Fin.sum_univ_five] at hx0 hx1 hy0
      dsimp [appendixAX, appendixAY, xE, yE] at hx0 hx1 hy0
      have hp0_pos : 0 < p 0 := lt_of_lt_of_le zero_lt_one (hp 0)
      have hinv_ge : 1 - (lam 1 + lam 2) / 4 ≤ (p 0)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hp0_pos]
        have hp_bound : 8 * p 0 ≤ 8 + 2 * (lam 1 + lam 2) := by
          linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
        nlinarith [sq_nonneg (lam 1 + lam 2)]
      have ht0_ge : (1 + 9 * lam 1 + 4 * lam 2) / 10 ≤ t 0 := by
        linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      have ht1_ge : (1 + 4 * lam 1 + 9 * lam 2) / 5 ≤ t 1 := by
        linarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3, hlam0 4]
      simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
        vec2_zero', vec2_one', vec1_apply']
      norm_num; linarith [hlam0 1, hlam0 2]
    rw [hopt.rmMeasure_eq]
    simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one,
      vec2_zero', vec2_one', vec1_apply']
    norm_num
  have hneDE : (xD, yD) ≠ (xE, yE) := by
    intro heq
    have h := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 1) heq
    norm_num [xD, xE] at h
  exact ⟨hDP, hEP,
    fun i ↦ by fin_cases i <;> norm_num [xD], fun r ↦ by fin_cases r; norm_num [yD],
    fun i ↦ by fin_cases i <;> norm_num [xE], fun r ↦ by fin_cases r; norm_num [yE],
    fun i ↦ by fin_cases i <;> norm_num [xD, xE], fun r ↦ by fin_cases r; norm_num [yD, yE],
    hneDE, hMD, hME, by linarith, hFD, hFE⟩

end HybridFrontierModel

/-! ### 3. Compiling Source Discrepancy Witnesses -/

section SourceErrata

/-- **Airline FDEF halfspace subscript separation witness**:
repeating $v^*_3 = 10.8921$ in the $x_4$ coefficient defines a strictly larger halfspace on
$\mathbb{R}^{4+2}_+$ than $v^*_4 = 1.28423$, separated by $((0, 0, 0, 1000), (0, 2500))$. -/
theorem errata_table3_airline_subscript_sep :
    let V₃ : Fin 1 → Fin 4 → ℝ := fun _ ↦ vec4 0.407493 5.69403 10.8921 1.28423
    let V₃Misprint : Fin 1 → Fin 4 → ℝ := fun _ ↦ vec4 0.407493 5.69403 10.8921 10.8921
    let U₃ : Fin 1 → Fin 2 → ℝ := fun _ ↦ vec2 0.959148 7.22785
    let psi₃ : Fin 1 → ℝ := vec1 15201.7
    let z : (Fin 4 → ℝ) × (Fin 2 → ℝ) := (vec4 0 0 0 1000, vec2 0 2500)
    z ∈ exfaPPS V₃Misprint U₃ psi₃ ∧ z ∉ exfaPPS V₃ U₃ psi₃ := by
  intro V₃ V₃Misprint U₃ psi₃ z
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [mem_exfaPPS_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [z],
      fun r ↦ by fin_cases r <;> norm_num [z], fun k ↦ ?_⟩
    fin_cases k
    simp [z, V₃Misprint, U₃, psi₃, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num
  · rw [mem_exfaPPS_iff] at hmem
    have h0 := hmem.2.2 0
    simp [z, V₃, U₃, psi₃, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] at h0
    norm_num at h0

/-- **Slack-objective output-sign counterexample**:
reversing the output sign to $-\bm{\phi} \le -\bar{\bm{\phi}}$ in the strict decrease condition for
$g'$ fails on $\mathbb{R}_+ \times \mathbb{R}_{++}$: at $(\delta, \phi) = (0, 2)$ and
$(\bar{\delta}, \bar{\phi}) = (0, 1)$, we have $(\delta, -\phi) \le (\bar{\delta}, -\bar{\phi})$
and $(\delta, -\phi) \ne (\bar{\delta}, -\bar{\phi})$, yet
$g'(\delta, \phi) = 1/4 < 1/2 = g'(\bar{\delta}, \bar{\phi})$. -/
theorem errata_decrease_sign_counterexample :
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let p : Fin 1 → ℝ := fun _ ↦ 2
    let pBar : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, 0 ≤ d i) ∧ (∀ r, 0 < p r) ∧ (∀ r, 0 < pBar r) ∧
      d ≤ d ∧ (-p) ≤ (-pBar) ∧ (d, -p) ≠ (d, -pBar) ∧
      russellSlackObj d p < russellSlackObj d pBar := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ zero_lt_one, le_rfl,
    fun _ ↦ by norm_num, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0) h
    norm_num at h0
  · simp only [russellSlackObj_def]
    norm_num

/-- **Two-FDEF numerical example optimal projection witness for $\mathrm{DMU}_E$**:
the point $(1.4, 4.5) = (7/5, 9/2)$ lies outside $P_{\mathrm{EXFA}}$, whereas every max-RM or
max-SBM optimal solution at $\mathrm{DMU}_E = (3/2, 2)$ uniquely projects onto $(3/2, 9/2)$. -/
theorem errata_table2_E_projection_not_mem :
    let Q := exfaPPS table1V table1U table1Psi
    (vec1 (7 / 5), vec1 (9 / 2)) ∉ Q ∧
      ∀ theta phi : Fin 1 → ℝ,
        (IsMaxRMOptimal Q (vec1 (3 / 2)) (vec1 2) theta phi ∨
          IsMaxSBMOptimal Q (vec1 (3 / 2)) (vec1 2) theta phi) →
        (fun i ↦ theta i * vec1 (3 / 2) i, fun r ↦ phi r * vec1 2 r) =
          (vec1 (3 / 2), vec1 (9 / 2)) := by
  intro Q
  refine ⟨fun hmem ↦ ?_, fun theta phi hopt ↦ table2_E_opt_unique hopt⟩
  have h := (mem_table1Exfa_iff _ _).mp hmem
  norm_num at h

/-- **Five-DMU VRS supporting hyperplane constant witness**:
at $\mathrm{DMU}_A = (1, 1; 8)$, $\mathrm{DMU}_B = (10, 5; 10)$, and
$\mathrm{DMU}_C = (5, 10; 10)$, $2x_1 + 2x_2 - 13y_1 = -100 \ne 100$. -/
theorem errata_appendixA_hyperplane_const :
    ∀ j : Fin 3,
      2 * appendixAX j.castSucc.castSucc 0 + 2 * appendixAX j.castSucc.castSucc 1 -
        13 * appendixAY j.castSucc.castSucc 0 = -100 ∧
      2 * appendixAX j.castSucc.castSucc 0 + 2 * appendixAX j.castSucc.castSucc 1 -
        13 * appendixAY j.castSucc.castSucc 0 ≠ 100 := by
  intro j
  fin_cases j <;> norm_num [appendixAX, appendixAY]

end SourceErrata

end Papers.arxiv_2312_15422
