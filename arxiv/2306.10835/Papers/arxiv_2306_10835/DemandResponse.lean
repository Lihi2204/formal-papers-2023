module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10835.Preliminaries

import Mathlib.Data.Finset.SymmDiff

/-!
# Demand Response for Frequency Regulation

This module formalizes the mathematical formulation and structural properties of Section 5.1
("Demand response for frequency regulation", Eq. (17)) of *Online Dynamic Submodular
Optimization* (`arXiv:2306.10835v3` by Antoine Lesage-Landry and Julien Pallage):

* **Time-varying feasible load sets (`demandResponseFeasible`)**:
  load subsets `S` meeting or exceeding the regulation setpoint `r`.
* **Partition-sum objective (`demandResponseObj`) and exact collapse (`demandResponseObj_eq`)**:
  collapsing the subset sum over `A : Finset V` to `((∑ n ∈ S, u n)^2 - (∑ n, u n)^2)` on
  `S ∈ demandResponseFeasible u r` and `0` otherwise, together with nonpositivity and quadratic
  envelope bounds (`demandResponseObj_le_zero_of_nonneg`, `abs_demandResponseObj_le_of_nonneg`).
* **Supermodularity analysis (`demandResponseQuadTerm`,
  `demandResponseQuadTerm_supermodular_of_nonneg`,
  `demandResponseQuadTerm_strict_supermodular_of_pos`,
  `not_isSubmodular_demandResponseObj_on_feasible`)**:
  proving that for nonnegative load powers `u`, the unnegated quadratic load-power objective
  `S ↦ (∑ n ∈ S, u n)^2 - (∑ n, u n)^2` is supermodular (strictly supermodular when both
  disjoint differences carry positive load), so `demandResponseObj` violates submodularity even
  on subsets that all lie inside `demandResponseFeasible`.

## Main declarations

* `demandResponseFeasible`, `demandResponseFeasible_def`, `mem_demandResponseFeasible`,
  `demandResponseFeasible_nonempty_of_sum_ge`.
* `demandResponseObj`, `demandResponseObj_def`, `demandResponseObj_eq`,
  `demandResponseObj_le_zero_of_nonneg`, `abs_demandResponseObj_le_of_nonneg`.
* `demandResponseQuadTerm`, `demandResponseQuadTerm_def`,
  `demandResponseQuadTerm_supermodular_of_nonneg`,
  `demandResponseQuadTerm_strict_supermodular_of_pos`,
  `not_isSubmodular_demandResponseObj_on_feasible`.

## Source correspondence

* Section 5.1 (`Demand response for frequency regulation`, Eq. (17)):
  `demandResponseFeasible`, `demandResponseObj`, `demandResponseObj_eq`.

## Formalization notes

* In Section 5.1 (Eq. (17)), the bracketed quadratic term
  `S ↦ (∑ n ∈ S, u n)^2 - (∑ n, u n)^2` is supermodular for `u ≥ 0` (strictly supermodular for
  `u > 0`), and `demandResponseObj` fails submodularity even when all evaluated subsets lie in
  `demandResponseFeasible u r` (`not_isSubmodular_demandResponseObj_on_feasible`). In addition,
  Eq. (17) uses time-varying feasible sets `R_t`, which Section 6 explicitly notes are outside
  the static-constraint `OSPGD` regret bounds proved in Section 4.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

section DemandResponse

/-- Feasible load subsets `S` whose aggregate power meets or exceeds the regulation target `r`. -/
def demandResponseFeasible {V : Type*} (u : V → ℝ) (r : ℝ) : Set (Finset V) :=
  {S : Finset V | r ≤ ∑ n ∈ S, u n}

/-- Definitional characterization of `demandResponseFeasible`. -/
theorem demandResponseFeasible_def {V : Type*} (u : V → ℝ) (r : ℝ) :
    demandResponseFeasible u r = {S : Finset V | r ≤ ∑ n ∈ S, u n} :=
  rfl

/-- Membership characterization of `demandResponseFeasible`. -/
@[simp]
theorem mem_demandResponseFeasible {V : Type*} (u : V → ℝ) (r : ℝ) (S : Finset V) :
    S ∈ demandResponseFeasible u r ↔ r ≤ ∑ n ∈ S, u n :=
  Iff.rfl

/-- If total available load power `∑ n, u n` meets `r`, then `demandResponseFeasible u r` is
nonempty. -/
theorem demandResponseFeasible_nonempty_of_sum_ge {V : Type*} [Fintype V]
    {u : V → ℝ} {r : ℝ} (hr : r ≤ ∑ n : V, u n) :
    (demandResponseFeasible u r).Nonempty :=
  ⟨Finset.univ, hr⟩

/-- Partition-sum formulation of the demand-response objective for load powers `u` and regulation
target `r`. -/
noncomputable def demandResponseObj {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  ∑ A : Finset V,
    ((∑ n ∈ A, u n) ^ 2 - (∑ n : V, u n) ^ 2) *
      max (0 : ℝ) (((S ∩ A).card : ℝ) - ((S ∪ A).card : ℝ) + 1) *
      (if r ≤ ∑ n ∈ A, u n then (1 : ℝ) else 0)

/-- Definitional formula for `demandResponseObj`. -/
theorem demandResponseObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (r : ℝ) (S : Finset V) :
    demandResponseObj u r S =
      ∑ A : Finset V,
        ((∑ n ∈ A, u n) ^ 2 - (∑ n : V, u n) ^ 2) *
          max (0 : ℝ) (((S ∩ A).card : ℝ) - ((S ∪ A).card : ℝ) + 1) *
          (if r ≤ ∑ n ∈ A, u n then (1 : ℝ) else 0) :=
  rfl

/-- Exact algebraic simplification of `demandResponseObj`: the sum over `A : Finset V` collapses to
the single term `A = S`. -/
theorem demandResponseObj_eq {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → ℝ) (r : ℝ) (S : Finset V) :
    demandResponseObj u r S =
      if r ≤ ∑ n ∈ S, u n then (∑ n ∈ S, u n) ^ 2 - (∑ n : V, u n) ^ 2 else 0 := by
  rw [demandResponseObj_def]
  have hother :
      ∀ A ∈ (Finset.univ : Finset (Finset V)), A ≠ S →
        ((∑ n ∈ A, u n) ^ 2 - (∑ n : V, u n) ^ 2) *
          max (0 : ℝ) (((S ∩ A).card : ℝ) - ((S ∪ A).card : ℝ) + 1) *
          (if r ≤ ∑ n ∈ A, u n then (1 : ℝ) else 0) = 0 := by
    intro A _ hne
    have hlt : (S ∩ A).card < (S ∪ A).card := by
      refine lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_union) fun hcard ↦ ?_
      have heq : S ∩ A = S ∪ A :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_union hcard.symm.le
      have hSA : S ⊆ A := (Finset.subset_union_left.trans heq.symm.subset).trans
        Finset.inter_subset_right
      have hAS : A ⊆ S := (Finset.subset_union_right.trans heq.symm.subset).trans
        Finset.inter_subset_left
      exact hne (Finset.Subset.antisymm hAS hSA)
    have hleR : ((S ∩ A).card : ℝ) + 1 ≤ ((S ∪ A).card : ℝ) := by
      exact_mod_cast hlt
    have hmax : max (0 : ℝ) (((S ∩ A).card : ℝ) - ((S ∪ A).card : ℝ) + 1) = 0 :=
      max_eq_left (by linarith)
    rw [hmax, mul_zero, zero_mul]
  rw [Finset.sum_eq_single S hother (fun hmem ↦ absurd (Finset.mem_univ S) hmem)]
  simp only [Finset.inter_self, Finset.union_self, sub_self, zero_add]
  rw [max_eq_right zero_le_one, mul_one]
  split_ifs <;> ring

/-- For nonnegative load powers `u`, `demandResponseObj u r S ≤ 0`. -/
theorem demandResponseObj_le_zero_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → ℝ} (hu : ∀ n : V, 0 ≤ u n) (r : ℝ) (S : Finset V) :
    demandResponseObj u r S ≤ 0 := by
  rw [demandResponseObj_eq]
  split_ifs
  · have hsum_nonneg : 0 ≤ ∑ n ∈ S, u n := Finset.sum_nonneg fun n _ ↦ hu n
    have hsum_le : ∑ n ∈ S, u n ≤ ∑ n : V, u n := Finset.sum_le_univ_sum_of_nonneg hu
    have hsq : (∑ n ∈ S, u n) ^ 2 ≤ (∑ n : V, u n) ^ 2 :=
      pow_le_pow_left₀ hsum_nonneg hsum_le 2
    linarith
  · exact le_rfl

/-- For nonnegative load powers `u`, `|demandResponseObj u r S| ≤ (∑ n, u n) ^ 2`. -/
theorem abs_demandResponseObj_le_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → ℝ} (hu : ∀ n : V, 0 ≤ u n) (r : ℝ) (S : Finset V) :
    |demandResponseObj u r S| ≤ (∑ n : V, u n) ^ 2 := by
  rw [abs_of_nonpos (demandResponseObj_le_zero_of_nonneg hu r S), demandResponseObj_eq]
  split_ifs
  · have hsq_nonneg : 0 ≤ (∑ n ∈ S, u n) ^ 2 := sq_nonneg _
    linarith
  · rw [neg_zero]
    exact sq_nonneg _

/-- The quadratic load-power objective `S ↦ (∑ n ∈ S, u n)^2 - (∑ n : V, u n)^2` appearing in
the brackets of `demandResponseObj`. -/
def demandResponseQuadTerm {V : Type*} [Fintype V] (u : V → ℝ) (S : Finset V) : ℝ :=
  (∑ n ∈ S, u n) ^ 2 - (∑ n : V, u n) ^ 2

/-- Definitional formula for `demandResponseQuadTerm`. -/
theorem demandResponseQuadTerm_def {V : Type*} [Fintype V] (u : V → ℝ) (S : Finset V) :
    demandResponseQuadTerm u S = (∑ n ∈ S, u n) ^ 2 - (∑ n : V, u n) ^ 2 :=
  rfl

private lemma sum_inter_add_sum_sdiff_dr {V : Type*} [DecidableEq V]
    (u : V → ℝ) (A B : Finset V) :
    (∑ n ∈ A ∩ B, u n) + ∑ n ∈ A \ B, u n = ∑ n ∈ A, u n := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun n hA hB ↦ (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hA).2
  have hun : A ∩ B ∪ A \ B = A := by
    ext n
    simp
  rw [← Finset.sum_union hdisj, hun]

private lemma sum_union_eq_sum_inter_add_sdiff {V : Type*} [DecidableEq V]
    (u : V → ℝ) (S₁ S₂ : Finset V) :
    (∑ n ∈ S₁ ∪ S₂, u n) =
      (∑ n ∈ S₁ ∩ S₂, u n) + (∑ n ∈ S₁ \ S₂, u n) + ∑ n ∈ S₂ \ S₁, u n := by
  have h1 : (∑ n ∈ S₁ ∪ S₂, u n) + ∑ n ∈ S₁ ∩ S₂, u n = (∑ n ∈ S₁, u n) + ∑ n ∈ S₂, u n :=
    Finset.sum_union_inter
  have hS1 : (∑ n ∈ S₁ ∩ S₂, u n) + ∑ n ∈ S₁ \ S₂, u n = ∑ n ∈ S₁, u n :=
    sum_inter_add_sum_sdiff_dr u S₁ S₂
  have hS2 : (∑ n ∈ S₁ ∩ S₂, u n) + ∑ n ∈ S₂ \ S₁, u n = ∑ n ∈ S₂, u n := by
    rw [Finset.inter_comm]
    exact sum_inter_add_sum_sdiff_dr u S₂ S₁
  linarith

/-- For nonnegative load powers `u`, the quadratic demand-response bracket term
`demandResponseQuadTerm u` is supermodular (`TauCeti.IsSubmodular (-demandResponseQuadTerm u)`),
meaning `q (S₁) + q (S₂) ≤ q (S₁ ∪ S₂) + q (S₁ ∩ S₂)` for all `S₁, S₂`. -/
theorem demandResponseQuadTerm_supermodular_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → ℝ} (hu : ∀ n : V, 0 ≤ u n) :
    TauCeti.IsSubmodular (fun S ↦ -demandResponseQuadTerm u S) := by
  rw [TauCeti.isSubmodular_def]
  intro S₁ S₂
  dsimp only [demandResponseQuadTerm_def]
  set c : ℝ := ∑ n ∈ S₁ ∩ S₂, u n
  set a : ℝ := ∑ n ∈ S₁ \ S₂, u n
  set b : ℝ := ∑ n ∈ S₂ \ S₁, u n
  have hS1 : ∑ n ∈ S₁, u n = c + a := (sum_inter_add_sum_sdiff_dr u S₁ S₂).symm
  have hS2 : ∑ n ∈ S₂, u n = c + b := by
    rw [← sum_inter_add_sum_sdiff_dr u S₂ S₁, Finset.inter_comm]
  have hunion : ∑ n ∈ S₁ ∪ S₂, u n = c + a + b := sum_union_eq_sum_inter_add_sdiff u S₁ S₂
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun n _ ↦ hu n
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun n _ ↦ hu n
  have hdiff :
      ((c + a + b) ^ 2 + c ^ 2) - ((c + a) ^ 2 + (c + b) ^ 2) = 2 * a * b := by
    ring
  have hab : 0 ≤ 2 * a * b := mul_nonneg (mul_nonneg (by norm_num) ha0) hb0
  rw [hS1, hS2, hunion]
  linarith

/-- Whenever both `S₁ \ S₂` and `S₂ \ S₁` carry strictly positive aggregate load
(`0 < ∑ n ∈ S₁ \ S₂, u n` and `0 < ∑ n ∈ S₂ \ S₁, u n`), `demandResponseQuadTerm u` is
**strictly** supermodular: `q (S₁) + q (S₂) < q (S₁ ∪ S₂) + q (S₁ ∩ S₂)`. -/
theorem demandResponseQuadTerm_strict_supermodular_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → ℝ} {S₁ S₂ : Finset V}
    (h1 : 0 < ∑ n ∈ S₁ \ S₂, u n) (h2 : 0 < ∑ n ∈ S₂ \ S₁, u n) :
    demandResponseQuadTerm u S₁ + demandResponseQuadTerm u S₂ <
      demandResponseQuadTerm u (S₁ ∪ S₂) + demandResponseQuadTerm u (S₁ ∩ S₂) := by
  dsimp only [demandResponseQuadTerm_def]
  set c : ℝ := ∑ n ∈ S₁ ∩ S₂, u n
  set a : ℝ := ∑ n ∈ S₁ \ S₂, u n
  set b : ℝ := ∑ n ∈ S₂ \ S₁, u n
  have hS1 : ∑ n ∈ S₁, u n = c + a := (sum_inter_add_sum_sdiff_dr u S₁ S₂).symm
  have hS2 : ∑ n ∈ S₂, u n = c + b := by
    rw [← sum_inter_add_sum_sdiff_dr u S₂ S₁, Finset.inter_comm]
  have hunion : ∑ n ∈ S₁ ∪ S₂, u n = c + a + b := sum_union_eq_sum_inter_add_sdiff u S₁ S₂
  have hab : 0 < 2 * a * b := mul_pos (mul_pos (by norm_num) h1) h2
  have hdiff :
      ((c + a + b) ^ 2 + c ^ 2) - ((c + a) ^ 2 + (c + b) ^ 2) = 2 * a * b := by
    ring
  rw [hS1, hS2, hunion]
  linarith

/-- Even when `S₁`, `S₂`, `S₁ ∪ S₂`, and `S₁ ∩ S₂` all satisfy the feasibility threshold
`demandResponseFeasible u r` (so every indicator factor equals `1`), `demandResponseObj u r` still
violates the submodular inequality for `u = ![1, 1, 1]` and `r = 1` on `Fin 3`. -/
theorem not_isSubmodular_demandResponseObj_on_feasible :
    ∃ (u : Fin 3 → ℝ) (r : ℝ) (S₁ S₂ : Finset (Fin 3)),
      (∀ n : Fin 3, 0 < u n) ∧ 0 < r ∧
      S₁ ∈ demandResponseFeasible u r ∧
      S₂ ∈ demandResponseFeasible u r ∧
      S₁ ∪ S₂ ∈ demandResponseFeasible u r ∧
      S₁ ∩ S₂ ∈ demandResponseFeasible u r ∧
      demandResponseObj u r S₁ + demandResponseObj u r S₂ <
        demandResponseObj u r (S₁ ∪ S₂) + demandResponseObj u r (S₁ ∩ S₂) := by
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let S₁ : Finset (Fin 3) := {0, 1}
  let S₂ : Finset (Fin 3) := {0, 2}
  refine ⟨u, 1, S₁, S₂, fun _ ↦ by norm_num [u], by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · simp [demandResponseFeasible_def, u, S₁]
  · simp [demandResponseFeasible_def, u, S₂]
  · simp [mem_demandResponseFeasible, u, S₁, S₂]
  · simp [mem_demandResponseFeasible, u, S₁, S₂]
  · rw [demandResponseObj_eq, demandResponseObj_eq, demandResponseObj_eq, demandResponseObj_eq]
    have hcardU : ({0, 1} ∪ {0, 2} : Finset (Fin 3)).card = 3 := by decide
    have hcardI : ({0, 1} ∩ {0, 2} : Finset (Fin 3)).card = 1 := by decide
    have hcard1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hcard2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    simp only [u, S₁, S₂, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, hcardU, hcardI, hcard1, hcard2]
    norm_num

end DemandResponse

end Papers.arxiv_2306_10835

end
