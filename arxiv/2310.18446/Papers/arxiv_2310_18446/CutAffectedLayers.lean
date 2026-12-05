module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.CutPaperRecurrences

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Cut-Affected Layer Counts and Step-Measure Factorization

Formalization of the random cut-affected layer counts `diagCutLayer`, `diagCutAffected`,
`offDiagCutLayer`, `offDiagCutAffected`, their integrability under `canonicalSkipMeasure`, and the
single-layer Bernoulli step factorization `integral_canonicalSkipMeasure_step` for Appendix B.1 of
`arXiv:2310.18446v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_18446.diagCutLayer`, `Papers.arxiv_2310_18446.diagCutAffected`
- `Papers.arxiv_2310_18446.offDiagCutLayer`, `Papers.arxiv_2310_18446.offDiagCutAffected`
- `Papers.arxiv_2310_18446.integrable_diagCutAffected`,
  `Papers.arxiv_2310_18446.integrable_offDiagCutAffected`
- `Papers.arxiv_2310_18446.integrable_comp_of_inj`,
  `Papers.arxiv_2310_18446.integral_comp_of_inj`,
  `Papers.arxiv_2310_18446.integral_canonicalSkipMeasure_step`,
  `Papers.arxiv_2310_18446.prod_bool_all_eq_one`,
  `Papers.arxiv_2310_18446.sum_bool_prod_card`,
  `Papers.arxiv_2310_18446.sum_bool_nonempty_max_weight`

## Source correspondence

- `appendix.tex` (`arXiv:2310.18446v1`, Appendix B.1, lines
  247–317): multi-level cut-affected node counts and geometric promotion step decomposition.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section CutAffectedLayers

/-- Layer-0 diagonal cut-affected node count for survival indicator `b : Fin n → Bool`. -/
def diagCutLayer {n : ℕ} (b : Fin n → Bool) : ℕ :=
  let S := Finset.univ.filter fun i : Fin n ↦ b i = true
  if hS : S.Nonempty then n ^ 2 - (S.max' hS).1 ^ 2 else if n = 0 then 0 else 2 * n - 1

/-- Definitional equation for `diagCutLayer` when `b` has at least one `true` entry. -/
theorem diagCutLayer_of_nonempty {n : ℕ} {b : Fin n → Bool}
    (hS : (Finset.univ.filter fun i : Fin n ↦ b i = true).Nonempty) :
    diagCutLayer b =
      n ^ 2 - ((Finset.univ.filter fun i : Fin n ↦ b i = true).max' hS).1 ^ 2 :=
  dite_eq_left hS

/-- Definitional equation for `diagCutLayer` when `1 ≤ n` and all entries of `b` are `false`. -/
theorem diagCutLayer_of_empty {n : ℕ} (hn : 1 ≤ n) {b : Fin n → Bool}
    (hS : ¬ (Finset.univ.filter fun i : Fin n ↦ b i = true).Nonempty) :
    diagCutLayer b = 2 * n - 1 := by
  dsimp only [diagCutLayer]
  rw [dite_eq_right hS, ite_eq_right_iff.mpr (by omega)]

private lemma sum_orderEmb_sub_one_lt {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (hS : (Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i).Nonempty) :
    ∑ j : Fin #(Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i),
        (ω ((Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i).orderEmbOfFin rfl j) - 1) <
      ∑ i : Fin (n + 1), ω i := by
  classical
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i; let e := S.orderEmbOfFin rfl
  have h1 : ∑ j : Fin #S, (ω (e j) - 1) ≤ ∑ i ∈ S, (ω i - 1) :=
    (Finset.sum_image (f := fun i ↦ ω i - 1) fun _ _ _ _ h ↦ e.injective h).symm.trans_le
      (Finset.sum_le_sum_of_subset
        (Finset.image_subset_iff.mpr fun j _ ↦ S.orderEmbOfFin_mem rfl j))
  obtain ⟨i₀, hi₀⟩ := hS; have hi₀_pos : 1 ≤ ω i₀ := (Finset.mem_filter.mp hi₀).2
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le
    (Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le (ω i) 1) ⟨i₀, hi₀, by omega⟩)
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))

/-- Total diagonal cut-affected node count across all Skip Orthogonal List levels `ℓ = 0, 1, ...`
for height profile `ω : Fin n → ℕ`. -/
def diagCutAffected : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, ω =>
    let S := Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i
    if hS : S.Nonempty then
      diagCutLayer (fun i ↦ decide (1 ≤ ω i)) +
        diagCutAffected (#S) (fun j : Fin #S ↦ ω (S.orderEmbOfFin rfl j) - 1)
    else 2 * (n + 1) - 1
termination_by _ ω => ∑ i, ω i
decreasing_by exact sum_orderEmb_sub_one_lt ω hS

/-- Base equation `diagCutAffected 0 ω = 0`. -/
@[simp]
theorem diagCutAffected_zero (ω : Fin 0 → ℕ) : diagCutAffected 0 ω = 0 := by
  rw [diagCutAffected.eq_def]

/-- Recursive equation for `diagCutAffected (n + 1) ω` when at least one coordinate has
`1 ≤ ω i`. -/
theorem diagCutAffected_succ_of_nonempty {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hS : (Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i).Nonempty) :
    diagCutAffected (n + 1) ω =
      diagCutLayer (fun i ↦ decide (1 ≤ ω i)) +
        diagCutAffected (#(Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i))
          (fun j ↦ ω ((Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i).orderEmbOfFin rfl j)
            - 1) := by
  rw [diagCutAffected.eq_2, dite_eq_left hS]

/-- Base-level equation for `diagCutAffected (n + 1) ω` when every coordinate vanishes. -/
theorem diagCutAffected_succ_of_empty {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hS : ¬ (Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω i).Nonempty) :
    diagCutAffected (n + 1) ω = 2 * (n + 1) - 1 := by
  rw [diagCutAffected.eq_2, dite_eq_right hS]

/-- Layer-0 off-diagonal rectangular cut-affected node count for survival indicators
`(b₁ : Fin n → Bool)` and `(b₂ : Fin m → Bool)`. -/
def offDiagCutLayer {n m : ℕ} (b₁ : Fin n → Bool) (b₂ : Fin m → Bool) : ℕ :=
  if n = 0 ∨ m = 0 then 0 else
    let S₁ := Finset.univ.filter fun i : Fin n ↦ b₁ i = true
    let S₂ := Finset.univ.filter fun j : Fin m ↦ b₂ j = true
    if h₁ : S₁.Nonempty then
      if h₂ : S₂.Nonempty then n * m - (S₁.max' h₁).1 * (S₂.max' h₂).1 else n + m - 1
    else n + m - 1

/-- Definitional equation for `offDiagCutLayer` when `1 ≤ n, m` and both sides survive. -/
theorem offDiagCutLayer_of_nonempty {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {b₁ : Fin n → Bool} {b₂ : Fin m → Bool}
    (h₁ : (Finset.univ.filter fun i : Fin n ↦ b₁ i = true).Nonempty)
    (h₂ : (Finset.univ.filter fun j : Fin m ↦ b₂ j = true).Nonempty) :
    offDiagCutLayer b₁ b₂ = n * m -
      ((Finset.univ.filter fun i : Fin n ↦ b₁ i = true).max' h₁).1 *
        ((Finset.univ.filter fun j : Fin m ↦ b₂ j = true).max' h₂).1 := by
  dsimp only [offDiagCutLayer]
  rw [ite_eq_right_iff.mpr (by omega), dite_eq_left h₁, dite_eq_left h₂]

/-- Definitional equation for `offDiagCutLayer` when `1 ≤ n, m`, side 1 survives,
side 2 fails. -/
theorem offDiagCutLayer_of_empty_right {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {b₁ : Fin n → Bool} {b₂ : Fin m → Bool}
    (h₁ : (Finset.univ.filter fun i : Fin n ↦ b₁ i = true).Nonempty)
    (h₂ : ¬ (Finset.univ.filter fun j : Fin m ↦ b₂ j = true).Nonempty) :
    offDiagCutLayer b₁ b₂ = n + m - 1 := by
  dsimp only [offDiagCutLayer]
  rw [ite_eq_right_iff.mpr (by omega), dite_eq_left h₁, dite_eq_right h₂]

/-- Definitional equation for `offDiagCutLayer` when `1 ≤ n, m` and side 1 fails. -/
theorem offDiagCutLayer_of_empty_left {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {b₁ : Fin n → Bool} (b₂ : Fin m → Bool)
    (h₁ : ¬ (Finset.univ.filter fun i : Fin n ↦ b₁ i = true).Nonempty) :
    offDiagCutLayer b₁ b₂ = n + m - 1 := by
  dsimp only [offDiagCutLayer]
  rw [ite_eq_right_iff.mpr (by omega), dite_eq_right h₁]

/-- Total off-diagonal rectangular cut-affected node count across all Skip Orthogonal List levels
`ℓ = 0, 1, ...` for row heights `ω₁ : Fin n → ℕ` and column heights `ω₂ : Fin m → ℕ`. -/
def offDiagCutAffected : (n m : ℕ) → (Fin n → ℕ) → (Fin m → ℕ) → ℕ
  | 0, _, _, _ => 0
  | _, 0, _, _ => 0
  | n + 1, m + 1, ω₁, ω₂ =>
    let S₁ := Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω₁ i
    let S₂ := Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ ω₂ j
    if h₁ : S₁.Nonempty then
      if h₂ : S₂.Nonempty then
        offDiagCutLayer (fun i ↦ decide (1 ≤ ω₁ i)) (fun j ↦ decide (1 ≤ ω₂ j)) +
          offDiagCutAffected (#S₁) (#S₂)
            (fun i : Fin #S₁ ↦ ω₁ (S₁.orderEmbOfFin rfl i) - 1)
            (fun j : Fin #S₂ ↦ ω₂ (S₂.orderEmbOfFin rfl j) - 1)
      else (n + 1) + (m + 1) - 1
    else (n + 1) + (m + 1) - 1
termination_by _ _ ω₁ _ => ∑ i, ω₁ i
decreasing_by exact sum_orderEmb_sub_one_lt ω₁ h₁

/-- Base equation `offDiagCutAffected n m ω₁ ω₂ = 0` when `n = 0 ∨ m = 0`. -/
theorem offDiagCutAffected_eq_zero {n m : ℕ} (ω₁ : Fin n → ℕ) (ω₂ : Fin m → ℕ)
    (h : n = 0 ∨ m = 0) : offDiagCutAffected n m ω₁ ω₂ = 0 := by
  rcases h with rfl | rfl
  · rw [offDiagCutAffected.eq_def]
  · cases n <;> rw [offDiagCutAffected.eq_def]

/-- Recursive equation for `offDiagCutAffected (n + 1) (m + 1)` when both sides survive. -/
theorem offDiagCutAffected_succ_succ_of_nonempty {n m : ℕ}
    {ω₁ : Fin (n + 1) → ℕ} {ω₂ : Fin (m + 1) → ℕ}
    (h₁ : (Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω₁ i).Nonempty)
    (h₂ : (Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ ω₂ j).Nonempty) :
    offDiagCutAffected (n + 1) (m + 1) ω₁ ω₂ =
      offDiagCutLayer (fun i ↦ decide (1 ≤ ω₁ i)) (fun j ↦ decide (1 ≤ ω₂ j)) +
        offDiagCutAffected (#(Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω₁ i))
          (#(Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ ω₂ j))
          (fun i ↦
            ω₁ ((Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω₁ i).orderEmbOfFin rfl i) - 1)
          (fun j ↦
            ω₂ ((Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ ω₂ j).orderEmbOfFin rfl j)
              - 1) := by
  rw [offDiagCutAffected.eq_3, dite_eq_left h₁, dite_eq_left h₂]

/-- Base-level equation for `offDiagCutAffected (n + 1) (m + 1)` when column side vanishes. -/
theorem offDiagCutAffected_succ_succ_of_empty_right {n m : ℕ}
    {ω₁ : Fin (n + 1) → ℕ} (ω₂ : Fin (m + 1) → ℕ)
    (h₁ : (Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω₁ i).Nonempty)
    (h₂ : ¬ (Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ ω₂ j).Nonempty) :
    offDiagCutAffected (n + 1) (m + 1) ω₁ ω₂ = (n + 1) + (m + 1) - 1 := by
  rw [offDiagCutAffected.eq_3, dite_eq_left h₁, dite_eq_right h₂]

/-- Base-level equation for `offDiagCutAffected (n + 1) (m + 1)` when row side vanishes. -/
theorem offDiagCutAffected_succ_succ_of_empty_left {n m : ℕ}
    {ω₁ : Fin (n + 1) → ℕ} (ω₂ : Fin (m + 1) → ℕ)
    (h₁ : ¬ (Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ ω₁ i).Nonempty) :
    offDiagCutAffected (n + 1) (m + 1) ω₁ ω₂ = (n + 1) + (m + 1) - 1 := by
  rw [offDiagCutAffected.eq_3, dite_eq_right h₁]

private lemma diagCutAffected_le_bound :
    ∀ (s n : ℕ) (ω : Fin n → ℕ), ∑ i : Fin n, ω i = s → diagCutAffected n ω ≤ (1 + s) * n ^ 2 := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n ω hs; cases n with
    | zero => simp
    | succ m =>
      let S := Finset.univ.filter fun i : Fin (m + 1) ↦ 1 ≤ ω i
      have h2m : 2 * (m + 1) - 1 ≤ (m + 1) ^ 2 := by
        cases m with | zero => simp | succ k => rw [sq]; nlinarith [Nat.sub_le (2 * (k + 2)) 1]
      by_cases hS : S.Nonempty
      · have hlt := sum_orderEmb_sub_one_lt ω hS; rw [hs] at hlt
        have hsq := Nat.pow_le_pow_left
          ((Finset.card_le_card (Finset.filter_subset (fun i : Fin (m + 1) ↦ 1 ≤ ω i) Finset.univ)
            ).trans_eq (Fintype.card_fin _)) 2
        have hlay : diagCutLayer (fun i ↦ decide (1 ≤ ω i)) ≤ (m + 1) ^ 2 := by
          dsimp only [diagCutLayer]; split_ifs <;> [exact Nat.sub_le _ _; omega; exact h2m]
        rw [diagCutAffected, dite_eq_left hS]
        have hmul : (1 + ∑ j : Fin #S, (ω (S.orderEmbOfFin rfl j) - 1)) * (#S) ^ 2 ≤
            s * (m + 1) ^ 2 := by rw [add_comm 1 _]; exact Nat.mul_le_mul hlt hsq
        exact ((add_le_add hlay (ih _ hlt (#S) _ rfl)).trans (Nat.add_le_add_left hmul _)).trans_eq
          (by ring)
      · rw [diagCutAffected, dite_eq_right hS]
        exact h2m.trans ((one_mul _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right 1 s)))

private lemma offDiagCutAffected_le_bound :
    ∀ (s n m : ℕ) (ω₁ : Fin n → ℕ) (ω₂ : Fin m → ℕ), ∑ i : Fin n, ω₁ i = s →
      offDiagCutAffected n m ω₁ ω₂ ≤ (1 + s) * (n * m + n + m) := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n m ω₁ ω₂ hs; cases n with
    | zero => simp [offDiagCutAffected]
    | succ a =>
      cases m with
      | zero => simp [offDiagCutAffected]
      | succ b =>
        let S₁ := Finset.univ.filter fun i : Fin (a + 1) ↦ 1 ≤ ω₁ i
        let S₂ := Finset.univ.filter fun j : Fin (b + 1) ↦ 1 ≤ ω₂ j
        let M := (a + 1) * (b + 1) + (a + 1) + (b + 1)
        have hbase : (a + 1) + (b + 1) - 1 ≤ (1 + s) * M :=
          (show (a + 1) + (b + 1) - 1 ≤ 1 * M by dsimp only [M]; omega).trans
            (Nat.mul_le_mul_right _ (Nat.le_add_right 1 s))
        by_cases h₁ : S₁.Nonempty
        · by_cases h₂ : S₂.Nonempty
          · have hlt := sum_orderEmb_sub_one_lt ω₁ h₁; rw [hs] at hlt
            have h1_le : #S₁ ≤ a + 1 := (Finset.card_le_card
              (Finset.filter_subset (fun i : Fin (a + 1) ↦ 1 ≤ ω₁ i) Finset.univ)).trans_eq
              (Fintype.card_fin _)
            have h2_le : #S₂ ≤ b + 1 := (Finset.card_le_card
              (Finset.filter_subset (fun j : Fin (b + 1) ↦ 1 ≤ ω₂ j) Finset.univ)).trans_eq
              (Fintype.card_fin _)
            have hprod : #S₁ * #S₂ + #S₁ + #S₂ ≤ M := by
              change #S₁ * #S₂ + #S₁ + #S₂ ≤ (a + 1) * (b + 1) + (a + 1) + (b + 1); nlinarith
            have hlay : offDiagCutLayer (fun i ↦ decide (1 ≤ ω₁ i))
                (fun j ↦ decide (1 ≤ ω₂ j)) ≤ M := by
              dsimp only [offDiagCutLayer, M]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
              split_ifs <;> [exact (Nat.sub_le _ _).trans (by omega); omega; omega]
            rw [offDiagCutAffected, dite_eq_left h₁, dite_eq_left h₂]
            have hmul : (1 + ∑ i : Fin #S₁, (ω₁ (S₁.orderEmbOfFin rfl i) - 1)) *
                (#S₁ * #S₂ + #S₁ + #S₂) ≤ s * M := by
              rw [add_comm 1 _]; exact Nat.mul_le_mul hlt hprod
            exact ((add_le_add hlay (ih _ hlt (#S₁) (#S₂) _ _ rfl)).trans
              (Nat.add_le_add_left hmul _)).trans_eq (by ring)
          · rw [offDiagCutAffected, dite_eq_left h₁, dite_eq_right h₂]; exact hbase
        · rw [offDiagCutAffected, dite_eq_right h₁]; exact hbase

private lemma integrable_coord_add_one' (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (s : S) :
    Integrable (fun ω : S → ℕ ↦ ((ω s + 1 : ℕ) : ℝ)) (canonicalSkipMeasure S p) := by
  have hmeas : Integrable (fun k : ℕ ↦ (k + 1 : ℝ)) (skipGeomMeasure p) := by
    let F : ℕ → ℕ → ℝ≥0∞ := fun ℓ k ↦ (Set.Ici ℓ).indicator 1 k
    have htsum : ∀ k : ℕ, ‖(k + 1 : ℝ)‖ₑ = ∑' ℓ : ℕ, F ℓ k := fun k ↦ by
      rw [Real.eNorm_of_nonneg (by positivity),
        tsum_eq_sum fun ℓ hℓ ↦ Set.indicator_of_notMem
          (Set.notMem_Ici.mpr (not_lt.mp (Finset.mem_range.not.mp hℓ))) 1,
        Finset.sum_congr rfl fun ℓ hℓ ↦
          Set.indicator_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) 1,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Pi.one_apply, mul_one,
        ← Nat.cast_add_one, ENNReal.ofReal_natCast]
    refine ⟨Measurable.aestronglyMeasurable Measurable.of_discrete, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [htsum]
    rw [lintegral_tsum fun _ ↦ Measurable.aemeasurable Measurable.of_discrete]
    have hmeas' : ∀ ℓ : ℕ, (∫⁻ k : ℕ, F ℓ k ∂skipGeomMeasure p) = ENNReal.ofReal (p ^ ℓ) :=
      fun ℓ ↦ by
        simp only [F, lintegral_indicator MeasurableSet.of_discrete, Pi.one_def, setLIntegral_one]
        rw [← skipGeomMeasure_real_Ici hp₀ hp₁ ℓ, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hmeas', ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ pow_nonneg hp₀.le ℓ)
      (hasSum_geometric_of_lt_one hp₀.le hp₁).summable]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun k : ℕ ↦ (k + 1 : ℝ))
      (Measure.map (fun ω : S → ℕ ↦ ω s) (canonicalSkipMeasure S p)) := by
    rw [canonicalSkipMeasure_def, (MeasureTheory.measurePreserving_eval _ s).map_eq]
    exact hmeas
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    hint.comp_measurable (measurable_pi_apply s)

private lemma integrable_sum_height_add_one' (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun ω : S → ℕ ↦ ∑ s : S, ((ω s + 1 : ℕ) : ℝ)) (canonicalSkipMeasure S p) := by
  classical
  have hsub : ∀ A : Finset S,
      Integrable (fun ω : S → ℕ ↦ ∑ s ∈ A, ((ω s + 1 : ℕ) : ℝ)) (canonicalSkipMeasure S p) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (integrable_coord_add_one' S hp₀ hp₁ a).add ih
  exact hsub Finset.univ

/-- Integrability of `diagCutAffected n ω` under `canonicalSkipMeasure (Fin n) p`. -/
theorem integrable_diagCutAffected (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun ω : Fin n → ℕ ↦ (diagCutAffected n ω : ℝ))
      (canonicalSkipMeasure (Fin n) p) := by
  refine ((integrable_sum_height_add_one' (Fin n) hp₀ hp₁).const_mul ((n : ℝ) ^ 2)).mono'
    (Measurable.aestronglyMeasurable Measurable.of_discrete) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_natCast]; cases n with
  | zero => simp
  | succ k =>
    have hb : (diagCutAffected (k + 1) ω : ℝ) ≤
        (1 + ∑ i : Fin (k + 1), (ω i : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast diagCutAffected_le_bound (∑ i, ω i) (k + 1) ω rfl
    have hsum : ∑ i : Fin (k + 1), ((ω i + 1 : ℕ) : ℝ) =
        (∑ i : Fin (k + 1), (ω i : ℝ)) + ((k + 1 : ℕ) : ℝ) := by simp [Finset.sum_add_distrib]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h0 : (0 : ℝ) ≤ ∑ i : Fin (k + 1), (ω i : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hsum]; nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 by rw [sq]; nlinarith]

/-- Integrability of `offDiagCutAffected n m (ω ∘ Sum.inl) (ω ∘ Sum.inr)` under
`canonicalSkipMeasure (Fin n ⊕ Fin m) p`. -/
theorem integrable_offDiagCutAffected (n m : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun ω : Fin n ⊕ Fin m → ℕ ↦
        (offDiagCutAffected n m (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ))
      (canonicalSkipMeasure (Fin n ⊕ Fin m) p) := by
  cases n with
  | zero => simp [offDiagCutAffected]
  | succ a =>
    cases m with
    | zero => simp [offDiagCutAffected]
    | succ b =>
      refine ((integrable_sum_height_add_one' (Fin (a + 1) ⊕ Fin (b + 1)) hp₀ hp₁).const_mul
        (((a + 1 : ℕ) : ℝ) * (b + 1 : ℕ) + (a + 1 : ℕ) + (b + 1 : ℕ))).mono'
        (Measurable.aestronglyMeasurable Measurable.of_discrete) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_natCast]
      have hb : (offDiagCutAffected (a + 1) (b + 1) (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ) ≤
          (1 + ∑ i : Fin (a + 1), (ω (Sum.inl i) : ℝ)) *
            (((a + 1 : ℕ) : ℝ) * (b + 1 : ℕ) + (a + 1 : ℕ) + (b + 1 : ℕ)) := by
        exact_mod_cast offDiagCutAffected_le_bound (∑ i, (ω ∘ Sum.inl) i) (a + 1) (b + 1)
          (ω ∘ Sum.inl) (ω ∘ Sum.inr) rfl
      have hle : 1 + ∑ i : Fin (a + 1), (ω (Sum.inl i) : ℝ) ≤
          ∑ x : Fin (a + 1) ⊕ Fin (b + 1), ((ω x + 1 : ℕ) : ℝ) := by
        rw [Fintype.sum_sum_type]
        have : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
        have h1 : 1 + ∑ i : Fin (a + 1), (ω (Sum.inl i) : ℝ) ≤
            ∑ i : Fin (a + 1), ((ω (Sum.inl i) + 1 : ℕ) : ℝ) := by
          simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; linarith
        linarith [show (0 : ℝ) ≤ ∑ j : Fin (b + 1), ((ω (Sum.inr j) + 1 : ℕ) : ℝ) from
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _]
      rw [mul_comm]; exact hb.trans (mul_le_mul_of_nonneg_right hle (by positivity))

private lemma canonicalSkipMeasure_map_inj {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) (p : ℝ) :
    Measure.map (fun η : B → ℕ ↦ η ∘ f) (canonicalSkipMeasure B p) = canonicalSkipMeasure A p := by
  classical
  refine Measure.ext_of_singleton fun η₀ ↦ ?_
  have hpre : (fun η : B → ℕ ↦ η ∘ f) ⁻¹' {η₀} =
      Set.pi Set.univ fun b : B ↦ if h : ∃ a : A, f a = b then {η₀ h.choose} else Set.univ := by
    ext η; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, funext_iff, Function.comp_apply]
    refine ⟨fun heq b ↦ ?_, fun hall a ↦ ?_⟩
    · split_ifs with h <;>
        [exact Set.mem_singleton_iff.mpr ((congrArg η h.choose_spec.symm).trans (heq h.choose));
         trivial]
    · have h := hall (f a); rw [dite_eq_left ⟨a, rfl⟩, Set.mem_singleton_iff] at h
      exact h.trans (congrArg η₀ (hf (Classical.choose_spec (⟨a, rfl⟩ : ∃ x, f x = f a))))
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]
  simp only [canonicalSkipMeasure_def]
  rw [show ({η₀} : Set (A → ℕ)) = Set.pi Set.univ fun a : A ↦ {η₀ a} by ext η; simp [funext_iff],
    Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun b : B ↦ ∃ a : A, f a = b),
    Finset.prod_eq_one (s := Finset.univ.filter fun b : B ↦ ¬ ∃ a : A, f a = b)
      (fun b hb ↦ by rw [dite_eq_right (Finset.mem_filter.mp hb).2, measure_univ]),
    mul_one, show Finset.univ.filter (fun b : B ↦ ∃ a : A, f a = b) = Finset.univ.image f by
      ext b; simp [eq_comm], Finset.prod_image (fun _ _ _ _ h ↦ hf h)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [dite_eq_left ⟨a, rfl⟩]
  exact congrArg (fun x ↦ skipGeomMeasure p {η₀ x}) (hf (⟨a, rfl⟩ : ∃ x, f x = f a).choose_spec)

/-- Pullback of integrability along `η ↦ η ∘ f` for an injective index map `f`. -/
theorem integrable_comp_of_inj {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) {p : ℝ} {g : (A → ℕ) → ℝ}
    (hg : Integrable g (canonicalSkipMeasure A p)) :
    Integrable (fun η : B → ℕ ↦ g (η ∘ f)) (canonicalSkipMeasure B p) := by
  rw [← canonicalSkipMeasure_map_inj hf p] at hg
  exact (MeasureTheory.integrable_map_measure hg.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mp hg

/-- Change of variables for expectations along `η ↦ η ∘ f` for an injective map `f`. -/
theorem integral_comp_of_inj {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) (p : ℝ) (g : (A → ℕ) → ℝ) :
    ∫ η : B → ℕ, g (η ∘ f) ∂canonicalSkipMeasure B p =
      ∫ ζ : A → ℕ, g ζ ∂canonicalSkipMeasure A p := by
  have hm := MeasureTheory.integral_map (μ := canonicalSkipMeasure B p)
    (φ := fun η : B → ℕ ↦ η ∘ f) Measurable.of_discrete.aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable
  rw [canonicalSkipMeasure_map_inj hf p] at hm; exact hm.symm

private def bernP (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

private lemma isProbabilityMeasure_bernP {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernP p) :=
  ⟨by rw [bernP, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀,
        sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma bernP_real_bool {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    (bernP p).real {b} = if b then p else 1 - p := by
  have : IsProbabilityMeasure (bernP p) := isProbabilityMeasure_bernP hp₀ hp₁
  rw [Measure.real, bernP, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  cases b <;> simp [ENNReal.toReal_ofReal, sub_nonneg.mpr hp₁, hp₀]

private lemma canonicalSkipMeasure_eq_map_stepGeom (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    canonicalSkipMeasure S p =
      Measure.map (fun z : (S → Bool) × (S → ℕ) ↦ fun s ↦ if z.1 s then z.2 s + 1 else 0)
        ((Measure.pi fun _ : S ↦ bernP p).prod (canonicalSkipMeasure S p)) := by
  classical
  have : IsProbabilityMeasure (bernP p) := isProbabilityMeasure_bernP hp₀.le hp₁.le
  refine Measure.ext_of_singleton fun ω ↦ ?_
  let b₀ : S → Bool := fun s ↦ decide (1 ≤ ω s)
  let B₀ : Set (S → ℕ) := Set.pi Set.univ fun s ↦ if 1 ≤ ω s then {ω s - 1} else Set.univ
  have hpre : (fun z : (S → Bool) × (S → ℕ) ↦ fun s ↦ if z.1 s then z.2 s + 1 else 0) ⁻¹' {ω} =
      {b₀} ×ˢ B₀ := by
    ext ⟨b, η⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, forall_true_left, funext_iff, b₀, B₀]
    refine ⟨fun h ↦ ⟨fun s ↦ ?_, fun s ↦ ?_⟩, fun ⟨hb, hη⟩ s ↦ ?_⟩
    · have hs := h s; cases hbs : b s <;> simp [hbs] at hs <;> simp [← hs]
    · split_ifs with h1
      · have hs := h s; cases hbs : b s <;> simp [hbs] at hs <;> [omega; simp [← hs]]
      · trivial
    · have hbs := hb s; have hηs := hη s; by_cases h1 : 1 ≤ ω s
      · simp only [h1, decide_true, ↓reduceIte, Set.mem_singleton_iff] at hbs hηs
        rw [hbs, hηs]; simp; omega
      · simp only [h1, decide_false] at hbs; rw [hbs]; simp; omega
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, Measure.prod_prod,
    show ({b₀} : Set (S → Bool)) = Set.pi Set.univ fun s ↦ {b₀ s} by ext y; simp [funext_iff],
    Measure.pi_pi, canonicalSkipMeasure_def, Measure.pi_pi,
    show ({ω} : Set (S → ℕ)) = Set.pi Set.univ fun s ↦ {ω s} by ext y; simp [funext_iff],
    Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  cases hω : ω s with
  | zero =>
    simp only [b₀, hω, show ¬ (1 ≤ 0) by omega, decide_false, ↓reduceIte, measure_univ, mul_one]
    have hbf : bernP p {false} = ENNReal.ofReal (1 - p) := by
      rw [bernP, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; simp
    rw [hbf, ← ENNReal.ofReal_toReal (measure_ne_top (skipGeomMeasure p) {0}), ← Measure.real,
      skipGeomMeasure_real_singleton hp₀ hp₁ 0, pow_zero, mul_one]
  | succ k =>
    simp only [b₀, hω, Nat.le_add_left, decide_true, ↓reduceIte, Nat.add_sub_cancel]
    have hbp : bernP p {true} = ENNReal.ofReal p := by
      rw [bernP, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; simp
    have hsg : ∀ j, skipGeomMeasure p {j} = ENNReal.ofReal ((1 - p) * p ^ j) := fun j ↦ by
      rw [← skipGeomMeasure_real_singleton hp₀ hp₁ j, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hbp, hsg k, hsg (k + 1), ← ENNReal.ofReal_mul hp₀.le, pow_succ']; congr 1; ring

/-- One-level geometric step decomposition of `∫ ω, F ω ∂canonicalSkipMeasure S p`. -/
theorem integral_canonicalSkipMeasure_step (S : Type*) [Fintype S] [DecidableEq S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {F : (S → ℕ) → ℝ}
    (hF : Integrable F (canonicalSkipMeasure S p)) :
    ∫ ω : S → ℕ, F ω ∂canonicalSkipMeasure S p =
      ∑ b : S → Bool, (∏ s : S, if b s then p else 1 - p) *
        ∫ η : S → ℕ, F (fun s ↦ if b s then η s + 1 else 0) ∂canonicalSkipMeasure S p := by
  classical
  have : IsProbabilityMeasure (bernP p) := isProbabilityMeasure_bernP hp₀.le hp₁.le
  let step : (S → Bool) × (S → ℕ) → (S → ℕ) := fun z s ↦ if z.1 s then z.2 s + 1 else 0
  have hmap := canonicalSkipMeasure_eq_map_stepGeom S hp₀ hp₁
  have hF_map : Integrable F
      (Measure.map step ((Measure.pi fun _ : S ↦ bernP p).prod (canonicalSkipMeasure S p))) := by
    rwa [← hmap]
  have hint_prod : Integrable (fun z ↦ F (step z))
      ((Measure.pi fun _ : S ↦ bernP p).prod (canonicalSkipMeasure S p)) :=
    (MeasureTheory.integrable_map_measure hF_map.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mp hF_map
  let Φ : (S → Bool) → ℝ := fun b ↦ ∫ η : S → ℕ, F (step (b, η)) ∂canonicalSkipMeasure S p
  have hΦ_int : Integrable Φ (Measure.pi fun _ : S ↦ bernP p) :=
    (integrable_const (∑ b : S → Bool, |Φ b|)).mono'
      (Measurable.aestronglyMeasurable Measurable.of_discrete)
      (ae_of_all _ fun b ↦ Finset.single_le_sum (f := fun x ↦ |Φ x|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b))
  conv_lhs => rw [hmap]
  rw [MeasureTheory.integral_map Measurable.of_discrete.aemeasurable hF_map.aestronglyMeasurable,
    MeasureTheory.integral_prod _ hint_prod, MeasureTheory.integral_fintype hΦ_int]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_eq_mul, Measure.real,
    show ({b} : Set (S → Bool)) = Set.pi Set.univ fun s ↦ {b s} by ext y; simp [funext_iff],
    Measure.pi_pi, ENNReal.toReal_prod]
  congr 1; exact Finset.prod_congr rfl fun s _ ↦ bernP_real_bool hp₀.le hp₁.le (b s)

/-- Sum of Bernoulli product weights over `Fin n → Bool` equals `1`. -/
theorem prod_bool_all_eq_one (n : ℕ) (p : ℝ) :
    ∑ b : Fin n → Bool, (∏ i : Fin n, if b i then p else 1 - p) = 1 := by
  have h := (Fintype.prod_sum fun (_ : Fin n) (x : Bool) ↦ if x then p else 1 - p).symm
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
  exact h.trans (Finset.prod_eq_one fun _ _ ↦ by ring)

private def snocBoolEquiv (N : ℕ) : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p i := Fin.lastCases p.1 p.2 i
  invFun f := (f (Fin.last N), fun j ↦ f j.castSucc)
  left_inv p := by ext <;> simp
  right_inv f := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma snocBoolEquiv_last (N : ℕ) (x : Bool) (b : Fin N → Bool) :
    snocBoolEquiv N (x, b) (Fin.last N) = x := by
  dsimp [snocBoolEquiv]
  exact Fin.lastCases_last

private lemma snocBoolEquiv_castSucc (N : ℕ) (x : Bool) (b : Fin N → Bool) (j : Fin N) :
    snocBoolEquiv N (x, b) j.castSucc = b j := by
  dsimp [snocBoolEquiv]
  exact Fin.lastCases_castSucc j

/-- Bernoulli weight sum grouped by Hamming weight `#(filter true)`. -/
theorem sum_bool_prod_card (N : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ b : Fin N → Bool, (∏ i : Fin N, if b i then p else 1 - p) *
        g #(Finset.univ.filter fun i : Fin N ↦ b i = true) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * g k := by
  induction N generalizing g with
  | zero => simp
  | succ N ih =>
    rw [← (snocBoolEquiv N).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have hprod : ∀ (x : Bool) (b : Fin N → Bool),
        (∏ i : Fin (N + 1), if snocBoolEquiv N (x, b) i then p else 1 - p) =
          (if x then p else 1 - p) * ∏ i : Fin N, if b i then p else 1 - p := fun x b ↦ by
      rw [Fin.prod_univ_succAbove _ (Fin.last N), Fin.succAbove_last]
      simp only [snocBoolEquiv_last, snocBoolEquiv_castSucc]
    have hcard : ∀ (x : Bool) (b : Fin N → Bool),
        #(Finset.univ.filter fun i : Fin (N + 1) ↦ snocBoolEquiv N (x, b) i = true) =
          (if x then 1 else 0) + #(Finset.univ.filter fun i : Fin N ↦ b i = true) :=
      fun x b ↦ by
        rw [Fin.univ_succAbove N (Fin.last N), Finset.filter_cons, snocBoolEquiv_last]
        cases x <;>
          simp [Finset.filter_map, Fin.succAboveEmb_apply,
            Fin.succAbove_last, snocBoolEquiv_castSucc, Finset.card_map, add_comm]
    simp_rw [hprod, hcard]
    simp only [ite_true, ite_false, Bool.false_eq_true]
    have h0 : ∀ b : Fin N → Bool, 0 + #(Finset.univ.filter fun i : Fin N ↦ b i = true) =
        #(Finset.univ.filter fun i : Fin N ↦ b i = true) := fun _ ↦ Nat.zero_add _
    have h1 : ∀ b : Fin N → Bool, 1 + #(Finset.univ.filter fun i : Fin N ↦ b i = true) =
        #(Finset.univ.filter fun i : Fin N ↦ b i = true) + 1 := fun _ ↦ Nat.add_comm _ _
    simp_rw [h0, h1, mul_assoc p, mul_assoc (1 - p), ← Finset.mul_sum]
    rw [ih (fun k ↦ g (k + 1)), ih g]
    conv_lhs => arg 1; arg 2; rw [Finset.sum_range_succ]
    conv_lhs => arg 2; arg 2; rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']; arg 1; rw [Finset.sum_range_succ]
    simp only [mul_add, Finset.mul_sum, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
      Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    have hmid : ∑ x ∈ Finset.range N,
        (p * ((N.choose x : ℝ) * p ^ x * (1 - p) ^ (N - x) * g (x + 1)) +
          (1 - p) * ((N.choose (x + 1) : ℝ) * p ^ (x + 1) * (1 - p) ^ (N - (x + 1)) * g (x + 1))) =
        ∑ x ∈ Finset.range N, ((N + 1).choose (x + 1) : ℝ) * p ^ (x + 1) *
          (1 - p) ^ (N + 1 - (x + 1)) * g (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxN : x < N := Finset.mem_range.mp hx
      have hch : ((N + 1).choose (x + 1) : ℝ) = (N.choose x : ℝ) + (N.choose (x + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ N x
      rw [show N + 1 - (x + 1) = N - x by omega, show N - x = (N - (x + 1)) + 1 by omega,
        pow_succ', pow_succ', hch]; ring
    rw [hmid, pow_succ' p N, pow_succ' (1 - p) N]; ring

/-- Bernoulli weight sum over non-empty configurations grouped by the distance `k` from `m + 1`
to the largest surviving index. -/
theorem sum_bool_nonempty_max_weight (m : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) → Bool ↦
        (Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true).Nonempty),
      (∏ i : Fin (m + 1), if b i then p else 1 - p) *
        g (if h : (Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true).Nonempty then
          (m + 1) - ((Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true).max' h).1 else 0) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (1 - p) ^ (k - 1) * p * g k := by
  classical
  induction m generalizing g with
  | zero =>
    have hsub : (Finset.univ.filter fun b : Fin 1 → Bool ↦
        (Finset.univ.filter fun i : Fin 1 ↦ b i = true).Nonempty) = {fun _ ↦ true} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_nonempty_iff,
        Finset.mem_singleton, funext_iff, Fin.forall_fin_one]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi, fun h ↦ ⟨0, h⟩⟩
    rw [hsub, Finset.sum_singleton]; simp
  | succ m ih =>
    let F {n : ℕ} (u : Fin n → Bool) := Finset.univ.filter fun i : Fin n ↦ u i = true
    rw [Finset.sum_filter, ← (snocBoolEquiv (m + 1)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hprod : ∀ (x : Bool) (b : Fin (m + 1) → Bool),
        (∏ i : Fin (m + 2), if snocBoolEquiv (m + 1) (x, b) i then p else 1 - p) =
          (if x then p else 1 - p) * ∏ i : Fin (m + 1), if b i then p else 1 - p := fun x b ↦ by
      rw [Fin.prod_univ_succAbove _ (Fin.last (m + 1)), Fin.succAbove_last]
      simp only [snocBoolEquiv_last, snocBoolEquiv_castSucc]
    have ht : ∀ b : Fin (m + 1) → Bool,
        (if (F (snocBoolEquiv (m + 1) (true, b))).Nonempty then
          (∏ i : Fin (m + 2), if snocBoolEquiv (m + 1) (true, b) i then p else 1 - p) *
            g (if h : (F (snocBoolEquiv (m + 1) (true, b))).Nonempty then
              (m + 2) - ((F (snocBoolEquiv (m + 1) (true, b))).max' h).1 else 0)
        else 0) = (∏ i : Fin (m + 1), if b i then p else 1 - p) * (p * g 1) := fun b ↦ by
      have hmem : Fin.last (m + 1) ∈ F (snocBoolEquiv (m + 1) (true, b)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, snocBoolEquiv_last (m + 1) true b⟩
      have hne : (F (snocBoolEquiv (m + 1) (true, b))).Nonempty := ⟨Fin.last (m + 1), hmem⟩
      have hmax : (F (snocBoolEquiv (m + 1) (true, b))).max' hne = Fin.last (m + 1) :=
        le_antisymm (Finset.max'_le _ _ _ fun i _ ↦ Fin.le_last i) (Finset.le_max' _ _ hmem)
      rw [ite_eq_left hne, dite_eq_left hne, hprod, ite_eq_left (rfl : (true : Bool) = true), hmax]
      simp only [Fin.val_last, show m + 2 - (m + 1) = 1 by omega]
      ring
    have hf : ∀ b : Fin (m + 1) → Bool,
        (if (F (snocBoolEquiv (m + 1) (false, b))).Nonempty then
          (∏ i : Fin (m + 2), if snocBoolEquiv (m + 1) (false, b) i then p else 1 - p) *
            g (if h : (F (snocBoolEquiv (m + 1) (false, b))).Nonempty then
              (m + 2) - ((F (snocBoolEquiv (m + 1) (false, b))).max' h).1 else 0)
        else 0) = (1 - p) * (if (F b).Nonempty then
          (∏ i : Fin (m + 1), if b i then p else 1 - p) *
            g ((if h : (F b).Nonempty then (m + 1) - ((F b).max' h).1 else 0) + 1)
        else 0) := fun b ↦ by
      have hfeq : F (snocBoolEquiv (m + 1) (false, b)) = (F b).map Fin.castSuccEmb := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [F, snocBoolEquiv_last, Fin.castSucc_ne_last]
        · simp [F, snocBoolEquiv_castSucc]
      by_cases hne : (F b).Nonempty
      · have hne' : (F (snocBoolEquiv (m + 1) (false, b))).Nonempty := by rw [hfeq]; exact hne.map
        rw [ite_eq_left hne', dite_eq_left hne', ite_eq_left hne, dite_eq_left hne, hprod,
          ite_eq_right Bool.false_ne_true]
        have hmax : ((F (snocBoolEquiv (m + 1) (false, b))).max' hne').1 = ((F b).max' hne).1 :=
          congrArg Fin.val <| le_antisymm (Finset.max'_le _ _ _ fun i hi ↦ by
              rw [hfeq] at hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
              exact Finset.le_max' _ j hj)
            (Finset.le_max' _ _ (hfeq ▸ Finset.mem_map_of_mem _ (Finset.max'_mem _ hne)))
        have hle := le_of_lt ((F b).max' hne).isLt
        rw [hmax, show m + 2 - ((F b).max' hne).1 = m + 1 - ((F b).max' hne).1 + 1 by omega]
        ring
      · have hne' : ¬ (F (snocBoolEquiv (m + 1) (false, b))).Nonempty := by
          rw [hfeq]; simpa using hne
        rw [ite_eq_right hne', ite_eq_right hne, mul_zero]
    dsimp only [F] at ht hf
    simp_rw [ht, hf, ← Finset.sum_mul, prod_bool_all_eq_one, one_mul, ← Finset.mul_sum,
      ← Finset.sum_filter]
    rw [ih (fun k ↦ g (k + 1)), sum_Icc_shift, sum_Icc_shift, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.add_sub_cancel_right, Nat.zero_add, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']; ring

end CutAffectedLayers

end Papers.arxiv_2310_18446
