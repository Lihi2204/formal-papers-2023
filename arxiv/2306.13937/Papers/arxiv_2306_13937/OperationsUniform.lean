module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2306_13937.Operations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform-in-`B` Asymptotic Disk-Page Complexity Bounds (Theorems 2, 3, and `is_connected`)

Quantifies the disk page size `B ≥ 1` directly inside the `Cslib.CostIsBigO` input bundles
(rather than as an external parameter), proving uniform `O(n² τ / B)`, `O(n² / B)`, and
`O(n / B)` bounds over all `1 ≤ B ≤ n` with `B`-independent constants `19`, `3`, and `4`.
-/

public section

namespace Papers.arxiv_2306_13937

open Asymptotics Cslib Filter

private theorem nat_div_max_le {n₁ n₂ : ℕ} {b₁ b₂ : ℕᵒᵈ}
    (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    n₁ / max 1 (OrderDual.ofDual b₁) ≤ n₂ / max 1 (OrderDual.ofDual b₂) := by
  have hb' : OrderDual.ofDual b₂ ≤ OrderDual.ofDual b₁ := hb
  have hmax_le : max 1 (OrderDual.ofDual b₂) ≤ max 1 (OrderDual.ofDual b₁) :=
    max_le_max le_rfl hb'
  have hmax_pos : 0 < max 1 (OrderDual.ofDual b₂) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact le_trans (Nat.div_le_div_right hn) (Nat.div_le_div_left hmax_le hmax_pos)

private theorem nat_div_add_const_le_real' {n B c : ℕ} (hB : 1 ≤ B) (hBn : B ≤ n) :
    ((n / B : ℕ) : ℝ) + (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) * ((n : ℝ) / (B : ℝ)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdiv : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hBpos]
    exact_mod_cast Nat.div_mul_le_self n B
  have h1 : (1 : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
    rw [one_le_div hBpos]
    exact_mod_cast hBn
  push_cast
  nlinarith

/-- Input bundle for uniform-in-`B` asymptotic disk-page cost of Algorithm 1, quantifying the
page size `B ≥ 1` inside the input rather than as an external parameter. -/
structure AddContactUniformInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Lifetime `τ`. -/
  τ : ℕ
  /-- Constant latency `δ`. -/
  δ : ℕ
  /-- Disk page size `B ≥ 1`. -/
  B : ℕ
  /-- Positivity guard on disk page size. -/
  hB : 1 ≤ B
  /-- Current disk-based TTC state. -/
  state : DiskTTC n τ δ
  /-- Source vertex of the new contact. -/
  u : Fin n
  /-- Destination vertex of the new contact. -/
  v : Fin n
  /-- Timestamp of the new contact. -/
  t : ℕ

/-- **Theorem 2 (uniform in `B`, `the:cost-algb-disk`, `main.tex:495-507`)**: Algorithm 1
(`add_contact`) accesses $O(n^2 \tau / B)$ pages on disk uniformly over all `1 ≤ B ≤ n` and
`1 ≤ τ`, with `B` quantified inside the `Cslib.CostIsBigO` input bundle. -/
theorem addContactDisk_costIsBigO_uniform :
    CostIsBigO
      (Filter.principal { p : ℕ × ℕ × ℕᵒᵈ |
        1 ≤ OrderDual.ofDual p.2.2 ∧ OrderDual.ofDual p.2.2 ≤ p.1 ∧ 1 ≤ p.2.1 })
      (fun p : ℕ × ℕ × ℕᵒᵈ ↦ (p.1 : ℝ) ^ 2 * (p.2.1 : ℝ) / ((OrderDual.ofDual p.2.2 : ℕ) : ℝ))
      (fun inp : AddContactUniformInput ↦ (inp.n, inp.τ, OrderDual.toDual inp.B))
      (fun inp : AddContactUniformInput ↦
        (addContactDisk inp.B inp.state inp.u inp.v inp.t).time) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ × ℕᵒᵈ ↦
      1 + (2 + 4 * p.1 * p.2.1) * (p.1 / max 1 (OrderDual.ofDual p.2.2) + 2)) ?_ ?_ ?_
  · rintro ⟨n₁, τ₁, b₁⟩ ⟨n₂, τ₂, b₂⟩ ⟨hn, hτ, hb⟩
    dsimp only at hn hτ hb ⊢
    have hdiv := nat_div_max_le hn hb
    have h1 : 2 + 4 * n₁ * τ₁ ≤ 2 + 4 * n₂ * τ₂ := by
      have hmul : n₁ * τ₁ ≤ n₂ * τ₂ := Nat.mul_le_mul hn hτ
      have h4 : 4 * (n₁ * τ₁) ≤ 4 * (n₂ * τ₂) := Nat.mul_le_mul_left 4 hmul
      linarith
    have h2 :
        (2 + 4 * n₁ * τ₁) * (n₁ / max 1 (OrderDual.ofDual b₁) + 2) ≤
          (2 + 4 * n₂ * τ₂) * (n₂ / max 1 (OrderDual.ofDual b₂) + 2) :=
      Nat.mul_le_mul h1 (Nat.add_le_add_right hdiv 2)
    linarith
  · refine IsBigO.of_bound 19 ?_
    rw [Filter.eventually_principal]
    rintro ⟨n, τ, b⟩ ⟨hB, hBn, hτ⟩
    dsimp only at hB hBn hτ ⊢
    have hmax : max 1 (OrderDual.ofDual b) = OrderDual.ofDual b := max_eq_right hB
    have hBpos : (0 : ℝ) < ((OrderDual.ofDual b : ℕ) : ℝ) := by exact_mod_cast hB
    have hn_ge_B : ((OrderDual.ofDual b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBn
    have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hB hBn
    have hτ_ge_1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    rw [hmax, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hratio_ge_1 : (1 : ℝ) ≤ (n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ) := by
      rw [one_le_div hBpos]
      exact hn_ge_B
    have hnτ_ge_1 : (1 : ℝ) ≤ (n : ℝ) * (τ : ℝ) := by nlinarith
    have hprod_le : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (τ : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ) := by
      have : (n : ℝ) ^ 2 * (τ : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ) =
          ((n : ℝ) * (τ : ℝ)) * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ)) := by ring
      rw [this]
      nlinarith
    have hstep1 :
        ((n / OrderDual.ofDual b : ℕ) : ℝ) + 2 ≤
          3 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ)) := by
      simpa using nat_div_add_const_le_real' (c := 2) hB hBn
    push_cast
    have hstep2 : (2 : ℝ) + 4 * (n : ℝ) * (τ : ℝ) ≤ 6 * ((n : ℝ) * (τ : ℝ)) := by nlinarith
    have hstep3 :
        (2 + 4 * (n : ℝ) * (τ : ℝ)) * (((n / OrderDual.ofDual b : ℕ) : ℝ) + 2) ≤
          (6 * ((n : ℝ) * (τ : ℝ))) * (3 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ))) :=
      mul_le_mul hstep2 hstep1 (by positivity) (by positivity)
    have hident :
        (6 * ((n : ℝ) * (τ : ℝ))) * (3 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ))) =
          18 * ((n : ℝ) ^ 2 * (τ : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ)) := by ring
    linarith
  · intro inp
    dsimp only
    rw [OrderDual.ofDual_toDual, max_eq_right inp.hB]
    exact time_addContactDisk_le inp.hB inp.state inp.u inp.v inp.t

/-- Input bundle for uniform-in-`B` asymptotic disk-page cost of `is_connected`, quantifying the
page size `B ≥ 1` inside the input rather than as an external parameter. -/
structure IsConnectedUniformInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Lifetime `τ`. -/
  τ : ℕ
  /-- Constant latency `δ`. -/
  δ : ℕ
  /-- Disk page size `B ≥ 1`. -/
  B : ℕ
  /-- Positivity guard on disk page size. -/
  hB : 1 ≤ B
  /-- Current disk-based TTC state. -/
  state : DiskTTC n τ δ
  /-- Start of query interval. -/
  t₁ : ℕ
  /-- End of query interval. -/
  t₂ : ℕ

/-- Uniform-in-`B` asymptotic $O(n^2 / B)$ page-access bound for `is_connected` (Section 4.2,
`main.tex:515`), quantifying `1 ≤ B ≤ n` inside `Cslib.CostIsBigO`. -/
theorem isConnectedDisk_costIsBigO_uniform :
    CostIsBigO
      (Filter.principal { p : ℕ × ℕᵒᵈ |
        1 ≤ OrderDual.ofDual p.2 ∧ OrderDual.ofDual p.2 ≤ p.1 })
      (fun p : ℕ × ℕᵒᵈ ↦ (p.1 : ℝ) ^ 2 / ((OrderDual.ofDual p.2 : ℕ) : ℝ))
      (fun inp : IsConnectedUniformInput ↦ (inp.n, OrderDual.toDual inp.B))
      (fun inp : IsConnectedUniformInput ↦
        (isConnectedDisk inp.B inp.state inp.t₁ inp.t₂).time) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕᵒᵈ ↦ p.1 * (p.1 / max 1 (OrderDual.ofDual p.2) + 2)) ?_ ?_ ?_
  · rintro ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ ⟨hn, hb⟩
    dsimp only at hn hb ⊢
    exact Nat.mul_le_mul hn (Nat.add_le_add_right (nat_div_max_le hn hb) 2)
  · refine IsBigO.of_bound 3 ?_
    rw [Filter.eventually_principal]
    rintro ⟨n, b⟩ ⟨hB, hBn⟩
    dsimp only at hB hBn ⊢
    have hB0 : (0 : ℝ) ≤ ((OrderDual.ofDual b : ℕ) : ℝ) := by positivity
    rw [max_eq_right hB, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 :
        ((n / OrderDual.ofDual b : ℕ) : ℝ) + 2 ≤
          3 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ)) := by
      simpa using nat_div_add_const_le_real' (c := 2) hB hBn
    push_cast
    have h2 :
        (n : ℝ) * (((n / OrderDual.ofDual b : ℕ) : ℝ) + 2) ≤
          (n : ℝ) * (3 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (n : ℝ) * (3 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ))) =
      3 * ((n : ℝ) ^ 2 / ((OrderDual.ofDual b : ℕ) : ℝ)) by ring]
  · intro inp
    dsimp only
    rw [OrderDual.ofDual_toDual, max_eq_right inp.hB]
    exact time_isConnectedDisk_le inp.hB inp.state inp.t₁ inp.t₂

/-- Input bundle for uniform-in-`B` asymptotic disk-page cost of Algorithm 2, quantifying the
page size `B ≥ 1` inside the input rather than as an external parameter. -/
structure ReconstructJourneyUniformInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Lifetime `τ`. -/
  τ : ℕ
  /-- Constant latency `δ`. -/
  δ : ℕ
  /-- Disk page size `B ≥ 1`. -/
  B : ℕ
  /-- Positivity guard on disk page size. -/
  hB : 1 ≤ B
  /-- Current disk-based TTC state. -/
  state : DiskTTC n τ δ
  /-- Source vertex. -/
  u : Fin n
  /-- Destination vertex. -/
  v : Fin n
  /-- Start of query interval. -/
  t₁ : ℕ
  /-- End of query interval. -/
  t₂ : ℕ

/-- **Theorem 3 (uniform in `B`, `main.tex:555-566`)**: Algorithm 2 (`reconstruct_journey`)
sequentially accesses $O(n / B)$ pages on disk uniformly over all `1 ≤ B ≤ n`, with `B`
quantified inside the `Cslib.CostIsBigO` input bundle. -/
theorem reconstructJourneyDisk_costIsBigO_uniform :
    CostIsBigO
      (Filter.principal { p : ℕ × ℕᵒᵈ |
        1 ≤ OrderDual.ofDual p.2 ∧ OrderDual.ofDual p.2 ≤ p.1 })
      (fun p : ℕ × ℕᵒᵈ ↦ (p.1 : ℝ) / ((OrderDual.ofDual p.2 : ℕ) : ℝ))
      (fun inp : ReconstructJourneyUniformInput ↦ (inp.n, OrderDual.toDual inp.B))
      (fun inp : ReconstructJourneyUniformInput ↦
        (reconstructJourneyDisk inp.B inp.state inp.u inp.v inp.t₁ inp.t₂).time) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕᵒᵈ ↦ p.1 / max 1 (OrderDual.ofDual p.2) + 3) ?_ ?_ ?_
  · rintro ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ ⟨hn, hb⟩
    dsimp only at hn hb ⊢
    exact Nat.add_le_add_right (nat_div_max_le hn hb) 3
  · refine IsBigO.of_bound 4 ?_
    rw [Filter.eventually_principal]
    rintro ⟨n, b⟩ ⟨hB, hBn⟩
    dsimp only at hB hBn ⊢
    have hB0 : (0 : ℝ) ≤ ((OrderDual.ofDual b : ℕ) : ℝ) := by positivity
    rw [max_eq_right hB, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h2 :
        ((n / OrderDual.ofDual b : ℕ) : ℝ) + 3 ≤
          4 * ((n : ℝ) / ((OrderDual.ofDual b : ℕ) : ℝ)) := by
      simpa using nat_div_add_const_le_real' (c := 3) hB hBn
    push_cast
    linarith
  · intro inp
    dsimp only
    rw [OrderDual.ofDual_toDual, max_eq_right inp.hB]
    exact time_reconstructJourneyDisk_le inp.hB inp.state inp.u inp.v inp.t₁ inp.t₂

end Papers.arxiv_2306_13937
