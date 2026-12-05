/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02178.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Linear-Exponential Sum Labellings of Four-Cycle Collections (`arXiv:2301.02178`)

This module formalizes Section 4.1.1 of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of
Maximum Degree Two* (`arXiv:2301.02178`), analyzing the `3`-isolate arithmetic-progression-per-
cycle ("linear-exponential") labelling family for disjoint unions of `4`-cycles:

- **Indexed `4`-cycle carrier and recurrence (`kC4Graph`, `kC4GraphIso`, `linExpDiff`,
  `linExpStart`, `linExpC4Label`)**: models `k` disjoint copies of `cycleGraph 4` on
  `Fin k × Fin 4`, establishes its graph isomorphism with `cycleListGraph (List.replicate k 4)`,
  and defines the linear-exponential scheme with step `d_i = d₀ * 2^i` and starting label
  `a_{i+1} = 2 * a_i + d_i = a₀ * 2^(i+1) + (i + 1) * d₀ * 2^i`.
- **Counterexamples for the seed `(2, 3)` and the `O(2^(n/4))` bound
  (`not_isSumLabeling_linExpC4Label_two_three`, `labelingRange_linExpC4Label_two_three`,
  `not_bigO_two_pow_linExpC4Label_two_three`)**: proves that `(a₀, d₀) = (2, 3)` works for `k = 1`
  (`isSumLabeling_linExpC4Label_two_three_one`) but fails to be a sum labelling for every `k ≥ 2`
  due to the cross-cycle collision `5 + 20 = 25`, and has exact range `(3k + 16) * 2^(k - 1) - 2`,
  which grows as `Θ(n * 2^(n/4))` rather than `O(2^(n/4))`.
- **Sharp repaired linear-exponential theorem, Lemma 2, and repaired Lemma 3
  (`isSumLabeling_linExpC4Label`, `sumNumber_cycleListGraph_four_le_three`,
  `exists_three_isolate_linExp_cycleListGraph_four`)**: proves that every seed `(a₀, d₀)` with
  `3 ∣ d₀`, `0 < d₀`, `a₀ % 3 ≠ 0`, and `7 * d₀ < 3 * a₀` yields a valid `3`-isolate sum labelling
  for all `k : ℕ`, and instantiates the minimal `a₀ ≡ 2 (mod 3)` seed `(8, 3)` to establish
  `σ(k C₄) ≤ 3` and exact range `(3k + 28) * 2^(k - 1) - 8 ∈ Θ(n * 2^(n/4))`.

## Main declarations

- `Papers.arxiv_2301_02178.kC4Graph`, `Papers.arxiv_2301_02178.kC4GraphIso`.
- `Papers.arxiv_2301_02178.linExpDiff`, `Papers.arxiv_2301_02178.linExpStart`,
  `Papers.arxiv_2301_02178.linExpStart_eq`, `Papers.arxiv_2301_02178.linExpC4Label`.
- `Papers.arxiv_2301_02178.not_isSumLabeling_linExpC4Label_two_three`,
  `Papers.arxiv_2301_02178.labelingRange_linExpC4Label_two_three`,
  `Papers.arxiv_2301_02178.not_bigO_two_pow_linExpC4Label_two_three`.
- `Papers.arxiv_2301_02178.isSumLabeling_linExpC4Label`,
  `Papers.arxiv_2301_02178.isSumLabeling_linExpC4Label_eight_three`,
  `Papers.arxiv_2301_02178.labelingRange_linExpC4Label_eight_three`,
  `Papers.arxiv_2301_02178.labelingRange_linExpC4Label_eight_three_theta`.
- `Papers.arxiv_2301_02178.sumNumber_cycleListGraph_four_le_three`,
  `Papers.arxiv_2301_02178.exists_three_isolate_linExp_cycleListGraph_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
- Section 4.1.1 recurrence construction (lines 610–626): `kC4Graph`, `kC4GraphIso`, `linExpDiff`,
  `linExpStart`, `linExpStart_eq`, `linExpC4Label`, `isSumLabeling_linExpC4Label`.
-  (Lemma 2, line 628):
  `sumNumber_cycleListGraph_four_le_three`.
-  (Lemma 3, line 634):
  `not_isSumLabeling_linExpC4Label_two_three`, `labelingRange_linExpC4Label_two_three`,
  `not_bigO_two_pow_linExpC4Label_two_three`, `isSumLabeling_linExpC4Label_eight_three`,
  `labelingRange_linExpC4Label_eight_three`, `labelingRange_linExpC4Label_eight_three_theta`,
  `exists_three_isolate_linExp_cycleListGraph_four`.

## Formalization Notes

In Section 4.1.1 (, lines 612–637 of `arXiv:2301.02178`),
seeding `a_{i+1} = 2 a_i + d_i` at `(a₀, d₀) = (2, 3)` produces a cross-cycle sum collision
`5 + 20 = 25` for every `k ≥ 2` (`not_isSumLabeling_linExpC4Label_two_three`), and the closed form
`a_i = a₀ * 2^i + i * d₀ * 2^(i - 1)` has range `(3k + 16) * 2^(k - 1) - 2 ∈ Θ(n * 2^(n/4))` rather
than `O(2^(n/4))` (`not_bigO_two_pow_linExpC4Label_two_three`). Requiring `7 * d₀ < 3 * a₀`
alongside `3 ∣ d₀`, `0 < d₀`, and `a₀ % 3 ≠ 0` eliminates all cross-cycle collisions
(`isSumLabeling_linExpC4Label`), with `(a₀, d₀) = (8, 3)` giving exact range
`(3k + 28) * 2^(k - 1) - 8 ∈ Θ(n * 2^(n/4))` (`exists_three_isolate_linExp_cycleListGraph_four`).
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Indexed `kC₄` Carrier and Linear-Exponential Recurrence -/

section CarrierAndScheme

/-- Indexed disjoint union of `k` copies of `cycleGraph 4` on vertex set `Fin k × Fin 4`. -/
@[expose]
def kC4Graph (k : ℕ) : SimpleGraph (Fin k × Fin 4) where
  Adj p q := p.1 = q.1 ∧ (cycleGraph 4).Adj p.2 q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := (cycleGraph 4).loopless.irrefl _ h.2

@[simp, grind =]
theorem kC4Graph_adj {k : ℕ} {p q : Fin k × Fin 4} :
    (kC4Graph k).Adj p q ↔ p.1 = q.1 ∧ (cycleGraph 4).Adj p.2 q.2 := Iff.rfl

/-- Decidable adjacency instance on `kC4Graph k`. -/
instance instDecidableRelKC4GraphAdj (k : ℕ) : DecidableRel (kC4Graph k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Canonical graph isomorphism between `kC4Graph k` and `cycleListGraph (List.replicate k 4)`. -/
@[expose]
def kC4GraphIso : (k : ℕ) → kC4Graph k ≃g cycleListGraph (List.replicate k 4)
  | 0 =>
    { toEquiv := Equiv.equivOfIsEmpty (Fin 0 × Fin 4) Empty
      map_rel_iff' := fun {p} ↦ p.1.elim0 }
  | k + 1 =>
    let eStep : kC4Graph (k + 1) ≃g (cycleGraph 4 ⊕g kC4Graph k) :=
      { toEquiv :=
          { toFun := fun ⟨i, u⟩ ↦ Fin.cases (.inl u) (fun j ↦ .inr (j, u)) i
            invFun := Sum.elim (fun u ↦ (0, u)) (fun ⟨j, u⟩ ↦ (j.succ, u))
            left_inv := fun ⟨i, u⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) i
            right_inv := by rintro (u | ⟨j, u⟩) <;> rfl }
        map_rel_iff' := fun {p q} ↦ by
          rcases p with ⟨i, u⟩
          rcases q with ⟨j, v⟩
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [sum_adj]
          · simp [sum_adj, (Fin.succ_ne_zero j').symm]
          · simp [sum_adj, Fin.succ_ne_zero]
          · simp [sum_adj, Fin.succ_inj] }
    let eCons : (cycleGraph 4 ⊕g cycleListGraph (List.replicate k 4)) ≃g
        cycleListGraph (List.replicate (k + 1) 4) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ (cycleListGraph_cons_adj a b).symm }
    (eStep.trans (Iso.sumCongr Iso.refl (kC4GraphIso k))).trans eCons

/-- Step difference `d_i = d₀ * 2^i` of the linear-exponential `C₄` scheme on cycle `i`. -/
@[expose]
def linExpDiff (d₀ i : ℕ) : ℕ := d₀ * 2 ^ i

/-- Definitional equation for `linExpDiff`. -/
theorem linExpDiff_def (d₀ i : ℕ) : linExpDiff d₀ i = d₀ * 2 ^ i := rfl

@[simp]
theorem linExpDiff_zero (d₀ : ℕ) : linExpDiff d₀ 0 = d₀ := by simp [linExpDiff_def]

@[simp]
theorem linExpDiff_succ (d₀ i : ℕ) : linExpDiff d₀ (i + 1) = 2 * linExpDiff d₀ i := by
  simp [linExpDiff_def, Nat.pow_succ]
  ring

/-- Starting label `a_i` of the `i`-th `4`-cycle in the linear-exponential scheme:
`a₀` at `i = 0` and `a_{i+1} = 2 * a_i + d_i` (the minimal edge sum of cycle `i`). -/
@[expose]
def linExpStart (a₀ d₀ : ℕ) : ℕ → ℕ
  | 0 => a₀
  | i + 1 => 2 * linExpStart a₀ d₀ i + linExpDiff d₀ i

@[simp]
theorem linExpStart_zero (a₀ d₀ : ℕ) : linExpStart a₀ d₀ 0 = a₀ := rfl

@[simp]
theorem linExpStart_succ (a₀ d₀ i : ℕ) :
    linExpStart a₀ d₀ (i + 1) = 2 * linExpStart a₀ d₀ i + linExpDiff d₀ i := rfl

/-- Exact closed form `linExpStart a₀ d₀ i = a₀ * 2^i + i * d₀ * 2^(i - 1)` for all `i : ℕ`. -/
theorem linExpStart_eq (a₀ d₀ : ℕ) :
    ∀ i : ℕ, linExpStart a₀ d₀ i = a₀ * 2 ^ i + i * d₀ * 2 ^ (i - 1)
  | 0 => by simp
  | 1 => by
    simp [linExpDiff_def]
    ring
  | i + 2 => by
    rw [linExpStart_succ, linExpStart_eq a₀ d₀ (i + 1)]
    simp only [linExpDiff_def, show i + 1 - 1 = i from rfl, show i + 2 - 1 = i + 1 from rfl,
      Nat.pow_succ]
    ring

/-- The `3`-isolate linear-exponential vertex labelling of `kC4Graph k ⊕g ⊥₃` seeded at `(a₀, d₀)`:
cycle `i` receives `(a_i, a_i + d_i, a_i + 2 d_i, a_i + 3 d_i)` and the three isolates receive
`(a_k, a_k + d_k, a_k + 2 d_k)`. -/
@[expose]
def linExpC4Label (a₀ d₀ k : ℕ) : (Fin k × Fin 4) ⊕ Fin 3 → ℕ
  | .inl (i, u) => linExpStart a₀ d₀ i.val + u.val * linExpDiff d₀ i.val
  | .inr r => linExpStart a₀ d₀ k + r.val * linExpDiff d₀ k

@[simp]
theorem linExpC4Label_inl (a₀ d₀ k : ℕ) (i : Fin k) (u : Fin 4) :
    linExpC4Label a₀ d₀ k (.inl (i, u)) =
      linExpStart a₀ d₀ i.val + u.val * linExpDiff d₀ i.val := rfl

@[simp]
theorem linExpC4Label_inr (a₀ d₀ k : ℕ) (r : Fin 3) :
    linExpC4Label a₀ d₀ k (.inr r) =
      linExpStart a₀ d₀ k + r.val * linExpDiff d₀ k := rfl

end CarrierAndScheme

/-! ### 2. Counterexamples for Seed `(2, 3)` and `O(2^(n/4))` Range Growth -/

section DiscrepancyOne

private lemma fin4_cases_c4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ u : Fin 4, P u
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, hn⟩ => absurd hn (by omega)

/-- For a single `4`-cycle (`k = 1`), the seed `(a₀, d₀) = (2, 3)` assigns `(2, 5, 8, 11)` to the
cycle and `(7, 13, 19)` to the three isolates, yielding a valid sum labelling of
`kC4Graph 1 ⊕g ⊥₃`. -/
theorem isSumLabeling_linExpC4Label_two_three_one :
    IsSumLabeling (kC4Graph 1 ⊕g (⊥ : SimpleGraph (Fin 3))) (linExpC4Label 2 3 1) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i, u⟩ | r)
    · fin_cases i; induction u using fin4_cases_c4 <;> decide
    · fin_cases r <;> decide
  · rintro (⟨i₁, u₁⟩ | r₁) (⟨i₂, u₂⟩ | r₂) heq
    · fin_cases i₁; fin_cases i₂
      induction u₁ using fin4_cases_c4 <;> induction u₂ using fin4_cases_c4 <;>
        first | rfl | exact absurd heq (by decide)
    · fin_cases i₁
      induction u₁ using fin4_cases_c4 <;> fin_cases r₂ <;> exact absurd heq (by decide)
    · fin_cases i₂
      fin_cases r₁ <;> induction u₂ using fin4_cases_c4 <;> exact absurd heq (by decide)
    · fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | exact absurd heq (by decide)
  · rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ huv
    fin_cases i₁; fin_cases i₂
    have hne : u₁ ≠ u₂ := fun h ↦ huv (congrArg (Prod.mk 0) h)
    constructor
    · rintro ⟨_, hadj⟩
      change (cycleGraph 4).Adj u₁ u₂ at hadj
      induction u₁ using fin4_cases_c4 <;> induction u₂ using fin4_cases_c4
      all_goals first | exact absurd hadj (by decide) | exact ⟨.inr 0, by decide⟩ |
        exact ⟨.inr 1, by decide⟩ | exact ⟨.inr 2, by decide⟩
    · rintro ⟨⟨j, w⟩ | r, hw⟩
      · fin_cases j
        induction u₁ using fin4_cases_c4 <;> induction u₂ using fin4_cases_c4 <;>
          induction w using fin4_cases_c4 <;>
          first | exact absurd rfl hne | exact absurd hw (by decide)
      · induction u₁ using fin4_cases_c4 <;> induction u₂ using fin4_cases_c4 <;>
          fin_cases r <;>
          first | exact absurd rfl hne | exact absurd hw (by decide) | exact ⟨rfl, by decide⟩
  · rintro ⟨i, u⟩ r z hz
    fin_cases i
    induction u using fin4_cases_c4 <;> fin_cases r <;> rcases z with ⟨j, w⟩ | s
    all_goals
      try fin_cases j
      first | (induction w using fin4_cases_c4 <;> exact absurd hz (by decide)) |
        (fin_cases s <;> exact absurd hz (by decide))
  · rintro r₁ r₂ hr z hz
    fin_cases r₁ <;> fin_cases r₂ <;> rcases z with ⟨j, w⟩ | s
    all_goals
      try fin_cases j
      first | exact absurd rfl hr |
        (induction w using fin4_cases_c4 <;> exact absurd hz (by decide)) |
        (fin_cases s <;> exact absurd hz (by decide))

/-- For every `k ≥ 2`, `linExpC4Label 2 3 k` is not a valid sum labelling of `kC4Graph k ⊕g ⊥₃`:
label `5` (vertex `1` of cycle `0`) and label `20` (isolate `0` when `k = 2`, or vertex `0` of
cycle `2` when `k ≥ 3`) are non-adjacent yet sum to `25` (vertex `3` of cycle `1`). -/
theorem not_isSumLabeling_linExpC4Label_two_three {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSumLabeling (kC4Graph k ⊕g (⊥ : SimpleGraph (Fin 3))) (linExpC4Label 2 3 k) := by
  intro hf
  let u : (Fin k × Fin 4) ⊕ Fin 3 := .inl (⟨0, by omega⟩, 1)
  let w : (Fin k × Fin 4) ⊕ Fin 3 := .inl (⟨1, by omega⟩, 3)
  have hu : linExpC4Label 2 3 k u = 5 := by simp [u]
  have hw : linExpC4Label 2 3 k w = 25 := by simp [w]
  by_cases hk2 : k = 2
  · subst hk2
    let v : (Fin 2 × Fin 4) ⊕ Fin 3 := .inr 0
    have hv : linExpC4Label 2 3 2 v = 20 := by simp [v]
    have hadj := hf.adj_of_add_eq (u := u) (v := v) (w := w) (by simp [u, v]) (by omega)
    simp [u, v, sum_adj] at hadj
  · let v : (Fin k × Fin 4) ⊕ Fin 3 := .inl (⟨2, by omega⟩, 0)
    have hv : linExpC4Label 2 3 k v = 20 := by
      simp [v, linExpStart_eq, linExpDiff_def]
    have huv : u ≠ v := by
      intro heq
      have hidx : (0 : ℕ) = 2 := congrArg (fun p ↦ p.1.val) (Sum.inl.inj heq)
      omega
    have hadj := hf.adj_of_add_eq (u := u) (v := v) (w := w) huv (by omega)
    simp [u, v, sum_adj, Fin.ext_iff] at hadj

private lemma linExpStart_mono (a₀ d₀ : ℕ) :
    ∀ {i j : ℕ}, i ≤ j → linExpStart a₀ d₀ i ≤ linExpStart a₀ d₀ j := by
  have hstep : ∀ m : ℕ, linExpStart a₀ d₀ m ≤ linExpStart a₀ d₀ (m + 1) := fun m ↦ by
    rw [linExpStart_succ]
    omega
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

/-- Exact range `(3k + 16) * 2^(k - 1) - 2` of `linExpC4Label 2 3 k` for all `k ≥ 1`. -/
theorem labelingRange_linExpC4Label_two_three {k : ℕ} (hk : 1 ≤ k) :
    labelingRange (linExpC4Label 2 3 k) = (3 * k + 16) * 2 ^ (k - 1) - 2 := by
  have : Nonempty ((Fin k × Fin 4) ⊕ Fin 3) := ⟨.inr 0⟩
  have hrange : labelingRange (linExpC4Label 2 3 k) =
      linExpC4Label 2 3 k (.inr 2) - linExpC4Label 2 3 k (.inl (⟨0, hk⟩, 0)) := by
    refine labelingRange_eq_sub (fun x ↦ ?_) (fun x ↦ ?_)
    · simp only [linExpC4Label_inl, linExpStart_zero, Fin.val_zero, zero_mul, add_zero]
      rcases x with ⟨i, u⟩ | r
      · have hle := linExpStart_mono 2 3 (Nat.zero_le i.val)
        simp only [linExpStart_zero] at hle
        simp only [linExpC4Label_inl]
        omega
      · have hle := linExpStart_mono 2 3 (Nat.zero_le k)
        simp only [linExpStart_zero] at hle
        simp only [linExpC4Label_inr]
        omega
    · simp only [linExpC4Label_inr, Fin.val_two]
      rcases x with ⟨i, u⟩ | r
      · simp only [linExpC4Label_inl]
        have hstep : linExpStart 2 3 i.val + u.val * linExpDiff 3 i.val ≤
            linExpStart 2 3 (i.val + 1) + 2 * linExpDiff 3 k := by
          have hu : u.val ≤ 3 := Nat.le_of_lt_succ u.isLt
          have hpow : 2 ^ i.val ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le
          have hd_le : linExpDiff 3 i.val ≤ linExpDiff 3 k := Nat.mul_le_mul_left 3 hpow
          have ha_pos : 2 ≤ linExpStart 2 3 i.val := by
            have := linExpStart_mono 2 3 (Nat.zero_le i.val)
            simp only [linExpStart_zero] at this
            exact this
          rw [linExpStart_succ]
          have hu_mul : u.val * linExpDiff 3 i.val ≤ 3 * linExpDiff 3 i.val :=
            Nat.mul_le_mul_right _ hu
          omega
        have hmon := linExpStart_mono 2 3 (show i.val + 1 ≤ k from i.isLt)
        omega
      · simp only [linExpC4Label_inr]
        have hr : r.val ≤ 2 := Nat.le_of_lt_succ r.isLt
        have hmul : r.val * linExpDiff 3 k ≤ 2 * linExpDiff 3 k := Nat.mul_le_mul_right _ hr
        omega
  rw [hrange]
  simp only [linExpC4Label_inr, Fin.val_two, linExpC4Label_inl, linExpStart_zero, Fin.val_zero,
    zero_mul, add_zero]
  rw [linExpStart_eq, linExpDiff_def]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  have hring : 2 * (2 ^ m * 2) + (m + 1) * 3 * 2 ^ m + 2 * (3 * (2 ^ m * 2)) =
      (3 * (m + 1) + 16) * 2 ^ m := by ring
  rw [hring]

/-- For every constant `C : ℕ`, there exists `k ≥ 1` such that
`C * 2^k < labelingRange (linExpC4Label 2 3 k)`, refuting an `O(2^(n/4))` bound for `n = 4k`. -/
theorem not_bigO_two_pow_linExpC4Label_two_three (C : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ C * 2 ^ k < labelingRange (linExpC4Label 2 3 k) := by
  refine ⟨2 * C + 1, by omega, ?_⟩
  rw [labelingRange_linExpC4Label_two_three (by omega)]
  have hpow : 1 ≤ 2 ^ (2 * C) := Nat.one_le_two_pow
  have h1 : C * 2 ^ (2 * C + 1) = 2 * C * 2 ^ (2 * C) := by
    rw [Nat.pow_succ]
    ring
  rw [show 2 * C + 1 - 1 = 2 * C from by omega, h1]
  have hmul : (2 * C + 3) * 2 ^ (2 * C) ≤ (3 * (2 * C + 1) + 16) * 2 ^ (2 * C) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * C + 3) * 2 ^ (2 * C) = 2 * C * 2 ^ (2 * C) + 3 * 2 ^ (2 * C) := by ring
  omega

end DiscrepancyOne

/-! ### 3. Repaired Linear-Exponential Sum Labelling and `σ(kC₄) ≤ 3` -/

section RepairedLinearExp

private lemma linExp_seven_diff_lt_three_start {a₀ d₀ : ℕ} (h7 : 7 * d₀ < 3 * a₀) :
    ∀ i : ℕ, 7 * linExpDiff d₀ i < 3 * linExpStart a₀ d₀ i
  | 0 => by
    simp only [linExpDiff_zero, linExpStart_zero]
    exact h7
  | i + 1 => by
    have ih := linExp_seven_diff_lt_three_start h7 i
    rw [linExpDiff_succ, linExpStart_succ]
    omega

private lemma linExp_block_strict_sep {a₀ d₀ : ℕ} (hd : 0 < d₀) (h7 : 7 * d₀ < 3 * a₀) (i : ℕ) :
    linExpStart a₀ d₀ i + 3 * linExpDiff d₀ i < linExpStart a₀ d₀ (i + 1) := by
  have hi := linExp_seven_diff_lt_three_start h7 i
  have hpos : 0 < linExpDiff d₀ i := by
    rw [linExpDiff_def]
    exact Nat.mul_pos hd (Nat.two_pow_pos i)
  rw [linExpStart_succ]
  omega

private lemma linExpStart_le_of_le {a₀ d₀ : ℕ} (hd : 0 < d₀) (h7 : 7 * d₀ < 3 * a₀)
    {i j : ℕ} (hij : i ≤ j) :
    linExpStart a₀ d₀ i ≤ linExpStart a₀ d₀ j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans
      (Nat.le_of_lt ((Nat.le_add_right _ _).trans_lt (linExp_block_strict_sep hd h7 _)))

private lemma linExpStart_mod_three {a₀ d₀ : ℕ} (hdiv : 3 ∣ d₀) (hmod0 : a₀ % 3 ≠ 0) :
    ∀ i : ℕ, linExpStart a₀ d₀ i % 3 = if i % 2 = 0 then a₀ % 3 else 3 - a₀ % 3
  | 0 => by simp
  | i + 1 => by
    obtain ⟨m, rfl⟩ := hdiv
    have hd_mod : linExpDiff (3 * m) i % 3 = 0 := by
      simp [linExpDiff_def, Nat.mul_assoc]
    have ih := linExpStart_mod_three (d₀ := 3 * m) ⟨m, rfl⟩ hmod0 i
    have ha_cases : a₀ % 3 = 1 ∨ a₀ % 3 = 2 := by omega
    rw [linExpStart_succ, Nat.add_mod, hd_mod, add_zero, Nat.mod_mod, Nat.mul_mod, ih]
    by_cases he : i % 2 = 0
    · have ho : (i + 1) % 2 ≠ 0 := by omega
      simp only [he, ↓reduceIte, ho]
      rcases ha_cases with h1 | h2
      · simp [h1]
      · simp [h2]
    · have ho : (i + 1) % 2 = 0 := by omega
      simp only [he, ↓reduceIte, ho]
      rcases ha_cases with h1 | h2
      · simp [h1]
      · simp [h2]

/-- For every seed `(a₀, d₀)` satisfying `3 ∣ d₀`, `0 < d₀`, `a₀ % 3 ≠ 0`, and `7 * d₀ < 3 * a₀`,
and every `k : ℕ`, `linExpC4Label a₀ d₀ k` is a valid `3`-isolate sum labelling of
`kC4Graph k ⊕g ⊥₃`. -/
theorem isSumLabeling_linExpC4Label {a₀ d₀ : ℕ} (hdiv : 3 ∣ d₀) (hd : 0 < d₀)
    (hmod : a₀ % 3 ≠ 0) (h7 : 7 * d₀ < 3 * a₀) (k : ℕ) :
    IsSumLabeling (kC4Graph k ⊕g (⊥ : SimpleGraph (Fin 3))) (linExpC4Label a₀ d₀ k) := by
  let lvl : (Fin k × Fin 4) ⊕ Fin 3 → ℕ
    | .inl (i, _) => i.val
    | .inr _ => k
  let off : (Fin k × Fin 4) ⊕ Fin 3 → ℕ
    | .inl (_, u) => u.val
    | .inr r => r.val
  have hf_eq : ∀ x, linExpC4Label a₀ d₀ k x =
      linExpStart a₀ d₀ (lvl x) + off x * linExpDiff d₀ (lvl x) := by
    rintro (⟨i, u⟩ | r) <;> rfl
  have hoff_le : ∀ x, off x ≤ 3 := by
    rintro (⟨_, u⟩ | r)
    · exact Nat.le_of_lt_succ u.isLt
    · exact (Nat.le_of_lt_succ r.isLt).trans (by decide)
  have hlvl_le : ∀ x, lvl x ≤ k := by
    rintro (⟨i, _⟩ | _)
    · exact i.isLt.le
    · exact le_rfl
  have hpos_d : ∀ i, 0 < linExpDiff d₀ i := fun i ↦ by
    rw [linExpDiff_def]
    exact Nat.mul_pos hd (Nat.two_pow_pos i)
  have hpos_a : ∀ i, 0 < linExpStart a₀ d₀ i := fun i ↦ by
    have := linExp_seven_diff_lt_three_start h7 i
    omega
  have hlt_lvl : ∀ {x y}, lvl x < lvl y →
      linExpC4Label a₀ d₀ k x < linExpC4Label a₀ d₀ k y := fun {x y} hlt ↦ by
    rw [hf_eq x, hf_eq y]
    have h1 : off x * linExpDiff d₀ (lvl x) ≤ 3 * linExpDiff d₀ (lvl x) :=
      Nat.mul_le_mul_right _ (hoff_le x)
    have h2 := linExp_block_strict_sep hd h7 (lvl x)
    have h3 := linExpStart_le_of_le hd h7 (show lvl x + 1 ≤ lvl y from hlt)
    omega
  have hf_mod3 : ∀ x, linExpC4Label a₀ d₀ k x % 3 =
      (if lvl x % 2 = 0 then a₀ % 3 else 3 - a₀ % 3) := fun x ↦ by
    rcases hdiv with ⟨m, hm⟩
    have hdm : linExpDiff d₀ (lvl x) % 3 = 0 := by
      rw [hm, linExpDiff_def]
      simp [Nat.mul_assoc]
    rw [hf_eq x, Nat.add_mod, Nat.mul_mod, hdm, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod,
      linExpStart_mod_three ⟨m, hm⟩ hmod]
  have hsum_analysis : ∀ {x y z}, x ≠ y → lvl x ≤ lvl y →
      linExpC4Label a₀ d₀ k x + linExpC4Label a₀ d₀ k y = linExpC4Label a₀ d₀ k z →
      lvl x = lvl y ∧ lvl z = lvl x + 1 ∧ off x + off y = 2 * off z + 1 := by
    intro x y z hxy hle hsum
    have hm_x := hf_mod3 x
    have hm_y := hf_mod3 y
    have hm_z := hf_mod3 z
    have ha_cases : a₀ % 3 = 1 ∨ a₀ % 3 = 2 := by omega
    have hpar_xy : lvl x % 2 = lvl y % 2 := by
      by_contra hne_p
      have h0 : (linExpC4Label a₀ d₀ k x + linExpC4Label a₀ d₀ k y) % 3 = 0 := by
        rw [Nat.add_mod, hm_x, hm_y]
        by_cases hx0 : lvl x % 2 = 0 <;> by_cases hy0 : lvl y % 2 = 0 <;>
          rcases ha_cases with h1 | h2 <;> simp_all
      rw [hsum, hm_z] at h0
      by_cases hz0 : lvl z % 2 = 0 <;> rcases ha_cases with h1 | h2 <;> simp_all
    have hpar_yz : lvl z % 2 ≠ lvl y % 2 := by
      intro heq_p
      have hadd := congrArg (· % 3) hsum
      rw [Nat.add_mod, hm_x, hm_y, hm_z, hpar_xy, heq_p] at hadd
      by_cases hy0 : lvl y % 2 = 0 <;> rcases ha_cases with h1 | h2 <;> simp_all
    have hz_gt_y : lvl y < lvl z := by
      by_contra hnot
      have hzy : lvl z ≤ lvl y := Nat.le_of_not_lt hnot
      have hlt_zy : lvl z < lvl y := lt_of_le_of_ne hzy (fun h ↦ hpar_yz (by rw [h]))
      have hlt_val := hlt_lvl hlt_zy
      have hx_pos : 0 < linExpC4Label a₀ d₀ k x := by rw [hf_eq x]; have := hpos_a (lvl x); omega
      omega
    rcases lt_or_eq_of_le hle with hlt_xy | heq_xy
    · exfalso
      have hgap : lvl x + 2 ≤ lvl y := by omega
      obtain ⟨r, hr⟩ : ∃ r, lvl y = r + 2 := ⟨lvl y - 2, by omega⟩
      have hx_ub : linExpC4Label a₀ d₀ k x ≤ linExpStart a₀ d₀ r + 3 * linExpDiff d₀ r := by
        rcases lt_or_eq_of_le (by omega : lvl x ≤ r) with hxr | hxr
        · have hstep := linExpStart_le_of_le hd h7 (show lvl x + 1 ≤ r from hxr)
          have hx_le : off x * linExpDiff d₀ (lvl x) ≤ 3 * linExpDiff d₀ (lvl x) :=
            Nat.mul_le_mul_right _ (hoff_le x)
          have hsep := linExp_block_strict_sep hd h7 (lvl x)
          rw [hf_eq x]
          omega
        · rw [hf_eq x, hxr]
          have hx_le : off x * linExpDiff d₀ r ≤ 3 * linExpDiff d₀ r :=
            Nat.mul_le_mul_right _ (hoff_le x)
          omega
      have hy_ub : linExpC4Label a₀ d₀ k y ≤
          linExpStart a₀ d₀ (r + 2) + 3 * linExpDiff d₀ (r + 2) := by
        rw [hf_eq y, ← hr]
        have hy_le : off y * linExpDiff d₀ (lvl y) ≤ 3 * linExpDiff d₀ (lvl y) :=
          Nat.mul_le_mul_right _ (hoff_le y)
        omega
      have hz_lb : linExpStart a₀ d₀ (r + 3) ≤ linExpC4Label a₀ d₀ k z := by
        have hstep := linExpStart_le_of_le hd h7 (by omega : r + 3 ≤ lvl z)
        rw [hf_eq z]
        omega
      have h7r := linExp_seven_diff_lt_three_start h7 r
      have ha1 : linExpStart a₀ d₀ (r + 1) = 2 * linExpStart a₀ d₀ r + linExpDiff d₀ r :=
        linExpStart_succ a₀ d₀ r
      have ha2 : linExpStart a₀ d₀ (r + 2) = 4 * linExpStart a₀ d₀ r + 4 * linExpDiff d₀ r := by
        rw [linExpStart_succ, ha1, linExpDiff_succ]; omega
      have ha3 : linExpStart a₀ d₀ (r + 3) = 8 * linExpStart a₀ d₀ r + 12 * linExpDiff d₀ r := by
        rw [linExpStart_succ, ha2, linExpDiff_succ, linExpDiff_succ]; omega
      have hd2 : linExpDiff d₀ (r + 2) = 4 * linExpDiff d₀ r := by
        rw [linExpDiff_succ, linExpDiff_succ]; omega
      omega
    · have hz_eq : lvl z = lvl x + 1 := by
        by_contra hne1
        have hz2 : lvl x + 2 ≤ lvl z := by omega
        have hz_lb : linExpStart a₀ d₀ (lvl x + 2) ≤ linExpC4Label a₀ d₀ k z := by
          have hstep := linExpStart_le_of_le hd h7 hz2
          rw [hf_eq z]; omega
        have ha2 : linExpStart a₀ d₀ (lvl x + 2) =
            4 * linExpStart a₀ d₀ (lvl x) + 4 * linExpDiff d₀ (lvl x) := by
          rw [linExpStart_succ, linExpStart_succ, linExpDiff_succ]; omega
        have h7x := linExp_seven_diff_lt_three_start h7 (lvl x)
        have hox := hoff_le x
        have hoy := hoff_le y
        have hux : off x * linExpDiff d₀ (lvl x) ≤ 3 * linExpDiff d₀ (lvl x) :=
          Nat.mul_le_mul_right _ hox
        have huy : off y * linExpDiff d₀ (lvl x) ≤ 3 * linExpDiff d₀ (lvl x) :=
          Nat.mul_le_mul_right _ hoy
        rw [hf_eq x, hf_eq y, ← heq_xy] at hsum
        omega
      refine ⟨heq_xy, hz_eq, ?_⟩
      rw [hf_eq x, hf_eq y, hf_eq z, ← heq_xy, hz_eq, linExpStart_succ, linExpDiff_succ] at hsum
      have hmul : (off x + off y) * linExpDiff d₀ (lvl x) =
          (2 * off z + 1) * linExpDiff d₀ (lvl x) := by
        have hlin : 2 * linExpStart a₀ d₀ (lvl x) + (off x + off y) * linExpDiff d₀ (lvl x) =
            2 * linExpStart a₀ d₀ (lvl x) + (2 * off z + 1) * linExpDiff d₀ (lvl x) := by
          calc 2 * linExpStart a₀ d₀ (lvl x) + (off x + off y) * linExpDiff d₀ (lvl x)
              = (linExpStart a₀ d₀ (lvl x) + off x * linExpDiff d₀ (lvl x)) +
                  (linExpStart a₀ d₀ (lvl x) + off y * linExpDiff d₀ (lvl x)) := by ring
            _ = 2 * linExpStart a₀ d₀ (lvl x) + linExpDiff d₀ (lvl x) +
                  off z * (2 * linExpDiff d₀ (lvl x)) := hsum
            _ = 2 * linExpStart a₀ d₀ (lvl x) + (2 * off z + 1) * linExpDiff d₀ (lvl x) := by ring
        omega
      exact Nat.eq_of_mul_eq_mul_right (hpos_d (lvl x)) hmul
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf_eq x]
    have := hpos_a (lvl x)
    omega
  · intro x y heq
    rcases Nat.lt_trichotomy (lvl x) (lvl y) with hlt | hlvl | hgt
    · exact absurd heq (hlt_lvl hlt).ne
    · rw [hf_eq x, hf_eq y, ← hlvl] at heq
      have hoff_eq : off x = off y :=
        Nat.eq_of_mul_eq_mul_right (hpos_d (lvl x)) (by omega)
      rcases x with ⟨i, u⟩ | r <;> rcases y with ⟨j, v⟩ | s
      · exact congrArg Sum.inl (Prod.ext (Fin.ext hlvl) (Fin.ext hoff_eq))
      · exact absurd i.isLt (by dsimp only [lvl] at hlvl; omega)
      · exact absurd j.isLt (by dsimp only [lvl] at hlvl; omega)
      · exact congrArg Sum.inr (Fin.ext hoff_eq)
    · exact absurd heq.symm (hlt_lvl hgt).ne
  · rintro ⟨i, u⟩ ⟨j, v⟩ huv
    constructor
    · rintro ⟨hij, hadj⟩
      subst hij
      have hw_exists : ∃ w : Fin 3, u.val + v.val = 2 * w.val + 1 := by
        change (cycleGraph 4).Adj u v at hadj
        revert hadj
        induction u using fin4_cases_c4 <;> induction v using fin4_cases_c4 <;> intro hadj
        · exact absurd rfl hadj.ne
        · exact ⟨0, rfl⟩
        · exfalso; revert hadj; decide
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact absurd rfl hadj.ne
        · exact ⟨1, rfl⟩
        · exfalso; revert hadj; decide
        · exfalso; revert hadj; decide
        · exact ⟨1, rfl⟩
        · exact absurd rfl hadj.ne
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exfalso; revert hadj; decide
        · exact ⟨2, rfl⟩
        · exact absurd rfl hadj.ne
      obtain ⟨w, hw⟩ := hw_exists
      by_cases hik : i.val + 1 = k
      · refine ⟨.inr w, ?_⟩
        simp only [linExpC4Label_inl, linExpC4Label_inr, ← hik, linExpStart_succ, linExpDiff_succ]
        calc linExpStart a₀ d₀ i.val + u.val * linExpDiff d₀ i.val +
              (linExpStart a₀ d₀ i.val + v.val * linExpDiff d₀ i.val)
            = 2 * linExpStart a₀ d₀ i.val + (u.val + v.val) * linExpDiff d₀ i.val := by ring
          _ = 2 * linExpStart a₀ d₀ i.val + (2 * w.val + 1) * linExpDiff d₀ i.val := by rw [hw]
          _ = 2 * linExpStart a₀ d₀ i.val + linExpDiff d₀ i.val +
                w.val * (2 * linExpDiff d₀ i.val) := by ring
      · refine ⟨.inl (⟨i.val + 1, by omega⟩, ⟨w.val, lt_trans w.isLt (by decide)⟩), ?_⟩
        simp only [linExpC4Label_inl, linExpStart_succ, linExpDiff_succ]
        calc linExpStart a₀ d₀ i.val + u.val * linExpDiff d₀ i.val +
              (linExpStart a₀ d₀ i.val + v.val * linExpDiff d₀ i.val)
            = 2 * linExpStart a₀ d₀ i.val + (u.val + v.val) * linExpDiff d₀ i.val := by ring
          _ = 2 * linExpStart a₀ d₀ i.val + (2 * w.val + 1) * linExpDiff d₀ i.val := by rw [hw]
          _ = 2 * linExpStart a₀ d₀ i.val + linExpDiff d₀ i.val +
                w.val * (2 * linExpDiff d₀ i.val) := by ring
    · rintro ⟨z, hz⟩
      have hne_inl : (Sum.inl (i, u) : (Fin k × Fin 4) ⊕ Fin 3) ≠ .inl (j, v) :=
        Sum.inl_injective.ne huv
      have ⟨hij_val, _, hodd⟩ :
          i.val = j.val ∧ lvl z = i.val + 1 ∧ u.val + v.val = 2 * off z + 1 := by
        rcases le_or_gt i.val j.val with hle | hgt
        · exact hsum_analysis hne_inl hle hz
        · have hz' : linExpC4Label a₀ d₀ k (.inl (j, v)) +
              linExpC4Label a₀ d₀ k (.inl (i, u)) = linExpC4Label a₀ d₀ k z := by omega
          obtain ⟨h1, h2, h3⟩ := hsum_analysis hne_inl.symm hgt.le hz'
          dsimp only [lvl, off] at h1 h2 h3
          exact ⟨h1.symm, by omega, by omega⟩
      have hij : i = j := Fin.ext hij_val
      subst hij
      have hne_uv : u ≠ v := fun h ↦ huv (congrArg (Prod.mk i) h)
      refine ⟨rfl, ?_⟩
      change (cycleGraph 4).Adj u v
      revert hodd hne_uv
      induction u using fin4_cases_c4 <;> induction v using fin4_cases_c4 <;>
        intro hodd hne_uv
      · exact absurd rfl hne_uv
      · decide
      · change 0 + 2 = 2 * off z + 1 at hodd; omega
      · decide
      · decide
      · exact absurd rfl hne_uv
      · decide
      · change 1 + 3 = 2 * off z + 1 at hodd; omega
      · change 2 + 0 = 2 * off z + 1 at hodd; omega
      · decide
      · exact absurd rfl hne_uv
      · decide
      · decide
      · change 3 + 1 = 2 * off z + 1 at hodd; omega
      · decide
      · exact absurd rfl hne_uv
  · rintro ⟨i, u⟩ r z hz
    have hne : (Sum.inl (i, u) : (Fin k × Fin 4) ⊕ Fin 3) ≠ .inr r := by simp
    obtain ⟨hlvl_eq, _, _⟩ := hsum_analysis hne i.isLt.le hz
    exact absurd i.isLt (by dsimp only [lvl] at hlvl_eq; omega)
  · intro r s hrs z hz
    have hne : (Sum.inr r : (Fin k × Fin 4) ⊕ Fin 3) ≠ .inr s := Sum.inr_injective.ne hrs
    obtain ⟨_, hlvl_z, _⟩ := hsum_analysis hne (show lvl (.inr r) ≤ lvl (.inr s) from le_rfl) hz
    have hle := hlvl_le z
    have hlvl_r : lvl (.inr r) = k := rfl
    rw [hlvl_r] at hlvl_z
    omega

/-- Minimal valid `a₀ ≡ 2 (mod 3)` specialization `(a₀, d₀) = (8, 3)`: `linExpC4Label 8 3 k` is a
valid `3`-isolate sum labelling of `kC4Graph k ⊕g ⊥₃` for every `k : ℕ`. -/
theorem isSumLabeling_linExpC4Label_eight_three (k : ℕ) :
    IsSumLabeling (kC4Graph k ⊕g (⊥ : SimpleGraph (Fin 3))) (linExpC4Label 8 3 k) :=
  isSumLabeling_linExpC4Label ⟨1, rfl⟩ (by decide) (by decide) (by decide) k

/-- Exact range `(3k + 28) * 2^(k - 1) - 8` of `linExpC4Label 8 3 k` for all `k ≥ 1`. -/
theorem labelingRange_linExpC4Label_eight_three {k : ℕ} (hk : 1 ≤ k) :
    labelingRange (linExpC4Label 8 3 k) = (3 * k + 28) * 2 ^ (k - 1) - 8 := by
  have : Nonempty ((Fin k × Fin 4) ⊕ Fin 3) := ⟨.inr 0⟩
  have hrange : labelingRange (linExpC4Label 8 3 k) =
      linExpC4Label 8 3 k (.inr 2) - linExpC4Label 8 3 k (.inl (⟨0, hk⟩, 0)) := by
    refine labelingRange_eq_sub (fun x ↦ ?_) (fun x ↦ ?_)
    · simp only [linExpC4Label_inl, linExpStart_zero, Fin.val_zero, zero_mul, add_zero]
      rcases x with ⟨i, u⟩ | r
      · have hle := linExpStart_mono 8 3 (Nat.zero_le i.val)
        simp only [linExpStart_zero] at hle
        simp only [linExpC4Label_inl]
        omega
      · have hle := linExpStart_mono 8 3 (Nat.zero_le k)
        simp only [linExpStart_zero] at hle
        simp only [linExpC4Label_inr]
        omega
    · simp only [linExpC4Label_inr, Fin.val_two]
      rcases x with ⟨i, u⟩ | r
      · simp only [linExpC4Label_inl]
        have hsep := linExp_block_strict_sep (a₀ := 8) (d₀ := 3) (by decide) (by decide) i.val
        have hmon := linExpStart_mono 8 3 (show i.val + 1 ≤ k from i.isLt)
        have hu : u.val * linExpDiff 3 i.val ≤ 3 * linExpDiff 3 i.val :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt_succ u.isLt)
        omega
      · simp only [linExpC4Label_inr]
        have hr : r.val * linExpDiff 3 k ≤ 2 * linExpDiff 3 k :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt_succ r.isLt)
        omega
  rw [hrange]
  simp only [linExpC4Label_inr, Fin.val_two, linExpC4Label_inl, linExpStart_zero, Fin.val_zero,
    zero_mul, add_zero]
  rw [linExpStart_eq, linExpDiff_def]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  have hring : 8 * (2 ^ m * 2) + (m + 1) * 3 * 2 ^ m + 2 * (3 * (2 ^ m * 2)) =
      (3 * (m + 1) + 28) * 2 ^ m := by ring
  rw [hring]

/-- Two-sided `Θ(k * 2^k)` (`= Θ(n * 2^(n/4))` for `n = 4k` vertices) bounds on the range of
`linExpC4Label 8 3 k` for all `k ≥ 1`. -/
theorem labelingRange_linExpC4Label_eight_three_theta {k : ℕ} (hk : 1 ≤ k) :
    k * 2 ^ k ≤ labelingRange (linExpC4Label 8 3 k) ∧
      labelingRange (linExpC4Label 8 3 k) ≤ 16 * k * 2 ^ k := by
  rw [labelingRange_linExpC4Label_eight_three hk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  constructor
  · have hmul : (2 * (m + 1) + 8) * 2 ^ m ≤ (3 * (m + 1) + 28) * 2 ^ m :=
      Nat.mul_le_mul_right _ (by omega)
    have hrew : (m + 1) * (2 ^ m * 2) = 2 * (m + 1) * 2 ^ m := by ring
    rw [hrew]
    have hdist : (2 * (m + 1) + 8) * 2 ^ m = 2 * (m + 1) * 2 ^ m + 8 * 2 ^ m := by ring
    omega
  · have hmul : (3 * (m + 1) + 28) * 2 ^ m ≤ 32 * (m + 1) * 2 ^ m :=
      Nat.mul_le_mul_right _ (by omega)
    have hrew : 16 * (m + 1) * (2 ^ m * 2) = 32 * (m + 1) * 2 ^ m := by ring
    rw [hrew]
    omega

/-- Every disjoint union of `k` copies of `cycleGraph 4` has sum number at most `3`. -/
theorem sumNumber_cycleListGraph_four_le_three (k : ℕ) :
    sumNumber (cycleListGraph (List.replicate k 4)) ≤ 3 := by
  let iso := Iso.sumCongr (kC4GraphIso k).symm (Iso.refl (G := (⊥ : SimpleGraph (Fin 3))))
  have hf := ((Iso.isSumLabeling_comp_iff iso)).mpr (isSumLabeling_linExpC4Label_eight_three k)
  exact sumNumber_le_of_isSumLabeling hf

/-- For every `k ≥ 1`, `cycleListGraph (List.replicate k 4)` admits a `3`-isolate sum labelling
from the linear-exponential family whose range equals `(3k + 28) * 2^(k - 1) - 8` and is bounded
above by `16 * k * 2^k`. -/
theorem exists_three_isolate_linExp_cycleListGraph_four {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : CycleListVert (List.replicate k 4) ⊕ Fin 3 → ℕ,
      IsSumLabeling (cycleListGraph (List.replicate k 4) ⊕g (⊥ : SimpleGraph (Fin 3))) f ∧
      labelingRange f = (3 * k + 28) * 2 ^ (k - 1) - 8 ∧
      labelingRange f ≤ 16 * k * 2 ^ k := by
  let iso := Iso.sumCongr (kC4GraphIso k).symm (Iso.refl (G := (⊥ : SimpleGraph (Fin 3))))
  refine ⟨linExpC4Label 8 3 k ∘ iso.toEquiv,
    ((Iso.isSumLabeling_comp_iff iso)).mpr (isSumLabeling_linExpC4Label_eight_three k), ?_, ?_⟩
  · rw [labelingRange_comp_equiv iso.toEquiv, labelingRange_linExpC4Label_eight_three hk]
  · rw [labelingRange_comp_equiv iso.toEquiv]
    exact (labelingRange_linExpC4Label_eight_three_theta hk).2

end RepairedLinearExp

end Papers.arxiv_2301_02178
